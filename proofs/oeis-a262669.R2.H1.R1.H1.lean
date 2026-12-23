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
end Fast

open Fast
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cert128 : Reach 160000 7781474124 := by
  have h : Reach 128 5022 := start (by decide) (by decide +kernel)
  have h : Reach 131 5284 := extension 40 70 129 3 h (by decide +kernel)
  have h : Reach 134 5498 := extension 41 72 132 3 h (by decide +kernel)
  have h : Reach 137 5770 := extension 42 74 135 3 h (by decide +kernel)
  have h : Reach 140 6000 := extension 42 75 138 3 h (by decide +kernel)
  have h : Reach 143 6282 := extension 43 77 141 3 h (by decide +kernel)
  have h : Reach 146 6514 := extension 44 79 144 3 h (by decide +kernel)
  have h : Reach 149 6818 := extension 45 80 147 3 h (by decide +kernel)
  have h : Reach 153 7176 := extension 46 82 150 4 h (by decide +kernel)
  have h : Reach 157 7560 := extension 48 84 154 4 h (by decide +kernel)
  have h : Reach 161 7938 := extension 49 86 158 4 h (by decide +kernel)
  have h : Reach 165 8314 := extension 50 89 162 4 h (by decide +kernel)
  have h : Reach 169 8766 := extension 51 91 166 4 h (by decide +kernel)
  have h : Reach 173 9194 := extension 53 93 170 4 h (by decide +kernel)
  have h : Reach 177 9566 := extension 54 95 174 4 h (by decide +kernel)
  have h : Reach 181 10060 := extension 55 97 178 4 h (by decide +kernel)
  have h : Reach 185 10484 := extension 56 100 182 4 h (by decide +kernel)
  have h : Reach 189 10904 := extension 57 102 186 4 h (by decide +kernel)
  have h : Reach 193 11422 := extension 59 104 190 4 h (by decide +kernel)
  have h : Reach 197 11894 := extension 60 106 194 4 h (by decide +kernel)
  have h : Reach 201 12364 := extension 61 109 198 4 h (by decide +kernel)
  have h : Reach 206 12958 := extension 62 111 202 5 h (by decide +kernel)
  have h : Reach 211 13624 := extension 64 113 207 5 h (by decide +kernel)
  have h : Reach 216 14214 := extension 65 116 212 5 h (by decide +kernel)
  have h : Reach 221 14918 := extension 67 119 217 5 h (by decide +kernel)
  have h : Reach 226 15540 := extension 68 122 222 5 h (by decide +kernel)
  have h : Reach 231 16274 := extension 70 124 227 5 h (by decide +kernel)
  have h : Reach 236 16990 := extension 71 127 232 5 h (by decide +kernel)
  have h : Reach 241 17784 := extension 73 130 237 5 h (by decide +kernel)
  have h : Reach 246 18424 := extension 74 133 242 5 h (by decide +kernel)
  have h : Reach 251 19274 := extension 76 135 247 5 h (by decide +kernel)
  have h : Reach 257 20204 := extension 78 138 252 6 h (by decide +kernel)
  have h : Reach 263 21160 := extension 80 142 258 6 h (by decide +kernel)
  have h : Reach 269 22132 := extension 82 145 264 6 h (by decide +kernel)
  have h : Reach 275 23082 := extension 83 148 270 6 h (by decide +kernel)
  have h : Reach 281 24140 := extension 85 151 276 6 h (by decide +kernel)
  have h : Reach 287 25158 := extension 87 155 282 6 h (by decide +kernel)
  have h : Reach 293 26266 := extension 89 158 288 6 h (by decide +kernel)
  have h : Reach 299 27318 := extension 91 162 294 6 h (by decide +kernel)
  have h : Reach 306 28480 := extension 93 165 300 7 h (by decide +kernel)
  have h : Reach 313 29948 := extension 95 168 307 7 h (by decide +kernel)
  have h : Reach 320 31232 := extension 97 173 314 7 h (by decide +kernel)
  have h : Reach 327 32590 := extension 99 176 321 7 h (by decide +kernel)
  have h : Reach 334 33982 := extension 101 180 328 7 h (by decide +kernel)
  have h : Reach 341 35486 := extension 104 184 335 7 h (by decide +kernel)
  have h : Reach 348 36862 := extension 105 188 342 7 h (by decide +kernel)
  have h : Reach 355 38454 := extension 108 191 349 7 h (by decide +kernel)
  have h : Reach 363 40196 := extension 110 196 356 8 h (by decide +kernel)
  have h : Reach 371 41986 := extension 113 200 364 8 h (by decide +kernel)
  have h : Reach 379 43844 := extension 115 204 372 8 h (by decide +kernel)
  have h : Reach 387 45624 := extension 117 209 380 8 h (by decide +kernel)
  have h : Reach 395 47588 := extension 120 213 388 8 h (by decide +kernel)
  have h : Reach 399 48518 := extension 121 218 396 4 h (by decide +kernel)
  have h : Reach 428 55802 := extension 130 220 187 29 h (by decide +kernel)
  have h : Reach 459 64188 := extension 139 236 193 31 h (by decide +kernel)
  have h : Reach 492 73690 := extension 149 253 200 33 h (by decide +kernel)
  have h : Reach 527 84672 := extension 160 271 207 35 h (by decide +kernel)
  have h : Reach 564 96788 := extension 171 290 214 37 h (by decide +kernel)
  have h : Reach 604 111048 := extension 183 311 222 40 h (by decide +kernel)
  have h : Reach 647 127566 := extension 197 333 229 43 h (by decide +kernel)
  have h : Reach 693 146204 := extension 210 357 237 46 h (by decide +kernel)
  have h : Reach 742 167424 := extension 225 382 246 49 h (by decide +kernel)
  have h : Reach 795 192286 := extension 241 409 254 53 h (by decide +kernel)
  have h : Reach 851 220452 := extension 259 438 263 56 h (by decide +kernel)
  have h : Reach 911 252686 := extension 277 469 272 60 h (by decide +kernel)
  have h : Reach 975 289164 := extension 296 502 282 64 h (by decide +kernel)
  have h : Reach 1044 331512 := extension 317 537 291 69 h (by decide +kernel)
  have h : Reach 1118 380312 := extension 340 575 301 74 h (by decide +kernel)
  have h : Reach 1197 435788 := extension 364 616 312 79 h (by decide +kernel)
  have h : Reach 1281 499072 := extension 389 660 323 84 h (by decide +kernel)
  have h : Reach 1371 571812 := extension 417 706 334 90 h (by decide +kernel)
  have h : Reach 1468 655258 := extension 446 756 345 97 h (by decide +kernel)
  have h : Reach 1571 751018 := extension 478 809 357 103 h (by decide +kernel)
  have h : Reach 1682 860546 := extension 511 866 370 111 h (by decide +kernel)
  have h : Reach 1800 985058 := extension 547 927 382 118 h (by decide +kernel)
  have h : Reach 1927 1129378 := extension 586 992 396 127 h (by decide +kernel)
  have h : Reach 2062 1292772 := extension 626 1062 409 135 h (by decide +kernel)
  have h : Reach 2207 1481602 := extension 671 1137 423 145 h (by decide +kernel)
  have h : Reach 2362 1696330 := extension 718 1217 438 155 h (by decide +kernel)
  have h : Reach 2528 1943150 := extension 768 1302 453 166 h (by decide +kernel)
  have h : Reach 2706 2225932 := extension 822 1393 469 178 h (by decide +kernel)
  have h : Reach 2896 2549628 := extension 880 1491 485 190 h (by decide +kernel)
  have h : Reach 3099 2920452 := extension 942 1596 502 203 h (by decide +kernel)
  have h : Reach 3317 3345790 := extension 1008 1708 519 218 h (by decide +kernel)
  have h : Reach 3550 3831230 := extension 1079 1829 537 233 h (by decide +kernel)
  have h : Reach 3799 4388964 := extension 1155 1957 555 249 h (by decide +kernel)
  have h : Reach 4066 5026002 := extension 1236 2094 574 267 h (by decide +kernel)
  have h : Reach 4351 5756442 := extension 1323 2241 594 285 h (by decide +kernel)
  have h : Reach 4656 6589582 := extension 1415 2399 615 305 h (by decide +kernel)
  have h : Reach 4982 7546158 := extension 1514 2567 636 326 h (by decide +kernel)
  have h : Reach 5331 8640282 := extension 1620 2747 658 349 h (by decide +kernel)
  have h : Reach 5705 9895178 := extension 1734 2939 680 374 h (by decide +kernel)
  have h : Reach 6105 11330160 := extension 1855 3145 704 400 h (by decide +kernel)
  have h : Reach 6533 12976374 := extension 1986 3366 728 428 h (by decide +kernel)
  have h : Reach 6991 14859644 := extension 2125 3602 753 458 h (by decide +kernel)
  have h : Reach 7481 17014680 := extension 2274 3854 779 490 h (by decide +kernel)
  have h : Reach 8005 19480982 := extension 2433 4124 806 524 h (by decide +kernel)
  have h : Reach 8566 22305352 := extension 2603 4413 833 561 h (by decide +kernel)
  have h : Reach 9166 25537844 := extension 2786 4722 862 600 h (by decide +kernel)
  have h : Reach 9800 29195606 := extension 2979 5053 891 634 h (by decide +kernel)
  have h : Reach 9860 29554424 := extension 2997 5403 993 60 h (by decide +kernel)
  have h : Reach 10146 31291430 := extension 3084 5436 1511 286 h (by decide +kernel)
  have h : Reach 10441 33140710 := extension 3174 5593 1533 295 h (by decide +kernel)
  have h : Reach 10744 35090876 := extension 3266 5756 1555 303 h (by decide +kernel)
  have h : Reach 11056 37155708 := extension 3360 5923 1578 312 h (by decide +kernel)
  have h : Reach 11377 39348066 := extension 3458 6095 1600 321 h (by decide +kernel)
  have h : Reach 11707 41664566 := extension 3558 6272 1623 330 h (by decide +kernel)
  have h : Reach 12047 44119276 := extension 3662 6454 1647 340 h (by decide +kernel)
  have h : Reach 12397 46718484 := extension 3768 6642 1671 350 h (by decide +kernel)
  have h : Reach 12757 49473112 := extension 3878 6835 1695 360 h (by decide +kernel)
  have h : Reach 13127 52384772 := extension 3990 7033 1719 370 h (by decide +kernel)
  have h : Reach 13508 55466904 := extension 4106 7237 1744 381 h (by decide +kernel)
  have h : Reach 13900 58729440 := extension 4225 7447 1769 392 h (by decide +kernel)
  have h : Reach 14304 62195546 := extension 4348 7663 1794 404 h (by decide +kernel)
  have h : Reach 14719 65861376 := extension 4474 7886 1820 415 h (by decide +kernel)
  have h : Reach 15146 69733784 := extension 4604 8115 1847 427 h (by decide +kernel)
  have h : Reach 15586 73843702 := extension 4737 8350 1873 440 h (by decide +kernel)
  have h : Reach 16039 78201148 := extension 4875 8593 1900 453 h (by decide +kernel)
  have h : Reach 16505 82811858 := extension 5017 8843 1928 466 h (by decide +kernel)
  have h : Reach 16984 87683528 := extension 5162 9100 1955 479 h (by decide +kernel)
  have h : Reach 17464 92709678 := extension 5308 9363 1983 480 h (by decide +kernel)
  have h : Reach 17944 97876222 := extension 5454 9628 2010 480 h (by decide +kernel)
  have h : Reach 18424 103182074 := extension 5600 9893 2037 480 h (by decide +kernel)
  have h : Reach 18904 108629912 := extension 5746 10157 2063 480 h (by decide +kernel)
  have h : Reach 19384 114214274 := extension 5892 10422 2089 480 h (by decide +kernel)
  have h : Reach 19864 119943024 := extension 6038 10687 2115 480 h (by decide +kernel)
  have h : Reach 20000 121590396 := extension 6079 10951 2122 136 h (by decide +kernel)
  have h : Reach 20581 128761204 := extension 6256 11026 1865 581 h (by decide +kernel)
  have h : Reach 21178 136332614 := extension 6437 11347 1892 597 h (by decide +kernel)
  have h : Reach 21793 144371810 := extension 6624 11676 1920 615 h (by decide +kernel)
  have h : Reach 22426 152872774 := extension 6816 12015 1947 633 h (by decide +kernel)
  have h : Reach 23077 161886070 := extension 7015 12364 1975 651 h (by decide +kernel)
  have h : Reach 23747 171423922 := extension 7218 12723 2004 670 h (by decide +kernel)
  have h : Reach 24436 181505978 := extension 7427 13092 2033 689 h (by decide +kernel)
  have h : Reach 25145 192195288 := extension 7643 13472 2062 709 h (by decide +kernel)
  have h : Reach 25865 203358746 := extension 7862 13863 2091 720 h (by decide +kernel)
  have h : Reach 26585 214841260 := extension 8081 14260 2120 720 h (by decide +kernel)
  have h : Reach 27305 226636012 := extension 8300 14657 2149 720 h (by decide +kernel)
  have h : Reach 28025 238744136 := extension 8518 15054 2177 720 h (by decide +kernel)
  have h : Reach 28745 251168936 := extension 8737 15451 2205 720 h (by decide +kernel)
  have h : Reach 29465 263908294 := extension 8956 15848 2232 720 h (by decide +kernel)
  have h : Reach 30185 276963108 := extension 9175 16245 2259 720 h (by decide +kernel)
  have h : Reach 30905 290331920 := extension 9394 16642 2286 720 h (by decide +kernel)
  have h : Reach 31625 304017462 := extension 9613 17039 2312 720 h (by decide +kernel)
  have h : Reach 32345 318020026 := extension 9832 17436 2339 720 h (by decide +kernel)
  have h : Reach 33065 332333998 := extension 10050 17833 2364 720 h (by decide +kernel)
  have h : Reach 33785 346965272 := extension 10269 18230 2390 720 h (by decide +kernel)
  have h : Reach 34505 361910798 := extension 10488 18627 2415 720 h (by decide +kernel)
  have h : Reach 35225 377170500 := extension 10707 19023 2440 720 h (by decide +kernel)
  have h : Reach 35945 392745786 := extension 10926 19420 2465 720 h (by decide +kernel)
  have h : Reach 36665 408640284 := extension 11145 19817 2490 720 h (by decide +kernel)
  have h : Reach 37385 424847716 := extension 11364 20214 2514 720 h (by decide +kernel)
  have h : Reach 38105 441365648 := extension 11582 20611 2538 720 h (by decide +kernel)
  have h : Reach 38825 458204552 := extension 11801 21008 2562 720 h (by decide +kernel)
  have h : Reach 39545 475354134 := extension 12020 21405 2586 720 h (by decide +kernel)
  have h : Reach 40265 492822862 := extension 12239 21802 2609 720 h (by decide +kernel)
  have h : Reach 40985 510603244 := extension 12458 22199 2632 720 h (by decide +kernel)
  have h : Reach 41705 528699060 := extension 12677 22596 2655 720 h (by decide +kernel)
  have h : Reach 42425 547117976 := extension 12896 22993 2678 720 h (by decide +kernel)
  have h : Reach 43145 565843692 := extension 13114 23390 2701 720 h (by decide +kernel)
  have h : Reach 43865 584884700 := extension 13333 23787 2723 720 h (by decide +kernel)
  have h : Reach 44585 604243046 := extension 13552 24184 2745 720 h (by decide +kernel)
  have h : Reach 45305 623913222 := extension 13771 24581 2768 720 h (by decide +kernel)
  have h : Reach 46025 643899542 := extension 13990 24978 2789 720 h (by decide +kernel)
  have h : Reach 46745 664208488 := extension 14209 25375 2811 720 h (by decide +kernel)
  have h : Reach 47465 684824252 := extension 14427 25772 2833 720 h (by decide +kernel)
  have h : Reach 48185 705758874 := extension 14646 26169 2854 720 h (by decide +kernel)
  have h : Reach 48905 727012026 := extension 14865 26566 2875 720 h (by decide +kernel)
  have h : Reach 49625 748568664 := extension 15084 26963 2896 720 h (by decide +kernel)
  have h : Reach 50000 759924264 := extension 15198 27359 2907 375 h (by decide +kernel)
  have h : Reach 50720 781966850 := extension 15417 27566 2703 720 h (by decide +kernel)
  have h : Reach 51440 804328760 := extension 15636 27963 2722 720 h (by decide +kernel)
  have h : Reach 52160 826996276 := extension 15854 28360 2741 720 h (by decide +kernel)
  have h : Reach 52880 849982764 := extension 16073 28757 2760 720 h (by decide +kernel)
  have h : Reach 53600 873286618 := extension 16292 29154 2779 720 h (by decide +kernel)
  have h : Reach 54320 896907858 := extension 16511 29551 2797 720 h (by decide +kernel)
  have h : Reach 55040 920844874 := extension 16730 29948 2816 720 h (by decide +kernel)
  have h : Reach 55760 945089450 := extension 16949 30345 2834 720 h (by decide +kernel)
  have h : Reach 56480 969661642 := extension 17168 30742 2852 720 h (by decide +kernel)
  have h : Reach 57200 994535126 := extension 17386 31139 2870 720 h (by decide +kernel)
  have h : Reach 57920 1019730160 := extension 17605 31536 2888 720 h (by decide +kernel)
  have h : Reach 58640 1045240792 := extension 17824 31933 2906 720 h (by decide +kernel)
  have h : Reach 59360 1071065726 := extension 18043 32330 2924 720 h (by decide +kernel)
  have h : Reach 60080 1097205228 := extension 18262 32727 2942 720 h (by decide +kernel)
  have h : Reach 60800 1123663874 := extension 18481 33124 2959 720 h (by decide +kernel)
  have h : Reach 61520 1150440054 := extension 18700 33521 2977 720 h (by decide +kernel)
  have h : Reach 62240 1177515446 := extension 18918 33918 2994 720 h (by decide +kernel)
  have h : Reach 62960 1204913236 := extension 19137 34314 3012 720 h (by decide +kernel)
  have h : Reach 63680 1232629248 := extension 19356 34711 3029 720 h (by decide +kernel)
  have h : Reach 64400 1260661854 := extension 19575 35108 3046 720 h (by decide +kernel)
  have h : Reach 65120 1289008778 := extension 19794 35505 3063 720 h (by decide +kernel)
  have h : Reach 65840 1317678134 := extension 20013 35902 3080 720 h (by decide +kernel)
  have h : Reach 66560 1346649466 := extension 20232 36299 3096 720 h (by decide +kernel)
  have h : Reach 67280 1375939062 := extension 20450 36696 3113 720 h (by decide +kernel)
  have h : Reach 68000 1405552286 := extension 20669 37093 3130 720 h (by decide +kernel)
  have h : Reach 68720 1435464600 := extension 20888 37490 3146 720 h (by decide +kernel)
  have h : Reach 69440 1465707204 := extension 21107 37887 3163 720 h (by decide +kernel)
  have h : Reach 70160 1496257556 := extension 21326 38284 3179 720 h (by decide +kernel)
  have h : Reach 70880 1527126356 := extension 21545 38681 3195 720 h (by decide +kernel)
  have h : Reach 71600 1558306760 := extension 21764 39078 3211 720 h (by decide +kernel)
  have h : Reach 72320 1589804748 := extension 21982 39475 3228 720 h (by decide +kernel)
  have h : Reach 73040 1621618160 := extension 22201 39872 3244 720 h (by decide +kernel)
  have h : Reach 73760 1653744786 := extension 22420 40269 3260 720 h (by decide +kernel)
  have h : Reach 74480 1686185570 := extension 22639 40666 3275 720 h (by decide +kernel)
  have h : Reach 75200 1718950540 := extension 22858 41063 3291 720 h (by decide +kernel)
  have h : Reach 75920 1752021082 := extension 23077 41460 3307 720 h (by decide +kernel)
  have h : Reach 76640 1785407590 := extension 23296 41857 3323 720 h (by decide +kernel)
  have h : Reach 77360 1819116118 := extension 23514 42254 3338 720 h (by decide +kernel)
  have h : Reach 78080 1853133000 := extension 23733 42651 3354 720 h (by decide +kernel)
  have h : Reach 78800 1887461156 := extension 23952 43048 3369 720 h (by decide +kernel)
  have h : Reach 79520 1922107776 := extension 24171 43444 3384 720 h (by decide +kernel)
  have h : Reach 80000 1945400166 := extension 24317 43841 3395 480 h (by decide +kernel)
  have h : Reach 80640 1976625576 := extension 24511 44106 3408 640 h (by decide +kernel)
  have h : Reach 81280 2008120974 := extension 24706 44459 3422 640 h (by decide +kernel)
  have h : Reach 81920 2039892934 := extension 24901 44812 3435 640 h (by decide +kernel)
  have h : Reach 82560 2071871698 := extension 25095 45165 3448 640 h (by decide +kernel)
  have h : Reach 83200 2104117648 := extension 25289 45517 3462 640 h (by decide +kernel)
  have h : Reach 83840 2136622340 := extension 25484 45870 3475 640 h (by decide +kernel)
  have h : Reach 84480 2169357888 := extension 25679 46223 3488 640 h (by decide +kernel)
  have h : Reach 85120 2202347584 := extension 25873 46576 3502 640 h (by decide +kernel)
  have h : Reach 85760 2235611024 := extension 26068 46929 3515 640 h (by decide +kernel)
  have h : Reach 86400 2269091988 := extension 26262 47282 3528 640 h (by decide +kernel)
  have h : Reach 87040 2302820968 := extension 26457 47634 3541 640 h (by decide +kernel)
  have h : Reach 87680 2336836646 := extension 26651 47987 3554 640 h (by decide +kernel)
  have h : Reach 88320 2371045366 := extension 26846 48340 3567 640 h (by decide +kernel)
  have h : Reach 88960 2405540444 := extension 27040 48693 3580 640 h (by decide +kernel)
  have h : Reach 89600 2440293116 := extension 27235 49046 3592 640 h (by decide +kernel)
  have h : Reach 90240 2475266030 := extension 27429 49399 3605 640 h (by decide +kernel)
  have h : Reach 90880 2510503022 := extension 27624 49752 3618 640 h (by decide +kernel)
  have h : Reach 91520 2545994732 := extension 27818 50104 3631 640 h (by decide +kernel)
  have h : Reach 92160 2581716386 := extension 28013 50457 3643 640 h (by decide +kernel)
  have h : Reach 92800 2617695898 := extension 28207 50810 3656 640 h (by decide +kernel)
  have h : Reach 93440 2653944584 := extension 28402 51163 3669 640 h (by decide +kernel)
  have h : Reach 94080 2690409176 := extension 28597 51516 3681 640 h (by decide +kernel)
  have h : Reach 94720 2727130292 := extension 28791 51869 3694 640 h (by decide +kernel)
  have h : Reach 95360 2764125594 := extension 28986 52221 3706 640 h (by decide +kernel)
  have h : Reach 96000 2801341014 := extension 29180 52574 3719 640 h (by decide +kernel)
  have h : Reach 96640 2838813630 := extension 29375 52927 3731 640 h (by decide +kernel)
  have h : Reach 97280 2876547182 := extension 29569 53280 3743 640 h (by decide +kernel)
  have h : Reach 97920 2914514346 := extension 29764 53633 3756 640 h (by decide +kernel)
  have h : Reach 98560 2952727252 := extension 29958 53986 3768 640 h (by decide +kernel)
  have h : Reach 99200 2991219096 := extension 30153 54339 3780 640 h (by decide +kernel)
  have h : Reach 99840 3029941328 := extension 30348 54692 3792 640 h (by decide +kernel)
  have h : Reach 100480 3068892590 := extension 30542 55044 3804 640 h (by decide +kernel)
  have h : Reach 101120 3108142020 := extension 30737 55397 3816 640 h (by decide +kernel)
  have h : Reach 101760 3147589510 := extension 30931 55750 3828 640 h (by decide +kernel)
  have h : Reach 102400 3187297350 := extension 31125 56103 3840 640 h (by decide +kernel)
  have h : Reach 103040 3227269678 := extension 31320 56456 3852 640 h (by decide +kernel)
  have h : Reach 103680 3267483564 := extension 31515 56809 3864 640 h (by decide +kernel)
  have h : Reach 104320 3307946336 := extension 31709 57161 3876 640 h (by decide +kernel)
  have h : Reach 104960 3348678554 := extension 31904 57514 3888 640 h (by decide +kernel)
  have h : Reach 105600 3389616402 := extension 32098 57867 3900 640 h (by decide +kernel)
  have h : Reach 106240 3430819774 := extension 32293 58220 3912 640 h (by decide +kernel)
  have h : Reach 106880 3472312130 := extension 32487 58573 3924 640 h (by decide +kernel)
  have h : Reach 107520 3514007584 := extension 32682 58926 3935 640 h (by decide +kernel)
  have h : Reach 108160 3555948594 := extension 32876 59279 3947 640 h (by decide +kernel)
  have h : Reach 108800 3598184228 := extension 33071 59631 3959 640 h (by decide +kernel)
  have h : Reach 109440 3640613130 := extension 33265 59984 3970 640 h (by decide +kernel)
  have h : Reach 110080 3683323866 := extension 33460 60337 3982 640 h (by decide +kernel)
  have h : Reach 110720 3726295376 := extension 33655 60690 3993 640 h (by decide +kernel)
  have h : Reach 111360 3769477572 := extension 33849 61043 4005 640 h (by decide +kernel)
  have h : Reach 112000 3812929252 := extension 34044 61396 4016 640 h (by decide +kernel)
  have h : Reach 112640 3856644584 := extension 34238 61748 4028 640 h (by decide +kernel)
  have h : Reach 113280 3900590354 := extension 34433 62101 4039 640 h (by decide +kernel)
  have h : Reach 113920 3944772780 := extension 34627 62454 4051 640 h (by decide +kernel)
  have h : Reach 114560 3989251898 := extension 34822 62807 4062 640 h (by decide +kernel)
  have h : Reach 115200 4033919764 := extension 35016 63160 4073 640 h (by decide +kernel)
  have h : Reach 115840 4078884218 := extension 35211 63513 4085 640 h (by decide +kernel)
  have h : Reach 116480 4124077546 := extension 35405 63866 4096 640 h (by decide +kernel)
  have h : Reach 117120 4169504882 := extension 35600 64218 4107 640 h (by decide +kernel)
  have h : Reach 117760 4215207704 := extension 35794 64571 4118 640 h (by decide +kernel)
  have h : Reach 118400 4261165986 := extension 35989 64924 4130 640 h (by decide +kernel)
  have h : Reach 119040 4307344898 := extension 36184 65277 4141 640 h (by decide +kernel)
  have h : Reach 119680 4353767874 := extension 36378 65630 4152 640 h (by decide +kernel)
  have h : Reach 120000 4377098666 := extension 36475 65983 4157 320 h (by decide +kernel)
  have h : Reach 120552 4417452150 := extension 36643 66159 4167 552 h (by decide +kernel)
  have h : Reach 121104 4458012696 := extension 36811 66463 4176 552 h (by decide +kernel)
  have h : Reach 121656 4498725702 := extension 36979 66768 4186 552 h (by decide +kernel)
  have h : Reach 122208 4539656756 := extension 37146 67072 4195 552 h (by decide +kernel)
  have h : Reach 122760 4580734594 := extension 37314 67376 4205 552 h (by decide +kernel)
  have h : Reach 123312 4622038660 := extension 37482 67681 4214 552 h (by decide +kernel)
  have h : Reach 123864 4663529662 := extension 37650 67985 4224 552 h (by decide +kernel)
  have h : Reach 124416 4705167848 := extension 37818 68290 4233 552 h (by decide +kernel)
  have h : Reach 124968 4747018408 := extension 37985 68594 4243 552 h (by decide +kernel)
  have h : Reach 125520 4789044930 := extension 38153 68898 4252 552 h (by decide +kernel)
  have h : Reach 126072 4831261546 := extension 38321 69202 4261 552 h (by decide +kernel)
  have h : Reach 126624 4873663940 := extension 38489 69507 4271 552 h (by decide +kernel)
  have h : Reach 127176 4916233082 := extension 38656 69811 4280 552 h (by decide +kernel)
  have h : Reach 127728 4959027538 := extension 38824 70115 4289 552 h (by decide +kernel)
  have h : Reach 128280 5001969494 := extension 38992 70420 4298 552 h (by decide +kernel)
  have h : Reach 128832 5045110802 := extension 39160 70724 4308 552 h (by decide +kernel)
  have h : Reach 129384 5088448522 := extension 39328 71028 4317 552 h (by decide +kernel)
  have h : Reach 129936 5131933256 := extension 39495 71333 4326 552 h (by decide +kernel)
  have h : Reach 130488 5175640482 := extension 39663 71637 4335 552 h (by decide +kernel)
  have h : Reach 131040 5219518398 := extension 39831 71941 4344 552 h (by decide +kernel)
  have h : Reach 131592 5263608088 := extension 39999 72246 4354 552 h (by decide +kernel)
  have h : Reach 132144 5307849954 := extension 40167 72550 4363 552 h (by decide +kernel)
  have h : Reach 132696 5352270008 := extension 40334 72854 4372 552 h (by decide +kernel)
  have h : Reach 133248 5396896050 := extension 40502 73159 4381 552 h (by decide +kernel)
  have h : Reach 133800 5441700736 := extension 40670 73463 4390 552 h (by decide +kernel)
  have h : Reach 134352 5486695260 := extension 40838 73767 4399 552 h (by decide +kernel)
  have h : Reach 134904 5531883278 := extension 41006 74072 4408 552 h (by decide +kernel)
  have h : Reach 135456 5577240438 := extension 41173 74376 4417 552 h (by decide +kernel)
  have h : Reach 136008 5622791318 := extension 41341 74680 4426 552 h (by decide +kernel)
  have h : Reach 136560 5668534992 := extension 41509 74985 4435 552 h (by decide +kernel)
  have h : Reach 137112 5714439160 := extension 41677 75289 4444 552 h (by decide +kernel)
  have h : Reach 137664 5760569422 := extension 41845 75593 4453 552 h (by decide +kernel)
  have h : Reach 138216 5806821216 := extension 42012 75898 4462 552 h (by decide +kernel)
  have h : Reach 138768 5853311522 := extension 42180 76202 4471 552 h (by decide +kernel)
  have h : Reach 139320 5899977174 := extension 42348 76506 4480 552 h (by decide +kernel)
  have h : Reach 139872 5946813694 := extension 42516 76811 4488 552 h (by decide +kernel)
  have h : Reach 140000 5957720032 := extension 42555 77115 4490 128 h (by decide +kernel)
  have h : Reach 140488 5999315048 := extension 42703 77186 4498 488 h (by decide +kernel)
  have h : Reach 140976 6041047526 := extension 42851 77455 4506 488 h (by decide +kernel)
  have h : Reach 141464 6082980832 := extension 43000 77724 4514 488 h (by decide +kernel)
  have h : Reach 141952 6125009394 := extension 43148 77993 4522 488 h (by decide +kernel)
  have h : Reach 142440 6167183878 := extension 43296 78262 4529 488 h (by decide +kernel)
  have h : Reach 142928 6209534898 := extension 43445 78531 4537 488 h (by decide +kernel)
  have h : Reach 143416 6251978532 := extension 43593 78800 4545 488 h (by decide +kernel)
  have h : Reach 143904 6294620698 := extension 43741 79069 4553 488 h (by decide +kernel)
  have h : Reach 144392 6337395568 := extension 43890 79338 4560 488 h (by decide +kernel)
  have h : Reach 144880 6380271704 := extension 44038 79607 4568 488 h (by decide +kernel)
  have h : Reach 145368 6423343734 := extension 44186 79876 4576 488 h (by decide +kernel)
  have h : Reach 145856 6466544532 := extension 44335 80145 4583 488 h (by decide +kernel)
  have h : Reach 146344 6509879328 := extension 44483 80414 4591 488 h (by decide +kernel)
  have h : Reach 146832 6553356344 := extension 44631 80683 4599 488 h (by decide +kernel)
  have h : Reach 147320 6597028586 := extension 44780 80952 4606 488 h (by decide +kernel)
  have h : Reach 147808 6640776264 := extension 44928 81222 4614 488 h (by decide +kernel)
  have h : Reach 148296 6684670906 := extension 45076 81490 4622 488 h (by decide +kernel)
  have h : Reach 148784 6728807776 := extension 45225 81759 4629 488 h (by decide +kernel)
  have h : Reach 149272 6772988170 := extension 45373 82029 4637 488 h (by decide +kernel)
  have h : Reach 149760 6817327096 := extension 45521 82298 4644 488 h (by decide +kernel)
  have h : Reach 150248 6861864390 := extension 45670 82567 4652 488 h (by decide +kernel)
  have h : Reach 150736 6906471026 := extension 45818 82836 4659 488 h (by decide +kernel)
  have h : Reach 151224 6951282336 := extension 45966 83105 4667 488 h (by decide +kernel)
  have h : Reach 151712 6996230310 := extension 46115 83374 4675 488 h (by decide +kernel)
  have h : Reach 152200 7041297324 := extension 46263 83643 4682 488 h (by decide +kernel)
  have h : Reach 152688 7086522816 := extension 46411 83912 4690 488 h (by decide +kernel)
  have h : Reach 153176 7131902670 := extension 46560 84181 4697 488 h (by decide +kernel)
  have h : Reach 153664 7177403362 := extension 46708 84450 4704 488 h (by decide +kernel)
  have h : Reach 154152 7223062084 := extension 46856 84719 4712 488 h (by decide +kernel)
  have h : Reach 154640 7268882302 := extension 47005 84988 4719 488 h (by decide +kernel)
  have h : Reach 155128 7314808286 := extension 47153 85257 4727 488 h (by decide +kernel)
  have h : Reach 155616 7360924010 := extension 47301 85526 4734 488 h (by decide +kernel)
  have h : Reach 156104 7407174866 := extension 47450 85795 4742 488 h (by decide +kernel)
  have h : Reach 156592 7453527252 := extension 47598 86064 4749 488 h (by decide +kernel)
  have h : Reach 157080 7500034908 := extension 47746 86333 4756 488 h (by decide +kernel)
  have h : Reach 157568 7546763946 := extension 47895 86602 4764 488 h (by decide +kernel)
  have h : Reach 158056 7593541810 := extension 48043 86872 4771 488 h (by decide +kernel)
  have h : Reach 158544 7640502890 := extension 48191 87140 4779 488 h (by decide +kernel)
  have h : Reach 159032 7687651654 := extension 48340 87409 4786 488 h (by decide +kernel)
  have h : Reach 159520 7734874078 := extension 48488 87679 4793 488 h (by decide +kernel)
  have h : Reach 160000 7781474124 := extension 48634 87948 4800 480 h (by decide +kernel)
  exact h

open Fast OMA.S_oeis_a262669
theorem finite_certificate (q : ℕ) (hq : 1 ≤ q) (hl : q ≤ 160000) :
    a (q-1) ≤ a q ∧ (a (q-1) = a q ↔ q ∈ flat) := by
  have hc := cert128.1.1 q hq hl
  refine ⟨hc.le,?_⟩
  unfold Step at hc
  by_cases he : q ∈ flat
  · rw [if_pos he] at hc
    exact iff_of_true hc he
  rw [if_neg he] at hc
  exact iff_of_false hc.ne he

theorem finite_increases (n : ℕ) (hn : 60 ≤ n) (hl : n < 160000) : a n < a (n+1) := by
  have hc := cert128.1.1 (n+1) (by omega) hl
  have hh : n+1 ∉ flat := by simp [flat]; omega
  rwa [Step,if_neg hh,Nat.add_sub_cancel] at hc

/-- The prefix through order 160000, from the kernel-checked certificate. -/
theorem OMA.solution : OMA.R_oeis_a262669_R2_H1_R1.H1 :=
  fun n hn hu => (finite_certificate n hn hu).1
