import OMAReductions.R_oeis_a262669_R1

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

theorem he (n : ℕ) : e n = ((pairsN n).filter fun (b,d) => b*d = T n).card := by
  unfold e
  apply transfer
  intro x y h
  show _ ↔ x.den * y.den = T n
  rw [gap h, avg_eq, one_div, one_div, inv_inj]
  exact Nat.cast_inj

theorem hc (n : ℕ) : c n = ((pairsN n).filter fun (b,d) => T n < b*d).card := by
  unfold c
  apply transfer
  intro x y h
  show _ ↔ T n < x.den * y.den
  rw [gap h, avg_eq, one_div_lt_one_div den_prod_pos (T_pos_of h)]
  exact Nat.cast_lt

theorem split_le (s : Finset (ℕ × ℕ)) (t : ℕ) :
    (s.filter fun (b,d) => b*d < t).card + (s.filter fun (b,d) => b*d = t).card =
      (s.filter fun (b,d) => b*d ≤ t).card := by
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨b, d⟩ _
  dsimp only
  split_ifs <;> omega

theorem tri (s : Finset (ℕ × ℕ)) (t : ℕ) :
    (s.filter fun (b,d) => b*d < t).card + (s.filter fun (b,d) => b*d = t).card +
      (s.filter fun (b,d) => t < b*d).card = s.card := by
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib,
    card_eq_sum_ones]
  apply sum_congr rfl
  rintro ⟨b, d⟩ _
  dsimp only
  split_ifs <;> omega

theorem card_pairs (n : ℕ) : (pairsN n).card = T n := by
  unfold pairsN T
  rw [card_filter, sum_product]
  apply sum_congr rfl
  intro b hb
  rw [mem_Icc] at hb
  have hset : ((Icc 1 n).filter fun d => b.Coprime d ∧ n < b + d) =
      (Ico (n + 1 - b) (n + 1 - b + b)).filter (fun d => b.Coprime d) := by
    ext d
    simp only [mem_filter, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hc, h3⟩
      exact ⟨⟨by omega, by omega⟩, hc⟩
    · rintro ⟨⟨h1, h2⟩, hc⟩
      exact ⟨⟨by omega, by omega⟩, hc, by omega⟩
  calc (∑ d ∈ Icc 1 n, if b.Coprime d ∧ n < b + d then 1 else 0)
      = ((Icc 1 n).filter fun d => b.Coprime d ∧ n < b + d).card := (card_filter _ _).symm
    _ = Nat.totient b := by rw [hset, Nat.filter_coprime_Ico_eq_totient]

theorem H1_holds : OMA.R_oeis_a262669_R1.H1 := by
  unfold OMA.R_oeis_a262669_R1.H1
  intro tot pairs long atLeastAverage n
  refine ⟨ha n, ?_, ?_⟩
  · rw [ha n, he n]
    exact split_le (pairsN n) (T n)
  · rw [ha n, he n, hc n, tri (pairsN n) (T n)]
    exact card_pairs n

end OMA.F1A262669

theorem OMA.solution : OMA.R_oeis_a262669_R1.H1 := OMA.F1A262669.H1_holds
