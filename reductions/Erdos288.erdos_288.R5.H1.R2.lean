import OMAReductions.R_Erdos288_erdos_288_R5

/-!
## A one-variable sieve for the singleton upper interval

Write L for lcm(1,...,b) and m for L/c. Splitting the lower sum at 2a
forces a-1 ≤ t = floor(2b/5). Thus the cleared sum over (t,b] determines
-m modulo the product P of the primes in (t,b], including primes which
can occur twice in the interval.

The partner lemma forces every prime above b/16 up to b to divide c
once b is large. H1 then implies m < P, so the positive residue s in H2
recovers m exactly. For smaller primes, retain a separate test on the
suffixes of their multiples. The product in H2 allows each prime to
choose its own cutoff, discarding the requirement of a common a.
-/

namespace OMA.R_Erdos288_erdos_288_R5_H1_R2

open Finset

/-- A prime product estimate. The logarithmic main terms divided by b
are 1 on the left and 15/16 + 3/5 on the right. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ b : ℕ, B < b →
    (Icc 1 b).lcm id <
      (∏ p ∈ (Ioc (b / 16) b).filter Nat.Prime, p) *
      (∏ p ∈ (Ioc (2 * b / 5) b).filter Nat.Prime, p)

/-- Only finitely many indices pass both the divisor test and the
independent local tests. All quantities are computed from b alone. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ b : ℕ,
    let t := 2 * b / 5
    let L := (Icc 1 b).lcm id
    let U := ∏ p ∈ (Ioc (b / 16) b).filter Nat.Prime, p
    let P := ∏ p ∈ (Ioc t b).filter Nat.Prime, p
    let s := P - (∑ x ∈ Ioc t b, L / x) % P
    U * s ∣ L →
    (∀ p : ℕ, p.Prime → p ≤ t →
      p ∣ ∏ j ∈ range (t / p + 1), (s + ∑ i ∈ Ioc j (b / p), L / (i * p))) →
    b ≤ B

/-- Bound the first a terms by the linear majorant from the parent,
and the remaining terms and the singleton by 1/(2a) each. -/
lemma cutoff {a b c N : ℕ} (ha : 1 ≤ a) (hab : 2 * a ≤ b) (hbc : b < c)
    (hs : (∑ x ∈ Icc a b, (x : ℚ)⁻¹) + (c : ℚ)⁻¹ = N) :
    a - 1 ≤ 2 * b / 5 := by
  have hpos := Erdos288.H_pos_nl2 a b ha (by omega)
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hc' : (2 : ℚ) * a < c := by exact_mod_cast (show 2 * a < c by omega)
  have hi : (c : ℚ)⁻¹ ≤ 1 / (2 * a : ℚ) := by
    rw [inv_eq_one_div]
    exact (one_div_lt_one_div_of_lt (by positivity) hc').le
  have hn : (1 : ℚ) ≤ N := by
    have hc0 : (0 : ℚ) < c := by linarith
    have hN : (0 : ℚ) < N := hs ▸ add_pos hpos (inv_pos.mpr hc0)
    exact_mod_cast (show 1 ≤ N from (by exact_mod_cast hN : 0 < N))
  have hfirst := Erdos288.sum_range_inv_le a ha a (by omega)
  have hlast := Erdos288.NL4W.Ico_sum_le (2 * a) (b + 1) (by omega)
  rw [Nat.cast_sub (by omega : 2 * a ≤ b + 1)] at hlast
  push_cast at hlast
  have he : Icc a b = Ico a (b + 1) := by
    ext x
    simp only [mem_Icc, mem_Ico]
    omega
  rw [he, ← sum_Ico_consecutive _ (show a ≤ 2 * a by omega) (by omega),
    sum_Ico_eq_sum_range _ a (2 * a), show 2 * a - a = a by omega] at hs
  have h : (1 : ℚ) ≤ a / (a : ℚ) - (a : ℚ) * (a - 1) / (4 * a ^ 2) +
      ((b : ℚ) + 1 - 2 * a) / (2 * a) + 1 / (2 * a) := by
    rw [← hs] at hn
    exact hn.trans (add_le_add (add_le_add hfirst hlast) hi)
  field_simp at h
  have h' : 5 * a ≤ 2 * b + 5 := by
    exact_mod_cast (show (5 : ℚ) * a ≤ 2 * b + 5 by linarith)
  omega

lemma primes_dvd {u b z : ℕ}
    (h : ∀ p : ℕ, p.Prime → u < p → p ≤ b → p ∣ z) :
    (∏ p ∈ (Ioc u b).filter Nat.Prime, p) ∣ z := by
  apply prod_dvd_of_isRelPrime
  · intro p hp q hq hne
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hne)
  · intro p hp
    obtain ⟨hp', hpr⟩ := mem_filter.mp hp
    exact h p hpr (mem_Ioc.mp hp').1 (mem_Ioc.mp hp').2

/-- A multiple in the lower interval always exists, even for primes below a. -/
lemma partners {a b c N : ℕ} (ha : 1 ≤ a) (hab : 2 * a ≤ b) (hbc : b < c)
    (hs : (∑ x ∈ Icc a b, (x : ℚ)⁻¹) + (c : ℚ)⁻¹ = N)
    (hb : 16 * (16 * (Icc 1 16).lcm id) < b) :
    (∏ p ∈ (Ioc (b / 16) b).filter Nat.Prime, p) ∣ c := by
  apply primes_dvd
  intro p hp hlo hhi
  have hx : ∃ x, a ≤ x ∧ x ≤ b ∧ p ∣ x := by
    by_cases h : a ≤ p
    · exact ⟨p, h, hhi, dvd_refl _⟩
    · have h1 := Nat.lt_mul_div_succ b hp.pos
      rw [Nat.mul_add, Nat.mul_one] at h1
      exact ⟨p * (b / p), by omega, Nat.mul_div_le b p, dvd_mul_right _ _⟩
  obtain ⟨y, hy, hy', hd, _⟩ := Erdos288.PLB.partner_lower_bound 16 a b c c N p
    ⟨ha, by omega, hbc, le_rfl, by simpa using hs⟩ hp (by omega) (by omega)
    (by simpa using hp.pos) hx
  exact (le_antisymm hy hy') ▸ hd

lemma entry_dvd {b x : ℕ} (hx : 0 < x) (hxb : x ≤ b) :
    x ∣ (Icc 1 b).lcm id :=
  dvd_lcm (f := id) (mem_Icc.mpr ⟨hx, hxb⟩)

lemma clear_sum {a b c N : ℕ} (ha : 1 ≤ a) (hbc : b < c)
    (hc : c = (∑ x ∈ Icc a b, (x : ℚ)⁻¹).den)
    (hs : (∑ x ∈ Icc a b, (x : ℚ)⁻¹) + (c : ℚ)⁻¹ = N) :
    let L := (Icc 1 b).lcm id
    ∃ m : ℕ, 0 < m ∧ L = c * m ∧ m + ∑ x ∈ Ioc (a - 1) b, L / x = L * N := by
  let L := (Icc 1 b).lcm id
  have hd : c ∣ L := by
    rw [hc]
    refine (Finset.Rat.den_sum_dvd_lcm_den _ _).trans (lcm_dvd ?_)
    intro x hx
    obtain ⟨h1, h2⟩ := mem_Icc.mp hx
    rw [Rat.inv_natCast_den, if_neg (by omega)]
    exact entry_dvd (by omega) h2
  have hc0 : 0 < c := by omega
  have hL : 0 < L := Erdos288.PLB.lcm_pos b
  refine ⟨L / c, Nat.div_pos (Nat.le_of_dvd hL hd) hc0, (Nat.mul_div_cancel' hd).symm, ?_⟩
  have he : Ioc (a - 1) b = Icc a b := by
    ext x
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [he]
  have hclear : (∑ x ∈ Icc a b, ((L / x : ℕ) : ℚ)) =
      (L : ℚ) * ∑ x ∈ Icc a b, (x : ℚ)⁻¹ := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    obtain ⟨h1, h2⟩ := mem_Icc.mp hx
    have hx0 : 0 < x := by omega
    rw [Nat.cast_div (entry_dvd hx0 h2) (by exact_mod_cast hx0.ne'), div_eq_mul_inv]
  have h : ((L / c : ℕ) : ℚ) + (∑ x ∈ Icc a b, ((L / x : ℕ) : ℚ)) = (L : ℚ) * N := by
    rw [hclear, Nat.cast_div hd (by exact_mod_cast hc0.ne'), div_eq_mul_inv,
      ← mul_add, add_comm, hs]
  exact_mod_cast h

lemma nonmultiple {b p x : ℕ} (hp : p.Prime) (hpb : p ≤ b)
    (hx : 0 < x) (hxb : x ≤ b) (hpx : ¬ p ∣ x) :
    p ∣ (Icc 1 b).lcm id / x := by
  have h := entry_dvd hp.pos hpb
  rw [← Nat.div_mul_cancel (entry_dvd hx hxb)] at h
  exact (hp.dvd_mul.mp h).resolve_right hpx

/-- The terms through t contribute zero modulo each prime in (t,b]. -/
lemma residue_dvd {r t b m N : ℕ} (hrt : r ≤ t) (htb : t ≤ b)
    (hs : m + ∑ x ∈ Ioc r b, (Icc 1 b).lcm id / x = (Icc 1 b).lcm id * N) :
    (∏ p ∈ (Ioc t b).filter Nat.Prime, p) ∣ m + ∑ x ∈ Ioc t b, (Icc 1 b).lcm id / x := by
  apply primes_dvd
  intro p hp htp hpb
  have hprefix : p ∣ ∑ x ∈ Ioc r t, (Icc 1 b).lcm id / x := by
    apply dvd_sum
    intro x hx
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hx
    exact nonmultiple hp hpb (by omega) (by omega)
      (fun hd => (Nat.le_of_dvd (by omega : 0 < x) hd).not_gt (by omega))
  apply (Nat.dvd_add_iff_left hprefix).mpr
  rw [add_assoc, add_comm (∑ x ∈ Ioc t b, _), sum_Ioc_consecutive _ hrt htb, hs]
  exact dvd_mul_of_dvd_left (entry_dvd hp.pos hpb) N

lemma positive_residue {P m A : ℕ} (hm : 0 < m) (hlt : m < P) (hd : P ∣ m + A) :
    P - A % P = m := by
  have h := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, Nat.mod_eq_of_lt hlt] at h
  have hr := Nat.mod_lt A (hm.trans hlt)
  have hle : P ≤ m + A % P := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h)
  rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)] at h
  omega

/-- Reindex the multiples of p by their cofactors. -/
lemma multiples_sum (r b p : ℕ) (hp : 0 < p) (f : ℕ → ℕ) :
    (∑ i ∈ Ioc (r / p) (b / p), f (i * p)) =
      ∑ x ∈ (Ioc r b).filter (fun x => p ∣ x), f x := by
  apply sum_bij (fun i _ => i * p)
  · intro i hi
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).mp h1,
      (Nat.le_div_iff_mul_le hp).mp h2⟩, dvd_mul_left p i⟩
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_right hp hij
  · intro x hx
    obtain ⟨hx', hd⟩ := mem_filter.mp hx
    refine ⟨x / p, ?_, Nat.div_mul_cancel hd⟩
    rw [mem_Ioc, Nat.div_lt_iff_lt_mul hp, Nat.le_div_iff_mul_le hp, Nat.div_mul_cancel hd]
    exact mem_Ioc.mp hx'
  · intro i _
    rfl

/-- At least one factor vanishes modulo p, namely the one indexed
by the actual number of omitted multiples of p. -/
lemma local_test {r t b m N p : ℕ} (hrt : r ≤ t) (htb : t ≤ b)
    (hs : m + ∑ x ∈ Ioc r b, (Icc 1 b).lcm id / x = (Icc 1 b).lcm id * N)
    (hp : p.Prime) (hpt : p ≤ t) :
    p ∣ ∏ j ∈ range (t / p + 1),
      (m + ∑ i ∈ Ioc j (b / p), (Icc 1 b).lcm id / (i * p)) := by
  have hj : r / p ∈ range (t / p + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hrt))
  refine dvd_trans ?_ (dvd_prod_of_mem _ hj)
  rw [multiples_sum r b p hp.pos (fun x => (Icc 1 b).lcm id / x)]
  have hpb := hpt.trans htb
  have hrest : p ∣ ∑ x ∈ (Ioc r b).filter (fun x => ¬ p ∣ x), (Icc 1 b).lcm id / x := by
    apply dvd_sum
    intro x hx
    obtain ⟨hx', hpx⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hx'
    exact nonmultiple hp hpb (by omega) h2 hpx
  apply (Nat.dvd_add_iff_left hrest).mpr
  rw [add_assoc, sum_filter_add_sum_filter_not, hs]
  exact dvd_mul_of_dvd_left (entry_dvd hp.pos hpb) N

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R5.H1 := by
  rintro ⟨B₁, hsize⟩ ⟨B₂, hsieve⟩
  refine ⟨B₁ + B₂ + 16 * (16 * (Icc 1 16).lcm id), ?_⟩
  intro a b c N ha hab hbc hc _ hs
  by_contra hlarge
  let t := 2 * b / 5
  let L := (Icc 1 b).lcm id
  let U := ∏ p ∈ (Ioc (b / 16) b).filter Nat.Prime, p
  let P := ∏ p ∈ (Ioc t b).filter Nat.Prime, p
  have hrt : a - 1 ≤ t := cutoff ha hab hbc hs
  have htb : t ≤ b := by unfold t; omega
  obtain ⟨m, hm, hL, hsum⟩ := clear_sum ha hbc hc hs
  have hU : U ∣ c := partners ha hab hbc hs (by omega)
  have hd : U * m ∣ L := by
    change L = c * m at hL
    rw [hL]
    exact mul_dvd_mul_right hU m
  have hmP : m < P := by
    have h1 : U * m ≤ L := Nat.le_of_dvd (Erdos288.PLB.lcm_pos b) hd
    have h2 : L < U * P := hsize b (by omega)
    by_contra! h
    exact h2.not_ge ((Nat.mul_le_mul_left U h).trans h1)
  have he := positive_residue hm hmP (residue_dvd hrt htb hsum)
  have hb : b ≤ B₂ := by
    apply hsieve b
    · rw [he]
      exact hd
    · rw [he]
      exact fun p hp hpt => local_test hrt htb hsum hp hpt
  omega

end OMA.R_Erdos288_erdos_288_R5_H1_R2
