import OMAReductions.R_oeis_a262985_R1_H2_R1

/-! Recover the positive preimage of a square totient in decreasing order of its
prime factors. All arithmetic is exact, including at the prime two. -/

namespace SquareTotientInversion

open OMA.R_oeis_a262985_R1_H2_R1 OMA.S_oeis_a262985

private theorem divides_value (y : ℕ) : y ∣ (y ^ 2).totient := by
  rw [square_totient]
  exact dvd_mul_right _ _

private theorem no_large_prime {u p : ℕ} (hp : p.Prime) (hu : 0 < u)
    (small : ∀ q ∈ u.primeFactors, q < p) : ¬ p ∣ (u ^ 2).totient := by
  have absent : ¬ p ∣ u := fun h => (lt_irrefl p) (small p (Nat.mem_primeFactors.mpr ⟨hp, h, hu.ne'⟩))
  rw [square_totient]
  intro h
  have ht := (hp.dvd_mul.mp h).resolve_left absent
  have productDiv := dvd_mul_of_dvd_left ht (∏ q ∈ u.primeFactors, q)
  rw [Nat.totient_mul_prod_primeFactors] at productDiv
  obtain ⟨q, inU, div⟩ := (hp.prime.dvd_finsetProd_iff _).mp ((hp.dvd_mul.mp productDiv).resolve_left absent)
  have pos := (Nat.prime_of_mem_primeFactors inU).two_le
  have le := Nat.le_of_dvd (show 0 < q - 1 by omega) div
  have := small q inU
  omega

private theorem split_value {p b u : ℕ} (hp : p.Prime) (hb : 0 < b) (cop : p.Coprime u) :
    ((p ^ b * u) ^ 2).totient = p ^ (2 * b - 1) * ((p - 1) * (u ^ 2).totient) := by
  rw [mul_pow, Nat.totient_mul (((cop.pow_left b).pow_left 2).pow_right 2),
    ← pow_mul, Nat.totient_prime_pow hp (by positivity)]
  rw [Nat.mul_comm b 2, Nat.mul_assoc]

theorem strip_inverse : H1 := by
  intro t ht
  let p := t.primeFactors.sup id
  let e := t.factorization p
  let r := t / p ^ e
  change ∀ y : ℕ, 0 < y → ((y ^ 2).totient = t ↔ Odd e ∧ (p - 1) ∣ r ∧
    ∃ u : ℕ, 0 < u ∧ (u ^ 2).totient = r / (p - 1) ∧ y = p ^ ((e + 1) / 2) * u)
  have top : p ∈ t.primeFactors := largest_mem ht
  have hp := Nat.prime_of_mem_primeFactors top
  have p_ge_two := hp.two_le
  have cap {q : ℕ} (qprime : q.Prime) (div : q ∣ t) : q ≤ p :=
    Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨qprime, div, by omega⟩)
  have splitT : p ^ e * r = t := Nat.ordProj_mul_ordCompl_eq_self t p
  intro y hy
  constructor
  · intro eq
    have yDiv : y ∣ t := eq ▸ divides_value y
    have py : p ∣ y := by
      by_contra notDividing
      have excluded := no_large_prime hp hy (fun q inY => by
        have le := cap (Nat.prime_of_mem_primeFactors inY) ((Nat.dvd_of_mem_primeFactors inY).trans yDiv)
        exact lt_of_le_of_ne le (fun same => notDividing (same ▸ Nat.dvd_of_mem_primeFactors inY)))
      exact excluded (eq ▸ Nat.dvd_of_mem_primeFactors top)
    let b := y.factorization p
    let u := y / p ^ b
    have splitY : p ^ b * u = y := Nat.ordProj_mul_ordCompl_eq_self y p
    have bpos : 0 < b := hp.factorization_pos_of_dvd hy.ne' py
    have upos : 0 < u := Nat.ordCompl_pos p hy.ne'
    have uDiv : u ∣ y := Nat.ordCompl_dvd y p
    have cop : p.Coprime u := Nat.coprime_ordCompl hp hy.ne'
    have maxU : ∀ q ∈ u.primeFactors, q < p := fun q hq =>
      lt_of_le_of_ne (cap (Nat.prime_of_mem_primeFactors hq) ((Nat.dvd_of_mem_primeFactors hq).trans (uDiv.trans yDiv)))
        (fun same => (hp.coprime_iff_not_dvd.mp cop) (same ▸ Nat.dvd_of_mem_primeFactors hq))
    have unit : ¬ p ∣ (p - 1) * (u ^ 2).totient := by
      intro h
      rcases hp.dvd_mul.mp h with h | h
      · have := Nat.le_of_dvd (show 0 < p - 1 by omega) h
        omega
      · exact no_large_prime hp upos maxU h
    have value : t = p ^ (2 * b - 1) * ((p - 1) * (u ^ 2).totient) := by
      simpa only [splitY, eq] using split_value hp bpos cop
    have exp : e = 2 * b - 1 := by
      change t.factorization p = _
      rw [value, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
        (Nat.mul_pos (by omega) (Nat.totient_pos.mpr (Nat.pow_pos upos))).ne']
      rw [Finsupp.add_apply, Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd unit, Nat.add_zero]
    have rest : r = (p - 1) * (u ^ 2).totient := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos (n := e))
      rw [splitT, exp]
      exact value
    refine ⟨⟨b - 1, by omega⟩, rest ▸ dvd_mul_right _ _, u, upos, ?_, ?_⟩
    · rw [rest, Nat.mul_div_cancel_left _ (by omega : 0 < p - 1)]
    · rw [show (e + 1) / 2 = b by omega]
      exact splitY.symm
  · rintro ⟨⟨j, hj⟩, div, u, hu, hval, rfl⟩
    have rform : r = (p - 1) * (u ^ 2).totient := by
      rw [hval, Nat.mul_div_cancel' div]
    have cop : p.Coprime u := hp.coprime_iff_not_dvd.mpr fun h =>
      (Nat.not_dvd_ordCompl hp (by omega : t ≠ 0)) (show p ∣ r from
        rform ▸ dvd_mul_of_dvd_right (h.trans (divides_value u)) (p - 1))
    have positive : 0 < (e + 1) / 2 := by omega
    rw [split_value hp positive cop, show 2 * ((e + 1) / 2) - 1 = e by omega, ← rform, splitT]

/-- The new residual and the prime power to multiply into the preimage. -/
def peel (t : ℕ) : ℕ × ℕ :=
  if t ≤ 1 then (t, 1) else
    let p := t.primeFactors.sup id
    let e := t.factorization p
    let r := t / p ^ e
    if Odd e ∧ (p - 1) ∣ r then (r / (p - 1), p ^ ((e + 1) / 2)) else (0, 1)

private theorem peel_spec (t y : ℕ) (hy : 0 < y) :
    (y ^ 2).totient = t ↔ ∃ u : ℕ, 0 < u ∧ (u ^ 2).totient = (peel t).1 ∧ y = (peel t).2 * u := by
  by_cases small : t ≤ 1
  · simp [peel, small, hy]
  let p := t.primeFactors.sup id
  let e := t.factorization p
  let r := t / p ^ e
  have large : 1 < t := by omega
  have form : peel t = if Odd e ∧ (p - 1) ∣ r then (r / (p - 1), p ^ ((e + 1) / 2)) else (0, 1) := by
    simp only [peel, if_neg small, p, e, r]
  rw [strip_inverse t large y hy, form]
  change (Odd e ∧ (p - 1) ∣ r ∧ _) ↔ _
  by_cases good : Odd e ∧ (p - 1) ∣ r
  · rw [if_pos good]
    exact ⟨fun a => a.2.2, fun a => ⟨good.1, good.2, a⟩⟩
  · rw [if_neg good]
    constructor
    · exact fun a => (good ⟨a.1, a.2.1⟩).elim
    · rintro ⟨u, hu, bad, _⟩
      exact ((Nat.totient_pos.mpr (Nat.pow_pos hu (n := 2))).ne' bad).elim

theorem peel_half {t : ℕ} (ht : 1 < t) : (peel t).1 ≤ t / 2 := by
  have member := largest_mem ht
  let p := t.primeFactors.sup id
  have hp : p.Prime := Nat.prime_of_mem_primeFactors member
  have exp : 0 < t.factorization p := hp.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors member)
  have scale : 2 ≤ p ^ (t.factorization p) := hp.two_le.trans (Nat.le_self_pow exp.ne' p)
  simp only [peel, if_neg (show ¬ t ≤ 1 by omega)]
  split
  · exact (Nat.div_le_self _ _).trans (Nat.div_le_div_left scale (by decide : 0 < 2))
  · exact Nat.zero_le _

/-- Zero signals failure. On positive input in the image the function returns the unique `y`. -/
def recover : ℕ → ℕ → ℕ
  | 0, t => if t = 1 then 1 else 0
  | fuel + 1, t => (peel t).2 * recover fuel (peel t).1

theorem recover_iff (fuel t y : ℕ) (size : t < 2 ^ (fuel + 1)) (hy : 0 < y) :
    (y ^ 2).totient = t ↔ recover fuel t = y := by
  induction fuel generalizing t y with
  | zero =>
    have st : t = 0 ∨ t = 1 := by norm_num at size; omega
    rcases st with rfl | rfl
    · simp [recover, hy.ne', hy.ne]
    · constructor
      · intro eq
        have := le_square_totient hy
        simp [recover, show y = 1 by omega]
      · intro eq
        have : y = 1 := by simpa [recover, eq_comm] using eq
        simp [this]
  | succ m ih =>
    have bound : (peel t).1 < 2 ^ (m + 1) := by
      by_cases ht : 1 < t
      · have := peel_half ht
        rw [pow_succ _ (m + 1)] at size
        omega
      · simp [peel, show t ≤ 1 by omega]
        have h : 0 < 2 ^ m := by positivity
        rw [pow_succ]
        omega
    rw [peel_spec t y hy]
    constructor
    · rintro ⟨u, hu, val, rfl⟩
      rw [recover, (ih _ _ bound hu).mp val]
    · intro eq
      change (peel t).2 * recover m (peel t).1 = y at eq
      have pos : 0 < recover m (peel t).1 := by
        by_contra! hz
        rw [Nat.le_zero.mp hz, Nat.mul_zero] at eq
        omega
      exact ⟨_, pos, (ih _ _ bound pos).mpr rfl, eq.symm⟩

private theorem log_budget (t : ℕ) : t < 2 ^ (t.log2 + 1) := by
  rw [Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) t

theorem unique_positive {u v t : ℕ} (hu : 0 < u) (hv : 0 < v)
    (a : (u ^ 2).totient = t) (b : (v ^ 2).totient = t) : u = v := by
  exact ((recover_iff _ _ _ (log_budget t) hu).mp a).symm.trans
    ((recover_iff _ _ _ (log_budget t) hv).mp b)

theorem recover_positive (fuel t : ℕ) :
    0 < recover fuel t ↔ ((fun s => (peel s).1)^[fuel]) t = 1 := by
  induction fuel generalizing t with
  | zero => by_cases h : t = 1 <;> simp [recover, h]
  | succ m ih =>
    have pos : 0 < (peel t).2 := by
      by_cases small : t ≤ 1
      · simp [peel, small]
      · have hp := (Nat.prime_of_mem_primeFactors (largest_mem (show 1 < t by omega))).pos
        simp only [peel, if_neg small]
        split <;> dsimp <;> positivity
    rw [recover, Function.iterate_succ_apply, ← ih]
    exact ⟨fun h => Nat.pos_of_mul_pos_left h, fun h => Nat.mul_pos pos h⟩

theorem membership (t : ℕ) :
    ((fun s => (peel s).1)^[t.log2]) t = 1 ↔ ∃ y : ℕ, 0 < y ∧ (y ^ 2).totient = t := by
  rw [← recover_positive]
  constructor
  · intro pos
    exact ⟨_, pos, (recover_iff _ _ _ (log_budget t) pos).mpr rfl⟩
  · rintro ⟨y, hy, eq⟩
    exact ((recover_iff _ _ _ (log_budget t) hy).mp eq).symm ▸ hy

/-- Exact count by pairs of shifts. A successful residual represents exactly one `y`. -/
theorem count_by_shifts (n : ℕ) :
    let offset (x z : ℕ) := 2 ^ x + z * (z + 1) / 2
    a n = {q : ℕ × ℕ | 0 < q.1 ∧ 0 < q.2 ∧ offset q.1 q.2 < n ∧
      let t := n - offset q.1 q.2
      0 < recover t.log2 t}.ncard := by
  let offset (x z : ℕ) := 2 ^ x + z * (z + 1) / 2
  change {v : ℕ × ℕ × ℕ | P n v.1 v.2.1 v.2.2}.ncard = _
  apply Set.ncard_congr (fun v _ => (v.1, v.2.2))
  · rintro ⟨x, y, z⟩ ⟨hx, hy, hz, eq⟩
    dsimp only at hx hy hz eq ⊢
    have pos := Nat.totient_pos.mpr (Nat.pow_pos hy (n := 2))
    have res : (y ^ 2).totient = n - offset x z := by dsimp [offset]; omega
    have val := (recover_iff _ _ _ (log_budget _) hy).mp res
    refine ⟨hx, hz, ?_, ?_⟩
    · dsimp [offset]; omega
    · exact val.symm ▸ hy
  · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ ⟨hx, hy, hz, eq⟩ ⟨hx', hy', hz', eq'⟩ pair
    dsimp only at *
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
    have same : (y ^ 2).totient = (y'^2).totient := by omega
    have yEq := unique_positive hy hy' same rfl
    simp [yEq]
  · rintro ⟨x, z⟩ ⟨hx, hz, under, hit⟩
    let t := n - offset x z
    let y := recover t.log2 t
    have pos : 0 < y := hit
    have val : (y ^ 2).totient = t := (recover_iff _ _ _ (log_budget t) pos).mpr rfl
    refine ⟨(x, y, z), ⟨hx, pos, hz, ?_⟩, rfl⟩
    change 2 ^ x + (y ^ 2).totient + z * (z + 1) / 2 = n
    change offset x z < n at under
    dsimp only [t, offset] at val under
    omega

/-- Immediately above each shifted triangular number, at least `⌊√z⌋` different
integers have a representation with the fixed exponent one. -/
theorem occupied_band (z : ℕ) (hz : 0 < z) :
    let start := 2 + z * (z + 1) / 2
    z.sqrt ≤ {n : ℕ | start < n ∧ n ≤ start + z ∧ 0 < a n}.ncard := by
  let start := 2 + z * (z + 1) / 2
  let targets := {n : ℕ | start < n ∧ n ≤ start + z ∧ 0 < a n}
  have fit (y : ℕ) (hy : y ∈ Set.Icc 1 z.sqrt) : start + (y ^ 2).totient ∈ targets := by
    have pos : 0 < y := hy.1
    have bounded := (Nat.totient_le (y ^ 2)).trans (Nat.le_sqrt'.mp hy.2)
    have ty := Nat.totient_pos.mpr (Nat.pow_pos pos (n := 2))
    refine ⟨by omega, by omega, present (x := 1) (y := y) (z := z) ⟨by decide, pos, hz, ?_⟩⟩
    dsimp [start]
    omega
  have hit := Set.ncard_le_ncard_of_injOn (s := Set.Icc 1 z.sqrt) (t := targets)
    (fun y => start + (y ^ 2).totient) fit
    (fun u hu v hv eq => unique_positive hu.1 hv.1 rfl (Nat.add_left_cancel eq).symm)
    ((Set.finite_Iic (start + z)).subset fun _ hn => hn.2.1)
  simpa [targets, start] using hit

end SquareTotientInversion

theorem OMA.solution : OMA.R_oeis_a262985_R1_H2_R1.H1 := SquareTotientInversion.strip_inverse
