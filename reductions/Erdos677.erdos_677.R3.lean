import FormalConjectures.ErdosProblems.«677»

/-!
# Erdős 677, one candidate per gap and residue

Credit: @aptimass. The prime-power extraction argument follows MacChan1203's endpoint notes.

Write P(n,k) for the product of the block and T for the LCM of 1 through k−1.
Appending the last entry multiplies P/LCM by the gcd of that entry with the LCM
of the preceding distances. Consequently P/LCM is an explicit product of gcds
and depends only on the starting residue modulo T.

Fix the gap d and the lower starting residue r. Let a and b be these gcd products
for the lower and upper blocks. A collision requires a < b and a P(n+d,k) = b P(n,k).
The product difference gives (b−a)(n+d+1) ≤ bkd. In that finite range, let z be
the greatest integer x satisfying b x^k ≤ a (x+d)^k. Comparing individual factors
of the blocks shows n+1 ≤ z < n+k. Since T ≥ k−1, rounding z−1 down to residue r
recovers n. This computation uses only powers and the residue table.

H1 asks for the resulting single product test when a divides b. H2 covers
nonintegral ratios. Lengths one and two have no admissible residue pairs.
-/

namespace OMA.R_Erdos677_erdos_677_R3
open Finset

private theorem weight_step (r j : ℕ) :
    (∏ i ∈ range (j + 1), (r + i + 1).gcd (lcmInterval 0 i)) = (∏ i ∈ range j, (r + i + 1).gcd (lcmInterval 0 i)) * (r + j + 1).gcd (lcmInterval 0 j) :=
  prod_range_succ ..

private theorem interval_succ (n k : ℕ) :
    lcmInterval n (k + 1) = Nat.lcm (n + k + 1) (lcmInterval n k) := by
  have h : Ioc n (n + (k + 1)) = insert (n + k + 1) (Ioc n (n + k)) := by
    ext i
    simp only [mem_Ioc, mem_insert]
    omega
  simp only [lcmInterval, h, lcm_insert, id_eq]
  rfl

private theorem primePower_lcm {p e a b : ℕ} (hp : p.Prime)
    (h : p ^ e ∣ Nat.lcm a b) : p ^ e ∣ a ∨ p ^ e ∣ b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha hb), Nat.factorization_lcm ha hb,
    Finsupp.sup_apply, le_sup_iff] at h
  exact h.imp (hp.pow_dvd_iff_le_factorization ha).mpr (hp.pow_dvd_iff_le_factorization hb).mpr

private theorem extract_power {p e : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (h : p ^ e ∣ s.lcm id) : p ^ e ∣ 1 ∨ ∃ y ∈ s, p ^ e ∣ y := by
  induction s using Finset.induction_on with
  | empty => left; simpa using h
  | insert a s _ ih =>
    rw [Finset.lcm_insert] at h
    rcases primePower_lcm hp h with ha | hs
    · exact Or.inr ⟨a, mem_insert_self .., ha⟩
    · rcases ih hs with h1 | ⟨b, hb, hpb⟩
      · exact Or.inl h1
      · exact Or.inr ⟨b, mem_insert_of_mem hb, hpb⟩

/-- Reflection about x sends (a,a + j] onto (b,b + j] when x=a + b + j + 1. -/
private theorem reflected_gcd_dvd (a b j : ℕ) :
    (a + b + j + 1).gcd (lcmInterval a j) ∣ (a + b + j + 1).gcd (lcmInterval b j) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).2
  intro p e hp hd
  obtain ⟨hx, hl⟩ := Nat.dvd_gcd_iff.mp hd
  apply Nat.dvd_gcd hx
  rcases extract_power hp (Ioc a (a + j)) hl with h | ⟨y, hy, hpy⟩
  · exact h.trans (one_dvd _)
  · obtain ⟨hy1, hy2⟩ := mem_Ioc.mp hy
    have hm : a + b + j + 1 - y ∈ Ioc b (b + j) := mem_Ioc.mpr ⟨by omega, by omega⟩
    exact (Nat.dvd_sub hx hpy).trans (Finset.dvd_lcm (f := id) hm)

theorem gcd_endpoint (n j : ℕ) :
    (n + j + 1).gcd (lcmInterval n j) = (n + j + 1).gcd (lcmInterval 0 j) := by
  exact Nat.dvd_antisymm (by simpa using reflected_gcd_dvd n 0 j)
    (by simpa using reflected_gcd_dvd 0 n j)

theorem product_eq (n k : ℕ) :
    (n + 1).ascFactorial k = (∏ i ∈ range k, (n + i + 1).gcd (lcmInterval 0 i)) * lcmInterval n k := by
  induction k with
  | zero => simp [lcmInterval]
  | succ j ih =>
    rw [Nat.ascFactorial_succ, ih, weight_step, interval_succ, ← gcd_endpoint]
    have hh := Nat.gcd_mul_lcm (n + j + 1) (lcmInterval n j)
    rw [show n + 1 + j = n + j + 1 by omega]
    calc
      _ = (∏ i ∈ range j, (n + i + 1).gcd (lcmInterval 0 i)) * ((n + j + 1) * lcmInterval n j) := by ring
      _ = _ := by rw [← hh]; ring

private theorem period_dvd {a b : ℕ} (hab : a ≤ b) : lcmInterval 0 a ∣ lcmInterval 0 b := by
  unfold lcmInterval
  apply Finset.lcm_dvd
  intro x hx
  exact Finset.dvd_lcm (s := Ioc 0 (0 + b)) (f := id)
    (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, (mem_Ioc.mp hx).2.trans (by omega)⟩)

theorem weight_congr {n r k : ℕ} (h : n ≡ r [MOD lcmInterval 0 (k - 1)]) :
    (∏ i ∈ range k, (n + i + 1).gcd (lcmInterval 0 i)) = (∏ i ∈ range k, (r + i + 1).gcd (lcmInterval 0 i)) := by
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [Nat.add_one_sub_one] at h
    have prev := ih (h.of_dvd (period_dvd (Nat.sub_le j 1)))
    simp only [weight_step, prev]
    rw [((h.add_right j).add_right 1).gcd_eq]

private theorem product_strict {n m k : ℕ} (hnm : n < m) (hk : 0 < k) : (n + 1).ascFactorial k < (m + 1).ascFactorial k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]
  exact Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.ascFactorial_le _ (by omega)) (Nat.ascFactorial_pos m j)

/-- A product - difference bound, retaining the smallest upper - block factor. -/
private theorem difference_bound (n d k : ℕ) :
    (n + d + 1) * (n + d + 1).ascFactorial k ≤ (n + d + 1) * (n + 1).ascFactorial k + k * d * (n + d + 1).ascFactorial k := by
  induction k with
  | zero => simp
  | succ j ih =>
    have hmono : (n + 1).ascFactorial j ≤ (n + d + 1).ascFactorial j := Nat.ascFactorial_le _ (by omega)
    have hsmall : (n + d + 1) * (n + 1).ascFactorial j ≤ (n + d + 1 + j) * (n + d + 1).ascFactorial j :=
      Nat.mul_le_mul (by omega) hmono
    have hstep := Nat.mul_le_mul_left (n + d + 1 + j) ih
    have herr := Nat.mul_le_mul_left d hsmall
    rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]
    nlinarith only [hstep, herr]

/-- A collision at ratio b / a gives a bound linear in the gap. -/
theorem start_bound {a b n d k : ℕ} (hab : a < b)
    (he : a * (n + d + 1).ascFactorial k = b * (n + 1).ascFactorial k) :
    (b - a) * (n + d + 1) ≤ b * k * d := by
  have hh := Nat.mul_le_mul_left b (difference_bound n d k)
  have he' := congrArg ((n + d + 1) * ·) he
  have hc : b - a + a = b := Nat.sub_add_cancel hab.le
  apply Nat.le_of_mul_le_mul_right (c := (n + d + 1).ascFactorial k) _ (Nat.ascFactorial_pos ..)
  nlinarith only [hh, he', congrArg (fun t => t * (n + d + 1) * (n + d + 1).ascFactorial k) hc]

/-- Endpoint ratios bracket the ratio of the two block products. -/
private theorem endpoint_low (n d k : ℕ) :
    (n + d + 1).ascFactorial k * (n + 1) ^ k ≤ (n + 1).ascFactorial k * (n + 1 + d) ^ k := by
  have hh (i : ℕ) : (n + d + 1 + i) * (n + 1) ≤ (n + 1 + i) * (n + 1 + d) := by
    nlinarith only [Nat.zero_le (i * d)]
  simpa [prod_mul_distrib, Nat.ascFactorial_eq_prod_range]
    using (prod_le_prod' (s := range k) (fun i _ => hh i))

private theorem endpoint_high {n d k z : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hz : n + k ≤ z) :
    (n + 1).ascFactorial k * (z + d) ^ k < (n + d + 1).ascFactorial k * z ^ k := by
  have hh (i : ℕ) (hi : i ∈ range k) : (n + 1 + i) * (z + d) ≤ (n + d + 1 + i) * z := by
    have hi' := mem_range.mp hi
    nlinarith only [Nat.mul_le_mul_right d (show n + 1 + i ≤ z by omega)]
  have h0 : (n + 1 + 0) * (z + d) < (n + d + 1 + 0) * z := by
    nlinarith only [Nat.mul_lt_mul_of_pos_right (show n + 1 < z by omega) hd]
  have hh' := Finset.prod_lt_prod (s := range k)
    (f := fun i => (n + 1 + i) * (z + d)) (g := fun i => (n + d + 1 + i) * z)
    (fun i _ => Nat.mul_pos (by omega) (by omega)) hh ⟨0, mem_range.mpr (by omega), h0⟩
  simpa [prod_mul_distrib, Nat.ascFactorial_eq_prod_range] using hh'

theorem cutoff_band {a b n d k : ℕ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (hk : 2 ≤ k) (he : a * (n + d + 1).ascFactorial k = b * (n + 1).ascFactorial k) :
    let z := Nat.findGreatest (fun x : ℕ => b * x ^ k ≤ a * (x + d) ^ k) (b * k * d / (b - a))
    n + 1 ≤ z ∧ z < n + k := by
  have hbound := start_bound hab he
  have hnb : n + 1 ≤ b * k * d / (b - a) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < b - a)).2
    calc
      (n + 1) * (b - a) ≤ (n + d + 1) * (b - a) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := Nat.mul_comm ..
      _ ≤ _ := hbound
  have hlo := Nat.mul_le_mul_left a (endpoint_low n d k)
  have hgood : b * (n + 1) ^ k ≤ a * (n + 1 + d) ^ k := by
    apply Nat.le_of_mul_le_mul_right (c := (n + 1).ascFactorial k) _ (Nat.ascFactorial_pos ..)
    nlinarith only [hlo, congrArg (· * (n + 1) ^ k) he]
  refine ⟨Nat.le_findGreatest hnb hgood, ?_⟩
  let z := Nat.findGreatest (fun x : ℕ => b * x ^ k ≤ a * (x + d) ^ k) (b * k * d / (b - a))
  have hz : b * z ^ k ≤ a * (z + d) ^ k :=
    Nat.findGreatest_spec (P := fun x => b * x ^ k ≤ a * (x + d) ^ k) hnb hgood
  by_contra! h
  have hhi := Nat.mul_lt_mul_of_pos_left (endpoint_high (z := z) hk hd h) ha
  nlinarith only [hhi, Nat.mul_le_mul_right ((n + 1).ascFactorial k) hz, congrArg (· * z ^ k) he]

private theorem period_pos (j : ℕ) : 0 < lcmInterval 0 j := by
  unfold lcmInterval
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro y hy
  exact (mem_Ioc.mp hy).1.ne'

private theorem le_period {j : ℕ} (hj : 0 < j) : j ≤ lcmInterval 0 j := by
  exact Nat.le_of_dvd (period_pos j)
    (Finset.dvd_lcm (s := Ioc 0 (0 + j)) (f := id) (mem_Ioc.mpr ⟨hj, by omega⟩))

/-- Recover the only possible start from the cutoff and its known residue. -/
theorem recover_start {a b n d k : ℕ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (hk : 2 ≤ k) (he : a * (n + d + 1).ascFactorial k = b * (n + 1).ascFactorial k) :
    let u := Nat.findGreatest (fun x : ℕ => b * x ^ k ≤ a * (x + d) ^ k) (b * k * d / (b - a)) - 1
    let t := lcmInterval 0 (k - 1)
    u - ((u - n % t) % t) = n := by
  obtain ⟨hl, hr⟩ := cutoff_band ha hab hd hk he
  let u := Nat.findGreatest (fun x : ℕ => b * x ^ k ≤ a * (x + d) ^ k) (b * k * d / (b - a)) - 1
  let t := lcmInterval 0 (k - 1)
  change u - (u - n % t) % t = n
  have hn : n ≤ u := by dsimp [u]; omega
  have hspan : u - n < t := by
    have := le_period (j := k - 1) (by omega)
    dsimp [u,t]
    omega
  have hmod : (u - n % t) % t = u - n := by
    have hn' := Nat.mod_add_div n t
    rw [show u - n % t = (u - n) + t * (n / t) by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hspan]
  omega

/-- Integral coefficient ratios. The two products are evaluated at the reconstructed start. -/
def H1 : Prop :=
  ∀ k d r : ℕ, 3 ≤ k → k ≤ d →
    let t := lcmInterval 0 (k - 1)
    let a := ∏ i ∈ range k, (r + i + 1).gcd (lcmInterval 0 i)
    let b := ∏ i ∈ range k, ((r + d) % t + i + 1).gcd (lcmInterval 0 i)
    let u := Nat.findGreatest (fun x : ℕ => b * x ^ k ≤ a * (x + d) ^ k) (b * k * d / (b - a)) - 1
    let n := u - ((u - r) % t)
    r < t → a < b → a ∣ b → n % t = r → u + 1 < n + k →
      (n + d + 1).ascFactorial k ≠ (b / a) * (n + 1).ascFactorial k

/-- Nonintegral coefficient ratios. -/
def H2 : Prop :=
  ∀ k d r : ℕ, 3 ≤ k → k ≤ d →
    let t := lcmInterval 0 (k - 1)
    let a := ∏ i ∈ range k, (r + i + 1).gcd (lcmInterval 0 i)
    let b := ∏ i ∈ range k, ((r + d) % t + i + 1).gcd (lcmInterval 0 i)
    let u := Nat.findGreatest (fun x : ℕ => b * x ^ k ≤ a * (x + d) ^ k) (b * k * d / (b - a)) - 1
    let n := u - ((u - r) % t)
    r < t → a < b → ¬ a ∣ b → n % t = r → u + 1 < n + k →
      a * (n + d + 1).ascFactorial k ≠ b * (n + 1).ascFactorial k

theorem main : H1 → H2 → type_of% @Erdos677.erdos_677 := by
  intro h1 h2 m n k hk hm heq
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ m by omega)
  have hkd : k ≤ d := by omega
  let t := lcmInterval 0 (k - 1)
  let r := n % t
  let a := ∏ i ∈ range k, (r + i + 1).gcd (lcmInterval 0 i)
  let b := ∏ i ∈ range k, ((r + d) % t + i + 1).gcd (lcmInterval 0 i)
  have wa : a = (∏ i ∈ range k, (n + i + 1).gcd (lcmInterval 0 i)) := weight_congr (Nat.mod_modEq ..)
  have wb : b = (∏ i ∈ range k, (n + d + i + 1).gcd (lcmInterval 0 i)) := by
    apply weight_congr
    exact (Nat.mod_modEq ..).trans ((Nat.mod_modEq n t).add_right d)
  have pa := product_eq n k
  have pb := product_eq (n + d) k
  rw [← wa] at pa
  rw [← wb, heq] at pb
  have ha : 0 < a := by
    have := Nat.ascFactorial_pos n k
    rw [pa] at this
    exact Nat.pos_of_mul_pos_right this
  have he : a * (n + d + 1).ascFactorial k = b * (n + 1).ascFactorial k := by
    rw [pa, pb]
    ring
  have hab : a < b := by
    by_contra! hle
    have hlt := Nat.mul_lt_mul_of_pos_left (product_strict (n := n) (m := n + d) (by omega) hk) ha
    have hle' := Nat.mul_le_mul_right ((n + 1).ascFactorial k) hle
    omega
  have hk3 : 3 ≤ k := by
    by_contra! hh
    have ht : t = 1 := by
      change lcmInterval 0 (k - 1) = 1
      interval_cases k <;> decide
    simp [a, b, r, ht, Nat.mod_one] at hab
  have hr : r < t := Nat.mod_lt _ (period_pos _)
  have hrec := recover_start ha hab (by omega) (by omega) he
  let u := Nat.findGreatest (fun x : ℕ => b * x ^ k ≤ a * (x + d) ^ k) (b * k * d / (b - a)) - 1
  change u - ((u - r) % t) = n at hrec
  let x := u - ((u - r) % t)
  have hx : x = n := hrec
  have hband := cutoff_band ha hab (by omega) (by omega) he
  have hclose : u + 1 < n + k := by dsimp [u]; omega
  by_cases hdiv : a ∣ b
  · have h := h1 k d r hk3 hkd
    change r < t → a < b → a ∣ b → x % t = r → u + 1 < x + k →
      (x + d + 1).ascFactorial k ≠ b / a * (x + 1).ascFactorial k at h
    rw [hx] at h
    apply h hr hab hdiv rfl hclose
    apply Nat.mul_left_cancel ha
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' hdiv]
    exact he
  · have h := h2 k d r hk3 hkd
    change r < t → a < b → ¬ a ∣ b → x % t = r → u + 1 < x + k →
      a * (x + d + 1).ascFactorial k ≠ b * (x + 1).ascFactorial k at h
    rw [hx] at h
    exact h hr hab hdiv rfl hclose he

end OMA.R_Erdos677_erdos_677_R3
