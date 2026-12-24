import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H4_R1_H3_R1

-- Credit: @para1lel

/-!
The divisors of 26325 have subset sums covering [12,10000].
For each new prime power, write a target sum in base p. Choose the units
from the original divisors and multiply the inductive representation of
the quotient by p. The units cannot overlap this scaled set. The bound
on n ensures that each new radix is small enough for the preceding interval.

The excess is at most 10000 times the product of the four large prime
powers by the geometric sum bound. Deficiency of 26325 * 509 * p forces
p ≥ 1000. The size bound then limits the exponent of 509 to at most two.
If it is two, each remaining prime has exponent one. Reduction modulo 3
excludes excess 2, and divisor pairs represent 4, 6, 8 and 10.
-/

namespace DoubleTail

open Finset ArithmeticFunction

private def Covers (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 12 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 48) : List ℕ :=
  [[3,9], [13], [1,13], [15], [1,15], [1,3,13],
    [3,15], [1,3,15], [5,15], [1,5,15], [9,13], [1,9,13],
    [9,15], [25], [1,25], [3,9,15], [3,25], [1,3,25],
    [5,25], [1,5,25], [1,3,13,15], [3,5,25], [9,25], [1,9,25],
    [3,5,13,15], [3,9,25], [13,25], [1,13,25], [15,25], [1,15,25],
    [1,3,13,25], [3,15,25], [1,3,15,25], [5,15,25], [1,5,15,25], [9,13,25],
    [1,9,13,25], [9,15,25], [1,9,15,25], [1,3,9,13,25], [3,9,15,25], [13,15,25],
    [1,13,15,25], [1,5,9,15,25], [3,13,15,25], [1,3,13,15,25], [5,13,15,25], [1,5,13,15,25]][i.val]!

private lemma seed_cover : Covers 26325 25 59 := by
  have check : ∀ i : Fin 48, (seed i).Nodup ∧
      (∀ d ∈ seed i, d ∣ 26325 ∧ d ≤ 25) ∧ (seed i).sum = i.val + 12 := by
    decide +kernel
  intro t hlo hhi
  let i : Fin 48 := ⟨t - 12, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]
  exact Nat.sub_add_cancel hlo

private lemma extend {m cap hi : ℕ} (h : Covers m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 11 ≤ hi) : Covers m a (hi + a) := by
  intro t hlo hhi
  by_cases ht : t ≤ hi
  · obtain ⟨s, hd, hs⟩ := h t hlo ht
    exact ⟨s, fun d hds => ⟨(hd d hds).1, (hd d hds).2.trans ha.2.1.le⟩, hs⟩
  obtain ⟨s, hd, hs⟩ := h (t - a) (by omega) (by omega)
  have hnot : a ∉ s := fun hm => ha.2.1.not_ge (hd a hm).2
  refine ⟨insert a s, ?_, ?_⟩
  · intro d hds
    rcases mem_insert.mp hds with rfl | hm
    · exact ⟨ha.1, le_rfl⟩
    · exact ⟨(hd d hm).1, (hd d hm).2.trans ha.2.1.le⟩
  · rw [sum_insert hnot, hs]
    omega

private lemma base_cover : Covers 26325 5265 10000 := by
  have h := extend seed_cover 45 (by decide)
  have h := extend h 81 (by decide)
  have h := extend h 135 (by decide)
  have h := extend h 225 (by decide)
  have h := extend h 405 (by decide)
  have h := extend h 675 (by decide)
  have h := extend h 1053 (by decide)
  have h := extend h 2025 (by decide)
  have h := extend h 2925 (by decide)
  have h := extend h 5265 (by decide)
  exact fun t hl hu => h t hl (le_trans hu (by decide))

private lemma scale {m cap hi p : ℕ} (h : Covers m cap hi) (hp : 0 < p)
    (hpm : ¬ p ∣ m) (hb : 12 * p + 12 ≤ hi) (e : ℕ) :
    Covers (m * p ^ e) (cap * p ^ e) (hi * p ^ e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    intro t hlo hhi
    have lift {d : ℕ} (hd : d ∣ m ∧ d ≤ cap) : d ∣ m * p ^ e * p ∧ d ≤ cap * p ^ e * p :=
      ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd.1 _) _,
        (hd.2.trans (Nat.le_mul_of_pos_right _ (pow_pos hp e))).trans
          (Nat.le_mul_of_pos_right _ hp)⟩
    by_cases hsmall : t ≤ hi
    · obtain ⟨s, hd, hs⟩ := h t hlo hsmall
      exact ⟨s, fun d hds => lift (hd d hds), hs⟩
    have hlo' : 12 ≤ (t - 12) / p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    have hhi' : (t - 12) / p ≤ hi * p ^ e :=
      Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans (by omega)) hp
    have hr := Nat.mod_lt (t - 12) hp
    obtain ⟨s, hd, hs⟩ := h ((t - 12) % p + 12) (by omega) (by omega)
    obtain ⟨u, hu, hv⟩ := ih ((t - 12) / p) hlo' hhi'
    have hdisj : Disjoint s (u.image (· * p)) := by
      refine disjoint_left.mpr fun d hds hdu => ?_
      obtain ⟨a, _, rfl⟩ := mem_image.mp hdu
      exact hpm (dvd_trans (dvd_mul_left _ _) (hd _ hds).1)
    refine ⟨s ∪ u.image (· * p), ?_, ?_⟩
    · intro d hds
      rcases mem_union.mp hds with hm | hm
      · exact lift (hd d hm)
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hm
      exact ⟨Nat.mul_dvd_mul_right (hu a ha).1 p, Nat.mul_le_mul_right p (hu a ha).2⟩
    · rw [sum_union hdisj, sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hp hab),
        ← sum_mul, hv, hs, mul_comm]
      have := Nat.mod_add_div (t - 12) p
      omega

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private lemma sigma_mul {a b x y : ℕ} (h : a.Coprime b) (ha : sigma 1 a = x)
    (hb : sigma 1 b = y) : sigma 1 (a * b) = x * y := by
  rw [isMultiplicative_sigma.map_mul_of_coprime h, ha, hb]

private lemma sigma_base : sigma 1 26325 = 52514 := by
  have h₁ : sigma 1 (3 ^ 4) = 121 :=
    (sigma_one_apply_prime_pow (i := 4) (by decide : Nat.Prime 3)).trans (by decide)
  have h₂ : sigma 1 (5 ^ 2) = 31 :=
    (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 5)).trans (by decide)
  have h₃ := sigma_mul (by decide : Nat.Coprime 81 25) h₁ h₂
  have h₄ := sigma_mul (by decide : Nat.Coprime 2025 13) h₃ (sigma_prime (by decide))
  exact h₄

private lemma coprime_base {p : ℕ} (hp : p.Prime) (pl : 509 ≤ p) :
    p.Coprime 26325 := by
  apply hp.coprime_iff_not_dvd.mpr
  change ¬p ∣ 81 * 25 * 13
  simp only [hp.dvd_mul]
  intro h
  rcases h with (h | h) | h <;> exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private lemma represented_excess {n t : ℕ} (hn : n.Weird) (h : sigma 1 n = 2 * n + t)
    {s : Finset ℕ} (hd : s ⊆ n.properDivisors) (hs : ∑ d ∈ s, d = t) : False := by
  apply hn.2
  refine ⟨hn.1.pos, n.properDivisors \ s, sdiff_subset, ?_⟩
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  have := sum_sdiff (f := fun d => d) hd
  omega

private lemma upper_one {p : ℕ} (hp : p.Prime) (pl : 509 ≤ p) (e : ℕ) :
    100 * sigma 1 (p ^ e) ≤ 101 * p ^ e := by
  have bound : sigma 1 (p ^ e) * (p - 1) ≤ p ^ e * p := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_le, pow_succ]
    exact Nat.sub_le _ _
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < p - 1)
  have coeff : 100 * p ≤ 101 * (p - 1) := by omega
  calc
    _ = 100 * (sigma 1 (p ^ e) * (p - 1)) := by ring
    _ ≤ 100 * (p ^ e * p) := Nat.mul_le_mul_left _ bound
    _ = 100 * p * p ^ e := by ring
    _ ≤ 101 * (p - 1) * p ^ e := Nat.mul_le_mul_right _ coeff
    _ = _ := by ring

private lemma upper {a b c d A B C D : ℕ}
    (ha : 100 * A ≤ 101 * a) (hb : 100 * B ≤ 101 * b)
    (hc : 100 * C ≤ 101 * c) (hd : 100 * D ≤ 101 * d) :
    52514 * A * B * C * D ≤ 2 * (26325 * a * b * c * d) + 10000 * a * b * c * d := by
  have aux := Nat.mul_le_mul (Nat.mul_le_mul ha hb) (Nat.mul_le_mul hc hd)
  linarith only [aux, Nat.zero_le (a * b * c * d)]

private lemma cutoff {p n : ℕ} (hp : p.Prime) (pl : 511 ≤ p)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hdiv : 26325 * 509 * p ∣ n) (hlt : 26325 * 509 * p < n) : 1000 ≤ p := by
  have h₁ := sigma_mul (by decide : Nat.Coprime 26325 509) sigma_base
    (sigma_prime (by norm_num : Nat.Prime 509))
  have cp := (coprime_base hp (by omega)).mul_right
    ((Nat.coprime_primes hp (by norm_num : Nat.Prime 509)).mpr (by omega))
  have h₂ := sigma_mul cp.symm h₁ (sigma_prime hp)
  have h₃ := hd _ (Nat.mem_properDivisors.mpr ⟨hdiv, hlt⟩)
  unfold Nat.Deficient at h₃
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h₂
  omega

private lemma exponent_bounds {e p q r i j k : ℕ}
    (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (pl : 1000 ≤ p) (pq : p < q) (qr : q < r)
    (hn : 26325 * 509 ^ e * p ^ i * q ^ j * r ^ k < 10 ^ 21) :
    e = 1 ∨ e = 2 ∧ i = 1 ∧ j = 1 ∧ k = 1 := by
  by_cases ee : e = 1
  · exact .inl ee
  have hb : 26325 * 509 ^ e * 1000 ^ (i + j + k) < 10 ^ 21 := by
    rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left pl i)) (Nat.pow_le_pow_left (by omega : 1000 ≤ q) j))
        (Nat.pow_le_pow_left (by omega : 1000 ≤ r) k)) hn
  have eu : e ≤ 2 := by
    by_contra! h
    exact (by decide : ¬26325 * 509 ^ 3 * 1000 ^ 3 < 10 ^ 21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))
        (Nat.pow_le_pow_right (by decide) (by omega))) hb)
  have tu : i + j + k ≤ 3 := by
    by_contra! h
    exact (by decide : ¬26325 * 509 ^ 2 * 1000 ^ 4 < 10 ^ 21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.pow_le_pow_right (by decide) h)) hb)
  omega

private lemma residue_prime {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    (p + 1) % 3 = 0 ∨ (p + 1) % 3 = 2 := by
  have : ¬3 ∣ p := by rw [Nat.dvd_prime hp]; omega
  omega

private lemma residue {e p q r i j k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pl : 511 ≤ p) (pq : p < q) (qr : q < r)
    (hexp : e = 1 ∨ e = 2 ∧ i = 1 ∧ j = 1 ∧ k = 1) :
    52514 * sigma 1 (509 ^ e) * sigma 1 (p ^ i) * sigma 1 (q ^ j) * sigma 1 (r ^ k) % 3 ≠ 2 := by
  have h509 : Nat.Prime 509 := by norm_num
  rcases hexp with rfl | ⟨rfl, rfl, rfl, rfl⟩
  · have h : 3 ∣ 52514 * sigma 1 (509 ^ 1) * sigma 1 (p ^ i) * sigma 1 (q ^ j) * sigma 1 (r ^ k) := by
      rw [pow_one, sigma_prime h509]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
    omega
  · have hs : sigma 1 (509 ^ 2) = 259591 :=
      (sigma_one_apply_prime_pow (i := 2) h509).trans (by decide)
    rw [hs, pow_one, pow_one, pow_one, sigma_prime hp, sigma_prime hq, sigma_prime hr,
      Nat.mul_mod, Nat.mul_mod _ (q + 1), Nat.mul_mod _ (p + 1)]
    rcases residue_prime hp (by omega) with hp' | hp' <;>
      rcases residue_prime hq (by omega) with hq' | hq' <;>
      rcases residue_prime hr (by omega) with hr' | hr' <;> rw [hp', hq', hr'] <;> decide

private lemma contradict_weird {a b c d A B C D : ℕ}
    (ha : 100 * A ≤ 101 * a) (hb : 100 * B ≤ 101 * b)
    (hc : 100 * C ≤ 101 * c) (hd : 100 * D ≤ 101 * d)
    (hne : 52514 * A * B * C * D % 3 ≠ 2)
    (hpos : 0 < a * b * c * d)
    (hcover : Covers (26325 * a * b * c * d) (5265 * a * b * c * d) (10000 * a * b * c * d))
    (hsig : sigma 1 (26325 * a * b * c * d) = 52514 * A * B * C * D)
    (hw : (26325 * a * b * c * d).Weird) : False := by
  have hlu : 5265 * a * b * c * d < 26325 * a * b * c * d := by
    simpa only [mul_assoc] using Nat.mul_lt_mul_of_pos_right (by decide : 5265 < 26325) hpos
  have ha' : 26325 * a * b * c * d < ∑ x ∈ (26325 * a * b * c * d).properDivisors, x := hw.1
  obtain ⟨t, ht, he⟩ : ∃ t : ℕ, 0 < t ∧
      52514 * A * B * C * D = 2 * (26325 * a * b * c * d) + t := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsig
    exact ⟨52514 * A * B * C * D - 2 * (26325 * a * b * c * d), by omega, by omega⟩
  have tu : t ≤ 10000 * a * b * c * d := by
    have := upper ha hb hc hd
    omega
  by_cases hl : 12 ≤ t
  · obtain ⟨s, hdiv, hs⟩ := hcover t hl tu
    apply represented_excess hw (hsig.trans he) _ hs
    intro x hx
    exact Nat.mem_properDivisors.mpr ⟨(hdiv x hx).1, (hdiv x hx).2.trans_lt hlu⟩
  have even : 2 ∣ 52514 * A * B * C * D :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide) _) _) _) _
  have three : 3 ∣ 2 * (26325 * a * b * c * d) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide) _) _) _) _) _
  have rep : ∃ x y : ℕ, x < y ∧ x ∣ 26325 ∧ y ∣ 26325 ∧ y ≤ 9 ∧ x + y = t := by
    have : t = 4 ∨ t = 6 ∨ t = 8 ∨ t = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact ⟨1, 3, by decide⟩
    · exact ⟨1, 5, by decide⟩
    · exact ⟨3, 5, by decide⟩
    · exact ⟨1, 9, by decide⟩
  obtain ⟨x, y, xy, hx, hy, yl, hsum⟩ := rep
  have hlarge : 9 < 26325 * a * b * c * d := by
    have := Nat.le_mul_of_pos_right 26325 hpos
    simp only [← mul_assoc] at this
    omega
  have proper (z : ℕ) (h : z ∣ 26325) (hl : z ≤ 9) :
      z ∈ (26325 * a * b * c * d).properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨?_, hl.trans_lt hlarge⟩
    simpa only [mul_assoc] using dvd_mul_of_dvd_left h (a*b*c*d)
  apply represented_excess hw (hsig.trans he) (s := {x, y})
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact proper _ hx (by omega)
    · exact proper _ hy yl
  · simpa only [sum_insert (show x ∉ ({y} : Finset ℕ) by simpa using xy.ne), sum_singleton]
      using hsum

private lemma size_bounds {a b c d p q r : ℕ}
    (ha : 509 ≤ a) (hb : p ≤ b) (hc : q ≤ c) (hd : r ≤ d)
    (pl : 511 ≤ p) (pq : p < q) (qr : q < r)
    (hn : 26325 * a * b * c * d < 10 ^ 21) :
    q < 410000 ∧ r < 400000000 := by
  have lower {w x y z : ℕ} (hw : w ≤ a) (hx : x ≤ b) (hy : y ≤ c) (hz : z ≤ d) :
      26325 * w * x * y * z < 10 ^ 21 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 26325 hw) hx) hy) hz) hn
  have mb : 511 ≤ b := pl.trans hb
  have mc : 511 ≤ c := (pl.trans pq.le).trans hc
  have md : 511 ≤ d := ((pl.trans pq.le).trans qr.le).trans hd
  constructor
  · by_contra! h
    exact (by decide : ¬ 26325 * 509 * 511 * 410000 * 410000 < 10 ^ 21)
      (lower ha mb (h.trans hc) ((h.trans qr.le).trans hd))
  · by_contra! h
    exact (by decide : ¬ 26325 * 509 * 511 * 511 * 400000000 < 10 ^ 21)
      (lower ha mb mc (h.trans hd))

private lemma radix_bounds {a b c p q r : ℕ}
    (ha : 509 ≤ a) (hb : 511 ≤ b) (hc : 511 ≤ c)
    (pq : p < q) (qh : q < 410000) (rh : r < 400000000) :
    12 * p + 12 ≤ 10000 * a ∧ 12 * q + 12 ≤ 10000 * a * b ∧
      12 * r + 12 ≤ 10000 * a * b * c := by
  have hb' := Nat.mul_le_mul (Nat.mul_le_mul_left 10000 ha) hb
  have hc' := Nat.mul_le_mul hb' hc
  omega

private lemma exclude {e i j k p q r : ℕ}
    (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pl : 511 ≤ p) (pq : p < q) (qr : q < r)
    (hn : 26325 * 509 ^ e * p ^ i * q ^ j * r ^ k < 10 ^ 21)
    (hw : (26325 * 509 ^ e * p ^ i * q ^ j * r ^ k).Weird)
    (hd : ∀ d ∈ (26325 * 509 ^ e * p ^ i * q ^ j * r ^ k).properDivisors, d.Deficient) : False := by
  have hb : Nat.Prime 509 := by norm_num
  have ha := Nat.le_self_pow (by omega : e ≠ 0) 509
  have pi' := Nat.le_self_pow hi.ne' p
  have qj := Nat.le_self_pow hj.ne' q
  have rk := Nat.le_self_pow hk.ne' r
  have pp : 1000 ≤ p := by
    apply cutoff hp pl hd
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul
        (Nat.mul_dvd_mul_left _ (dvd_pow_self 509 (by omega : e ≠ 0)))
          (dvd_pow_self p hi.ne')) _) _
    · have hp₀ : 0 < p := hp.pos
      have hq₀ : 0 < q := hq.pos
      have hr₀ : 0 < r := hr.pos
      have h₁ := Nat.mul_le_mul (Nat.mul_le_mul_left 26325 ha) pi'
      have h₂ : 1 < q ^ j * r ^ k := lt_of_lt_of_le (by omega : 1 < q ^ j)
        (Nat.le_mul_of_pos_right _ (by positivity))
      rw [mul_assoc _ (q ^ j) _]
      exact h₁.trans_lt (lt_mul_of_one_lt_right (by positivity) h₂)
  have hexp := exponent_bounds he hi hj hk pp pq qr hn
  obtain ⟨qh, rh⟩ := size_bounds ha pi' qj rk pl pq qr hn
  obtain ⟨bp, bq, br⟩ := radix_bounds ha (pl.trans pi') ((pl.trans pq.le).trans qj) pq qh rh
  have pb : 509 < p := by omega
  have qb := pb.trans pq
  have rb := qb.trans qr
  have cb := coprime_base hb le_rfl
  have cp := (coprime_base hp pb.le).mul_right (((Nat.coprime_primes hp hb).mpr pb.ne').pow_right e)
  have cq := ((coprime_base hq qb.le).mul_right (((Nat.coprime_primes hq hb).mpr qb.ne').pow_right e)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((coprime_base hr rb.le).mul_right (((Nat.coprime_primes hr hb).mpr rb.ne').pow_right e)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
      (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  have cov₁ := scale base_cover hb.pos (hb.coprime_iff_not_dvd.mp cb) (by decide) e
  have cov₂ := scale cov₁ hp.pos (hp.coprime_iff_not_dvd.mp cp) bp i
  have cov₃ := scale cov₂ hq.pos (hq.coprime_iff_not_dvd.mp cq) bq j
  have cov₄ := scale cov₃ hr.pos (hr.coprime_iff_not_dvd.mp cr) br k
  have sig₁ := sigma_mul (cb.pow_left e).symm sigma_base rfl
  have sig₂ := sigma_mul (cp.pow_left i).symm sig₁ rfl
  have sig₃ := sigma_mul (cq.pow_left j).symm sig₂ rfl
  have sig₄ := sigma_mul (cr.pow_left k).symm sig₃ rfl
  exact contradict_weird (upper_one hb le_rfl e) (upper_one hp pb.le i)
    (upper_one hq qb.le j) (upper_one hr rb.le k) (residue hp hq hr pl pq qr hexp)
    (by have := hp.pos; have := hq.pos; have := hr.pos; positivity) cov₄ sig₄ hw

end DoubleTail

open DoubleTail

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H4_R1_H3_R1.H2 := by
  intro xs ys h _
  obtain ⟨slot, hy, hl⟩ := h
  obtain ⟨⟨p, i⟩, ⟨q, j⟩, ⟨r, k⟩, rfl⟩ := List.length_eq_three.mp hl
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨pl, _, hp, _, hi, pq, _, hq, _, hj, qr, _, hr, _, hk, _⟩ := hy
  obtain ⟨⟨a, u⟩, xs, ha, s₁, rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨b, v⟩, xs, hb, s₂, rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨c, w⟩, xs, hc, s₃, rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain ⟨⟨d, e⟩, xs, hd, s₄, rfl⟩ := List.forall₂_cons_left_iff.mp s₃
  have hx := List.forall₂_nil_left_iff.mp s₄
  obtain rfl := hx
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = b := hb.2.1
  obtain rfl : 13 = c := hc.2.1
  obtain rfl : 509 = d := hd.2.1
  obtain rfl : 4 = u := ha.2.2.2 rfl
  obtain rfl : 2 = v := hb.2.2.2 rfl
  obtain rfl : 1 = w := hc.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = 26325 * 509 ^ e * p ^ i * q ^ j * r ^ k := by
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hd.2.2.1 hi hj hk hp hq hr pl (by omega) (by omega) hn hw hdef

