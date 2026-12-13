import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1

-- Credit: @para1lel

/-
For leading primes 89, 101 and 103, lift the seed interval of divisor sums for 2475,
reserving digits prime to each new radix. When the last prime is too
large, deficiency before adjoining it bounds the excess. For an excess
in the three gaps, use congruences and weighted arithmetic-geometric
mean inequalities to bound exponent patterns, then certify the remaining
products by congruence and discriminant tests.
-/

namespace SmallLeads

open Finset ArithmeticFunction

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 23 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 80) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [9], [1,9], [11], [1,11], [1,3,9], [3,11], [15],
    [1,15], [1,5,11], [3,15], [1,3,15], [5,15], [1,5,15], [], [3,5,15], [9,15], [25], [1,25],
    [1,11,15], [3,25], [1,3,25], [5,25], [1,5,25], [1,5,11,15], [33], [1,33], [1,9,25], [3,33],
    [1,3,33], [5,33], [1,5,33], [15,25], [3,5,33], [9,33], [1,9,33], [11,33], [1,11,33], [1,3,9,33],
    [3,11,33], [15,33], [1,15,33], [1,5,11,33], [3,15,33], [1,3,15,33], [5,15,33], [1,5,15,33],
    [1,3,11,15,25], [3,5,15,33], [9,15,33], [25,33], [1,25,33], [1,11,15,33], [3,25,33], [1,3,25,33],
    [5,25,33], [1,5,25,33], [1,5,11,15,33], [3,5,25,33], [9,25,33], [1,9,25,33], [11,25,33],
    [1,11,25,33], [1,3,9,25,33], [3,11,25,33], [15,25,33], [1,15,25,33], [1,5,11,25,33], [3,15,25,33],
    [1,3,15,25,33], [5,15,25,33], [1,5,15,25,33]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 79) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 22) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 2475 ∧ d ≤ 33) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 80, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 22) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 2475 ∧ d ≤ 33) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 80 := ⟨t, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i hg
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]

private lemma extend {m cap hi : ℕ} (h : Limited m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 22 ≤ hi) : Limited m a (hi + a) := by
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

private def Represents (m t : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m) ∧ ∑ d ∈ s, d = t

private def Covers (m hi : ℕ) : Prop :=
  ∀ t : ℕ, 23 ≤ t → t ≤ hi → Represents m t

private lemma base_cover : Covers 2475 2200 := by
  have h : Limited 2475 33 79 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 45 (by decide)
  have h := extend h 55 (by decide)
  have h := extend h 75 (by decide)
  have h := extend h 99 (by decide)
  have h := extend h 165 (by decide)
  have h := extend h 225 (by decide)
  have h := extend h 275 (by decide)
  have h := extend h 495 (by decide)
  have h := extend h 825 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 2475 ∣ m) (ht : t ≤ 79) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 22) :
    Represents m t := by
  obtain ⟨s, hd, hs⟩ := seed_cover t ht hg
  exact ⟨s, fun d hds => (hd d hds).1.trans hm, hs⟩

private lemma combine {m v p x y : ℕ} (hp : 0 < p) (hv : v ∣ m) (hvp : ¬p ∣ v)
    (hx : Represents v x) (hy : Represents m y) : Represents (m*p) (x+p*y) := by
  obtain ⟨s, hd, hs⟩ := hx
  obtain ⟨u, hu, ht⟩ := hy
  have hdisj : Disjoint s (u.image (· * p)) := by
    refine disjoint_left.mpr fun d hds hdu => ?_
    obtain ⟨a, _, rfl⟩ := mem_image.mp hdu
    exact hvp (dvd_trans (dvd_mul_left _ _) (hd _ hds))
  refine ⟨s ∪ u.image (· * p), ?_, ?_⟩
  · intro d hds
    rcases mem_union.mp hds with hm | hm
    · exact dvd_mul_of_dvd_left ((hd d hm).trans hv) _
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hm
    exact Nat.mul_dvd_mul_right (hu a ha) p
  · rw [sum_union hdisj, sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hp hab),
      ← sum_mul, ht, hs, mul_comm y]

private def Digits (p m : ℕ) : Prop :=
  ∀ t : ℕ, ∃ d, d ≤ 20 ∧ d % p = t % p ∧ Represents m d

private lemma digits_five : Digits 5 99 := by
  let f : Fin 5 → List ℕ := fun i => [[],[1],[1,11],[3],[1,3]][i.val]!
  have h : ∀ i : Fin 5, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 99) ∧
      (f i).sum ≤ 20 ∧ (f i).sum % 5 = i.val := by decide +kernel
  intro t
  let i : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits_eleven : Digits 11 225 := by
  let f : Fin 11 → List ℕ := fun i =>
    [[],[1],[1,3,9],[3],[1,3],[5],[1,5],[3,15],[3,5],[9],[1,9]][i.val]!
  have h : ∀ i : Fin 11, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 225) ∧
      (f i).sum ≤ 20 ∧ (f i).sum % 11 = i.val := by decide +kernel
  intro t
  let i : Fin 11 := ⟨t % 11, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 23*p + 20 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    obtain ⟨d,dl,de,ds⟩ := hd t
    obtain ⟨u,he⟩ := (Nat.modEq_iff_dvd' (by omega : d ≤ t)).mp de
    have ht : d + p*u = t := by omega
    have low : 23 ≤ u := Nat.le_of_mul_le_mul_left (by rw [mul_comm p 23]; omega) hp
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    rw [← ht]
    exact combine hp (dvd_mul_of_dvd_left hv _) hvp ds (ih u low high)

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 2475 ∣ m)
    (hp : 0 < p) (hm' : ¬ p ∣ m) (hl : 2*p + 23 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    let u := (t-23)/p
    let d := (t-23)%p + 23
    have hd : d < p+23 := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
    have ld : 23 ≤ d := by unfold d; omega
    have ht : d + p*u = t := by
      unfold d u
      have := Nat.mod_add_div (t-23) p
      omega
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 7 ∧ w ≠ 22) :
        Represents (m*p^e) w := by
      by_cases low : 23 ≤ w
      · exact ih w low (hw.trans high)
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 7 ∧ u ≠ 22
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · have he : d+p+p*(u-1) = t := by
        rw [Nat.mul_sub, mul_one]
        have : p ≤ p*u := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d+p) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by omega))

private def Good (m : ℕ) := ∃ hi, Covers m hi ∧ 9 * hi = 8 * m

private lemma Good.mul {m p : ℕ} (h : Good m) (hm : 2475 ∣ m) (hp : 0 < p)
    (hpm : ¬ p ∣ m) (hl : 9*(2*p + 23) ≤ 8*m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hi,h,he⟩ := h
  refine ⟨hi*p^e, scale h hm hp hpm (by omega) e, ?_⟩
  rw [← mul_assoc, he, mul_assoc]

private def core (x b c e : ℕ) := 9 * 5^b * 11^c * x^e

private lemma prefix_dvd {x a b c d e f : ℕ} (ab : a ≤ b) (cd : c ≤ d) (ef : e ≤ f) :
    core x a c e ∣ core x b d f :=
  Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ ab))
    (Nat.pow_dvd_pow _ cd)) (Nat.pow_dvd_pow _ ef)

private lemma prefix_good {x b c e : ℕ} (hx : x.Prime) (xl : 89 ≤ x) (xu : x ≤ 700) (hb : 2 ≤ b) (hc : 1 ≤ c) : Good (core x b c e) := by
  have h₁ := scale_initial base_cover (by decide : 0 < 5) digits_five (by decide) (by decide)
    (by decide) (b-2)
  have h₂ := scale_initial h₁ (by decide : 0 < 11) digits_eleven
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 23*11+20 ≤ 2200) (Nat.le_mul_of_pos_right _ (by positivity))) (c-1)
  have hm : 2475 * 5^(b-2) * 11^(c-1) = 9 * 5^b * 11^c := by
    have h₅ : 5^b = 5^2*5^(b-2) := by rw [← pow_add, Nat.add_sub_of_le hb]
    have h₁₁ : 11^c = 11^1*11^(c-1) := by rw [← pow_add, Nat.add_sub_of_le hc]
    rw [h₅,h₁₁]; ring
  rw [hm] at h₂
  have good : Good (9 * 5^b * 11^c) := ⟨_,h₂,by rw [← hm]; ring⟩
  have hd : 2475 ∣ 9*5^b*11^c := by
    rw [← hm]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hl := Nat.le_of_dvd (by positivity) hd
  apply good.mul hd hx.pos _ (by omega) e
  simp only [hx.dvd_mul]
  rintro ((h|h)|h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hx.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hx.dvd_of_dvd_pow h)

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private lemma sigma_mul {a b x y : ℕ} (h : a.Coprime b) (ha : sigma 1 a = x)
    (hb : sigma 1 b = y) : sigma 1 (a * b) = x * y := by
  rw [isMultiplicative_sigma.map_mul_of_coprime h, ha, hb]

private lemma represented_excess {n t : ℕ} (hn : n.Weird) (h : sigma 1 n = 2 * n + t)
    {s : Finset ℕ} (hd : s ⊆ n.properDivisors) (hs : ∑ d ∈ s, d = t) : False := by
  apply hn.2
  refine ⟨hn.1.pos, n.properDivisors \ s, sdiff_subset, ?_⟩
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  have := sum_sdiff (f := fun d => d) hd
  omega

private lemma upper_one {p : ℕ} (hp : p.Prime) (u : ℕ) (pl : u + 1 ≤ p) (e : ℕ) :
    u * sigma 1 (p ^ e) ≤ (u+1) * p ^ e := by
  have bound : sigma 1 (p ^ e) * (p - 1) ≤ p ^ e * p := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_le, pow_succ]
    exact Nat.sub_le _ _
  apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hp.one_lt)
  have coeff : u * p ≤ (u+1) * (p - 1) := by
    have : p - 1 + 1 = p := by omega
    nlinarith [congrArg (fun x => u*x) this]
  calc
    _ = u * (sigma 1 (p ^ e) * (p - 1)) := by ring
    _ ≤ u * (p ^ e * p) := Nat.mul_le_mul_left _ bound
    _ = u * p * p ^ e := by ring
    _ ≤ (u+1) * (p - 1) * p ^ e := Nat.mul_le_mul_right _ coeff
    _ = _ := by ring

private lemma prefix_coprime {p x : ℕ} (xl : 89 ≤ x) (hp : p.Prime) (hl : x < p) (b c e : ℕ) :
    p.Coprime (core x b c e) := by
  apply hp.coprime_iff_not_dvd.mpr
  unfold core
  simp only [hp.dvd_mul]
  rintro (((h | h) | h) | h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)

private lemma sigma_prefix {x : ℕ} (hx : x.Prime) (xl : 89 ≤ x) (b c e : ℕ) : sigma 1 (core x b c e) =
    13 * sigma 1 (5^b) * sigma 1 (11^c) * sigma 1 (x^e) := by
  have hs : sigma 1 9 = 13 :=
    (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 3)).trans (by decide)
  have hb := sigma_mul ((by decide : Nat.Coprime 9 5).pow_right b) hs rfl
  have hc := sigma_mul (((by decide : Nat.Coprime 9 11).mul_left
    ((by decide : Nat.Coprime 5 11).pow_left b)).pow_right c) hb rfl
  apply sigma_mul _ hc rfl
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply hx.coprime_iff_not_dvd.mpr
  simp only [hx.dvd_mul]
  rintro ((h|h)|h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hx.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hx.dvd_of_dvd_pow h)

private lemma sig5_2 : sigma 1 (5^2) = 31 :=
  (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 5)).trans (by decide)

private lemma sig5_3 : sigma 1 (5^3) = 156 :=
  (sigma_one_apply_prime_pow (i := 3) (by decide : Nat.Prime 5)).trans (by decide)

private lemma sig11_1 : sigma 1 (11^1) = 12 :=
  (sigma_one_apply_prime_pow (i := 1) (by decide : Nat.Prime 11)).trans (by decide)

private lemma sig11_2 : sigma 1 (11^2) = 133 :=
  (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 11)).trans (by decide)

private lemma deficient_bound {n x : ℕ} (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hx : x ∣ n) (lt : x < n) : sigma 1 x < 2*x := by
  have hs : ∑ i ∈ x.properDivisors, i < x := hd x (Nat.mem_properDivisors.mpr ⟨hx,lt⟩)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma prefix_bound {x a b c d e f p q r : ℕ}
    (hx : x.Prime) (xl : 89 ≤ x) (hp : p.Prime) (pl : x < p) (hq : 1 < q) (hr : 0 < r)
    {i : ℕ} (hi : 0 < i)
    (hd : ∀ u ∈ (core x b d f * p^i * q * r).properDivisors, u.Deficient)
    (ab : a ≤ b) (cd : c ≤ d) (ef : e ≤ f) :
    13 * sigma 1 (5^a) * sigma 1 (11^c) * sigma 1 (x^e) * (p+1) < 2 * core x a c e * p := by
  have hdiv := Nat.mul_dvd_mul (prefix_dvd (x := x) ab cd ef) (dvd_pow_self p hi.ne')
  have ha : 0 < core x b d f * p^i := by have := hp.pos; have := hx.pos; unfold core; positivity
  have hl : core x a c e * p < core x b d f * p^i * q * r := lt_of_le_of_lt (Nat.le_of_dvd ha hdiv)
    (lt_of_lt_of_le (lt_mul_of_one_lt_right ha hq) (Nat.le_mul_of_pos_right _ hr))
  have hs := deficient_bound hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv _) _) hl
  rw [sigma_mul (prefix_coprime xl hp pl a c e).symm (sigma_prefix hx xl a c e) (sigma_prime hp),
    ← mul_assoc] at hs
  exact hs

private lemma lower_size {x a b c d e f p q r i j k : ℕ}
    (xl : 89 ≤ x) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (pq : p < q) (qr : q < r)
    (hn : core x b d f * p^i * q^j * r^k < 10^21) (ab : a ≤ b) (cd : c ≤ d) (ef : e ≤ f)
    {w : ℕ} (hx : w ≤ p) : core x a c e * w * w * w < 10^21 := by
  have hl := Nat.le_of_dvd (by unfold core; positivity) (prefix_dvd (x := x) ab cd ef)
  exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hl
    (hx.trans (Nat.le_self_pow hi.ne' _))) ((hx.trans pq.le).trans (Nat.le_self_pow hj.ne' _)))
      (((hx.trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' _))) hn

private lemma last {m r k t : ℕ} (hgood : Good m) (hm : 2475 ∣ m)
    (hbig : 1700000000 ≤ m) (hr : r.Prime) (hrm : r.Coprime m) (hk : 0 < k)
    (hn : m*r^k < 10^21) (hd : ∀ u ∈ (m*r^k).properDivisors, u.Deficient)
    (hm3 : m < 47800000000 → 3 ∣ sigma 1 m)
    (he : sigma 1 (m*r^k) = 2*(m*r^k)+t) (ht : 23 ≤ t)
    (hbound : 9*t ≤ 8*(m*r^k)) : Represents (m*r^k) t := by
  by_cases hl : 9*(2*r+23) ≤ 8*m
  · obtain ⟨hi,h,hh⟩ := hgood.mul hm hr.pos (hr.coprime_iff_not_dvd.mp hrm) hl k
    exact h t ht (by omega)
  have rl : 700000000 ≤ r := by omega
  have mm : m < 47800000000 := by
    by_contra! ml
    exact (by decide : ¬47800000000*21000000000 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul ml ((by omega : 21000000000 ≤ r).trans (Nat.le_self_pow hk.ne' r))) hn)
  have k1 : k = 1 := by
    by_contra h
    have h' : 2 ≤ k := by omega
    exact (by decide : ¬1700000000*700000000^2 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul hbig ((Nat.pow_le_pow_left rl 2).trans
        (Nat.pow_le_pow_right hr.pos h'))) hn)
  subst k
  rw [pow_one] at hd he ⊢
  have ms := deficient_bound hd (dvd_mul_right m r)
    (lt_mul_of_one_lt_right (by omega) hr.one_lt)
  have md : 3 ∣ m := (by decide : 3 ∣ 2475).trans hm
  have md' := hm3 mm
  have more : sigma 1 m + 3 ≤ 2*m := by omega
  rw [isMultiplicative_sigma.map_mul_of_coprime hrm.symm, sigma_prime hr] at he
  have ht' := Nat.mul_le_mul_right r more
  obtain ⟨hi,h,hh⟩ := hgood
  exact (h t ht (by linarith only [he, ht', ms, hl, hbig, hh])).lift (dvd_mul_right _ _)

private lemma first_two {x b c e p q r i j k t : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 89 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : core x b c e * p^i * q^j * r^k < 10^21) (ht : 0 < t)
    (h : sigma 1 (core x b c e) * sigma 1 (p^i) * sigma 1 (q^j) * sigma 1 (r^k) =
      2 * (core x b c e * p^i * q^j * r^k) + t) :
    x ≤ 700 ∧ 9*(2*p+23) ≤ 8 * core x b c e := by
  have xu : x ≤ 700 := by
    by_contra! hh
    have hu := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (upper_one (by decide : Nat.Prime 5) 4 le_rfl b)
        (upper_one (by decide : Nat.Prime 11) 10 le_rfl c))
      (upper_one hx 700 hh e)) (upper_one hp 700 (by omega) i))
      (upper_one hq 700 (by omega) j)) (upper_one hr 700 (by omega) k)
    rw [sigma_prefix hx xl,core] at h
    linarith only [hu,h,ht,Nat.zero_le (5^b*11^c*x^e*p^i*q^j*r^k)]
  refine ⟨xu,?_⟩
  by_cases hc' : 2 ≤ c
  · have m : 331650 ≤ core x b c e := by
      have hd := Nat.le_of_dvd (by unfold core; positivity) (prefix_dvd (x := x) hb hc' he)
      simp only [core,pow_one] at hd ⊢
      omega
    have ph : p < 144500 := by
      by_contra! ph
      exact (by decide : ¬331650*144500*144500*144500 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul m ph) ph) ph)
          (lower_size xl hi hj hk pq qr hn le_rfl le_rfl le_rfl le_rfl))
    omega
  have h₁ : c = 1 := by omega
  subst c
  have ml := Nat.le_of_dvd (by unfold core; positivity) (prefix_dvd (x := x) hb le_rfl he (c := 1))
  rw [sigma_prefix hx xl, sig11_1, core] at h
  simp only [core,pow_one] at ml ⊢
  have h₅ := upper_one (by decide : Nat.Prime 5) 4 le_rfl b
  by_contra! hh
  have hu := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₅
    (upper_one hx 88 xl e)) (upper_one hp 50000 (by omega) i))
    (upper_one hq 50000 (by omega) j)) (upper_one hr 50000 (by omega) k)
  linarith only [hu,h,ht,Nat.zero_le (5^b*x^e*p^i*q^j*r^k)]

private lemma cover_large {x b c e p q r i j k t : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 89 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (bound : 2 ≤ c → b = 2 ∧ 160 ≤ p)
    (hn : core x b c e * p^i * q^j * r^k < 10^21)
    (hd : ∀ u ∈ (core x b c e * p^i * q^j * r^k).properDivisors, u.Deficient)
    (ht : 23 ≤ t) (hs : sigma 1 (core x b c e * p^i * q^j * r^k) =
      2*(core x b c e * p^i * q^j * r^k)+t)
    (h : sigma 1 (core x b c e) * sigma 1 (p^i) * sigma 1 (q^j) * sigma 1 (r^k) =
      2 * (core x b c e * p^i * q^j * r^k) + t)
    (hu : 9*t ≤ 8*(core x b c e * p^i * q^j * r^k)) :
    Represents (core x b c e * p^i * q^j * r^k) t := by
  obtain ⟨xu,sp⟩ := first_two hb hc he hi hj hk hx hp hq hr xl xp pq qr hn (by omega) h
  have h2475 : 2475 ∣ core x b c e := by
    have hd := prefix_dvd (x := x) hb hc (Nat.zero_le e)
    rw [show core x 2 1 0 = 2475 by unfold core; rw [pow_zero]; rfl] at hd
    exact hd
  have mp : 0 < core x b c e := by unfold core; positivity
  have hm : 220275 ≤ core x b c e := by
    have h₁ := Nat.le_of_dvd mp (prefix_dvd hb hc he)
    simp only [core,pow_one] at h₁ ⊢
    omega
  have pl : 90 ≤ p := by omega
  have cp := prefix_coprime xl hp (by omega) b c e
  have cq := (prefix_coprime xl hq (by omega) b c e).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := ((prefix_coprime xl hr (by omega) b c e).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  have gp := (prefix_good (e := e) hx xl xu hb hc).mul h2475 hp.pos (hp.coprime_iff_not_dvd.mp cp) sp i
  have hl := Nat.mul_le_mul hm (pl.trans (Nat.le_self_pow hi.ne' p))
  have qu : q < 7200000 := by
    by_contra! qh
    exact (by decide : ¬220275*90*7200000*7200000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul hl (qh.trans (Nat.le_self_pow hj.ne' q)))
        ((qh.trans qr.le).trans (Nat.le_self_pow hk.ne' r))) hn)
  have dm := dvd_mul_of_dvd_left h2475 (p^i)
  have gq := gp.mul dm hq.pos (hq.coprime_iff_not_dvd.mp cq) (by omega) j
  have ml := Nat.mul_le_mul hl ((pl.trans pq.le).trans (Nat.le_self_pow hj.ne' q))
  apply last gq (dvd_mul_of_dvd_left dm _) (by omega) hr cr hk hn hd _ hs ht hu
  intro smallm
  have c1 : c = 1 := by
    by_contra cn
    have cl : 2 ≤ c := by omega
    have p₁ := (bound cl).2
    have cm : 2423025 ≤ core x b c e := by
      have h₁ := Nat.le_of_dvd mp (prefix_dvd hb cl he)
      simp only [core,pow_one] at h₁ ⊢
      omega
    exact (by decide : ¬2423025*160*160 < 47800000000) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul cm (p₁.trans (Nat.le_self_pow hi.ne' _)))
        ((p₁.trans pq.le).trans (Nat.le_self_pow hj.ne' _))) smallm)
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i), sigma_prefix hx xl, c1, sig11_1]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (by decide) _) _) _) _

private lemma lower_one {p i : ℕ} (hp : p.Prime) (hi : 0 < i) :
    (p+1) * p^i ≤ sigma 1 (p^i) * p := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [sigma_one_apply_prime_pow hp,sum_range_succ]
  have hl : p^i ≤ ∑ h ∈ range (i+1), p^h :=
    single_le_sum (f := fun h => p^h) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_self i))
  rw [pow_succ]
  linarith only [Nat.mul_le_mul_right p hl]

private lemma inverse_bound {A B L p q r i j k t : ℕ}
    (hb : 22 ≤ B) (hs : 2*A*L ≤ (L+1)*B)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (ht : t ≤ 22)
    (h : B * sigma 1 (p^i) * sigma 1 (q^j) * sigma 1 (r^k) =
      2 * (A * p^i * q^j * r^k) + t) :
    L * (p*q+p*r+q*r) ≤ p*q*r := by
  have hu : B*(p+1)*(q+1)*(r+1) ≤ 2*A*p*q*r + 22 := by
    have h₁ := Nat.mul_le_mul_left B (Nat.mul_le_mul (Nat.mul_le_mul (lower_one hp hi)
      (lower_one hq hj)) (lower_one hr hk))
    have h₂ := Nat.mul_le_mul ht (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow hi.ne' p)
      (Nat.le_self_pow hj.ne' q)) (Nat.le_self_pow hk.ne' r))
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p^i*q^j*r^k by
      have := hp.pos; have := hq.pos; have := hr.pos; positivity)
    linarith only [h₁,h₂,congrArg (fun a => a*(p*q*r)) h]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < B by omega)
  linarith only [Nat.mul_le_mul_left L hu, Nat.mul_le_mul_right (p*q*r) hs,
    Nat.mul_le_mul_left L hb, Nat.zero_le (B*L*(p+q+r))]

private lemma pair_lower {L p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : L*(p*q+p*r+q*r) ≤ p*q*r) : 4*L^2 ≤ q*r := by
  have hl : L*(q+r) ≤ q*r := by
    apply Nat.le_of_mul_le_mul_left _ hp
    linarith only [h,Nat.zero_le (L*q*r)]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hq hr)
  have am : 4*q*r ≤ (q+r)^2 := by zify; nlinarith [sq_nonneg ((q:ℤ) - r)]
  linarith only [Nat.mul_le_mul_left (L^2) am,Nat.mul_le_mul hl hl]

/- Applying AM-GM to 1/(3p), 1/(3p), 1/(3p), 1/q, 1/r gives
3125·L⁵ ≤ 27·p³qr. The factorization below avoids real powers. -/
private lemma weighted {L p q r : ℕ} (hl : 117 ≤ L) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : L*(p*q+p*r+q*r) ≤ p*q*r) : 3125 * L^5 ≤ 27 * (p^3*q*r) := by
  have lp : L < p := by
    apply Nat.lt_of_mul_lt_mul_right (show L*(q*r) < p*(q*r) from ?_)
    linarith only [h, show 0 < L*p*q by positivity, Nat.zero_le (L*p*r)]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le lp.le
  have dp : 0 < d := by omega
  have he : L*p*(q+r) ≤ d*(q*r) := by
    linarith only [h,congrArg (fun z => z*(q*r)) hd]
  have hl' : 4*L^2*p^2 ≤ d^2*(q*r) := by
    have am : 4*q*r ≤ (q+r)^2 := by zify; nlinarith [sq_nonneg ((q:ℤ) - r)]
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hq hr)
    linarith only [Nat.mul_le_mul_left (L^2*p^2) am,Nat.mul_le_mul he he]
  have hp' : 3125*L^3*d^2 ≤ 108*p^5 := by
    rw [hd]
    zify
    have hh := mul_nonneg (sq_nonneg (3*(d:ℤ)-2*L))
      (show (0:ℤ) ≤ 27*(L:ℤ)^3 + 216*L^2*d + 76*L*d^2 + 12*d^3 by positivity)
    linarith only [hh]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*p^2 by positivity)
  linarith only [Nat.mul_le_mul_left (3125*L^3) hl', Nat.mul_le_mul_right (q*r) hp']

private lemma weighted_six {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : 160*(p*q+p*r+q*r) ≤ p*q*r) : 729*160^6 ≤ 4*(p^4*q*r) := by
  have lp : 160 < p := by
    apply Nat.lt_of_mul_lt_mul_right (show 160*(q*r) < p*(q*r) from ?_)
    linarith only [h, Nat.mul_pos hp hq, Nat.zero_le (p*r)]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le lp.le
  have he : 160*p*(q+r) ≤ d*(q*r) := by
    linarith only [h,congrArg (fun z => z*(q*r)) hd]
  have hl' : 4*160^2*p^2 ≤ d^2*(q*r) := by
    have am : 4*q*r ≤ (q+r)^2 := by zify; nlinarith [sq_nonneg ((q:ℤ) - r)]
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hq hr)
    linarith only [Nat.mul_le_mul_left (160^2*p^2) am,Nat.mul_le_mul he he]
  have hp' : 27*160^2*d ≤ 4*p^3 := by
    rw [hd]
    zify
    have hh := mul_nonneg (sq_nonneg (2*(d:ℤ)-160)) (show (0:ℤ) ≤ d+640 by positivity)
    linarith only [hh]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p^2 by positivity)
  linarith only [hl', Nat.mul_le_mul_right (q*r) (Nat.mul_le_mul hp' hp')]

/- The last two single primes q,r are 1 mod 6. For z=q*r, the
identity a*z+c=b*(q+1)*(r+1)/2 implies that (a+17*b)*z + c+17*b
is zero modulo 18*b. Each row certifies the least possible residue
and excludes every small enough term of the progression. -/
private abbrev nonSquare (a b c z w : ℕ) : Prop :=
  let s := 2 * ((a*z+c)/b) - z - 1
  s*s < 4*z ∨ (w*w+4*z < s*s ∧ s*s < (w+1)*(w+1)+4*z)

private def checkProgression (a b c d : ℕ) : ℕ → List ℕ → Bool
  | z, [] => decide (10^21 ≤ a*z)
  | z, w :: ws => decide (nonSquare a b c z w) && checkProgression a b c d (z+d) ws

private def row (a b c : ℕ) : List ℕ → Bool
  | [] => decide (¬(18*b).gcd (a+17*b) ∣ (c+17*b))
  | z :: ws =>
    let d := (18*b) / (18*b).gcd (a+17*b)
    decide (z < d ∧ ((a+17*b)*z+(c+17*b)) % (18*b) = 0) && checkProgression a b c d z ws

private lemma progression_sound {a b c d z t : ℕ} {ws : List ℕ}
    (h : checkProgression a b c d z ws = true) (ht : a*t < 10^21)
    (k : ℕ) (he : t = z + d*k) : ∃ w, nonSquare a b c t w := by
  induction ws generalizing z k with
  | nil =>
    simp only [checkProgression, decide_eq_true_eq] at h
    exact False.elim (ht.not_ge (h.trans (Nat.mul_le_mul_left _ (by omega))))
  | cons w ws ih =>
    simp only [checkProgression, Bool.and_eq_true, decide_eq_true_eq] at h
    cases k with
    | zero => simp only [Nat.mul_zero, add_zero] at he; exact ⟨w, he.symm ▸ h.1⟩
    | succ k => exact ih h.2 k (by rw [he, Nat.mul_succ]; ac_rfl)

private lemma row_sound {a b c t : ℕ} {ws : List ℕ}
    (h : row a b c ws = true) (hb : 0 < b) (ht : a*t < 10^21)
    (hd : 18*b ∣ (a+17*b)*t+(c+17*b)) : ∃ w, nonSquare a b c t w := by
  let m := 18*b
  let r := a+17*b
  let e := c+17*b
  change m ∣ r*t+e at hd
  cases ws with
  | nil =>
    simp only [row, decide_eq_true_eq] at h
    exact False.elim (h ((Nat.dvd_add_iff_right
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right m r) t)).mpr ((Nat.gcd_dvd_left m r).trans hd)))
  | cons z ws =>
    simp only [row, Bool.and_eq_true, decide_eq_true_eq] at h
    have h₁ : r*z+e ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero h.1.2)
    have h₂ := Nat.modEq_zero_iff_dvd.mpr hd
    have h₃ : r*z ≡ r*t [MOD m] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl e) (h₁.trans h₂.symm)
    have he : z = t % (m/m.gcd r) :=
      (Nat.mod_eq_of_lt h.1.1).symm.trans (Nat.ModEq.cancel_left_div_gcd (by positivity) h₃)
    exact progression_sound h.2 ht (t/(m/m.gcd r)) (by rw [he, Nat.mod_add_div])

private lemma no_square {q r w : ℕ} (qr : q < r)
    (h : (q+r)*(q+r) < 4*(q*r) ∨ (w*w + 4*(q*r) < (q+r)*(q+r) ∧
      (q+r)*(q+r) < (w+1)*(w+1) + 4*(q*r))) : False := by
  have eq : (q+r)*(q+r) = (r-q)*(r-q) + 4*(q*r) := by
    have := Nat.sub_add_cancel qr.le
    nlinarith [congrArg (fun a => a*a) this, congrArg (fun a => q*a) this]
  rw [eq] at h
  rcases h with h | ⟨hl, hu⟩
  · omega
  by_cases le : r-q ≤ w
  · have := Nat.mul_le_mul le le
    omega
  · have lt : w+1 ≤ r-q := by omega
    have := Nat.mul_le_mul lt lt
    omega

private def gap (b : ℕ) := if b%3 = 1 then 11 else 1

private lemma residue_one {p : ℕ} (hp : p.Prime) (pl : 127 ≤ p) (op : Odd p)
    (bad : ¬3 ∣ p+1) : p%6 = 1 := by
  have np : ¬3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
    omega
  rw [Nat.odd_iff] at op
  have hm : (p%6)%2 = 1 := by rw [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)]; exact op
  have hn : ¬3 ∣ p%6 := by
    simpa [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)] using np
  have he : ¬3 ∣ p%6+1 := by
    intro h
    apply bad
    rw [← Nat.mod_add_div p 6,add_right_comm]
    exact dvd_add h (dvd_mul_of_dvd_left (by decide) _)
  have hl : p%6 < 6 := Nat.mod_lt _ (by decide)
  generalize p%6 = u at hm hn he hl ⊢
  interval_cases u <;> omega

private lemma obstruction {a b t q r : ℕ} {ws : List ℕ}
    (good : row a b (gap b) ws = true) (ha : 3 ∣ a)
    (hq : q.Prime) (hr : r.Prime) (oq : Odd q) (or' : Odd r) (ql : 127 ≤ q) (qr : q < r)
    (ht : t = 2 ∨ t = 7 ∨ t = 22) (hn : a*(q*r) < 10^21)
    (h : b*(q+1)*(r+1) = 2*(a*(q*r))+t) : False := by
  have hb : 0 < b := Nat.pos_of_ne_zero (by intro hh; rw [hh,zero_mul,zero_mul] at h; omega)
  have bn : ¬3 ∣ b*(q+1)*(r+1) := by
    have := dvd_mul_of_dvd_left ha (q*r)
    omega
  have qe := residue_one hq ql oq
    (fun h => bn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have re := residue_one hr (ql.trans qr.le) or' (fun h => bn (dvd_mul_of_dvd_right h _))
  obtain ⟨u,hu⟩ : ∃ u, q = 6*u+1 := ⟨q/6,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v, r = 6*v+1 := ⟨r/6,by omega⟩
  have tt : t = 2*gap b := by
    have be : b*(q+1)*(r+1) = 6*(b*(6*u*v+2*u+2*v))+4*b := by rw [hu,hv]; ring
    have := dvd_mul_of_dvd_left ha (q*r)
    unfold gap
    split <;> omega
  rw [tt] at h
  have hdiv : a*(q*r)+gap b = b*(18*u*v+6*u+6*v+2) := by
    rw [hu,hv] at h ⊢
    linarith only [h]
  have hm : 18*b ∣ (a+17*b)*(q*r)+(gap b+17*b) := by
    refine ⟨35*u*v+6*u+6*v+2,?_⟩
    rw [hu,hv] at h ⊢
    linarith only [h]
  obtain ⟨w,hw⟩ := row_sound good hb hn hm
  have he : 2 * ((a*(q*r)+gap b) / b) - q*r - 1 = q+r := by
    rw [hdiv,Nat.mul_div_cancel_left _ hb,hu,hv]
    have eq : 2*(18*u*v+6*u+6*v+2) = (6*u+1)*(6*v+1)+1+((6*u+1)+(6*v+1)) := by ring
    omega
  apply no_square (w := w) qr
  rw [← he]
  exact hw

private def start (e : ℕ) := if e = 2 then 131 else 127

private def sieve (e n : ℕ) : List ℕ :=
  ((List.range (n/6+1)).map fun i => start e + 6*i).filter fun p =>
    decide (p ≤ n ∧ p.gcd 961380175077106319535 = 1)

private lemma residue {p e : ℕ} (hp : p.Prime) (op : Odd p) (lo : 127 ≤ p)
    (he : 1 ≤ e ∧ e ≤ 3) (bad : ¬3 ∣ sigma 1 (p^e)) :
    (if e=2 then p%6 = 5 else p%6 = 1) := by
  have np : ¬3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
    omega
  rw [sigma_one_apply_prime_pow hp] at bad
  rcases (by omega : e=1 ∨ e=2 ∨ e=3) with rfl|rfl|rfl
  · apply residue_one hp lo op
    simpa [sum_range_succ,add_comm] using bad
  · simp only [if_true]
    rw [Nat.odd_iff] at op
    by_contra hb
    obtain ⟨u,rfl⟩ : ∃ u, p = 3*u+1 := ⟨p/3,by omega⟩
    apply bad
    refine ⟨3*u^2+3*u+1,?_⟩
    simp only [sum_range_succ,sum_range_zero]
    ring
  · apply residue_one hp lo op
    intro h
    apply bad
    have eq : ∑ i ∈ range (3+1), p^i = (p+1)*(p^2+1) := by
      simp only [sum_range_succ,sum_range_zero]
      ring
    rw [eq]
    exact dvd_mul_of_dvd_left h _

private lemma sieve_mem {p e n : ℕ} (hp : p.Prime) (op : Odd p) (lo : 127 ≤ p)
    (he : 1 ≤ e ∧ e ≤ 3) (bad : ¬3 ∣ sigma 1 (p^e)) (hi : p ≤ n) : p ∈ sieve e n := by
  have hm := residue hp op lo he bad
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨(p - start e) / 6, List.mem_range.mpr (by omega), ?_⟩, ?_⟩
  · unfold start
    split <;> split at hm <;> omega
  apply decide_eq_true
  refine ⟨hi,?_⟩
  apply hp.coprime_iff_not_dvd.mpr
  change ¬p ∣ 3*5*7*11*13*17*19*23*29*31*37*41*43*47*53*59
  simp only [hp.dvd_mul]
  intro h
  rcases h with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h <;>
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private def coeff (A p e : ℕ) := A*p^e
private def rsigma (B p e : ℕ) := B*(∑ i ∈ range (e+1), p^i)

private def rows (A B e : ℕ) : List ℕ → List (List ℕ) → Bool
  | [], [] => true
  | [], _::_ | _::_, [] => false
  | p :: ps, ws :: data => row (coeff A p e) (rsigma B p e) (gap (rsigma B p e)) ws && rows A B e ps data

private lemma rows_sound {A B p e : ℕ} {ps : List ℕ} {data : List (List ℕ)}
    (h : rows A B e ps data = true) (hp : p ∈ ps) :
    ∃ ws, row (coeff A p e) (rsigma B p e) (gap (rsigma B p e)) ws = true := by
  induction ps generalizing data with
  | nil => simp at hp
  | cons u us ih =>
    cases data with
    | nil => simp [rows] at h
    | cons w ws =>
      simp only [rows, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨w,h.1⟩
      · exact ih h.2 hp

private def Check (A B e lo hi : ℕ) : Prop :=
  ∃ data, rows A B e ((sieve e hi).filter (lo < ·)) data = true

private lemma check_sound {A B p q r t e lo hi : ℕ}
    (check : Check A B e lo hi) (ha : 3 ∣ A)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pl : 127 ≤ p) (ql : 127 ≤ q) (qr : q < r) (el : 1 ≤ e ∧ e ≤ 3) (low : lo < p) (pu : p ≤ hi)
    (ht : t = 2 ∨ t = 7 ∨ t = 22) (hn : A*p^e*q*r < 10^21)
    (h : B*sigma 1 (p^e)*(q+1)*(r+1) = 2*(A*p^e*q*r)+t) : False := by
  have ap := dvd_mul_of_dvd_left ha (p^e)
  have bad : ¬3 ∣ sigma 1 (p^e) := by
    intro d
    have hi := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d B) (q+1)) (r+1)
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ap q) r
    omega
  obtain ⟨data,hdata⟩ := check
  obtain ⟨ws,good⟩ := rows_sound hdata (List.mem_filter.mpr
    ⟨sieve_mem hp op pl el bad pu,decide_eq_true low⟩)
  rw [sigma_one_apply_prime_pow hp,mul_assoc (A*p^e)] at h
  rw [mul_assoc] at hn
  exact obstruction good ap hq hr oq or' ql qr ht hn h

private def fits (A B n : ℕ) : Prop :=
  10^21 ≤ A*(n+1)^3 ∨ B*(n+1)^3 ≤ 2*A*n^3

private instance (A B n : ℕ) : Decidable (fits A B n) := by unfold fits; infer_instance

private lemma fit_bound {A B p q r t n : ℕ} (fit : fits A B n) (pq : p < q) (qr : q < r)
    (ht : 0 < t) (hn : A*p*q*r < 10^21)
    (h : B*(p+1)*(q+1)*(r+1) = 2*(A*p*q*r)+t) : p ≤ n := by
  by_contra! ph
  rcases fit with hu|hu
  · have lb := Nat.mul_le_mul (Nat.mul_le_mul ph (ph.trans_le pq.le)) (ph.trans_le (pq.trans qr).le)
    linarith only [hu,hn,Nat.mul_le_mul_left A lb]
  · have uu := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hu
      (by linarith : n*(p+1) ≤ (n+1)*p)) (by linarith : n*(q+1) ≤ (n+1)*q))
      (by linarith : n*(r+1) ≤ (n+1)*r)
    have pos : 0 < n^3*t := by
      have np : 0 < n := by
        by_contra! nh
        obtain rfl : n = 0 := by omega
        simp at hu
        simp [hu] at h
        omega
      positivity
    linarith only [uu,congrArg (fun u => u*(n^3*(n+1)^3)) h,
      Nat.mul_pos pos (show 0 < (n+1)^3 by positivity)]

private lemma single {A B p q r t lo hi : ℕ}
    (fit : fits A B hi) (check : Check A B 1 lo hi) (ha : 3 ∣ A)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pl : 127 ≤ p) (pq : p < q) (qr : q < r) (low : lo < p) (ht : t = 2 ∨ t = 7 ∨ t = 22)
    (hn : A*p*q*r < 10^21) (h : B*(p+1)*(q+1)*(r+1) = 2*(A*p*q*r)+t) : False := by
  have pu := fit_bound fit pq qr (by omega) hn h
  apply check_sound check ha hp hq hr op oq or' pl (pl.trans pq.le) qr (by decide) low pu ht
  · rwa [pow_one]
  · rwa [pow_one,sigma_prime hp]

private def Base (A B : ℕ) : Prop :=
  2804175 ≤ A ∧ 22 ≤ B ∧ 3 ∣ A ∧ 2*A*160 ≤ 161*B ∧ fits A B 830 ∧ Check A B 1 0 830 ∧
  (10^21 ≤ A*127^2*(4*160^2) ∨ ∃ n, 10^21 ≤ A*(n+1)^2*(4*160^2) ∧ Check A B 2 0 n) ∧
  (215649225 ≤ A ∨ A = 2804175 ∧ B = 5574296 ∧ Check A B 3 0 1515)

/- If two primes occur twice, the remaining prime occurs once.
The excess equation is linear in this last prime. -/
private def pairOK (p q : ℕ) : Bool :=
  let a := 2804175 * p^2 * q^2
  let b := 5574296 * (1+p+p^2) * (1+q+q^2)
  decide (2*a ≤ b ∨ (¬(2*a-b) ∣ b-2 ∧ ¬(2*a-b) ∣ b-7 ∧ ¬(2*a-b) ∣ b-22))

private def testPair (p : ℕ) :=
  (sieve 2 (1680000/p)).all (fun q => decide (q ≤ p) || pairOK p q)

private lemma pairsOK : (sieve 2 1300).all testPair = true := by decide +kernel

private lemma pair_exclude {p q r t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (pl : 127 ≤ p) (rl : 127 ≤ r) (pq : p < q)
    (ht : t = 2 ∨ t = 7 ∨ t = 22) (hn : 2804175*p^2*q^2*r < 10^21)
    (h : 5574296*sigma 1 (p^2)*sigma 1 (q^2)*(r+1) = 2*(2804175*p^2*q^2*r)+t) : False := by
  have bad : ¬3 ∣ 5574296*sigma 1 (p^2)*sigma 1 (q^2)*(r+1) := by
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide : 3 ∣ 2804175) (p^2)) (q^2)) r
    omega
  have pu : p*q ≤ 1680000 := by
    by_contra! hu
    linarith only [hn, Nat.mul_le_mul (Nat.mul_le_mul hu hu) rl]
  have pl' : p ≤ 1300 := by
    by_contra! hu
    have := Nat.mul_le_mul hu (hu.trans_le pq.le)
    omega
  have in₁ := sieve_mem hp op pl (by decide : 1 ≤ 2 ∧ 2 ≤ 3) (fun h => bad
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)) pl'
  have in₂ := sieve_mem hq oq (pl.trans pq.le) (by decide : 1 ≤ 2 ∧ 2 ≤ 3) (fun h => bad
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
    (show q ≤ 1680000/p from (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm]))
  have ok := List.all_eq_true.mp pairsOK p in₁
  unfold testPair at ok
  have pr := List.all_eq_true.mp ok q in₂
  simp only [pairOK, Bool.or_eq_true,decide_eq_true_eq] at pr
  let a := 2804175*p^2*q^2
  let b := 5574296*(1+p+p^2)*(1+q+q^2)
  have bb : 22 < b := by
    unfold b
    nlinarith [Nat.zero_le ((1+p+p^2)*(1+q+q^2))]
  have eq : b*(r+1) = 2*(a*r)+t := by
    rw [sigma_one_apply_prime_pow hp,sigma_one_apply_prime_pow hq] at h
    simpa only [sum_range_succ,sum_range_zero,pow_zero,pow_one,zero_add] using h
  have less : b < 2*a := by
    by_contra! hu
    linarith only [Nat.mul_le_mul_right r hu,bb,eq,show t ≤ 22 by omega]
  have d : 2*a-b ∣ b-t := by
    refine ⟨r,?_⟩
    rw [Nat.sub_mul]
    linarith only [eq, Nat.sub_add_cancel (show t ≤ b by omega),
      Nat.sub_add_cancel (Nat.mul_le_mul_right r less.le)]
  have pr' := (pr.resolve_left pq.not_ge).resolve_left less.not_ge
  rcases ht with rfl|rfl|rfl
  · exact pr'.1 d
  · exact pr'.2.1 d
  · exact pr'.2.2 d

private lemma repeated {A B p q r e t : ℕ} (cert : Base A B)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pl : 127 ≤ p) (ql : 127 ≤ q) (qr : q < r) (el : e = 2 ∨ e = 3) (small : e = 3 → A = 2804175 ∧ B = 5574296)
    (prod : 4*160^2 ≤ q*r) (ht : t = 2 ∨ t = 7 ∨ t = 22)
    (hn : A*p^e*q*r < 10^21)
    (h : B*sigma 1 (p^e)*(q+1)*(r+1) = 2*(A*p^e*q*r)+t) : False := by
  obtain ⟨ha,_,ad,_,_,_,ck,cm⟩ := cert
  have hn' : A*p^e*(4*160^2) < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ prod) (by rwa [← mul_assoc])
  have low : 0 < p := hp.pos
  rcases el with rfl | rfl
  · obtain ⟨n,hu,cc⟩ := ck.resolve_left (not_le.mpr (lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A (Nat.pow_le_pow_left pl 2))) hn'))
    have le : p ≤ n := by
      by_contra! hgt
      exact hn'.not_ge (hu.trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hgt 2))))
    exact check_sound cc ad hp hq hr op oq or' pl ql qr (by decide) low le ht hn h
  · have upper : p ≤ 1515 := by
      by_contra! hgt
      exact hn'.not_ge (le_trans (by decide : 10^21 ≤ 2804175*1516^3*(4*160^2))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha (Nat.pow_le_pow_left hgt 3))))
    obtain ⟨rfl,rfl⟩ := small rfl
    have cc := (cm.resolve_left (by decide)).2.2
    exact check_sound cc ad hp hq hr op oq or' pl ql qr (by decide) low upper ht hn h

private lemma gap_upper {t : ℕ} (ht : t = 2 ∨ t = 7 ∨ t = 22) : t ≤ 22 := by omega

private lemma fixed {A B p q r i j k t : ℕ} (cert : Base A B)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pl : 127 ≤ p) (pq : p < q) (qr : q < r)
    (hn : A*p^i*q^j*r^k < 10^21) (ht : t = 2 ∨ t = 7 ∨ t = 22)
    (h : B*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) = 2*(A*p^i*q^j*r^k)+t) : False := by
  obtain ⟨ha,hb,ad,hs,fit,check,_,cm⟩ := id cert
  have htupper := gap_upper ht
  have inv := inverse_bound (t := t) hb hs hp hq hr hi hj hk htupper h
  have sm (d : ℕ) (large : d+2 ≤ i+j+k) : p^d*q*r ≤ p^i*q^j*r^k := by
    have ps : p^(d-1) ≤ p^(i-1)*q^(j-1)*r^(k-1) := by
      have he := Nat.pow_le_pow_right hp.pos (by omega : d-1 ≤ i-1+(j-1)+(k-1))
      rw [pow_add,pow_add] at he
      exact he.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pq.le _))
        (Nat.pow_le_pow_left (pq.trans qr).le _))
    have hi' : p^(i-1)*p = p^i := by rw [← pow_succ,Nat.sub_add_cancel hi]
    have hj' : q^(j-1)*q = q^j := by rw [← pow_succ,Nat.sub_add_cancel hj]
    have hk' : r^(k-1)*r = r^k := by rw [← pow_succ,Nat.sub_add_cancel hk]
    have hd : p^d ≤ p^(d-1)*p := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right hp.pos (by omega)
    rw [← hi',← hj',← hk']
    linarith only [Nat.mul_le_mul_right (p*q*r) ps,Nat.mul_le_mul_right (q*r) hd]
  have su : i+j+k ≤ 5 := by
    by_contra! large
    have hh := weighted_six hp.pos hq.pos hr.pos inv
    linarith only [Nat.mul_le_mul ha hh, Nat.mul_le_mul_left A (sm 4 large), hn]
  have st : 5 ≤ i+j+k → A = 2804175 ∧ B = 5574296 := by
    intro large
    rcases cm with hl | ⟨a,b,_⟩
    · have hh := weighted (by decide) hp.pos hq.pos hr.pos inv
      linarith only [Nat.mul_le_mul hl hh,Nat.mul_le_mul_left A (sm 3 large),hn]
    · exact ⟨a,b⟩
  have prod₁ := pair_lower hp.pos hq.pos hr.pos inv
  have prod₂ := pair_lower hq.pos hp.pos hr.pos (L := 160) (by linarith only [inv])
  have prod₃ := pair_lower hr.pos hp.pos hq.pos (L := 160) (by linarith only [inv])
  have ql := pl.trans pq.le
  have rl := ql.trans qr.le
  have opts : (i=1 ∧ j=1 ∧ k=1) ∨ (2 ≤ i ∧ j=1 ∧ k=1) ∨ (i=1 ∧ 2 ≤ j ∧ k=1) ∨
      (i=1 ∧ j=1 ∧ 2 ≤ k) ∨ (i=2 ∧ j=2 ∧ k=1) ∨ (i=2 ∧ j=1 ∧ k=2) ∨
      (i=1 ∧ j=2 ∧ k=2) := by omega
  rcases opts with ⟨rfl,rfl,rfl⟩|⟨h₂,rfl,rfl⟩|⟨rfl,h₂,rfl⟩|⟨rfl,rfl,h₂⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp only [pow_one,sigma_prime hp,sigma_prime hq,sigma_prime hr] at hn h
  · exact single fit check ad hp hq hr op oq or' pl pq qr hp.pos ht hn h
  · exact repeated cert hp hq hr op oq or' pl ql qr (by omega) (fun _ => st (by omega)) prod₁ ht hn h
  · rw [mul_right_comm _ p] at hn
    rw [mul_right_comm _ p, mul_right_comm _ (p+1)] at h
    exact repeated cert hq hp hr oq op or' ql pl (pq.trans qr) (by omega) (fun _ => st (by omega)) prod₂ ht hn h
  · rw [mul_right_comm _ q, mul_right_comm _ p] at hn
    rw [mul_right_comm _ q, mul_right_comm _ p, mul_right_comm _ (q+1), mul_right_comm _ (p+1)] at h
    exact repeated cert hr hp hq or' op oq rl pl pq (by omega) (fun _ => st (by omega)) prod₃ ht hn h
  · obtain ⟨rfl,rfl⟩ := st (by decide)
    exact pair_exclude hp hq op oq pl rl pq ht hn h
  · obtain ⟨rfl,rfl⟩ := st (by decide)
    rw [mul_right_comm _ q] at hn
    rw [mul_right_comm _ q,mul_right_comm _ (q+1)] at h
    exact pair_exclude hp hr op or' pl ql (pq.trans qr) ht hn h
  · obtain ⟨rfl,rfl⟩ := st (by decide)
    rw [mul_right_comm _ p,mul_right_comm _ p] at hn
    rw [mul_right_comm _ p,mul_right_comm _ p,mul_right_comm _ (p+1),mul_right_comm _ (p+1)] at h
    exact pair_exclude hq hr oq or' ql pl qr ht hn h

private def cert215649225_1data : List (List ℕ) :=
  [[955447499257], [], [483377684977], [984658758799], [341958255901], [986469159103],
    [1245822267163], [], [231639622717], [1575573820633], [], [], [419007870313], [1269649935811],
    [1330999065517], [], [274135765411], [2172484985149], [315159369979], [], [748116957961], [],
    [], [1360666699459], [], [2331067493971], [2739371962363], [], [178724898775], [868367905033],
    [101757907249], [], [3633718237405], [794513666887], [568175246029], [], [1025217920995],
    [3234445582663], [3615580243993], [584466604027], [], [4864506026785], [894767611333],
    [4933588435015], [1150324588027], [2569427338069], [], [5518133839009], [411747495583], [],
    [4651109815369], [4577346552463], [], [3849819356749], [5678267468245], [933735774865], []]

private lemma cert215649225_1 : Check 215649225 429381589 1 0 830 :=
  ⟨cert215649225_1data, by decide +kernel⟩

private def cert215649225_2data : List (List ℕ) :=
  [[58409308568050], [8282386836001], [78150356909071], [85567869829123], [95578346921455],
    [72562442131030], [81222862785553], [113417419736848], [161695789256188], [68447409173401],
    [27163243076686], [241619265325147], [169784112994243], [34367002724269], [53563136982493],
    [181248819594013], [316146316763581], [202160256118000], [321550834233943], [267896607850555],
    [121887659030338], [214125997226728], [411759612297844], [162202478922937], [497832429932935],
    [463590073681612], [240847098139030], [647455377694474], [504572585628415], [199771745301523],
    [539222560011211], [786811982817061], [922847037459406], [469667656314202], [270537956197333],
    [880807007780698], [168420441465022], [801027954133090], [32004379446787], [1141560173708272],
    [91904713260583], [824216948802700], [7251644106556], [1263247400456452], [422495095993276],
    [1188871094287897], [1536538828528504], [1618197081706099], [957265288474045],
    [1494479218367614], [94937415862414], [1963531738779019], [819839615564689],
    [1488281627408035], [531138949684234], [887904180819598], [651924307851004], [576461083286623],
    [1516720204048717], [2097210631088116], [244761012748930], [2263157207783986],
    [661790002841260], [1531568166360256], [1402473269780029], [3023623705219171],
    [2641224290885641], [3399653949078460], [2967480000524983], [2597392374116650],
    [1017400883149432], [1835160424308196], [3497103726135346], [2648102592158512],
    [3670732850567947], [2320208513983687], [1392371409006784], [2163915317229889],
    [2312415309591133], [1263344386653487], [4609022330296480], [3260675241176293],
    [2948010703003918], [517718957383129], [895630560798643], [3988382730158998],
    [4987099999399594], [1487400720230248], [1840369648068724], [6102980092356817],
    [4448245364785438], [3416132251005337], [5698430900828053], [2047105908604567],
    [1038334273048987], [4418775926602903], [154486398647587], [2665017185298730],
    [5528197789698625], [6942971879650411], [2301306836753854], [1848885823843105],
    [1146042626252383], [4353769194569611], [822231886562686], [2113400120840014],
    [5856943021956736], [7666314928032820], [3194727129232021], [4264555313461201],
    [3645699143280634], [2075635550770801], [6577450623271678], [941065250818153],
    [5479630462247632], [3643173876889909], [5966094046458811], [460447250486611],
    [3963577451489533], [9115743502514563], [5209887820358434], [10636404310129132],
    [474676469865736], [5392566464627698], [1035364813304401], [1243494380430790],
    [10761395759665939], [7742980347719602], [2229175751660665], [8520788626526704],
    [6357070831119769], [4318007146728322], [10638757718293984], [2209746261373864],
    [13889476571353108], [13139259868979758], [14032468083455842], [5474637733909567],
    [5178329761525126], [399722225921380], [1258060054562863], [1073781101598148],
    [15289938406004827], [10844171062259338], [8030604682925401], [1462955953538656],
    [15086113723937401], [15770672848151098], [11252775198493993], [3330170107330393],
    [15514456441346974], [18743618183699650], [3221068268987476], [9796202090171866],
    [16154834712693484], [6488973976193260], [12167492970985516], [16525887116406748],
    [18306979036792984], [5055521212877341], [11255219869841083], [14820988879155766],
    [13078883795254504], [1780103775375859], [20004811805619997], [4533155564133838],
    [13568097092851195], [9094669580802340], [20754420017054653], [595157637749890],
    [12266445780547237], [21538091604690874], [3146584503908620], [14807552645517127],
    [10725576980570749], [23950305418284754], [17640026284503514], [13158161650684084],
    [14421984046748605], [14786824774454764], [2895285207692386], [25598659927612882],
    [5780129627173156], [26931919570201288], [14711121584867398], [8782572905329852],
    [1823392038608983], [15390621696394600], [17217248812506490], [4152828255367651],
    [7742134673478301], [29971221444914599], [4221002499639841], [13189876299687835],
    [16112384533850314], [19456723710401872], [23194300744288939], [14986342261795495],
    [22549316172328798], [25956895100407759], [11962888622886610], [11511976247324395],
    [27710878120206559], [4950873885870352], [33846633538681225], [15530351779403326],
    [21651399392734555], [29910159813016696], [27911228226013039], [436034643542062],
    [11796026879982295], [20507754781693996], [19544846896537945], [36808835827733842],
    [34914855135554152], [15550048365631834], [23744323932922339], [39824761413166789],
    [33250890906347203], [8009650878552679], [27370028651629957], [17988140953885780],
    [19042853740729726], [19672976747167411], [2154793990644739], [7867596208927138],
    [7599210609845473], [42219875862694879], [11043876199699621], [43974120089552050],
    [17276087852297944], [6442879428718039], [8586904296597619], [45509582596911142],
    [8887166340699121], [31162501209066715], [36646671833008408], [12238545558333190],
    [33035668422600430], [49460664120222739], [10693600946263555], [16715369989542580],
    [34497331327818868], [40467809659853491], [39969509921027812], [14561826044659606],
    [10583493003433111], [43180446429129796], [39772213225331296], [30471070247122594],
    [22794384598350721], [53531134420182352], [45405472421332588], [56185689657270505],
    [57430387377546319], [51917817780174169], [43632141599634685], [40928953848625162],
    [3348467080404115], [53833389774821404], [16433756830940893], [59049921146235337],
    [45199438570192849], [23294620533666151], [18281791181187841], [16766592662858902],
    [2902119011650318], [54433460001373162], [26049990961362115], [48447856597036489],
    [13611288458861917], [21895210252935199], [23558952700953256], [1999870454460847],
    [25862011519900918], [51117398558913832], [68372185978886863], [22878829038137950],
    [30546291267538702], [22350792884382289], [61004638614526729], [18438536153583031],
    [49619398767795205], [54070818795505882], [23887148193638329], [44392906832997169],
    [5703451273051573], [5369781709858], [30014810923246936], [48899489317057606],
    [26194883611798081], [64811399934850558], [44069015446918741], [49405892116250353],
    [55609589758101088], [65076430217207671], [60417455619715186], [3053399363623906],
    [27943915780810972], [46050534218521279], [57796720408302832], [13179621752736718],
    [28808335435355647], [28812281271919696], [43174329011075533], [24422934179535391],
    [8348058854934676], [8708260974034732], [1802467311422620], [2806690837214074],
    [46108413321015589], [44472032107153528], [81203466929437978], [6938974092887947],
    [59177849757811543], [74821762672982398], [46305878635725169], [70443039049423129],
    [90042495982910512], [69405728994080617], [7718928830126989], [64830002620626757],
    [16507778753448526], [27105899209750366], [71523711443355268], [2905438838738119],
    [23962083573361954], [24405061930006747], [92786003697035836], [87195058588921093],
    [98809434395194750], [79098382167003415], [60387573589359595], [171838758553447],
    [76328078999702155], [21740460378501157], [12165403507673008], [29571427027003777],
    [4121651805217624], [92608099666071034], [23101610259784012], [76643898607121341],
    [52410345081945784], [85941621274279399], [96223710848364370], [14292121960661053],
    [67367264409266335], [78976055301642826], [81635656873183762], [52872558391561417],
    [41697043127863597], [109900916800449718], [48552606542648281], [92397347494754356],
    [53379065742697141], [58992697764344272], [58724647752171175], [36322876644629140],
    [70550215925815216], [55296643121498092], [9758570254408981], [116170205082078724],
    [56522979389915617], [19364819088454822], [119558443272937381], [58541015515942315],
    [22454544549060475], [100108893132299722], [93701256672626557], [105655181017897444],
    [32543123155344241], [2946217474147930], [93945622904934184], [124530348495873127],
    [15520100263956970], [50142952236926023], [60398887906195795], [15945977249344525],
    [52711860276957601], [69739837428406234], [23383994551903810], [35358400272601570],
    [101615490546101227], [133939943988492241], [36390619041856519], [60476718952911337],
    [128953829511543874], [113415497039304169], [19400726370906970], [107346221259465817],
    [4530049572835282], [112462798195625170], [24297566252382832], [22463141582022910],
    [70987005912862765], [84374526399412147], [97403894006791783], [129452825336799439],
    [15336715052880847], [50537201606515447], [105207707732469730], [30311664447123832],
    [79079547877597483], [58252101330978964], [65641469803399027], [102332895722963524],
    [64914675850803253], [75270283986386158], [52601427597984163], [46440762878636248],
    [86587466802077701], [148617154540376338], [47493147457281112], [132650100730343332],
    [125286668319162397], [12839973545412214], [90687810944702236], [82904071588637011],
    [79542007430716270], [32035376467811296], [13137261301102270], [12501890354002012],
    [70796981899531522], [38424949333895785], [94322878618796323], [76950541492979446],
    [32283126831781327], [58743420520633453], [79034291850419128], [89030701037846692],
    [25117177550876977], [79495778400558616], [143784377435842135], [20666270914179208]]

private lemma cert215649225_2 : Check 215649225 429381589 2 0 6729 :=
  ⟨cert215649225_2data, by decide +kernel⟩

private def cert1708157511225_1data : List (List ℕ) :=
  [[1012850650598281], [], [7076082504620881], [3094217625811855], [7074954404631133],
    [9451331665354231], [5977123785932827], [], [2595378326206405], [10626863005595881], [], [],
    [1399966850242969], [3595238261862607], [12124922757643021], [], [13734726610393279],
    [15728871820394557], [17710901123277703], [], [7434052956089785], [], [], [15316390708422343],
    [], [17294579081733007], [11199402586014379], [], [18181688565032803], [24232871336771641],
    [27912143797546417], [], [5253619691536189], [1043704460863231], [32354073521432101], [],
    [31241437814224159], [11615499372492703], [16339419560518825], [25987946170194403], [],
    [9860192520658513], [26772202776285661], [36154071133917979], [11135312001341659], [], [],
    [25725486002920993], [21783718576064551], [], [11137812791576953], [7639465917851143], [],
    [24738752458322221], [13107754485729997], [23121033910700449], []]

private lemma cert1708157511225_1 : Check 1708157511225 3401136390379 1 0 830 :=
  ⟨cert1708157511225_1data, by decide +kernel⟩

private def cert3157320303225_1data : List (List ℕ) :=
  [[8899489801564489], [], [1377355115015041], [1942146546181747], [9815760720983989],
    [16420036061219275], [3380040851473951], [], [5788070764250245], [21204747900581737], [], [],
    [1964242941011353], [2104848009108571], [20660957610759853], [], [34360368192317371],
    [34880546671715389], [31779597491779687], [], [24205270137345625], [], [], [17142997416211711],
    [], [24395106423184699], [44851354072057675], [], [30078791009388535], [15672251365032697],
    [8682907077937009], [], [49884402573489565], [50744486297795959], [59902794868909261], [],
    [43856138626688863], [60400128323041159], [50195123422455337], [66451284327547819], [],
    [52544342761257313], [15273701136540205], [15916542050471155], [13648876861105795],
    [12665660997103645], [], [20757753225643009], [51361629015662323], [], [40763504023624249],
    [18642619902166939], [], [9564333789793021], [49748999725635373], [9258247072072465], []]

private lemma cert3157320303225_1 : Check 3157320303225 6291302270461 1 0 830 :=
  ⟨cert3157320303225_1data, by decide +kernel⟩

private def cert277722225_1data : List (List ℕ) :=
  [[547937894929], [], [684139721065], [372325769659], [1480942619869], [850498434319],
    [1914828640147], [], [1672239796309], [1665697559857], [], [], [1647083093377],
    [1446406907767], [1698490856773], [], [482294479003], [757634887141], [1419250079287], [],
    [2825730052513], [], [], [1346870433595], [], [3069610342531], [5847269899,20478852], [],
    [732193356355], [514069106689], [4050533363593], [], [4298567259757], [2036402325355],
    [4047670651309], [], [2941366067203], [2705716999015], [5576582588977], [662288145655], [],
    [132462507721], [2262778462765], [228198018367], [2276142144883], [6812996950285], [],
    [5614183973113], [28975754683], [], [6056644083265], [5000784034783], [], [1684201132261],
    [6478191312637], [5209081444297], []]

private lemma cert277722225_1 : Check 277722225 552230497 1 0 830 :=
  ⟨cert277722225_1data, by decide +kernel⟩

private def cert277722225_2data : List (List ℕ) :=
  [[29504464056121], [77969049377110], [33221256477547], [95168284061143], [42823932856801],
    [59778348688558], [56627768332231], [190688364218827], [97929333403702], [50615067317050],
    [92895621852109], [49341139427026], [8147304865264], [310502521845925], [107521797697345],
    [162090215380897], [50783521954927], [143508987569209], [383612090145919], [120592565083021],
    [529644228359578], [569845442835667], [81330035919088], [604536914621356], [712145479465453],
    [634266669938908], [570983796887563], [65355875535004], [921741363749422], [750610740811966],
    [192429604694836], [201259406160781], [951958296631075], [464018665997242], [522395106772117],
    [592458221206477], [1234419923264860], [806458548727408], [1124024355753136],
    [1359955494566962], [356654226477547], [1457450738315743], [775790330127574],
    [497930668621144], [1807650795970792], [419843268648823], [1600273955740543],
    [1558642898414383], [1765200060009550], [1787041307483200], [2111738263889896],
    [1256570590025407], [2514682739566408], [1660510501057117], [1902895920905062],
    [2663729088159457], [2450890826232154], [1872021881834362], [2601871614498463],
    [2348787600441817], [3102362357009095], [3247504018358788], [2016138536258593],
    [1159512973229743], [220809569853283], [2566445966558680], [132702736017157],
    [1355468553942040], [1791403543697500], [2547468703608160], [4066078764056515],
    [4446104670836428], [1322636045402878], [1612257721444921], [1105753145931517],
    [47700148572919], [2089669873573141], [5039701257760804], [959896151025052],
    [3084304757971741], [3809029746181915], [6057212072134075], [2958248942005390],
    [739999379375560], [2254174317761593], [7088855145819523], [2548583574373072],
    [1700492358269596], [6508265086353232], [2572677057841390], [6673660989069352],
    [4493287092517243], [643745467132627], [3306268931752015], [5257366980868894],
    [7654688400377140], [8156462190531688], [8981150236152079], [3730737829225405],
    [8920177848114448], [6208602127116226], [7588144095149467], [3113439177335758],
    [7313321075642662], [5849491280087752], [5884203496802482], [10418442296312497],
    [6048961298159149], [10800795075603046], [7417964437059847], [6680116608146854],
    [9570359079826240], [1407345886165771], [4400359844793400], [5046246587038954],
    [5884411751181043], [6464559549291436], [315855444098053], [10930257655977211],
    [5105454456344224], [11428514880723793], [7953660387267307], [6031179089204755],
    [15370185769843315], [13583101069776607], [11515196261741854], [16830847260667663],
    [14789859568241266], [15644251921342666], [5574489323632858], [6693836825420881],
    [2269142600542030], [12380542215316672], [18295918777463998], [15600122822457526],
    [18472243248245338], [6363521207335675], [1600479615087442], [1162318848178711],
    [11063652203427631], [3585182953876375], [15963347448866095], [2658108065603959],
    [3668927673779422], [12735947659713949], [7034480359655146], [9554090988734680],
    [14065937636146402], [12499026019366879], [11230325526364423], [6678733710793345],
    [9151672805433073], [14752563362415868], [24194551994958418], [18869523725911753],
    [5299897442002105], [18329494311455956], [3873493872441724], [4655696401866193],
    [17922267324897886], [17123894715923197], [1011946503867031], [10544200104386605],
    [1184836438217746], [13434155000931712], [10813774157864569], [4150475459816467],
    [24237014886712249], [9106609676331004], [19437286535920207], [10972503527836156],
    [23969125218314401], [3917953428719452], [26781961033002082], [1463717566173904],
    [16034388870576919], [7181153379832879], [2999173952259217], [22383074203996894],
    [18203843076820708], [27437274808154053], [21104736449842468], [15663005555292724],
    [3477672672205219], [6470188403358340], [35996787796498576], [26113323415408270],
    [9992888853101941], [20492476561092646], [24503868256123345], [17069086673878312],
    [38314981997875708], [38800715945835877], [9348576205476436], [14681960181150436],
    [17941158161246647], [35611705783164376], [27630926192076409], [33934108500681394],
    [8114286450026347], [40566096715090057], [4521564191919361], [35813831134053136],
    [8853406188253954], [7650386580835711], [21270252323530969], [2598353642800264],
    [19763199774747190], [41015370480668209], [39665495463052882], [11658683310821818],
    [4920591523050283], [1064972943693742], [16690152005807122], [4612199838397276],
    [5329675379558827], [2479493553395827], [38300430293171416], [5387159041389205],
    [18343214672309119], [17881906612729360], [43058938009127038], [11687237587999144],
    [11097196543046557], [9639735371064511], [31108742136230881], [50328302301759838],
    [51551282770174696], [9691196963059321], [54063697938051625], [54278203855121473],
    [19513363873390756], [45039016993229488], [40947410402447086], [40920529556759872],
    [3248585826832573], [22514585863314985], [55611533363413555], [13199066322980263],
    [59268067075059589], [37304823597539620], [62383551854465434], [60470871703666084],
    [15144886465268593], [18099042640532404], [44859215538932758], [59677672020776542],
    [17442761516613985], [58510699542674371], [55028189422868014], [33416998172747509],
    [58415757392529760], [46835811887882167], [12229180097755627], [39048641326502737],
    [60928675127071279], [44867183489945941], [12276147938890867], [49094071383065572],
    [12656370440225713], [30552192414984316], [52824391087626997], [13671590999806876],
    [31965865816377265], [16005048826280428], [74691868301447053], [65907576361470826],
    [19275283977781369], [69521140202939899], [52029593486841001], [45231815272263511],
    [2142627683849278], [48076848640612972], [45526702727607562], [36038451857827681],
    [70077499308388687], [70705324520676019], [40843003558578955], [77604868447108789],
    [27711624271018894], [14629214475338224], [37895101841036656], [38238407596241725],
    [80600591425048819], [86038102663778107], [66812147584531396], [62235935180849701],
    [95031958850944498], [76069470100010575], [71343546904745317], [96303009695410780],
    [74379690661151497], [21576682624473646], [28780707393965467], [26504299141949530],
    [10587946617430531], [23866344821460916], [22248163009692661], [97431249525886321],
    [54933697597419961], [58953358193755966], [43636304674588204], [84273460352730634],
    [20342654280421819], [35735671615627882], [15997357348319185], [34470275293058611],
    [17328014796378163], [78246190935439750], [82263551722849180], [98855211231406255],
    [50113402356210472], [109393107768553432], [97532916007036660], [78310897282623130],
    [102375847533727123], [36150238328671045], [31091261150757706], [115411523990108890],
    [34349452711610977], [28985032604306434], [118641548329219285], [60450309050424373],
    [104523603753750709], [98043184019823166], [121830962861397730], [19377274486937932],
    [59931357083034058], [97180801195115347], [26109317510029255], [98500963953879598],
    [7248362827551487], [54364434678201784], [3584783613801808], [20078598413330806],
    [51259469033475085], [55567911315000934], [99283064168009209], [72811516539931531],
    [10766999313993124], [22565296950650212], [28138162551434479], [101763013833959701],
    [104139913490642713], [88022650694919748], [48882833456715100], [20884870909415974],
    [101926314028066279], [54322885535870278], [42164913951591637], [25848687086651761],
    [84792049647902056], [131230039848041035], [37497721084078552], [19670694195238042],
    [76953681358616485], [69429531191643472], [121625459851007950], [49866498723179158],
    [111089823873266782], [64701046236747175], [146539449727650013], [54692712943955677],
    [147527470448603692], [100491821999208421], [100434780483564301], [2923800845734723],
    [133527337278804019], [19135278021384454], [99576926007744772], [149768126814870436],
    [36896365600405303], [64859093813812408], [23563474470693415], [62941028264330782],
    [137963223121683433], [130147313534862109], [60678995122572067], [128709910526150455],
    [43935227013766168], [152479126110040126], [151382773490181589], [14617576414431178],
    [34775091996411427], [146087668180072036], [71618615044718341]]

private lemma cert277722225_2 : Check 277722225 552230497 2 0 5929 :=
  ⟨cert277722225_2data, by decide +kernel⟩

private def cert4066131096225_1data : List (List ℕ) :=
  [[903161131874017], [], [18190491637909897], [18929481065432383], [467801690521381],
    [3683364383077999], [23678368018013083], [], [23992844157018877], [31800853377287425], [], [],
    [38868741398370193], [6131497965763015], [26911327196735725], [], [10702002635452639],
    [9273442384067581], [1304111749167067], [], [4731834982112209], [], [], [26425443634575955],
    [], [6644077821280711], [38830394897191951], [], [64625891869452799], [1118448525326737],
    [56298863482708345], [], [75474766409625853], [76392262155772843], [76906912180465189], [],
    [75549550691982607], [15297509723728411], [258067030035073], [32908589870655319], [],
    [36109238686797193], [46544998755198325], [36352956996530419], [35998644806658667],
    [5542353986629501], [], [100637514862438537], [58499970506724415], [], [22050012462571057],
    [26503886329744327], [], [52840801642511605], [4284090444204421], [61525386220141273], []]

private lemma cert4066131096225_1 : Check 4066131096225 8091285394153 1 0 830 :=
  ⟨cert4066131096225_1data, by decide +kernel⟩

private def cert2804175_1v0 : List ℕ :=
  [9518887813, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def cert2804175_1v2 : List ℕ :=
  [6740771389, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def cert2804175_1v3 : List ℕ :=
  [13344446071, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def cert2804175_1v4 : List ℕ :=
  [4112196169, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0]

private def cert2804175_1v5 : List ℕ :=
  [9452965423, 5489108, 16099713, 26710317, 37320921, 47931525, 58542129, 69152733, 79763337,
    90373941, 100984545, 111595149, 122205753, 132816357, 143426961, 154037565, 164648169,
    175258773, 185869377, 196479981, 207090585, 217701189, 228311793, 238922397, 249533001,
    260143605, 270754209, 281364813, 291975417, 302586021, 313196625, 323807229, 334417833,
    345028437, 355639041, 366249645, 376860249, 387470853, 398081457, 408692061, 419302665,
    429913269, 440523873, 451134477, 461745081, 472355685, 482966289, 493576893, 504187497,
    514798101, 525408705, 536019309, 546629913, 557240517, 567851121, 578461725, 589072329,
    599682933, 610293537, 620904141, 631514745, 642125349, 652735953, 663346557, 673957161,
    684567765, 695178369, 705788973, 716399577, 727010181, 737620785, 748231389, 758841993,
    769452597, 780063201, 790673805, 801284409, 811895013, 822505617, 833116221, 843726825,
    854337429, 864948033, 875558637, 886169241, 896779845, 907390449, 918001053, 928611657,
    939222261, 949832865, 960443469, 971054073, 981664677, 992275281, 1002885885, 1013496489,
    1024107093, 1034717697, 1045328301, 1055938905, 1066549509, 1077160113, 1087770717, 1098381321,
    1108991925, 1119602529, 1130213133, 1140823737]

private def cert2804175_1v6 : List ℕ :=
  [15185948059, 14014200, 31980469, 49946737, 67913005, 85879273, 103845541, 121811809, 139778077,
    157744345, 175710613, 193676881, 211643149, 229609417, 247575685, 265541953, 283508221,
    301474489, 319440757, 337407025, 355373293, 373339561, 391305829, 409272097, 427238365,
    445204633, 463170901, 481137169, 499103437, 517069705, 535035973, 553002241, 570968509,
    588934777, 606901045, 624867313, 642833581, 660799849, 678766117, 696732385, 714698653,
    732664921, 750631189, 768597457, 786563725, 804529993, 822496261, 840462529, 858428797,
    876395065, 894361333, 912327601, 930293869, 948260137, 966226405, 984192673, 1002158941,
    1020125209, 1038091477, 1056057745, 1074024013, 1091990281, 1109956549, 1127922817, 1145889085,
    1163855353, 1181821621, 1199787889, 1217754157, 1235720425, 1253686693, 1271652961, 1289619229,
    1307585497, 1325551765, 1343518033, 1361484301, 1379450569, 1397416837, 1415383105, 1433349373,
    1451315641, 1469281909, 1487248177, 1505214445, 1523180713, 1541146981, 1559113249, 1577079517,
    1595045785, 1613012053, 1630978321, 1648944589, 1666910857, 1684877125, 1702843393]

private def cert2804175_1v8 : List ℕ :=
  [12367809721, 16859746, 45859510, 74859274, 103859038, 132858802, 161858566, 190858330,
    219858094, 248857858, 277857622, 306857386, 335857150, 364856914, 393856678, 422856442,
    451856206, 480855970, 509855734, 538855498, 567855262, 596855026, 625854790, 654854554,
    683854318, 712854082, 741853846, 770853610, 799853374, 828853138, 857852902, 886852666,
    915852430, 944852194, 973851958, 1002851722, 1031851486, 1060851250, 1089851014, 1118850778,
    1147850542, 1176850306, 1205850070, 1234849834, 1263849598, 1292849362, 1321849126, 1350848890,
    1379848654, 1408848418, 1437848182, 1466847946, 1495847710, 1524847474, 1553847238, 1582847002,
    1611846766, 1640846530, 1669846294, 1698846058, 1727845822, 1756845586, 1785845350, 1814845114,
    1843844878, 1872844642, 1901844406, 1930844170, 1959843934, 1988843698, 2017843462, 2046843226,
    2075842990, 2104842754, 2133842518, 2162842282, 2191842046, 2220841810, 2249841574, 2278841338]

private def cert2804175_1v9 : List ℕ :=
  [9020616037, 14590093, 50945521, 87300949, 123656377, 160011805, 196367233, 232722661, 269078089,
    305433517, 341788945, 378144373, 414499801, 450855229, 487210657, 523566085, 559921513,
    596276941, 632632369, 668987797, 705343225, 741698653, 778054081, 814409509, 850764937,
    887120365, 923475793, 959831221, 996186649, 1032542077, 1068897505, 1105252933, 1141608361,
    1177963789, 1214319217, 1250674645, 1287030073, 1323385501, 1359740929, 1396096357, 1432451785,
    1468807213, 1505162641, 1541518069, 1577873497, 1614228925, 1650584353, 1686939781, 1723295209,
    1759650637, 1796006065, 1832361493, 1868716921, 1905072349, 1941427777, 1977783205, 2014138633,
    2050494061, 2086849489, 2123204917, 2159560345, 2195915773, 2232271201, 2268626629, 2304982057,
    2341337485, 2377692913, 2414048341, 2450403769, 2486759197, 2523114625, 2559470053]

private def cert2804175_1v12 : List ℕ :=
  [25846431061, 62293764, 128071848, 193849932, 259628016, 325406100, 391184184, 456962268,
    522740352, 588518436, 654296520, 720074604, 785852688, 851630772, 917408856, 983186940,
    1048965024, 1114743108, 1180521192, 1246299276, 1312077360, 1377855444, 1443633528, 1509411612,
    1575189696, 1640967780, 1706745864, 1772523948, 1838302032, 1904080116, 1969858200, 2035636284,
    2101414368, 2167192452, 2232970536, 2298748620, 2364526704, 2430304788, 2496082872, 2561860956,
    2627639040, 2693417124, 2759195208, 2824973292, 2890751376, 2956529460, 3022307544, 3088085628,
    3153863712]

private def cert2804175_1v13 : List ℕ :=
  [2539347631, 6322208, 75778124, 145234040, 214689956, 284145872, 353601788, 423057704, 492513620,
    561969536, 631425452, 700881368, 770337284, 839793200, 909249116, 978705032, 1048160948,
    1117616864, 1187072780, 1256528696, 1325984612, 1395440528, 1464896444, 1534352360, 1603808276,
    1673264192, 1742720108, 1812176024, 1881631940, 1951087856, 2020543772, 2089999688, 2159455604,
    2228911520, 2298367436, 2367823352, 2437279268, 2506735184, 2576191100, 2645647016, 2715102932,
    2784558848, 2854014764, 2923470680, 2992926596, 3062382512, 3131838428, 3201294344]

private def cert2804175_1v14 : List ℕ :=
  [7088263201, 18191066, 91324814, 164458562, 237592310, 310726058, 383859806, 456993554,
    530127302, 603261050, 676394798, 749528546, 822662294, 895796042, 968929790, 1042063538,
    1115197286, 1188331034, 1261464782, 1334598530, 1407732278, 1480866026, 1553999774, 1627133522,
    1700267270, 1773401018, 1846534766, 1919668514, 1992802262, 2065936010, 2139069758, 2212203506,
    2285337254, 2358471002, 2431604750, 2504738498, 2577872246, 2651005994, 2724139742, 2797273490,
    2870407238, 2943540986, 3016674734, 3089808482, 3162942230]

private def cert2804175_1v15 : List ℕ :=
  [659005465, 1872534, 9858450, 17844366, 25830282, 33816198, 41802114, 49788030, 57773946,
    65759862, 73745778, 81731694, 89717610, 97703526, 105689442, 113675358, 121661274, 129647190,
    137633106, 145619022, 153604938, 161590854, 169576770, 177562686, 185548602, 193534518,
    201520434, 209506350, 217492266, 225478182, 233464098, 241450014, 249435930, 257421846,
    265407762, 273393678, 281379594, 289365510, 297351426, 305337342, 313323258, 321309174,
    329295090, 337281006, 345266922, 353252838, 361238754, 369224670, 377210586, 385196502,
    393182418, 401168334, 409154250, 417140166, 425126082, 433111998, 441097914, 449083830,
    457069746, 465055662, 473041578, 481027494, 489013410, 496999326, 504985242, 512971158,
    520957074, 528942990, 536928906, 544914822, 552900738, 560886654, 568872570, 576858486,
    584844402, 592830318, 600816234, 608802150, 616788066, 624773982, 632759898, 640745814,
    648731730, 656717646, 664703562, 672689478, 680675394, 688661310, 696647226, 704633142,
    712619058, 720604974, 728590890, 736576806, 744562722, 752548638, 760534554, 768520470,
    776506386, 784492302, 792478218, 800464134, 808450050, 816435966, 824421882, 832407798,
    840393714, 848379630, 856365546, 864351462, 872337378, 880323294, 888309210, 896295126,
    904281042, 912266958, 920252874, 928238790, 936224706, 944210622, 952196538, 960182454,
    968168370, 976154286, 984140202, 992126118, 1000112034, 1008097950, 1016083866, 1024069782,
    1032055698, 1040041614, 1048027530, 1056013446, 1063999362, 1071985278, 1079971194, 1087957110,
    1095943026, 1103928942, 1111914858, 1119900774, 1127886690, 1135872606, 1143858522, 1151844438,
    1159830354, 1167816270, 1175802186, 1183788102, 1191774018, 1199759934, 1207745850, 1215731766,
    1223717682, 1231703598, 1239689514, 1247675430, 1255661346, 1263647262, 1271633178, 1279619094,
    1287605010, 1295590926, 1303576842, 1311562758, 1319548674, 1327534590, 1335520506, 1343506422,
    1351492338, 1359478254, 1367464170, 1375450086, 1383436002, 1391421918, 1399407834, 1407393750,
    1415379666, 1423365582, 1431351498, 1439337414, 1447323330, 1455309246, 1463295162, 1471281078,
    1479266994, 1487252910, 1495238826, 1503224742, 1511210658, 1519196574, 1527182490, 1535168406,
    1543154322, 1551140238, 1559126154, 1567112070, 1575097986, 1583083902, 1591069818, 1599055734,
    1607041650, 1615027566, 1623013482, 1630999398, 1638985314, 1646971230, 1654957146, 1662943062,
    1670928978, 1678914894, 1686900810, 1694886726, 1702872642, 1710858558, 1718844474, 1726830390,
    1734816306, 1742802222, 1750788138, 1758774054, 1766759970, 1774745886, 1782731802, 1790717718,
    1798703634, 1806689550, 1814675466, 1822661382, 1830647298, 1838633214, 1846619130, 1854605046,
    1862590962, 1870576878, 1878562794, 1886548710, 1894534626, 1902520542, 1910506458, 1918492374,
    1926478290, 1934464206, 1942450122, 1950436038, 1958421954, 1966407870, 1974393786, 1982379702,
    1990365618, 1998351534, 2006337450, 2014323366, 2022309282, 2030295198, 2038281114, 2046267030,
    2054252946, 2062238862, 2070224778, 2078210694, 2086196610, 2094182526, 2102168442, 2110154358,
    2118140274, 2126126190, 2134112106, 2142098022, 2150083938, 2158069854, 2166055770, 2174041686,
    2182027602, 2190013518, 2197999434, 2205985350, 2213971266, 2221957182, 2229943098, 2237929014,
    2245914930, 2253900846, 2261886762, 2269872678, 2277858594, 2285844510, 2293830426, 2301816342,
    2309802258, 2317788174, 2325774090, 2333760006, 2341745922, 2349731838, 2357717754, 2365703670,
    2373689586, 2381675502, 2389661418, 2397647334, 2405633250, 2413619166, 2421605082, 2429590998,
    2437576914, 2445562830, 2453548746, 2461534662, 2469520578, 2477506494, 2485492410, 2493478326,
    2501464242, 2509450158, 2517436074, 2525421990, 2533407906, 2541393822, 2549379738, 2557365654,
    2565351570, 2573337486, 2581323402, 2589309318, 2597295234, 2605281150, 2613267066, 2621252982,
    2629238898, 2637224814, 2645210730, 2653196646, 2661182562, 2669168478, 2677154394, 2685140310,
    2693126226, 2701112142, 2709098058, 2717083974, 2725069890, 2733055806, 2741041722, 2749027638,
    2757013554, 2764999470, 2772985386, 2780971302, 2788957218, 2796943134, 2804929050, 2812914966,
    2820900882, 2828886798, 2836872714, 2844858630, 2852844546, 2860830462, 2868816378, 2876802294,
    2884788210, 2892774126, 2900760042, 2908745958, 2916731874, 2924717790, 2932703706, 2940689622,
    2948675538, 2956661454, 2964647370, 2972633286, 2980619202, 2988605118, 2996591034, 3004576950,
    3012562866, 3020548782, 3028534698, 3036520614, 3044506530, 3052492446, 3060478362, 3068464278,
    3076450194, 3084436110, 3092422026, 3100407942, 3108393858, 3116379774, 3124365690, 3132351606,
    3140337522, 3148323438, 3156309354, 3164295270, 3172281186, 3180267102, 3188253018, 3196238934,
    3204224850, 3212210766, 3220196682, 3228182598, 3236168514, 3244154430, 3252140346, 3260126262,
    3268112178, 3276098094, 3284084010, 3292069926, 3300055842]

private def cert2804175_1v16 : List ℕ :=
  [21706953523, 63056775, 154579683, 246102591, 337625499, 429148407, 520671315, 612194223,
    703717131, 795240039, 886762947, 978285855, 1069808763, 1161331671, 1252854579, 1344377487,
    1435900395, 1527423303, 1618946211, 1710469119, 1801992027, 1893514935, 1985037843, 2076560751,
    2168083659, 2259606567, 2351129475, 2442652383, 2534175291, 2625698199, 2717221107, 2808744015,
    2900266923, 2991789831, 3083312739, 3174835647, 3266358555]

private def cert2804175_1v17 : List ℕ :=
  [4155464401, 12792624, 115349028, 217905432, 320461836, 423018240, 525574644, 628131048,
    730687452, 833243856, 935800260, 1038356664, 1140913068, 1243469472, 1346025876, 1448582280,
    1551138684, 1653695088, 1756251492, 1858807896, 1961364300, 2063920704, 2166477108, 2269033512,
    2371589916, 2474146320, 2576702724, 2679259128, 2781815532, 2884371936, 2986928340, 3089484744,
    3192041148, 3294597552]

private def cert2804175_1v18 : List ℕ :=
  [24228738955, 75894869, 182129105, 288363341, 394597577, 500831813, 607066049, 713300285,
    819534521, 925768757, 1032002993, 1138237229, 1244471465, 1350705701, 1456939937, 1563174173,
    1669408409, 1775642645, 1881876881, 1988111117, 2094345353, 2200579589, 2306813825, 2413048061,
    2519282297, 2625516533, 2731750769, 2837985005, 2944219241, 3050453477, 3156687713, 3262921949]

private def cert2804175_1v20 : List ℕ :=
  [25078411573, 84642057, 209265453, 333888849, 458512245, 583135641, 707759037, 832382433,
    957005829, 1081629225, 1206252621, 1330876017, 1455499413, 1580122809, 1704746205, 1829369601,
    1953992997, 2078616393, 2203239789, 2327863185, 2452486581, 2577109977, 2701733373, 2826356769,
    2950980165, 3075603561, 3200226957]

private def cert2804175_1v21 : List ℕ :=
  [843141583, 2882098, 14545847, 26209595, 37873343, 49537091, 61200839, 72864587, 84528335,
    96192083, 107855831, 119519579, 131183327, 142847075, 154510823, 166174571, 177838319,
    189502067, 201165815, 212829563, 224493311, 236157059, 247820807, 259484555, 271148303,
    282812051, 294475799, 306139547, 317803295, 329467043, 341130791, 352794539, 364458287,
    376122035, 387785783, 399449531, 411113279, 422777027, 434440775, 446104523, 457768271,
    469432019, 481095767, 492759515, 504423263, 516087011, 527750759, 539414507, 551078255,
    562742003, 574405751, 586069499, 597733247, 609396995, 621060743, 632724491, 644388239,
    656051987, 667715735, 679379483, 691043231, 702706979, 714370727, 726034475, 737698223,
    749361971, 761025719, 772689467, 784353215, 796016963, 807680711, 819344459, 831008207,
    842671955, 854335703, 865999451, 877663199, 889326947, 900990695, 912654443, 924318191,
    935981939, 947645687, 959309435, 970973183, 982636931, 994300679, 1005964427, 1017628175,
    1029291923, 1040955671, 1052619419, 1064283167, 1075946915, 1087610663, 1099274411, 1110938159,
    1122601907, 1134265655, 1145929403, 1157593151, 1169256899, 1180920647, 1192584395, 1204248143,
    1215911891, 1227575639, 1239239387, 1250903135, 1262566883, 1274230631, 1285894379, 1297558127,
    1309221875, 1320885623, 1332549371, 1344213119, 1355876867, 1367540615, 1379204363, 1390868111,
    1402531859, 1414195607, 1425859355, 1437523103, 1449186851, 1460850599, 1472514347, 1484178095,
    1495841843, 1507505591, 1519169339, 1530833087, 1542496835, 1554160583, 1565824331, 1577488079,
    1589151827, 1600815575, 1612479323, 1624143071, 1635806819, 1647470567, 1659134315, 1670798063,
    1682461811, 1694125559, 1705789307, 1717453055, 1729116803, 1740780551, 1752444299, 1764108047,
    1775771795, 1787435543, 1799099291, 1810763039, 1822426787, 1834090535, 1845754283, 1857418031,
    1869081779, 1880745527, 1892409275, 1904073023, 1915736771, 1927400519, 1939064267, 1950728015,
    1962391763, 1974055511, 1985719259, 1997383007, 2009046755, 2020710503, 2032374251, 2044037999,
    2055701747, 2067365495, 2079029243, 2090692991, 2102356739, 2114020487, 2125684235, 2137347983,
    2149011731, 2160675479, 2172339227, 2184002975, 2195666723, 2207330471, 2218994219, 2230657967,
    2242321715, 2253985463, 2265649211, 2277312959, 2288976707, 2300640455, 2312304203, 2323967951,
    2335631699, 2347295447, 2358959195, 2370622943, 2382286691, 2393950439, 2405614187, 2417277935,
    2428941683, 2440605431, 2452269179, 2463932927, 2475596675, 2487260423, 2498924171, 2510587919,
    2522251667, 2533915415, 2545579163, 2557242911, 2568906659, 2580570407, 2592234155, 2603897903,
    2615561651, 2627225399, 2638889147, 2650552895, 2662216643, 2673880391, 2685544139, 2697207887,
    2708871635, 2720535383, 2732199131, 2743862879, 2755526627, 2767190375, 2778854123, 2790517871,
    2802181619, 2813845367, 2825509115, 2837172863, 2848836611, 2860500359, 2872164107, 2883827855,
    2895491603, 2907155351, 2918819099, 2930482847, 2942146595, 2953810343, 2965474091, 2977137839,
    2988801587, 3000465335, 3012129083, 3023792831, 3035456579, 3047120327, 3058784075, 3070447823,
    3082111571, 3093775319, 3105439067, 3117102815, 3128766563, 3140430311, 3152094059, 3163757807,
    3175421555, 3187085303, 3198749051, 3210412799, 3222076547, 3233740295, 3245404043, 3257067791,
    3268731539]

private def cert2804175_1v23 : List ℕ :=
  [31951839559, 114425365, 257437921, 400450477, 543463033, 686475589, 829488145, 972500701,
    1115513257, 1258525813, 1401538369, 1544550925, 1687563481, 1830576037, 1973588593, 2116601149,
    2259613705, 2402626261, 2545638817, 2688651373, 2831663929, 2974676485, 3117689041]

private def cert2804175_1v25 : List ℕ :=
  [34649111743, 129066275, 286790159, 444514043, 602237927, 759961811, 917685695, 1075409579,
    1233133463, 1390857347, 1548581231, 1706305115, 1864028999, 2021752883, 2179476767, 2337200651,
    2494924535, 2652648419, 2810372303, 2968096187, 3125820071]

private def cert2804175_1v26 : List ℕ :=
  [14131654123, 53570996, 218650544, 383730092, 548809640, 713889188, 878968736, 1044048284,
    1209127832, 1374207380, 1539286928, 1704366476, 1869446024, 2034525572, 2199605120, 2364684668,
    2529764216, 2694843764, 2859923312, 3025002860]

private def cert2804175_1v28 : List ℕ :=
  [16872994051, 66012840, 245803716, 425594592, 605385468, 785176344, 964967220, 1144758096,
    1324548972, 1504339848, 1684130724, 1863921600, 2043712476, 2223503352, 2403294228, 2583085104,
    2762875980, 2942666856]

private def cert2804175_1v29 : List ℕ :=
  [43231376917, 170364562, 353833270, 537301978, 720770686, 904239394, 1087708102, 1271176810,
    1454645518, 1638114226, 1821582934, 2005051642, 2188520350, 2371989058, 2555457766, 2738926474,
    2922395182]

private def cert2804175_1v30 : List ℕ :=
  [7517747533, 30426935, 228606971, 426787007, 624967043, 823147079, 1021327115, 1219507151,
    1417687187, 1615867223, 1814047259, 2012227295, 2210407331, 2408587367, 2606767403, 2804947439]

private def cert2804175_1v32 : List ℕ :=
  [44131607761, 184869328, 405116356, 625363384, 845610412, 1065857440, 1286104468, 1506351496,
    1726598524, 1946845552, 2167092580, 2387339608, 2607586636, 2827833664]

private def cert2804175_1v33 : List ℕ :=
  [46779885751, 198946073, 430226597, 661507121, 892787645, 1124068169, 1355348693, 1586629217,
    1817909741, 2049190265, 2280470789, 2511751313, 2743031837]

private def cert2804175_1v34 : List ℕ :=
  [21430795849, 91576465, 326534821, 561493177, 796451533, 1031409889, 1266368245, 1501326601,
    1736284957, 1971243313, 2206201669, 2441160025, 2676118381]

private def cert2804175_1v35 : List ℕ :=
  [4431069505, 19275490, 41972734, 64669978, 87367222, 110064466, 132761710, 155458954, 178156198,
    200853442, 223550686, 246247930, 268945174, 291642418, 314339662, 337036906, 359734150,
    382431394, 405128638, 427825882, 450523126, 473220370, 495917614, 518614858, 541312102,
    564009346, 586706590, 609403834, 632101078, 654798322, 677495566, 700192810, 722890054,
    745587298, 768284542, 790981786, 813679030, 836376274, 859073518, 881770762, 904468006,
    927165250, 949862494, 972559738, 995256982, 1017954226, 1040651470, 1063348714, 1086045958,
    1108743202, 1131440446, 1154137690, 1176834934, 1199532178, 1222229422, 1244926666, 1267623910,
    1290321154, 1313018398, 1335715642, 1358412886, 1381110130, 1403807374, 1426504618, 1449201862,
    1471899106, 1494596350, 1517293594, 1539990838, 1562688082, 1585385326, 1608082570, 1630779814,
    1653477058, 1676174302, 1698871546, 1721568790, 1744266034, 1766963278, 1789660522, 1812357766,
    1835055010, 1857752254, 1880449498, 1903146742, 1925843986, 1948541230, 1971238474, 1993935718,
    2016632962, 2039330206, 2062027450, 2084724694, 2107421938, 2130119182, 2152816426, 2175513670,
    2198210914, 2220908158, 2243605402, 2266302646, 2288999890, 2311697134, 2334394378, 2357091622,
    2379788866, 2402486110, 2425183354, 2447880598, 2470577842, 2493275086, 2515972330, 2538669574,
    2561366818, 2584064062, 2606761306, 2629458550, 2652155794, 2674853038, 2697550282]

private def cert2804175_1v36 : List ℕ :=
  [49346201371, 215565414, 468912930, 722260446, 975607962, 1228955478, 1482302994, 1735650510,
    1988998026, 2242345542, 2495693058]

private def cert2804175_1v37 : List ℕ :=
  [1890940435, 8391229, 276450073, 544508917, 812567761, 1080626605, 1348685449, 1616744293,
    1884803137, 2152861981, 2420920825]

private def cert2804175_1v38 : List ℕ :=
  [25948248805, 115581548, 387318224, 659054900, 930791576, 1202528252, 1474264928, 1746001604,
    2017738280, 2289474956, 2561211632]

private def cert2804175_1v39 : List ℕ :=
  [30961897087, 138414652, 413829160, 689243668, 964658176, 1240072684, 1515487192, 1790901700,
    2066316208, 2341730716]

private def cert2804175_1v41 : List ℕ :=
  [10053505309, 45412923, 331860927, 618308931, 904756935, 1191204939, 1477652943, 1764100947,
    2050548951, 2336996955]

private def cert2804175_1v42 : List ℕ :=
  [49285499689, 224092398, 517896066, 811699734, 1105503402, 1399307070, 1693110738, 1986914406,
    2280718074]

private def cert2804175_1v43 : List ℕ :=
  [35972730127, 165089572, 469926736, 774763900, 1079601064, 1384438228, 1689275392, 1994112556,
    2298949720]

private def cert2804175_1v44 : List ℕ :=
  [4484966011, 20703822, 332896650, 645089478, 957282306, 1269475134, 1581667962, 1893860790,
    2206053618]

private def cert2804175_1v45 : List ℕ :=
  [18299487769, 85187296, 408413620, 731639944, 1054866268, 1378092592, 1701318916, 2024545240,
    2347771564]

private def cert2804175_1v47 : List ℕ :=
  [31943478013, 150999406, 496292722, 841586038, 1186879354, 1532172670, 1877465986, 2222759302]

private def cert2804175_1v48 : List ℕ :=
  [45368672023, 214974101, 563945249, 912916397, 1261887545, 1610858693, 1959829841]

private def cert2804175_1v50 : List ℕ :=
  [29921145013, 142759382, 502764026, 862768670, 1222773314, 1582777958, 1942782602]

private def cert2804175_1v51 : List ℕ :=
  [23677799503, 113221881, 476904357, 840586833, 1204269309, 1567951785, 1931634261]

private def cert2804175_1v53 : List ℕ :=
  [54680445433, 264233216, 646304852, 1028376488, 1410448124, 1792519760, 2174591396]

private def cert2804175_1v54 : List ℕ :=
  [21006794353, 102303971, 499086935, 895869899, 1292652863, 1689435827, 2086218791]

private def cert2804175_1data : List (List ℕ) :=
  [cert2804175_1v0, [], cert2804175_1v2, cert2804175_1v3, cert2804175_1v4, cert2804175_1v5,
    cert2804175_1v6, [], cert2804175_1v8, cert2804175_1v9, [], [], cert2804175_1v12,
    cert2804175_1v13, cert2804175_1v14, cert2804175_1v15, cert2804175_1v16, cert2804175_1v17,
    cert2804175_1v18, [], cert2804175_1v20, cert2804175_1v21, [], cert2804175_1v23, [],
    cert2804175_1v25, cert2804175_1v26, [], cert2804175_1v28, cert2804175_1v29, cert2804175_1v30,
    [], cert2804175_1v32, cert2804175_1v33, cert2804175_1v34, cert2804175_1v35, cert2804175_1v36,
    cert2804175_1v37, cert2804175_1v38, cert2804175_1v39, [], cert2804175_1v41, cert2804175_1v42,
    cert2804175_1v43, cert2804175_1v44, cert2804175_1v45, [], cert2804175_1v47, cert2804175_1v48,
    [], cert2804175_1v50, cert2804175_1v51, [], cert2804175_1v53, cert2804175_1v54, [], []]

private lemma cert2804175_1 : Check 2804175 5574296 1 0 830 :=
  ⟨cert2804175_1data, by decide +kernel⟩

private def cert2804175_2s0 : List (List ℕ) :=
  [[1051027463833], [1200808448785], [], [1442173051825], [1945444907305], [524948740681],
    [1473228986401], [2748022572073], [287922200329], [2435402140609], [1205049852673],
    [1260983241625], [662068694977], [4178591831233], [2225959512169], [7078309687297],
    [2243157688249], [4613395234561], [6018458100841], [6887028847273], [8958569749921],
    [4120274797825], [2067140985361], [7892658875305], [13536991259089], [14238748989817],
    [12339577793425], [17655808583305], [14668775377825], [9505245604969], [4534626046297],
    [3565961036065], [6031792479337], [1759061125201], [19860760430809], [20428025954449],
    [1750678184137], [14764702555177], [3021296675905], [11682976672873], [5421780641281],
    [8887976329345], [6688302209521], [6663065930641], [12687981065761], [13750700002729],
    [14531928013801], [31170725584345], [29982440048233], [45877824337081], [887913173137],
    [3429624482881], [15266071773313], [15317425144057], [23294939118649], [35102167581937],
    [12506004992233], [68611765530793], [1577690780689], [28337234093281], [35601872498833],
    [73031041793425], [72486776401729], [51230155864897], [59634000834769], [55482563467465],
    [4352312480905], [87675288971377], [52638907823401], [36377204040241], [], [10779925698889],
    [18963287925625], [34609115898529], [45046628823121], [78293170693417], [35997800443705],
    [75729704580625], [25499737269889], [67743590868073], [33992379278257], [28417718394361],
    [74586563308009], [13093478498857], [34573788622465], [121753071343297], [122961217863649],
    [100702946458969], [116605676183593], [158720528464681], [89285056446121], [112509708049153],
    [80181523593817], [21982921047721], [170472031290961], [25499147641633], [116704820561809],
    [172887778251673], [2012907998833], [91876358388985], [185057955261505], [148898315057521],
    [174976672972105], [68717171091409], [2801595238849], [169955266659385], [178254459389113],
    [225732416312209], [140733912575593], [64255199754769], [179878413187729], [204110008710217],
    [152840726805937], [], [4532335452961], [98296943442265], [209548080225481], [154322985657577],
    [203159727444025], [242632875860593], [279709553370361], [281565842111857], [173875198815529],
    [317872345330537], [289006845708025], [131914916847169], [3263737551265], [160063535277265],
    [67106068040041], [16672547158465], [26402904984457], [256967175696169], [105272376175537],
    [6589293004681], [375330300435385], [190704324338425], [344851152543769], [187653166612825],
    [], [128764378265545], [345080938437169], [286963620527665], [96758616447193],
    [320229647106625], [237505740327697], [148165066741897], [390263417161297], [314934537577921],
    [451315531555177], [226621633184353], [480137278802689], [152187153792025], [274782570221545],
    [145868032593865], [302136678161257], [96638978289697], [338847000671377], [94929390270745],
    [139606146559513], [22747419883561], [224592929259841], [135502440907369], [387884299349689],
    [11201027846017], [67795256865697], [4127100281977], [133559732399713], [68406414649057],
    [309996577264609], [140786088682513], [502829444024569], [77369416823449], [166231756700857],
    [603489806262529], [279439435855225], [339806657783545], [594325541278849], [417989075838961],
    [], [284840496915361], [567799468111009], [593008826614177], [621981733643377],
    [226695367949257], [111976742801785], [617421628049041], [298573911456193], [130709215791673],
    [88674160399969], [509179555570417], [71868403456249], [60557631931729], [185163504485257], [],
    [247463404033225], [560815682855593], [52918269202705], [762705340654945], [763450510705873],
    [608908825907929], [196497475488001], [333088759957417], [538616916420073], [571126511800009],
    [130936852748641], [452699570367073], [336973801828057], [691439127271825], [264343412859457],
    [513077615614537], [681739293068929], [847246292328913], [200819339382769], [558124335880609],
    [503851685458417], [706973378009305], [622563646675489], [235679621113561], [676549580271769],
    [710289770716705], [1008941433059977], [262443530016217], [656412939872257], [926530178896345],
    [628442394261985], [229458946592905], [485520475988473], [1076534620408321], [710271088291801],
    [583128731562913], [63062098564921], [800914928302297], [81579291542473], [1132890137665393],
    [682801691242633], [1211616665106121], [270048457534249], [1018074858343033],
    [248787641709793], [896406175808833], [167016941359297], [189127717305433], [58744498396081],
    [1108906221202441], [1006605636275593], [580361445864001], [4323329046481], [1254863300920945],
    [192529380749449], [498415132287913], [1271084502105961], [415407829834825], [546882662447185],
    [211241484595129], [1321304416409665], [423894356008705], [649195453100401],
    [1108739961002521], [1534203693258601], [271257128550097], [1401956283249097],
    [629907671626921], [1461089007085345], [804363859537057], [1386491296059769],
    [494199896961913], [1419531991752001], [], [55271136016513], [822438476751193],
    [1456641465513361], [117991358604505], [607184048703145], [288222800072377],
    [1471083101889241], [90826097362225], [439055099301289], [1514401104810673],
    [1058303723465689], [628139492743897], [807756161019649], [481835014301209], [199531719380977],
    [802780364895625], [617695900852801], [957279684056329], [1510370715337033],
    [1025147906146417], [1519965873996649], [1300050315198049], [1484819213763817],
    [1070397895161625], [1291696367307553], [389167822915537], [622055921856385],
    [1981771865913961], [1641264064920841], [724909110963865], [498859302620953],
    [356505245545537], [620241121567369], [1898195862662761], [233085058313137], [242080447103713],
    [2056933931277793], [], [725241580767601], [173946731820289], [2058509884181305],
    [1849383143229073], [1231963760800249], [1906572821124505], [1107103742927809],
    [1595622960859537], [1118919950813233], [580798116911665], [333385986766585],
    [1772309133808417], [1550296513784113], [593711823783289], [560412176161345],
    [1638640290500929], [1420537774868689], [1674192126344137], [1870981314139417],
    [293939643828769], [589514282727241], [1984719438184513], [692838342363385], [133728997189057],
    [664504294447681], [128894744690065], [1633340962708729], [80209152435577], [950517977334865],
    [2214810445869529], [1018419766426273], [2509502939025289], [2577006137272753],
    [1009481371873753], [2232287944004329], [2082594324924481], [2184967674536929],
    [2520291122899729], [2392979073845473], [], [1325040776971081], [2018856656091409],
    [2743816341667657], [1452713672036761], [1761682437191377], [443399740577329],
    [2837940907580977], [2925016016084569], [113505973585729], [1599503863020673],
    [209583442419289], [1272398644843561], [2979416389791529], [2107612000525945],
    [751234653113617], [1076062175530729], [393959969156209], [2629368108169273],
    [1458588610092961], [2666080541773009], [2204227739326705], [547983532478281],
    [43540468106641], [1438418268859945], [1434238391955625], [], [853058928439225],
    [567057267910345], [630014442457633], [1763152907846929], [2103844962417409],
    [2747074614619945], [1031760490217545], [2518437994025521], [1106977967646121],
    [1438656514467097], [2750125435106401], [2001749362592113], [2708872942828945], [],
    [75765349944985], [2451389948531449], [1042771556256361], [3493246410645625],
    [1205722845806665], [2731814023681705], [1734530594925361], [1088634246988201],
    [1086369567935401], [1201071261484033], [2529308651676745], [716495218457617],
    [1608750982627273], [3010820934074353], [1020151162237489], [2825746763403433],
    [1188924097005817], [3721176446497561], [1187247422782873], [3690307837590481],
    [2173898264552977], [1902742847763577], [2846557245912865], [2640866293262857],
    [3916483168058497], [1592366780061625], [3669161069322025], [], [1770505812413185],
    [2083844891581153], [3198377131832425], [1763672124248017], [274759825176001],
    [3969190918588249], [2501168959520401], [345045847309297], [374544439112593],
    [2480944499682385], [2473177871059081], [985112382109465], [4099764206467777],
    [1027063700472889], [1717536517149457], [2671473251950777], [3371722422409849],
    [139288634770321], [3284962015446745], [1863676446101521], [802699566854641],
    [2447136404450929], [4120468886109937], [3682686930798457], [1869239008201777],
    [945254158048489], [2856206763957481], [713819281242097], [1229676245490001],
    [2370526495749889], [2978680747810681], [1424754940474945], [2735358561830857],
    [1123705330314505], [4412534652003937], [2804293503479113]]

private def cert2804175_2s450 : List (List ℕ) :=
  [[], [1994420712696337], [1533600935414809], [2616510082985425], [1394560176596833],
    [305394728530369], [2813968172009017], [3258295380432985], [3745484226963361],
    [226345470058969], [2189540945201425], [3630066670635409], [2623484416139833],
    [2602326039429169], [1772920146344881], [245793567276097], [4047777291825745],
    [5023803727391929], [5043183287351329], [3820833301869145], [2773088566949593],
    [248496330039409], [3676287819174889], [1897496726979673], [4088298030102841],
    [1910302923571585], [5303449044922921], [3238905490358281], [4156129595444761],
    [4013413176047809], [2070614418170089], [3658542858541393], [5114161742383873],
    [2898374011573153], [2294052514270633], [2764563147941401], [1871057032020985],
    [1943000744058529], [485611967998777], [4237178739213625], [2283877834100977],
    [4833898991117785], [1274198907710065], [1601140461522865], [1123214678235001],
    [1037825795979361], [3151003148911081], [577740022160305], [269965484915569],
    [3978223831459609], [5110231668216529], [3864564177153073], [117085576924345],
    [1622181827446105], [365338133673601], [1105478331169081], [4251971094201457],
    [590778852182065], [1351272684654985], [4067977984911073], [5430519086915113],
    [1718550863014969], [1439316027676921], [2646845102681833], [2743019255407705],
    [4813042833709681], [4609893058943377], [1459940619047401], [2349794665919689],
    [4810479397000033], [1632563217207841], [3791846840476465], [3809773184938009],
    [522493545733513], [3421619918901409], [385779424579441], [5738798403107065],
    [3649224955080961], [6033047763182665], [2559698971369513], [340912488748393],
    [3152783160522265], [613126987215913], [3266089105512193], [5012979949532377],
    [1450341703688809], [3150096756678817], [6630251456492785], [6013949876985961],
    [1278288274188433], [3393021452021161], [4054370441428297], [2907193266410161],
    [6129740591304745], [176237950827649], [102264076046617], [4428365835411025],
    [650495769703417], [203281539779977], [136971041888641], [4628455774526977],
    [5812958651765329], [5202017812993369], [1560833957050729], [4597403218972489],
    [4912222738385041], [5730080442331561], [4952447429927617], [7191334552017841],
    [7492558689110377], [3859087574361553], [4855779727957993], [3469283686250953],
    [570199428884089], [5063326958348905], [1011478454767537], [4805674103823553],
    [3958871519950897], [2191314004153297], [3933494228886889], [570820038192433],
    [6225192361492105], [4208816524506337], [3052469251846681], [1835222832423145],
    [5244246865884289], [5054166691604809], [5377364175314401], [2140148559108505],
    [1036508793584065], [6236842638542881], [6031130362682905], [], [4129526096312185],
    [4477334393384161], [2072127383598385], [670998548520169], [5413178357968081],
    [2751326800380001], [1715301549034609], [5155318215452833], [2991513279696985],
    [8422186639625833], [415412275346233], [3565720147487905], [6532183230989497],
    [1099675624545577], [7757880590700529], [5550783279663553], [1648901226903121],
    [4769744110563769], [1999578193787617], [8580579375805033], [6389660549408809],
    [2076983472895993], [1645615347728017], [5834861534819209], [], [135422668008625],
    [1275851129063065], [6920545957553593], [139217575728505], [5639970532212097],
    [5245304882734513], [5147836093660633], [6801517389827521], [153861587733793],
    [2697040134190873], [2259374047506265], [5193952505767873], [7832636112376105],
    [1898273207217241], [67079397020689], [6972826988327593], [7855246032300073],
    [1113047521705681], [323445595067401], [5464550425708417], [2423891245449697],
    [5024227545253081], [1883379242456065], [5944455827766481], [5125428169565929],
    [7593942211452073], [9161060775785377], [2672268081219073], [1066943092692985],
    [9536164044441841], [3840510034874473], [8051107445035873], [8031049995287257],
    [68887108233217], [6607867167565225], [9355913161174225], [4367978661054817],
    [3211188905031745], [], [9196925154517993], [6023335065488953], [8819965825782673],
    [651580745863321], [4098941882806705], [8800019470808329], [5739818964075673],
    [9721185645156673], [4705734062761993], [10001376589689265], [3855426418799929],
    [8467687542137737], [2314895625028177], [4279380663444793], [4440663403863457],
    [1556456625050497], [], [4968174270798985], [7428279346440481], [7280561717525665],
    [3346345950759673], [8379240552600817], [1056847169954137], [5402788804124737],
    [1326733297114177], [5677529126737945], [9289229901681097], [7538200671783265],
    [6411322729958953], [868404888546217], [3069227585634337], [6262540286374129],
    [5085393945264385], [6066585806836753], [5190551202280201], [10437264167780641],
    [8497153025012521], [4644443660438401], [994453427979649], [5809711298904601],
    [5656811485862209], [10612080674041921], [7476023811486169], [8473365064056673],
    [3281442487459705], [8968957853787481], [2970876588321721], [4598788767107473],
    [6739803637411849], [6364853712655993], [4709837392498345], [4669450315832929],
    [8912938863481585], [3092835718973953], [5810542173091993], [1711318434352153],
    [291400791687385], [8804623284689257], [9737789338941889], [1530219064569841],
    [6248364308698177], [2990533904020105], [10982203669339681], [4955549210588089],
    [3489416619057769], [569307170398633], [10974380158894177], [11364651039939289],
    [1036179025862761], [12165206517553489], [4834820681483881], [1904035526118049],
    [4918064598348073], [995175291525193], [9721158993439657], [1259164418364337],
    [7397642449433161], [7660803700911505], [10603642095325945], [9788478567730249],
    [5885026922343529], [10624557553720345], [], [11074638823592257], [9395697607770289],
    [3195426294381073], [11022344470698625], [3183556535504641], [10931624664312577],
    [1052107966247857], [343146449233849], [13042985988667105], [155948046074545],
    [4423486375084417], [10343379945083305], [], [2415255441011617], [12686648182311217],
    [12174161357668249], [9282175255315561], [1629887399014345], [7396907074050433],
    [12645295177703353], [565936782707305], [9641392263398401], [5856198619424689],
    [3275468940877225], [13024573923009457], [9489856169950753], [12342143058478321],
    [2120144218817881], [5812833160302457], [9649965609113593], [9188354631690529],
    [7154814491640001], [7483111961823913], [4086147562381873], [6495778938415729],
    [4531519542375673], [9900007109131057], [6048882721194793], [7290311374657921],
    [2756534900204401], [632294377708249], [5215901711963329], [13227401024119993],
    [3141763750768777], [8194109847963601], [2961031510460521], [9020763899797945],
    [3614587164314305], [11256730814689369], [681587736987889], [11719740619484977],
    [11220173244305425], [2104040745673801], [], [4248158192634721], [4549278494160817],
    [8646159762157537], [4041449049642313], [3346970820331681], [13595029174708801],
    [14818672268873929], [9151636890985033], [500543747156905], [3142363259529985],
    [3725096081729689], [2771679910128145], [10115834209261561], [6930074102567281],
    [8565217644353497], [5698976674910905], [11677589804540209], [13374257184897961],
    [10567481867977129], [1725031970520049], [10453681024343761], [10451922750272665],
    [2481345306567481], [5469903804160273], [9026183739881473], [3955382030901001],
    [7276447863792097], [15470889516793153], [5312017987603825], [2215546733291641],
    [9808588994834809], [3850948068279649], [9592823839510297], [12642385020142537],
    [15795989587278385], [2987209688061169], [14801096059300489], [15908980586153929],
    [751049976305281], [4225409290441777], [2899446477525049], [1205605543282513],
    [8293269432603793], [7889827438431649], [3253667314362313], [2763164914749073],
    [13954707004743961], [2729000813192137], [8712279727939993], [9263733847672201],
    [13841565734841625], [4209750947962897], [14923374279272281], [3425737922855257],
    [9392152459295785], [14836132282718881], [5114146218358657], [16391811476871457],
    [4878065928901057], [793289351300833], [2228217417510673], [11773870722259801],
    [6498598022187625], [7192492047285169], [10142105195223481], [13935396035738641],
    [8582513309956681], [4173722059258417], [], [5903797588030801], [1433421150971209],
    [92784673533673], [16430659304481265], [5656842851626177], [9080613577954753],
    [6591575656503049], [17391904773678289], [13174720261380505], [1645100274539905],
    [11304708846237361], [2518276588707097], [3426638288695969], [9268258626716545],
    [8167110905329945], [11479384741499497], [2304893162750257], [882200314856617],
    [10058096438256385], [5328039914961313], [15806607414580537], [13987058489706481],
    [9829410431228137], [8175664176894985], [5756275192421833], [1036645730428753],
    [2823737166293521], [16779175419833233], [15524636946938473], [13977437440494553],
    [18016364119243897], [9931750149663169], [12062797459568521], [2351051488841953],
    [1611676696723417], [12153855755923249], [8188034254465633], [8045172530175817],
    [6413826815136673], [15708304052667409], [16487113624926361], [9296245608282649],
    [16773641379945433], [8095049708087521], [11241800485666297], [15775865529812833],
    [12067587317626801]]

private def cert2804175_2s900 : List (List ℕ) :=
  [[16870896560579161], [18443101564614217], [13648557705683065], [13921077385315753],
    [8064507643417369], [10109489603998513], [11212785619714345], [9756827577676657],
    [14860521910266673], [12028594882824025], [10386390611218105], [4329917205033697],
    [13144264630405633], [8149258533970849], [502408094811193], [14071580830450705],
    [3890430677616001], [1994514520831057], [7781575301469265], [5242223189785009],
    [19950766631073721], [13315651058844241], [8651759536081], [16966518310981873],
    [12874193072530945], [19417860104175289], [18593654760623401], [99837773672113],
    [7443438285128785], [14030799341231089], [17376003094691089], [12613436688142273],
    [2633465850365905], [15597484873197217], [18999199641958537], [6429794759815417],
    [6068148509051353], [12208950583385137], [15911378564098033], [2163013758451417],
    [19919430913891441], [7008729202606153], [10737268226906545], [18053432511622561],
    [5535447338344225], [9244554418517209], [15297400977614401], [], [6547625043070609],
    [9799931189223529], [666224285233753], [844213809764641], [16520151253460929],
    [13914630803648689], [1348408855413481], [11273093504887321], [4184676204872185],
    [7885244748973225], [12611117954828857], [20271402764459305], [2209830013049905],
    [1941566655982801], [13493724801458617], [10655739311176465], [11344919565141913],
    [9140865169666801], [2533667869939753], [5315971823810041], [11517251710399873],
    [21055646054955457], [8186054879105737], [4746796986334321], [10842141565342441],
    [19493824633477609], [12648025480550833], [14259090396493849], [10072084312421713], [],
    [1856848818654673], [14808257592660289], [13064032674049561], [3340013336598745],
    [20204743240975801], [20179940136527473], [7640251873194217], [12795031705346809],
    [19949259648528505], [7092874209078337], [13430375094434041], [7509735735431281],
    [22272596671689337], [6894684792210289], [9675839582244553], [14986129843003489],
    [15364849880173273], [16660997308539697], [8445132470183497], [9152072784712321],
    [9783823157920057], [8847525841148593], [1594525343044321], [16868388840434713],
    [9886931665867825], [9079907474153905], [2664487451327185], [13040797819205809],
    [16565873276473369], [16385837169078841], [4465555752074953], [3873239786132809],
    [23582481758205553], [8237006569553953], [13962168092450881], [20011094545718641],
    [8840966009912425], [4749942716765185], [7301860866814537], [6938230145236441],
    [2629410400841641], [16309371591349537], [1839024609540577], [4792433449259089],
    [3266096869081705], [15242290838396665], [10484972876709865], [6165895441897993],
    [17478659783472001], [18283923866818633], [12626100080461729], [18566602447066465],
    [19982353137700489], [23589709159340977], [13776663821256361], [12252749116611865],
    [14180754231089377], [5797231842453697], [6041069274586945], [21431521100274289],
    [10951804122952897], [5871233125378009], [9440475876745489], [10210157248539193],
    [14586467146271617], [13988973352131313], [3709900251537481], [2502592615528825],
    [21088889866897225], [20688932108263273], [2516508675795097], [16835622015748657],
    [12498013320889513], [5046773338160737], [9590793661066465], [8659103264592169],
    [15184827058767025], [7286029335052777], [25862576668541209], [15626155413945049],
    [26176057031708497], [16096316652001777], [], [11338336837506337], [14303471191734313],
    [19559669802455617], [20137334389722265], [808084048571881], [14937979183124617],
    [18646408029851137], [22726072332075337], [2002991342275921], [16032730565133361],
    [12820720842251737], [25641182298672217], [], [10599574520558137], [1423737538412401],
    [16670866769968321], [21827982750386593], [9826264786654969], [21895958627143273],
    [16165970846221921], [8845912724182585], [24616637012893825], [24838521095514025],
    [6860838559831201], [10048634940974569], [4147677556604689], [20256335426465737],
    [1036530865628833], [16830709860427129], [220382895708817], [18984900009130441],
    [4152409881390913], [28092077027943289], [24274704750306217], [10545349620360025],
    [12532761488996737], [3576347938898617], [21492218077491841], [7903818287156593],
    [18511495129317577], [25613573027441569], [8878369773609625], [27462574366947745],
    [20655705980028505], [184852773366265], [7610375350324993], [1917498343950673],
    [22938598898566009], [3462569720241025], [6081536967640345], [15621108236760937],
    [23701235676913393], [5964216762980785], [22778869649542057], [1349665474815193],
    [482088602032129], [26448264875139097], [22702148093682745], [2110157558907577],
    [9273673703234833], [16111071139490161], [14183483244553585], [10247461943451097],
    [15106861107529489], [1566531997555009], [22006444138419673], [19286719737536833],
    [24175809493348249], [8169450706611601], [23859066342932209], [20510028872409001],
    [15441066546518785], [16671244692944521], [22232393074669801], [25709800088412241],
    [27508324745622673], [14403828241617985], [30443959672894993], [16812181443931441],
    [1646069379854545], [28872431785445161], [26028170334756745], [15537434475880801],
    [7686880827034369], [2562618477775633], [18816205681559833], [25415687188181161],
    [11587331373648697], [24681947191693009], [26239550537246953], [1631671047116665],
    [9771081092507281], [], [28040835766318657], [4424517949957681], [25131775023475537],
    [13713932016043561], [12063051880610665], [31685172668336209], [2896277349076297],
    [115636376450401], [5100318630600313], [2555082970179385], [5630091692610865],
    [29917591146012649], [3586036452193441], [4990570010549257], [2424012896700145],
    [2949293664577465], [5130590980642201], [8338834628756713], [6257820527846185],
    [24054762038326153], [32251916963648113], [6746143811619265], [752996302029505],
    [13234887843723961], [17343808805959945], [11419748904281377], [8994166038840529],
    [11729356657752841], [24315757464405073], [399910074278425], [23096227211280577],
    [16412761352531545], [7290322873960753], [18393974188688641], [28577659721557657],
    [1132058903685649], [5321010383316553], [8105172623166529], [], [20159343508053409],
    [298434893810089], [27869219554397425], [7641357425999257], [9533293255371601],
    [6890481871616953], [27343621856248513], [28250809794295201], [19071877650754153],
    [3966632289756889], [16185913641737737], [21046838436553465], [4010902023018601],
    [21673408896958081], [16209649955049721], [17246190271661185], [15483560489619793],
    [34358785028031577], [33698056563736345], [30092273688899137], [21350180292267121],
    [28438211650877809], [23702015195457817], [34275299838992209], [29910960909428881],
    [24146325353141497], [20209377664327489], [780372304475401], [19962739316023009],
    [34333858688217097], [32717793656669209], [32345887008321961], [10824305433383017],
    [6071759014503001], [21595350385258129], [27204633820676881], [29822904925259209],
    [20567645383429057], [19897337710682329], [33116655833487073], [27430143958140169],
    [35427493599796393], [6770261710151209], [28924897417470097], [25198802674218553],
    [26372194894182817], [14975424738443425], [1242580125507289], [2311961294759281],
    [16594853259871657], [5416080938606857], [30725157349292977], [34772784247902289],
    [30398788230835033], [4806185572284433], [17598107140022761], [10201679598064777],
    [6191230133883817], [3898408291079689], [13784655863930977], [1584046085982361],
    [13330349163274945], [35414509743775705], [36275832546185233], [10875568690672585],
    [9098945435644801], [13590358285546897], [7697912542046689], [17773269143878249],
    [20135036596301929], [15093841433132401], [23895576734531161], [3145364160238777],
    [31437304186196185], [37047994648641937], [24185292656440945], [34922327633802673],
    [37593210786782473], [6561607554007321], [15178438740368929], [14084774881333129],
    [6901487365343281], [7633043434337617], [14778346676095753], [10247660244429409],
    [634340626995937], [35534560623742657], [18025872489285385], [7133910366279337],
    [24246365502015721], [395265992502865], [9127701701027233], [13752400944470665],
    [7867909985598049], [16614582105148057], [16607891471043265], [16064852624939353],
    [20897840513585065], [24475642260102433], [15266685701645641], [31452483183405649],
    [38775408338229553], [32008506000939337], [27759930308323105], [38243245990580593],
    [32839192833069169], [152415873348769], [14000491433339161], [14020012624058113],
    [34675045404777145], [14803222871353513], [372235246695937], [22440418023074377],
    [26757214202529385], [36083019206879017], [37277740366583305], [29652387900395185],
    [3675794861972185], [38949959081698921], [5755847234818249], [36152724219763225],
    [2213116631135089], [15837222151962745], [28377478771171825], [37786764921380017],
    [40255430762548465], [10480280279263369], [37564536944045281], [8784338609630497],
    [17638333647216409], [22634968132419577], [5831131419291025], [10890375778315489],
    [25735467032452753], [24170477186417545], [9886920081080233], [15019383308548033],
    [7592083665542377], [1105169527068961], [17595403233579313], [39479450738216953],
    [12415055173324561], [12972210714802537], [24094777322349577], [12601177421060713],
    [9664589524715161], [32844113782595137], [], [17922296890144585], [32667376838791249],
    [30049701127143961], [12631287023952913], [15775970382405529], [39194616335767825],
    [33085526559859201], [33166930840677169], [34322127444995833]]

private def cert2804175_2s1350 : List (List ℕ) :=
  [[4600099611169633], [40542818985858505], [8307243177805945], [5109722232450385], [],
    [22073917959448681], [26024855362406161], [36399930205350217], [25581134182807057],
    [41051576793605401], [38287678632713353], [23591217624073009], [40684090839972337],
    [29059006687961233], [24948595961935825], [27582450098002081], [27614446731211057],
    [16603220140279945], [40611971838595609], [5419030176848089], [35945372872650697],
    [21403591296315985], [1422701920538833], [43834418121915625], [23150694406119697],
    [44276439457437433], [21335456735848441], [27520282572799969], [17841600140949337],
    [2529934593142945], [39158158571980057], [18864382401931777], [29057901272156689],
    [28919193520421065], [28679242806263113], [1723192662929089], [39012344257376233],
    [44175721690438633], [39662315219817481], [35097394604134801], [25635789213879625],
    [38354903158260313], [34080528972935449], [33249669035206009], [41345487637246465], [],
    [22108933579551025], [29332819654007353], [16034928369556513], [29344966306695601],
    [447920143686409], [44572475983036465], [41086344627946153], [27869563658825617],
    [41814031527859369], [1989875167612705], [29031620548043929], [44944570003884769],
    [35865635449569865], [3889785270053593], [21079805724197977], [12077507206221937],
    [5073998358412825], [13972419622570081], [33736534686967753], [2585051820668641],
    [2974759704296353], [37868767266156121], [32728153457072089], [16887401169052129],
    [19386113615123329], [7869022393811713], [45587780126640361], [9063521689319113],
    [8022295104628921], [1696163385092401], [12603397842960649], [6646103078491249],
    [17211123363673849], [24895917548862049], [44434179679707505], [11050149357183049],
    [20854209837685897], [22324631793698257], [621261998852065], [36973775123300089],
    [27968847815022241], [39492911129297161], [35064812943632473], [34573255646212273],
    [41083968142717369], [46098313375753129], [27907795539318769], [6702136843083985],
    [27239951736285577], [10029438281699593], [10792133281062793], [5812271483282905],
    [46194120267344113], [23663437454917537], [32591850292317313], [21204211922725945],
    [18135871485658033], [25393755459712537], [5215963053887377], [33074612274045385],
    [14594036687733577], [28416576304096873], [37786914624844009], [6919299788279713],
    [7990223049734041], [2880993249605377], [27223114818292033], [], [47661878278430833],
    [23731349779195153], [34901263018798297], [44751079434004609], [41261855855268049],
    [40015905291725689], [24705465289843081], [5095232468846641], [38432258428434361],
    [32554702188801529], [24728427648272713], [44702163917311345], [45585001954182961], [],
    [19820515689778969], [49052802251096569], [1160235218783785], [22378123529319217],
    [13931028298879273], [243960180079729], [39079455838287505], [10662205661713657],
    [44490782585292577], [3948389825930785], [13672837736985001], [6390135272637817],
    [37511146412908177], [19461586056007729], [50881022976638425], [50227831184529625],
    [14719094430934321], [13061016001233001], [12436735647698041], [50855409227939761],
    [27394548887154073], [21879256237133065], [10319887424662201], [28750430295913057],
    [3587285812673809], [34909020792549073], [23078189359298761], [27822836095708417],
    [37751367470215513], [27698283456475657], [32477471933967817], [52237327051000417],
    [48918583973704657], [35059609608110161], [16740229304179105], [47545522896283057],
    [6480403934915689], [9961623772474921], [9352350771862513], [7154392926103705],
    [45164784223388281], [24589359606787921], [31302379205020849], [13174030742291017],
    [39422540109576289], [52997983479757801], [27642431913938209], [6330546513358369],
    [32633597838866665], [26233409886683281], [19262067717585169], [44916136421788129],
    [3721854509755225], [51949775478267865], [53283085364290681], [4278252132875785],
    [36822987067782049], [49836309007840105], [35207397334000369], [24434375087064289],
    [49984624310385937], [27473151246512833], [26459531091914281], [22629552719417617],
    [35730000869925961], [26907346476638377], [7743936052084177], [18002094142638265],
    [12799635661213249], [28463922659134897], [27300995010765961], [42718290093950545],
    [4561178851508185], [], [33301660685834713], [11901626680284433], [54117122100445849],
    [3243764224173937], [56149010214544321], [36628386497312353], [6058241186762857],
    [15676073006046937], [15883536936926593], [39041095172824585], [20643992750935969],
    [11093653680750265], [26002470346441369], [43451381723992033], [880158167001577],
    [15750995688726841], [44832408071856721], [846264327603265], [16323991128387097],
    [25343037355758145], [9876519164264089], [54501741611045017], [16120409872953793],
    [5036455171341889], [26991732355948369], [40278061704671977], [32144595098425681],
    [39978093768760681], [54290930896621969], [32897413099339993], [24467212129051273],
    [9661438734218665], [38290945903110289], [24931742787709969], [42212266934912545],
    [2988897658596313], [39786895036870153], [43999966716654313], [6996744266469409], [],
    [9156738903613921], [43374600077497105], [3265798647052033], [31564693521662233],
    [35887040761341169], [5400466703007289], [11246824663596937], [5149205945699713],
    [11715082288760425], [16101662625330097], [32083997219943145], [11609562683050921],
    [27491932434808921], [39378472413701737], [16591623840177409], [48558037097951809],
    [20456208381247993], [36770760670316689], [11867065760069545], [18637569470125057],
    [46050931612973569], [53249329587332113], [30491430796238281], [27500439741408001],
    [23658101589764209], [31685762277287785], [38926919335733545], [26236053297076897],
    [3737503417152649], [26004786346639753], [31982842037534833], [8264336339564761],
    [60138643327409425], [36349065244758457], [12620507277450745], [53891272419511921],
    [29600049250094521], [11891528540940169], [33069286367586673], [23578506408293593],
    [39158140301780473], [3745077536673841], [44363220302827969], [58232170251362041],
    [42416139997721233], [9766830420899449], [614080081334521], [6815549870175433],
    [6891864521725297], [14757222500200345], [51543469107023209], [36267936880296865],
    [41451514036984321], [27097853652698833], [15306210114512017], [51545433076214809],
    [9558497987843281], [12607203279175801], [54722117296717537], [40233261371092609],
    [3359244184254793], [56173980516051745], [6374735766521977], [16926068971649161],
    [2056633605248041], [13976365445344201], [48122019150118729], [11375036279684113],
    [805314178148281], [57492080896457041], [64054178516432521], [32550082090354945],
    [50617531428898009], [23585729837920273], [52439898225406561], [58086021705563905],
    [36213093993406177], [41782057044967849], [52510008303252145], [37158520992493489],
    [5473162910056585], [41486347563730969], [37523308406635489], [38736713813503729],
    [42191212171399729], [51659954309068057], [64436739235414081], [60786358827890329],
    [1024855568263081], [57970001411161753], [7158007248162289], [38168883395780257], [],
    [58704627843475273], [23622561235599145], [51549186373384753], [49078721667760633],
    [49505737382215825], [42972702561499201], [53625373381839169], [21852351015470977],
    [43064650118961097], [31295119675385017], [29529042077507281], [8734552768298737],
    [63445866169447633], [23317300268875369], [18670295095214065], [6929202266175193],
    [56349333593763289], [46388781829388233], [6417230454155161], [15718276141238329],
    [12220421954615281], [18539249774273617], [1689878880906505], [43022321940533545],
    [21900350139599065], [55191805429113649], [51180022632005017], [31663528951631641],
    [3427632274091377], [4082657754778537], [1361078405264257], [22097351763949393],
    [25265730003897289], [95587621159585], [45942648845422393], [1922330832461209],
    [66377054837058289], [2618631821844697], [47887786833037369], [21964680472665961],
    [25572551351677537], [21902542778234665], [], [57550919542743337], [62051746604239753],
    [62291090704762921], [32299235636675281], [52887405532688353], [28246752814053601],
    [23383816006363537], [59099982308714785], [37690511160869401], [54840134392544593],
    [16602629697776329], [11722445480231425], [69069850482922585], [51750003084981601],
    [50377996657130377], [11036299844523745], [33638690053608649], [15755188661387809],
    [58175160845973193], [66508695980159785], [70902971318264257], [45004741641878041],
    [22748451787035745], [27350570290885633], [16147205375743705], [36606547166387641],
    [45074634029600737], [50300741846667337], [], [13615686764035105], [54265790097170929],
    [50902361431243921], [32223607920766705], [60853752637881025], [57368048305550473],
    [53710429605216049], [5635037680485721], [43227530476963849], [27623514709310641],
    [63596939684742409], [43969144736469313], [21325512517123369], [12037690410604273],
    [29235308009436337], [2370837511919473], [53470427197118929], [43460706466984297],
    [25553804381443321], [41830997853575233], [49542942900757177], [23800015727853457],
    [24739516246181857], [23213815549212313], [71808008431678009], [70316883765412153],
    [51454344382420513], [63046606922608009], [67101809629570465], [20742999137567905],
    [40377615353217769], [61590767308269697], [15682865909769769], [12090574510973305],
    [13914933339618193], [25240714248100705], [66083809743382993], [32791934684105713],
    [72284746879820017], [74410295564725129], [35314316123250217], [15463227951221857],
    [24426418093311361]]

private def cert2804175_2s1800 : List (List ℕ) :=
  [[58761260528149657], [57568070027257729], [35778679312892905], [53188137332538625],
    [69413814052361977], [70687728921513505], [16435138563810457], [1832043067936897],
    [63741416470400113], [70655576618665585], [47507241833043001], [74431254794813953],
    [1163921146891897], [28365314427410977], [29097374227167913], [48996952366983097],
    [42376407692834401], [3042444891771793], [7074976142951473], [37171410041301145],
    [5214847164206065], [3239347230410953], [60830960137328761], [57627137216229169],
    [54088234633887073], [74028110067103033], [18285885715647169], [76160074638031609],
    [16389189098491273], [58450608811315345], [41717322486580393], [44040655649182945],
    [13323809056251145], [31514854060816585], [24014116347539473], [19028923504037953],
    [49246075100963017], [16630210037435017], [57868238900941225], [24315848545539097],
    [74810286162552721], [], [47665448552934697], [38161071737242801], [18060777563242177],
    [27926172512167393], [12770687044934233], [69948190913956345], [47648719288087009],
    [11594796672073105], [44392099957920913], [74413298393294641], [65248689805836265],
    [72481700840441281], [70244224636867681], [10457547272003017], [2614539650777497],
    [75126877159370089], [10635988540645441], [32298640665233497], [1388409894572425],
    [11611963493473225], [10280080008442105], [77371536314366641], [9155374012821241],
    [32888122696540609], [2862915787667497], [76641748340549617], [42961157807403385],
    [79187906764400953], [28465162023418513], [45490847570342617], [3201902480091457],
    [1430287771190737], [40998252648851521], [62008074209682721], [6919857048186265],
    [37271707462018537], [71876813170772185], [10556914601234089], [65135943873861961],
    [46747802876319505], [69388939296228553], [26020044320775313], [18648087760728241],
    [40036883617644313], [52726879975798513], [55180512702599209], [4877163335066257],
    [34910890527966937], [22891531151942569], [3922709935619329], [64815526184733073],
    [41498794733449057], [5258687250233881], [], [51172232132978401], [13657531933923193],
    [8814114927960001], [55015307091717865], [46507541202198049], [2672591552422873],
    [26061337061707609], [64930196403075865], [78989042049685681], [9955467594319129],
    [27556550513377393], [31901920006718113], [72433349089163113], [54896691610276825],
    [76127393885936689], [68805335294610217], [24586072907908537], [56881698491108065],
    [48124650386196385], [80149301213045185], [26409320788213273], [10894709027941729],
    [82653031288011193], [77975000058435841], [53704513109618401], [16314317834654113],
    [33317017524204625], [81907114546827049], [60629351267018473], [4286468609126545],
    [18490710679339753], [48542322114617137], [41068295731789057], [83861898086863633],
    [23216803944828673], [39684084367648561], [63617281046124121], [40445132213142409],
    [56394356268409513], [20752755436099801], [59075138655996577], [], [8420254575831361],
    [71013171209493865], [34620769695089257], [18941593259216377], [16407032561806441],
    [51959927152514137], [15478586929785529], [57335839333070593], [63373667680593937],
    [66264458508306265], [42890141417582785], [21401521594548001], [19657682180803585],
    [54433338499659625], [7008993426358561], [44617704653106313], [35231758900657825],
    [16018458154357369], [68804352898357561], [42685199585307241], [20337836868046153],
    [78214065062680849], [28725444044027665], [44437299403458361], [15689653571123065],
    [83547317939526505], [6104824107411481], [19296135534826081], [80171647587837121],
    [70314944042207881], [16262323690330033], [3583046536738561], [24353057321489425],
    [84841563952151113], [71788528948703137], [5895890841812833], [66567795044268697], [],
    [10501422977052673], [30968473283217913], [24406597095719617], [61691456332650985],
    [14794159089415105], [19168566578972113], [82300173360304561], [29698703148832225],
    [59845133592688609], [39960525541543825], [42574177794028969], [45778666872988009],
    [35727066515627113], [72886435000831321], [14689385186239345], [83766084630446521],
    [67131391018880113], [83987490811125721], [28887049510832809], [53075250356201641],
    [88756109662506745], [28672335078621649], [24956584264026601], [], [72004916776452193],
    [23742092479811497], [19132637987014777], [49283717207502073], [72939043784919841],
    [78531663064923769], [30968227252889497], [32316256107782305], [41735638505302921],
    [2528877239740825], [24465616795820593], [92546511917254945], [66671379584327449],
    [33856938540048289], [34727101045904905], [65593087514956873], [86874480190295905],
    [406525414921609], [4352142243614929], [8421854298427033], [30392023451507041],
    [13376555088854857], [37349572480259545], [24200003687088265], [91508999433158017],
    [25511691956779393], [62633480273499433], [40597729502147113], [39245902563963313],
    [26367080291626369], [11916518445792601], [67879172604512257], [39649688689382017],
    [13965579165332713], [56654700412733329], [19123520325344569], [84807797086698529],
    [70503905158198801], [49406863605721777], [32260314946903177], [48689307187670041], [],
    [86846017420155529], [67000783617868753], [54975920463364489], [21738221653734049],
    [52354015443674281], [82902616965790105], [37474002221131009], [30661571919424177],
    [45473849804552569], [19928797134749617], [2005579771663105], [5182665792798433],
    [84351489401999257], [47669139768347497], [59519866763398129], [92400197559198265],
    [32936716508060689], [29179989965898409], [14151331408925257], [78551072690407489],
    [11626766401169425], [47810687532935233], [17734491005459881], [19741603713135721],
    [10457452856982433], [72334970103483385], [72339032478318337], [14420645006874913],
    [43671959743668673], [23446492798155001], [92180474915713825], [24499892831466529],
    [77057624235445897], [1579585443258265], [4768811887759273], [18665806287780625],
    [67759204384923529], [24098916864008737], [36641897963820577], [89707135452660625],
    [5167877076623977], [95444361516605305], [1584776242854529], [], [18204493293185809],
    [63423238097509585], [71894246200455169], [50967695150039425], [39458846630644897],
    [51323868348015097], [92303758320488017], [54586518737710033], [76573193807421217],
    [42587512688653297], [26464725707254825], [18730594764289417], [], [16444012655760265],
    [79112661486558001], [40253076627755209], [42506835850582489], [49448580744052177],
    [17954763431237257], [84513595048591489], [15870805895032729], [75092141954819089],
    [97532082164659321], [30576120256288993], [3200473065549985], [94622463914513833],
    [17598224630190649], [82640535354466153], [68630460912162769], [58848539559136441],
    [76215471348415897], [80756830445417569], [3371247389513137], [66302106736469353],
    [103058999989761097], [60493868429724577], [65153213474023273], [73636170998956297],
    [97794512809298881], [29098840224777985], [12457584649798681], [56362158972626833],
    [83794819836917569], [7260263037501049], [100884615239462233], [74946184493997553],
    [25423625667470809], [4738556968951705], [19843326366165121], [70861168001226745],
    [31792839321777361], [12655267969414249], [98242512848862145], [98428880498829409],
    [34598413940020681], [69235184145133465], [95409549901115137], [14043852571742113],
    [27754727524735033], [61687125258644713], [55066639623354745], [100259739695035873],
    [49825799705684473], [35554691624293921], [59345626884264529], [17620968144941113],
    [67527561565286209], [8311212552855073], [55385295542227897], [103865282509342825],
    [27549750805251193], [95223590953147777], [79890291945746881], [5093195181370921],
    [2592577973959297], [107067085538532961], [6475266878602825], [2378002265863249],
    [31998594393598849], [104886115643566657], [5846442366278329], [17902626105099817],
    [37700724181706041], [35550076646414593], [16098263276478889], [15733712457026209],
    [71488549565949097], [37078998567453553], [25703494975252033], [46914758760133681],
    [96538132454727601], [51308049305627689], [66380435131665769], [86052651459254593],
    [29544953748490777], [20318179064378521], [97754401856317417], [9333013914055441], [],
    [23196553573961881], [57975217237560193], [2354296359698089], [40564869837383137],
    [98405782164676393], [71238207950620057], [8148349129724281], [68567496200896585],
    [37617808411023793], [73929399286267249], [16291427992999345], [72605130112720633],
    [83983976126998273], [47951421453580969], [75766253417696209], [62957887591420753],
    [17735513314739425], [16856888112333481], [19609579921424977], [12029824313532169],
    [66472211576886145], [68192830499999305], [59137720902721633], [33603472139911129],
    [61616192020124065], [], [59116177720693129], [13032195457588633], [97748463472645441],
    [107123611710906361], [96215359264289113], [38432531664702289], [31813415689572721],
    [57187075338298273], [36160547475997177], [80642895234253249], [68251267839354289],
    [22959466184187289], [99536177502065641], [85000864374731257], [50511299658810097],
    [45145903035690265], [74976771192604537], [82442310764767249], [34426319555753017],
    [18071847246675121], [8912650129663177], [25117283359241089], [88108695949625737],
    [67013539259657545], [105867030730444897], [6437260804565473], [113076374982181753],
    [21845893679454121], [3848681921387521], [93167457105676249], [23636509338462409],
    [12943188104152153], [38563281321314689], [84211338180547993], [38057180363315569],
    [2665275588898105], [107086536603058609], [57082993265085433], [15338836334753689]]

private def cert2804175_2s2250 : List (List ℕ) :=
  [[44176486928583025], [89667793288320913], [90753057754712833], [3031061804851753],
    [3276410028196873], [40011755155695145], [21338972860570465], [5035545272956129],
    [4711579098325033], [97897227493209433], [54245694624706393], [64007999883896041],
    [88220019955126537], [83790974882550049], [98045761435370641], [42380184274219873],
    [112174756163871025], [99635324481269329], [111700280781194785], [38704068401907913],
    [85998632150763385], [34630139963426905], [15388184113337905], [68564253736952737],
    [29636514467343625], [32060485126983793], [35848550371803625], [74776489679634577],
    [71656871821185193], [73463872998755521], [50300024088393433], [70368898272437857],
    [71606162362836193], [106546852241194537], [90063531696259585], [92971777822564729],
    [91857320293293265], [47836693816583233], [118766645883261769], [37808433173930353],
    [28125538697721313], [2095842483041785], [47125079696989057], [167901307301113],
    [11096625491402593], [3695924446053529], [], [73121884537798105], [35455479356340313],
    [3812659381616257], [94329990321294529], [38112110670140257], [25089964550215153],
    [119345458003797817], [15919130198924761], [19828880990511217], [58148737605386089],
    [72963967422206449], [61305259314034849], [107902256358990193], [21739663898618761],
    [3952186202384449], [82582609494086209], [59723696368383433], [76842898842030169],
    [40082862871807081], [26256169397587705], [115723776146938177], [100073803359790633],
    [26962580608699969], [41402063009142553], [74880046151020657], [89283704219899513],
    [45009078342349585], [67323270614800561], [113431671291127225], [101144011563113185],
    [57051899822030257], [69547878569183401], [97048254927353857], [59096540734009],
    [77748758645293633], [73891838671059529], [103828366128542689], [46888379968235737],
    [113749711320990697], [48314451655520857], [39601398917923105], [48945955899517993],
    [16656898095802897], [39779316784620001], [22246217087290897], [46326530124864889],
    [80194890846636673], [50835361817462401], [121833279835143577], [19355998293722665],
    [79135989836579545], [82577887539196417], [37939136761329553], [92320643027567257], [],
    [67421515425901417], [35191790849423497], [48289726955698393], [116003118149727169],
    [94581657947672401], [47309075144897617], [13854027862752697], [120359456124361393],
    [9178611982322617], [65422781536759609], [29817238027510753], [86835606397673617],
    [17505334913194249], [92651926672502401], [102715604503087489], [116583183703404289],
    [66185617708306489], [42581782967813881], [80569188442438081], [13430959290019105],
    [119008831363695625], [71327551937183161], [64522901678725513], [52790001612510913],
    [12014278756163545], [38976024695449633], [], [73116263022332737], [66977472465025417],
    [127279696609772977], [66028325397984457], [71740519955213113], [61206803894862193],
    [9565353277866409], [21608224809070201], [46805618190685537], [124781792998098721],
    [117140899281822361], [98065222531186465], [], [40291715528737033], [29263561113718513],
    [48386865032738761], [113267029385756353], [89379216835197433], [84497800036215385],
    [30869351432563225], [14126529171888865], [4063454829314113], [114852644273019409],
    [90575913625603561], [59494247863499185], [83998394435705929], [7907381373475609],
    [12548826325061545], [91751629614190225], [8271192129669361], [79450447434978097],
    [61916322043998769], [23812305062290369], [79108014404120809], [89279357866662097],
    [49224433019358073], [96177351961293145], [123516081927373417], [131998466230736473],
    [132614418991148305], [23769785601007177], [109856748945595129], [33682444486950193],
    [115406557024237417], [134509984233597337], [75720655605950065], [19766392104444385],
    [9254269723318489], [60834126916975777], [7054544580645745], [59050577754586105],
    [37378549239494017], [114070636246350001], [106546885231899961], [110496866944289569],
    [37184287135280401], [120021754220438737], [7032062802387841], [3606040393913161],
    [79619230095395449], [114736805232014473], [26432152784348977], [17866388427535657],
    [77097722607820321], [24144540316273729], [119544777429646633], [2496299316310297],
    [94370383379472001], [97325910365805913], [52337169211431913], [65872068212291329],
    [16945291628421745], [15420846000962593], [96817524702384217], [124687784658460633],
    [75346870875854449], [13481972042717257], [6736043654982937], [137018317932111457],
    [32190270126006841], [388525488058369], [89389880818811329], [54352178504852881],
    [109573842241853929], [106140095136946777], [113921266621197673], [17755874097190321],
    [43474866759024145], [14234946182161441], [79707564849584305], [123645937272364945],
    [84583779999663961], [72370675130352145], [129359462809329145], [120876535184194633],
    [53417614171689889], [74453192381738977], [107314568167842361], [132637484379212185],
    [129162764548056145], [44612793142436905], [36380852075418985], [131757856201142833],
    [106802709424440745], [78426592014234265], [62479974908493529], [90252531049411249],
    [97496672905254793], [32818073209578409], [80476986883792633], [129331637780465233],
    [132616355048813281], [80836176230110057], [124549833250069777], [57057632036909449],
    [17256631484710465], [65394151233884617], [63190669314892513], [38866151326633849],
    [67921414518343201], [6243701147572849], [], [32047198009075705], [2805901175615953],
    [106793958722237329], [66154673810821177], [62171964755726809], [76093651296062089],
    [88821155570618041], [96618371867923201], [53622174175147705], [92333316306009601],
    [119106442821722953], [12168418642848001], [113790478304431321], [33224302097727745],
    [136803153197281489], [46530384545241913], [16351341902676433], [81330738187738153],
    [123221332875693025], [130447651919200177], [2914029630799585], [126787426063303321],
    [15634698317052721], [47781481065424297], [141884831513277553], [74713550714547865],
    [121731264703701433], [67631842507384297], [103442454480716737], [86434375775626369],
    [86930047346367073], [5530311249769489], [128094059681233153], [56917514615185513],
    [80044432418745505], [21712000893864817], [23330936282226745], [34574618270448265],
    [58846381421768977], [56591166427699705], [413033586791401], [145509809544245017],
    [147009374980466665], [12469594485687889], [100191133293019729], [78917072716614913],
    [59252055830843905], [113309631465826345], [19203217617585817], [129738516534343921],
    [70230201992741233], [138956937253582057], [46087182365322121], [133607801097597961],
    [119255522393977033], [44897286047726737], [40054810746475177], [148403925227255905],
    [42745870097212825], [19789863604218985], [141388111882735201], [137692303197006793],
    [31926965505595393], [2474404257473353], [63644152149922009], [150866683476086761],
    [59361197244216193], [124238937317835097], [66476444977886017], [109875553339367761],
    [20874189895278001], [60442951260041401], [135228931779216265], [140324891164292689],
    [46978550312940481], [48938976814765153], [123869573833337089], [54047196812541865],
    [129204686754396289], [42266064144958705], [128969434190363209], [91695425994711865],
    [149999972101272049], [13866481746704833], [37738598703581785], [138811425435033121],
    [120833842110418609], [82136835882741865], [82117112985940561], [112783431316246441],
    [103500981629022961], [66113702868177553], [41966525359453321], [88728157811344249],
    [116560687481382505], [88216976334021721], [142976034712748665], [57139002478377121],
    [142766430776584057], [102699984487982977], [96773383040633881], [145081010367000913],
    [21391904711320081], [64512734949948793], [138853041444503689], [99400649201086489],
    [144632603479571425], [73356558190673209], [134435379332957257], [51506678714539777],
    [91503007293355921], [76876957210241785], [8053695727353649], [118721969757267361],
    [10742520853076665], [147258360793066849], [63572234957564089], [155014169326965985],
    [72991527553066417], [231700212636649], [32822997601355329], [67337185259432113],
    [121796849993914657], [31523139557908441], [146461390909816609], [47877675698579497],
    [152353443793895185], [10237911340380889], [85247903874103489], [38993695041856489],
    [96805341999894025], [60962485686672865], [12610663086480001], [91633813554807169],
    [73875381211596241], [149682203947058665], [111912715197502753], [42696310944372289], [],
    [157545478715851249], [46207759918101265], [79126323005182105], [9528606509593201],
    [2948521235546233], [66196682388264073], [130601222015633905], [86731355713087177],
    [140117864501655049], [117633027717749665], [83479287718178017], [97667889334356457],
    [15668745781146481], [160075518789271849], [52599807046387441], [128163847810668385],
    [18591767855411713], [35649834192744745], [86698881523646305], [117561235539626785],
    [96544054902879697], [95274404682396073], [90340498949583817], [48253650888331513],
    [84215289840570697], [97711028921212225], [2848828150509961], [52742246609210785],
    [31605836017394809], [89444668670277937], [59606823248486809], [91340894912089033],
    [67384821736578217], [3733572114946753], [82928820455035585], [77746462866744697],
    [76513684992009385], [67084083000386209], [146994088655737177], [11313360688644193],
    [69475398354554929], [1592824400426977], [107137975431876481], [108380448202768921],
    [162654940671401161], [35417187161385241], [7892803355581561], [45785990374085809],
    [160725356796768241], [31158964267401097], [133301583081502705], [62842938894497113],
    [118506457724835937], [48938959018051561], [95452542297119641], [116978652867140689],
    [90866329078236793], [115051389845645569], [145157275149266545], [55101004096891321]]

private def cert2804175_2s2700 : List (List ℕ) :=
  [[68204131990628425], [72024948371666497], [149800419849262009], [133083269387446897],
    [150620294957181169], [9175975194679801], [149475093289783585], [153133692089913193],
    [49479549138244705], [83574227988427177], [152808433455452737], [98584146620053441],
    [141911156736673633], [13648386034964041], [103376201861310793], [46073020103680105],
    [41811815110520737], [48082549585220641], [50255949656251777], [27415484813052457],
    [69089813989695697], [56799233419295329], [13375596607846201], [160798372117859233],
    [49691603226823945], [38385170878643185], [127015931324160841], [44549682797011057],
    [19038597979940785], [140817699468121225], [46811409419078665], [76594354619285161],
    [123158494779065953], [163417400008500745], [2290924569607465], [71499629285408185],
    [152729891243478481], [156515680356845833], [58117930834275841], [71245325517975625],
    [67019355265964305], [131409703932088009], [115394808951073681], [128826632084179537],
    [49009907369750833], [108651562188728017], [29302954856745865], [55401757209145825],
    [41057777585365753], [30571379390193097], [89965623786965161], [106833671697969505],
    [37208745667264201], [166605063801935833], [124711544540049385], [17333469626819761],
    [147103898846765305], [6435760568983201], [115711499160519889], [82722507618986377],
    [3435639773608753], [90940643900217673], [54875446347343441], [], [98957632034603281],
    [129949923122812465], [94744368940518865], [150352695218265817], [113361148358414713],
    [84983386116362161], [32509911629803969], [135427076690496361], [15195165220594657],
    [69702326671138177], [166362608655817729], [122526604450569433], [35477102644971121],
    [81024579647426041], [68085219725748241], [35827021359313297], [99442154884029409],
    [164310299130713401], [135367143510957073], [72581532874056985], [97010022063810769],
    [19592510654404633], [117207623267611993], [35789780907796969], [44991979649799121], [],
    [64709209453419385], [64574712068540137], [81435759338118145], [85927895775192745],
    [171814106989715737], [99035955331409905], [28960908079068289], [166098024819896257],
    [158673286798705345], [125031587440654729], [3695460213253225], [110289093251177689],
    [51994031109894241], [89033110696878625], [1928400812462497], [69039372740606017],
    [146413584700686073], [69466555824797065], [102959070797426377], [166014144735561385],
    [56536749060412321], [69719151116353873], [27095307363418681], [96920432073448057],
    [60378414418620817], [148462133865259657], [164500026863184601], [17780417721623281],
    [57877759601353969], [43476400328074585], [181013906761369249], [86824641160257121],
    [34743768522236617], [52385149010054617], [24983078502197089], [80467895385274777],
    [154365605001540097], [103542083364194017], [7318085908834801], [82617339212887105],
    [136845521128439761], [25135131194149705], [162584891494348969], [60975986976020281],
    [92868059449205161], [123260562135237361], [132902133336495433], [75842674119601],
    [174702179052269353], [150482147845495489], [50252038510871401], [19498822877127673],
    [166960285543534081], [132185574933001321], [131991490014400753], [48935783286106441],
    [86933214033552457], [30998478048854761], [23465391860429401], [15391528983177097],
    [115881174474655249], [7432181469920089], [140691931792834993], [179406743168939329],
    [72336484638671353], [140660968664651257], [17425038850271809], [59950742130005689],
    [149154505894091905], [154901513907449065], [11799551482786825], [182958894653262673],
    [87287077726719049], [165279009026912881], [39935412669070465], [130555336076212321],
    [141828009009072073], [23313557432119873], [146045904301188889], [73716225516797809],
    [27322784609756689], [145837735976287993], [130787264481655993], [], [154561803634046377],
    [85714193949306745], [83511818087797969], [65846162958951313], [35897246947520113],
    [117933625599824953], [43902174228665113], [96177002310214393], [161434289631873001],
    [3686567113425457], [146833364005889089], [79697219012604145], [66969041258607097],
    [158311864709890753], [111127888871764489], [176306738262911593], [93357888882514153],
    [3423206174598625], [70542023039931265], [123371955942590377], [43188817851548041],
    [88346731040792065], [33576795925799065], [77398621036972873], [30458393922294937],
    [90037921908253153], [176148887757847897], [80971543070829553], [3445569127736089],
    [151117045253182009], [129543976639384225], [96205227621537745], [190119085501448665],
    [1943199202059025], [87034547390037913], [45900242810916433], [140796244752665161],
    [92697394891551745], [18794178824983657], [159707450449925065], [185955888834498745], [],
    [62459199870419713], [164372631243222697], [114894610426692385], [184294771869770353],
    [65127472577389993], [38507745832468441], [195357001065396193], [160917227478560809],
    [13712026169864065], [68945678375744689], [149318520549589561], [111378240269945401],
    [90001213723017073], [48247862170131985], [], [121854155220459169], [117623325378274585],
    [44866547944081777], [119936930228225041], [183839572568265721], [40216246732109569],
    [84143701761033625], [151010305685398441], [6422225498660113], [37056992163284185],
    [177917710182743521], [141557517275230729], [159892099704161113], [25372944363761593],
    [148741661990546377], [132540909511907017], [111123992145816673], [3494853537362041],
    [45938950202892769], [15605815149426961], [79225210617622393], [71252857305580105],
    [185528800818090409], [139222780886682145], [177298140681147385], [143573128066066945],
    [189207608922745345], [144987213067936009], [33553818826803265], [91297540954697065],
    [162763762095820993], [24392128712449177], [166965049847824225], [176618669141155705],
    [44272522568705617], [17538635655901753], [76470648719683297], [110328486175861321],
    [109177027789367665], [172350293627037913], [], [142634294099726185], [67277389347628513],
    [30946458910589569], [12631629647161561], [54544172614511953], [93446292580659433],
    [101704879691600641], [137763614395609465], [119250297934121041], [27535118685704809],
    [97563689572893937], [1188604217295793], [138801756531228457], [114806691211743385],
    [131871363300812521], [149550834949206289], [152439372548809921], [8214717891845833],
    [54988838048682001], [14413627121566513], [80971391506959433], [141883973380996681],
    [137683684679862673], [5740389352404697], [69108512824160833], [85652074262115169], [],
    [104312164270818529], [99144308017635721], [62288381471111065], [8586013019514121],
    [96427590446212393], [78522420425934913], [205854684876509449], [203934386124953017],
    [4360656550313569], [135397124552980417], [144133874929956025], [20730095663080561],
    [125604188292244873], [33182186107718209], [43573388381629369], [8300091154052881],
    [95002919421874465], [104591841593554585], [143001724017703945], [44612881110147457],
    [164178563051671561], [113132548834842289], [112816634975171521], [38668145031446953],
    [129803362270066081], [15614665004796937], [31526806228859449], [51467097568478929],
    [189540702740006713], [63221423457175369], [154842914183593297], [158293356167734321],
    [27671057036743201], [60674870161538161], [44030939546531233], [195711297521348905],
    [88842910812180697], [104440560448567177], [96859701708059497], [37583900361472417],
    [163618240144797265], [20166744339466729], [63011817929351617], [84855819544229449],
    [20628017573595457], [100528530253940545], [204837053304959401], [123623626507670137],
    [7097309526059425], [157941523364894593], [26868261236670673], [205414195712416105],
    [110872500066972289], [211750212304558873], [153795143748051745], [66209759683782625],
    [185390159965214233], [135515134554328825], [116341324493634913], [196399473326955721],
    [203484730584415513], [142835490520693777], [167496940224414865], [26120140239854761],
    [192323548617693217], [54987521269672489], [83346295206440737], [7194062830102009],
    [135886928891416777], [10533854082183961], [104238671099106769], [182056547062409737],
    [185684217067654321], [25792450405289593], [160821198761874169], [34190431722799249],
    [212091114899387593], [99750512989750081], [76857689301341425], [], [47332536861307153],
    [157594673096659033], [3406786783932457], [188577919887873097], [38334199950282961],
    [58578105601402297], [68543691076011505], [191419903831702009], [123731635802959129],
    [10335597488635129], [681424469633665], [28556504023070689], [217161670345231369],
    [38913853041477073], [148470128391992593], [11283059173090849], [217883698732297081],
    [197243717393366617], [103887628339128001], [191749870532703025], [73499422869752905],
    [212615155961553361], [206559396083505817], [158599866861025633], [45463962280820521],
    [169301096469827305], [28876216746214153], [144075301193835985], [217375789066846489],
    [98369371166148289], [105667559280310777], [81270671154078865], [107240386988214817],
    [113401899516916585], [34597664332725001], [137124852744785593], [81651761697373897],
    [41443783172623105], [108477656844124369], [103525997503108489], [79994076613025857],
    [194672979118698313], [3654486952685377], [106693227687568057], [96150966644159569],
    [201231126293991049], [193425088258466353], [15314164932007057], [84013664589656377],
    [223741566140613193], [223800625681861825], [83345687836684417], [127552204855197697],
    [158316350506696537], [165251523624095281], [100896361760642809], [4354947449358913],
    [188331367163116921], [71679801472593577], [188458669275028489], [67279566933303313],
    [102305203587709873], [65007026052348097], [99867886219096921], [189763904648573641],
    [93823790020812121], [72536802382722505], [124091449372783897], [99709078256826193],
    [176907304747320289], [97492775785921825]]

private def cert2804175_2s3150 : List (List ℕ) :=
  [[181735292261065657], [48748129071932497], [166541382723348361], [66596991333994993],
    [16499374623832585], [194078598655901905], [118788645835640881], [45363802132087945],
    [173564243210703073], [181008145895014489], [196866164010441025], [224604120599210713],
    [197225856435932809], [174215925450020689], [127803693493050145], [20199566458433665],
    [179877762763324753], [11138859439165753], [212184769847674537], [36394007223937897],
    [62552082999762409], [104942824298769193], [167744216019360457], [54245685496305073],
    [215700974547897409], [39005054471668273], [52720735601459353], [84324614573812201], [],
    [108118113832003753], [69792314431205713], [59223104782342201], [207881558529587713],
    [221872225079802865], [16645722516294505], [79869293379891913], [164129741123734681],
    [202825760799142153], [227745310598189953], [88997494044592345], [48626478612035689],
    [208697457732896617], [41584213223527321], [122636498947234633], [167731947280081993],
    [52388589222758881], [87074200016199841], [95895356106854833], [115830821854764865],
    [179714335202742265], [298833425252545], [203027150611153801], [], [8583423232189129],
    [5967806528266753], [96143563916294353], [135587891796247081], [80326678482873481],
    [36953543467433545], [234984604006307089], [53572771104387889], [20550049571815009],
    [66431014741442425], [230648422091904385], [87835415781085177], [13787064760525393],
    [12891822179766793], [86145088824472393], [47980645322268793], [41157642872742769],
    [127209407270777497], [46521142349199025], [233013818214586033], [10463882798695057],
    [184599708343428673], [5648677061205481], [148214882334608569], [141442838082558769],
    [61187477709438025], [135473046373879393], [221113689819694177], [92079338768243089],
    [189405441754740121], [204467223889137169], [110374109678740177], [15820466698876057],
    [89428702090669561], [54609770284047889], [2996830794148129], [125288866351521625],
    [231825121416669817], [46952481445340641], [213095740876332889], [213088877587873897],
    [23462602408202689], [237440223603958657], [234171894461987161], [73101004704453625],
    [2160223020836833], [155091418838746009], [65556445984908265], [36353847057220585],
    [93869438934716761], [59299639558170673], [61103837535781993], [87670613070683185],
    [61993622726849641], [35003403985234441], [171687920689752793], [24918487295289121], [],
    [167099576405993617], [160033257261888865], [171608379536974585], [177422282684798545],
    [160356790041951337], [30901887102339289], [237448662974864665], [29165228213276065],
    [221584245885264889], [116627928370241521], [193273737001102585], [68796474767490961],
    [61979888556019417], [102274722829625089], [55642295475847081], [54824787842500705],
    [147041503657850377], [24849944965837105], [41389996059009529], [38168299489408321],
    [108580110826017793], [63640486317247753], [166717722516819289], [141080255664307345],
    [46826257757990281], [17069570034196969], [69352033851177793], [29805898477529521],
    [71488867127357521], [46467365246052097], [189400425300038905], [68249560279190497],
    [140079541413018841], [117211103875560577], [24987233713143025], [127496607108793945],
    [239422147975683241], [76860899288992849], [6875917680888649], [180542846077878649],
    [129903057198943513], [59765896602826177], [217235235593649961], [72552326438241913],
    [246832979844722545], [13225072272575881], [174171128585789113], [128939947774756297],
    [11726799254038033], [238461285768958177], [22358434593761137], [20668154337948937],
    [233671623035288929], [28334024674858345], [171613501474671649], [176288535365819977],
    [24821160219234649], [99001876014321505], [193943562567913729], [92414849034399817],
    [55694950128598225], [136883166650560009], [22811173368822913], [27490670046808537],
    [229280982672557617], [25503554270984833], [197050019793494401], [], [103464665801720857],
    [117642400746670081], [150475688646222241], [147610379814047593], [106406021964947665],
    [62996804701075249], [172505022928504393], [198027943662496609], [130365118487392153],
    [216056530798455673], [72867012969326377], [34743777076091353], [106712944760627305],
    [153028656190214401], [40163983827517369], [111104250724831729], [], [237628017663537097],
    [180335702848268977], [168857441751352897], [189814171184748601], [146969879384186161],
    [235856726648333281], [72410500182129313], [152360844938681929], [68361270818082841],
    [219370040686016497], [176933690305148617], [48201204627300313], [58605631007082721],
    [167484411159700441], [44053838114125921], [139084796081273065], [91335303326994169],
    [140010707726766265], [116550954766736785], [110170598566246033], [157014736817902609],
    [256088744588741401], [194049449690786377], [169774440588769585], [88524092148470281],
    [180627353268573145], [60335175740308225], [5908303169889121], [200962492192834297],
    [181419634415237521], [240365593741665193], [100430060012941201], [111664202179937761],
    [46552478867750857], [232608843495499825], [38968728634514233], [160287189028776625],
    [142646922005327041], [236995449461495209], [1192513062866785], [54362627633586505],
    [180538738444140337], [45974095698797785], [148754837366238289], [75262265900661121],
    [202874226210547753], [181053320015668489], [77757603137649241], [226609412560784425],
    [69306278823972577], [257391058083838561], [96627789530250241], [159140819959428841],
    [152596018124726929], [52614611224243345], [139917411552672601], [144515300484832057],
    [103297814325512977], [55366006308092593], [43699429956944161], [132439186406316001],
    [265029785640442393], [72404338015439641], [98778073740154225], [129395484793614601],
    [114699852405275713], [251270865219933049], [27307395356590801], [72719520502687249],
    [55437592512054481], [261074944063141441], [206197739583344233], [37846665169561921],
    [262700679543810265], [240833509013872009], [230166334780813705], [104682346168287553],
    [50493670422326065], [20423453885113393], [25311180819348337], [1928542748357185], [],
    [70641013646683873], [26074526527835881], [107652839898771553], [118843963871778097],
    [56681365778650057], [93569675450463073], [38346142151912305], [199021788298321153],
    [155684487280899529], [137195135338998073], [45550342022829361], [17160720054347977],
    [157276264488620593], [16977297900528793], [60666544162223689], [100339374436058473],
    [157505347046145193], [44477606202928921], [122818783019531089], [181249072106967433],
    [230981820290071057], [195762383679021433], [148540069629362737], [148898521088322385],
    [186041617781615761], [204093055747382929], [114906398881314121], [], [192664526023214569],
    [225745312451668993], [25030315865633017], [21361600914977521], [32063359872457057],
    [263835200566015465], [242279247586797625], [155834615708562025], [249730963389066769],
    [25059491538856681], [128167218836556649], [28043876280238753], [], [94066102100788897],
    [121996752677001721], [124032787596612241], [171679890275267761], [246707250912163297],
    [41015457767243857], [69252422255944489], [225407036265461257], [98764743418001137],
    [201935204593856185], [238651485036940585], [135921840568108897], [60633647973244033],
    [68362369397314105], [45804388853117281], [225596763755134801], [237455864910108937],
    [168925505326914625], [79648832633282761], [159630680504896273], [210878848170263737],
    [212386898967071425], [148436927311823329], [169925072079958777], [30728078556606265],
    [51721433928844369], [29674230167614057], [41181645437768593], [122676333733873033],
    [86937524110273873], [832028615700577], [150090332952558457], [170384786779229257],
    [122666270207234545], [142221559906369969], [251055848088772561], [146199058619728825],
    [194358050719182697], [208005935160783985], [36442318654454521], [270957936166364617],
    [111688539834183601], [75222882065436673], [23486691005126449], [259440718249251361],
    [17794491125530729], [24969389531131369], [189827679482738593], [77278577329030921],
    [128619409615381465], [52271118774500929], [42851363813135497], [192916742660047585],
    [191894628287519257], [117686779138936513], [10808901075844873], [97427910641964457],
    [31074371940715321], [226258351267426417], [148966944563693545], [49435175063330449],
    [159126546729416473], [3483155478420745], [213019772300557681], [], [194973382188523537],
    [219041412536560825], [66656053652482753], [140878954908854353], [14491542256048537],
    [77673915908569633], [3380186640477817], [28012799877115225], [36526129943407441],
    [131555088228085201], [52164490412417497], [139365635552960881], [14734437312725209],
    [40657768603732393], [12257654640017329], [245424746912861161], [174864583473880273],
    [73954697650587625], [115381203000863305], [154477869989547673], [188685867786301825],
    [158577200538268537], [63339545295748177], [85485555762714865], [29899164120143665],
    [122386288829783521], [45221339399976385], [234522708067276801], [256115778264870889],
    [87733120600231369], [31858847609190793], [39599489031572089], [91117720828134121],
    [186258846788842753], [230275567134303265], [222710286523773073], [218275951580221753],
    [270879969607098601], [259769145667730113], [18021930433915825], [19291562727770761],
    [228235239305176009], [118945084875649873], [34312749982620097], [35436681056010025],
    [8233784551164337], [161793757998258409], [3286609776919897], [161670039711046129],
    [284370860823869017], [77088980550164353], [273628052580155113], [233528380696404985],
    [76498625766126841], [180654587553711937], [266344882557130729], [66781574625927529],
    [50843771360837113], [229806826786142089], [167675578278700417], [240882683742001753],
    [54902277027377425], [159012982818759241], [156293904297249265], [164873623336304065],
    [146378898498887833]]

private def cert2804175_2s3600 : List (List ℕ) :=
  [[265595585724828265], [76942142349780145], [600441835322905], [16948979679705217],
    [111390363473553193], [67713834474720457], [226198724119334425], [130010001642398929],
    [165619415738560681], [82097271843625249], [252106217209559353], [47811923181013273],
    [178387894022813017], [202360146531218425], [254587774591696225], [226228071575436193],
    [89413548407326945], [245305898698002529], [136207148711774305], [67894762747623529],
    [4521357665132233], [88461892901884345], [157053385088812801], [82772227078693513],
    [167030346743292769], [118202952547258825], [69231984495972145], [68316819404182129],
    [210226410384977065], [74424525115022497], [65170441357676113], [289564213211752873],
    [212704247188864393], [250962946312622833], [78430105805135977], [31884313181400625],
    [217614730810478689], [77328416945606089], [2403322762999705], [134494266784631881],
    [94125015196824049], [229121115107559145], [93062426919636721], [105730613962351225],
    [58748862670891969], [223438154016226153], [124910946672893161], [107274392347620289],
    [114473315099776273], [126605993034260737], [55089300320660449], [227812410929131681],
    [196516255416800929], [6174630163286881], [38375989946879881], [169435114482769633],
    [245861730159816289], [257375045493823609], [129124686474105793], [8426183025554137],
    [91680543352977121], [], [207226192304002537], [168221180721003505], [84977306577099505],
    [56993764441688377], [153732337238354785], [38267452054001641], [175655169018951241],
    [168251529533471617], [201917515564435945], [85600351897706545], [234398305360338625],
    [89795909767578505], [2381483750771017], [202028573946361345], [28189863928865209],
    [205395884669435665], [253308668876048353], [84284850211444297], [168421639374849121],
    [288033598686429649], [154287794264256409], [117042986088432049], [238845409944809665],
    [190439100051847417], [213692812731198553], [284986004919488161], [242213903752106185],
    [125732735069873905], [309404140042791049], [279181796132929369], [29236762193583025],
    [178642036702919833], [3093744543451129], [202503983030725009], [196612024515061801],
    [34262515973115889], [123694403143955905], [44011691479469401], [21762072583944697],
    [214370026022919985], [62792712681071305], [190180937093493193], [64588865294549233],
    [223844441279560609], [87608365146122305], [184936069263294241], [159599131083112393],
    [141689330782174681], [274901819121025825], [51506734819676137], [267035513282276881],
    [277824143715253417], [2753573082563521], [176352251557722361], [48401985949380025],
    [152762232450019585], [117631866350148721], [243340193076817321], [240004875072378361],
    [282601421367231625], [284573295841038481], [256889454767031529], [102924694948964305],
    [145522407696683137], [186098392674744481], [141647438886221857], [40740302981012569],
    [16015016134530793], [298142698872832969], [46384055640836209], [43209727177318321],
    [250533431832773881], [96267048785493265], [288295313786154697], [251039462408386297],
    [215775629180460049], [185199481795827097], [117880379780141785], [114229307716647265],
    [83433309206533945], [14772015061088041], [276926164699823305], [218714359960164961], [],
    [162496400935905409], [145950021801061297], [65557521296077801], [62691117523970569],
    [235380708310902865], [51170227775302393], [125602356552809425], [256032590068432633],
    [317846655435732817], [167348080464464377], [318868073743748929], [119669961401587801],
    [12951254933876401], [252244970374204417], [255252939394350265], [164352365217804625],
    [268678170058423297], [291424552140625513], [100101997372886401], [121348957251265585],
    [267475863404163457], [142114030894057849], [28615480566948937], [244867705524539665],
    [61717054130811361], [77272519168752457], [67608629248388257], [117892755666890257],
    [18432868065850681], [48539894192757913], [292337798474486881], [24470772790904857],
    [220584811424342017], [31364857560761209], [121606488227756113], [40502621757873193],
    [297668353460806561], [172679157711006937], [209104557384792889], [273786921969365905],
    [77298330348970273], [242625902535361921], [114880951180332481], [145977112680506017],
    [261288671793493369], [27625203974308873], [218918513967553], [176720150155203433],
    [172747802296839121], [203085556567916233], [91872340836725089], [177272146581720745],
    [104179156260987193], [57424222009141849], [296364848855201233], [177632234931932041], [],
    [190507826099138713], [129036404996709193], [114612161142303889], [92613118669697161],
    [19266044183319313], [85954296833205889], [100109670480712993], [2570185822265545],
    [172222368050479345], [35977608435349177], [45580163470164145], [40578042222710833],
    [322867792664248777], [132068642738005633], [58470814426446361], [149189159428777129],
    [275217443039236825], [297727278143273521], [292209911840553697], [31290100374848953],
    [291382615543906513], [71516083463117617], [49120105387985641], [157408444129886713],
    [312843160218788761], [9823737405059449], [112415908990484737], [37392947500376497],
    [137095484570814337], [108138535842345241], [53338902657957697], [253464405162309097],
    [30205728679992961], [36116195828314417], [138049582645227457], [76603910183669257],
    [170909527215615841], [28484620072365409], [267282077369132809], [11158018582931425],
    [197522422563180121], [13301101244519425], [321859730762530585], [40321797139081201], [],
    [314824275477976177], [298487901345877489], [272538954869999689], [202602055768963993],
    [309731108295267481], [39467324118631705], [32992347902850337], [203884688590554169],
    [330360384232952473], [194549155066352641], [238621877224408729], [285883020698914993],
    [150477280506071065], [240232729533520441], [269072607817554865], [127153201284315697],
    [129724483982806969], [172147699950403321], [40154394785592385], [312132012844672225],
    [153004324543035001], [316227829114556545], [201337569255724225], [192518956360412761],
    [181299090182318161], [90412079890853785], [], [192411417089981041], [175605104496110041],
    [87377310250485817], [108070374991745065], [125968734561286681], [128076920164687537],
    [252969582727925905], [46577599787598049], [198636895562298937], [79196543408190433],
    [68400804945341593], [151806400922062345], [225809696145581521], [226116366080758273],
    [116992032278938441], [224162436912191905], [268716863609181649], [19067984452299721],
    [47499336633728305], [190528315671194713], [336415533286459537], [320906943805453825],
    [34593965581129945], [57253694176756177], [40337157327064777], [268636496884100017],
    [99972412576349161], [93500753149577281], [83425108666512001], [50531259236256289],
    [96116206523226457], [227970585521822329], [143367474272623225], [290736871280602345],
    [163864646637620665], [75436738304830009], [149833066332538033], [261063331454228185], [],
    [178206459328017649], [154637560256265241], [344369047740563017], [298332284923921873],
    [10164321323866753], [245229092160870385], [234394836766223233], [190211511569516137],
    [298966440786076753], [151636031056694809], [32504467918406353]]

private def cert2804175_2data : List (List ℕ) :=
  cert2804175_2s0 ++
  cert2804175_2s450 ++
  cert2804175_2s900 ++
  cert2804175_2s1350 ++
  cert2804175_2s1800 ++
  cert2804175_2s2250 ++
  cert2804175_2s2700 ++
  cert2804175_2s3150 ++
  cert2804175_2s3600

private lemma cert2804175_2 : Check 2804175 5574296 2 0 59012 :=
  ⟨cert2804175_2data, by decide +kernel⟩

private def cert2804175_3data : List (List ℕ) :=
  [[], [], [130009818418279], [], [], [61716286899349], [], [], [50122142755603], [], [], [],
    [493808980537087], [], [], [], [], [1537974350456875], [], [], [], [], [], [], [],
    [307169945434501], [], [], [], [], [], [], [], [12393715707966301], [], [], [],
    [9425550416409097], [], [], [], [23683273883725255], [], [15401455187046325], [],
    [25724510055011059], [], [], [], [], [27895753610806111], [], [], [], [3182933407807627], [],
    [], [], [], [], [], [], [], [], [], [59134422599509903], [], [], [80798537772332413], [], [],
    [86893717777922491], [], [], [], [], [], [], [], [], [153391297712155603], [82993208305973569],
    [], [], [], [], [], [186294830252401771], [], [], [34147545138945817], [], [44310283213267717],
    [], [], [], [], [], [], [187289218001061871], [], []]

private lemma cert2804175_3 : Check 2804175 5574296 3 0 1515 :=
  ⟨cert2804175_3data, by decide +kernel⟩

private def cert3064197735225_1data : List (List ℕ) :=
  [[799309767986659], [], [828063590395963], [1377755685050425], [1058201586677791],
    [522510397922521], [1623829991568685], [], [1861549658738503], [1668219622365955], [], [],
    [1021974057310483], [383672212435237], [2273606704984687], [], [1716320001016093],
    [980434580012527], [2859328067559361], [], [1508218937737843], [], [], [1579201707096829], [],
    [1469334005172697], [640309513780441], [], [1502829186433753], [4533491184260947],
    [4529992132752427], [], [4074235815451015], [2940076994722633], [4592858189350423], [],
    [5149731180241909], [3747752244111037], [1990767440206339], [4325499314320609], [],
    [4071873466439659], [3724768244821471], [5916807548036233], [3897298805096353],
    [2389910778215671], [], [1148256923097019], [6452590318496557], [], [5709577170435379],
    [5668247051112925], [], [2952088780375303], [567807501179647], [], []]

private lemma cert3064197735225_1 : Check 3064197735225 6091757951279 1 0 830 :=
  ⟨cert3064197735225_1data, by decide +kernel⟩

private def cert41055926175_1data : List (List ℕ) :=
  [[14294492682901], [], [111953319473485], [71735931945607], [22104876100633], [129265767866527],
    [54500771055019], [], [121449484373449], [137038753653877], [], [], [152606547396709],
    [306187039088767], [299591544034993], [23516766396457], [58020618547171], [9570792725857],
    [269620116614491], [], [353358536412997], [23501978602591], [], [161104174299511], [],
    [103548533071663], [261138346507771], [], [345367366456915], [350100004309285],
    [344245509315421], [], [665907011361889], [487747470016231], [525872795329369],
    [21160912903825], [730487562146827], [658958938849027], [86384471391733], [124501340833711],
    [], [41776407044269], [282667275260473], [686458709988223], [47365364706571],
    [276010031876329], [], [526830691145869], [1022615715602407], [], [226489855474885],
    [565713555623071], [], [267515353145353], [988209733702273], [], []]

private lemma cert41055926175_1 : Check 41055926175 81674626904 1 0 830 :=
  ⟨cert41055926175_1data, by decide +kernel⟩

private def cert41055926175_2data : List (List ℕ) :=
  [[13992885242042905], [16417973398655425], [], [7383732598169425], [3343362950037865],
    [24846523501443289], [23199425349129121], [49921554074428105], [25547206021396825],
    [37003064938781425], [72185919861217393], [2092587670849417], [2232224337007297],
    [2473338940847329], [22042591401634441], [97456688347722961], [118802804385661993],
    [45474447634615873], [18347406437783641], [136723580061373657], [12522959394863233],
    [28301541364593169], [141526906740585937], [52381049320046281], [74262770662461697],
    [10489832786399833], [15136156045992193], [104306447391389545], [254371279684997617],
    [109048591398535177], [21542820661244041], [85062411477646321]]

private lemma cert41055926175_2 : Check 41055926175 81674626904 2 0 487 :=
  ⟨cert41055926175_2data, by decide +kernel⟩

private def cert4967767067175_1data : List (List ℕ) :=
  [[4817315249032189], [], [5880001313359861], [15100312855565215], [5774517805228897],
    [1577644437778807], [21891434288691907], [], [1317925946384209], [22220163621291229], [], [],
    [31885322162324557], [48129283869580951], [35534254538322937], [2106400509873841],
    [23016945993803611], [20913989544664297], [56224674063197011], [], [15068197251427885],
    [3400008967901431], [], [20766331293215791], [], [52149830494963111], [67607564943912979], [],
    [57869536896163339], [54704489204670733], [8287011665492485], [], [27132497066617897],
    [16402216183265119], [74970004235152993], [2306382623387929], [87060980724806947],
    [49471403369666011], [2264546916316765], [88275434877989095], [], [110480516781570517],
    [26111331060913153], [45350037616487959], [90406221724347523], [102057201434789233], [],
    [109543186963279285], [93994715235658303], [], [64882514652992173], [58921188657448279], [],
    [26986267639372753], [4285801867411273], [], []]

private lemma cert4967767067175_1 : Check 4967767067175 9882630358328 1 0 830 :=
  ⟨cert4967767067175_1data, by decide +kernel⟩

private lemma fixed215649225 : Base 215649225 429381589 :=
  ⟨by decide,by decide,by decide,by decide,by decide,cert215649225_1,
    .inr ⟨6729,by decide,cert215649225_2⟩, .inl (by decide)⟩

private lemma fixed1708157511225 : Base 1708157511225 3401136390379 :=
  ⟨by decide,by decide,by decide,by decide,by decide,cert1708157511225_1,
    .inl (by decide), .inl (by decide)⟩

private lemma fixed3157320303225 : Base 3157320303225 6291302270461 :=
  ⟨by decide,by decide,by decide,by decide,by decide,cert3157320303225_1,
    .inl (by decide), .inl (by decide)⟩

private lemma fixed277722225 : Base 277722225 552230497 :=
  ⟨by decide,by decide,by decide,by decide,by decide,cert277722225_1,
    .inr ⟨5929,by decide,cert277722225_2⟩, .inl (by decide)⟩

private lemma fixed4066131096225 : Base 4066131096225 8091285394153 :=
  ⟨by decide,by decide,by decide,by decide,by decide,cert4066131096225_1,
    .inl (by decide), .inl (by decide)⟩

private lemma fixed2804175 : Base 2804175 5574296 :=
  ⟨by decide,by decide,by decide,by decide,by decide,cert2804175_1,
    .inr ⟨59012,by decide,cert2804175_2⟩, .inr ⟨rfl,rfl,cert2804175_3⟩⟩

private lemma fixed3064197735225 : Base 3064197735225 6091757951279 :=
  ⟨by decide,by decide,by decide,by decide,by decide,cert3064197735225_1,
    .inl (by decide), .inl (by decide)⟩

private lemma fixed41055926175 : Base 41055926175 81674626904 :=
  ⟨by decide,by decide,by decide,by decide,by decide,cert41055926175_1,
    .inr ⟨487,by decide,cert41055926175_2⟩, .inl (by decide)⟩

private lemma fixed4967767067175 : Base 4967767067175 9882630358328 :=
  ⟨by decide,by decide,by decide,by decide,by decide,cert4967767067175_1,
    .inl (by decide), .inl (by decide)⟩

private lemma fixed_cases {x c e : ℕ} (hx : x.Prime) (xl : 89 ≤ x)
    (xo : x = 89 ∨ x = 101 ∨ x = 103) (hc : 2 ≤ c) (he : 1 ≤ e)
    (hn : core x 2 c e * 160 * 160 * 160 < 10^21)
    (h₃ : ¬3 ∣ sigma 1 (core x 2 c e)) (h₅ : ¬5 ∣ sigma 1 (core x 2 c e)) :
    Base (core x 2 c e) (sigma 1 (core x 2 c e)) := by
  have ll {d f : ℕ} (cd : d ≤ c) (fe : f ≤ e) : core 89 2 d f * 160 * 160 * 160 < 10^21 := by
    have cmp : core 89 2 d f ≤ core x 2 c e := by
      apply le_trans _ (Nat.le_of_dvd (by unfold core; positivity) (prefix_dvd le_rfl cd fe))
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cmp))) hn
  have eu : e ≤ 5 := by
    by_contra! ge
    exact (by decide : ¬core 89 2 2 6 * 160 * 160 * 160 < 10^21) (ll hc ge)
  have cu : c ≤ 9 := by
    by_contra! ge
    exact (by decide : ¬core 89 2 10 1 * 160 * 160 * 160 < 10^21) (ll ge he)
  rw [sigma_prefix hx xl,sig5_2,sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
    sigma_one_apply_prime_pow hx] at h₃ h₅ ⊢
  have table : ∀ x ∈ [89,101,103], ∀ c ∈ [2,3,4,5,6,7,8,9], ∀ e ∈ [1,2,3,4,5],
      let B := 13*31*(∑ i ∈ range (c+1), 11^i)*(∑ i ∈ range (e+1), x^i)
      core x 2 c e * 160 * 160 * 160 < 10^21 → ¬3 ∣ B → ¬5 ∣ B →
      (x=89 ∧ c=2 ∧ e=2) ∨
      (x=89 ∧ c=2 ∧ e=4) ∨
      (x=89 ∧ c=6 ∧ e=2) ∨
      (x=101 ∧ c=2 ∧ e=2) ∨
      (x=101 ∧ c=6 ∧ e=2) ∨
      (x=103 ∧ c=2 ∧ e=1) ∨
      (x=103 ∧ c=2 ∧ e=4) ∨
      (x=103 ∧ c=6 ∧ e=1) ∨
      (x=103 ∧ c=8 ∧ e=1) := by decide +kernel
  have ok := table x (by simpa using xo) c (by simp;omega) e (by simp;omega) hn h₃ h₅
  rcases ok with ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩
  · exact fixed215649225
  · exact fixed1708157511225
  · exact fixed3157320303225
  · exact fixed277722225
  · exact fixed4066131096225
  · exact fixed2804175
  · exact fixed3064197735225
  · exact fixed41055926175
  · exact fixed4967767067175

private def Cases (x : ℕ) := x = 89 ∨ x = 101 ∨ x = 103

private lemma bounds {x b c e p q r i j k : ℕ}
    (hb : 2 ≤ b) (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (xp : x+2 ≤ p) (pq : p < q) (qr : q < r)
    (case' : Cases x) (hd : ∀ u ∈ (core x b c e*p^i*q^j*r^k).properDivisors, u.Deficient)
    (hc : 2 ≤ c) : b = 2 ∧ 160 ≤ p := by
  have xl : 89 ≤ x := by unfold Cases at case'; omega
  have cmp {a : ℕ} (ab : a ≤ b) := prefix_bound hx xl hp (by omega) (q := q^j) (r := r^k)
      (lt_of_lt_of_le (by omega) (Nat.le_self_pow hj.ne' _))
      (lt_of_lt_of_le (by omega) (Nat.le_self_pow hk.ne' _)) hi hd ab hc he
  constructor
  · by_contra! ge
    have h₀ := cmp (by omega : 3 ≤ b)
    rw [sig5_3,sig11_2,pow_one,sigma_prime hx,core,pow_one] at h₀
    rcases case' with rfl|rfl|rfl <;> omega
  have h₀ := cmp hb
  rw [sig5_2,sig11_2,pow_one,sigma_prime hx,core,pow_one] at h₀
  rcases case' with rfl|rfl|rfl <;> omega

private lemma gaps {x b c e p q r i j k t : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 89 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (case' : Cases x)
    (bound : 2 ≤ c → b = 2 ∧ 160 ≤ p)
    (hn : core x b c e * p^i * q^j * r^k < 10^21) (hg : t = 2 ∨ t = 7 ∨ t = 22)
    (h : sigma 1 (core x b c e) * sigma 1 (p^i) * sigma 1 (q^j) * sigma 1 (r^k) =
      2 * (core x b c e * p^i * q^j * r^k) + t) : False := by
  have cut {v : ℕ} (hv : v = 3 ∨ v = 5) (hd : v ∣ core x b c e)
      (hs : v ∣ sigma 1 (core x b c e)) : False := by
    have h₁ := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hs
      (sigma 1 (p^i))) (sigma 1 (q^j))) (sigma 1 (r^k))
    have h₂ := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left hd (p^i)) (q^j)) (r^k)) 2
    rw [h] at h₁
    have := (Nat.dvd_add_iff_right h₂).mpr h₁
    rcases hv with rfl | rfl <;> omega
  have h₃ : 3 ∣ core x b c e := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (by decide : 3 ∣ 9) _) _) _
  have h₅ : 5 ∣ core x b c e := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : b ≠ 0)) _) _) _
  have bad₃ := cut (Or.inl rfl) h₃
  have bad₅ := cut (Or.inr rfl) h₅
  have hc' : 2 ≤ c := by
    by_contra! h₁
    rw [sigma_prefix hx xl,show c = 1 by omega,sig11_1] at bad₃
    exact bad₃ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _)
  obtain ⟨rfl,pl⟩ := bound hc'
  have smalln := lower_size xl hi hj hk pq qr hn le_rfl le_rfl le_rfl pl
  have check := fixed_cases hx xl case' hc' he smalln bad₃ bad₅
  exact fixed check hi hj hk hp hq hr op oq or' (by omega) pq qr hn hg h

private lemma exclude {x b c e p q r i j k : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 89 ≤ x) (xp : x+2 ≤ p) (pq : p < q) (qr : q < r)
    (case' : Cases x)
    (hn : core x b c e * p^i * q^j * r^k < 10^21)
    (hw : (core x b c e * p^i * q^j * r^k).Weird)
    (hd : ∀ u ∈ (core x b c e * p^i * q^j * r^k).properDivisors, u.Deficient) : False := by
  have bound := bounds hb he hi hj hk hx hp xp pq qr case' hd
  have cp := prefix_coprime xl hp (by omega) b c e
  have cq := (prefix_coprime xl hq (by omega) b c e).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := ((prefix_coprime xl hr (by omega) b c e).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  let m := core x b c e * p^i * q^j
  have ab : m*r^k < ∑ u ∈ (m*r^k).properDivisors, u := hw.1
  obtain ⟨t, ht, hs⟩ : ∃ t, 0 < t ∧ sigma 1 (m*r^k) = 2*(m*r^k)+t := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m*r^k).properDivisors, u) - m*r^k, by omega, by omega⟩
  have eq := hs
  rw [isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k)] at eq
  have mp : 0 < m := by
    unfold m core
    have := hp.pos
    have := hq.pos
    positivity
  have ms := deficient_bound hd (dvd_mul_right m (r^k))
    (lt_mul_of_one_lt_right mp (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r)))
  have hu : 9*t ≤ 8*(m*r^k) := by
    have upper := Nat.mul_le_mul ms.le (upper_one hr 90 (by omega) k)
    change sigma 1 m * (90 * sigma 1 (r^k)) ≤ 2 * m * (91 * r^k) at upper
    change sigma 1 m * sigma 1 (r^k) = 2*(m*r^k)+t at eq
    linarith only [eq, upper, Nat.zero_le (m*r^k)]
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i)] at eq
  have hrep : Represents (m*r^k) t := by
    by_cases hl : 23 ≤ t
    · exact cover_large hb hc he hi hj hk hx hp hq hr xl (by omega) pq qr bound hn hd hl hs eq hu
    have hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 22 := by
      by_contra! bad
      exact gaps hb hc he hi hj hk hx hp hq hr ox op oq or' xl (by omega) pq qr case' bound hn (by omega) eq
    have hm := prefix_dvd (x := x) hb hc (Nat.zero_le e)
    rw [show core x 2 1 0 = 2475 by unfold core; rw [pow_zero]; rfl] at hm
    exact small (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hm _) _) _)
      (by omega) hg
  obtain ⟨s,ds,st⟩ := hrep
  apply represented_excess hw hs _ st
  intro u h
  have ul : u ≤ t := by
    rw [← st]
    exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
  exact Nat.mem_properDivisors.mpr ⟨ds u h, lt_of_le_of_lt ul (by omega : t < m*r^k)⟩

private lemma close_fixed {x y : ℕ} (low : 89 ≤ x) (yx : y = x+2) (cases : Cases x)
    (xs ys : List (ℕ × ℕ))
    (h : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
       x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,2,true),(5,2,false),(11,1,false),(x,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) y) ∧ ys.length = 3)
    (_ : ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1))) :
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  obtain ⟨slot,hy,hl⟩ := h
  obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,rfl⟩ := List.length_eq_three.mp hl
  simp only [List.foldr_cons,List.foldr_nil] at hy
  obtain ⟨xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩ := hy
  obtain ⟨⟨a,u⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨v,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨w,c⟩,xs,hc,s₃,rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain ⟨⟨d,e⟩,xs,hd,s₄,rfl⟩ := List.forall₂_cons_left_iff.mp s₃
  obtain rfl := List.forall₂_nil_left_iff.mp s₄
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = v := hb.2.1
  obtain rfl : 11 = w := hc.2.1
  have xd : x = d := hd.2.1
  subst d
  obtain rfl : 2 = u := ha.2.2.2 rfl
  have hxp : x.Prime := hd.1
  have ox := hxp.odd_of_ne_two (by omega)
  intro n hn hw hdef
  have hn' : n = core x b c e * p ^ i * q ^ j * r ^ k := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hb.2.2.1 hc.2.2.1 hd.2.2.1 hi hj hk hxp hp hq hr ox op oq or'
    low (by omega) (by omega) (by omega) cases hn hw hdef

end SmallLeads

open SmallLeads

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1.H2 := by
  exact ⟨close_fixed (x := 89) (y := 91) (by decide) rfl (.inl rfl),
    close_fixed (x := 101) (y := 103) (by decide) rfl (.inr (.inl rfl)),
    close_fixed (x := 103) (y := 105) (by decide) rfl (.inr (.inr rfl))⟩
