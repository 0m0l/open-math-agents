import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1

-- Credit: @para1lel

/-
The divisors of 82593 cover [19,55062] with distinct subset sums. We can
lift this interval to 2n/3 and also represent every smaller nonnegative
value except 2,5,6,14,15,18. For each such excess t and a prefix A, the product z
of the remaining powers satisfies σ(A) ∣ 2Az+t. Short Euclidean descent
certificates rule this out at the six-factor prefix and after adjoining
one or two additional prime powers, using abundance to bound each prime.
-/

namespace ThreePrimes

open Finset ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 19 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 101) : List ℕ :=
  [[], [1], [], [3], [1,3], [], [], [7], [1,7], [9], [3,7], [1,3,7], [3,9], [1,3,9], [], [], [7,9],
    [1,7,9], [], [3,7,9], [1,3,7,9], [21], [3,19], [1,3,19], [3,21], [1,3,21], [7,19], [1,7,19],
    [9,19], [3,7,19], [1,3,7,19], [3,9,19], [1,3,9,19], [3,9,21], [1,3,9,21], [7,9,19], [1,7,9,19],
    [7,9,21], [3,7,9,19], [1,3,7,9,19], [3,7,9,21], [1,3,7,9,21], [3,7,9,23], [3,19,21], [1,3,19,21],
    [3,19,23], [1,3,19,23], [7,19,21], [1,7,19,21], [9,19,21], [3,7,19,21], [1,3,7,19,21], [3,9,19,21],
    [1,3,9,19,21], [3,9,19,23], [1,3,9,19,23], [7,9,19,21], [1,7,9,19,21], [7,9,19,23], [3,7,9,19,21],
    [1,3,7,9,19,21], [3,7,9,19,23], [1,3,7,9,19,23], [3,7,9,21,23], [1,3,7,9,21,23], [3,7,9,19,27],
    [3,19,21,23], [1,3,19,21,23], [1,3,7,9,21,27], [3,7,9,23,27], [7,19,21,23], [1,7,19,21,23],
    [9,19,21,23], [3,7,19,21,23], [1,3,7,19,21,23], [3,9,19,21,23], [1,3,9,19,21,23], [3,7,19,21,27],
    [1,3,7,19,21,27], [7,9,19,21,23], [1,7,9,19,21,23], [3,9,19,23,27], [3,7,9,19,21,23],
    [1,3,7,9,19,21,23], [1,7,9,19,21,27], [7,9,19,23,27], [3,7,9,19,21,27], [1,3,7,9,19,21,27],
    [3,7,9,19,23,27], [1,3,7,9,19,23,27], [3,7,9,21,23,27], [1,3,7,9,21,23,27], [7,9,19,57],
    [3,19,21,23,27], [1,3,19,21,23,27], [3,7,9,19,57], [1,3,7,9,19,57], [7,19,21,23,27],
    [1,7,19,21,23,27], [9,19,21,23,27], [3,7,19,21,23,27]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 100) (hg : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 14 ∧ t ≠ 15 ∧ t ≠ 18) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 82593 ∧ d ≤ 57) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 101, (i.val ≠ 2 ∧ i.val ≠ 5 ∧ i.val ≠ 6 ∧ i.val ≠ 14 ∧ i.val ≠ 15 ∧ i.val ≠ 18) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 82593 ∧ d ≤ 57) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 101 := ⟨t, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i hg
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]

private lemma extend {m cap hi : ℕ} (h : Limited m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 18 ≤ hi) : Limited m a (hi + a) := by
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
  ∀ t : ℕ, 19 ≤ t → t ≤ hi → Represents m t

private lemma base_cover : Covers 82593 55062 := by
  have h : Limited 82593 57 100 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 63 (by decide)
  have h := extend h 69 (by decide)
  have h := extend h 133 (by decide)
  have h := extend h 161 (by decide)
  have h := extend h 171 (by decide)
  have h := extend h 189 (by decide)
  have h := extend h 207 (by decide)
  have h := extend h 399 (by decide)
  have h := extend h 437 (by decide)
  have h := extend h 483 (by decide)
  have h := extend h 513 (by decide)
  have h := extend h 621 (by decide)
  have h := extend h 1197 (by decide)
  have h := extend h 1311 (by decide)
  have h := extend h 1449 (by decide)
  have h := extend h 3059 (by decide)
  have h := extend h 3591 (by decide)
  have h := extend h 3933 (by decide)
  have h := extend h 4347 (by decide)
  have h := extend h 9177 (by decide)
  have h := extend h 11799 (by decide)
  have h := extend h 27531 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 82593 ∣ m) (ht : t ≤ 100) (hg : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 14 ∧ t ≠ 15 ∧ t ≠ 18) :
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
  ∀ t : ℕ, ∃ d, d ≤ 73 ∧ d % p = t % p ∧ Represents m d

private lemma digits7 : Digits 7 11799 := by
  let f : Fin 7 → List ℕ := fun i =>
    [[], [1], [9], [3], [1,3], [3,9], [1,3,9]][i.val]!
  have h : ∀ i : Fin 7, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 11799) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 7 = i.val := by decide +kernel
  intro t
  let i : Fin 7 := ⟨t % 7, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits19 : Digits 19 4347 := by
  let f : Fin 19 → List ℕ := fun i =>
    [[], [1], [21], [3], [1,3], [3,21], [1,3,21], [7], [1,7], [9], [3,7], [1,3,7], [3,9], [1,3,9],
    [3,9,21], [1,3,9,21], [7,9], [1,7,9], [7,9,21]][i.val]!
  have h : ∀ i : Fin 19, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 4347) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 19 = i.val := by decide +kernel
  intro t
  let i : Fin 19 := ⟨t % 19, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits23 : Digits 23 3591 := by
  let f : Fin 23 → List ℕ := fun i =>
    [[], [1], [1,3,21], [3], [1,3], [9,19], [3,7,19], [7], [1,7], [9], [3,7], [1,3,7], [3,9], [1,3,9],
    [7,9,21], [3,7,9,19], [7,9], [1,7,9], [1,3,7,9,21], [3,7,9], [1,3,7,9], [21], [3,19]][i.val]!
  have h : ∀ i : Fin 23, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 3591) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 23 = i.val := by decide +kernel
  intro t
  let i : Fin 23 := ⟨t % 23, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 19*p + 73 ≤ hi) (e : ℕ) :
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
    have low : 19 ≤ u := Nat.le_of_mul_le_mul_left (by rw [mul_comm p 19]; omega) hp
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    rw [← ht]
    exact combine hp (dvd_mul_of_dvd_left hv _) hvp ds (ih u low high)

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 82593 ∣ m)
    (hp : 0 < p) (hm' : ¬ p ∣ m) (hl : 3*p + 19 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    let u := (t-19)/p
    let d := (t-19)%p + 19
    have hd : d < p+19 := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
    have ld : 19 ≤ d := by unfold d; omega
    have ht : d + p*u = t := by
      unfold d u
      have := Nat.mod_add_div (t-19) p
      omega
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 5 ∧ w ≠ 6 ∧ w ≠ 14 ∧ w ≠ 15 ∧ w ≠ 18) :
        Represents (m*p^e) w := by
      by_cases low : 19 ≤ w
      · exact ih w low (hw.trans high)
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 5 ∧ u ≠ 6 ∧ u ≠ 14 ∧ u ≠ 15 ∧ u ≠ 18
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · let a := if u = 6 ∨ u = 15 then 2 else 1
      have ha : a ≤ 2 ∧ a ≤ u := by unfold a; split <;> omega
      have he : d + p*a + p*(u-a) = t := by
        rw [add_assoc, ← mul_add, Nat.add_sub_of_le ha.2]
        exact ht
      have hpa : p*a ≤ p*2 := Nat.mul_le_mul_left _ ha.1
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d+p*a) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by unfold a; split <;> omega))

private def Good (m : ℕ) := 82593 ∣ m ∧ ∃ hi, Covers m hi ∧ 3 * hi = 2 * m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 3*(3*p + 19) ≤ 2*m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he, mul_assoc]

private def first (b c d : ℕ) := 27*7^b*19^c*23^d
private def core (b c d e h : ℕ) := first b c d*31^e*67^h

private lemma first_good {b c d : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) : Good (first b c d) := by
  have g₇ := scale_initial base_cover (by decide : 0 < 7) digits7 (by decide) (by decide)
    (by decide) (b-1)
  have g₁₉ := scale_initial g₇ (by decide : 0 < 19) digits19
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 19*19+73 ≤ 55062) (Nat.le_mul_of_pos_right _ (by positivity))) (c-1)
  have g₂₃ := scale_initial g₁₉ (by decide : 0 < 23) digits23
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) (by decide)
    (le_trans (by decide : 19*23+73 ≤ 55062)
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity)))) (d-1)
  have hm : 82593*7^(b-1)*19^(c-1)*23^(d-1) = first b c d := by
    have e₇ : 7^b = 7^1*7^(b-1) := by rw [← pow_add,Nat.add_sub_of_le hb]
    have e₁₉ : 19^c = 19^1*19^(c-1) := by rw [← pow_add,Nat.add_sub_of_le hc]
    have e₂₃ : 23^d = 23^1*23^(d-1) := by rw [← pow_add,Nat.add_sub_of_le hd]
    unfold first
    rw [e₇,e₁₉,e₂₃]; ring
  rw [hm] at g₂₃
  refine ⟨?_,_,g₂₃,by rw [← hm]; ring⟩
  rw [← hm]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _

private lemma above {p : ℕ} (hp : p.Prime) (a : ℕ) (ha : 0 < a) (hl : a < p) (e : ℕ) :
    p.Coprime (a^e) :=
  (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hl)).pow_right e

private lemma first_coprime {p : ℕ} (hp : p.Prime) (hl : 23 < p) (b c d : ℕ) :
    p.Coprime (first b c d) :=
  (((above hp 3 (by decide) (by omega) 3).mul_right (above hp 7 (by decide) (by omega) b)).mul_right
    (above hp 19 (by decide) (by omega) c)).mul_right (above hp 23 (by decide) hl d)

private lemma pair_coprime {p : ℕ} (hp : p.Prime) (hl : 31 < p) (b c d e : ℕ) :
    p.Coprime (first b c d*31^e) :=
  (first_coprime hp (by omega) b c d).mul_right (above hp 31 (by decide) hl e)

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 67 < p) (b c d e h : ℕ) :
    p.Coprime (core b c d e h) :=
  (pair_coprime hp (by omega) b c d e).mul_right (above hp 67 (by decide) hl h)

private lemma prefix_good {b c d : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (e h : ℕ) :
    Good (core b c d e h) := by
  have g := first_good hb hc hd
  have u := Nat.le_of_dvd (by unfold first; positivity) g.1
  have gp := g.mul (by decide : Nat.Prime 31)
    (first_coprime (by decide) (by decide) b c d) (by omega) e
  have u' := Nat.le_of_dvd (by unfold first; positivity) gp.1
  exact gp.mul (by decide : Nat.Prime 67) (pair_coprime (by decide) (by decide) b c d e) (by omega) h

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

private lemma deficient_bound {n x : ℕ} (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hx : x ∣ n) (lt : x < n) : sigma 1 x < 2*x := by
  have hs : ∑ i ∈ x.properDivisors, i < x := hd x (Nat.mem_properDivisors.mpr ⟨hx,lt⟩)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma gap_excess {n t : ℕ} (hwrd : n.Weird) (ht : 0 < t)
    (hs : sigma 1 n = 2*n+t) (gr : Good n) (hu : 3*t ≤ n) :
    t = 2 ∨ t = 5 ∨ t = 6 ∨ t = 14 ∨ t = 15 ∨ t = 18 := by
  by_contra! h
  have hrep : Represents n t := by
    by_cases ge : 19 ≤ t
    · obtain ⟨_,hi',cover,hhi⟩ := gr
      exact cover t ge (by linarith only [hu,hhi,Nat.zero_le n])
    exact small gr.1 (by omega) h
  obtain ⟨z,dz,st⟩ := hrep
  apply represented_excess hwrd hs _ st
  intro u h
  have ul : u ≤ t := by
    rw [← st]
    exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
  exact Nat.mem_properDivisors.mpr ⟨dz u h, lt_of_le_of_lt ul (by omega : t < n)⟩

private def smallmod (M L : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_ => false
  | fuel+1,u,v,a,b =>
    decide (0 < b ∧ b + v*L < M) ||
      smallmod M L fuel v (u%v) b ((a+M-(u/v*b)%M)%M)

private lemma smallmod_sound {M L z : ℕ} (hm : 0 < M) (hz : z ≤ L) (k u v a b : ℕ)
    (hu : M ∣ u*z+a) (hv : M ∣ v*z+b) (hc : smallmod M L k u v a b = true) : False := by
  induction k generalizing u v a b with
  | zero => simp [smallmod] at hc
  | succ k ih =>
    rw [smallmod,Bool.or_eq_true,decide_eq_true_eq] at hc
    rcases hc with ⟨bp,lt⟩|h
    · have hl := Nat.le_of_dvd (Nat.add_pos_right _ bp) hv
      exact lt.not_ge (hl.trans (by rw [add_comm]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hz) _))
    refine ih _ _ _ _ hv ?_ h
    let w := (u/v*b)%M
    have wl : w ≤ a+M := (Nat.mod_lt _ hm).le.trans (by omega)
    have hw : M ∣ u%v*z+(a+M-w) := by
      apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hv (u/v))).mpr
      have h₁ := congrArg (fun t => t*z) (Nat.mod_add_div u v)
      have h₂ : w+M*(u/v*b/M) = u/v*b := Nat.mod_add_div _ _
      have h₃ := Nat.sub_add_cancel wl
      have h₄ : u%v*z+(a+M-w)+u/v*(v*z+b) = u*z+a + M*(1+u/v*b/M) := by
        linarith only [h₁,h₂,h₃]
      rw [h₄]
      exact dvd_add hu (dvd_mul_right _ _)
    rw [Nat.dvd_iff_mod_eq_zero] at hw ⊢
    rw [Nat.add_mod,Nat.mod_mod]
    rw [Nat.add_mod] at hw
    exact hw

private def geom (p e : ℕ) := (p^(e+1)-1)/(p-1)

private lemma geom_eq {p : ℕ} (hp : p.Prime) (e : ℕ) : geom p e = sigma 1 (p^e) := by
  rw [sigma_one_apply_prime_pow hp, geom, ← geom_sum_mul_of_one_le hp.one_le,
    Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.one_lt)]

private def Q (l : ℕ) := (List.range l).filter (fun q => q.gcd 6469693230 == 1)

private def powers (cap skip p lo hi s a b : ℕ) (next : ℕ → ℕ → Bool) : Bool :=
  (List.range (hi+1)).all fun e =>
    decide (e < lo ∨ cap ≤ a*p^e*s ∨ geom p e % 3 = skip) ||
      next (a*p^e) (b*geom p e)

private def primes (cap skip low lo hi : ℕ) (ps : List ℕ) (s a b : ℕ)
    (next : ℕ → ℕ → ℕ → Bool) : Bool :=
  ps.all fun p => decide (p ≤ low) || powers cap skip p lo hi s a b (next p)

private lemma use_power {cap skip p lo hi s a b e : ℕ} {next : ℕ → ℕ → Bool}
    (check : powers cap skip p lo hi s a b next = true) (hp : p.Prime)
    (l : lo ≤ e) (u : e ≤ hi) (size : a*p^e*s < cap) (nd : sigma 1 (p^e) % 3 ≠ skip) :
    next (a*p^e) (b*sigma 1 (p^e)) = true := by
  have h := List.all_eq_true.mp check e (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq,geom_eq hp] at h
  exact h.resolve_left (by omega)

private lemma use_prime {cap skip low lo hi s a b p e : ℕ} {ps : List ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (check : primes cap skip low lo hi ps s a b next = true) (hp : p.Prime)
    (lt : low < p) (mem : p ∈ ps) (l : lo ≤ e) (u : e ≤ hi) (size : a*p^e*s < cap)
    (nd : sigma 1 (p^e) % 3 ≠ skip) : next p (a*p^e) (b*sigma 1 (p^e)) = true := by
  have h := List.all_eq_true.mp check p mem
  rw [Bool.or_eq_true,decide_eq_true_eq] at h
  exact use_power (h.resolve_left lt.not_ge) hp l u size nd

private def gaps := [2,5,6,14,15,18]
private def test (a b : ℕ) := gaps.all (fun t => smallmod b (10^21/a) 48 b (2*a) 0 t)

private def finalTest (a b : ℕ) := decide (2*a ≤ b) || test a b

private def late (p a b : ℕ) :=
  let v := 2*b/(2*a-b)+2
  decide (2*a ≤ b) || test a b ||
    (decide (b*(v+1)^2 ≤ 2*a*v^2) &&
     primes (10^21) 3 p 1 5 (Q (v+1)) 69 a b (fun _ => finalTest))

private def extra (a b : ℕ) :=
  let v := 3*b/(2*a-b)+3
  decide (2*a ≤ b) || test a b ||
    (decide (b*(v+1)^3 ≤ 2*a*v^3) &&
     primes (10^21) 3 68 1 5 (Q (v+1)) (69^2) a b late)

private def certificate :=
  powers (10^21) 3 7 1 10 (19*23*31*67*69^3) 27 40 fun a b =>
    powers (10^21) 3 19 1 7 (23*31*67*69^3) a b fun a b =>
      powers (10^21) 3 23 1 6 (31*67*69^3) a b fun a b =>
        powers (10^21) 3 31 1 6 (67*69^3) a b fun a b =>
          powers (10^21) 3 67 1 5 (69^3) a b extra

private lemma checked : certificate = true := by decide +kernel

private lemma q_mem {l q : ℕ} (hq : q.Prime) (ql : 29 < q) (qu : q < l) : q ∈ Q l := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr qu, ?_⟩
  apply beq_iff_eq.mpr
  change q.Coprime 6469693230
  apply hq.coprime_iff_not_dvd.mpr
  rw [show 6469693230 = 2*3*5*7*11*13*17*19*23*29 by decide]
  simp only [hq.dvd_mul]
  intro h
  rcases h with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h) <;>
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private lemma mod_forbid {a b t z w : ℕ} (ha : 0 < a) (ht : t = 2 ∨ t = 5 ∨ t = 6 ∨ t = 14 ∨ t = 15 ∨ t = 18)
    (hc : test a b = true) (hn : a*z < 10^21) (eq : b*w=2*(a*z)+t) : False := by
  have mt : t ∈ ([2,5,6,14,15,18] : List ℕ) := by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact ht
  have hb : 0 < b := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,zero_mul] at eq
    omega
  have size : z ≤ 10^21/a := by
    rw [Nat.le_div_iff_mul_le ha,mul_comm]
    exact hn.le
  have hu : b ∣ b*z+0 := by rw [add_zero]; exact dvd_mul_right _ _
  have hv : b ∣ 2*a*z+t := by rw [mul_assoc,← eq]; exact dvd_mul_right _ _
  exact smallmod_sound hb size _ _ _ _ _ hu hv (List.all_eq_true.mp hc _ mt)

private lemma sigma_core (b c d e h : ℕ) : sigma 1 (core b c d e h) =
    40*sigma 1 (7^b)*sigma 1 (19^c)*sigma 1 (23^d)*sigma 1 (31^e)*sigma 1 (67^h) := by
  have c₇ := (by decide : Nat.Coprime 27 7).pow_right b
  have c₁₉ := ((by decide : Nat.Coprime 27 19).mul_left
    ((by decide : Nat.Coprime 7 19).pow_left b)).pow_right c
  have c₂₃ := (((by decide : Nat.Coprime 27 23).mul_left
    ((by decide : Nat.Coprime 7 23).pow_left b)).mul_left
    ((by decide : Nat.Coprime 19 23).pow_left c)).pow_right d
  have c₃₁ := (first_coprime (by decide : Nat.Prime 31) (by decide) b c d).symm.pow_right e
  have c₄₃ := (pair_coprime (by decide : Nat.Prime 67) (by decide) b c d e).symm.pow_right h
  have s₃ : sigma 1 27 = 40 := by
    change sigma 1 (3^3) = 40
    rw [← geom_eq (by decide : Nat.Prime 3)]
    decide
  unfold core
  rw [isMultiplicative_sigma.map_mul_of_coprime c₄₃,
    isMultiplicative_sigma.map_mul_of_coprime c₃₁]
  unfold first
  rw [isMultiplicative_sigma.map_mul_of_coprime c₂₃,
    isMultiplicative_sigma.map_mul_of_coprime c₁₉,
    isMultiplicative_sigma.map_mul_of_coprime c₇,s₃]

private lemma core_bound {b c d e h : ℕ}
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hh : 1 ≤ h) : 171545661 ≤ core b c d e h := by
  change 27*7^1*19^1*23^1*31^1*67^1 ≤ 27*7^b*19^c*23^d*31^e*67^h
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb))
    (Nat.pow_le_pow_right (by decide) hc)) (Nat.pow_le_pow_right (by decide) hd))
    (Nat.pow_le_pow_right (by decide) he)) (Nat.pow_le_pow_right (by decide) hh)

private lemma initial {b c d e h : ℕ}
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hh : 1 ≤ h)
    (sz : core b c d e h*69^3 < 10^21) : extra (core b c d e h) (sigma 1 (core b c d e h)) = true := by
  have lb := Nat.pow_le_pow_right (by decide : 0 < 7) hb
  have lc := Nat.pow_le_pow_right (by decide : 0 < 19) hc
  have ld := Nat.pow_le_pow_right (by decide : 0 < 23) hd
  have le := Nat.pow_le_pow_right (by decide : 0 < 31) he
  have lh := Nat.pow_le_pow_right (by decide : 0 < 67) hh
  have ub : b ≤ 10 := by
    by_contra! bad'
    have bad := Nat.pow_le_pow_right (by decide : 0 < 7) bad'
    exact (by decide : ¬ 27*7^11*19^1*23^1*31^1*67^1*69^3 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 27) bad) lc) ld) le) lh)).trans_lt sz)
  have uc : c ≤ 7 := by
    by_contra! bad'
    have bad := Nat.pow_le_pow_right (by decide : 0 < 19) bad'
    exact (by decide : ¬ 27*7^1*19^8*23^1*31^1*67^1*69^3 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 27) lb) bad) ld) le) lh)).trans_lt sz)
  have ud : d ≤ 6 := by
    by_contra! bad'
    have bad := Nat.pow_le_pow_right (by decide : 0 < 23) bad'
    exact (by decide : ¬ 27*7^1*19^1*23^7*31^1*67^1*69^3 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 27) lb) lc) bad) le) lh)).trans_lt sz)
  have ue : e ≤ 6 := by
    by_contra! bad'
    have bad := Nat.pow_le_pow_right (by decide : 0 < 31) bad'
    exact (by decide : ¬ 27*7^1*19^1*23^1*31^7*67^1*69^3 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 27) lb) lc) ld) bad) lh)).trans_lt sz)
  have uh : h ≤ 5 := by
    by_contra! bad'
    have bad := Nat.pow_le_pow_right (by decide : 0 < 67) bad'
    exact (by decide : ¬ 27*7^1*19^1*23^1*31^1*67^6*69^3 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 27) lb) lc) ld) le) bad)).trans_lt sz)
  unfold core first at sz
  have se : 27*7^b*19^c*23^d*31^e*(67*69^3) < 10^21 := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lh)).trans_lt sz
  have sd : 27*7^b*19^c*23^d*(31*67*69^3) < 10^21 := by
    rw [mul_assoc 31,← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)).trans_lt se
  have sc : 27*7^b*19^c*(23*31*67*69^3) < 10^21 := by
    rw [mul_assoc 23,mul_assoc 23,← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ld)).trans_lt sd
  have sb : 27*7^b*(19*23*31*67*69^3) < 10^21 := by
    rw [mul_assoc 19,mul_assoc 19,mul_assoc 19,← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lc)).trans_lt sc
  have tb := use_power checked (by decide : Nat.Prime 7) hb ub sb (by omega)
  have tc := use_power tb (by decide : Nat.Prime 19) hc uc sc (by omega)
  have td := use_power tc (by decide : Nat.Prime 23) hd ud sd (by omega)
  have te := use_power td (by decide : Nat.Prime 31) he ue se (by omega)
  rw [sigma_core]
  exact use_power te (by decide : Nat.Prime 67) hh uh sz (by omega)

private lemma upper_two {a b q r j k v : ℕ} (hq : q.Prime) (hr : r.Prime)
    (qr : q < r) (hv : 0 < v) (coef : b*(v+1)^2 ≤ 2*a*v^2)
    (ab : 2*(a*q^j*r^k) < b*sigma 1 (q^j)*sigma 1 (r^k)) : q < v+1 := by
  by_contra! bad
  have lu := Nat.mul_le_mul (upper_one hq v bad j) (upper_one hr v (by omega) k)
  have la := Nat.mul_lt_mul_of_pos_left ab (pow_pos hv 2)
  linarith only [la,Nat.mul_le_mul_left b lu,Nat.mul_le_mul_right (q^j*r^k) coef]

private lemma upper_three {a b p q r i j k v : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p < q) (qr : q < r) (hv : 0 < v) (coef : b*(v+1)^3 ≤ 2*a*v^3)
    (ab : 2*(a*p^i*q^j*r^k) < b*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) : p < v+1 := by
  by_contra! bad
  have lu := Nat.mul_le_mul (Nat.mul_le_mul (upper_one hp v bad i)
    (upper_one hq v (by omega) j)) (upper_one hr v (by omega) k)
  have la := Nat.mul_lt_mul_of_pos_left ab (pow_pos hv 3)
  linarith only [la,Nat.mul_le_mul_left b lu,Nat.mul_le_mul_right (p^i*q^j*r^k) coef]

private lemma late_false {a b p q r j k t : ℕ}
    (cert : late p a b = true) (mn : 171545661*69 ≤ a)
    (hq : q.Prime) (hr : r.Prime) (pl : 69 ≤ p) (pq : p < q) (qr : q < r)
    (hj : 0 < j) (hk : 0 < k) (ht : t = 2 ∨ t = 5 ∨ t = 6 ∨ t = 14 ∨ t = 15 ∨ t = 18)
    (hn : a*q^j*r^k < 10^21) (ld : b < 2*a) (md : b*sigma 1 (q^j) < 2*(a*q^j))
    (eq : b*sigma 1 (q^j)*sigma 1 (r^k) = 2*(a*q^j*r^k)+t) : False := by
  have ap : 0 < a := by omega
  dsimp only [late] at cert
  rw [Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq] at cert
  rcases cert with (bad|good)|more
  · exact ld.not_ge bad
  · exact mod_forbid (w:=sigma 1 (q^j)*sigma 1 (r^k)) (z:=q^j*r^k) ap ht good
      (by rw [← mul_assoc]; exact hn) (by rw [← mul_assoc,← mul_assoc a]; exact eq)
  rw [Bool.and_eq_true,decide_eq_true_eq] at more
  have uq := upper_two (v:=2*b/(2*a-b)+2) hq hr qr (Nat.succ_pos _) more.1 (by rw [eq]; omega)
  have mem := q_mem hq (by omega) uq
  have sj : a*q^j*69 < 10^21 :=
    (Nat.mul_le_mul_left _ ((pl.trans (pq.trans qr).le).trans (Nat.le_self_pow hk.ne' r))).trans_lt hn
  have uj : j ≤ 5 := by
    by_contra! h
    have qx := (Nat.pow_le_pow_right (by decide : 0 < 69) h).trans
      (Nat.pow_le_pow_left (pl.trans pq.le) j)
    exact (by decide : ¬ 171545661*69*69^6*69 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul mn qx)).trans_lt sj)
  have h := use_prime more.2 hq pq mem hj uj sj (by omega)
  change finalTest (a*q^j) (b*sigma 1 (q^j)) = true at h
  rw [finalTest,Bool.or_eq_true,decide_eq_true_eq] at h
  exact mod_forbid (z:=r^k) (w:=sigma 1 (r^k)) (by have := hq.pos; positivity)
    ht (h.resolve_left md.not_ge) hn eq

private lemma arithmetic {a b p q r i j k t : ℕ}
    (cert : extra a b = true) (mn : 171545661 ≤ a)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pl : 69 ≤ p) (pq : p < q) (qr : q < r)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (ht : t = 2 ∨ t = 5 ∨ t = 6 ∨ t = 14 ∨ t = 15 ∨ t = 18)
    (hn : a*p^i*q^j*r^k < 10^21) (ld : b < 2*a) (md : b*sigma 1 (p^i) < 2*(a*p^i))
    (hd : b*sigma 1 (p^i)*sigma 1 (q^j) < 2*(a*p^i*q^j))
    (eq : b*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) = 2*(a*p^i*q^j*r^k)+t) : False := by
  have ap : 0 < a := by omega
  dsimp only [extra] at cert
  rw [Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq] at cert
  rcases cert with (bad|good)|more
  · exact ld.not_ge bad
  · exact mod_forbid (w:=sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) (z:=p^i*q^j*r^k) ap ht good
      (by simp only [← mul_assoc]; exact hn) (by simp only [← mul_assoc b,← mul_assoc a]; exact eq)
  rw [Bool.and_eq_true,decide_eq_true_eq] at more
  have up := upper_three (v:=3*b/(2*a-b)+3) hp hq hr pq qr (Nat.succ_pos _) more.1 (by rw [eq]; omega)
  have mem := q_mem hp (by omega) up
  have si : a*p^i*69^2 < 10^21 := by
    rw [pow_two,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((pl.trans pq.le).trans (Nat.le_self_pow hj.ne' q)))
      ((pl.trans (pq.trans qr).le).trans (Nat.le_self_pow hk.ne' r))).trans_lt hn
  have ui : i ≤ 5 := by
    by_contra! h
    have px := (Nat.pow_le_pow_right (by decide : 0 < 69) h).trans (Nat.pow_le_pow_left pl i)
    exact (by decide : ¬ 171545661*69^6*69^2 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul mn px)).trans_lt si)
  have h := use_prime more.2 hp (by omega) mem hi ui si (by omega)
  exact late_false h (Nat.mul_le_mul mn (pl.trans (Nat.le_self_pow hi.ne' p)))
    hq hr pl pq qr hj hk ht hn md hd eq

private lemma exclude {b c d e h p q r i j k : ℕ}
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hh : 1 ≤ h)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pl : 69 ≤ p) (pq : p < q) (qr : q < r)
    (hn : core b c d e h * p^i * q^j * r^k < 10^21)
    (hwrd : (core b c d e h * p^i * q^j * r^k).Weird)
    (hdef : ∀ u ∈ (core b c d e h * p^i * q^j * r^k).properDivisors, u.Deficient) : False := by
  have cp := prefix_coprime hp (by omega) b c d e h
  have cq := (prefix_coprime hq (by omega) b c d e h).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := ((prefix_coprime hr (by omega) b c d e h).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  let a := core b c d e h
  let m := a * p^i * q^j
  have ab : m*r^k < ∑ u ∈ (m*r^k).properDivisors, u := hwrd.1
  obtain ⟨t, ht, hs⟩ : ∃ t, 0 < t ∧ sigma 1 (m*r^k) = 2*(m*r^k)+t := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m*r^k).properDivisors, u) - m*r^k, by omega, by omega⟩
  have eq := hs
  rw [isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k)] at eq
  have g := prefix_good hb hc hd e h
  have u : 171545661 ≤ a := core_bound hb hc hd he hh
  have ap : 0 < a := by omega
  have pp := pl.trans (Nat.le_self_pow hi.ne' p)
  have qp := (pl.trans pq.le).trans (Nat.le_self_pow hj.ne' q)
  have rp := (pl.trans (pq.trans qr).le).trans (Nat.le_self_pow hk.ne' r)
  have u₁ := Nat.mul_le_mul u pp
  have u₂ : 171545661*69*69 ≤ m := Nat.mul_le_mul u₁ qp
  have sp : a * p^i < m := lt_mul_of_one_lt_right (by omega) (by omega)
  have sr : m < m*r^k := lt_mul_of_one_lt_right (by omega) (by omega)
  have ls := deficient_bound hdef
    (show a ∣ m*r^k from dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    ((lt_mul_of_one_lt_right ap (by omega : 1 < p^i)).trans (sp.trans sr))
  have ps := deficient_bound hdef
    (show a*p^i ∣ m*r^k from dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (sp.trans sr)
  have ms := deficient_bound hdef (dvd_mul_right m (r^k)) sr
  have pu : p < 25000 := by
    by_contra! h'
    have step := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul u (h'.trans (Nat.le_self_pow hi.ne' p)))
      ((h'.trans pq.le).trans (Nat.le_self_pow hj.ne' q)))
      ((h'.trans (pq.trans qr).le).trans (Nat.le_self_pow hk.ne' r))
    exact (by decide : ¬ 171545661*25000*25000*25000 < 10^21) (step.trans_lt hn)
  have qu : q < 600000 := by
    by_contra! h'
    have step := Nat.mul_le_mul (Nat.mul_le_mul u₁ (h'.trans (Nat.le_self_pow hj.ne' q)))
      ((h'.trans qr.le).trans (Nat.le_self_pow hk.ne' r))
    exact (by decide : ¬ 171545661*69*600000*600000 < 10^21) (step.trans_lt hn)
  have ru : r < 6000000000 := by
    by_contra! h'
    exact (by decide : ¬ 171545661*69*69*6000000000 < 10^21)
      ((Nat.mul_le_mul u₂ (h'.trans (Nat.le_self_pow hk.ne' r))).trans_lt hn)
  have gp : Good (a*p^i) := g.mul hp cp (by change 3*(3*p+19) ≤ 2*a; omega) i
  have gq : Good m := gp.mul hq cq (by omega) j
  have gr : Good (m*r^k) := gq.mul hr cr (by omega) k
  have hu : 3*t ≤ m*r^k := by
    have upper := Nat.mul_le_mul ms.le (upper_one hr 28 (by omega) k)
    change sigma 1 m * (28*sigma 1 (r^k)) ≤ 2*m*(29*r^k) at upper
    linarith only [eq,upper,Nat.zero_le (m*r^k)]
  have gap := gap_excess hwrd ht hs gr hu
  have sz : a*69^3 < 10^21 := by
    rw [show (69:ℕ)^3 = 69*69*69 by decide,← mul_assoc,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ pp) qp) rp).trans_lt hn
  have cert := initial hb hc hd he hh sz
  unfold m at eq ms
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j)] at eq ms
  rw [isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i)] at eq ms ps
  exact arithmetic cert u hp hq hr pl pq qr hi hj hk gap hn ls ps ms eq

end ThreePrimes

open ThreePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro xs ys hyp _
  obtain ⟨slot,hy,hl⟩ := hyp
  obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,rfl⟩ := List.length_eq_three.mp hl
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨pl,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩ := hy
  obtain ⟨⟨a,u⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨v,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨w,c⟩,xs,hc,s₃,rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain ⟨⟨y,d⟩,xs,hd,s₄,rfl⟩ := List.forall₂_cons_left_iff.mp s₃
  obtain ⟨⟨z,e⟩,xs,he,s₅,rfl⟩ := List.forall₂_cons_left_iff.mp s₄
  obtain ⟨⟨s,h⟩,xs,hh,s₆,rfl⟩ := List.forall₂_cons_left_iff.mp s₅
  obtain rfl := List.forall₂_nil_left_iff.mp s₆
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 7 = v := hb.2.1
  obtain rfl : 19 = w := hc.2.1
  obtain rfl : 23 = y := hd.2.1
  obtain rfl : 31 = z := he.2.1
  obtain rfl : 67 = s := hh.2.1
  obtain rfl : 3 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = core b c d e h * p^i * q^j * r^k := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hb.2.2.1 hc.2.2.1 hd.2.2.1 he.2.2.1 hh.2.2.1 hi hj hk hp hq hr pl
    (by omega) (by omega) hn hw hdef
