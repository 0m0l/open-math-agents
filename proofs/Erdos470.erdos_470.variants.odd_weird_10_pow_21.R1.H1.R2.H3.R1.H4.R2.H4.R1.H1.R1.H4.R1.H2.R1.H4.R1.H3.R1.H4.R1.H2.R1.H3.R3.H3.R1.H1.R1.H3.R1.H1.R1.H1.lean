import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H3_R1_H1_R1

-- Credit: @para1lel

/-
Use the three given cases with first free prime 47, 53 or 59.
For the entire range starting at 61, the second prime is at least 67.
Subset sums from 9225 and 9+27 leave excesses 2,7,11,22. These force
41², and the size bound leaves at most one repeated tail factor. An
even successor and 11 dividing the prefix divisor sum force excess two.
Six single factors are then impossible modulo three. For the remaining
case put the square first and use the five even successors to derive a
linear congruence. Euclidean division rules out every square base.
-/

namespace SixPrimes

open Finset ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 37 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 160) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [1,3,5], [1,9], [], [3,9], [1,3,9], [5,9], [1,5,9],
    [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [], [3,5,15], [1,3,5,15], [1,9,15], [1,25],
    [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15], [1,5,25], [3,5,9,15], [1,3,5,9,15], [1,3,5,25],
    [1,9,25], [], [3,9,25], [1,3,9,25], [5,9,25], [1,5,9,25], [1,15,25], [3,5,9,25], [1,3,5,9,25],
    [1,3,15,25], [5,15,25], [1,5,15,25], [1,5,41], [3,5,15,25], [1,3,5,15,25], [1,9,15,25], [1,9,41],
    [3,9,15,25], [1,3,9,15,25], [5,9,15,25], [1,5,9,15,25], [1,5,9,41], [3,5,9,15,25], [1,3,5,9,15,25],
    [1,3,5,9,41], [1,3,15,41], [5,15,41], [1,5,15,41], [1,3,5,9,45], [3,5,15,41], [1,3,5,15,41],
    [1,9,15,41], [1,25,41], [3,9,15,41], [1,3,9,15,41], [5,9,15,41], [1,5,9,15,41], [1,5,25,41],
    [3,5,9,15,41], [1,3,5,9,15,41], [1,3,5,25,41], [1,9,25,41], [3,5,9,15,45], [3,9,25,41],
    [1,3,9,25,41], [5,9,25,41], [1,5,9,25,41], [1,15,25,41], [3,5,9,25,41], [1,3,5,9,25,41],
    [1,3,15,25,41], [5,15,25,41], [1,5,15,25,41], [1,3,5,9,25,45], [3,5,15,25,41], [1,3,5,15,25,41],
    [1,9,15,25,41], [1,5,41,45], [3,9,15,25,41], [1,3,9,15,25,41], [5,9,15,25,41], [1,5,9,15,25,41],
    [3,9,15,25,45], [3,5,9,15,25,41], [1,3,5,9,15,25,41], [1,5,9,15,25,45], [1,5,9,41,45],
    [3,5,9,15,25,45], [1,3,5,9,15,25,45], [1,3,5,9,41,45], [1,3,15,41,45], [5,15,41,45],
    [1,5,15,41,45], [1,3,5,9,15,75], [3,5,15,41,45], [1,3,5,15,41,45], [1,9,15,41,45], [1,25,41,45],
    [3,9,15,41,45], [1,3,9,15,41,45], [5,9,15,41,45], [1,5,9,15,41,45], [1,5,25,41,45],
    [3,5,9,15,41,45], [1,3,5,9,15,41,45], [1,3,5,25,41,45], [1,9,25,41,45], [1,5,41,75],
    [3,9,25,41,45], [1,3,9,25,41,45], [5,9,25,41,45], [1,5,9,25,41,45], [1,15,25,41,45],
    [3,5,9,25,41,45], [1,3,5,9,25,41,45], [1,3,15,25,41,45], [5,15,25,41,45], [1,5,15,25,41,45],
    [1,3,5,9,15,25,75], [3,5,15,25,41,45], [1,3,5,15,25,41,45], [1,9,15,25,41,45], [1,5,15,41,75],
    [3,9,15,25,41,45], [1,3,9,15,25,41,45], [5,9,15,25,41,45], [1,5,9,15,25,41,45], [1,25,41,75],
    [3,5,9,15,25,41,45], [1,3,5,9,15,25,41,45], [5,9,15,41,75], [1,5,9,15,41,75], [1,5,25,41,75],
    [3,5,9,15,41,75], [1,3,5,9,15,41,75], [1,3,5,25,41,75], [1,9,25,41,75], [3,5,9,15,45,75],
    [3,9,25,41,75], [1,3,9,25,41,75], [5,9,25,41,75], [1,5,9,25,41,75], [1,15,25,41,75],
    [3,5,9,25,41,75], [1,3,5,9,25,41,75]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 159) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 ∧ t ≠ 36) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 9225 ∧ d ≤ 75) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 160, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 11 ∧ i.val ≠ 22 ∧ i.val ≠ 36) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 9225 ∧ d ≤ 75) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 160 := ⟨t, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i hg
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]

private lemma extend {m cap hi : ℕ} (h : Limited m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 36 ≤ hi) : Limited m a (hi + a) := by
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
  ∀ t : ℕ, 37 ≤ t → t ≤ hi → Represents m t

private lemma base_cover : Covers 9225 3075 := by
  have h : Limited 9225 75 159 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 123 (by decide)
  have h := extend h 205 (by decide)
  have h := extend h 225 (by decide)
  have h := extend h 369 (by decide)
  have h := extend h 615 (by decide)
  have h := extend h 1025 (by decide)
  have h := extend h 1845 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 9225 ∣ m) (ht : t ≤ 159) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 ∧ t ≠ 36) :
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
  ∀ t : ℕ, ∃ d, d ≤ 77 ∧ d % p = t % p ∧ Represents m d

private lemma digits3 : Digits 3 5 := by
  let f : Fin 3 → List ℕ := fun i =>
    [[], [1], [5]][i.val]!
  have h : ∀ i : Fin 3, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 5) ∧
      (f i).sum ≤ 77 ∧ (f i).sum % 3 = i.val := by decide +kernel
  intro t
  let i : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits5 : Digits 5 9 := by
  let f : Fin 5 → List ℕ := fun i =>
    [[], [1], [3,9], [3], [1,3]][i.val]!
  have h : ∀ i : Fin 5, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 9) ∧
      (f i).sum ≤ 77 ∧ (f i).sum % 5 = i.val := by decide +kernel
  intro t
  let i : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits41 : Digits 41 225 := by
  let f : Fin 41 → List ℕ := fun i =>
    [[], [1], [1,3,5,9,25], [3], [1,3], [5], [1,5], [3,5,15,25], [3,5], [1,3,5], [1,9], [3,9,15,25], [3,9],
    [1,3,9], [5,9], [1,5,9], [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [1,3,5,9,45],
    [3,5,15], [1,3,5,15], [1,9,15], [1,25], [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15], [1,5,25],
    [3,5,9,15], [1,3,5,9,15], [1,3,5,25], [1,9,25], [3,5,9,15,45], [3,9,25], [1,3,9,25], [5,9,25],
    [1,5,9,25]][i.val]!
  have h : ∀ i : Fin 41, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 225) ∧
      (f i).sum ≤ 77 ∧ (f i).sum % 41 = i.val := by decide +kernel
  intro t
  let i : Fin 41 := ⟨t % 41, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 37*p + 77 ≤ hi) (e : ℕ) :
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
    have low : 37 ≤ u := Nat.le_of_mul_le_mul_left (by rw [mul_comm p 37]; omega) hp
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    rw [← ht]
    exact combine hp (dvd_mul_of_dvd_left hv _) hvp ds (ih u low high)

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 9225 ∣ m)
    (hp : 0 < p) (hm' : ¬ p ∣ m) (hl : 2*p + 37 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    let u := (t-37)/p
    let d := (t-37)%p + 37
    have hd : d < p+37 := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
    have ld : 37 ≤ d := by unfold d; omega
    have ht : d + p*u = t := by
      unfold d u
      have := Nat.mod_add_div (t-37) p
      omega
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 7 ∧ w ≠ 11 ∧ w ≠ 22 ∧ w ≠ 36) :
        Represents (m*p^e) w := by
      by_cases low : 37 ≤ w
      · exact ih w low (hw.trans high)
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 7 ∧ u ≠ 11 ∧ u ≠ 22 ∧ u ≠ 36
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · have he : d+p+p*(u-1) = t := by
        rw [Nat.mul_sub, mul_one]
        have : p ≤ p*u := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d+p) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by omega))

private def Good (m : ℕ) := 9225 ∣ m ∧ ∃ hi, Covers m hi ∧ 3 * hi = m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 3*(2*p + 37) ≤ m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he]

private def core (b c : ℕ) := 81*5^b*41^c

private lemma prefix_good {b c : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) :
    Good (core b c) := by
  have h₀ := scale_initial base_cover (by decide : 0 < 3) digits3
    (by decide) (by decide) (by decide) 2
  have h₁ := scale_initial h₀ (by decide : 0 < 5) digits5 (by decide) (by decide)
    (by decide) (b-2)
  have h₂ := scale_initial h₁ (by decide : 0 < 41) digits41
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 37*41+77 ≤ 3075*3^2) (Nat.le_mul_of_pos_right _ (by positivity))) (c-1)
  have hm : 9225 * 3^2 * 5^(b-2) * 41^(c-1) = 81 * 5^b * 41^c := by
    have h₅ : 5^b = 5^2*5^(b-2) := by rw [← pow_add, Nat.add_sub_of_le hb]
    have h₃₇ : 41^c = 41^1*41^(c-1) := by rw [← pow_add, Nat.add_sub_of_le hc]
    rw [h₅,h₃₇]; ring
  rw [hm] at h₂
  have hd : 9225 ∣ 81*5^b*41^c := by
    rw [← hm]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have good : Good (81 * 5^b * 41^c) := ⟨hd,_,h₂,by rw [← hm]; ring⟩
  exact good

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 41 < p) (b c : ℕ) :
    p.Coprime (core b c) := by
  apply hp.coprime_iff_not_dvd.mpr
  unfold core
  simp only [hp.dvd_mul]
  rintro ((h|h)|h)
  · change p ∣ 3^4 at h
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)

private lemma sigma_core (b c : ℕ) : sigma 1 (core b c) =
    121*sigma 1 (5^b)*sigma 1 (41^c) := by
  have cp : (81*5^b).Coprime (41^c) := ((by decide : Nat.Coprime 81 41).mul_left
    ((by decide : Nat.Coprime 5 41).pow_left b)).pow_right c
  have sq : sigma 1 81 = 121 :=
    (sigma_one_apply_prime_pow (i := 4) (by decide : Nat.Prime 3)).trans (by decide)
  unfold core
  rw [isMultiplicative_sigma.map_mul_of_coprime cp,
    isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 81 5).pow_right b),sq]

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

private lemma lower {u v b c : ℕ} (hb : u ≤ b) (hc : v ≤ c) :
    core u v ≤ core b c := Nat.mul_le_mul
      (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right (by decide : 0 < 5) hb))
      (Nat.pow_le_pow_right (by decide) hc)

private lemma size_tail {A x p q r s y f i j k l g : ℕ} (al : 3404025 ≤ A)
    (xl : 61 ≤ x) (pl : 67 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (sy : s < y)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hg : 0 < g)
    (hn : A*x^f*p^i*q^j*r^k*s^l*y^g < 10^21) :
    A*61^6 < 10^21 ∧ f+i+j+k+l+g ≤ 7 ∧ (2127515625 ≤ A → f+i+j+k+l+g ≤ 6) := by
  have bd : A*61^(f+i+j+k+l+g) < 10^21 := by
    simp only [pow_add,← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left xl _))
        (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
        (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
        (Nat.pow_le_pow_left (by omega) _)) hn
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by decide) (by omega))) bd,?_,?_⟩
  · by_contra! ge
    have h₀ : A*61^f*67^(i+j+k+l+g) < 10^21 := by
      simp only [pow_add,← mul_assoc]
      exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left xl _))
          (Nat.pow_le_pow_left pl _)) (Nat.pow_le_pow_left (by omega) _))
          (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
          (Nat.pow_le_pow_left (by omega) _)) hn
    have h₁ : 61^3*67^5 ≤ 61^f*67^(i+j+k+l+g) := by
      calc
        _ ≤ 61^(f+(i+j+k+l+g-5))*67^5 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 61^f*(61^(i+j+k+l+g-5)*67^5) := by rw [pow_add,mul_assoc]
        _ ≤ 61^f*(67^(i+j+k+l+g-5)*67^5) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
        _ = _ := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
    rw [mul_assoc] at h₀
    exact (by decide : ¬3404025*(61^3*67^5) < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul al h₁) h₀)
  · intro big
    by_contra! ge
    exact (by decide : ¬2127515625*61^7 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul big (Nat.pow_le_pow_right (by decide) (by omega))) bd)

private def Pairs (A B : ℕ) : Prop :=
  (A=3404025 ∧ B=6462973) ∨ (A=85100625 ∧ B=162825223) ∨
  (A=2127515625 ∧ B=4071881473) ∨ (A=5722166025 ∧ B=10864415155)

private lemma prefix_cases {b c : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c)
    (sm : core b c*61^6 < 10^21) (bad : ¬3 ∣ sigma 1 (core b c)) :
    Pairs (core b c) (sigma 1 (core b c)) := by
  have bc : b < 8 := by
    by_contra! ge
    exact (by decide : ¬ core 8 2 * 61^6 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower ge hc)) sm)
  have cc : c < 5 := by
    by_contra! ge
    exact (by decide : ¬ core 2 5 * 61^6 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower hb ge)) sm)
  have ce : c ≠ 3 := by
    intro ne
    rw [sigma_core,ne,sigma_one_apply_prime_pow (by decide : Nat.Prime 41)] at bad
    exact bad (dvd_mul_of_dvd_right (by decide) _)
  unfold Pairs
  rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 41)] at bad ⊢
  rcases (show c=2 ∨ c=4 by omega) with rfl|rfl
  · rcases (show b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact (bad (by decide)).elim
    · decide
    · exact (bad (by decide)).elim
    · decide
    · exact (bad (by decide)).elim
  · have be : b=2 := by
      by_contra! ne
      exact (by decide : ¬ core 3 4 * 61^6 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower (by omega) le_rfl)) sm)
    subst b
    decide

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

private lemma twice {a : ℕ} (o : Odd a) : 2 ∣ a+1 := by
  obtain ⟨k,h⟩ := o
  omega

private def early (a b t : ℕ) := smallmod b (10^21/a) 32 b a 0 t

private lemma early_sound {a b z t : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : a*z < 10^21)
    (hd : b ∣ a*z+t) (h : early a b t = true) : False := by
  have hz : z ≤ 10^21/a := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hn.le)
  have hu : b ∣ b*z + 0 := by rw [add_zero]; exact dvd_mul_right _ _
  exact smallmod_sound hb hz _ _ _ _ _ hu hd h

private def screen (A B : ℕ) := (List.range 428).all fun i =>
  let x := 61+i
  let a := A*x^2
  decide (10^21 ≤ a*61*67^4) || early a (16*(B*(1+x+x^2))) 1

private lemma screened {A B x p q r s y : ℕ} (pair : Pairs A B)
    (small : A < 2127515625)
    (xl : 61 ≤ x) (pl : 61 ≤ p) (ql : 67 ≤ q) (pq : p<q) (qr : q<r) (rs : r<s) (sy : s<y)
    (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s) (oy : Odd y)
    (hn : A*x^2*p*q*r*s*y < 10^21)
    (eq : B*(1+x+x^2)*(p+1)*(q+1)*(r+1)*(s+1)*(y+1) = 2*(A*x^2*p*q*r*s*y)+2) : False := by
  have check : screen A B = true := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · decide +kernel
    · decide +kernel
    · omega
    · omega
  obtain ⟨al,bl⟩ : 3404025 ≤ A ∧ 0 < B := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  let a := A*x^2
  let b := B*(1+x+x^2)
  have hx : 0 < x := by omega
  have ha : 0 < a := Nat.mul_pos (by omega) (by positivity)
  have hb : 0 < b := by unfold b; positivity
  have bx : a*61*67^4 < 10^21 := by
    rw [show a*61*67^4=a*61*67*67*67*67 by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left a pl) (by omega)) (by omega)) (by omega)) (by omega)) hn
  have xu : x < 489 := by
    by_contra! ge
    exact (by decide : ¬3404025*489^2*61*67^4 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul al (Nat.pow_le_pow_left ge 2)))) bx)
  have c := List.all_eq_true.mp check (x-61) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le xl] at c
  simp only [Bool.or_eq_true,decide_eq_true_eq] at c
  rcases c with cc|cc
  · exact bx.not_ge cc
  have dv : b*2*2*2*2*2 ∣ b*(p+1)*(q+1)*(r+1)*(s+1)*(y+1) := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _)
      (twice op)) (twice oq)) (twice or')) (twice os)) (twice oy)
  change b*(p+1)*(q+1)*(r+1)*(s+1)*(y+1) = 2*(a*p*q*r*s*y)+2 at eq
  rw [eq,show b*2*2*2*2*2=2*(16*b) by ring,
    show 2*(a*p*q*r*s*y)+2=2*(a*(p*q*r*s*y)+1) by ring] at dv
  have hd := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) dv
  have hn' : a*(p*q*r*s*y) < 10^21 := by simpa only [← mul_assoc] using hn
  exact early_sound ha (by positivity) hn' hd cc

private lemma sq_sigma {p : ℕ} (hp : p.Prime) : sigma 1 (p^2) = 1+p+p^2 := by
  rw [sigma_one_apply_prime_pow hp]
  simp [sum_range_succ]

private lemma no_factor {a : ℕ} (ha : a.Prime) (hl : 39 ≤ a) : ¬11 ∣ a := by
  intro h
  exact (by omega : 11 ≠ a) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) ha).mp h)

private lemma mod_three {x : ℕ} (hx : x.Prime) (xl : 61 ≤ x) (bad : ¬3 ∣ x+1) :
    (x+1)%3=2 := by
  have nd : ¬3 ∣ x := fun h => (by omega : 3 ≠ x)
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hx).mp h)
  omega

private lemma no_six {A B x p q r s y : ℕ} (pair : Pairs A B)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hy : y.Prime)
    (xl : 61 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s) (sy : s < y)
    (eq : B*(x+1)*(p+1)*(q+1)*(r+1)*(s+1)*(y+1) = 2*(A*x*p*q*r*s*y)+2) : False := by
  obtain ⟨da,mb⟩ : 3 ∣ A ∧ B%3=1 := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have dn := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da x) p) q) r) s) y
  have bad : ¬3 ∣ B*(x+1)*(p+1)*(q+1)*(r+1)*(s+1)*(y+1) := by omega
  have mx := mod_three hx (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _) _))
  have mp := mod_three hp (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _))
  have mq := mod_three hq (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _))
  have mr := mod_three hr (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
  have ms := mod_three hs (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have my := mod_three hy (by omega) (fun h => bad (dvd_mul_of_dvd_right h _))
  have me : (B*(x+1)*(p+1)*(q+1)*(r+1)*(s+1)*(y+1))%3 = 1 := by
    rw [Nat.mul_mod _ (y+1),Nat.mul_mod _ (s+1),Nat.mul_mod _ (r+1),Nat.mul_mod _ (q+1),
      Nat.mul_mod _ (p+1),Nat.mul_mod _ (x+1),mb,mx,mp,mq,mr,ms,my]
  omega

private lemma by_powers {A B x p q r s y f i j k l g t : ℕ} (pair : Pairs A B)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hy : y.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s) (oy : Odd y)
    (xl : 61 ≤ x) (pl : 67 ≤ p) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s) (sy : s < y)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hg : 0 < g)
    (deg : f+i+j+k+l+g ≤ 7) (dg : 2127515625 ≤ A → f+i+j+k+l+g ≤ 6)
    (gaps : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (hn : A*x^f*p^i*q^j*r^k*s^l*y^g < 10^21)
    (eq : B*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)*sigma 1 (s^l)*sigma 1 (y^g) =
      2*(A*x^f*p^i*q^j*r^k*s^l*y^g)+t) : False := by
  obtain ⟨na,db⟩ : ¬11 ∣ A ∧ 11 ∣ B := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have de : 2 ∣ B*sigma 1 (x^f)*sigma 1 (p^i) := by
    rcases (show f=1 ∨ i=1 by omega) with e|e
    · rw [e,pow_one,sigma_prime hx]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (twice ox) _) _
    · rw [e,pow_one,sigma_prime hp]
      exact dvd_mul_of_dvd_right (twice op) _
  have ds := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left de (sigma 1 (q^j))) (sigma 1 (r^k))) (sigma 1 (s^l))) (sigma 1 (y^g))
  have d11 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db (sigma 1 (x^f))) (sigma 1 (p^i)))
      (sigma 1 (q^j))) (sigma 1 (r^k))) (sigma 1 (s^l))) (sigma 1 (y^g))
  have tt : t = 2 := by
    by_contra ne
    have pr : Nat.Prime 11 := by decide
    have n11 : 11 ∣ 2*(A*x^f*p^i*q^j*r^k*s^l*y^g) := by omega
    simp only [pr.dvd_mul] at n11
    rcases n11 with a|((((((a|a)|a)|a)|a)|a)|a)
    · exact (by decide : ¬11 ∣ 2) a
    · exact na a
    · exact no_factor hx (by omega) (pr.dvd_of_dvd_pow a)
    · exact no_factor hp (by omega) (pr.dvd_of_dvd_pow a)
    · exact no_factor hq (by omega) (pr.dvd_of_dvd_pow a)
    · exact no_factor hr (by omega) (pr.dvd_of_dvd_pow a)
    · exact no_factor hs (by omega) (pr.dvd_of_dvd_pow a)
    · exact no_factor hy (by omega) (pr.dvd_of_dvd_pow a)
  subst t
  clear ds d11 de gaps
  rcases (show f=2 ∨ i=2 ∨ j=2 ∨ k=2 ∨ l=2 ∨ g=2 ∨ f+i+j+k+l+g=6 by omega)
    with e|e|e|e|e|e|e
  · rw [show f = 2 by omega,
      show i = 1 by omega,
      show j = 1 by omega,
      show k = 1 by omega,
      show l = 1 by omega,
      show g = 1 by omega] at eq hn
    simp only [pow_one,sq_sigma hx, sigma_prime hp, sigma_prime hq, sigma_prime hr, sigma_prime hs, sigma_prime hy] at eq hn
    refine screened (x := x) (p := p) (q := q) (r := r) (s := s) (y := y)
      pair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      op oq or' os oy ?_ ?_
    · exact hn
    · exact eq
  · rw [show f = 1 by omega,
      show i = 2 by omega,
      show j = 1 by omega,
      show k = 1 by omega,
      show l = 1 by omega,
      show g = 1 by omega] at eq hn
    simp only [pow_one,sigma_prime hx, sq_sigma hp, sigma_prime hq, sigma_prime hr, sigma_prime hs, sigma_prime hy] at eq hn
    refine screened (x := p) (p := x) (q := q) (r := r) (s := s) (y := y)
      pair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      ox oq or' os oy ?_ ?_
    · convert hn using 1; ring
    · convert eq using 1 <;> ring
  · rw [show f = 1 by omega,
      show i = 1 by omega,
      show j = 2 by omega,
      show k = 1 by omega,
      show l = 1 by omega,
      show g = 1 by omega] at eq hn
    simp only [pow_one,sigma_prime hx, sigma_prime hp, sq_sigma hq, sigma_prime hr, sigma_prime hs, sigma_prime hy] at eq hn
    refine screened (x := q) (p := x) (q := p) (r := r) (s := s) (y := y)
      pair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      ox op or' os oy ?_ ?_
    · convert hn using 1; ring
    · convert eq using 1 <;> ring
  · rw [show f = 1 by omega,
      show i = 1 by omega,
      show j = 1 by omega,
      show k = 2 by omega,
      show l = 1 by omega,
      show g = 1 by omega] at eq hn
    simp only [pow_one,sigma_prime hx, sigma_prime hp, sigma_prime hq, sq_sigma hr, sigma_prime hs, sigma_prime hy] at eq hn
    refine screened (x := r) (p := x) (q := p) (r := q) (s := s) (y := y)
      pair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      ox op oq os oy ?_ ?_
    · convert hn using 1; ring
    · convert eq using 1 <;> ring
  · rw [show f = 1 by omega,
      show i = 1 by omega,
      show j = 1 by omega,
      show k = 1 by omega,
      show l = 2 by omega,
      show g = 1 by omega] at eq hn
    simp only [pow_one,sigma_prime hx, sigma_prime hp, sigma_prime hq, sigma_prime hr, sq_sigma hs, sigma_prime hy] at eq hn
    refine screened (x := s) (p := x) (q := p) (r := q) (s := r) (y := y)
      pair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      ox op oq or' oy ?_ ?_
    · convert hn using 1; ring
    · convert eq using 1 <;> ring
  · rw [show f = 1 by omega,
      show i = 1 by omega,
      show j = 1 by omega,
      show k = 1 by omega,
      show l = 1 by omega,
      show g = 2 by omega] at eq hn
    simp only [pow_one,sigma_prime hx, sigma_prime hp, sigma_prime hq, sigma_prime hr, sigma_prime hs, sq_sigma hy] at eq hn
    refine screened (x := y) (p := x) (q := p) (r := q) (s := r) (y := s)
      pair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      ox op oq or' os ?_ ?_
    · convert hn using 1; ring
    · convert eq using 1 <;> ring
  · rw [show f = 1 by omega,
      show i = 1 by omega,
      show j = 1 by omega,
      show k = 1 by omega,
      show l = 1 by omega,
      show g = 1 by omega] at eq hn
    simp only [pow_one,sigma_prime hx, sigma_prime hp, sigma_prime hq, sigma_prime hr, sigma_prime hs, sigma_prime hy] at eq hn
    exact no_six pair hx hp hq hr hs hy xl xp pq qr rs sy eq

private lemma exclude {b c x p q r s y f i j k l g : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hy : y.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s) (oy : Odd y)
    (xl : 61 ≤ x) (pl : 67 ≤ p) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s) (sy : s < y)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hg : 0 < g)
    (hn : core b c * x^f * p^i * q^j * r^k * s^l * y^g < 10^21)
    (hw : (core b c * x^f * p^i * q^j * r^k * s^l * y^g).Weird)
    (hdef : ∀ u ∈ (core b c * x^f * p^i * q^j * r^k * s^l * y^g).properDivisors, u.Deficient) : False := by
  have cx := prefix_coprime hx (by omega) b c
  have cp := (prefix_coprime hp (by omega) b c).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := ((prefix_coprime hq (by omega) b c).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((prefix_coprime hr (by omega) b c).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  have cs := ((((prefix_coprime hs (by omega) b c).mul_right
    (((Nat.coprime_primes hs hx).mpr (by omega)).pow_right f)).mul_right
    (((Nat.coprime_primes hs hp).mpr (by omega)).pow_right i)).mul_right
    (((Nat.coprime_primes hs hq).mpr (by omega)).pow_right j)).mul_right
    (((Nat.coprime_primes hs hr).mpr rs.ne').pow_right k)
  have cy := (((((prefix_coprime hy (by omega) b c).mul_right
    (((Nat.coprime_primes hy hx).mpr (by omega)).pow_right f)).mul_right
    (((Nat.coprime_primes hy hp).mpr (by omega)).pow_right i)).mul_right
    (((Nat.coprime_primes hy hq).mpr (by omega)).pow_right j)).mul_right
    (((Nat.coprime_primes hy hr).mpr (by omega)).pow_right k)).mul_right
    (((Nat.coprime_primes hy hs).mpr sy.ne').pow_right l)
  let m := core b c * x^f * p^i * q^j * r^k * s^l
  have lx := xl.trans (Nat.le_self_pow hf.ne' x)
  have lp := (xl.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
  have lq := ((xl.trans xp.le).trans pq.le).trans (Nat.le_self_pow hj.ne' q)
  have lr := (((xl.trans xp.le).trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' r)
  have ls := (show 61 ≤ s by omega).trans (Nat.le_self_pow hl.ne' s)
  have ly := (show 61 ≤ y by omega).trans (Nat.le_self_pow hg.ne' y)
  have lm : 83025 ≤ core b c := lower hb hc
  have mx := Nat.mul_le_mul lm lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have mr := Nat.mul_le_mul mq lr
  have ms := Nat.mul_le_mul mr ls
  have qu : q < 2000 := by
    by_contra! ge
    have qq := (show 2000 ≤ q by omega).trans (Nat.le_self_pow hj.ne' q)
    have rr := (show 2000 ≤ r by omega).trans (Nat.le_self_pow hk.ne' r)
    have ss := (show 2000 ≤ s by omega).trans (Nat.le_self_pow hl.ne' s)
    have yy := (show 2000 ≤ y by omega).trans (Nat.le_self_pow hg.ne' y)
    exact (by decide : ¬83025*61*61*2000*2000*2000*2000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) ss) yy) hn)
  have ru : r < 150000 := by
    by_contra! ge
    have rr := (show 150000 ≤ r by omega).trans (Nat.le_self_pow hk.ne' r)
    have ss := (show 150000 ≤ s by omega).trans (Nat.le_self_pow hl.ne' s)
    have yy := (show 150000 ≤ y by omega).trans (Nat.le_self_pow hg.ne' y)
    exact (by decide : ¬83025*61*61*61*150000*150000*150000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul mq rr) ss) yy) hn)
  have su : s < 5000000 := by
    by_contra! ge
    have ss := (show 5000000 ≤ s by omega).trans (Nat.le_self_pow hl.ne' s)
    have yy := (show 5000000 ≤ y by omega).trans (Nat.le_self_pow hg.ne' y)
    exact (by decide : ¬83025*61*61*61*61*5000000*5000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mr ss) yy) hn)
  have yu : y < 1000000000 := by
    by_contra! ge
    have yy := (show 1000000000 ≤ y by omega).trans (Nat.le_self_pow hg.ne' y)
    exact (by decide : ¬83025*61*61*61*61*61*1000000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul ms yy) hn)
  have gx := (prefix_good hb hc).mul hx cx (by omega) f
  have gp := gx.mul hp cp (by omega) i
  have gq := gp.mul hq cq (by omega) j
  have gr := gq.mul hr cr (by omega) k
  have gs := gr.mul hs cs (by omega) l
  have gy : Good (m*y^g) := gs.mul hy cy (by omega) g
  have ab : m*y^g < ∑ u ∈ (m*y^g).properDivisors, u := hw.1
  obtain ⟨t, ht, he⟩ : ∃ t, 0 < t ∧ sigma 1 (m*y^g) = 2*(m*y^g)+t := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m*y^g).properDivisors, u) - m*y^g, by omega, by omega⟩
  have eq := he
  rw [isMultiplicative_sigma.map_mul_of_coprime (cy.symm.pow_right g)] at eq
  have mp' : 0 < m := lt_of_lt_of_le (by decide) ms
  have defm := deficient_bound hdef (dvd_mul_right m (y^g))
    (lt_mul_of_one_lt_right mp' (hy.one_lt.trans_le (Nat.le_self_pow hg.ne' y)))
  have hu : 3*t ≤ m*y^g := by
    have upper := Nat.mul_le_mul defm.le (upper_one hy 60 (by omega) g)
    change sigma 1 m * (60 * sigma 1 (y^g)) ≤ 2 * m * (61 * y^g) at upper
    change sigma 1 m * sigma 1 (y^g) = 2*(m*y^g)+t at eq
    linarith only [eq,upper,Nat.zero_le (m*y^g)]
  have gaps : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22 := by
    by_contra! exc
    have hrep : Represents (m*y^g) t := by
      by_cases ge : 37 ≤ t
      · obtain ⟨_,hi',cover,hhi⟩ := gy
        exact cover t ge (by omega)
      by_cases sm : t = 36
      · have h₀ : Represents 81 36 := by
          refine ⟨{9,27},by decide,?_⟩
          decide
        rw [sm]
        exact h₀.lift (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _) _) _) _)
      exact small gy.1 (by omega) (by omega)
    obtain ⟨z,dz,st⟩ := hrep
    apply represented_excess hw he _ st
    intro u h
    have ul : u ≤ t := by
      rw [← st]
      exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
    exact Nat.mem_properDivisors.mpr ⟨dz u h, lt_of_le_of_lt ul (by omega : t < m*y^g)⟩
  unfold m at eq
  rw [isMultiplicative_sigma.map_mul_of_coprime (cs.symm.pow_right l),
    isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k),
    isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)] at eq
  have bad : ¬3 ∣ sigma 1 (core b c) := by
    intro dv
    have a : 3 ∣ core b c := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (by decide : 3 ∣ 81) _) _
    have dn := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left a (x^f)) (p^i)) (q^j))
      (r^k)) (s^l)) (y^g)
    have ds := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv (sigma 1 (x^f)))
        (sigma 1 (p^i))) (sigma 1 (q^j))) (sigma 1 (r^k))) (sigma 1 (s^l))) (sigma 1 (y^g))
    omega
  have c2 : 2 ≤ c := by
    by_contra! sm
    rw [sigma_core,show c=1 by omega,pow_one,sigma_prime (by decide : Nat.Prime 41)] at bad
    exact bad (dvd_mul_of_dvd_right (by decide) _)
  obtain ⟨smallA,deg,dg⟩ := size_tail (show 3404025 ≤ core b c from lower hb c2)
    xl pl pq qr rs sy hf hi hj hk hl hg hn
  exact by_powers (prefix_cases hb c2 smallA bad) hx hp hq hr hs hy ox op oq or' os oy
    xl pl xp pq qr rs sy hf hi hj hk hl hg deg dg gaps hn eq

end SixPrimes

open SixPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro branches xs ys h valid
  obtain ⟨h47,h53,h59,_,_⟩ := branches
  obtain ⟨slot,hys,hl⟩ := h
  rcases ys with _ | ⟨⟨x,f⟩,ys⟩
  · simp at hl
  rcases ys with _ | ⟨⟨p,i⟩,ys⟩
  · simp at hl
  rcases ys with _ | ⟨⟨q,j⟩,ys⟩
  · simp at hl
  have hlen : ys.length = 3 := by simpa using hl
  obtain ⟨⟨r,k⟩,⟨s,l⟩,⟨y,g⟩,rfl⟩ := List.length_eq_three.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hys
  obtain ⟨xl,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,rs,sl,hs,os,hl',sy,yl,hy,oy,hg,hnil⟩ := hys
  obtain ⟨⟨a,u⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨v,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨w,c⟩,xs,hc,s₃,rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain rfl := List.forall₂_nil_left_iff.mp s₃
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = v := hb.2.1
  obtain rfl : 41 = w := hc.2.1
  obtain rfl : 4 = u := ha.2.2.2 rfl
  by_cases low : 61 ≤ x
  · intro n hn hw hdef
    have hn' : n = core b c * x^f * p^i * q^j * r^k * s^l * y^g := by
      simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
      rfl
    rw [hn'] at hn hw hdef
    have high : 67 ≤ p := by
      have ph : 63 ≤ p := by omega
      by_contra! ge
      interval_cases p <;> exact (by decide : ¬Nat.Prime _) hp
    exact exclude hb.2.2.1 hc.2.2.1 hx hp hq hr hs hy ox op oq or' os oy low high
      (by omega) (by omega) (by omega) (by omega) (by omega) hf hi hj hk hl' hg hn hw hdef
  have cases : x=47 ∨ x=53 ∨ x=59 := by
    interval_cases x <;> first | omega | exact ((by decide : ¬Nat.Prime _) hx).elim
  rcases cases with rfl|rfl|rfl
  · refine h47 [(3,4),(5,b),(41,c),(47,f)] [(p,i),(q,j),(r,k),(s,l),(y,g)] ⟨?_,?_,rfl⟩ valid
    · exact List.Forall₂.cons ha (List.Forall₂.cons hb (List.Forall₂.cons hc
        (List.Forall₂.cons ⟨hx,rfl,hf,by simp⟩ List.Forall₂.nil)))
    · exact ⟨xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,rs,sl,hs,os,hl',sy,yl,hy,oy,hg,hnil⟩
  · refine h53 [(3,4),(5,b),(41,c),(53,f)] [(p,i),(q,j),(r,k),(s,l),(y,g)] ⟨?_,?_,rfl⟩ valid
    · exact List.Forall₂.cons ha (List.Forall₂.cons hb (List.Forall₂.cons hc
        (List.Forall₂.cons ⟨hx,rfl,hf,by simp⟩ List.Forall₂.nil)))
    · exact ⟨xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,rs,sl,hs,os,hl',sy,yl,hy,oy,hg,hnil⟩
  · refine h59 [(3,4),(5,b),(41,c),(59,f)] [(p,i),(q,j),(r,k),(s,l),(y,g)] ⟨?_,?_,rfl⟩ valid
    · exact List.Forall₂.cons ha (List.Forall₂.cons hb (List.Forall₂.cons hc
        (List.Forall₂.cons ⟨hx,rfl,hf,by simp⟩ List.Forall₂.nil)))
    · exact ⟨xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,rs,sl,hs,os,hl',sy,yl,hy,oy,hg,hnil⟩
