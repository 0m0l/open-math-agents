import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

-- Credit: @para1lel

/-
The interval from 9675 lifts to n/3. The small gaps are 2,7,11,22,
and divisibility by 2 and 11 of the divisor sum forces excess two.
AM–GM on the first four free primes permits at most one repeated
factor in the tail. Reduction modulo three leaves only squarefree
tails and three prefixes. The first one or two primes then determine
a linear congruence for the product of the others. A bounded Euclidean
algorithm rules it out using the upper bound on n.
-/

namespace FivePrimes

open Finset ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 37 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 166) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [1,3,5], [1,9], [], [3,9], [1,3,9], [5,9], [1,5,9],
    [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [], [3,5,15], [1,3,5,15], [1,9,15], [1,25],
    [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15], [1,5,25], [3,5,9,15], [1,3,5,9,15], [1,3,5,25],
    [1,9,25], [], [3,9,25], [1,3,9,25], [5,9,25], [1,5,9,25], [1,15,25], [3,5,9,25], [1,3,5,9,25],
    [1,3,15,25], [5,15,25], [1,5,15,25], [1,3,43], [3,5,15,25], [1,3,5,15,25], [1,9,15,25], [3,5,43],
    [3,9,15,25], [1,3,9,15,25], [5,9,15,25], [1,5,9,15,25], [1,3,9,43], [3,5,9,15,25], [1,3,5,9,15,25],
    [1,15,43], [3,5,9,43], [1,3,5,9,43], [1,3,15,43], [5,15,43], [1,5,15,43], [5,15,45], [3,5,15,43],
    [1,3,5,15,43], [1,9,15,43], [1,25,43], [3,9,15,43], [1,3,9,15,43], [5,9,15,43], [1,5,9,15,43],
    [1,5,25,43], [3,5,9,15,43], [1,3,5,9,15,43], [1,3,5,25,43], [1,9,25,43], [1,3,5,25,45],
    [3,9,25,43], [1,3,9,25,43], [5,9,25,43], [1,5,9,25,43], [1,15,25,43], [3,5,9,25,43],
    [1,3,5,9,25,43], [1,3,15,25,43], [5,15,25,43], [1,5,15,25,43], [5,15,25,45], [3,5,15,25,43],
    [1,3,5,15,25,43], [1,9,15,25,43], [1,3,5,15,25,45], [3,9,15,25,43], [1,3,9,15,25,43],
    [5,9,15,25,43], [1,5,9,15,25,43], [5,9,15,25,45], [3,5,9,15,25,43], [1,3,5,9,15,25,43],
    [3,5,9,15,25,45], [1,3,5,9,15,25,45], [1,15,43,45], [3,5,9,43,45], [1,3,5,9,43,45], [1,3,15,43,45],
    [5,15,43,45], [1,5,15,43,45], [1,9,25,75], [3,5,15,43,45], [1,3,5,15,43,45], [1,9,15,43,45],
    [1,25,43,45], [3,9,15,43,45], [1,3,9,15,43,45], [5,9,15,43,45], [1,5,9,15,43,45], [1,5,25,43,45],
    [3,5,9,15,43,45], [1,3,5,9,15,43,45], [1,3,5,25,43,45], [1,9,25,43,45], [1,3,5,15,25,75],
    [3,9,25,43,45], [1,3,9,25,43,45], [5,9,25,43,45], [1,5,9,25,43,45], [1,15,25,43,45],
    [3,5,9,25,43,45], [1,3,5,9,25,43,45], [1,3,15,25,43,45], [5,15,25,43,45], [1,5,15,25,43,45],
    [3,5,9,43,75], [3,5,15,25,43,45], [1,3,5,15,25,43,45], [1,9,15,25,43,45], [1,5,15,43,75],
    [3,9,15,25,43,45], [1,3,9,15,25,43,45], [5,9,15,25,43,45], [1,5,9,15,25,43,45], [1,25,43,75],
    [3,5,9,15,25,43,45], [1,3,5,9,15,25,43,45], [5,9,15,43,75], [1,5,9,15,43,75], [1,5,25,43,75],
    [3,5,9,15,43,75], [1,3,5,9,15,43,75], [1,3,5,25,43,75], [1,9,25,43,75], [1,3,5,25,45,75],
    [3,9,25,43,75], [1,3,9,25,43,75], [5,9,25,43,75], [1,5,9,25,43,75], [1,15,25,43,75],
    [3,5,9,25,43,75], [1,3,5,9,25,43,75], [1,3,15,25,43,75], [5,15,25,43,75], [1,5,15,25,43,75],
    [5,15,25,45,75]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 165) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 ∧ t ≠ 36) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 9675 ∧ d ≤ 75) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 166, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 11 ∧ i.val ≠ 22 ∧ i.val ≠ 36) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 9675 ∧ d ≤ 75) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 166 := ⟨t, by omega⟩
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

private lemma base_cover : Covers 9675 3225 := by
  have h : Limited 9675 75 165 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 129 (by decide)
  have h := extend h 215 (by decide)
  have h := extend h 225 (by decide)
  have h := extend h 387 (by decide)
  have h := extend h 645 (by decide)
  have h := extend h 1075 (by decide)
  have h := extend h 1935 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 9675 ∣ m) (ht : t ≤ 165) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 ∧ t ≠ 36) :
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
  ∀ t : ℕ, ∃ d, d ≤ 79 ∧ d % p = t % p ∧ Represents m d

private lemma digits3 : Digits 3 5 := by
  let f : Fin 3 → List ℕ := fun i =>
    [[], [1], [5]][i.val]!
  have h : ∀ i : Fin 3, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 5) ∧
      (f i).sum ≤ 79 ∧ (f i).sum % 3 = i.val := by decide +kernel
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
      (f i).sum ≤ 79 ∧ (f i).sum % 5 = i.val := by decide +kernel
  intro t
  let i : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits43 : Digits 43 225 := by
  let f : Fin 43 → List ℕ := fun i =>
    [[], [1], [5,15,25], [3], [1,3], [5], [1,5], [1,9,15,25], [3,5], [1,3,5], [1,9], [5,9,15,25], [3,9],
    [1,3,9], [5,9], [1,5,9], [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [5,15,45],
    [3,5,15], [1,3,5,15], [1,9,15], [1,25], [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15], [1,5,25],
    [3,5,9,15], [1,3,5,9,15], [1,3,5,25], [1,9,25], [1,3,5,25,45], [3,9,25], [1,3,9,25], [5,9,25],
    [1,5,9,25], [1,15,25], [3,5,9,25]][i.val]!
  have h : ∀ i : Fin 43, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 225) ∧
      (f i).sum ≤ 79 ∧ (f i).sum % 43 = i.val := by decide +kernel
  intro t
  let i : Fin 43 := ⟨t % 43, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 37*p + 79 ≤ hi) (e : ℕ) :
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

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 9675 ∣ m)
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

private def Good (m : ℕ) := 9675 ∣ m ∧ ∃ hi, Covers m hi ∧ 3 * hi = m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 3*(2*p + 37) ≤ m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he]

private def core (b c d : ℕ) := 243*5^b*43^c*67^d

private lemma cp67 (b c : ℕ) : Nat.Coprime 67 (243*5^b*43^c) :=
  (((by decide : Nat.Coprime 67 243).mul_right
    ((by decide : Nat.Coprime 67 5).pow_right b)).mul_right
    ((by decide : Nat.Coprime 67 43).pow_right c))

private lemma prefix_good {b c : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (d : ℕ) :
    Good (core b c d) := by
  have h₀ := scale_initial base_cover (by decide : 0 < 3) digits3
    (by decide) (by decide) (by decide) 3
  have h₁ := scale_initial h₀ (by decide : 0 < 5) digits5 (by decide) (by decide)
    (by decide) (b-2)
  have h₂ := scale_initial h₁ (by decide : 0 < 43) digits43
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 37*43+79 ≤ 3225*3^3) (Nat.le_mul_of_pos_right _ (by positivity))) (c-1)
  have hm : 9675 * 3^3 * 5^(b-2) * 43^(c-1) = 243 * 5^b * 43^c := by
    have h₅ : 5^b = 5^2*5^(b-2) := by rw [← pow_add, Nat.add_sub_of_le hb]
    have h₃₇ : 43^c = 43^1*43^(c-1) := by rw [← pow_add, Nat.add_sub_of_le hc]
    rw [h₅,h₃₇]; ring
  rw [hm] at h₂
  have hd : 9675 ∣ 243*5^b*43^c := by
    rw [← hm]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have good : Good (243 * 5^b * 43^c) := ⟨hd,_,h₂,by rw [← hm]; ring⟩
  have hl := Nat.le_of_dvd (by positivity) hd
  exact good.mul (by decide) (cp67 b c) (by omega) d

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 67 < p) (b c d : ℕ) :
    p.Coprime (core b c d) := by
  apply hp.coprime_iff_not_dvd.mpr
  unfold core
  simp only [hp.dvd_mul]
  rintro (((h|h)|h)|h)
  · change p ∣ 3^5 at h
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)

private lemma sigma_core (b c d : ℕ) : sigma 1 (core b c d) =
    364*sigma 1 (5^b)*sigma 1 (43^c)*sigma 1 (67^d) := by
  have cp : (243*5^b).Coprime (43^c) := ((by decide : Nat.Coprime 243 43).mul_left
    ((by decide : Nat.Coprime 5 43).pow_left b)).pow_right c
  have sq : sigma 1 243 = 364 :=
    (sigma_one_apply_prime_pow (i := 5) (by decide : Nat.Prime 3)).trans (by decide)
  unfold core
  rw [isMultiplicative_sigma.map_mul_of_coprime ((cp67 b c).symm.pow_right d),
    isMultiplicative_sigma.map_mul_of_coprime cp,
    isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 243 5).pow_right b),sq]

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

private lemma lower {u v w b c d : ℕ} (hb : u ≤ b) (hc : v ≤ c) (hd : w ≤ d) :
    core u v w ≤ core b c d := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 243 (Nat.pow_le_pow_right (by decide : 0 < 5) hb))
      (Nat.pow_le_pow_right (by decide) hc)) (Nat.pow_le_pow_right (by decide) hd)

private lemma pair_mean (a b : ℕ) : 4*(a*b) ≤ (a+b)^2 := by
  rcases le_total a b with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    linarith only [Nat.zero_le (d^2)]
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    linarith only [Nat.zero_le (d^2)]

private lemma four_mean (a b c d : ℕ) : 256*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  calc
    _ = 16 * ((4*(a*b))*(4*(c*d))) := by ring
    _ ≤ 16 * ((a+b)^2 * (c+d)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (pair_mean a b) (pair_mean c d))
    _ = (4*((a+b)*(c+d)))^2 := by ring
    _ ≤ ((a+b+(c+d))^2)^2 := Nat.pow_le_pow_left (pair_mean _ _) _
    _ = _ := by ring

private lemma four_primes {x p q r : ℕ} (hx : x.Prime) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (xl : 69 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (h : sigma 1 (core 2 1 1*x*p*q*r) < 2*(core 2 1 1*x*p*q*r)) : 108^4 ≤ x*p*q*r := by
  have cx := prefix_coprime hx (by omega) 2 1 1
  have cp := (prefix_coprime hp (by omega) 2 1 1).mul_right
    ((Nat.coprime_primes hp hx).mpr xp.ne')
  have cq := ((prefix_coprime hq (by omega) 2 1 1).mul_right
    ((Nat.coprime_primes hq hx).mpr (by omega))).mul_right
    ((Nat.coprime_primes hq hp).mpr pq.ne')
  have cr := (((prefix_coprime hr (by omega) 2 1 1).mul_right
    ((Nat.coprime_primes hr hx).mpr (by omega))).mul_right
    ((Nat.coprime_primes hr hp).mpr (by omega))).mul_right
    ((Nat.coprime_primes hr hq).mpr qr.ne')
  have sig : sigma 1 (core 2 1 1) = 33761728 := by
    rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 43),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 67)]
    decide
  rw [isMultiplicative_sigma.map_mul_of_coprime cr.symm,
    isMultiplicative_sigma.map_mul_of_coprime cq.symm,
    isMultiplicative_sigma.map_mul_of_coprime cp.symm,
    isMultiplicative_sigma.map_mul_of_coprime cx.symm,
    sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_prime hr,sig] at h
  change 33761728*(x+1)*(p+1)*(q+1)*(r+1) < 2*(17502075*x*p*q*r) at h
  have hl : 27*(p*q*r+x*q*r+x*p*r+x*p*q) ≤ x*p*q*r := by
    linarith only [h,Nat.zero_le (x*p*q*r),Nat.zero_le (x*p),Nat.zero_le (x*q),Nat.zero_le (x*r),
      Nat.zero_le (p*q),Nat.zero_le (p*r),Nat.zero_le (q*r),Nat.zero_le x,Nat.zero_le p,
      Nat.zero_le q,Nat.zero_le r]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hx.pos hp.pos) hq.pos) hr.pos) 3)
  calc
    _ = 27^4*(256*((p*q*r)*(x*q*r)*(x*p*r)*(x*p*q))) := by ring
    _ ≤ 27^4*(p*q*r+x*q*r+x*p*r+x*p*q)^4 := Nat.mul_le_mul_left _ (four_mean _ _ _ _)
    _ = (27*(p*q*r+x*q*r+x*p*r+x*p*q))^4 := (mul_pow _ _ _).symm
    _ ≤ (x*p*q*r)^4 := Nat.pow_le_pow_left hl _
    _ = _ := by ring

private lemma higher {A x p q r s f i j k l : ℕ}
    (xl : 69 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (al : 17502075 ≤ A) (am : 108^4 ≤ x*p*q*r)
    (hn : A*x^f*p^i*q^j*r^k*s^l < 10^21) :
    A*108^5 < 10^21 ∧ f+i+j+k+l ≤ 6 ∧ (32361336675 ≤ A → f+i+j+k+l ≤ 5) := by
  have sl : 108 ≤ s := by
    by_contra! ge
    have hu : x*p*q*r ≤ 107*107*107*107 := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
    exact (by decide : ¬108^4 ≤ 107*107*107*107) (am.trans hu)
  have hprod : 108^5 ≤ x*p*q*r*s := by
    rw [show 108^5 = 108^4*108 by decide]
    exact Nat.mul_le_mul am sl
  have bound : A*108^5*69^(f-1+(i-1)+(j-1)+(k-1)+(l-1)) < 10^21 := by
    apply lt_of_le_of_lt _ hn
    simp only [pow_add]
    have he : A*x^f*p^i*q^j*r^k*s^l =
        A*(x*p*q*r*s)*(x^(f-1)*p^(i-1)*q^(j-1)*r^(k-1)*s^(l-1)) := by
      rw [show x^f = x*x^(f-1) by rw [← pow_succ', Nat.sub_add_cancel hf],
        show p^i = p*p^(i-1) by rw [← pow_succ', Nat.sub_add_cancel hi],
        show q^j = q*q^(j-1) by rw [← pow_succ', Nat.sub_add_cancel hj],
        show r^k = r*r^(k-1) by rw [← pow_succ', Nat.sub_add_cancel hk],
        show s^l = s*s^(l-1) by rw [← pow_succ', Nat.sub_add_cancel hl]]
      ring
    rw [he]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hprod)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.pow_le_pow_left xl _) (Nat.pow_le_pow_left (by omega) _))
        (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
        (Nat.pow_le_pow_left (by omega) _))
  refine ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) bound, ?_⟩
  constructor
  · by_contra! ge
    exact (by decide : ¬17502075*108^5*69^2 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ al) (Nat.pow_le_pow_right (by decide) (by omega))) bound)
  · intro big
    by_contra! ge
    exact (by decide : ¬32361336675*108^5*69^1 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ big) (Nat.pow_le_pow_right (by decide) (by omega))) bound)

private def Pairs (A B : ℕ) : Prop :=
  (A=17502075 ∧ B=33761728) ∨ (A=437551875 ∧ B=850577728) ∨
  (A=10938796875 ∧ B=21270977728) ∨ (A=32361336675 ∧ B=62459196800)

private lemma prefix_cases {b c d : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (sm : core b c d*108^5 < 10^21) (bad : ¬3 ∣ sigma 1 (core b c d)) :
    Pairs (core b c d) (sigma 1 (core b c d)) := by
  have bc : b < 8 := by
    by_contra! ge
    exact (by decide : ¬ core 8 1 1 * 108^5 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower ge hc hd)) sm)
  have cc : c < 4 := by
    by_contra! ge
    exact (by decide : ¬ core 2 4 1 * 108^5 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower hb ge hd)) sm)
  have dc : d < 3 := by
    by_contra! ge
    exact (by decide : ¬ core 2 1 3 * 108^5 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower hb hc ge)) sm)
  have ce : c ≠ 2 := by
    intro c2
    rw [sigma_core,c2,sigma_one_apply_prime_pow (by decide : Nat.Prime 43)] at bad
    exact bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _)
  have de : d = 1 := by
    by_contra! ne
    rw [sigma_core,show d = 2 by omega,sigma_one_apply_prime_pow (by decide : Nat.Prime 67)] at bad
    exact bad (dvd_mul_of_dvd_right (by decide) _)
  subst d
  unfold Pairs
  rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 43),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 67)] at bad ⊢
  rcases (show c=1 ∨ c=3 by omega) with rfl|rfl
  · rcases (show b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact (bad (by decide)).elim
    · decide
    · exact (bad (by decide)).elim
    · decide
    · exact (bad (by decide)).elim
  · have be : b=2 := by
      by_contra! ne
      exact (by decide : ¬ core 3 3 1 * 108^5 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower (by omega) le_rfl le_rfl)) sm)
    subst b
    decide

private lemma residue_one {p : ℕ} (hp : p.Prime) (pl : 49 ≤ p) (op : Odd p)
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

private lemma residue {p e : ℕ} (hp : p.Prime) (op : Odd p) (lo : 49 ≤ p)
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

private lemma power_res {x e : ℕ} (hx : x.Prime) (xl : 49 ≤ x) (ox : Odd x)
    (h : ¬3 ∣ sigma 1 (x^e)) (he : 1 ≤ e ∧ e ≤ 3) :
    sigma 1 (x^e) % 3 = if e=1 then 2 else 1 := by
  have m := residue hx ox xl he h
  rw [sigma_one_apply_prime_pow hx]
  rcases (show e=1 ∨ e=2 ∨ e=3 by omega) with rfl|rfl|rfl
  · have eq : x%3=1 := by simp at m; omega
    simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,zero_add,if_true]
    omega
  · have eq : x%3=2 := by simp at m; omega
    simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,zero_add]
    rw [Nat.add_mod,Nat.add_mod 1,Nat.pow_mod,eq]
    decide
  · have eq : x%3=1 := by simp at m; omega
    simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,zero_add]
    rw [Nat.add_mod,Nat.add_mod (1+x),Nat.add_mod 1,Nat.pow_mod,Nat.pow_mod x 3,eq]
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

private def early (a b : ℕ) := smallmod b (10^21/a) 32 b a 0 1

private lemma early_sound {a b z : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : a*z < 10^21)
    (hd : b ∣ a*z+1) (h : early a b = true) : False := by
  have hz : z ≤ 10^21/a := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hn.le)
  have hu : b ∣ b*z + 0 := by rw [add_zero]; exact dvd_mul_right _ _
  exact smallmod_sound hb hz _ _ _ _ _ hu hd h

private lemma four_early {a b p q r s : ℕ} (ha : 0 < a) (hb : 0 < b)
    (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (hn : a*p*q*r*s < 10^21)
    (he : b*(p+1)*(q+1)*(r+1)*(s+1) = 2*(a*p*q*r*s)+2) (h : early a (8*b) = true) : False := by
  have hh : b*2*2*2*2 ∣ b*(p+1)*(q+1)*(r+1)*(s+1) := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _) (twice op))
      (twice oq)) (twice or')) (twice os)
  rw [he,show b*2*2*2*2=2*(8*b) by ring,
    show 2*(a*p*q*r*s)+2=2*(a*(p*q*r*s)+1) by ring] at hh
  have hd := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hh
  rw [show a*p*q*r*s = a*(p*q*r*s) by ring] at hn
  exact early_sound ha (by positivity) hn hd h

private def candidates (k : ℕ) := (List.range k).map fun i => 73+6*i

private def screen (A B : ℕ) := (candidates 82).all fun x =>
  decide (10^21 ≤ A*x^5) || early (A*x) (8*(B*(x+1))) ||
    (candidates 148).all fun p =>
      decide (p ≤ x ∨ 10^21 ≤ A*x*p^4) || early (A*x*p) (4*(B*(x+1)*(p+1)))

private lemma checked {A B : ℕ} (pair : Pairs A B) (mb : B%3=1) : screen A B = true := by
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact ((by decide : ¬62459196800%3=1) mb).elim

private lemma screen_sound {A B x p q r s : ℕ} (check : screen A B = true)
    (al : 17502075 ≤ A) (bl : 0 < B) (xl : 69 ≤ x) (xp : x < p) (pq : p < q)
    (qr : q < r) (rs : r < s) (mx : x%6=1) (mp : p%6=1)
    (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (hn : A*x*p*q*r*s < 10^21) (eq : B*(x+1)*(p+1)*(q+1)*(r+1)*(s+1) = 2*(A*x*p*q*r*s)+2) :
    False := by
  have bx : A*x^5 < 10^21 := by
    apply lt_of_le_of_lt _ hn
    rw [show A*x^5=A*x*x*x*x*x by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ xp.le) (by omega)) (by omega)) (by omega)
  have bp : A*x*p^4 < 10^21 := by
    apply lt_of_le_of_lt _ hn
    rw [show A*x*p^4=A*x*p*p*p*p by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ pq.le) (by omega)) (by omega)
  have xu : x < 565 := by
    by_contra! ge
    exact (by decide : ¬17502075*565^5 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul al (Nat.pow_le_pow_left ge _)) bx)
  have pu : p < 956 := by
    by_contra! ge
    exact (by decide : ¬17502075*69*956^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul al xl) (Nat.pow_le_pow_left ge _)) bp)
  have memx : x ∈ candidates 82 := List.mem_map.mpr
    ⟨(x-73)/6,List.mem_range.mpr (by omega),by change 73+6*((x-73)/6) = x; omega⟩
  have memp : p ∈ candidates 148 := List.mem_map.mpr
    ⟨(p-73)/6,List.mem_range.mpr (by omega),by change 73+6*((p-73)/6) = p; omega⟩
  have c := List.all_eq_true.mp check x memx
  simp only [Bool.or_eq_true,decide_eq_true_eq] at c
  have ha : 0 < A := by omega
  have hx : 0 < x := by omega
  have hp : 0 < p := by omega
  rcases c with (cc|cc)|cc
  · exact bx.not_ge cc
  · exact four_early (Nat.mul_pos ha hx) (Nat.mul_pos bl (Nat.succ_pos x))
      op oq or' os hn eq cc
  have d := List.all_eq_true.mp cc p memp
  simp only [Bool.or_eq_true,decide_eq_true_eq] at d
  rcases d with (h|h)|h
  · exact xp.not_ge h
  · exact bp.not_ge h
  have hh : B*(x+1)*(p+1)*2*2*2 ∣ B*(x+1)*(p+1)*(q+1)*(r+1)*(s+1) := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _) (twice oq)) (twice or')) (twice os)
  rw [eq,show B*(x+1)*(p+1)*2*2*2=2*(4*(B*(x+1)*(p+1))) by ring,
    show 2*(A*x*p*q*r*s)+2=2*(A*x*p*(q*r*s)+1) by ring] at hh
  have hd := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hh
  rw [show A*x*p*q*r*s=A*x*p*(q*r*s) by ring] at hn
  exact early_sound (by positivity) (by positivity) hn hd h

private lemma classify_residues {A B f i j k l u v w y z : ℕ}
    (pair : Pairs A B) (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (deg : f+i+j+k+l ≤ 6) (dg : 32361336675 ≤ A → f+i+j+k+l ≤ 5)
    (me : (B*u*v*w*y*z)%3 = 2) (mu : u%3=if f=1 then 2 else 1)
    (mv : v%3=if i=1 then 2 else 1) (mw : w%3=if j=1 then 2 else 1)
    (my : y%3=if k=1 then 2 else 1) (mz : z%3=if l=1 then 2 else 1) :
    B%3=1 ∧ f=1 ∧ i=1 ∧ j=1 ∧ k=1 ∧ l=1 := by
  have bm : B%3=1 ∨ (B%3=2 ∧ 32361336675 ≤ A) := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  rw [Nat.mul_mod _ z,Nat.mul_mod _ y,Nat.mul_mod _ w,Nat.mul_mod _ v,
    Nat.mul_mod _ u,mu,mv,mw,my,mz] at me
  rcases bm with m|⟨m,al⟩
  · rw [m] at me
    refine ⟨m,?_⟩
    split_ifs at me <;> omega
  · have h := dg al
    rw [m,show f=1 by omega,show i=1 by omega,show j=1 by omega,
      show k=1 by omega,show l=1 by omega] at me
    simp at me

private lemma no_factor {a : ℕ} (ha : a.Prime) (hl : 39 ≤ a) : ¬11 ∣ a := by
  intro h
  exact (by omega : 11 ≠ a) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) ha).mp h)

private lemma exclude_powers {A B x p q r s f i j k l t : ℕ} (pair : Pairs A B)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 69 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (deg : f+i+j+k+l ≤ 6) (dg : 32361336675 ≤ A → f+i+j+k+l ≤ 5)
    (gaps : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (hn : A*x^f*p^i*q^j*r^k*s^l < 10^21)
    (eq : B*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)*sigma 1 (s^l) =
      2*(A*x^f*p^i*q^j*r^k*s^l)+t) : False := by
  obtain ⟨al,bl,da,na,db⟩ : 17502075 ≤ A ∧ 0 < B ∧ 3 ∣ A ∧ ¬11 ∣ A ∧ 22 ∣ B := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have ds := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db (sigma 1 (x^f))) (sigma 1 (p^i)))
    (sigma 1 (q^j))) (sigma 1 (r^k))) (sigma 1 (s^l))
  have dn := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da (x^f)) (p^i)) (q^j)) (r^k)) (s^l)
  have tt : t = 2 := by
    by_contra ne
    have pr : Nat.Prime 11 := by decide
    have n11 : 11 ∣ 2*(A*x^f*p^i*q^j*r^k*s^l) := by omega
    simp only [pr.dvd_mul] at n11
    rcases n11 with a|(((((a|a)|a)|a)|a)|a)
    · exact (by decide : ¬11 ∣ 2) a
    · exact na a
    · exact no_factor hx (by omega) (pr.dvd_of_dvd_pow a)
    · exact no_factor hp (by omega) (pr.dvd_of_dvd_pow a)
    · exact no_factor hq (by omega) (pr.dvd_of_dvd_pow a)
    · exact no_factor hr (by omega) (pr.dvd_of_dvd_pow a)
    · exact no_factor hs (by omega) (pr.dvd_of_dvd_pow a)
  have me : (B*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)*sigma 1 (s^l))%3=2 := by omega
  have bad : ¬3 ∣ B*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)*sigma 1 (s^l) := by omega
  have bx : ¬3 ∣ sigma 1 (x^f) := fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _)
  have bp : ¬3 ∣ sigma 1 (p^i) := fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _)
  have mx := power_res hx (by omega) ox bx ⟨hf,by omega⟩
  have mp := power_res hp (by omega) op bp ⟨hi,by omega⟩
  have mq := power_res hq (by omega) oq (show ¬3 ∣ sigma 1 (q^j) from fun h => bad
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)) ⟨hj,by omega⟩
  have mr := power_res hr (by omega) or' (show ¬3 ∣ sigma 1 (r^k) from fun h => bad
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)) ⟨hk,by omega⟩
  have ms := power_res hs (by omega) os (show ¬3 ∣ sigma 1 (s^l) from fun h => bad
    (dvd_mul_of_dvd_right h _)) ⟨hl,by omega⟩
  obtain ⟨bm,rfl,rfl,rfl,rfl,rfl⟩ := classify_residues pair hf hi hj hk hl deg dg me mx mp mq mr ms
  simp only [pow_one,sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_prime hr,sigma_prime hs,tt] at bx bp eq hn
  exact screen_sound (checked pair bm) al bl xl xp pq qr rs
    (residue_one hx (by omega) ox bx) (residue_one hp (by omega) op bp) op oq or' os hn eq

private lemma exclude {b c d x p q r s f i j k l : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 69 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hn : core b c d * x^f * p^i * q^j * r^k * s^l < 10^21)
    (hw : (core b c d * x^f * p^i * q^j * r^k * s^l).Weird)
    (hdef : ∀ u ∈ (core b c d * x^f * p^i * q^j * r^k * s^l).properDivisors, u.Deficient) : False := by
  have cx := prefix_coprime hx (by omega) b c d
  have cp := (prefix_coprime hp (by omega) b c d).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := ((prefix_coprime hq (by omega) b c d).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((prefix_coprime hr (by omega) b c d).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  have cs := ((((prefix_coprime hs (by omega) b c d).mul_right
    (((Nat.coprime_primes hs hx).mpr (by omega)).pow_right f)).mul_right
    (((Nat.coprime_primes hs hp).mpr (by omega)).pow_right i)).mul_right
    (((Nat.coprime_primes hs hq).mpr (by omega)).pow_right j)).mul_right
    (((Nat.coprime_primes hs hr).mpr rs.ne').pow_right k)
  let m := core b c d * x^f * p^i * q^j * r^k
  have lx := xl.trans (Nat.le_self_pow hf.ne' x)
  have lp := (xl.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
  have lq := ((xl.trans xp.le).trans pq.le).trans (Nat.le_self_pow hj.ne' q)
  have lr := (((xl.trans xp.le).trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' r)
  have ls := (show 69 ≤ s by omega).trans (Nat.le_self_pow hl.ne' s)
  have lm : 17502075 ≤ core b c d := lower hb hc hd
  have mx := Nat.mul_le_mul lm lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have mr := Nat.mul_le_mul mq lr
  have qu : q < 20000 := by
    by_contra! ge
    have qq := ge.trans (Nat.le_self_pow hj.ne' q)
    have rr := (ge.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    have ss := (ge.trans (qr.trans rs).le).trans (Nat.le_self_pow hl.ne' s)
    exact (by decide : ¬17502075*69*69*20000*20000*20000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) ss) hn)
  have ru : r < 1000000 := by
    by_contra! ge
    have rr := ge.trans (Nat.le_self_pow hk.ne' r)
    have ss := (ge.trans rs.le).trans (Nat.le_self_pow hl.ne' s)
    exact (by decide : ¬17502075*69*69*69*1000000*1000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mq rr) ss) hn)
  have su : s < 1000000000 := by
    by_contra! ge
    exact (by decide : ¬17502075*69*69*69*69*1000000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul mr (ge.trans (Nat.le_self_pow hl.ne' _))) hn)
  have gx := (prefix_good hb hc d).mul hx cx (by omega) f
  have gp := gx.mul hp cp (by omega) i
  have gq := gp.mul hq cq (by omega) j
  have gr := gq.mul hr cr (by omega) k
  have gs : Good (m*s^l) := gr.mul hs cs (by omega) l
  have ab : m*s^l < ∑ u ∈ (m*s^l).properDivisors, u := hw.1
  obtain ⟨t, ht, he⟩ : ∃ t, 0 < t ∧ sigma 1 (m*s^l) = 2*(m*s^l)+t := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m*s^l).properDivisors, u) - m*s^l, by omega, by omega⟩
  have eq := he
  rw [isMultiplicative_sigma.map_mul_of_coprime (cs.symm.pow_right l)] at eq
  have mp' : 0 < m := lt_of_lt_of_le (by decide) mr
  have ms := deficient_bound hdef (dvd_mul_right m (s^l))
    (lt_mul_of_one_lt_right mp' (hs.one_lt.trans_le (Nat.le_self_pow hl.ne' s)))
  have hu : 3*t ≤ m*s^l := by
    have upper := Nat.mul_le_mul ms.le (upper_one hs 68 (by omega) l)
    change sigma 1 m * (68 * sigma 1 (s^l)) ≤ 2 * m * (69 * s^l) at upper
    change sigma 1 m * sigma 1 (s^l) = 2*(m*s^l)+t at eq
    linarith only [eq,upper,Nat.zero_le (m*s^l)]
  have gaps : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22 := by
    by_contra! exc
    have hrep : Represents (m*s^l) t := by
      by_cases ge : 37 ≤ t
      · obtain ⟨_,hi',cover,hhi⟩ := gs
        exact cover t ge (by omega)
      by_cases sm : t = 36
      · have h₀ : Represents 243 36 := by
          refine ⟨{9,27},by decide,?_⟩
          decide
        rw [sm]
        exact h₀.lift (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _) _) _) _)
      exact small gs.1 (by omega) (by omega)
    obtain ⟨z,dz,st⟩ := hrep
    apply represented_excess hw he _ st
    intro u h
    have ul : u ≤ t := by
      rw [← st]
      exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
    exact Nat.mem_properDivisors.mpr ⟨dz u h, lt_of_le_of_lt ul (by omega : t < m*s^l)⟩
  unfold m at eq
  rw [isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k),
    isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)] at eq
  have bad : ¬3 ∣ sigma 1 (core b c d) := by
    intro dv
    have a : 3 ∣ core b c d := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide : 3 ∣ 243) _) _) _
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left a (x^f)) (p^i)) (q^j)) (r^k)) (s^l)
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv (sigma 1 (x^f))) (sigma 1 (p^i)))
        (sigma 1 (q^j))) (sigma 1 (r^k))) (sigma 1 (s^l))
    omega
  have hdiv : core 2 1 1 ∣ core b c d := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 243) (pow_dvd_pow 5 hb))
      (pow_dvd_pow 43 hc)) (pow_dvd_pow 67 hd)
  have dv : core 2 1 1*x*p*q*r ∣ m := Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul hdiv (dvd_pow_self _ hf.ne')) (dvd_pow_self _ hi.ne'))
      (dvd_pow_self _ hj.ne')) (dvd_pow_self _ hk.ne')
  have hd' := deficient_bound hdef (dvd_mul_of_dvd_left dv (s^l))
    (lt_of_le_of_lt (Nat.le_of_dvd mp' dv)
      (lt_mul_of_one_lt_right mp' (hs.one_lt.trans_le (Nat.le_self_pow hl.ne' s))))
  have hm := four_primes hx hp hq hr xl xp pq qr hd'
  obtain ⟨smallA,deg,dg⟩ := higher xl xp pq qr rs hf hi hj hk hl
    (show 17502075 ≤ core b c d from lower hb hc hd) hm hn
  exact exclude_powers (prefix_cases hb hc hd smallA bad) hx hp hq hr hs
    ox op oq or' os xl xp pq qr rs hf hi hj hk hl deg dg gaps hn eq

end FivePrimes

open FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro xs ys h _
  obtain ⟨slot,hy,hl⟩ := h
  rcases ys with _ | ⟨⟨x,f⟩,ys⟩
  · simp at hl
  rcases ys with _ | ⟨⟨p,i⟩,ys⟩
  · simp at hl
  have hlen : ys.length = 3 := by simpa using hl
  obtain ⟨⟨q,j⟩,⟨r,k⟩,⟨s,l⟩,rfl⟩ := List.length_eq_three.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨xl,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,rs,sl,hs,os,hl',hnil⟩ := hy
  obtain ⟨⟨a,u⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨v,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨w,c⟩,xs,hc,s₃,rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain ⟨⟨y,d⟩,xs,hd,s₄,rfl⟩ := List.forall₂_cons_left_iff.mp s₃
  obtain rfl := List.forall₂_nil_left_iff.mp s₄
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = v := hb.2.1
  obtain rfl : 43 = w := hc.2.1
  obtain rfl : 67 = y := hd.2.1
  obtain rfl : 5 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = core b c d * x^f * p^i * q^j * r^k * s^l := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hb.2.2.1 hc.2.2.1 hd.2.2.1 hf hi hj hk hl' hx hp hq hr hs ox op oq or' os xl
    (by omega) (by omega) (by omega) (by omega) hn hw hdef
