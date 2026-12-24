import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Credit: @para1lel

/-
The divisors of 45·29·37 give a long interval of subset sums, with just one
multiple of 3 missing below it. Lift the interval first through powers of
29 and 37, then through the five larger primes. Since σ(5) = 6, the only
possible excess is 36. This forces all seven other variable exponents to
be at least two, which contradicts the size bound.
-/

namespace FivePrimes

open Finset ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 119 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 304) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [1,3,5], [1,9], [], [3,9], [1,3,9], [5,9], [1,5,9],
    [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [], [3,5,15], [1,3,5,15], [1,9,15], [],
    [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15], [], [3,5,9,15], [1,3,5,9,15], [5,29], [1,5,29], [],
    [3,5,29], [1,3,5,29], [1,9,29], [3,37], [3,9,29], [1,3,9,29], [5,9,29], [1,5,9,29], [1,15,29],
    [3,5,9,29], [1,3,5,9,29], [1,3,15,29], [5,15,29], [1,5,15,29], [5,9,37], [3,5,15,29],
    [1,3,5,15,29], [1,9,15,29], [1,3,5,9,37], [3,9,15,29], [1,3,9,15,29], [5,9,15,29], [1,5,9,15,29],
    [3,5,15,37], [3,5,9,15,29], [1,3,5,9,15,29], [1,3,5,9,45], [3,9,15,37], [1,3,9,15,37], [5,9,15,37],
    [1,5,9,15,37], [3,5,15,45], [3,5,9,15,37], [1,3,5,9,15,37], [5,29,37], [1,5,29,37], [1,3,9,15,45],
    [3,5,29,37], [1,3,5,29,37], [1,9,29,37], [3,5,9,15,45], [3,9,29,37], [1,3,9,29,37], [5,9,29,37],
    [1,5,9,29,37], [1,15,29,37], [3,5,9,29,37], [1,3,5,9,29,37], [1,3,15,29,37], [5,15,29,37],
    [1,5,15,29,37], [5,9,29,45], [3,5,15,29,37], [1,3,5,15,29,37], [1,9,15,29,37], [1,3,5,9,29,45],
    [3,9,15,29,37], [1,3,9,15,29,37], [5,9,15,29,37], [1,5,9,15,29,37], [3,5,15,29,45],
    [3,5,9,15,29,37], [1,3,5,9,15,29,37], [1,3,5,9,37,45], [3,9,15,29,45], [1,3,9,15,29,45],
    [5,9,15,29,45], [1,5,9,15,29,45], [3,5,15,37,45], [3,5,9,15,29,45], [1,3,5,9,15,29,45],
    [1,5,15,87], [3,9,15,37,45], [1,3,9,15,37,45], [5,9,15,37,45], [1,5,9,15,37,45], [],
    [3,5,9,15,37,45], [1,3,5,9,15,37,45], [5,29,37,45], [1,5,29,37,45], [], [3,5,29,37,45],
    [1,3,5,29,37,45], [1,9,29,37,45], [1,5,29,87], [3,9,29,37,45], [1,3,9,29,37,45], [5,9,29,37,45],
    [1,5,9,29,37,45], [1,15,29,37,45], [3,5,9,29,37,45], [1,3,5,9,29,37,45], [1,3,15,29,37,45],
    [5,15,29,37,45], [1,5,15,29,37,45], [3,5,9,29,87], [3,5,15,29,37,45], [1,3,5,15,29,37,45],
    [1,9,15,29,37,45], [1,5,15,29,87], [3,9,15,29,37,45], [1,3,9,15,29,37,45], [5,9,15,29,37,45],
    [1,5,9,15,29,37,45], [1,3,5,9,37,87], [3,5,9,15,29,37,45], [1,3,5,9,15,29,37,45], [5,9,15,29,87],
    [1,5,9,15,29,87], [3,5,15,37,87], [3,5,9,15,29,87], [1,3,5,9,15,29,87], [1,3,5,9,45,87],
    [3,9,15,37,87], [1,3,9,15,37,87], [5,9,15,37,87], [1,5,9,15,37,87], [3,5,15,45,87],
    [3,5,9,15,37,87], [1,3,5,9,15,37,87], [5,29,37,87], [1,5,29,37,87], [1,3,9,15,45,87],
    [3,5,29,37,87], [1,3,5,29,37,87], [1,9,29,37,87], [3,5,9,15,45,87], [3,9,29,37,87],
    [1,3,9,29,37,87], [5,9,29,37,87], [1,5,9,29,37,87], [1,15,29,37,87], [3,5,9,29,37,87],
    [1,3,5,9,29,37,87], [1,3,15,29,37,87], [5,15,29,37,87], [1,5,15,29,37,87], [5,9,29,45,87],
    [3,5,15,29,37,87], [1,3,5,15,29,37,87], [1,9,15,29,37,87], [1,3,5,9,29,45,87], [3,9,15,29,37,87],
    [1,3,9,15,29,37,87], [5,9,15,29,37,87], [1,5,9,15,29,37,87], [3,5,15,29,45,87],
    [3,5,9,15,29,37,87], [1,3,5,9,15,29,37,87], [1,3,5,9,37,45,87], [3,9,15,29,45,87],
    [1,3,9,15,29,45,87], [5,9,15,29,45,87], [1,5,9,15,29,45,87], [3,5,15,37,45,87],
    [3,5,9,15,29,45,87], [1,3,5,9,15,29,45,87], [1,3,5,9,29,37,111], [3,9,15,37,45,87],
    [1,3,9,15,37,45,87], [5,9,15,37,45,87], [1,5,9,15,37,45,87], [3,5,15,29,37,111],
    [3,5,9,15,37,45,87], [1,3,5,9,15,37,45,87], [5,29,37,45,87], [1,5,29,37,45,87],
    [1,3,9,15,29,37,111], [3,5,29,37,45,87], [1,3,5,29,37,45,87], [1,9,29,37,45,87],
    [3,5,9,15,29,37,111], [3,9,29,37,45,87], [1,3,9,29,37,45,87], [5,9,29,37,45,87],
    [1,5,9,29,37,45,87], [1,15,29,37,45,87], [3,5,9,29,37,45,87], [1,3,5,9,29,37,45,87],
    [1,3,15,29,37,45,87], [5,15,29,37,45,87], [1,5,15,29,37,45,87], [3,9,15,37,45,111],
    [3,5,15,29,37,45,87], [1,3,5,15,29,37,45,87], [1,9,15,29,37,45,87], [1,3,9,29,37,145],
    [3,9,15,29,37,45,87], [1,3,9,15,29,37,45,87], [5,9,15,29,37,45,87], [1,5,9,15,29,37,45,87],
    [1,3,5,9,29,37,145], [3,5,9,15,29,37,45,87], [1,3,5,9,15,29,37,45,87], [1,9,29,37,45,111],
    [1,5,29,87,111], [3,9,29,37,45,111], [1,3,9,29,37,45,111], [5,9,29,37,45,111],
    [1,5,9,29,37,45,111], [1,15,29,37,45,111], [3,5,9,29,37,45,111], [1,3,5,9,29,37,45,111],
    [1,3,15,29,37,45,111], [5,15,29,37,45,111], [1,5,15,29,37,45,111], [3,5,9,29,87,111],
    [3,5,15,29,37,45,111], [1,3,5,15,29,37,45,111], [1,9,15,29,37,45,111], [1,5,15,29,87,111],
    [3,9,15,29,37,45,111], [1,3,9,15,29,37,45,111], [5,9,15,29,37,45,111], [1,5,9,15,29,37,45,111],
    [1,3,5,9,37,87,111], [3,5,9,15,29,37,45,111], [1,3,5,9,15,29,37,45,111], [5,9,15,29,87,111],
    [1,5,9,15,29,87,111], [3,5,15,37,87,111], [3,5,9,15,29,87,111], [1,3,5,9,15,29,87,111],
    [1,3,5,9,45,87,111], [3,9,15,37,87,111], [1,3,9,15,37,87,111], [5,9,15,37,87,111],
    [1,5,9,15,37,87,111], [3,5,15,45,87,111], [3,5,9,15,37,87,111], [1,3,5,9,15,37,87,111],
    [5,29,37,87,111], [1,5,29,37,87,111], [1,3,9,15,45,87,111], [3,5,29,37,87,111],
    [1,3,5,29,37,87,111], [1,9,29,37,87,111], [3,5,9,15,45,87,111], [3,9,29,37,87,111],
    [1,3,9,29,37,87,111], [5,9,29,37,87,111], [1,5,9,29,37,87,111], [1,15,29,37,87,111],
    [3,5,9,29,37,87,111], [1,3,5,9,29,37,87,111], [1,3,15,29,37,87,111], [5,15,29,37,87,111],
    [1,5,15,29,37,87,111], [5,9,29,45,87,111], [3,5,15,29,37,87,111], [1,3,5,15,29,37,87,111],
    [1,9,15,29,37,87,111], [1,3,5,9,29,45,87,111], [3,9,15,29,37,87,111], [1,3,9,15,29,37,87,111],
    [5,9,15,29,37,87,111], [1,5,9,15,29,37,87,111], [3,5,15,29,45,87,111], [3,5,9,15,29,37,87,111],
    [1,3,5,9,15,29,37,87,111], [1,3,5,9,37,45,87,111], [3,9,15,29,45,87,111], [1,3,9,15,29,45,87,111],
    [5,9,15,29,45,87,111], [1,5,9,15,29,45,87,111], [3,5,15,37,45,87,111]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 303) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 ∧ t ≠ 26 ∧ t ≠ 31 ∧ t ≠ 36 ∧ t ≠ 113 ∧ t ≠ 118) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 48285 ∧ d ≤ 145) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 304, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 11 ∧ i.val ≠ 22 ∧ i.val ≠ 26 ∧ i.val ≠ 31 ∧ i.val ≠ 36 ∧ i.val ≠ 113 ∧ i.val ≠ 118) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 48285 ∧ d ≤ 145) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 304 := ⟨t, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i hg
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]

private lemma extend {m cap hi : ℕ} (h : Limited m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 118 ≤ hi) : Limited m a (hi + a) := by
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
  ∀ t : ℕ, 119 ≤ t → t ≤ hi → Represents m t

private lemma base_cover : Covers 48285 16095 := by
  have h : Limited 48285 145 303 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 185 (by decide)
  have h := extend h 261 (by decide)
  have h := extend h 333 (by decide)
  have h := extend h 435 (by decide)
  have h := extend h 555 (by decide)
  have h := extend h 1073 (by decide)
  have h := extend h 1305 (by decide)
  have h := extend h 1665 (by decide)
  have h := extend h 3219 (by decide)
  have h := extend h 5365 (by decide)
  have h := extend h 9657 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 48285 ∣ m) (ht : t ≤ 303) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 ∧ t ≠ 26 ∧ t ≠ 31 ∧ t ≠ 36 ∧ t ≠ 113 ∧ t ≠ 118) :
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

private lemma digits29 : Digits 29 1665 := by
  let f : Fin 29 → List ℕ := fun i =>
    [[], [1], [3,5,15,37], [3], [1,3], [5], [1,5], [1,3,9,15,37], [3,5], [1,3,5], [1,9], [3,37], [3,9],
    [1,3,9], [5,9], [1,5,9], [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [5,9,37],
    [3,5,15], [1,3,5,15], [1,9,15], [1,3,5,9,37], [3,9,15], [1,3,9,15]][i.val]!
  have h : ∀ i : Fin 29, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 1665) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 29 = i.val := by decide +kernel
  intro t
  let i : Fin 29 := ⟨t % 29, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits37 : Digits 37 1305 := by
  let f : Fin 37 → List ℕ := fun i =>
    [[], [1], [1,9,29], [3], [1,3], [5], [1,5], [1,5,9,29], [3,5], [1,3,5], [1,9], [1,3,15,29], [3,9],
    [1,3,9], [5,9], [1,5,9], [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [1,5,9,15,29],
    [3,5,15], [1,3,5,15], [1,9,15], [1,3,5,9,45], [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15],
    [3,5,15,45], [3,5,9,15], [1,3,5,9,15], [5,29], [1,5,29], [1,3,9,15,45]][i.val]!
  have h : ∀ i : Fin 37, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 1305) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 37 = i.val := by decide +kernel
  intro t
  let i : Fin 37 := ⟨t % 37, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 119*p + 73 ≤ hi) (e : ℕ) :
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
    have low : 119 ≤ u := Nat.le_of_mul_le_mul_left (by rw [mul_comm p 119]; omega) hp
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    rw [← ht]
    exact combine hp (dvd_mul_of_dvd_left hv _) hvp ds (ih u low high)

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 48285 ∣ m)
    (hp : 0 < p) (hm' : ¬ p ∣ m) (hl : 2*p + 119 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    let u := (t-119)/p
    let d := (t-119)%p + 119
    have hd : d < p+119 := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
    have ld : 119 ≤ d := by unfold d; omega
    have ht : d + p*u = t := by
      unfold d u
      have := Nat.mod_add_div (t-119) p
      omega
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 7 ∧ w ≠ 11 ∧ w ≠ 22 ∧ w ≠ 26 ∧ w ≠ 31 ∧ w ≠ 36 ∧ w ≠ 113 ∧ w ≠ 118) :
        Represents (m*p^e) w := by
      by_cases low : 119 ≤ w
      · exact ih w low (hw.trans high)
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 7 ∧ u ≠ 11 ∧ u ≠ 22 ∧ u ≠ 26 ∧ u ≠ 31 ∧ u ≠ 36 ∧ u ≠ 113 ∧ u ≠ 118
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · have he : d+p+p*(u-1) = t := by
        rw [Nat.mul_sub, mul_one]
        have : p ≤ p*u := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d+p) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by omega))

private def Good (m : ℕ) := 48285 ∣ m ∧ ∃ hi, Covers m hi ∧ 3 * hi = m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 3*(2*p + 119) ≤ m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he]

private def core (c d : ℕ) := 45 * 29^c * 37^d

private lemma prefix_good {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) : Good (core c d) := by
  have h₁ := scale_initial base_cover (by decide : 0 < 29) digits29 (by decide) (by decide)
    (by decide) (c-1)
  have h₂ := scale_initial h₁ (by decide : 0 < 37) digits37
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 119*37+73 ≤ 16095) (Nat.le_mul_of_pos_right _ (by positivity))) (d-1)
  have hm : 48285 * 29^(c-1) * 37^(d-1) = core c d := by
    have h₂₉ : 29^c = 29^1*29^(c-1) := by rw [← pow_add, Nat.add_sub_of_le hc]
    have h₃₇ : 37^d = 37^1*37^(d-1) := by rw [← pow_add, Nat.add_sub_of_le hd]
    rw [core,h₂₉,h₃₇]; ring
  rw [hm] at h₂
  have div : 48285 ∣ core c d := by
    rw [← hm]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact ⟨div,_,h₂,by rw [← hm]; ring⟩

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 37 < p) (c d : ℕ) :
    p.Coprime (core c d) := by
  have h (a : ℕ) (ha : 0 < a) (ha' : a ≤ 37) : p.Coprime a :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha (by omega))
  have h45 : p.Coprime 45 := (h 9 (by decide) (by decide)).mul_right (h 5 (by decide) (by decide))
  exact (h45.mul_right ((h 29 (by decide) (by decide)).pow_right c)).mul_right
    ((h 37 (by decide) (by decide)).pow_right d)

private lemma sigma_core (c d : ℕ) : sigma 1 (core c d) = 78 * sigma 1 (29^c) * sigma 1 (37^d) := by
  have cp : (45 * 29^c).Coprime (37^d) := ((by decide : Nat.Coprime 45 37).mul_left
    ((by decide : Nat.Coprime 29 37).pow_left c)).pow_right d
  have sq : sigma 1 9 = 13 :=
    (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 3)).trans (by decide)
  have sm : sigma 1 45 = 78 := by
    rw [show (45 : ℕ) = 9*5 by decide, isMultiplicative_sigma.map_mul_of_coprime
      (by decide : Nat.Coprime 9 5), sq, sigma_prime (by decide : Nat.Prime 5)]
    decide
  unfold core
  rw [isMultiplicative_sigma.map_mul_of_coprime cp,
    isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 45 29).pow_right c),sm]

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

private lemma force_two {p e : ℕ} (hp : p.Prime) (op : Odd p) (he : 0 < e)
    (ho : Odd (sigma 1 (p^e))) : 2 ≤ e := by
  by_contra! lt
  rw [show e = 1 by omega, pow_one, sigma_prime hp, Nat.odd_iff] at ho
  rw [Nat.odd_iff] at op
  omega

private lemma odd_remaining {n v t : ℕ} (on' : Odd n) (dn : 3 ∣ n)
    (eq : 78 * v = 2*n+t) (gaps : t=2 ∨ t=7 ∨ t=11 ∨ t=22 ∨ t=26 ∨ t=31 ∨
      t=36 ∨ t=113 ∨ t=118) : Odd v := by
  rw [Nat.odd_iff] at on' ⊢
  omega

private lemma exclude {c d x p q r s f i j k l : ℕ}
    (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 39 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hn : core c d * x^f * p^i * q^j * r^k * s^l < 10^21)
    (hw : (core c d * x^f * p^i * q^j * r^k * s^l).Weird)
    (hdef : ∀ u ∈ (core c d * x^f * p^i * q^j * r^k * s^l).properDivisors, u.Deficient) : False := by
  have cx := prefix_coprime hx (by omega) c d
  have cp := (prefix_coprime hp (by omega) c d).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := ((prefix_coprime hq (by omega) c d).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((prefix_coprime hr (by omega) c d).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  have cs := ((((prefix_coprime hs (by omega) c d).mul_right
    (((Nat.coprime_primes hs hx).mpr (by omega)).pow_right f)).mul_right
    (((Nat.coprime_primes hs hp).mpr (by omega)).pow_right i)).mul_right
    (((Nat.coprime_primes hs hq).mpr (by omega)).pow_right j)).mul_right
    (((Nat.coprime_primes hs hr).mpr rs.ne').pow_right k)
  let m := core c d * x^f * p^i * q^j * r^k
  have lx := xl.trans (Nat.le_self_pow hf.ne' x)
  have lp := (xl.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
  have lq := ((xl.trans xp.le).trans pq.le).trans (Nat.le_self_pow hj.ne' q)
  have lr := (((xl.trans xp.le).trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' r)
  have ls := (show 39 ≤ s by omega).trans (Nat.le_self_pow hl.ne' s)
  have lm : 48285 ≤ core c d := Nat.le_of_dvd (by unfold core; positivity) (prefix_good hc hd).1
  have mx := Nat.mul_le_mul lm lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have mr := Nat.mul_le_mul mq lr
  have qu : q < 30000 := by
    by_contra! ge
    have qq := ge.trans (Nat.le_self_pow hj.ne' q)
    have rr := (ge.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    have ss := (ge.trans (qr.trans rs).le).trans (Nat.le_self_pow hl.ne' s)
    exact (by decide : ¬48285*39*39*30000*30000*30000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) ss) hn)
  have ru : r < 1000000 := by
    by_contra! ge
    have rr := ge.trans (Nat.le_self_pow hk.ne' r)
    have ss := (ge.trans rs.le).trans (Nat.le_self_pow hl.ne' s)
    exact (by decide : ¬48285*39*39*39*1000000*1000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mq rr) ss) hn)
  have su : s < 10000000000 := by
    by_contra! ge
    exact (by decide : ¬48285*39*39*39*39*10000000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul mr (ge.trans (Nat.le_self_pow hl.ne' _))) hn)
  have xu : x < 2500 := by
    by_contra! ge
    have xx := ge.trans (Nat.le_self_pow hf.ne' x)
    have pp := (ge.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
    have qq := (ge.trans (xp.trans pq).le).trans (Nat.le_self_pow hj.ne' q)
    have rr := (ge.trans ((xp.trans pq).trans qr).le).trans (Nat.le_self_pow hk.ne' r)
    have ss := (ge.trans (((xp.trans pq).trans qr).trans rs).le).trans (Nat.le_self_pow hl.ne' s)
    exact (by decide : ¬48285*2500*2500*2500*2500*2500 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul lm xx) pp) qq) rr) ss) hn)
  have gx := (prefix_good hc hd).mul hx cx (by omega) f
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
    have upper := Nat.mul_le_mul ms.le (upper_one hs 38 (by omega) l)
    change sigma 1 m * (38 * sigma 1 (s^l)) ≤ 2 * m * (39 * s^l) at upper
    change sigma 1 m * sigma 1 (s^l) = 2*(m*s^l)+t at eq
    linarith only [eq,upper,Nat.zero_le (m*s^l)]
  have gaps : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22 ∨ t = 26 ∨ t = 31 ∨ t = 36 ∨ t = 113 ∨ t = 118 := by
    by_contra! exc
    have hrep : Represents (m*s^l) t := by
      by_cases ge : 119 ≤ t
      · obtain ⟨_,hi',cover,hhi⟩ := gs
        exact cover t ge (by omega)
      exact small gs.1 (by omega) exc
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
  rw [sigma_core, mul_assoc 78, mul_assoc 78, mul_assoc 78,
    mul_assoc 78, mul_assoc 78, mul_assoc 78] at eq
  have oddn : Odd (m * s^l) := by
    unfold m core
    simp only [Nat.odd_mul]
    exact ⟨⟨⟨⟨⟨⟨⟨by decide,(by decide : Odd 29).pow⟩,(by decide : Odd 37).pow⟩,
      ox.pow⟩,op.pow⟩,oq.pow⟩,or'.pow⟩,os.pow⟩
  have oddv := odd_remaining oddn (dvd_trans (by decide : 3 ∣ 48285) gs.1) eq gaps
  simp only [Nat.odd_mul] at oddv
  obtain ⟨⟨⟨⟨⟨⟨oc,od⟩,of'⟩,oi⟩,oj⟩,ok⟩,ol⟩ := oddv
  have bound : 45 * 29^2 * 37^2 ≤ core c d := Nat.mul_le_mul
    (Nat.mul_le_mul_left 45 (Nat.pow_le_pow_right (by decide : 0 < 29)
      (force_two (by decide) (by decide) hc oc)))
    (Nat.pow_le_pow_right (by decide : 0 < 37) (force_two (by decide) (by decide) hd od))
  have two {a e : ℕ} (ha : a.Prime) (oa : Odd a) (al : 39 ≤ a) (he' : 0 < e)
      (os' : Odd (sigma 1 (a^e))) : 39^2 ≤ a^e :=
    (Nat.pow_le_pow_left al _).trans (Nat.pow_le_pow_right ha.pos (force_two ha oa he' os'))
  have bound := Nat.mul_le_mul bound (two hx ox xl hf of')
  have bound := Nat.mul_le_mul bound (two hp op (by omega) hi oi)
  have bound := Nat.mul_le_mul bound (two hq oq (by omega) hj oj)
  have bound := Nat.mul_le_mul bound (two hr or' (by omega) hk ok)
  have bound := Nat.mul_le_mul bound (two hs os (by omega) hl ol)
  exact (by decide : ¬45*29^2*37^2*39^2*39^2*39^2*39^2*39^2 < 10^21)
    (lt_of_le_of_lt bound hn)

end FivePrimes

open FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  obtain rfl : 29 = w := hc.2.1
  obtain rfl : 37 = y := hd.2.1
  obtain rfl : 2 = u := ha.2.2.2 rfl
  obtain rfl : 1 = b := hb.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = core c d * x^f * p^i * q^j * r^k * s^l := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hc.2.2.1 hd.2.2.1 hf hi hj hk hl' hx hp hq hr hs ox op oq or' os xl
    (by omega) (by omega) (by omega) (by omega) hn hw hdef
