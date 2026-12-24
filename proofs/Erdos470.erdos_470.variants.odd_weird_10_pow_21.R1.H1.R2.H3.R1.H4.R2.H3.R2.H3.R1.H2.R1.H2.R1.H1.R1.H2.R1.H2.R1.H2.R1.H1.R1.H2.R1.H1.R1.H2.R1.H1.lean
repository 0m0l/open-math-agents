import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Credit: @para1lel

/-
The divisors of 36975 represent the interval [40,29580]. The interval
lifts through all five remaining prime powers. For the final lift,
use deficiency to exclude the few possible first-four products below
31·37·41·53. The only possible excesses are 2,10,14 modulo four.
This forces 17² and 29². The first three free primes are bounded by
geometric abundance, and modular descent excludes every remaining
product of the last two prime powers.
-/

namespace FourPrimes

open Finset ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 40 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 142) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [1,3,5], [], [], [], [], [], [15], [1,15], [17],
    [3,15], [1,3,15], [5,15], [1,5,15], [5,17], [3,5,15], [1,3,5,15], [3,5,17], [1,3,5,17], [], [3,25],
    [1,3,25], [5,25], [1,5,25], [15,17], [1,15,17], [1,3,5,25], [3,15,17], [1,3,15,17], [5,15,17],
    [1,5,15,17], [], [3,5,15,17], [1,3,5,15,17], [17,25], [3,15,25], [1,3,15,25], [5,15,25],
    [1,5,15,25], [5,17,25], [3,5,15,25], [1,3,5,15,25], [3,5,17,25], [1,3,5,17,25], [3,5,15,29],
    [1,3,5,15,29], [3,5,17,29], [1,3,5,17,29], [5,51], [15,17,25], [1,15,17,25], [5,25,29],
    [3,15,17,25], [1,3,15,17,25], [5,15,17,25], [1,5,15,17,25], [3,15,17,29], [3,5,15,17,25],
    [1,3,5,15,17,25], [1,5,15,17,29], [17,51], [3,5,15,17,29], [1,3,5,15,17,29], [17,25,29],
    [3,15,25,29], [1,3,15,25,29], [5,15,25,29], [1,5,15,25,29], [5,17,25,29], [3,5,15,25,29],
    [1,3,5,15,25,29], [3,5,17,25,29], [1,3,5,17,25,29], [5,25,51], [1,5,25,51], [15,17,51],
    [1,15,17,51], [1,3,5,25,51], [15,17,25,29], [1,15,17,25,29], [5,15,17,51], [3,15,17,25,29],
    [1,3,15,17,25,29], [5,15,17,25,29], [1,5,15,17,25,29], [17,25,51], [3,5,15,17,25,29],
    [1,3,5,15,17,25,29], [5,15,25,51], [1,5,15,25,51], [5,17,25,51], [3,5,15,25,51], [1,3,5,15,25,51],
    [3,5,17,25,51], [1,3,5,17,25,51], [3,5,15,29,51], [1,3,5,15,29,51], [3,5,17,29,51],
    [1,3,5,17,29,51], [15,17,75], [15,17,25,51], [1,15,17,25,51], [5,25,29,51], [3,15,17,25,51],
    [1,3,15,17,25,51], [5,15,17,25,51], [1,5,15,17,25,51], [3,15,17,29,51], [3,5,15,17,25,51],
    [1,3,5,15,17,25,51], [1,5,15,17,29,51], [1,3,15,25,75], [3,5,15,17,29,51], [1,3,5,15,17,29,51],
    [17,25,29,51], [3,15,25,29,51], [1,3,15,25,29,51], [5,15,25,29,51], [1,5,15,25,29,51],
    [5,17,25,29,51], [3,5,15,25,29,51], [1,3,5,15,25,29,51], [3,5,17,25,29,51], [1,3,5,17,25,29,51],
    [15,17,25,75], [1,15,17,25,75], [5,25,29,75], [3,15,17,25,75], [1,3,15,17,25,75], [15,17,25,29,51],
    [1,15,17,25,29,51], [3,15,17,29,75], [3,15,17,25,29,51], [1,3,15,17,25,29,51]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 141) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 10 ∧ t ≠ 11 ∧ t ≠ 12 ∧ t ≠ 13 ∧ t ≠ 14 ∧ t ≠ 39 ∧ t ≠ 27) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 36975 ∧ d ≤ 75) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 142, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 10 ∧ i.val ≠ 11 ∧ i.val ≠ 12 ∧ i.val ≠ 13 ∧ i.val ≠ 14 ∧ i.val ≠ 39 ∧ i.val ≠ 27) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 36975 ∧ d ≤ 75) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 142 := ⟨t, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i hg
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]

private lemma extend {m cap hi : ℕ} (h : Limited m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 39 ≤ hi) : Limited m a (hi + a) := by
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
  ∀ t : ℕ, 40 ≤ t → t ≤ hi → Represents m t

private lemma base_cover : Covers 36975 29580 := by
  have h : Limited 36975 75 141 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 85 (by decide)
  have h := extend h 87 (by decide)
  have h := extend h 145 (by decide)
  have h := extend h 255 (by decide)
  have h := extend h 425 (by decide)
  have h := extend h 435 (by decide)
  have h := extend h 493 (by decide)
  have h := extend h 725 (by decide)
  have h := extend h 1275 (by decide)
  have h := extend h 1479 (by decide)
  have h := extend h 2175 (by decide)
  have h := extend h 2465 (by decide)
  have h := extend h 7395 (by decide)
  have h := extend h 12325 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 36975 ∣ m) (ht : t ≤ 141) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 10 ∧ t ≠ 11 ∧ t ≠ 12 ∧ t ≠ 13 ∧ t ≠ 14 ∧ t ≠ 39 ∧ t ≠ 27) :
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

private lemma digits5 : Digits 5 1479 := by
  let f : Fin 5 → List ℕ := fun i =>
    [[], [1], [17], [3], [1,3]][i.val]!
  have h : ∀ i : Fin 5, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 1479) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 5 = i.val := by decide +kernel
  intro t
  let i : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits17 : Digits 17 2175 := by
  let f : Fin 17 → List ℕ := fun i =>
    [[], [1], [1,3,15], [3], [1,3], [5], [1,5], [1,3,5,15], [3,5], [1,3,5], [1,3,15,25], [3,25], [1,3,25],
    [5,25], [1,5,25], [15], [1,15]][i.val]!
  have h : ∀ i : Fin 17, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 2175) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 17 = i.val := by decide +kernel
  intro t
  let i : Fin 17 := ⟨t % 17, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits29 : Digits 29 1275 := by
  let f : Fin 29 → List ℕ := fun i =>
    [[], [1], [1,5,25], [3], [1,3], [5], [1,5], [1,3,15,17], [3,5], [1,3,5], [17,51], [3,5,15,17],
    [1,3,5,15,17], [17,25], [3,15,25], [15], [1,15], [17], [3,15], [1,3,15], [5,15], [1,5,15], [5,17],
    [3,5,15], [1,3,5,15], [3,5,17], [1,3,5,17], [5,51], [3,25]][i.val]!
  have h : ∀ i : Fin 29, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 1275) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 29 = i.val := by decide +kernel
  intro t
  let i : Fin 29 := ⟨t % 29, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 40*p + 73 ≤ hi) (e : ℕ) :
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
    have low : 40 ≤ u := Nat.le_of_mul_le_mul_left (by rw [mul_comm p 40]; omega) hp
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    rw [← ht]
    exact combine hp (dvd_mul_of_dvd_left hv _) hvp ds (ih u low high)

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 36975 ∣ m)
    (hp : 0 < p) (hm' : ¬ p ∣ m) (hl : 6*p + 40 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    let u := (t-40)/p
    let d := (t-40)%p + 40
    have hd : d < p+40 := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
    have ld : 40 ≤ d := by unfold d; omega
    have ht : d + p*u = t := by
      unfold d u
      have := Nat.mod_add_div (t-40) p
      omega
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 7 ∧ w ≠ 10 ∧ w ≠ 11 ∧ w ≠ 12 ∧ w ≠ 13 ∧ w ≠ 14 ∧ w ≠ 39 ∧ w ≠ 27) :
        Represents (m*p^e) w := by
      by_cases low : 40 ≤ w
      · exact ih w low (hw.trans high)
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 7 ∧ u ≠ 10 ∧ u ≠ 11 ∧ u ≠ 12 ∧ u ≠ 13 ∧ u ≠ 14 ∧ u ≠ 39 ∧ u ≠ 27
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · let a := if u ≤ 7 ∨ u = 39 ∨ u = 27 then 1 else u-9
      have ha : a ≤ 5 ∧ a ≤ u := by unfold a; split <;> omega
      have he : d + p*a + p*(u-a) = t := by
        rw [add_assoc, ← mul_add, Nat.add_sub_of_le ha.2]
        exact ht
      have hpa : p*a ≤ p*5 := Nat.mul_le_mul_left _ ha.1
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d+p*a) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by unfold a; split <;> omega))

private def Good (m : ℕ) := 36975 ∣ m ∧ ∃ hi, Covers m hi ∧ 5 * hi = 4 * m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 5*(6*p + 40) ≤ 4*m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he, mul_assoc]

private def core (b c d : ℕ) := 3*5^b*17^c*29^d

private lemma prefix_good {b c d : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    Good (core b c d) := by
  have h₁ := scale_initial base_cover (by decide : 0 < 5) digits5 (by decide) (by decide)
    (by decide) (b-2)
  have h₂ := scale_initial h₁ (by decide : 0 < 17) digits17 (dvd_mul_of_dvd_left (by decide) _)
    (by decide) (le_trans (by decide : 40*17+73 ≤ 29580) (Nat.le_mul_of_pos_right _ (by positivity))) (c-1)
  have h₃ := scale_initial h₂ (by decide : 0 < 29) digits29
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) (by decide)
    (le_trans (by decide : 40*29+73 ≤ 29580) (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
      (Nat.le_mul_of_pos_right _ (by positivity)))) (d-1)
  have hm : 36975 * 5^(b-2) * 17^(c-1) * 29^(d-1) = core b c d := by
    have h₅ : 5^b = 5^2*5^(b-2) := by rw [← pow_add, Nat.add_sub_of_le hb]
    have h₁₇ : 17^c = 17^1*17^(c-1) := by rw [← pow_add, Nat.add_sub_of_le hc]
    have h₁₉ : 29^d = 29^1*29^(d-1) := by rw [← pow_add, Nat.add_sub_of_le hd]
    unfold core
    rw [h₅,h₁₇,h₁₉]; ring
  rw [hm] at h₃
  refine ⟨?_,_,h₃,by rw [← hm]; ring⟩
  rw [← hm]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 29 < p) (b c d : ℕ) :
    p.Coprime (core b c d) := by
  apply hp.coprime_iff_not_dvd.mpr
  unfold core
  simp only [hp.dvd_mul]
  rintro (((h|h)|h)|h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)

private lemma sigma_core (b c d : ℕ) : sigma 1 (core b c d) =
    4*sigma 1 (5^b)*sigma 1 (17^c)*sigma 1 (29^d) := by
  have cp : (3*5^b).Coprime (17^c) := ((by decide : Nat.Coprime 3 17).mul_left
    ((by decide : Nat.Coprime 5 17).pow_left b)).pow_right c
  have cq : (3*5^b*17^c).Coprime (29^d) := (((by decide : Nat.Coprime 3 29).mul_left
    ((by decide : Nat.Coprime 5 29).pow_left b)).mul_left
      ((by decide : Nat.Coprime 17 29).pow_left c)).pow_right d
  unfold core
  rw [isMultiplicative_sigma.map_mul_of_coprime cq,
    isMultiplicative_sigma.map_mul_of_coprime cp,
    isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 3 5).pow_right b),
    sigma_prime (by decide : Nat.Prime 3)]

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

private def terminal (a b : ℕ) : Bool :=
  [2,10,14].all fun t => smallmod b (10^21/a) 26 b (2*a) 0 t

private def powers (p lo hi s a b : ℕ) (next : ℕ → ℕ → Bool) : Bool :=
  (List.range (hi+1)).all fun e =>
    decide (e < lo ∨ 10^21 ≤ a*p^e*s ∨ geom p e % 3 = 0) ||
      next (a*p^e) (b*geom p e)

private def primes (low : ℕ) (ps : List ℕ) (s a b : ℕ) (next : ℕ → ℕ → ℕ → Bool) : Bool :=
  ps.all fun p => decide (p ≤ low) || powers p 1 5 s a b (next p)

private def Y := [31,37,41,43,47,53]
private def X := [37,41,43,47,53,59,61,67,71,73]
private def P := [41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]

private def certificate :=
  powers 5 2 10 (17^2*29^2*31^5) 3 4 fun a b =>
    powers 17 2 7 (29^2*31^5) a b fun a b =>
      powers 29 2 6 (31^5) a b fun a b =>
        primes 30 Y (31^4) a b fun y a b =>
          primes y X (31^3) a b fun x a b =>
            primes x P (31^2) a b fun _ a b => terminal a b

private lemma checked : certificate = true := by decide +kernel

private lemma use_power {p lo hi s a b e : ℕ} {next : ℕ → ℕ → Bool}
    (check : powers p lo hi s a b next = true) (hp : p.Prime)
    (l : lo ≤ e) (u : e ≤ hi) (size : a*p^e*s < 10^21) (nd : ¬3 ∣ sigma 1 (p^e)) :
    next (a*p^e) (b*sigma 1 (p^e)) = true := by
  have h := List.all_eq_true.mp check e (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq,geom_eq hp] at h
  rw [Nat.dvd_iff_mod_eq_zero] at nd
  exact h.resolve_left (by omega)

private lemma use_prime {low s a b p e : ℕ} {ps : List ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (check : primes low ps s a b next = true) (hp : p.Prime) (lt : low < p) (mem : p ∈ ps)
    (l : 0 < e) (u : e ≤ 5) (size : a*p^e*s < 10^21) (nd : ¬3 ∣ sigma 1 (p^e)) :
    next p (a*p^e) (b*sigma 1 (p^e)) = true := by
  have h := List.all_eq_true.mp check p mem
  rw [Bool.or_eq_true,decide_eq_true_eq] at h
  exact use_power (h.resolve_left lt.not_ge) hp l u size nd

private lemma ratio {b c d e y x p q r f i j k u v w z l : ℕ}
    (hy : y.Prime) (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ly : l+1 ≤ y) (ux : u+1 ≤ x) (vp : v+1 ≤ p) (wq : w+1 ≤ q) (zr : z+1 ≤ r)
    (coef : 4*5*17*29*(l+1)*(u+1)*(v+1)*(w+1)*(z+1) ≤ 2*3*4*16*28*l*u*v*w*z)
    (pos : 0 < l*u*v*w*z)
    (ab : 2*(core b c d*y^e*x^f*p^i*q^j*r^k) <
      sigma 1 (core b c d)*sigma 1 (y^e)*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) :
    False := by
  rw [sigma_core] at ab
  unfold core at ab
  have up := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (upper_one (by decide : Nat.Prime 5) 4 (by decide) b)
      (upper_one (by decide : Nat.Prime 17) 16 (by decide) c))
      (upper_one (by decide : Nat.Prime 29) 28 (by decide) d)) (upper_one hy l ly e))
    (upper_one hx u ux f)) (upper_one hp v vp i)) (upper_one hq w wq j)) (upper_one hr z zr k)
  have lo := Nat.mul_lt_mul_of_pos_left ab (Nat.mul_pos (by decide : 0 < 4*16*28) pos)
  linarith only [up, lo, Nat.mul_le_mul_right (5^b*17^c*29^d*y^e*x^f*p^i*q^j*r^k) coef]

private lemma bounds {b c d e y x p q r f i j k : ℕ}
    (hy : y.Prime) (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (yl : 31 ≤ y) (yx : y < x) (xp : x < p) (pq : p < q) (qr : q < r)
    (ab : 2*(core b c d*y^e*x^f*p^i*q^j*r^k) <
      sigma 1 (core b c d)*sigma 1 (y^e)*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) :
    37 ≤ x ∧ 41 ≤ p ∧ y < 59 ∧ x < 75 ∧ p < 115 ∧ y ∈ Y ∧ x ∈ X ∧ p ∈ P := by
  have xl : 37 ≤ x := by
    by_contra! bad
    have : 32 ≤ x := by omega
    interval_cases x <;> norm_num at hx
  have pl : 41 ≤ p := by
    by_contra! bad
    have : 38 ≤ p := by omega
    interval_cases p <;> norm_num at hp
  have yu : y < 59 := by
    by_contra! bad
    exact ratio (l:=58) (u:=58) (v:=58) (w:=58) (z:=58) hy hx hp hq hr
      (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) ab
  have xu : x < 75 := by
    by_contra! bad
    exact ratio (l:=30) (u:=74) (v:=74) (w:=74) (z:=74) hy hx hp hq hr
      (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) ab
  have pu : p < 115 := by
    by_contra! bad
    exact ratio (l:=30) (u:=36) (v:=114) (w:=114) (z:=114) hy hx hp hq hr
      (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) ab
  have check : ∀ v : Fin 115, v.val.Prime →
      (31 ≤ v.val → v.val < 59 → v.val ∈ Y) ∧ (37 ≤ v.val → v.val < 75 → v.val ∈ X) ∧
      (41 ≤ v.val → v.val ∈ P) := by decide +kernel
  exact ⟨xl,pl,yu,xu,pu,(check ⟨y,by omega⟩ hy).1 yl yu,
    (check ⟨x,by omega⟩ hx).2.1 xl xu,(check ⟨p,pu⟩ hp).2.2 pl⟩

private def shortList := [31,37,41,43,47]

private lemma first_four {y x p q : ℕ} (hy : y.Prime) (hx : x.Prime) (hp : p.Prime)
    (hq : q.Prime) (yl : 31 ≤ y) (xl : 37 ≤ x) (pl : 41 ≤ p)
    (yx : y < x) (xp : x < p) (pq : p < q)
    (h : sigma 1 (core 2 1 1*y*x*p*q) < 2*(core 2 1 1*y*x*p*q)) :
    31*37*41*53 ≤ y*x*p*q := by
  by_cases hq' : 53 ≤ q
  · exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul yl xl) pl) hq'
  have mem : ∀ v : Fin 53, v.val.Prime → 31 ≤ v.val → v.val ∈ shortList := by decide +kernel
  have check : shortList.all (fun y => shortList.all (fun x => shortList.all (fun p =>
      shortList.all (fun q => decide (y < x → x < p → p < q →
        66960*(y+1)*(x+1)*(p+1)*(q+1) < 2*(36975*y*x*p*q) → 31*37*41*53 ≤ y*x*p*q))))) = true :=
    by decide +kernel
  simp only [List.all_eq_true,decide_eq_true_eq] at check
  apply check y (mem ⟨y,by omega⟩ hy yl) x (mem ⟨x,by omega⟩ hx (by change 31 ≤ x; omega))
    p (mem ⟨p,by omega⟩ hp (by change 31 ≤ p; omega))
    q (mem ⟨q,by omega⟩ hq (by change 31 ≤ q; omega)) yx xp pq
  have cy := prefix_coprime hy (by omega) 2 1 1
  have cx := (prefix_coprime hx (by omega) 2 1 1).mul_right ((Nat.coprime_primes hx hy).mpr yx.ne')
  have cp := ((prefix_coprime hp (by omega) 2 1 1).mul_right
    ((Nat.coprime_primes hp hy).mpr (by omega))).mul_right ((Nat.coprime_primes hp hx).mpr xp.ne')
  have cq := (((prefix_coprime hq (by omega) 2 1 1).mul_right
    ((Nat.coprime_primes hq hy).mpr (by omega))).mul_right
    ((Nat.coprime_primes hq hx).mpr (by omega))).mul_right ((Nat.coprime_primes hq hp).mpr pq.ne')
  have min : sigma 1 (core 2 1 1) = 66960 := by
    rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 17),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 29)]
    decide
  rw [isMultiplicative_sigma.map_mul_of_coprime cq.symm,
    isMultiplicative_sigma.map_mul_of_coprime cp.symm,
    isMultiplicative_sigma.map_mul_of_coprime cx.symm,
    isMultiplicative_sigma.map_mul_of_coprime cy.symm,
    sigma_prime hy,sigma_prime hx,sigma_prime hp,sigma_prime hq,min] at h
  exact h

private lemma lift_bounds {m y x p q r e f i j k : ℕ}
    (mm : 36975 ∣ m) (mp : 0 < m)
    (he : 0 < e) (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hy : y.Prime) (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (yl : 31 ≤ y) (xl : 37 ≤ x) (pl : 41 ≤ p)
    (yx : y < x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : m*y^e*x^f*p^i*q^j*r^k < 10^21)
    (hd : ∀ u ∈ (m*y^e*x^f*p^i*q^j*r^k).properDivisors, u.Deficient) :
    5*(6*q+40) ≤ 4*(m*y^e*x^f*p^i) ∧ 5*(6*r+40) ≤ 4*(m*y^e*x^f*p^i*q^j) := by
  have le := Nat.le_self_pow he.ne' y
  have lf := Nat.le_self_pow hf.ne' x
  have li := Nat.le_self_pow hi.ne' p
  have lj := Nat.le_self_pow hj.ne' q
  have lk := Nat.le_self_pow hk.ne' r
  have mv : core 2 1 1*y*x*p*q ∣ m*y^e*x^f*p^i*q^j := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul mm (dvd_pow_self _ he.ne'))
      (dvd_pow_self _ hf.ne')) (dvd_pow_self _ hi.ne')) (dvd_pow_self _ hj.ne')
  have ml := Nat.le_of_dvd mp mm
  have mpq := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ml (yl.trans le)) (xl.trans lf)) (pl.trans li)
  have bl := Nat.mul_le_mul mpq lj
  have mq := lt_of_lt_of_le (by have := hq.pos; positivity : 0 < 36975*31*37*41*q) bl
  have dl := Nat.le_of_dvd mq mv
  have lt := lt_mul_of_one_lt_right mq (hr.one_lt.trans_le lk)
  have bound := first_four hy hx hp hq yl xl pl yx xp pq
    (deficient_bound hd (dvd_mul_of_dvd_left mv _) (lt_of_le_of_lt dl lt))
  have lm : 36975*31*37*41*53 ≤ m*y^e*x^f*p^i*q^j := by
    have h := Nat.mul_le_mul ml (bound.trans (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul le lf) li) lj))
    simpa only [mul_assoc] using h
  constructor
  · have uq : q < 1000000 := by
      by_contra! bad
      exact (by decide : ¬36975*31*37*41*1000000*1000000 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mpq (bad.trans lj))
          ((bad.trans qr.le).trans lk)) hn)
    omega
  · have ur : r < 12000000000 := by
      by_contra! bad
      exact (by decide : ¬36975*31*37*41*53*12000000000 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul lm (bad.trans lk)) hn)
    omega

private lemma finish {a b q r j k t : ℕ}
    (hc : terminal a b = true) (ha : 0 < a)
    (hn : a*q^j*r^k < 10^21) (ht : t = 2 ∨ t = 10 ∨ t = 14)
    (eq : b*sigma 1 (q^j)*sigma 1 (r^k) = 2*(a*q^j*r^k)+t) : False := by
  have mem : t ∈ ([2,10,14] : List ℕ) := by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact ht
  have check := List.all_eq_true.mp hc t mem
  have hb : 0 < b := by
    by_contra! he
    have eb := Nat.eq_zero_of_le_zero he
    rw [eb,zero_mul,zero_mul] at eq
    omega
  have size : q^j*r^k ≤ 10^21/a := by
    rw [Nat.le_div_iff_mul_le ha,mul_comm,← mul_assoc]
    exact hn.le
  have hu : b ∣ b*(q^j*r^k)+0 := by rw [add_zero]; exact dvd_mul_right _ _
  have hv : b ∣ 2*a*(q^j*r^k)+t := by
    rw [mul_assoc 2,← mul_assoc a,← eq]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact smallmod_sound hb size _ _ _ _ _ hu hv check

private lemma traverse {b c d e y x p q r f i j k t : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 0 < e)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hy : y.Prime) (hx : x.Prime) (hp : p.Prime)
    (yl : 31 ≤ y) (yx : y < x) (xp : x < p) (pq : p < q) (qr : q < r)
    (my : y ∈ Y) (mx : x ∈ X) (mp : p ∈ P)
    (hn : core b c d*y^e*x^f*p^i*q^j*r^k < 10^21)
    (gap : t = 2 ∨ t = 10 ∨ t = 14)
    (eq : 4*sigma 1 (5^b)*sigma 1 (17^c)*sigma 1 (29^d)*sigma 1 (y^e)*sigma 1 (x^f)*sigma 1 (p^i)*
      sigma 1 (q^j)*sigma 1 (r^k) = 2*(core b c d*y^e*x^f*p^i*q^j*r^k)+t) : False := by
  have dn : 3 ∣ core b c d*y^e*x^f*p^i*q^j*r^k := by
    unfold core
    repeat' first | exact dvd_refl _ | apply dvd_mul_of_dvd_left
  have nd : ¬3 ∣ 4*sigma 1 (5^b)*sigma 1 (17^c)*sigma 1 (29^d)*sigma 1 (y^e)*sigma 1 (x^f)*sigma 1 (p^i)*
      sigma 1 (q^j)*sigma 1 (r^k) := by
    rw [eq,Nat.dvd_add_right (dvd_mul_of_dvd_right dn 2)]
    omega
  simp only [(by decide : Nat.Prime 3).dvd_mul,not_or] at nd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,ndb⟩,ndc⟩,ndd⟩,nde⟩,ndf⟩,ndi⟩,ndj⟩,_⟩ := nd
  have c2 : 2 ≤ c := by
    by_contra! small
    rw [show c=1 by omega,pow_one,sigma_prime (by decide : Nat.Prime 17)] at ndc
    exact ndc (by decide)
  have d2 : 2 ≤ d := by
    by_contra! small
    rw [show d=1 by omega,pow_one,sigma_prime (by decide : Nat.Prime 29)] at ndd
    exact ndd (by decide)
  have lb : 25 ≤ 5^b := Nat.pow_le_pow_right (by decide : 0 < 5) hb
  have lc : 289 ≤ 17^c := Nat.pow_le_pow_right (by decide : 0 < 17) c2
  have ld : 841 ≤ 29^d := Nat.pow_le_pow_right (by decide : 0 < 29) d2
  have le : 31 ≤ y^e := yl.trans (Nat.le_self_pow he.ne' _)
  have lf : 31 ≤ x^f := le_trans (by omega : 31 ≤ x) (Nat.le_self_pow hf.ne' _)
  have li : 31 ≤ p^i := le_trans (by omega : 31 ≤ p) (Nat.le_self_pow hi.ne' _)
  have lj : 31 ≤ q^j := le_trans (by omega : 31 ≤ q) (Nat.le_self_pow hj.ne' _)
  have lk : 31 ≤ r^k := le_trans (by omega : 31 ≤ r) (Nat.le_self_pow hk.ne' _)
  unfold core at hn
  have sb : 3*5^b*(289*841*31*31*31*31*31) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3*5^b)) lc) ld) le) lf) li) lj) lk) hn
    simpa only [mul_assoc] using h
  have ub : b ≤ 10 := by
    by_contra! hg
    have step : 5^11 ≤ 5^b :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 5) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*48828125*289*841*31*31*31*31*31 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) step) lc) ld) le) lf) li) lj) lk) hn)
  have sc : 3*5^b*17^c*(841*31*31*31*31*31) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3*5^b*17^c)) ld) le) lf) li) lj) lk) hn
    simpa only [mul_assoc] using h
  have uc : c ≤ 7 := by
    by_contra! hg
    have step : 17^8 ≤ 17^c :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 17) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*25*6975757441*841*31*31*31*31*31 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) lb) step) ld) le) lf) li) lj) lk) hn)
  have sd : 3*5^b*17^c*29^d*(31*31*31*31*31) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3*5^b*17^c*29^d)) le) lf) li) lj) lk) hn
    simpa only [mul_assoc] using h
  have ud : d ≤ 6 := by
    by_contra! hg
    have step : 29^7 ≤ 29^d :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 29) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*25*289*17249876309*31*31*31*31*31 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) lb) lc) step) le) lf) li) lj) lk) hn)
  have se : 3*5^b*17^c*29^d*y^e*(31*31*31*31) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3*5^b*17^c*29^d*y^e)) lf) li) lj) lk) hn
    simpa only [mul_assoc] using h
  have ue : e ≤ 5 := by
    by_contra! hg
    have step : 31^6 ≤ y^e :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 31) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*25*289*841*887503681*31*31*31*31 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) lb) lc) ld) step) lf) li) lj) lk) hn)
  have sf : 3*5^b*17^c*29^d*y^e*x^f*(31*31*31) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3*5^b*17^c*29^d*y^e*x^f)) li) lj) lk) hn
    simpa only [mul_assoc] using h
  have uf : f ≤ 5 := by
    by_contra! hg
    have step : 31^6 ≤ x^f :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 31) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*25*289*841*31*887503681*31*31*31 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) lb) lc) ld) le) step) li) lj) lk) hn)
  have si : 3*5^b*17^c*29^d*y^e*x^f*p^i*(31*31) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3*5^b*17^c*29^d*y^e*x^f*p^i)) lj) lk) hn
    simpa only [mul_assoc] using h
  have ui : i ≤ 5 := by
    by_contra! hg
    have step : 31^6 ≤ p^i :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 31) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*25*289*841*31*31*887503681*31*31 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) lb) lc) ld) le) lf) step) lj) lk) hn)
  have h₁ := use_power checked (by decide : Nat.Prime 5) hb ub sb ndb
  have h₂ := use_power h₁ (by decide : Nat.Prime 17) c2 uc sc ndc
  have h₃ := use_power h₂ (by decide : Nat.Prime 29) d2 ud sd ndd
  have h₄ := use_prime h₃ hy (by omega) my he ue se nde
  have h₅ := use_prime h₄ hx yx mx hf uf sf ndf
  have h₆ := use_prime h₅ hp xp mp hi ui si ndi
  exact finish h₆ (by have := hy.pos; have := hx.pos; have := hp.pos; positivity) hn gap eq

private lemma gap_excess {n t : ℕ} (hwrd : n.Weird) (ht : 0 < t)
    (hs : sigma 1 n = 2*n+t) (onum : Odd n) (dg : 4 ∣ 2*n+t)
    (gr : Good n) (hu : 3*t ≤ n) : t = 2 ∨ t = 10 ∨ t = 14 := by
  have residue : t % 4 = 2 := by
    obtain ⟨w,hw⟩ := onum
    omega
  clear onum dg
  by_contra! exc
  have hrep : Represents n t := by
    by_cases ge : 40 ≤ t
    · obtain ⟨_,hi',cover,hhi⟩ := gr
      exact cover t ge (by linarith only [hu,hhi,Nat.zero_le n])
    exact small gr.1 (by omega) (by omega)
  obtain ⟨z,dz,st⟩ := hrep
  apply represented_excess hwrd hs _ st
  intro u h
  have ul : u ≤ t := by
    rw [← st]
    exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
  exact Nat.mem_properDivisors.mpr ⟨dz u h, lt_of_le_of_lt ul (by omega : t < n)⟩

private lemma exclude {b c d e y x p q r f i j k : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 0 < e)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hy : y.Prime) (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (oy : Odd y) (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (yl : 31 ≤ y) (yx : y < x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : core b c d * y^e * x^f * p^i * q^j * r^k < 10^21)
    (hwrd : (core b c d * y^e * x^f * p^i * q^j * r^k).Weird)
    (hdef : ∀ u ∈ (core b c d * y^e * x^f * p^i * q^j * r^k).properDivisors, u.Deficient) : False := by
  have cy := prefix_coprime hy (by omega) b c d
  have cx :=  (prefix_coprime hx (by omega) b c d).mul_right (((Nat.coprime_primes hx hy).mpr yx.ne').pow_right e)
  have cp := ((prefix_coprime hp (by omega) b c d).mul_right
    (((Nat.coprime_primes hp hy).mpr (by omega)).pow_right e)).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := (((prefix_coprime hq (by omega) b c d).mul_right
    (((Nat.coprime_primes hq hy).mpr (by omega)).pow_right e)).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := ((((prefix_coprime hr (by omega) b c d).mul_right
    (((Nat.coprime_primes hr hy).mpr (by omega)).pow_right e)).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  let m := core b c d * y^e * x^f * p^i * q^j
  have ab : m*r^k < ∑ u ∈ (m*r^k).properDivisors, u := hwrd.1
  obtain ⟨t, ht, hs⟩ : ∃ t, 0 < t ∧ sigma 1 (m*r^k) = 2*(m*r^k)+t := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m*r^k).properDivisors, u) - m*r^k, by omega, by omega⟩
  have eq := hs
  rw [isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k)] at eq
  have all := eq
  unfold m at all
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f),
    isMultiplicative_sigma.map_mul_of_coprime (cy.symm.pow_right e)] at all
  obtain ⟨xl,pl,yu,xu,pu,ymem,xmem,pmem⟩ := bounds (f:=f) (i:=i) (j:=j) (k:=k)
    (b:=b) (c:=c) (d:=d) (e:=e) hy hx hp hq hr yl yx xp pq qr (by rw [all]; omega)
  have g := prefix_good hb hc hd
  obtain ⟨bq,br⟩ := lift_bounds g.1 (by unfold core; positivity)
    he hf hi hj hk hy hx hp hq hr yl xl pl yx xp pq qr hn hdef
  have lm := Nat.le_of_dvd (by unfold core; positivity) g.1
  have gy := g.mul hy cy (by omega) e
  have lx := Nat.le_of_dvd (by unfold core; have := hy.pos; positivity) gy.1
  have gx := gy.mul hx cx (by omega) f
  have lp := Nat.le_of_dvd (by unfold core; have := hy.pos; have := hx.pos; positivity) gx.1
  have gp := gx.mul hp cp (by omega) i
  have gq := gp.mul hq cq bq j
  have gr : Good (m*r^k) := gq.mul hr cr br k
  have mp' : 0 < m := by unfold m core; have := hy.pos; have := hx.pos; have := hp.pos; have := hq.pos; positivity
  have ms := deficient_bound hdef (dvd_mul_right m (r^k))
    (lt_mul_of_one_lt_right mp' (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r)))
  have hu : 3*t ≤ m*r^k := by
    have upper := Nat.mul_le_mul ms.le (upper_one hr 36 (by omega) k)
    change sigma 1 m * (36 * sigma 1 (r^k)) ≤ 2 * m * (37 * r^k) at upper
    change sigma 1 m * sigma 1 (r^k) = 2*(m*r^k)+t at eq
    linarith only [eq,upper,Nat.zero_le (m*r^k)]
  rw [sigma_core] at all
  have onum : Odd (m*r^k) := by
    unfold m core
    exact ((((((((by decide : Odd 3).mul (by decide : Odd 5).pow).mul
      (by decide : Odd 17).pow).mul (by decide : Odd 29).pow).mul
      oy.pow).mul ox.pow).mul op.pow).mul oq.pow).mul or'.pow
  have dg : 4 ∣ 2*(m*r^k)+t := by
    unfold m
    rw [← all]
    repeat' first | exact dvd_refl _ | apply dvd_mul_of_dvd_left
  have gaps := gap_excess hwrd ht hs onum dg gr hu
  exact traverse hb hc hd he hf hi hj hk hy hx hp yl yx xp pq qr ymem xmem pmem hn gaps all

end FourPrimes

open FourPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro _ xs ys h _
  obtain ⟨slot,hy,hl⟩ := h
  rcases ys with _ | ⟨⟨y,e⟩,ys⟩
  · simp at hl
  rcases ys with _ | ⟨⟨x,f⟩,ys⟩
  · simp at hl
  have hlen : ys.length = 3 := by simpa using hl
  obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,rfl⟩ := List.length_eq_three.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨yl,yl',hy,oy,he,yx,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩ := hy
  obtain ⟨⟨a,u⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨v,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨w,c⟩,xs,hc,s₃,rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain ⟨⟨yy,d⟩,xs,hd,s₄,rfl⟩ := List.forall₂_cons_left_iff.mp s₃
  obtain rfl := List.forall₂_nil_left_iff.mp s₄
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = v := hb.2.1
  obtain rfl : 17 = w := hc.2.1
  obtain rfl : 29 = yy := hd.2.1
  obtain rfl : 1 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = core b c d * y^e * x^f * p^i * q^j * r^k := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hb.2.2.1 hc.2.2.1 hd.2.2.1 he hf hi hj hk hy hx hp hq hr oy ox op oq or' yl (by omega)
    (by omega) (by omega) (by omega) hn hw hdef
