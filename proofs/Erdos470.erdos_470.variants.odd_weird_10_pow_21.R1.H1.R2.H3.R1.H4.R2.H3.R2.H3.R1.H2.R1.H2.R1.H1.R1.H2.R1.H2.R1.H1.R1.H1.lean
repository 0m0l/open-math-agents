import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Credit: @para1lel

/-
Two cases remain after the given implications: 23,29 and 23,41,43.
The divisor sums of 111435 cover [54,89148]. Lift the interval through
all powers. A small prefix m before the last prime forces either 19 or
29 to occur exactly once. Then 30 divides 2m - σ(m), so the last prime
is small enough for another lift. The only remaining excess is 30,
represented by 1 + 29 in the first case. In the second, q < 128 by
geometric bounds, and divisibility at the final prime rules out 30.
-/

namespace FourPrimes

open Finset ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 54 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 131) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [1,3,5], [], [], [], [], [], [15], [1,15], [17],
    [3,15], [1,3,15], [5,15], [1,5,15], [5,17], [3,5,15], [1,3,5,15], [3,5,17], [1,3,5,17], [3,5,19],
    [1,3,5,19], [1,5,23], [], [3,5,23], [15,17], [1,15,17], [15,19], [3,15,17], [1,3,15,17], [5,15,17],
    [1,5,15,17], [5,15,19], [3,5,15,17], [1,3,5,15,17], [3,5,15,19], [1,3,5,15,19], [3,5,17,19],
    [1,3,5,17,19], [3,5,15,23], [1,3,5,15,23], [3,5,17,23], [1,3,5,17,23], [3,5,19,23], [15,17,19],
    [1,15,17,19], [], [3,15,17,19], [1,3,15,17,19], [5,15,17,19], [1,5,15,17,19], [3,15,17,23],
    [3,5,15,17,19], [1,3,5,15,17,19], [1,5,15,17,23], [5,15,19,23], [3,5,15,17,23], [1,3,5,15,17,23],
    [3,5,15,19,23], [1,3,5,15,19,23], [3,5,17,19,23], [1,3,5,17,19,23], [3,15,51], [1,3,15,51],
    [5,15,51], [1,5,15,51], [5,17,51], [15,17,19,23], [1,15,17,19,23], [3,5,17,51], [3,15,17,19,23],
    [1,3,15,17,19,23], [5,15,17,19,23], [1,5,15,17,19,23], [1,3,5,15,57], [3,5,15,17,19,23],
    [1,3,5,15,17,19,23], [1,15,17,51], [15,19,51], [3,15,17,51], [1,3,15,17,51], [5,15,17,51],
    [1,5,15,17,51], [5,15,19,51], [3,5,15,17,51], [1,3,5,15,17,51], [3,5,15,19,51], [1,3,5,15,19,51],
    [3,5,17,19,51], [1,3,5,17,19,51], [3,5,15,23,51], [1,3,5,15,23,51], [3,5,17,23,51],
    [1,3,5,17,23,51], [3,5,19,23,51], [15,17,19,51], [1,15,17,19,51], [1,3,5,15,23,57],
    [3,15,17,19,51], [1,3,15,17,19,51], [5,15,17,19,51], [1,5,15,17,19,51], [3,15,17,23,51],
    [3,5,15,17,19,51], [1,3,5,15,17,19,51], [1,5,15,17,23,51], [5,15,19,23,51], [3,5,15,17,23,51],
    [1,3,5,15,17,23,51], [3,5,15,19,23,51], [1,3,5,15,19,23,51], [3,5,17,19,23,51],
    [1,3,5,17,19,23,51], [3,5,15,17,23,57], [1,3,5,15,17,23,57], [3,5,15,19,23,57],
    [1,3,5,15,19,23,57], [3,5,17,19,23,57], [15,17,19,23,51], [1,15,17,19,23,51], [1,3,15,51,57],
    [3,15,17,19,23,51], [1,3,15,17,19,23,51], [5,15,17,19,23,51]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 130) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 10 ∧ t ≠ 11 ∧ t ≠ 12 ∧ t ≠ 13 ∧ t ≠ 14 ∧ t ≠ 30 ∧ t ≠ 53) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 111435 ∧ d ≤ 57) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 131, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 10 ∧ i.val ≠ 11 ∧ i.val ≠ 12 ∧ i.val ≠ 13 ∧ i.val ≠ 14 ∧ i.val ≠ 30 ∧ i.val ≠ 53) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 111435 ∧ d ≤ 57) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 131 := ⟨t, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i hg
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]

private lemma extend {m cap hi : ℕ} (h : Limited m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 53 ≤ hi) : Limited m a (hi + a) := by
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
  ∀ t : ℕ, 54 ≤ t → t ≤ hi → Represents m t

private lemma base_cover : Covers 111435 89148 := by
  have h : Limited 111435 57 130 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 69 (by decide)
  have h := extend h 85 (by decide)
  have h := extend h 95 (by decide)
  have h := extend h 115 (by decide)
  have h := extend h 255 (by decide)
  have h := extend h 285 (by decide)
  have h := extend h 323 (by decide)
  have h := extend h 345 (by decide)
  have h := extend h 391 (by decide)
  have h := extend h 437 (by decide)
  have h := extend h 969 (by decide)
  have h := extend h 1173 (by decide)
  have h := extend h 1311 (by decide)
  have h := extend h 1615 (by decide)
  have h := extend h 1955 (by decide)
  have h := extend h 2185 (by decide)
  have h := extend h 4845 (by decide)
  have h := extend h 5865 (by decide)
  have h := extend h 6555 (by decide)
  have h := extend h 7429 (by decide)
  have h := extend h 22287 (by decide)
  have h := extend h 37145 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 111435 ∣ m) (ht : t ≤ 130) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 10 ∧ t ≠ 11 ∧ t ≠ 12 ∧ t ≠ 13 ∧ t ≠ 14 ∧ t ≠ 30 ∧ t ≠ 53) :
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
  ∀ t : ℕ, ∃ d, d ≤ 76 ∧ d % p = t % p ∧ Represents m d

private lemma digits17 : Digits 17 6555 := by
  let f : Fin 17 → List ℕ := fun i =>
    [[], [1], [1,3,15], [3], [1,3], [5], [1,5], [1,3,5,15], [3,5], [1,3,5], [3,5,19], [1,3,5,19], [1,5,23],
    [1,3,5,15,23], [3,5,23], [15], [1,15]][i.val]!
  have h : ∀ i : Fin 17, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 6555) ∧
      (f i).sum ≤ 76 ∧ (f i).sum % 17 = i.val := by decide +kernel
  intro t
  let i : Fin 17 := ⟨t % 17, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits19 : Digits 19 5865 := by
  let f : Fin 19 → List ℕ := fun i =>
    [[], [1], [1,5,15], [3], [1,3], [5], [1,5], [1,3,5,17], [3,5], [1,3,5], [1,5,23], [1,3,5,17,23],
    [3,5,23], [15,17], [1,15,17], [15], [1,15], [17], [3,15]][i.val]!
  have h : ∀ i : Fin 19, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 5865) ∧
      (f i).sum ≤ 76 ∧ (f i).sum % 19 = i.val := by decide +kernel
  intro t
  let i : Fin 19 := ⟨t % 19, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits23 : Digits 23 4845 := by
  let f : Fin 23 → List ℕ := fun i =>
    [[], [1], [3,5,17], [3], [1,3], [5], [1,5], [3,5,17,51], [3,5], [1,3,5], [1,15,17], [15,19], [3,15,17],
    [1,3,15,17], [5,15,17], [15], [1,15], [17], [3,15], [1,3,15], [5,15], [1,5,15], [5,17]][i.val]!
  have h : ∀ i : Fin 23, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 4845) ∧
      (f i).sum ≤ 76 ∧ (f i).sum % 23 = i.val := by decide +kernel
  intro t
  let i : Fin 23 := ⟨t % 23, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 54*p + 76 ≤ hi) (e : ℕ) :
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
    have low : 54 ≤ u := Nat.le_of_mul_le_mul_left (by rw [mul_comm p 54]; omega) hp
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    rw [← ht]
    exact combine hp (dvd_mul_of_dvd_left hv _) hvp ds (ih u low high)

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 111435 ∣ m)
    (hp : 0 < p) (hm' : ¬ p ∣ m) (hl : 6*p + 54 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    let u := (t-54)/p
    let d := (t-54)%p + 54
    have hd : d < p+54 := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
    have ld : 54 ≤ d := by unfold d; omega
    have ht : d + p*u = t := by
      unfold d u
      have := Nat.mod_add_div (t-54) p
      omega
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 7 ∧ w ≠ 10 ∧ w ≠ 11 ∧ w ≠ 12 ∧ w ≠ 13 ∧ w ≠ 14 ∧ w ≠ 30 ∧ w ≠ 53) :
        Represents (m*p^e) w := by
      by_cases low : 54 ≤ w
      · exact ih w low (hw.trans high)
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 7 ∧ u ≠ 10 ∧ u ≠ 11 ∧ u ≠ 12 ∧ u ≠ 13 ∧ u ≠ 14 ∧ u ≠ 30 ∧ u ≠ 53
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · let a := if u ≤ 7 then 1 else if u ≤ 14 then u-9 else 1
      have ha : a ≤ 5 ∧ a ≤ u := by unfold a; split_ifs <;> omega
      have he : d + p*a + p*(u-a) = t := by
        rw [add_assoc, ← mul_add, Nat.add_sub_of_le ha.2]
        exact ht
      have hpa : p*a ≤ p*5 := Nat.mul_le_mul_left _ ha.1
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d+p*a) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by unfold a; split_ifs <;> omega))

private def Good (m : ℕ) := 111435 ∣ m ∧ ∃ hi, Covers m hi ∧ 5 * hi = 4 * m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 5*(6*p + 54) ≤ 4*m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he, mul_assoc]

private def core (c d e : ℕ) := 15*17^c*19^d*23^e

private lemma prefix_good {c d e : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) :
    Good (core c d e) := by
  have h17 := scale_initial base_cover (by decide : 0 < 17) digits17
    (by decide) (by decide)
    (le_trans (by decide : 54*17+76 ≤ 89148)
      (le_refl 89148)) (c-1)
  have h19 := scale_initial h17 (by decide : 0 < 19) digits19
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 54*19+76 ≤ 89148)
      (le_trans (le_refl 89148) (Nat.le_mul_of_pos_right _ (by positivity)))) (d-1)
  have h23 := scale_initial h19 (by decide : 0 < 23) digits23
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) (by decide)
    (le_trans (by decide : 54*23+76 ≤ 89148)
      (le_trans (le_trans (le_refl 89148) (Nat.le_mul_of_pos_right _ (by positivity))) (Nat.le_mul_of_pos_right _ (by positivity)))) (e-1)
  have hm : 111435*17^(c-1)*19^(d-1)*23^(e-1) = core c d e := by
    have eq17 : 17^c = 17^1*17^(c-1) := by rw [← pow_add, Nat.add_sub_of_le hc]
    have eq19 : 19^d = 19^1*19^(d-1) := by rw [← pow_add, Nat.add_sub_of_le hd]
    have eq23 : 23^e = 23^1*23^(e-1) := by rw [← pow_add, Nat.add_sub_of_le he]
    unfold core
    rw [eq17,eq19,eq23]; ring
  rw [hm] at h23
  refine ⟨?_,_,h23,by rw [← hm]; ring⟩
  rw [← hm]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 23 < p) (c d e : ℕ) :
    p.Coprime (core c d e) := by
  apply hp.coprime_iff_not_dvd.mpr
  unfold core
  simp only [hp.dvd_mul]
  rintro (((h|h)|h)|h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)

private lemma sigma_core (c d e : ℕ) : sigma 1 (core c d e) =
    24*sigma 1 (17^c)*sigma 1 (19^d)*sigma 1 (23^e) := by
  have s15 : sigma 1 15 = 24 := by
    change sigma 1 (3*5) = _
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 5),
      sigma_prime (by decide : Nat.Prime 3),sigma_prime (by decide : Nat.Prime 5)]
    decide
  have cp17 : (15).Coprime (17^c) :=
    (by decide : Nat.Coprime 15 17).pow_right c
  have cp19 : (15*17^c).Coprime (19^d) :=
    ((by decide : Nat.Coprime 15 19).mul_left ((by decide : Nat.Coprime 17 19).pow_left c)).pow_right d
  have cp23 : (15*17^c*19^d).Coprime (23^e) :=
    (((by decide : Nat.Coprime 15 23).mul_left ((by decide : Nat.Coprime 17 23).pow_left c)).mul_left ((by decide : Nat.Coprime 19 23).pow_left d)).pow_right e
  unfold core
  rw [isMultiplicative_sigma.map_mul_of_coprime cp23,
    isMultiplicative_sigma.map_mul_of_coprime cp19,
    isMultiplicative_sigma.map_mul_of_coprime cp17,
    s15]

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

private def geom (p e : ℕ) := (p^(e+1)-1)/(p-1)

private lemma geom_eq {p : ℕ} (hp : p.Prime) (e : ℕ) : geom p e = sigma 1 (p^e) := by
  rw [sigma_one_apply_prime_pow hp, geom, ← geom_sum_mul_of_one_le hp.one_le,
    Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.one_lt)]

private def Q := [47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]

private def terminal (q a b : ℕ) : Bool :=
  let D := 2*a-b
  let r := b/D+1
  decide (2*a ≤ b) || (decide (30 < b) && 
    decide ((b-30)%D ≠ 0 ∧ ((b*(r+1)-30)%r^2 ≠ 0 ∨ r ≤ q ∨ r%3 = 0)))

private def powers (cap p lo hi s a b : ℕ) (next : ℕ → ℕ → Bool) : Bool :=
  (List.range (hi+1)).all fun e =>
    decide (e < lo ∨ cap ≤ a*p^e*s) ||
      next (a*p^e) (b*geom p e)

private def primes (cap low lo hi : ℕ) (ps : List ℕ) (s a b : ℕ)
    (next : ℕ → ℕ → ℕ → Bool) : Bool :=
  ps.all fun p => decide (p ≤ low) || powers cap p lo hi s a b (next p)

private lemma use_power {cap p lo hi s a b e : ℕ} {next : ℕ → ℕ → Bool}
    (check : powers cap p lo hi s a b next = true) (hp : p.Prime)
    (l : lo ≤ e) (u : e ≤ hi) (size : a*p^e*s < cap) :
    next (a*p^e) (b*sigma 1 (p^e)) = true := by
  have h := List.all_eq_true.mp check e (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq,geom_eq hp] at h
  exact h.resolve_left (by omega)

private lemma use_prime {cap low lo hi s a b p e : ℕ} {ps : List ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (check : primes cap low lo hi ps s a b next = true) (hp : p.Prime)
    (lt : low < p) (mem : p ∈ ps) (l : lo ≤ e) (u : e ≤ hi) (size : a*p^e*s < cap)
    : next p (a*p^e) (b*sigma 1 (p^e)) = true := by
  have h := List.all_eq_true.mp check p mem
  rw [Bool.or_eq_true,decide_eq_true_eq] at h
  exact use_power (h.resolve_left lt.not_ge) hp l u size

private def last_two (a b : ℕ) :=
  decide (b*128^2 ≤ 2*a*127^2) &&
  primes (10^21) 43 1 6 Q 47 a b terminal

private def certificate :=
  powers (10^21) 17 1 8 (19*23*41*43*47*47) 15 24 fun a b =>
    powers (10^21) 19 1 8 (23*41*43*47*47) a b fun a b =>
      powers (10^21) 23 1 7 (41*43*47*47) a b fun a b =>
        powers (10^21) 41 1 6 (43*47*47) a b fun a b =>
          powers (10^21) 43 1 6 (47*47) a b last_two

private lemma checked : certificate = true := by decide +kernel

private lemma last_power {q a b t r k : ℕ} (hc : terminal q a b = true)
    (hb : b < 2*a) (ql : 47 ≤ q) (qr : q < r)
    (hr : r.Prime) (hk : 0 < k) (ht : t = 30)
    (eq : b*sigma 1 (r^k) = 2*(a*r^k)+t) : False := by
  let D := 2*a-b
  rw [ht] at eq
  simp only [terminal,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨bl,hc⟩ := hc.resolve_left hb.not_ge
  have hD : D+b = 2*a := Nat.sub_add_cancel hb.le
  have dp : 0 < D := Nat.sub_pos_of_lt hb
  obtain ⟨h₁,h₂⟩ := hc
  change (b-30)%D ≠ 0 at h₁
  change (b*(b/D+1+1)-30)%(b/D+1)^2 ≠ 0 ∨ b/D+1 ≤ q ∨ (b/D+1)%3 = 0 at h₂
  rcases k with _|_|v
  · omega
  · rw [pow_one,sigma_prime hr] at eq
    apply h₁
    rw [← Nat.dvd_iff_mod_eq_zero]
    refine ⟨r, Nat.sub_eq_of_eq_add ?_⟩
    linarith only [eq,congrArg (fun u => u*r) hD]
  have lo : b < D*r := by
    by_contra! bad
    have prev : 1 ≤ ∑ i ∈ range v.succ, r^i := by
      simpa using single_le_sum (f:=fun i => r^i) (fun _ _ => Nat.zero_le _)
        (show 0 ∈ range v.succ by simp)
    rw [sigma_one_apply_prime_pow hr,sum_range_succ,sum_range_succ _ v.succ] at eq
    have hh : 30 < b := by omega
    change b*((∑ i ∈ range v.succ, r^i)+r^v.succ+r^v.succ.succ) =
      2*(a*r^v.succ.succ)+30 at eq
    have hD' := congrArg (fun u => u*r^v.succ.succ) hD
    change (D+b)*r^v.succ.succ=2*a*r^v.succ.succ at hD'
    rw [pow_succ r v.succ] at eq hD'
    linarith only [eq, Nat.mul_le_mul_left b prev,hh,Nat.mul_le_mul_right (r^v.succ) bad,hD']
  have hi : D*(r-1) < b := by
    by_contra! bad
    have upper := Nat.mul_le_mul_left b (upper_one hr (r-1) (by have := hr.one_lt; omega) v.succ.succ)
    have tt : 0 < (r-1)*30 := Nat.mul_pos (Nat.sub_pos_of_lt hr.one_lt) (by omega)
    change b*sigma 1 (r^v.succ.succ) = 2*(a*r^v.succ.succ)+30 at eq
    linarith only [tt,upper,Nat.mul_le_mul_right (r^v.succ.succ) bad,
      congrArg (fun u => u*(r-1)) eq,congrArg (fun u => u*(r-1)*r^v.succ.succ) hD]
  have rh : b/D+1 = r := by
    have lo' := (Nat.div_lt_iff_lt_mul dp).mpr (by rwa [mul_comm] : b < r*D)
    have hi' := (Nat.le_div_iff_mul_le dp).mpr (by rw [mul_comm]; exact hi.le : (r-1)*D ≤ b)
    omega
  rw [rh] at h₂
  have nd : r%3 ≠ 0 := by
    intro h
    have h₃ := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hr).mp
      (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  apply h₂.resolve_right (by omega)
  rw [← Nat.dvd_iff_mod_eq_zero]
  have h₀ : r^2 ∣ 2*(a*r^v.succ.succ) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow r (by omega)) _) _
  have h₃ : sigma 1 (r^v.succ.succ) = (r+1) + r^2*(∑ i ∈ range v.succ, r^i) := by
    rw [sigma_one_apply_prime_pow hr,sum_range_succ',sum_range_succ' _ v.succ]
    simp only [pow_zero,pow_succ,← sum_mul]
    ring
  rw [h₃,mul_add] at eq
  have hl : 30 ≤ b*(r+1) := le_trans (by omega : 30 ≤ b) (Nat.le_mul_of_pos_right _ (by omega))
  apply (Nat.dvd_add_iff_left
    (dvd_mul_of_dvd_right (dvd_mul_right (r^2) (∑ i ∈ range v.succ, r^i)) b)).mpr
  rw [← Nat.sub_add_comm hl,eq,Nat.add_sub_cancel]
  exact h₀

private lemma upper_two {a b q r j k v : ℕ} (hq : q.Prime) (hr : r.Prime)
    (qr : q < r) (hv : 0 < v) (coef : b*(v+1)^2 ≤ 2*a*v^2)
    (ab : 2*(a*q^j*r^k) < b*sigma 1 (q^j)*sigma 1 (r^k)) : q < v+1 := by
  by_contra! bad
  have lu := Nat.mul_le_mul (upper_one hq v bad j) (upper_one hr v (by omega) k)
  have la := Nat.mul_lt_mul_of_pos_left ab (pow_pos hv 2)
  linarith only [la,Nat.mul_le_mul_left b lu,Nat.mul_le_mul_right (q^j*r^k) coef]

private lemma residual {c d e f i j k q r : ℕ}
    (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hq : q.Prime) (hr : r.Prime) (ql : 47 ≤ q) (qr : q < r)
    (hn : core c d e * 41^f * 43^i * q^j * r^k < 10^21)
    (ms : 24*sigma 1 (17^c)*sigma 1 (19^d)*sigma 1 (23^e)*sigma 1 (41^f)*sigma 1 (43^i)*sigma 1 (q^j) <
      2*(core c d e * 41^f * 43^i * q^j))
    (eq : 24*sigma 1 (17^c)*sigma 1 (19^d)*sigma 1 (23^e)*sigma 1 (41^f)*sigma 1 (43^i)*sigma 1 (q^j) * sigma 1 (r^k) =
      2*(core c d e * 41^f * 43^i * q^j * r^k)+30) : False := by
  unfold core at hn ms eq
  have lc := Nat.le_self_pow (by omega : c ≠ 0) 17
  have ld := Nat.le_self_pow (by omega : d ≠ 0) 19
  have le := Nat.le_self_pow (by omega : e ≠ 0) 23
  have lf := Nat.le_self_pow (by omega : f ≠ 0) 41
  have li := Nat.le_self_pow hi.ne' 43
  have lj := ql.trans (Nat.le_self_pow hj.ne' q)
  have lk := (ql.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
  have sc : 15*17^c*(19*23*41*43*47*47) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 15) (le_refl (17^c))) ld) le) lf) li) lj) lk) hn
    simpa only [mul_assoc] using h
  have uc : c ≤ 8 := by
    by_contra! hg
    have step : 17^9 ≤ 17^c :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 17) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬15*17^(9)*19*23*41*43*47*47 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 15) step) ld) le) lf) li) lj) lk) hn)
  have sd : 15*17^c*19^d*(23*41*43*47*47) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 15) (le_refl (17^c))) (le_refl (19^d))) le) lf) li) lj) lk) hn
    simpa only [mul_assoc] using h
  have ud : d ≤ 8 := by
    by_contra! hg
    have step : 19^9 ≤ 19^d :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 19) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬15*17*19^(9)*23*41*43*47*47 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 15) lc) step) le) lf) li) lj) lk) hn)
  have se : 15*17^c*19^d*23^e*(41*43*47*47) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 15) (le_refl (17^c))) (le_refl (19^d))) (le_refl (23^e))) lf) li) lj) lk) hn
    simpa only [mul_assoc] using h
  have ue : e ≤ 7 := by
    by_contra! hg
    have step : 23^8 ≤ 23^e :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 23) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬15*17*19*23^(8)*41*43*47*47 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 15) lc) ld) step) lf) li) lj) lk) hn)
  have sf : 15*17^c*19^d*23^e*41^f*(43*47*47) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 15) (le_refl (17^c))) (le_refl (19^d))) (le_refl (23^e))) (le_refl (41^f))) li) lj) lk) hn
    simpa only [mul_assoc] using h
  have uf : f ≤ 6 := by
    by_contra! hg
    have step : 41^7 ≤ 41^f :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 41) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬15*17*19*23*41^(7)*43*47*47 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 15) lc) ld) le) step) li) lj) lk) hn)
  have si : 15*17^c*19^d*23^e*41^f*43^i*(47*47) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 15) (le_refl (17^c))) (le_refl (19^d))) (le_refl (23^e))) (le_refl (41^f))) (le_refl (43^i))) lj) lk) hn
    simpa only [mul_assoc] using h
  have ui : i ≤ 6 := by
    by_contra! hg
    have step : 43^7 ≤ 43^i :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 43) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬15*17*19*23*41*43^(7)*47*47 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 15) lc) ld) le) lf) step) lj) lk) hn)
  have sj : 15*17^c*19^d*23^e*41^f*43^i*q^j*(47) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 15) (le_refl (17^c))) (le_refl (19^d))) (le_refl (23^e))) (le_refl (41^f))) (le_refl (43^i))) (le_refl (q^j))) lk) hn
    simpa only [mul_assoc] using h
  have uj : j ≤ 6 := by
    by_contra! hg
    have step : 47^7 ≤ q^j :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 47) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬15*17*19*23*41*43*47^(7)*47 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 15) lc) ld) le) lf) li) step) lk) hn)
  have h₁ := use_power checked (by decide : Nat.Prime 17) hc uc sc
  have h₂ := use_power h₁ (by decide : Nat.Prime 19) hd ud sd
  have h₃ := use_power h₂ (by decide : Nat.Prime 23) he ue se
  have h₄ := use_power h₃ (by decide : Nat.Prime 41) hf uf sf
  have h₅ := use_power h₄ (by decide : Nat.Prime 43) hi ui si
  rw [last_two,Bool.and_eq_true,decide_eq_true_eq] at h₅
  have uq := upper_two (v:=127) hq hr qr (by decide) h₅.1
    (j:=j) (k:=k) (by rw [eq]; exact Nat.lt_add_of_pos_right (by decide))
  have mem : q ∈ Q := by
    have h : ∀ z : Fin 128, 47 ≤ z.val → z.val.Prime → z.val ∈ Q := by decide +kernel
    exact h ⟨q,uq⟩ ql hq
  have ht := use_prime h₅.2 hq (by omega) mem hj uj sj
  exact last_power ht ms ql qr hr hk rfl eq

private lemma gap_excess {n t : ℕ} (hwrd : n.Weird) (ht : 0 < t)
    (hs : sigma 1 n = 2*n+t) (onum : Odd n) (dg : 4 ∣ 2*n+t) (tri : 3 ∣ t)
    (gr : Good n) (hu : 3*t ≤ n) : t = 30 := by
  have residue : t % 4 = 2 := by
    obtain ⟨w,hw⟩ := onum
    omega
  clear onum dg
  by_contra h30
  have hrep : Represents n t := by
    by_cases ge : 54 ≤ t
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

private lemma last_bound {m r k : ℕ} (hr : r.Prime) (hk : 0 < k)
    (ml : 3231615 ≤ m) (ms : sigma 1 m < 2*m)
    (hn : m*r^k < 10^21) (hab : 2*(m*r^k) < sigma 1 m * sigma 1 (r^k))
    (hd : m < 10^11 → 15 ∣ m ∧ 30 ∣ sigma 1 m) : 5*(6*r+54) ≤ 4*m := by
  by_cases lg : 10^11 ≤ m
  · have := (Nat.mul_le_mul lg (Nat.le_self_pow hk.ne' r)).trans_lt hn
    omega
  obtain ⟨hm,hs⟩ := hd (by omega)
  have de : sigma 1 m + 30 ≤ 2*m := by omega
  have h := upper_one hr (r-1) (by have := hr.one_lt; omega) k
  rw [Nat.sub_add_cancel hr.one_le] at h
  have lt := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hab (Nat.sub_pos_of_lt hr.one_lt))
    (show (r-1)*(sigma 1 m * sigma 1 (r^k)) ≤ (sigma 1 m*r)*r^k by
      rw [mul_left_comm, mul_assoc (sigma 1 m) r]
      exact Nat.mul_le_mul_left _ h)
  rw [← mul_assoc 2, ← mul_assoc] at lt
  have ll := Nat.lt_of_mul_lt_mul_right lt
  rw [Nat.sub_mul,one_mul] at ll
  have up := Nat.mul_le_mul_right r de
  rw [Nat.add_mul,mul_comm (2*m) r] at up
  omega

private lemma exclude {c d e f x p q r i j k : ℕ}
    (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (cases : x = 29 ∨ x = 41 ∧ p = 43) (xl : 29 ≤ x) (xp : x < p) (pl : 31 ≤ p) (pq : p < q) (qr : q < r)
    (hn : core c d e * x^f * p^i * q^j * r^k < 10^21)
    (hwrd : (core c d e * x^f * p^i * q^j * r^k).Weird)
    (hdef : ∀ u ∈ (core c d e * x^f * p^i * q^j * r^k).properDivisors, u.Deficient) : False := by
  have cx := prefix_coprime hx (by omega) c d e
  have cp := (prefix_coprime hp (by omega) c d e).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := ((prefix_coprime hq (by omega) c d e).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((prefix_coprime hr (by omega) c d e).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  let m := core c d e * x^f * p^i * q^j
  have ab : m*r^k < ∑ u ∈ (m*r^k).properDivisors, u := hwrd.1
  obtain ⟨t, ht, hs⟩ : ∃ t, 0 < t ∧ sigma 1 (m*r^k) = 2*(m*r^k)+t := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m*r^k).properDivisors, u) - m*r^k, by omega, by omega⟩
  have eq := hs
  rw [isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k)] at eq
  have g₀ := prefix_good hc hd he
  have lo := Nat.le_of_dvd (by unfold core; positivity) g₀.1
  have g := g₀.mul hx cx (by rcases cases with h|⟨h,_⟩ <;> omega) f
  have l : 3231615 ≤ core c d e * x^f := Nat.mul_le_mul lo
    (xl.trans (Nat.le_self_pow (by omega : f ≠ 0) x))
  have pi := Nat.le_self_pow hi.ne' p
  have qj := Nat.le_self_pow hj.ne' q
  have rk := Nat.le_self_pow hk.ne' r
  have pu : p < 100000 := by
    by_contra! h
    exact (by decide : ¬ 3231615*100000*100000*100000 < 10^21)
      ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul l (h.trans pi))
        ((h.trans pq.le).trans qj)) ((h.trans (pq.trans qr).le).trans rk)).trans_lt hn)
  have lp := Nat.mul_le_mul l (pl.trans pi)
  have qu : q < 4000000 := by
    by_contra! h
    exact (by decide : ¬ 3231615*31*4000000*4000000 < 10^21)
      ((Nat.mul_le_mul (Nat.mul_le_mul lp (h.trans qj)) ((h.trans qr.le).trans rk)).trans_lt hn)
  have gp := g.mul hp cp (by omega) i
  have gq := gp.mul hq cq (by omega) j
  have ml : 3231615 ≤ m := (by decide : 3231615 ≤ 3231615*31*31).trans
    (Nat.mul_le_mul lp ((pl.trans pq.le).trans qj))
  have ms := deficient_bound hdef (dvd_mul_right m (r^k))
    (lt_mul_of_one_lt_right (by omega) (hr.one_lt.trans_le rk))
  have sx : sigma 1 m = 24*sigma 1 (17^c)*sigma 1 (19^d)*sigma 1 (23^e)*sigma 1 (x^f)*
      sigma 1 (p^i)*sigma 1 (q^j) := by
    unfold m
    rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
      isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
      isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f),sigma_core]
  have sm : m < 10^11 → 15 ∣ m ∧ 30 ∣ sigma 1 m := by
    intro low
    refine ⟨dvd_trans (by decide : 15 ∣ 111435) gq.1, ?_⟩
    have ex : d = 1 ∨ x = 29 ∧ f = 1 := by
      by_contra! h
      have l₀ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 15)
        (Nat.le_self_pow (by omega : c ≠ 0) 17))
        (Nat.pow_le_pow_right (by decide : 0 < 19) (by omega : 2 ≤ d)))
        (Nat.le_self_pow (by omega : e ≠ 0) 23)
      rcases cases with rfl|⟨rfl,rfl⟩
      · have lf := Nat.pow_le_pow_right (by decide : 0 < 29) (by omega : 2 ≤ f)
        have up := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul l₀ lf) (pl.trans pi))
          ((pl.trans pq.le).trans qj)
        exact (by decide : ¬ 15*17*19^2*23*29^2*31*31 < 10^11) (up.trans_lt low)
      have lf := Nat.le_self_pow (by omega : f ≠ 0) 41
      have up := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul l₀ lf) pi)
        ((by omega : 43 ≤ q).trans qj)
      exact (by decide : ¬ 15*17*19^2*23*41*43*43 < 10^11) (up.trans_lt low)
    rw [sx]
    rcases ex with rfl|⟨rfl,rfl⟩
    · rw [pow_one, sigma_prime (by decide : Nat.Prime 19)]
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_left
      rw [mul_right_comm]
      exact dvd_mul_of_dvd_left (by decide : 30 ∣ 24*(19+1)) _
    rw [pow_one, sigma_prime (by decide : Nat.Prime 29)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 30 ∣ 29+1) _) _) _
  have gr := gq.mul hr cr (last_bound hr hk ml ms hn (by rw [eq]; exact Nat.lt_add_of_pos_right ht) sm) k
  have hu : 3*t ≤ m*r^k := by
    have upper := Nat.mul_le_mul ms.le (upper_one hr 30 (by omega) k)
    change sigma 1 m * (30 * sigma 1 (r^k)) ≤ 2 * m * (31 * r^k) at upper
    linarith only [eq,upper,Nat.zero_le (m*r^k)]
  have onum : Odd (m*r^k) := by
    unfold m core
    exact (((((((by decide : Odd 15).mul (by decide : Odd 17).pow).mul
      (by decide : Odd 19).pow).mul (by decide : Odd 23).pow).mul ox.pow).mul
        op.pow).mul oq.pow).mul or'.pow
  have dg : 24 ∣ 2*(m*r^k)+t := by
    rw [← eq,sx]
    repeat' first | exact dvd_refl _ | apply dvd_mul_of_dvd_left
  have dn : 3 ∣ m := dvd_trans (by decide : 3 ∣ 111435) gq.1
  have tri := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left dn (r^k)) 2)).mpr (dvd_trans (by decide : 3 ∣ 24) dg)
  have th := gap_excess hwrd ht hs onum (dvd_trans (by decide : 4 ∣ 24) dg) tri gr hu
  subst t
  rcases cases with rfl|⟨rfl,rfl⟩
  · have dn29 : 29 ∣ m*r^k := by
      unfold m
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : f ≠ 0)) _) _) _) _
    have large : 29 < m*r^k := lt_of_lt_of_le (by omega : 29 < m)
      (Nat.le_mul_of_pos_right m (pow_pos hr.pos k))
    apply represented_excess hwrd hs (s:={1,29}) _ (by decide +kernel)
    intro u hu'
    simp only [mem_insert,mem_singleton] at hu'
    rcases hu' with rfl|rfl
    · exact Nat.mem_properDivisors.mpr ⟨one_dvd _, (by decide : 1 < 29).trans large⟩
    exact Nat.mem_properDivisors.mpr ⟨dn29,large⟩
  have ql : 47 ≤ q := by
    by_contra! bad
    interval_cases q <;> norm_num at hq
  rw [sx] at ms eq
  exact residual hc hd he hf hi hj hk hq hr ql qr hn ms eq

end FourPrimes

open FourPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro cases xs ys h pair
  obtain ⟨_,large,higher,h31,h37,h43,h41⟩ := cases
  obtain ⟨slot,hy,hl⟩ := h
  rcases ys with _ | ⟨⟨z,e⟩,ys⟩
  · simp at hl
  rcases ys with _ | ⟨⟨x,f⟩,ys⟩
  · simp at hl
  have hlen : ys.length = 3 := by simpa using hl
  obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,rfl⟩ := List.length_eq_three.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨zl,zl',hz,oz,he,zx,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩ := hy
  obtain ⟨⟨a,u⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨v,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨w,c⟩,xs,hc,s₃,rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain ⟨⟨y,d⟩,xs,hd,s₄,rfl⟩ := List.forall₂_cons_left_iff.mp s₃
  obtain rfl := List.forall₂_nil_left_iff.mp s₄
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = v := hb.2.1
  obtain rfl : 17 = w := hc.2.1
  obtain rfl : 19 = y := hd.2.1
  obtain rfl : 1 = u := ha.2.2.2 rfl
  by_cases high : 25 ≤ z
  · exact large [(3,1),(5,b),(17,c),(19,d)] [(z,e),(x,f),(p,i),(q,j),(r,k)]
      ⟨.cons ha (.cons hb (.cons hc (.cons hd .nil))),
        ⟨high,zl',hz,oz,he,zx,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,trivial⟩,rfl⟩ pair
  have ze : z = 23 := by interval_cases z <;> norm_num at hz <;> norm_num
  subst z
  have tail : ∀ z : ℕ, z ≤ p →
      ([(p,i),(q,j),(r,k)].foldr (fun v rest cutoff =>
        cutoff ≤ v.1 ∧ 2 < v.1 ∧ v.1.Prime ∧ Odd v.1 ∧ 0 < v.2 ∧ rest (v.1 + 2))
        (fun _ : ℕ => True) z) := fun _ low =>
    ⟨low,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,trivial⟩
  have xl : 29 ≤ x := by
    by_contra! bad
    interval_cases x <;> norm_num at hx
  rcases (show 1 ≤ b from hb.2.2.1).eq_or_lt with be|b2
  · subst b
    have fixed : List.Forall₂ (fun s v =>
        Nat.Prime v.1 ∧ s.1 = v.1 ∧ s.2.1 ≤ v.2 ∧ (s.2.2 = true → s.2.1 = v.2))
        ([(3,1,true),(5,1,true),(17,1,false),(19,1,false),(23,1,false)] : List (ℕ × ℕ × Bool))
        ([(3,1),(5,1),(17,c),(19,d),(23,e)] : List (ℕ × ℕ)) :=
      .cons ha (.cons ⟨hb.1,rfl,le_rfl,fun _ => rfl⟩ (.cons hc (.cons hd
        (.cons ⟨hz,rfl,he,by simp⟩ .nil))))
    by_cases big : 43 ≤ x
    · exact h43 [(3,1),(5,1),(17,c),(19,d),(23,e)] [(x,f),(p,i),(q,j),(r,k)]
        ⟨fixed,⟨big,xl',hx,ox,hf,tail _ xp⟩,rfl⟩ pair
    have fixed' (u : ℕ) (h : u = x) : List.Forall₂ (fun s v =>
        Nat.Prime v.1 ∧ s.1 = v.1 ∧ s.2.1 ≤ v.2 ∧ (s.2.2 = true → s.2.1 = v.2))
        ([(3,1,true),(5,1,true),(17,1,false),(19,1,false),(23,1,false),(u,1,false)] : List (ℕ × ℕ × Bool))
        ([(3,1),(5,1),(17,c),(19,d),(23,e),(x,f)] : List (ℕ × ℕ)) :=
      .cons ha (.cons ⟨hb.1,rfl,le_rfl,fun _ => rfl⟩ (.cons hc (.cons hd
        (.cons ⟨hz,rfl,he,by simp⟩ (.cons ⟨hx,h,hf,by simp⟩ .nil)))))
    by_cases e31 : x = 31
    · exact h31 [(3,1),(5,1),(17,c),(19,d),(23,e),(x,f)] [(p,i),(q,j),(r,k)]
        ⟨fixed' _ e31.symm,tail _ (by omega),rfl⟩ pair
    by_cases e37 : x = 37
    · exact h37 [(3,1),(5,1),(17,c),(19,d),(23,e),(x,f)] [(p,i),(q,j),(r,k)]
        ⟨fixed' _ e37.symm,tail _ (by omega),rfl⟩ pair
    by_cases e41 : x = 41 ∧ 45 ≤ p
    · exact h41 [(3,1),(5,1),(17,c),(19,d),(23,e),(x,f)] [(p,i),(q,j),(r,k)]
        ⟨fixed' _ e41.1.symm,tail _ e41.2,rfl⟩ pair
    have rem : x = 29 ∨ x = 41 ∧ p = 43 := by
      have xe : x = 29 ∨ x = 31 ∨ x = 37 ∨ x = 41 := by
        interval_cases x <;> norm_num at hx <;> norm_num
      rcases xe with h|h|h|h
      · exact .inl h
      · exact (e31 h).elim
      · exact (e37 h).elim
      right
      refine ⟨h,?_⟩
      have up : p < 45 := by omega
      have low : 43 ≤ p := by omega
      interval_cases p <;> norm_num at hp <;> norm_num
    intro n hn hw hdef
    have hn' : n = core c d e * x^f * p^i * q^j * r^k := by
      simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
      rfl
    rw [hn'] at hn hw hdef
    exact exclude hc.2.2.1 hd.2.2.1 he hf hi hj hk hx hp hq hr ox op oq or' rem xl
      (by omega) (by omega) (by omega) (by omega) hn hw hdef
  exact higher [(3,1),(5,b),(17,c),(19,d),(23,e)] [(x,f),(p,i),(q,j),(r,k)]
    ⟨.cons ha (.cons ⟨hb.1,rfl,b2,by simp⟩ (.cons hc (.cons hd
      (.cons ⟨hz,rfl,he,by simp⟩ .nil)))),⟨xl,xl',hx,ox,hf,tail _ xp⟩,rfl⟩ pair
