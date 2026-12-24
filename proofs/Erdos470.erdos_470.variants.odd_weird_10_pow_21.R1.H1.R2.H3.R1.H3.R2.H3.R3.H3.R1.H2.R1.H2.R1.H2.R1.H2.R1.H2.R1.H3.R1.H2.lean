import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Credit: @para1lel

/-
Divisors of 16575 represent [28,13260]. To lift through the last
prime when a prefix m is small, bound its deficiency 2m-σ(m) below
by 12 via a remainder calculation. The possible excesses are then
2 and 10. In particular 17 and 53 must both be repeated. A modular
descent excludes the product of the two final powers except at five
prefix and excess pairs, where the geometric bound gives q < 134.
-/

namespace FourPrimes

open Finset ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 28 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 133) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [1,3,5], [], [], [], [13], [1,13], [15], [3,13],
    [1,3,13], [5,13], [1,5,13], [5,15], [3,5,13], [1,3,5,13], [3,5,15], [1,3,5,15], [3,5,17],
    [1,3,5,17], [], [13,15], [1,13,15], [13,17], [3,13,15], [1,3,13,15], [5,13,15], [1,5,13,15],
    [5,13,17], [3,5,13,15], [1,3,5,13,15], [3,5,13,17], [1,3,5,13,17], [3,5,15,17], [1,3,5,15,17],
    [1,3,13,25], [5,13,25], [1,5,13,25], [13,15,17], [1,13,15,17], [1,3,5,13,25], [3,13,15,17],
    [1,3,13,15,17], [5,13,15,17], [1,5,13,15,17], [13,39], [3,5,13,15,17], [1,3,5,13,15,17],
    [13,17,25], [3,13,15,25], [1,3,13,15,25], [5,13,15,25], [1,5,13,15,25], [5,13,17,25],
    [3,5,13,15,25], [1,3,5,13,15,25], [3,5,13,17,25], [1,3,5,13,17,25], [3,5,15,17,25],
    [1,3,5,15,17,25], [13,15,39], [1,13,15,39], [13,17,39], [13,15,17,25], [1,13,15,17,25],
    [5,13,15,39], [3,13,15,17,25], [1,3,13,15,17,25], [5,13,15,17,25], [1,5,13,15,17,25],
    [3,5,13,17,39], [3,5,13,15,17,25], [1,3,5,13,15,17,25], [1,3,5,15,17,39], [1,3,13,25,39],
    [5,13,25,39], [1,5,13,25,39], [13,15,17,39], [1,13,15,17,39], [1,3,5,13,25,39], [3,13,15,17,39],
    [1,3,13,15,17,39], [5,13,15,17,39], [1,5,13,15,17,39], [3,5,15,17,51], [3,5,13,15,17,39],
    [1,3,5,13,15,17,39], [13,17,25,39], [3,13,15,25,39], [1,3,13,15,25,39], [5,13,15,25,39],
    [1,5,13,15,25,39], [5,13,17,25,39], [3,5,13,15,25,39], [1,3,5,13,15,25,39], [3,5,13,17,25,39],
    [1,3,5,13,17,25,39], [3,5,15,17,25,39], [1,3,5,15,17,25,39], [13,17,25,51], [3,13,15,25,51],
    [1,3,13,15,25,51], [13,15,17,25,39], [1,13,15,17,25,39], [5,13,17,25,51], [3,13,15,17,25,39],
    [1,3,13,15,17,25,39], [5,13,15,17,25,39], [1,5,13,15,17,25,39], [3,5,15,17,25,51],
    [3,5,13,15,17,25,39], [1,3,5,13,15,17,25,39], [1,13,15,39,51], [13,17,39,51], [13,15,17,25,51],
    [1,13,15,17,25,51], [5,13,15,39,51], [3,13,15,17,25,51], [1,3,13,15,17,25,51], [5,13,15,17,25,51],
    [1,5,13,15,17,25,51], [3,5,13,17,39,51], [3,5,13,15,17,25,51], [1,3,5,13,15,17,25,51],
    [1,3,5,15,17,39,51], [1,3,13,25,39,51]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 132) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 10 ∧ t ≠ 11 ∧ t ≠ 12 ∧ t ≠ 27) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 16575 ∧ d ≤ 51) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 133, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 10 ∧ i.val ≠ 11 ∧ i.val ≠ 12 ∧ i.val ≠ 27) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 16575 ∧ d ≤ 51) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 133 := ⟨t, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i hg
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]

private lemma extend {m cap hi : ℕ} (h : Limited m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 27 ≤ hi) : Limited m a (hi + a) := by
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
  ∀ t : ℕ, 28 ≤ t → t ≤ hi → Represents m t

private lemma base_cover : Covers 16575 13260 := by
  have h : Limited 16575 51 132 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 65 (by decide)
  have h := extend h 75 (by decide)
  have h := extend h 85 (by decide)
  have h := extend h 195 (by decide)
  have h := extend h 221 (by decide)
  have h := extend h 255 (by decide)
  have h := extend h 325 (by decide)
  have h := extend h 425 (by decide)
  have h := extend h 663 (by decide)
  have h := extend h 975 (by decide)
  have h := extend h 1105 (by decide)
  have h := extend h 1275 (by decide)
  have h := extend h 3315 (by decide)
  have h := extend h 5525 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 16575 ∣ m) (ht : t ≤ 132) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 10 ∧ t ≠ 11 ∧ t ≠ 12 ∧ t ≠ 27) :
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

private lemma digits5 : Digits 5 663 := by
  let f : Fin 5 → List ℕ := fun i =>
    [[], [1], [1,3,13], [3], [1,3]][i.val]!
  have h : ∀ i : Fin 5, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 663) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 5 = i.val := by decide +kernel
  intro t
  let i : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits13 : Digits 13 1275 := by
  let f : Fin 13 → List ℕ := fun i =>
    [[], [1], [15], [3], [1,3], [5], [1,5], [5,15], [3,5], [1,3,5], [3,5,15], [1,3,5,15], [3,5,17]][i.val]!
  have h : ∀ i : Fin 13, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 1275) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 13 = i.val := by decide +kernel
  intro t
  let i : Fin 13 := ⟨t % 13, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits17 : Digits 17 975 := by
  let f : Fin 17 → List ℕ := fun i =>
    [[], [1], [1,5,13], [3], [1,3], [5], [1,5], [1,3,5,15], [3,5], [1,3,5], [1,5,13,25], [13,15],
    [1,13,15], [13], [1,13], [15], [3,13]][i.val]!
  have h : ∀ i : Fin 17, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 975) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 17 = i.val := by decide +kernel
  intro t
  let i : Fin 17 := ⟨t % 17, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 28*p + 73 ≤ hi) (e : ℕ) :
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
    have low : 28 ≤ u := Nat.le_of_mul_le_mul_left (by rw [mul_comm p 28]; omega) hp
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    rw [← ht]
    exact combine hp (dvd_mul_of_dvd_left hv _) hvp ds (ih u low high)

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 16575 ∣ m)
    (hp : 0 < p) (hm' : ¬ p ∣ m) (hl : 4*p + 28 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    let u := (t-28)/p
    let d := (t-28)%p + 28
    have hd : d < p+28 := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
    have ld : 28 ≤ d := by unfold d; omega
    have ht : d + p*u = t := by
      unfold d u
      have := Nat.mod_add_div (t-28) p
      omega
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 7 ∧ w ≠ 10 ∧ w ≠ 11 ∧ w ≠ 12 ∧ w ≠ 27) :
        Represents (m*p^e) w := by
      by_cases low : 28 ≤ w
      · exact ih w low (hw.trans high)
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 7 ∧ u ≠ 10 ∧ u ≠ 11 ∧ u ≠ 12 ∧ u ≠ 27
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · let a := if u ≤ 7 ∨ u = 27 then 1 else u-9
      have ha : a ≤ 3 ∧ a ≤ u := by unfold a; split <;> omega
      have he : d + p*a + p*(u-a) = t := by
        rw [add_assoc, ← mul_add, Nat.add_sub_of_le ha.2]
        exact ht
      have hpa : p*a ≤ p*3 := Nat.mul_le_mul_left _ ha.1
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d+p*a) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by unfold a; split <;> omega))

private def Good (m : ℕ) := 16575 ∣ m ∧ ∃ hi, Covers m hi ∧ 5 * hi = 4 * m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 5*(4*p + 28) ≤ 4*m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he, mul_assoc]

private def core (b c d : ℕ) := 3*5^b*13^c*17^d

private lemma prefix_good {b c d : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    Good (core b c d) := by
  have h₁ := scale_initial base_cover (by decide : 0 < 5) digits5 (by decide) (by decide)
    (by decide) (b-2)
  have h₂ := scale_initial h₁ (by decide : 0 < 13) digits13 (dvd_mul_of_dvd_left (by decide) _)
    (by decide) (le_trans (by decide : 28*13+73 ≤ 13260) (Nat.le_mul_of_pos_right _ (by positivity))) (c-1)
  have h₃ := scale_initial h₂ (by decide : 0 < 17) digits17
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) (by decide)
    (le_trans (by decide : 28*17+73 ≤ 13260) (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
      (Nat.le_mul_of_pos_right _ (by positivity)))) (d-1)
  have hm : 16575 * 5^(b-2) * 13^(c-1) * 17^(d-1) = core b c d := by
    have h₅ : 5^b = 5^2*5^(b-2) := by rw [← pow_add, Nat.add_sub_of_le hb]
    have h₁₇ : 13^c = 13^1*13^(c-1) := by rw [← pow_add, Nat.add_sub_of_le hc]
    have h₂₃ : 17^d = 17^1*17^(d-1) := by rw [← pow_add, Nat.add_sub_of_le hd]
    unfold core
    rw [h₅,h₁₇,h₂₃]; ring
  rw [hm] at h₃
  refine ⟨?_,_,h₃,by rw [← hm]; ring⟩
  rw [← hm]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 17 < p) (b c d : ℕ) :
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
    4*sigma 1 (5^b)*sigma 1 (13^c)*sigma 1 (17^d) := by
  have cp : (3*5^b).Coprime (13^c) := ((by decide : Nat.Coprime 3 13).mul_left
    ((by decide : Nat.Coprime 5 13).pow_left b)).pow_right c
  have cq : (3*5^b*13^c).Coprime (17^d) := (((by decide : Nat.Coprime 3 17).mul_left
    ((by decide : Nat.Coprime 5 17).pow_left b)).mul_left
      ((by decide : Nat.Coprime 13 17).pow_left c)).pow_right d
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

private def X := [53]
private def P := [31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]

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

private def short (a b : ℕ) : Bool :=
  decide (2*a ≤ b) ||
    (decide ((a < 30000000 → b*10000^2 ≤ 2*a*9999^2) ∧ 11 ≤ (b+11) % (2*a-b)) &&
      (decide (10^11 ≤ a*29^2) || (List.range 85).all (fun q =>
        decide (29 ≤ q → b*(q^2+q+1) < 2*(a*q^2) → b*(q^2+q+1)+12 ≤ 2*(a*q^2)))))

private def shortTest :=
  powers (10^11) 3 5 2 5 (13*17*29^3) 3 4 fun a b =>
    powers (10^11) 3 13 1 3 (17*29^3) a b fun a b =>
      powers (10^11) 3 17 1 2 (29^3) a b fun a b =>
        primes (10^11) 3 28 1 2 X (29^2) a b fun x a b =>
          primes (10^11) 3 x 1 2 P 29 a b fun _ a b => short a b

private lemma short_ok : shortTest = true := by decide +kernel

private def residual (p a b : ℕ) : Bool :=
  decide (2*a ≤ b) || [2,10].all fun t =>
    smallmod b (10^21/a) 32 b (2*a) 0 t ||
      (decide (b*134^2 ≤ 2*a*133^2) &&
       primes (10^21) 0 p 1 6 P 29 a b fun _ a b => smallmod b (10^21/a) 32 b (2*a) 0 t)

private def certificate :=
  powers (10^21) 0 5 2 13 (13*289*841*29*29*29) 3 4 fun a b =>
    powers (10^21) 0 13 1 8 (289*841*29*29*29) a b fun a b =>
      powers (10^21) 0 17 2 8 (841*29*29*29) a b fun a b =>
        primes (10^21) 0 28 2 7 X (29^3) a b fun x a b =>
          primes (10^21) 0 x 1 6 P (29^2) a b residual

private lemma checked : certificate = true := by decide +kernel

private lemma ratio {b c d x p q r f i j k u v w z α β γ δ : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ux : u+1 ≤ x) (vp : v+1 ≤ p) (wq : w+1 ≤ q) (zr : z+1 ≤ r)
    (ub : α*sigma 1 (13^c) ≤ β*13^c) (uc : γ*sigma 1 (17^d) ≤ δ*17^d)
    (coef : 4*5*β*δ*(u+1)*(v+1)*(w+1)*(z+1) ≤ 2*3*4*α*γ*u*v*w*z)
    (pos : 0 < α*γ*u*v*w*z)
    (ab : 2*(core b c d*x^f*p^i*q^j*r^k) <
      sigma 1 (core b c d)*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) : False := by
  rw [sigma_core] at ab
  unfold core at ab
  have up := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (upper_one (by decide : Nat.Prime 5) 4 (by decide) b) ub) uc)
    (upper_one hx u ux f)) (upper_one hp v vp i)) (upper_one hq w wq j)) (upper_one hr z zr k)
  have lo := Nat.mul_lt_mul_of_pos_left ab (Nat.mul_pos (by decide : 0 < 4) pos)
  linarith only [up, lo, Nat.mul_le_mul_right (5^b*13^c*17^d*x^f*p^i*q^j*r^k) coef]

private lemma p_mem {p : ℕ} (hp : p.Prime) (pl : 29 < p) (pu : p < 134) : p ∈ P := by
  have h : ∀ v : Fin 134, 29 < v.val → v.val.Prime → v.val ∈ P := by decide +kernel
  exact h ⟨p,pu⟩ pl hp

private lemma upper_p {b c d x p q r f i j k : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 53 ≤ x) (pq : p < q) (qr : q < r)
    (ab : 2*(core b c d*x^f*p^i*q^j*r^k) <
      sigma 1 (core b c d)*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) : p < 134 := by
  by_contra! bad
  exact ratio (u:=52) (v:=133) (w:=133) (z:=133) hx hp hq hr xl bad (by omega) (by omega)
    (upper_one (by decide : Nat.Prime 13) 12 (by decide) c)
    (upper_one (by decide : Nat.Prime 17) 16 (by decide) d) (by decide) (by decide) ab

private lemma upper_two {a b q r j k v : ℕ} (hq : q.Prime) (hr : r.Prime)
    (qr : q < r) (hv : 0 < v) (coef : b*(v+1)^2 ≤ 2*a*v^2)
    (ab : 2*(a*q^j*r^k) < b*sigma 1 (q^j)*sigma 1 (r^k)) : q < v+1 := by
  by_contra! bad
  have lu := Nat.mul_le_mul (upper_one hq v bad j) (upper_one hr v (by omega) k)
  have la := Nat.mul_lt_mul_of_pos_left ab (pow_pos hv 2)
  linarith only [la,Nat.mul_le_mul_left b lu,Nat.mul_le_mul_right (q^j*r^k) coef]

private lemma mod_gap {b a q : ℕ} (lt : b < 2*a)
    (h : 11 ≤ (b+11) % (2*a-b)) (hs : b*(q+1) < 2*(a*q)) : b*(q+1)+12 ≤ 2*(a*q) := by
  have hm := Nat.mod_add_div (b+11) (2*a-b)
  have low : b < (2*a-b)*q := by
    rw [Nat.sub_mul]
    rw [mul_add,mul_one,← mul_assoc 2] at hs
    omega
  have gt : (b+11)/(2*a-b) < q := by
    by_contra! bad
    have := Nat.mul_le_mul_left (2*a-b) bad
    omega
  have hh := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*a-b)).mp gt
  rw [mul_comm q, Nat.sub_mul] at hh
  rw [mul_add,mul_one]
  rw [← mul_assoc 2]
  omega

private lemma step_bounds {a b q r j k : ℕ}
    (l : 16575*29*29 ≤ a) (hq : q.Prime) (hr : r.Prime)
    (ql : 29 ≤ q) (qr : q < r) (hj : 0 < j) (hk : 0 < k)
    (hn : a*q^j*r^k < 10^21) (lt : b < 2*a)
    (lf : b*sigma 1 (q^j) < 2*(a*q^j))
    (ab : 2*(a*q^j*r^k) < b*sigma 1 (q^j)*sigma 1 (r^k))
    (checked : a*29 < 10^11 → short a b = true) :
    5*(4*q+28) ≤ 4*a ∧ 5*(4*r+28) ≤ 4*(a*q^j) := by
  have lj := Nat.le_self_pow hj.ne' q
  have lk := Nat.le_self_pow hk.ne' r
  have aux (sm : a*29 < 10^11) := by
    have t := checked sm
    unfold short at t
    rw [Bool.or_eq_true,decide_eq_true_eq] at t
    have h := t.resolve_left lt.not_ge
    rw [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,decide_eq_true_eq] at h
    exact h
  constructor
  · by_cases lo : a < 30000000
    · have uq := upper_two (v:=9999) hq hr qr (by decide) ((aux (by omega)).1.1 lo) ab
      omega
    have uq : q < 5900000 := by
      by_contra! bad
      exact (by decide : ¬30000000*5900000*5900000 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (le_of_not_gt lo) (bad.trans lj))
          ((bad.trans qr.le).trans lk)) hn)
    omega
  by_cases big : 10^11 ≤ a*q^j
  · have ur : r < 10^10 := by
      by_contra! bad
      exact (by decide : ¬10^11*10^10 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul big (bad.trans lk)) hn)
    omega
  have h := aux (lt_of_le_of_lt (Nat.mul_le_mul_left _ (ql.trans lj)) (lt_of_not_ge big))
  have gap : b*sigma 1 (q^j)+12 ≤ 2*(a*q^j) := by
    rcases (show 1 ≤ j from hj).eq_or_lt with rfl|hj'
    · rw [pow_one,sigma_prime hq] at lf ⊢
      exact mod_gap lt h.1.2 lf
    have sq : j = 2 := by
      by_contra! bad
      have low : 29^3 ≤ q^j := le_trans (Nat.pow_le_pow_left ql 3)
        (Nat.pow_le_pow_right hq.pos (by omega))
      exact big (le_trans (by decide : 10^11 ≤ 16575*29*29*29^3) (Nat.mul_le_mul l low))
    subst j
    have uq : q < 85 := by
      by_contra! bad
      exact big (le_trans (by decide : 10^11 ≤ 16575*29*29*85^2)
        (Nat.mul_le_mul l (Nat.pow_le_pow_left bad 2)))
    have table := h.2.resolve_left (fun hg => big (le_trans hg
      (Nat.mul_le_mul_left a (Nat.pow_le_pow_left ql 2))))
    have test := List.all_eq_true.mp table q (List.mem_range.mpr uq)
    rw [decide_eq_true_eq] at test
    have he : sigma 1 (q^2) = q^2+q+1 := by
      rw [sigma_one_apply_prime_pow hq]
      norm_num [sum_range_succ]; ring
    rw [he] at lf ⊢
    exact test ql lf
  have upper := upper_one hr (r-1) (by have := hr.one_lt; omega) k
  have lo := Nat.mul_lt_mul_of_pos_left ab (Nat.sub_pos_of_lt hr.one_lt)
  have eq : r-1+1 = r := Nat.sub_add_cancel hr.one_le
  rw [eq] at upper
  have lr : 12*r < 2*(a*q^j) := by
    apply Nat.lt_of_mul_lt_mul_right (a := r^k)
    rw [show (r-1)*(2*(a*q^j*r^k)) = r*(2*(a*q^j*r^k))-2*(a*q^j*r^k) by rw [Nat.sub_mul,one_mul]] at lo
    have part := Nat.mul_le_mul_left (b*sigma 1 (q^j)) upper
    have pos : 2*(a*q^j*r^k) ≤ r*(2*(a*q^j*r^k)) := Nat.le_mul_of_pos_left _ hr.pos
    have l' : r*(2*(a*q^j*r^k)) < (r-1)*(b*sigma 1 (q^j)*sigma 1 (r^k))+2*(a*q^j*r^k) := by omega
    linarith only [l',part,Nat.mul_le_mul_right (r*r^k) gap]
  have large := Nat.mul_le_mul l (ql.trans lj)
  omega

private lemma traverse_short {b c d x p f i : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (hf : 0 < f) (hi : 0 < i)
    (hx : x.Prime) (hp : p.Prime) (xl : 29 ≤ x) (xp : x < p) (mx : x ∈ X) (mp : p ∈ P)
    (hn : core b c d*x^f*p^i*29 < 10^11) :
    short (core b c d*x^f*p^i) (4*sigma 1 (5^b)*sigma 1 (13^c)*sigma 1 (17^d)*sigma 1 (x^f)*sigma 1 (p^i)) = true := by
  have lb : 25 ≤ 5^b := Nat.pow_le_pow_right (by decide : 0 < 5) hb
  have lc : 13 ≤ 13^c := Nat.le_self_pow (by omega) _
  have ld : 17 ≤ 17^d := Nat.le_self_pow (by omega) _
  have lf : 29 ≤ x^f := xl.trans (Nat.le_self_pow hf.ne' _)
  have li : 29 ≤ p^i := le_trans (by omega : 29 ≤ p) (Nat.le_self_pow hi.ne' _)
  unfold core at hn
  have sb : 3*5^b*(13*17*29*29*29) < 10^11 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) (le_refl (5^b))) lc) ld) lf) li) (le_refl 29)) hn
    simpa only [mul_assoc] using h
  have ub : b ≤ 5 := by
    by_contra! hg
    have step : 5^6 ≤ 5^b :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 5) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*5^(6)*13*17*29*29*29 < 10^11) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) step) lc) ld) lf) li) (le_refl 29)) hn)
  have sc : 3*5^b*13^c*(17*29*29*29) < 10^11 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) (le_refl (5^b))) (le_refl (13^c))) ld) lf) li) (le_refl 29)) hn
    simpa only [mul_assoc] using h
  have uc : c ≤ 3 := by
    by_contra! hg
    have step : 13^4 ≤ 13^c :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 13) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*25*13^(4)*17*29*29*29 < 10^11) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) lb) step) ld) lf) li) (le_refl 29)) hn)
  have sd : 3*5^b*13^c*17^d*(29*29*29) < 10^11 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) (le_refl (5^b))) (le_refl (13^c))) (le_refl (17^d))) lf) li) (le_refl 29)) hn
    simpa only [mul_assoc] using h
  have ud : d ≤ 2 := by
    by_contra! hg
    have step : 17^3 ≤ 17^d :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 17) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*25*13*17^(3)*29*29*29 < 10^11) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) lb) lc) step) lf) li) (le_refl 29)) hn)
  have sf : 3*5^b*13^c*17^d*x^f*(29*29) < 10^11 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) (le_refl (5^b))) (le_refl (13^c))) (le_refl (17^d))) (le_refl (x^f))) li) (le_refl 29)) hn
    simpa only [mul_assoc] using h
  have uf : f ≤ 2 := by
    by_contra! hg
    have step : 29^3 ≤ x^f :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 29) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*25*13*17*29^(3)*29*29 < 10^11) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) lb) lc) ld) step) li) (le_refl 29)) hn)
  have si : 3*5^b*13^c*17^d*x^f*p^i*(29) < 10^11 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) (le_refl (5^b))) (le_refl (13^c))) (le_refl (17^d))) (le_refl (x^f))) (le_refl (p^i))) (le_refl 29)) hn
    simpa only [mul_assoc] using h
  have ui : i ≤ 2 := by
    by_contra! hg
    have step : 29^3 ≤ p^i :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 29) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*25*13*17*29*29^(3)*29 < 10^11) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) lb) lc) ld) lf) step) (le_refl 29)) hn)
  have h₁ := use_power short_ok (by decide : Nat.Prime 5) hb ub sb (by omega)
  have h₂ := use_power h₁ (by decide : Nat.Prime 13) hc uc sc (by omega)
  have h₃ := use_power h₂ (by decide : Nat.Prime 17) hd ud sd (by omega)
  have h₄ := use_prime h₃ hx (by omega) mx hf uf sf (by omega)
  exact use_prime h₄ hp xp mp hi ui si (by omega)

private lemma finish {a b p q r j k t : ℕ}
    (hc : residual p a b = true) (ha : 0 < a) (lt : b < 2*a)
    (hn : a*q^j*r^k < 10^21) (ht : t = 2 ∨ t = 10)
    (hq : q.Prime) (hr : r.Prime) (pl : 29 ≤ p) (pq : p < q) (qr : q < r)
    (hj : 0 < j) (uj : j ≤ 6) (sj : a*q^j*29 < 10^21) (ndj : sigma 1 (q^j) % 3 ≠ 0)
    (eq : b*sigma 1 (q^j)*sigma 1 (r^k) = 2*(a*q^j*r^k)+t) : False := by
  have mt : t ∈ ([2,10] : List ℕ) := by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact ht
  rw [residual,Bool.or_eq_true,decide_eq_true_eq] at hc
  have h := List.all_eq_true.mp (hc.resolve_left lt.not_ge) t mt
  have hb : 0 < b := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,zero_mul,zero_mul] at eq
    omega
  rw [Bool.or_eq_true] at h
  rcases h with good|more
  · have size : q^j*r^k ≤ 10^21/a := by
      rw [Nat.le_div_iff_mul_le ha,mul_comm,← mul_assoc]
      exact hn.le
    have hu : b ∣ b*(q^j*r^k)+0 := by rw [add_zero]; exact dvd_mul_right _ _
    have hv : b ∣ 2*a*(q^j*r^k)+t := by
      rw [mul_assoc 2,← mul_assoc a,← eq]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact smallmod_sound hb size _ _ _ _ _ hu hv good
  rw [Bool.and_eq_true,decide_eq_true_eq] at more
  have uq := upper_two (v:=133) hq hr qr (by decide) more.1 (by rw [eq]; omega)
  have mem := p_mem hq (by omega) (by omega)
  have check := use_prime more.2 hq pq mem hj uj sj ndj
  have ha' := Nat.mul_pos ha (pow_pos hq.pos j)
  have hb' : 0 < b*sigma 1 (q^j) := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,zero_mul] at eq
    omega
  have size : r^k ≤ 10^21/(a*q^j) := by
    rw [Nat.le_div_iff_mul_le ha',mul_comm]
    exact hn.le
  have hu : b*sigma 1 (q^j) ∣ b*sigma 1 (q^j)*r^k+0 := by rw [add_zero]; exact dvd_mul_right _ _
  have hv : b*sigma 1 (q^j) ∣ 2*(a*q^j)*r^k+t := by
    rw [mul_assoc 2,← eq]
    exact dvd_mul_right _ _
  exact smallmod_sound hb' size _ _ _ _ _ hu hv check

private lemma traverse {b c d x p q r f i j k t : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 29 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (mx : x ∈ X) (mp : p ∈ P) (hn : core b c d*x^f*p^i*q^j*r^k < 10^21)
    (lt : 4*sigma 1 (5^b)*sigma 1 (13^c)*sigma 1 (17^d)*sigma 1 (x^f)*sigma 1 (p^i) < 2*(core b c d*x^f*p^i))
    (gap : t = 2 ∨ t = 10)
    (eq : 4*sigma 1 (5^b)*sigma 1 (13^c)*sigma 1 (17^d)*sigma 1 (x^f)*sigma 1 (p^i)*
      sigma 1 (q^j)*sigma 1 (r^k) = 2*(core b c d*x^f*p^i*q^j*r^k)+t) : False := by
  have dn : 3 ∣ core b c d*x^f*p^i*q^j*r^k := by
    unfold core
    repeat' first | exact dvd_refl _ | apply dvd_mul_of_dvd_left
  have nd : ¬3 ∣ 4*sigma 1 (5^b)*sigma 1 (13^c)*sigma 1 (17^d)*sigma 1 (x^f)*sigma 1 (p^i)*
      sigma 1 (q^j)*sigma 1 (r^k) := by
    rw [eq,Nat.dvd_add_right (dvd_mul_of_dvd_right dn 2)]
    omega
  simp only [(by decide : Nat.Prime 3).dvd_mul,not_or] at nd
  simp only [Nat.dvd_iff_mod_eq_zero] at nd
  obtain ⟨⟨⟨⟨⟨⟨⟨_,ndb⟩,ndc⟩,ndd⟩,ndf⟩,ndi⟩,ndj⟩,_⟩ := nd
  have d2 : 2 ≤ d := by
    by_contra! small
    rw [show d=1 by omega,pow_one,sigma_prime (by decide : Nat.Prime 17)] at ndd
    exact ndd (by decide)
  have f2 : 2 ≤ f := by
    by_contra! small
    rw [show f=1 by omega,pow_one,sigma_prime hx] at ndf
    have h : ∀ u ∈ X, (u+1)%3 = 0 := by decide
    exact ndf (h x mx)
  have lb : 25 ≤ 5^b := Nat.pow_le_pow_right (by decide : 0 < 5) hb
  have lc : 13 ≤ 13^c := Nat.le_self_pow (by omega) _
  have ld : 289 ≤ 17^d := Nat.pow_le_pow_right (by decide : 0 < 17) d2
  have lf : 841 ≤ x^f := le_trans (Nat.pow_le_pow_left xl 2) (Nat.pow_le_pow_right hx.pos f2)
  have li : 29 ≤ p^i := le_trans (by omega : 29 ≤ p) (Nat.le_self_pow hi.ne' _)
  have lj : 29 ≤ q^j := le_trans (by omega : 29 ≤ q) (Nat.le_self_pow hj.ne' _)
  have lk : 29 ≤ r^k := le_trans (by omega : 29 ≤ r) (Nat.le_self_pow hk.ne' _)
  unfold core at hn
  have sb : 3*5^b*(13*289*841*29*29*29) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) (le_refl (5^b))) lc) ld) lf) li) lj) lk) hn
    simpa only [mul_assoc] using h
  have ub : b ≤ 13 := by
    by_contra! hg
    have step : 5^14 ≤ 5^b :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 5) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*5^(14)*13*289*841*29*29*29 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) step) lc) ld) lf) li) lj) lk) hn)
  have sc : 3*5^b*13^c*(289*841*29*29*29) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) (le_refl (5^b))) (le_refl (13^c))) ld) lf) li) lj) lk) hn
    simpa only [mul_assoc] using h
  have uc : c ≤ 8 := by
    by_contra! hg
    have step : 13^9 ≤ 13^c :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 13) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*25*13^(9)*289*841*29*29*29 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) lb) step) ld) lf) li) lj) lk) hn)
  have sd : 3*5^b*13^c*17^d*(841*29*29*29) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) (le_refl (5^b))) (le_refl (13^c))) (le_refl (17^d))) lf) li) lj) lk) hn
    simpa only [mul_assoc] using h
  have ud : d ≤ 8 := by
    by_contra! hg
    have step : 17^9 ≤ 17^d :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 17) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*25*13*17^(9)*841*29*29*29 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) lb) lc) step) lf) li) lj) lk) hn)
  have sf : 3*5^b*13^c*17^d*x^f*(29*29*29) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) (le_refl (5^b))) (le_refl (13^c))) (le_refl (17^d))) (le_refl (x^f))) li) lj) lk) hn
    simpa only [mul_assoc] using h
  have uf : f ≤ 7 := by
    by_contra! hg
    have step : 29^8 ≤ x^f :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 29) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*25*13*289*29^(8)*29*29*29 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) lb) lc) ld) step) li) lj) lk) hn)
  have si : 3*5^b*13^c*17^d*x^f*p^i*(29*29) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) (le_refl (5^b))) (le_refl (13^c))) (le_refl (17^d))) (le_refl (x^f))) (le_refl (p^i))) lj) lk) hn
    simpa only [mul_assoc] using h
  have ui : i ≤ 6 := by
    by_contra! hg
    have step : 29^7 ≤ p^i :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 29) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*25*13*289*841*29^(7)*29*29 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) lb) lc) ld) lf) step) lj) lk) hn)
  have sj : 3*5^b*13^c*17^d*x^f*p^i*q^j*(29) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) (le_refl (5^b))) (le_refl (13^c))) (le_refl (17^d))) (le_refl (x^f))) (le_refl (p^i))) (le_refl (q^j))) lk) hn
    simpa only [mul_assoc] using h
  have uj : j ≤ 6 := by
    by_contra! hg
    have step : 29^7 ≤ q^j :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 29) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*25*13*289*841*29*29^(7)*29 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) lb) lc) ld) lf) li) step) lk) hn)
  have h₁ := use_power checked (by decide : Nat.Prime 5) hb ub sb ndb
  have h₂ := use_power h₁ (by decide : Nat.Prime 13) hc uc sc ndc
  have h₃ := use_power h₂ (by decide : Nat.Prime 17) d2 ud sd ndd
  have h₄ := use_prime h₃ hx (by omega) mx f2 uf sf ndf
  have h₅ := use_prime h₄ hp xp mp hi ui si ndi
  exact finish h₅ (by have := hx.pos; have := hp.pos; positivity) lt hn gap hq hr
    (by omega) pq qr hj uj sj ndj eq

private lemma gap_excess {n t : ℕ} (hwrd : n.Weird) (ht : 0 < t)
    (hs : sigma 1 n = 2*n+t) (onum : Odd n) (dg : 4 ∣ 2*n+t)
    (gr : Good n) (hu : 3*t ≤ n) : t = 2 ∨ t = 10 := by
  have residue : t % 4 = 2 := by
    obtain ⟨w,hw⟩ := onum
    omega
  clear onum dg
  by_contra! exc
  have hrep : Represents n t := by
    by_cases ge : 28 ≤ t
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

private lemma exclude {b c d x p q r f i j k : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 53 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (mx : x ∈ X)
    (hn : core b c d * x^f * p^i * q^j * r^k < 10^21)
    (hwrd : (core b c d * x^f * p^i * q^j * r^k).Weird)
    (hdef : ∀ u ∈ (core b c d * x^f * p^i * q^j * r^k).properDivisors, u.Deficient) : False := by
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
  let m := core b c d * x^f * p^i * q^j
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
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)] at all
  have pu := upper_p (b:=b) (c:=c) (d:=d) (f:=f) (i:=i) (j:=j) (k:=k)
    hx hp hq hr xl pq qr (by rw [all]; omega)
  have xl29 : 29 ≤ x := by omega
  have mem := p_mem hp (by omega) pu
  have g := prefix_good hb hc hd
  have lm := Nat.le_of_dvd (by unfold core; positivity) g.1
  have gx := g.mul hx cx (by omega) f
  have lp := Nat.le_of_dvd (by unfold core; have := hx.pos; positivity) gx.1
  have gp := gx.mul hp cp (by omega) i
  have l : 16575*29*29 ≤ core b c d*x^f*p^i :=
    Nat.mul_le_mul (Nat.mul_le_mul lm (xl29.trans (Nat.le_self_pow hf.ne' _)))
      (le_trans (by omega : 29 ≤ p) (Nat.le_self_pow hi.ne' _))
  have mp : 0 < core b c d*x^f*p^i := lt_of_lt_of_le (by decide) l
  have mq := Nat.mul_pos mp (pow_pos hq.pos j)
  have ltq := lt_mul_of_one_lt_right mp (hq.one_lt.trans_le (Nat.le_self_pow hj.ne' q))
  have ltr := lt_mul_of_one_lt_right mq (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r))
  have ms := deficient_bound hdef (dvd_mul_right m (r^k)) ltr
  have ls := deficient_bound hdef (dvd_mul_of_dvd_left (dvd_mul_right _ (q^j)) _) (ltq.trans ltr)
  unfold m at ms
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f), sigma_core] at ms
  rw [isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f), sigma_core] at ls
  rw [sigma_core] at all
  obtain ⟨bq,br⟩ := step_bounds l hq hr (by omega) qr hj hk hn ls ms (by rw [all]; omega)
    (traverse_short hb hc hd hf hi hx hp xl29 xp mx mem)
  have gq := gp.mul hq cq bq j
  have gr : Good (m*r^k) := gq.mul hr cr br k
  have hu : 3*t ≤ m*r^k := by
    have upper := Nat.mul_le_mul (deficient_bound hdef (dvd_mul_right m (r^k)) ltr).le
      (upper_one hr 28 (by omega) k)
    change sigma 1 m * (28 * sigma 1 (r^k)) ≤ 2 * m * (29 * r^k) at upper
    change sigma 1 m * sigma 1 (r^k) = 2*(m*r^k)+t at eq
    linarith only [eq,upper,Nat.zero_le (m*r^k)]
  have onum : Odd (m*r^k) := by
    unfold m core
    exact (((((((by decide : Odd 3).mul (by decide : Odd 5).pow).mul
      (by decide : Odd 13).pow).mul (by decide : Odd 17).pow).mul ox.pow).mul op.pow).mul oq.pow).mul or'.pow
  have dg : 4 ∣ 2*(m*r^k)+t := by
    unfold m
    rw [← all]
    repeat' first | exact dvd_refl _ | apply dvd_mul_of_dvd_left
  have gaps := gap_excess hwrd ht hs onum dg gr hu
  exact traverse hb hc hd hf hi hj hk hx hp hq hr xl29 xp pq qr mx mem hn ls gaps all

end FourPrimes

open FourPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro xs ys h _
  obtain ⟨slot,hy,hl⟩ := h
  obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,rfl⟩ := List.length_eq_three.mp hl
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩ := hy
  obtain ⟨⟨a,u⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨v,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨w,c⟩,xs,hc,s₃,rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain ⟨⟨y,d⟩,xs,hd,s₄,rfl⟩ := List.forall₂_cons_left_iff.mp s₃
  obtain ⟨⟨x,f⟩,xs,hx,s₅,rfl⟩ := List.forall₂_cons_left_iff.mp s₄
  obtain rfl := List.forall₂_nil_left_iff.mp s₅
  obtain rfl : 53 = x := hx.2.1
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = v := hb.2.1
  obtain rfl : 13 = w := hc.2.1
  obtain rfl : 17 = y := hd.2.1
  obtain rfl : 1 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = core b c d * 53^f * p^i * q^j * r^k := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude (x:=53) (f:=f) hb.2.2.1 hc.2.2.1 hd.2.2.1 hx.2.2.1 hi hj hk hx.1 hp hq hr
    (by decide) op oq or' (by decide)
    (by omega) (by omega) (by omega) (by decide) hn hw hdef
