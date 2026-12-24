import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @para1lel

/-
The divisors of 24225 represent [15,19950]. Lift through 23 and all
four free prime powers, using deficiency of 557175·x·p·q and cubic
AM–GM to get xpq ≥ 72³. The possible excesses 2, 10 or 14 force the
squares of 17 and 23. At each prefix a through the first free prime,
try to exclude σ(a) ∣ 2az+t where z consists of the final three powers.
If this does not suffice, deficiency and abundance bound the second
free prime by 306 and allow a second application of the descent.
-/

namespace FourPrimes

open Finset ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 15 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 122) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [1,3,5], [], [], [], [], [], [15], [1,15], [17],
    [3,15], [1,3,15], [5,15], [1,5,15], [5,17], [3,5,15], [1,3,5,15], [3,5,17], [1,3,5,17], [3,5,19],
    [1,3,5,19], [1,3,25], [5,25], [1,5,25], [15,17], [1,15,17], [15,19], [3,15,17], [1,3,15,17],
    [5,15,17], [1,5,15,17], [5,15,19], [3,5,15,17], [1,3,5,15,17], [3,5,15,19], [1,3,5,15,19],
    [3,5,17,19], [1,3,5,17,19], [1,5,15,25], [5,17,25], [3,5,15,25], [1,3,5,15,25], [3,5,17,25],
    [15,17,19], [1,15,17,19], [1,3,5,19,25], [3,15,17,19], [1,3,15,17,19], [5,15,17,19],
    [1,5,15,17,19], [1,15,17,25], [3,5,15,17,19], [1,3,5,15,17,19], [1,3,15,17,25], [5,15,17,25],
    [1,5,15,17,25], [5,15,19,25], [3,5,15,17,25], [1,3,5,15,17,25], [3,5,15,19,25], [1,3,5,15,19,25],
    [3,5,17,19,25], [1,3,5,17,19,25], [5,15,51], [1,5,15,51], [5,17,51], [3,5,15,51], [1,3,5,15,51],
    [15,17,19,25], [1,15,17,19,25], [3,5,19,51], [3,15,17,19,25], [1,3,15,17,19,25], [5,15,17,19,25],
    [1,5,15,17,19,25], [15,17,51], [3,5,15,17,19,25], [1,3,5,15,17,19,25], [3,15,17,51],
    [1,3,15,17,51], [5,15,17,51], [1,5,15,17,51], [5,15,19,51], [3,5,15,17,51], [1,3,5,15,17,51],
    [3,5,15,19,51], [1,3,5,15,19,51], [3,5,17,19,51], [1,3,5,17,19,51], [1,5,15,25,51], [5,17,25,51],
    [3,5,15,25,51], [1,3,5,15,25,51], [3,5,17,25,51], [15,17,19,51], [1,15,17,19,51], [1,3,5,19,25,51],
    [3,15,17,19,51], [1,3,15,17,19,51], [5,15,17,19,51], [1,5,15,17,19,51], [1,15,17,25,51],
    [3,5,15,17,19,51], [1,3,5,15,17,19,51], [1,3,15,17,25,51], [5,15,17,25,51], [1,5,15,17,25,51],
    [5,15,19,25,51], [3,5,15,17,25,51], [1,3,5,15,17,25,51], [3,5,15,19,25,51], [1,3,5,15,19,25,51],
    [3,5,17,19,25,51], [1,3,5,17,19,25,51]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 121) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 10 ∧ t ≠ 11 ∧ t ≠ 12 ∧ t ≠ 13 ∧ t ≠ 14) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 24225 ∧ d ≤ 51) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 122, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 10 ∧ i.val ≠ 11 ∧ i.val ≠ 12 ∧ i.val ≠ 13 ∧ i.val ≠ 14) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 24225 ∧ d ≤ 51) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 122 := ⟨t, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i hg
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]

private lemma extend {m cap hi : ℕ} (h : Limited m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 14 ≤ hi) : Limited m a (hi + a) := by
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
  ∀ t : ℕ, 15 ≤ t → t ≤ hi → Represents m t

private lemma base_cover : Covers 24225 19950 := by
  have h : Limited 24225 51 121 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 57 (by decide)
  have h := extend h 75 (by decide)
  have h := extend h 85 (by decide)
  have h := extend h 95 (by decide)
  have h := extend h 255 (by decide)
  have h := extend h 285 (by decide)
  have h := extend h 323 (by decide)
  have h := extend h 425 (by decide)
  have h := extend h 475 (by decide)
  have h := extend h 969 (by decide)
  have h := extend h 1275 (by decide)
  have h := extend h 1425 (by decide)
  have h := extend h 1615 (by decide)
  have h := extend h 4845 (by decide)
  have h := extend h 8075 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 24225 ∣ m) (ht : t ≤ 121) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 10 ∧ t ≠ 11 ∧ t ≠ 12 ∧ t ≠ 13 ∧ t ≠ 14) :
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

private lemma digits5 : Digits 5 969 := by
  let f : Fin 5 → List ℕ := fun i =>
    [[], [1], [17], [3], [1,3]][i.val]!
  have h : ∀ i : Fin 5, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 969) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 5 = i.val := by decide +kernel
  intro t
  let i : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits17 : Digits 17 1425 := by
  let f : Fin 17 → List ℕ := fun i =>
    [[], [1], [1,3,15], [3], [1,3], [5], [1,5], [1,3,5,15], [3,5], [1,3,5], [3,5,19], [1,3,5,19], [1,3,25],
    [5,25], [1,5,25], [15], [1,15]][i.val]!
  have h : ∀ i : Fin 17, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 1425) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 17 = i.val := by decide +kernel
  intro t
  let i : Fin 17 := ⟨t % 17, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits19 : Digits 19 1275 := by
  let f : Fin 19 → List ℕ := fun i =>
    [[], [1], [1,5,15], [3], [1,3], [5], [1,5], [1,3,5,17], [3,5], [1,3,5], [1,3,25], [5,25], [1,5,25],
    [15,17], [1,15,17], [15], [1,15], [17], [3,15]][i.val]!
  have h : ∀ i : Fin 19, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 1275) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 19 = i.val := by decide +kernel
  intro t
  let i : Fin 19 := ⟨t % 19, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 15*p + 73 ≤ hi) (e : ℕ) :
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
    have low : 15 ≤ u := Nat.le_of_mul_le_mul_left (by rw [mul_comm p 15]; omega) hp
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    rw [← ht]
    exact combine hp (dvd_mul_of_dvd_left hv _) hvp ds (ih u low high)

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 24225 ∣ m)
    (hp : 0 < p) (hm' : ¬ p ∣ m) (hl : 6*p + 15 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    let u := (t-15)/p
    let d := (t-15)%p + 15
    have hd : d < p+15 := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
    have ld : 15 ≤ d := by unfold d; omega
    have ht : d + p*u = t := by
      unfold d u
      have := Nat.mod_add_div (t-15) p
      omega
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 7 ∧ w ≠ 10 ∧ w ≠ 11 ∧ w ≠ 12 ∧ w ≠ 13 ∧ w ≠ 14) :
        Represents (m*p^e) w := by
      by_cases low : 15 ≤ w
      · exact ih w low (hw.trans high)
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 7 ∧ u ≠ 10 ∧ u ≠ 11 ∧ u ≠ 12 ∧ u ≠ 13 ∧ u ≠ 14
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · let a := if u ≤ 7 then 1 else u-9
      have ha : a ≤ 5 ∧ a ≤ u := by unfold a; split <;> omega
      have he : d + p*a + p*(u-a) = t := by
        rw [add_assoc, ← mul_add, Nat.add_sub_of_le ha.2]
        exact ht
      have hpa : p*a ≤ p*5 := Nat.mul_le_mul_left _ ha.1
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d+p*a) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by unfold a; split <;> omega))

private def Good (m : ℕ) := 24225 ∣ m ∧ ∃ hi, Covers m hi ∧ 17 * hi = 14 * m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 17*(6*p + 15) ≤ 14*m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he, mul_assoc]

private def initial (b c d : ℕ) := 3*5^b*17^c*19^d

private lemma initial_good {b c d : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    Good (initial b c d) := by
  have h₁ := scale_initial base_cover (by decide : 0 < 5) digits5 (by decide) (by decide)
    (by decide) (b-2)
  have h₂ := scale_initial h₁ (by decide : 0 < 17) digits17 (dvd_mul_of_dvd_left (by decide) _)
    (by decide) (le_trans (by decide : 15*17+73 ≤ 19950) (Nat.le_mul_of_pos_right _ (by positivity))) (c-1)
  have h₃ := scale_initial h₂ (by decide : 0 < 19) digits19
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) (by decide)
    (le_trans (by decide : 15*19+73 ≤ 19950) (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
      (Nat.le_mul_of_pos_right _ (by positivity)))) (d-1)
  have hm : 24225 * 5^(b-2) * 17^(c-1) * 19^(d-1) = initial b c d := by
    have h₅ : 5^b = 5^2*5^(b-2) := by rw [← pow_add, Nat.add_sub_of_le hb]
    have h₁₇ : 17^c = 17^1*17^(c-1) := by rw [← pow_add, Nat.add_sub_of_le hc]
    have h₁₉ : 19^d = 19^1*19^(d-1) := by rw [← pow_add, Nat.add_sub_of_le hd]
    unfold initial
    rw [h₅,h₁₇,h₁₉]; ring
  rw [hm] at h₃
  refine ⟨?_,_,h₃,by rw [← hm]; ring⟩
  rw [← hm]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

private lemma initial_coprime {p : ℕ} (hp : p.Prime) (hl : 19 < p) (b c d : ℕ) :
    p.Coprime (initial b c d) := by
  apply hp.coprime_iff_not_dvd.mpr
  unfold initial
  simp only [hp.dvd_mul]
  rintro (((h|h)|h)|h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)

private def core (b c d e : ℕ) := 3*5^b*17^c*19^d*23^e

private lemma prefix_good {b c d e : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    Good (core b c d e) := by
  have h := initial_good hb hc hd
  have lm := Nat.le_of_dvd (by unfold initial; positivity) h.1
  exact h.mul (by decide : Nat.Prime 23)
    (initial_coprime (by decide : Nat.Prime 23) (by decide) b c d) (by omega) e

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 23 < p) (b c d e : ℕ) :
    p.Coprime (core b c d e) := by
  apply hp.coprime_iff_not_dvd.mpr
  unfold core
  simp only [hp.dvd_mul]
  rintro ((((h|h)|h)|h)|h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  all_goals exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)

private lemma sigma_core (b c d e : ℕ) : sigma 1 (core b c d e) =
    4*sigma 1 (5^b)*sigma 1 (17^c)*sigma 1 (19^d)*sigma 1 (23^e) := by
  have cp : (3*5^b).Coprime (17^c) := ((by decide : Nat.Coprime 3 17).mul_left
    ((by decide : Nat.Coprime 5 17).pow_left b)).pow_right c
  have cq : (3*5^b*17^c).Coprime (19^d) := (((by decide : Nat.Coprime 3 19).mul_left
    ((by decide : Nat.Coprime 5 19).pow_left b)).mul_left
      ((by decide : Nat.Coprime 17 19).pow_left c)).pow_right d
  have cr : (3*5^b*17^c*19^d).Coprime (23^e) := ((((by decide : Nat.Coprime 3 23).mul_left
    ((by decide : Nat.Coprime 5 23).pow_left b)).mul_left
      ((by decide : Nat.Coprime 17 23).pow_left c)).mul_left
      ((by decide : Nat.Coprime 19 23).pow_left d)).pow_right e
  unfold core
  rw [isMultiplicative_sigma.map_mul_of_coprime cr, isMultiplicative_sigma.map_mul_of_coprime cq,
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

private def X := [29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173]
private def P := [31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293]

private def advance (x a b : ℕ) :=
  decide (2*a ≤ b) || terminal a b ||
    (decide (b*307^3 ≤ 2*a*306^3) && primes x P (29^2) a b (fun _ a b => terminal a b))

private def certificate :=
  powers 5 2 11 (17^2*19*23^2*29^4) 3 4 fun a b =>
    powers 17 2 7 (19*23^2*29^4) a b fun a b =>
      powers 19 1 6 (23^2*29^4) a b fun a b =>
        powers 23 2 7 (29^4) a b fun a b =>
          primes 28 X (29^3) a b advance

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

private lemma ratio {b c d e x p q r f i j k u v w z : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ux : u+1 ≤ x) (vp : v+1 ≤ p) (wq : w+1 ≤ q) (zr : z+1 ≤ r)
    (coef : 4*5*17*19*23*(u+1)*(v+1)*(w+1)*(z+1) ≤ 2*3*4*16*18*22*u*v*w*z)
    (pos : 0 < u*v*w*z)
    (ab : 2*(core b c d e*x^f*p^i*q^j*r^k) <
      sigma 1 (core b c d e)*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) : False := by
  rw [sigma_core] at ab
  unfold core at ab
  have up := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (upper_one (by decide : Nat.Prime 5) 4 (by decide) b)
      (upper_one (by decide : Nat.Prime 17) 16 (by decide) c))
      (upper_one (by decide : Nat.Prime 19) 18 (by decide) d))
      (upper_one (by decide : Nat.Prime 23) 22 (by decide) e))
    (upper_one hx u ux f)) (upper_one hp v vp i)) (upper_one hq w wq j)) (upper_one hr z zr k)
  have lo := Nat.mul_lt_mul_of_pos_left ab (Nat.mul_pos (by decide : 0 < 4*16*18*22) pos)
  linarith only [up, lo, Nat.mul_le_mul_right (5^b*17^c*19^d*23^e*x^f*p^i*q^j*r^k) coef]

private lemma bounds {b c d e x p q r f i j k : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 29 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (ab : 2*(core b c d e*x^f*p^i*q^j*r^k) <
      sigma 1 (core b c d e)*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) :
    x < 174 ∧ x ∈ X := by
  have xu : x < 174 := by
    by_contra! bad
    exact ratio (u:=173) (v:=173) (w:=173) (z:=173) hx hp hq hr
      (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) ab
  have check : ∀ u : Fin 174, u.val.Prime → 29 ≤ u.val → u.val ∈ X := by decide +kernel
  exact ⟨xu,check ⟨x,xu⟩ hx xl⟩

private lemma cubic_am (a b c : ℕ) : 27*(a*b*c) ≤ (a+b+c)^3 := by
  zify
  have ha := mul_nonneg (sq_nonneg ((a:ℤ)-b)) (show (0:ℤ) ≤ c by positivity)
  have hb := mul_nonneg (sq_nonneg ((a:ℤ)+b-2*c))
    (show (0:ℤ) ≤ 4*(a+b)+c by positivity)
  linarith only [ha,hb]

private lemma mean_bound {x p q : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (xl : 29 ≤ x)
    (xp : x < p) (pq : p < q)
    (hd : sigma 1 (core 2 1 1 1*x*p*q) < 2*(core 2 1 1 1*x*p*q)) : 72^3 ≤ x*p*q := by
  have min : sigma 1 (core 2 1 1 1) = 1071360 := by
    rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 17),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 19),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 23)]
    decide
  have cx := prefix_coprime hx (by omega) 2 1 1 1
  have cp := (prefix_coprime hp (by omega) 2 1 1 1).mul_right
    ((Nat.coprime_primes hp hx).mpr xp.ne')
  have cq := ((prefix_coprime hq (by omega) 2 1 1 1).mul_right
    ((Nat.coprime_primes hq hx).mpr (by omega))).mul_right
    ((Nat.coprime_primes hq hp).mpr pq.ne')
  rw [isMultiplicative_sigma.map_mul_of_coprime cq.symm,
    isMultiplicative_sigma.map_mul_of_coprime cp.symm,
    isMultiplicative_sigma.map_mul_of_coprime cx.symm,
    sigma_prime hx,sigma_prime hp,sigma_prime hq,min] at hd
  change 1071360*(x+1)*(p+1)*(q+1) < 2*(557175*x*p*q) at hd
  have h : 72*(x*p+x*q+p*q) ≤ 3*(x*p*q) := by
    linarith only [hd,Nat.zero_le (x*p*q),Nat.zero_le x,Nat.zero_le p,Nat.zero_le q]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.mul_pos (Nat.mul_pos hx.pos hp.pos) hq.pos) 2)
  linarith only [Nat.pow_le_pow_left h 3,Nat.mul_le_mul_left (72^3) (cubic_am (x*p) (x*q) (p*q))]

private lemma lift_bounds {m x p q r f i j k : ℕ}
    (mm : 557175 ∣ m) (mp : 0 < m)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 29 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : m*x^f*p^i*q^j*r^k < 10^21)
    (hd : ∀ u ∈ (m*x^f*p^i*q^j*r^k).properDivisors, u.Deficient) :
    17*(6*q+15) ≤ 14*(m*x^f*p^i) ∧ 17*(6*r+15) ≤ 14*(m*x^f*p^i*q^j) := by
  have lf := Nat.le_self_pow hf.ne' x
  have li := Nat.le_self_pow hi.ne' p
  have lj := Nat.le_self_pow hj.ne' q
  have lk := Nat.le_self_pow hk.ne' r
  have mv : core 2 1 1 1*x*p*q ∣ m*x^f*p^i*q^j := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul mm (dvd_pow_self _ hf.ne')) (dvd_pow_self _ hi.ne'))
    (dvd_pow_self _ hj.ne')
  have ml := Nat.le_of_dvd mp mm
  have mpq := Nat.mul_le_mul (Nat.mul_le_mul ml (xl.trans lf)) ((xl.trans xp.le).trans li)
  have bl := Nat.mul_le_mul mpq lj
  have mq := lt_of_lt_of_le (by have := hq.pos; positivity : 0 < 557175*29*29*q) bl
  have dl := Nat.le_of_dvd mq mv
  have lt := lt_mul_of_one_lt_right mq (hr.one_lt.trans_le lk)
  have bound := mean_bound hx hp hq xl xp pq
    (deficient_bound hd (dvd_mul_of_dvd_left mv _) (lt_of_le_of_lt dl lt))
  have lm : 557175*72^3 ≤ m*x^f*p^i*q^j := by
    have h := Nat.mul_le_mul ml (bound.trans (Nat.mul_le_mul (Nat.mul_le_mul lf li) lj))
    simpa only [mul_assoc] using h
  constructor
  · have uq : q < 2000000 := by
      by_contra! bad
      exact (by decide : ¬557175*29*29*2000000*2000000 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mpq (bad.trans lj))
          ((bad.trans qr.le).trans lk)) hn)
    omega
  · have ur : r < 12000000000 := by
      by_contra! bad
      exact (by decide : ¬557175*72^3*12000000000 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul lm (bad.trans lk)) hn)
    omega

private lemma finish {a b y z t : ℕ}
    (hc : terminal a b = true) (ha : 0 < a)
    (hn : a*z < 10^21) (ht : t = 2 ∨ t = 10 ∨ t = 14)
    (eq : b*y = 2*(a*z)+t) : False := by
  have mem : t ∈ ([2,10,14] : List ℕ) := by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact ht
  have check := List.all_eq_true.mp hc t mem
  have hb : 0 < b := by
    by_contra! he
    have eb := Nat.eq_zero_of_le_zero he
    rw [eb,zero_mul] at eq
    omega
  have size : z ≤ 10^21/a := by
    rw [Nat.le_div_iff_mul_le ha,mul_comm]
    exact hn.le
  have hu : b ∣ b*(z)+0 := by rw [add_zero]; exact dvd_mul_right _ _
  have hv : b ∣ 2*a*(z)+t := by
    rw [mul_assoc 2,← eq]
    exact dvd_mul_right _ _
  exact smallmod_sound hb size _ _ _ _ _ hu hv check

private lemma advance_sound {a b x p q r i j k t : ℕ}
    (ha : 0 < a) (hb : b < 2*a) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 29 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hi : 0 < i) (ui : i ≤ 5) (si : a*p^i*(29*29) < 10^21)
    (ndi : ¬3 ∣ sigma 1 (p^i)) (check : advance x a b = true)
    (hn : a*p^i*q^j*r^k < 10^21) (gap : t = 2 ∨ t = 10 ∨ t = 14)
    (eq : b*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) = 2*(a*p^i*q^j*r^k)+t) : False := by
  simp only [advance,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at check
  rcases check with (bad|done)|⟨coeff,next⟩
  · exact hb.not_ge bad
  · exact finish (y:=sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) (z:=p^i*q^j*r^k)
      done ha (by simpa only [mul_assoc] using hn) gap (by simpa only [mul_assoc] using eq)
  have pu : p < 307 := by
    by_contra! bad
    have prod := Nat.mul_le_mul (Nat.mul_le_mul (upper_one hp 306 bad i)
      (upper_one hq 306 (by omega) j)) (upper_one hr 306 (by omega) k)
    have ht : 0 < t := by omega
    linarith only [eq,Nat.mul_le_mul_left b prod,
      Nat.mul_le_mul_right (p^i*q^j*r^k) coeff,ht]
  have mem : ∀ v : Fin 307, v.val.Prime → 29 < v.val → v.val ∈ P := by decide +kernel
  have mp : p ∈ P := mem ⟨p,pu⟩ hp (by change 29 < p; omega)
  have last := use_prime next hp xp mp hi ui si ndi
  exact finish (y:=sigma 1 (q^j)*sigma 1 (r^k)) (z:=q^j*r^k)
    last (Nat.mul_pos ha (pow_pos hp.pos i)) (by simpa only [mul_assoc] using hn)
    gap (by simpa only [mul_assoc] using eq)

private lemma traverse {b c d e x p q r f i j k t : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 29 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (mx : x ∈ X)
    (defi : 4*sigma 1 (5^b)*sigma 1 (17^c)*sigma 1 (19^d)*sigma 1 (23^e)*sigma 1 (x^f) <
      2*(core b c d e*x^f))
    (hn : core b c d e*x^f*p^i*q^j*r^k < 10^21)
    (gap : t = 2 ∨ t = 10 ∨ t = 14)
    (eq : 4*sigma 1 (5^b)*sigma 1 (17^c)*sigma 1 (19^d)*sigma 1 (23^e)*sigma 1 (x^f)*sigma 1 (p^i)*
      sigma 1 (q^j)*sigma 1 (r^k) = 2*(core b c d e*x^f*p^i*q^j*r^k)+t) : False := by
  have dn : 3 ∣ core b c d e*x^f*p^i*q^j*r^k := by
    unfold core
    repeat' first | exact dvd_refl _ | apply dvd_mul_of_dvd_left
  have nd : ¬3 ∣ 4*sigma 1 (5^b)*sigma 1 (17^c)*sigma 1 (19^d)*sigma 1 (23^e)*sigma 1 (x^f)*sigma 1 (p^i)*
      sigma 1 (q^j)*sigma 1 (r^k) := by
    rw [eq,Nat.dvd_add_right (dvd_mul_of_dvd_right dn 2)]
    omega
  simp only [(by decide : Nat.Prime 3).dvd_mul,not_or] at nd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,ndb⟩,ndc⟩,ndd⟩,nde⟩,ndf⟩,ndi⟩,ndj⟩,_⟩ := nd
  have c2 : 2 ≤ c := by
    by_contra! small
    rw [show c=1 by omega,pow_one,sigma_prime (by decide : Nat.Prime 17)] at ndc
    exact ndc (by decide)
  have e2 : 2 ≤ e := by
    by_contra! small
    rw [show e=1 by omega,pow_one,sigma_prime (by decide : Nat.Prime 23)] at nde
    exact nde (by decide)
  have lb : 25 ≤ 5^b := Nat.pow_le_pow_right (by decide : 0 < 5) hb
  have lc : 289 ≤ 17^c := Nat.pow_le_pow_right (by decide : 0 < 17) c2
  have ld : 19 ≤ 19^d := Nat.le_self_pow (by omega : d ≠ 0) _
  have le : 529 ≤ 23^e := Nat.pow_le_pow_right (by decide : 0 < 23) e2
  have lf : 29 ≤ x^f := xl.trans (Nat.le_self_pow hf.ne' _)
  have li : 29 ≤ p^i := le_trans (by omega : 29 ≤ p) (Nat.le_self_pow hi.ne' _)
  have lj : 29 ≤ q^j := le_trans (by omega : 29 ≤ q) (Nat.le_self_pow hj.ne' _)
  have lk : 29 ≤ r^k := le_trans (by omega : 29 ≤ r) (Nat.le_self_pow hk.ne' _)
  unfold core at hn
  have sb : 3*5^b*(289*19*529*29*29*29*29) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3*5^b)) lc) ld) le) lf) li) lj) lk) hn
    simpa only [mul_assoc] using h
  have ub : b ≤ 11 := by
    by_contra! hg
    have step : 5^12 ≤ 5^b :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 5) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*244140625*289*19*529*29*29*29*29 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) step) lc) ld) le) lf) li) lj) lk) hn)
  have sc : 3*5^b*17^c*(19*529*29*29*29*29) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3*5^b*17^c)) ld) le) lf) li) lj) lk) hn
    simpa only [mul_assoc] using h
  have uc : c ≤ 7 := by
    by_contra! hg
    have step : 17^8 ≤ 17^c :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 17) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*25*6975757441*19*529*29*29*29*29 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) lb) step) ld) le) lf) li) lj) lk) hn)
  have sd : 3*5^b*17^c*19^d*(529*29*29*29*29) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3*5^b*17^c*19^d)) le) lf) li) lj) lk) hn
    simpa only [mul_assoc] using h
  have ud : d ≤ 6 := by
    by_contra! hg
    have step : 19^7 ≤ 19^d :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 19) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*25*289*893871739*529*29*29*29*29 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) lb) lc) step) le) lf) li) lj) lk) hn)
  have se : 3*5^b*17^c*19^d*23^e*(29*29*29*29) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3*5^b*17^c*19^d*23^e)) lf) li) lj) lk) hn
    simpa only [mul_assoc] using h
  have ue : e ≤ 7 := by
    by_contra! hg
    have step : 23^8 ≤ 23^e :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 23) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*25*289*19*78310985281*29*29*29*29 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) lb) lc) ld) step) lf) li) lj) lk) hn)
  have sf : 3*5^b*17^c*19^d*23^e*x^f*(29*29*29) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3*5^b*17^c*19^d*23^e*x^f)) li) lj) lk) hn
    simpa only [mul_assoc] using h
  have uf : f ≤ 5 := by
    by_contra! hg
    have step : 29^6 ≤ x^f :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 29) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*25*289*19*529*594823321*29*29*29 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) lb) lc) ld) le) step) li) lj) lk) hn)
  have si : 3*5^b*17^c*19^d*23^e*x^f*p^i*(29*29) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3*5^b*17^c*19^d*23^e*x^f*p^i)) lj) lk) hn
    simpa only [mul_assoc] using h
  have ui : i ≤ 5 := by
    by_contra! hg
    have step : 29^6 ≤ p^i :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 29) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*25*289*19*529*29*594823321*29*29 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) lb) lc) ld) le) lf) step) lj) lk) hn)
  have h₁ := use_power checked (by decide : Nat.Prime 5) hb ub sb ndb
  have h₂ := use_power h₁ (by decide : Nat.Prime 17) c2 uc sc ndc
  have h₃ := use_power h₂ (by decide : Nat.Prime 19) hd ud sd ndd
  have h₄ := use_power h₃ (by decide : Nat.Prime 23) e2 ue se nde
  have h₅ := use_prime h₄ hx (by omega) mx hf uf sf ndf
  have ha : 0 < core b c d e*x^f := Nat.mul_pos (by unfold core; positivity) (pow_pos hx.pos f)
  exact advance_sound ha defi hp hq hr xl xp pq qr hi ui si ndi h₅ hn gap eq

private lemma gap_excess {n t : ℕ} (hwrd : n.Weird) (ht : 0 < t)
    (hs : sigma 1 n = 2*n+t) (onum : Odd n) (dg : 4 ∣ 2*n+t)
    (gr : Good n) (hu : 3*t ≤ n) : t = 2 ∨ t = 10 ∨ t = 14 := by
  have residue : t % 4 = 2 := by
    obtain ⟨w,hw⟩ := onum
    omega
  clear onum dg
  by_contra! exc
  have hrep : Represents n t := by
    by_cases ge : 15 ≤ t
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

private lemma exclude {b c d e x p q r f i j k : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 29 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : core b c d e * x^f * p^i * q^j * r^k < 10^21)
    (hwrd : (core b c d e * x^f * p^i * q^j * r^k).Weird)
    (hdef : ∀ u ∈ (core b c d e * x^f * p^i * q^j * r^k).properDivisors, u.Deficient) : False := by
  have cx := prefix_coprime hx (by omega) b c d e
  have cp := (prefix_coprime hp (by omega) b c d e).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := ((prefix_coprime hq (by omega) b c d e).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((prefix_coprime hr (by omega) b c d e).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  let m := core b c d e * x^f * p^i * q^j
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
  obtain ⟨xu,xmem⟩ := bounds (f:=f) (i:=i) (j:=j) (k:=k)
    (b:=b) (c:=c) (d:=d) (e:=e) hx hp hq hr xl xp pq qr (by rw [all]; omega)
  have g := prefix_good (e:=e) hb hc hd
  have mm : 557175 ∣ core b c d e := Nat.mul_dvd_mul (initial_good hb hc hd).1
    (dvd_pow_self 23 (by omega : e ≠ 0))
  obtain ⟨bq,br⟩ := lift_bounds mm (by unfold core; positivity) hf hi hj hk hx hp hq hr xl xp pq qr hn hdef
  have lm := Nat.le_of_dvd (by unfold core; positivity) g.1
  have gx := g.mul hx cx (by omega) f
  have up : p < 50000 := by
    have lx := xl.trans (Nat.le_self_pow hf.ne' x)
    have el := Nat.le_of_dvd (by unfold core; positivity) mm
    by_contra! bad
    have li := bad.trans (Nat.le_self_pow hi.ne' p)
    have lj := (bad.trans pq.le).trans (Nat.le_self_pow hj.ne' q)
    have lk := ((bad.trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    exact (by decide : ¬557175*29*50000*50000*50000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul el lx) li) lj) lk) hn)
  have lp' := Nat.le_of_dvd (by unfold core; have := hx.pos; positivity)
    (dvd_mul_of_dvd_left mm (x^f))
  have gp := gx.mul hp cp (by omega) i
  have gq := gp.mul hq cq bq j
  have gr : Good (m*r^k) := gq.mul hr cr br k
  have mp' : 0 < m := by unfold m core; have := hx.pos; have := hp.pos; have := hq.pos; positivity
  have ms := deficient_bound hdef (dvd_mul_right m (r^k))
    (lt_mul_of_one_lt_right mp' (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r)))
  have hu : 3*t ≤ m*r^k := by
    have upper := Nat.mul_le_mul ms.le (upper_one hr 28 (by omega) k)
    change sigma 1 m * (28 * sigma 1 (r^k)) ≤ 2 * m * (29 * r^k) at upper
    change sigma 1 m * sigma 1 (r^k) = 2*(m*r^k)+t at eq
    linarith only [eq,upper,Nat.zero_le (m*r^k)]
  rw [sigma_core] at all
  have onum : Odd (m*r^k) := by
    unfold m core
    exact ((((((((by decide : Odd 3).mul (by decide : Odd 5).pow).mul
      (by decide : Odd 17).pow).mul (by decide : Odd 19).pow).mul
      (by decide : Odd 23).pow).mul ox.pow).mul op.pow).mul oq.pow).mul or'.pow
  have dg : 4 ∣ 2*(m*r^k)+t := by
    unfold m
    rw [← all]
    repeat' first | exact dvd_refl _ | apply dvd_mul_of_dvd_left
  have gaps := gap_excess hwrd ht hs onum dg gr hu
  have ap : 0 < core b c d e*x^f := Nat.mul_pos (by unfold core; positivity) (pow_pos hx.pos f)
  have l1 := lt_mul_of_one_lt_right ap (hp.one_lt.trans_le (Nat.le_self_pow hi.ne' p))
  have l2 := lt_mul_of_one_lt_right (lt_trans ap l1) (hq.one_lt.trans_le (Nat.le_self_pow hj.ne' q))
  have l3 := lt_mul_of_one_lt_right mp' (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r))
  have defi := deficient_bound hdef (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_right (core b c d e*x^f) (p^i)) (q^j)) (r^k)) (lt_trans (lt_trans l1 l2) l3)
  rw [isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f),sigma_core] at defi
  exact traverse hb hc hd he hf hi hj hk hx hp hq hr xl xp pq qr xmem defi hn gaps all

end FourPrimes

open FourPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro xs ys h _
  obtain ⟨slot,hy,hl⟩ := h
  rcases ys with _ | ⟨⟨x,f⟩,ys⟩
  · simp at hl
  have hlen : ys.length = 3 := by simpa using hl
  obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,rfl⟩ := List.length_eq_three.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨xl,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩ := hy
  obtain ⟨⟨a,u⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨v,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨w,c⟩,xs,hc,s₃,rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain ⟨⟨y,d⟩,xs,hd,s₄,rfl⟩ := List.forall₂_cons_left_iff.mp s₃
  obtain ⟨⟨z,e⟩,xs,he,s₅,rfl⟩ := List.forall₂_cons_left_iff.mp s₄
  obtain rfl := List.forall₂_nil_left_iff.mp s₅
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = v := hb.2.1
  obtain rfl : 17 = w := hc.2.1
  obtain rfl : 19 = y := hd.2.1
  obtain rfl : 23 = z := he.2.1
  obtain rfl : 1 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = core b c d e * x^f * p^i * q^j * r^k := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hb.2.2.1 hc.2.2.1 hd.2.2.1 he.2.2.1 hf hi hj hk hx hp hq hr ox op oq or' xl
    (by omega) (by omega) (by omega) hn hw hdef
