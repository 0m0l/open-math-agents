import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Credit: @para1lel

/-
Geometric bounds on the divisor sum force x < 97, p < 120 and q < 199.
When b = 2 or c = 1 they also force r < 5000. Otherwise the prefix
before r exceeds 10^11. This permits the interval of divisor sums from
16575 to lift all the way to n. The excess is 2 or 10, forcing 17².
For m the prefix before r and D = 2m - σ(m), the last exponent 1
requires D ∣ σ(m) - t. Higher exponents force r = 1 + ⌊σ(m)/D⌋
and r² ∣ σ(m)(r+1) - t. Both tests fail on all remaining prefixes.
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

private def geom (p e : ℕ) := (p^(e+1)-1)/(p-1)

private lemma geom_eq {p : ℕ} (hp : p.Prime) (e : ℕ) : geom p e = sigma 1 (p^e) := by
  rw [sigma_one_apply_prime_pow hp, geom, ← geom_sum_mul_of_one_le hp.one_le,
    Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.one_lt)]

private def terminal (q a b : ℕ) : Bool :=
  let D := 2*a-b
  let r := b/D+1
  decide (2*a ≤ b) || (decide (10 < b) && [2,10].all (fun t =>
    decide ((b-t)%D ≠ 0 ∧ ((b*(r+1)-t)%r^2 ≠ 0 ∨ r ≤ q ∨ r%3 = 0))))

private def powers (p lo hi s a b : ℕ) (next : ℕ → ℕ → Bool) : Bool :=
  (List.range (hi+1)).all fun e =>
    decide (e < lo ∨ 10^21 ≤ a*p^e*s ∨ geom p e % 3 = 0) ||
      next (a*p^e) (b*geom p e)

private def primes (low : ℕ) (ps : List ℕ) (s a b : ℕ) (next : ℕ → ℕ → ℕ → Bool) : Bool :=
  ps.all fun p => decide (p ≤ low) || powers p 1 5 s a b (next p)

private def X := [61, 67, 71, 73, 79, 83, 89]
private def P := [67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]
private def Q := [71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197]

private def certificate :=
  powers 5 2 14 (13*289*61*61*61*61) 3 4 fun a b =>
    powers 13 1 8 (289*61*61*61*61) a b fun a b =>
      powers 17 2 8 (61*61*61*61) a b fun a b =>
        primes 60 X (61*61*61) a b fun x a b =>
          primes x P (61*61) a b fun p a b =>
            primes p Q 61 a b fun q a b => terminal q a b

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

private lemma last_power {q a b t r k : ℕ} (hc : terminal q a b = true)
    (hb : b < 2*a) (ql : 47 ≤ q) (qr : q < r)
    (hr : r.Prime) (hk : 0 < k) (ht : t = 2 ∨ t = 10)
    (eq : b*sigma 1 (r^k) = 2*(a*r^k)+t) : False := by
  let D := 2*a-b
  have ht' : t ∈ ([2,10] : List ℕ) := by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact ht
  simp only [terminal,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨bl,hc⟩ := hc.resolve_left hb.not_ge
  have hD : D+b = 2*a := Nat.sub_add_cancel hb.le
  have dp : 0 < D := Nat.sub_pos_of_lt hb
  obtain ⟨h₁,h₂⟩ := hc t ht'
  change (b-t)%D ≠ 0 at h₁
  change (b*(b/D+1+1)-t)%(b/D+1)^2 ≠ 0 ∨ b/D+1 ≤ q ∨ (b/D+1)%3 = 0 at h₂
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
    have hh : t < b := by omega
    change b*((∑ i ∈ range v.succ, r^i)+r^v.succ+r^v.succ.succ) =
      2*(a*r^v.succ.succ)+t at eq
    have hD' := congrArg (fun u => u*r^v.succ.succ) hD
    change (D+b)*r^v.succ.succ=2*a*r^v.succ.succ at hD'
    rw [pow_succ r v.succ] at eq hD'
    linarith only [eq, Nat.mul_le_mul_left b prev,hh,Nat.mul_le_mul_right (r^v.succ) bad,hD']
  have hi : D*(r-1) < b := by
    by_contra! bad
    have upper := Nat.mul_le_mul_left b (upper_one hr (r-1) (by have := hr.one_lt; omega) v.succ.succ)
    have tt : 0 < (r-1)*t := Nat.mul_pos (Nat.sub_pos_of_lt hr.one_lt) (by omega)
    change b*sigma 1 (r^v.succ.succ) = 2*(a*r^v.succ.succ)+t at eq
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
  have hl : t ≤ b*(r+1) := le_trans (by omega : t ≤ b) (Nat.le_mul_of_pos_right _ (by omega))
  apply (Nat.dvd_add_iff_left
    (dvd_mul_of_dvd_right (dvd_mul_right (r^2) (∑ i ∈ range v.succ, r^i)) b)).mpr
  rw [← Nat.sub_add_comm hl,eq,Nat.add_sub_cancel]
  exact h₀

private lemma ratio {b c d x p q r f i j k u v w z a₅ b₅ α β γ δ : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ux : u+1 ≤ x) (vp : v+1 ≤ p) (wq : w+1 ≤ q) (zr : z+1 ≤ r)
    (u5 : a₅*sigma 1 (5^b) ≤ b₅*5^b)
    (ub : α*sigma 1 (13^c) ≤ β*13^c) (uc : γ*sigma 1 (17^d) ≤ δ*17^d)
    (coef : 4*b₅*β*δ*(u+1)*(v+1)*(w+1)*(z+1) ≤ 2*3*a₅*α*γ*u*v*w*z)
    (pos : 0 < a₅*α*γ*u*v*w*z)
    (ab : 2*(core b c d*x^f*p^i*q^j*r^k) <
      sigma 1 (core b c d)*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) : False := by
  rw [sigma_core] at ab
  unfold core at ab
  have up := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul u5 ub) uc)
    (upper_one hx u ux f)) (upper_one hp v vp i)) (upper_one hq w wq j)) (upper_one hr z zr k)
  have lo := Nat.mul_lt_mul_of_pos_left ab (Nat.mul_pos (by decide : 0 < 4) pos)
  linarith only [up, lo, Nat.mul_le_mul_right (5^b*13^c*17^d*x^f*p^i*q^j*r^k) coef]

private lemma x_mem {x : ℕ} (hp : x.Prime) (pl : 61 ≤ x) (pu : x < 97) : x ∈ X := by
  have h : ∀ v : Fin 97, 61 ≤ v.val → v.val.Prime → v.val ∈ X := by decide +kernel
  exact h ⟨x,pu⟩ pl hp

private lemma p_mem {p : ℕ} (hp : p.Prime) (pl : 67 ≤ p) (pu : p < 120) : p ∈ P := by
  have h : ∀ v : Fin 120, 67 ≤ v.val → v.val.Prime → v.val ∈ P := by decide +kernel
  exact h ⟨p,pu⟩ pl hp

private lemma q_mem {q : ℕ} (hp : q.Prime) (pl : 71 ≤ q) (pu : q < 199) : q ∈ Q := by
  have h : ∀ v : Fin 199, 71 ≤ v.val → v.val.Prime → v.val ∈ Q := by decide +kernel
  exact h ⟨q,pu⟩ pl hp

private lemma all_bounds {b c d x p q r f i j k : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 61 ≤ x) (pl : 67 ≤ p) (ql : 71 ≤ q) (xp : x < p) (pq : p < q) (qr : q < r)
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hn : core b c d*x^f*p^i*q^j*r^k < 10^21)
    (ab : 2*(core b c d*x^f*p^i*q^j*r^k) <
      sigma 1 (core b c d)*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) :
    x < 97 ∧ p < 120 ∧ q < 199 ∧ 5*(4*r+28) ≤ 4*(core b c d*x^f*p^i*q^j) := by
  have u5 := upper_one (by decide : Nat.Prime 5) 4 (by decide) b
  have u13 := upper_one (by decide : Nat.Prime 13) 12 (by decide) c
  have u17 := upper_one (by decide : Nat.Prime 17) 16 (by decide) d
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra! bad
    exact ratio (u:=96) (v:=96) (w:=96) (z:=96) hx hp hq hr bad (by omega) (by omega) (by omega)
      u5 u13 u17 (by decide) (by decide) ab
  · by_contra! bad
    exact ratio (u:=60) (v:=119) (w:=119) (z:=119) hx hp hq hr xl bad (by omega) (by omega)
      u5 u13 u17 (by decide) (by decide) ab
  · by_contra! bad
    exact ratio (u:=60) (v:=66) (w:=198) (z:=198) hx hp hq hr xl pl bad (by omega)
      u5 u13 u17 (by decide) (by decide) ab
  have lm (v w : ℕ) (lb : v ≤ b) (lc : w ≤ c) :
      3*5^v*13^w*17*61*67*71 ≤ core b c d*x^f*p^i*q^j := by
    unfold core
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) (Nat.pow_le_pow_right (by decide : 0 < 5) lb))
        (Nat.pow_le_pow_right (by decide : 0 < 13) lc)) (Nat.le_self_pow (by omega : d ≠ 0) _))
      (xl.trans (Nat.le_self_pow hf.ne' _))) (pl.trans (Nat.le_self_pow hi.ne' _)))
      (ql.trans (Nat.le_self_pow hj.ne' _))
  by_cases low : r < 5000
  · have := lm 2 1 hb hc
    omega
  rcases hb.eq_or_lt with rfl|hb
  · have s5 : 25*sigma 1 (5^2) ≤ 31*5^2 := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
      norm_num [sum_range_succ]
    exact (ratio (u:=60) (v:=66) (w:=70) (z:=4999) hx hp hq hr xl pl ql (by omega)
      s5 u13 u17 (by decide) (by decide) ab).elim
  rcases hc.eq_or_lt with rfl|hc
  · have s13 : 13*sigma 1 (13^1) ≤ 14*13^1 := by
      rw [pow_one,sigma_prime (by decide : Nat.Prime 13)]
    exact (ratio (u:=60) (v:=66) (w:=70) (z:=4999) hx hp hq hr xl pl ql (by omega)
      u5 s13 u17 (by decide) (by decide) ab).elim
  have big : 10^11 ≤ core b c d*x^f*p^i*q^j := le_trans (by decide) (lm 3 2 hb hc)
  have ur : r < 10^10 := by
    by_contra! bad
    exact (by decide : ¬10^11*10^10 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul big (bad.trans (Nat.le_self_pow hk.ne' r))) hn)
  omega

private lemma traverse {b c d x p q r f i j k t : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 61 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (mx : x ∈ X) (mp : p ∈ P) (mq : q ∈ Q) (hn : core b c d*x^f*p^i*q^j*r^k < 10^21)
    (defi : 4*sigma 1 (5^b)*sigma 1 (13^c)*sigma 1 (17^d)*sigma 1 (x^f)*sigma 1 (p^i)*
      sigma 1 (q^j) < 2*(core b c d*x^f*p^i*q^j))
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
  obtain ⟨⟨⟨⟨⟨⟨⟨_,ndb⟩,ndc⟩,ndd⟩,ndf⟩,ndi⟩,ndj⟩,_⟩ := nd
  have d2 : 2 ≤ d := by
    by_contra! small
    rw [show d=1 by omega,pow_one,sigma_prime (by decide : Nat.Prime 17)] at ndd
    exact ndd (by decide)
  have lb : 25 ≤ 5^b := Nat.pow_le_pow_right (by decide : 0 < 5) hb
  have lc : 13 ≤ 13^c := Nat.le_self_pow (by omega) _
  have ld : 289 ≤ 17^d := Nat.pow_le_pow_right (by decide : 0 < 17) d2
  have lf : 61 ≤ x^f := xl.trans (Nat.le_self_pow hf.ne' _)
  have li : 61 ≤ p^i := le_trans (by omega : 61 ≤ p) (Nat.le_self_pow hi.ne' _)
  have lj : 61 ≤ q^j := le_trans (by omega : 61 ≤ q) (Nat.le_self_pow hj.ne' _)
  have lk : 61 ≤ r^k := le_trans (by omega : 61 ≤ r) (Nat.le_self_pow hk.ne' _)
  unfold core at hn
  have sb : 3*5^b*(13*289*61*61*61*61) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) (le_refl (5^b))) lc) ld) lf) li) lj) lk) hn
    simpa only [mul_assoc] using h
  have ub : b ≤ 14 := by
    by_contra! hg
    have step : 5^15 ≤ 5^b :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 5) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*5^(15)*13*289*61*61*61*61 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) step) lc) ld) lf) li) lj) lk) hn)
  have sc : 3*5^b*13^c*(289*61*61*61*61) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) (le_refl (5^b))) (le_refl (13^c))) ld) lf) li) lj) lk) hn
    simpa only [mul_assoc] using h
  have uc : c ≤ 8 := by
    by_contra! hg
    have step : 13^9 ≤ 13^c :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 13) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*25*13^(9)*289*61*61*61*61 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) lb) step) ld) lf) li) lj) lk) hn)
  have sd : 3*5^b*13^c*17^d*(61*61*61*61) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) (le_refl (5^b))) (le_refl (13^c))) (le_refl (17^d))) lf) li) lj) lk) hn
    simpa only [mul_assoc] using h
  have ud : d ≤ 8 := by
    by_contra! hg
    have step : 17^9 ≤ 17^d :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 17) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*25*13*17^(9)*61*61*61*61 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) lb) lc) step) lf) li) lj) lk) hn)
  have sf : 3*5^b*13^c*17^d*x^f*(61*61*61) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) (le_refl (5^b))) (le_refl (13^c))) (le_refl (17^d))) (le_refl (x^f))) li) lj) lk) hn
    simpa only [mul_assoc] using h
  have uf : f ≤ 5 := by
    by_contra! hg
    have step : 61^6 ≤ x^f :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 61) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*25*13*289*61^(6)*61*61*61 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) lb) lc) ld) step) li) lj) lk) hn)
  have si : 3*5^b*13^c*17^d*x^f*p^i*(61*61) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) (le_refl (5^b))) (le_refl (13^c))) (le_refl (17^d))) (le_refl (x^f))) (le_refl (p^i))) lj) lk) hn
    simpa only [mul_assoc] using h
  have ui : i ≤ 5 := by
    by_contra! hg
    have step : 61^6 ≤ p^i :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 61) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*25*13*289*61*61^(6)*61*61 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) lb) lc) ld) lf) step) lj) lk) hn)
  have sj : 3*5^b*13^c*17^d*x^f*p^i*q^j*(61) < 10^21 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) (le_refl (5^b))) (le_refl (13^c))) (le_refl (17^d))) (le_refl (x^f))) (le_refl (p^i))) (le_refl (q^j))) lk) hn
    simpa only [mul_assoc] using h
  have uj : j ≤ 5 := by
    by_contra! hg
    have step : 61^6 ≤ q^j :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 61) hg) (Nat.pow_le_pow_left (by omega) _)
    exact (by decide : ¬3*25*13*289*61*61*61^(6)*61 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) lb) lc) ld) lf) li) step) lk) hn)
  have h₁ := use_power checked (by decide : Nat.Prime 5) hb ub sb ndb
  have h₂ := use_power h₁ (by decide : Nat.Prime 13) hc uc sc ndc
  have h₃ := use_power h₂ (by decide : Nat.Prime 17) d2 ud sd ndd
  have h₄ := use_prime h₃ hx (by omega) mx hf uf sf ndf
  have h₅ := use_prime h₄ hp xp mp hi ui si ndi
  have h₆ := use_prime h₅ hq pq mq hj uj sj ndj
  exact last_power h₆ defi (by omega) qr hr hk gap eq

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
    (xl : 61 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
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
  have pl : 67 ≤ p := by
    by_contra! bad
    have : 62 ≤ p := by omega
    interval_cases p <;> norm_num at hp
  have ql : 71 ≤ q := by
    by_contra! bad
    have : 68 ≤ q := by omega
    interval_cases q <;> norm_num at hq
  obtain ⟨xu,pu,qu,br⟩ := all_bounds hx hp hq hr xl pl ql xp pq qr hb hc hd hf hi hj hk hn
    (by rw [all]; omega)
  have g := prefix_good hb hc hd
  have lm := Nat.le_of_dvd (by unfold core; positivity) g.1
  have gx := g.mul hx cx (by omega) f
  have lp := Nat.le_of_dvd (by unfold core; have := hx.pos; positivity) gx.1
  have gp := gx.mul hp cp (by omega) i
  have l : 16575*61*61 ≤ core b c d*x^f*p^i :=
    Nat.mul_le_mul (Nat.mul_le_mul lm (xl.trans (Nat.le_self_pow hf.ne' _)))
      (le_trans (by omega : 61 ≤ p) (Nat.le_self_pow hi.ne' _))
  have mp : 0 < core b c d*x^f*p^i := lt_of_lt_of_le (by decide) l
  have mq := Nat.mul_pos mp (pow_pos hq.pos j)
  have ltr := lt_mul_of_one_lt_right mq (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r))
  have ms := deficient_bound hdef (dvd_mul_right m (r^k)) ltr
  unfold m at ms
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f), sigma_core] at ms
  rw [sigma_core] at all
  have gq := gp.mul hq cq (by omega) j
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
  exact traverse hb hc hd hf hi hj hk hx hp hq hr xl xp pq qr (x_mem hx xl xu)
    (p_mem hp pl pu) (q_mem hq ql qu) hn ms gaps all

end FourPrimes

open FourPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  obtain rfl := List.forall₂_nil_left_iff.mp s₄
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = v := hb.2.1
  obtain rfl : 13 = w := hc.2.1
  obtain rfl : 17 = y := hd.2.1
  obtain rfl : 1 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = core b c d * x^f * p^i * q^j * r^k := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hb.2.2.1 hc.2.2.1 hd.2.2.1 hf hi hj hk hx hp hq hr ox op oq or' xl
    (by omega) (by omega) (by omega) hn hw hdef
