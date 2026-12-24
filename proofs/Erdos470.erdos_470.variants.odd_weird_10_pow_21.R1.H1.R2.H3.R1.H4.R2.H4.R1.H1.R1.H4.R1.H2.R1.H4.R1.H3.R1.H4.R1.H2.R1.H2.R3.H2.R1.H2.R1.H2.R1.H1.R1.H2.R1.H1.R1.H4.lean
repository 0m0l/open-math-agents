import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Credit: @para1lel

/-
Subset sums of divisors of 10575 cover [37,3525]. Lifting to n/3 and
using 9+27 for 36 leaves excesses 2,7,11,22. In particular 47² divides n.
For the first four tail primes x,p,q,r set a=pqr and w=pq+pr+qr. Deficiency
gives 26(a+xw) ≤ xa. Apply AM–GM first to 2a,xw,xw, then to pq,pr,qr.
This gives 78²·117⁴ ≤ x²pqrs, ruling out repeated tail factors. For the
squarefree tail, reducing the divisor sum equation modulo the prefix sum
and the powers of two from the five even successors leaves 13 products.
A small-prime divisor test eliminates all of them.
-/

namespace FivePrimes

open Finset ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 37 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 178) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [1,3,5], [1,9], [], [3,9], [1,3,9], [5,9], [1,5,9],
    [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [], [3,5,15], [1,3,5,15], [1,9,15], [1,25],
    [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15], [1,5,25], [3,5,9,15], [1,3,5,9,15], [1,3,5,25],
    [1,9,25], [], [3,9,25], [1,3,9,25], [5,9,25], [1,5,9,25], [1,15,25], [3,5,9,25], [1,3,5,9,25],
    [1,3,15,25], [5,15,25], [1,5,15,25], [47], [3,5,15,25], [1,3,5,15,25], [1,9,15,25], [1,5,45],
    [3,9,15,25], [1,3,9,15,25], [5,9,15,25], [1,5,9,15,25], [1,3,5,47], [3,5,9,15,25], [1,3,5,9,15,25],
    [5,9,45], [1,5,9,45], [1,15,45], [3,5,9,45], [1,3,5,9,45], [1,3,15,45], [5,15,45], [1,5,15,45],
    [5,15,47], [3,5,15,45], [1,3,5,15,45], [1,9,15,45], [1,25,45], [3,9,15,45], [1,3,9,15,45],
    [5,9,15,45], [1,5,9,15,45], [1,5,25,45], [3,5,9,15,45], [1,3,5,9,15,45], [1,3,5,25,45],
    [1,9,25,45], [1,3,5,25,47], [3,9,25,45], [1,3,9,25,45], [5,9,25,45], [1,5,9,25,45], [1,15,25,45],
    [3,5,9,25,45], [1,3,5,9,25,45], [1,3,15,25,45], [5,15,25,45], [1,5,15,25,45], [5,15,25,47],
    [3,5,15,25,45], [1,3,5,15,25,45], [1,9,15,25,45], [1,3,5,15,25,47], [3,9,15,25,45],
    [1,3,9,15,25,45], [5,9,15,25,45], [1,5,9,15,25,45], [5,9,15,25,47], [3,5,9,15,25,45],
    [1,3,5,9,15,25,45], [3,5,9,15,25,47], [1,3,5,9,15,25,47], [5,9,45,47], [1,5,9,45,47], [1,15,45,47],
    [3,5,9,45,47], [1,3,5,9,45,47], [1,3,15,45,47], [5,15,45,47], [1,5,15,45,47], [5,9,25,75],
    [3,5,15,45,47], [1,3,5,15,45,47], [1,9,15,45,47], [1,25,45,47], [3,9,15,45,47], [1,3,9,15,45,47],
    [5,9,15,45,47], [1,5,9,15,45,47], [1,5,25,45,47], [3,5,9,15,45,47], [1,3,5,9,15,45,47],
    [1,3,5,25,45,47], [1,9,25,45,47], [1,3,9,15,25,75], [3,9,25,45,47], [1,3,9,25,45,47],
    [5,9,25,45,47], [1,5,9,25,45,47], [1,15,25,45,47], [3,5,9,25,45,47], [1,3,5,9,25,45,47],
    [1,3,15,25,45,47], [5,15,25,45,47], [1,5,15,25,45,47], [1,3,15,45,75], [3,5,15,25,45,47],
    [1,3,5,15,25,45,47], [1,9,15,25,45,47], [3,5,15,45,75], [3,9,15,25,45,47], [1,3,9,15,25,45,47],
    [5,9,15,25,45,47], [1,5,9,15,25,45,47], [1,3,9,15,45,75], [3,5,9,15,25,45,47],
    [1,3,5,9,15,25,45,47], [1,5,25,45,75], [3,5,9,15,45,75], [1,3,5,9,15,45,75], [1,3,5,25,45,75],
    [1,9,25,45,75], [1,3,5,25,47,75], [3,9,25,45,75], [1,3,9,25,45,75], [5,9,25,45,75],
    [1,5,9,25,45,75], [1,15,25,45,75], [3,5,9,25,45,75], [1,3,5,9,25,45,75], [1,3,15,25,45,75],
    [5,15,25,45,75], [1,5,15,25,45,75], [5,15,25,47,75], [3,5,15,25,45,75], [1,3,5,15,25,45,75],
    [1,9,15,25,45,75], [1,3,5,15,25,47,75], [3,9,15,25,45,75], [1,3,9,15,25,45,75], [5,9,15,25,45,75],
    [1,5,9,15,25,45,75], [5,9,15,25,47,75], [3,5,9,15,25,45,75]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 177) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 ∧ t ≠ 36) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 10575 ∧ d ≤ 75) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 178, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 11 ∧ i.val ≠ 22 ∧ i.val ≠ 36) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 10575 ∧ d ≤ 75) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 178 := ⟨t, by omega⟩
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

private lemma base_cover : Covers 10575 3525 := by
  have h : Limited 10575 75 177 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 141 (by decide)
  have h := extend h 225 (by decide)
  have h := extend h 235 (by decide)
  have h := extend h 423 (by decide)
  have h := extend h 705 (by decide)
  have h := extend h 1175 (by decide)
  have h := extend h 2115 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 10575 ∣ m) (ht : t ≤ 177) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 ∧ t ≠ 36) :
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
  ∀ t : ℕ, ∃ d, d ≤ 83 ∧ d % p = t % p ∧ Represents m d

private lemma digits3 : Digits 3 5 := by
  let f : Fin 3 → List ℕ := fun i =>
    [[], [1], [5]][i.val]!
  have h : ∀ i : Fin 3, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 5) ∧
      (f i).sum ≤ 83 ∧ (f i).sum % 3 = i.val := by decide +kernel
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
      (f i).sum ≤ 83 ∧ (f i).sum % 5 = i.val := by decide +kernel
  intro t
  let i : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits47 : Digits 47 225 := by
  let f : Fin 47 → List ℕ := fun i =>
    [[], [1], [1,3,5,15,25], [3], [1,3], [5], [1,5], [5,9,15,25], [3,5], [1,3,5], [1,9], [1,3,5,9,15,25],
    [3,9], [1,3,9], [5,9], [1,5,9], [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15],
    [1,3,5,15,45], [3,5,15], [1,3,5,15], [1,9,15], [1,25], [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15],
    [1,5,25], [3,5,9,15], [1,3,5,9,15], [1,3,5,25], [1,9,25], [1,3,9,25,45], [3,9,25], [1,3,9,25],
    [5,9,25], [1,5,9,25], [1,15,25], [3,5,9,25], [1,3,5,9,25], [1,3,15,25], [5,15,25], [1,5,15,25]][i.val]!
  have h : ∀ i : Fin 47, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 225) ∧
      (f i).sum ≤ 83 ∧ (f i).sum % 47 = i.val := by decide +kernel
  intro t
  let i : Fin 47 := ⟨t % 47, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 37*p + 83 ≤ hi) (e : ℕ) :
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

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 10575 ∣ m)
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

private def Good (m : ℕ) := 10575 ∣ m ∧ ∃ hi, Covers m hi ∧ 3 * hi = m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 3*(2*p + 37) ≤ m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he]

private def core (b c d : ℕ) := 243*5^b*47^c*67^d

private lemma cp67 (b c : ℕ) : Nat.Coprime 67 (243*5^b*47^c) :=
  (((by decide : Nat.Coprime 67 243).mul_right
    ((by decide : Nat.Coprime 67 5).pow_right b)).mul_right
    ((by decide : Nat.Coprime 67 47).pow_right c))

private lemma prefix_good {b c : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (d : ℕ) :
    Good (core b c d) := by
  have h₀ := scale_initial base_cover (by decide : 0 < 3) digits3
    (by decide) (by decide) (by decide) 3
  have h₁ := scale_initial h₀ (by decide : 0 < 5) digits5 (by decide) (by decide)
    (by decide) (b-2)
  have h₂ := scale_initial h₁ (by decide : 0 < 47) digits47
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 37*47+83 ≤ 3525*3^3) (Nat.le_mul_of_pos_right _ (by positivity))) (c-1)
  have hm : 10575 * 3^3 * 5^(b-2) * 47^(c-1) = 243 * 5^b * 47^c := by
    have h₅ : 5^b = 5^2*5^(b-2) := by rw [← pow_add, Nat.add_sub_of_le hb]
    have h₃₇ : 47^c = 47^1*47^(c-1) := by rw [← pow_add, Nat.add_sub_of_le hc]
    rw [h₅,h₃₇]; ring
  rw [hm] at h₂
  have hd : 10575 ∣ 243*5^b*47^c := by
    rw [← hm]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have good : Good (243 * 5^b * 47^c) := ⟨hd,_,h₂,by rw [← hm]; ring⟩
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
    364*sigma 1 (5^b)*sigma 1 (47^c)*sigma 1 (67^d) := by
  have cp : (243*5^b).Coprime (47^c) := ((by decide : Nat.Coprime 243 47).mul_left
    ((by decide : Nat.Coprime 5 47).pow_left b)).pow_right c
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

private lemma cubic_am (a b c : ℕ) : 27*(a*b*c) ≤ (a+b+c)^3 := by
  zify
  have ha := mul_nonneg (sq_nonneg ((a:ℤ)-b)) (show (0:ℤ) ≤ c by positivity)
  have hb := mul_nonneg (sq_nonneg ((a:ℤ)+b-2*c))
    (show (0:ℤ) ≤ 4*(a+b)+c by positivity)
  linarith only [ha,hb]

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
    (h : sigma 1 (core 2 2 1*x*p*q*r) < 2*(core 2 2 1*x*p*q*r)) :
    104^4 ≤ x*p*q*r ∧ 26*(p*q*r+x*(p*q+p*r+q*r)) ≤ x*(p*q*r) := by
  have cx := prefix_coprime hx (by omega) 2 2 1
  have cp := (prefix_coprime hp (by omega) 2 2 1).mul_right
    ((Nat.coprime_primes hp hx).mpr xp.ne')
  have cq := ((prefix_coprime hq (by omega) 2 2 1).mul_right
    ((Nat.coprime_primes hq hx).mpr (by omega))).mul_right
    ((Nat.coprime_primes hq hp).mpr pq.ne')
  have cr := (((prefix_coprime hr (by omega) 2 2 1).mul_right
    ((Nat.coprime_primes hr hx).mpr (by omega))).mul_right
    ((Nat.coprime_primes hr hp).mpr (by omega))).mul_right
    ((Nat.coprime_primes hr hq).mpr qr.ne')
  have sig : sigma 1 (core 2 2 1) = 1731823184 := by
    rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 47),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 67)]
    decide
  rw [isMultiplicative_sigma.map_mul_of_coprime cr.symm,
    isMultiplicative_sigma.map_mul_of_coprime cq.symm,
    isMultiplicative_sigma.map_mul_of_coprime cp.symm,
    isMultiplicative_sigma.map_mul_of_coprime cx.symm,
    sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_prime hr,sig] at h
  change 1731823184*(x+1)*(p+1)*(q+1)*(r+1) < 2*(899118225*x*p*q*r) at h
  have hl : 26*(p*q*r+x*q*r+x*p*r+x*p*q) ≤ x*p*q*r := by
    linarith only [h,Nat.zero_le (x*p*q*r),Nat.zero_le (x*p),Nat.zero_le (x*q),Nat.zero_le (x*r),
      Nat.zero_le (p*q),Nat.zero_le (p*r),Nat.zero_le (q*r),Nat.zero_le x,Nat.zero_le p,
      Nat.zero_le q,Nat.zero_le r]
  refine ⟨?_, by linarith only [hl]⟩
  apply Nat.le_of_mul_le_mul_right _ (pow_pos
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hx.pos hp.pos) hq.pos) hr.pos) 3)
  calc
    _ = 26^4*(256*((p*q*r)*(x*q*r)*(x*p*r)*(x*p*q))) := by ring
    _ ≤ 26^4*(p*q*r+x*q*r+x*p*r+x*p*q)^4 := Nat.mul_le_mul_left _ (four_mean _ _ _ _)
    _ = (26*(p*q*r+x*q*r+x*p*r+x*p*q))^4 := (mul_pow _ _ _).symm
    _ ≤ (x*p*q*r)^4 := Nat.pow_le_pow_left hl _
    _ = _ := by ring

private lemma weighted {x p q r s : ℕ}
    (xl : 69 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (h : 26*(p*q*r+x*(p*q+p*r+q*r)) ≤ x*(p*q*r)) :
    78^2*117^4 ≤ x*p*q*r*s*x := by
  let a := p*q*r
  let w := p*q+p*r+q*r
  have hx : 0 < x := by omega
  have ha : 0 < a := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  change 26*(a+x*w) ≤ x*a at h
  have h₁ : 118638*w^2 ≤ x*a^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < x^2*a by positivity)
    linarith only [Nat.pow_le_pow_left h 3, cubic_am (2*a) (x*w) (x*w)]
  have h₂ : 27*a^2 ≤ w^3 := by
    unfold a w
    linarith only [cubic_am (p*q) (p*r) (q*r)]
  have h₃ : 1217303802277882488 ≤ x^3*a^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a^4 by positivity)
    linarith only [Nat.pow_le_pow_left h₁ 3, Nat.pow_le_pow_left h₂ 2]
  have h₄ : a ≤ s^3 := by
    rw [show s^3=s*s*s by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have lower : (78^2*117^4:ℕ)^3 ≤ (x*p*q*r*s*x)^3 := by
    calc
      _ = (1217303802277882488:ℕ)^2 := by decide
      _ ≤ (x^3*a^2)^2 := Nat.pow_le_pow_left h₃ 2
      _ = x^6*a^3*a := by ring
      _ ≤ x^6*a^3*s^3 := Nat.mul_le_mul_left _ h₄
      _ = _ := by unfold a; ring
  by_contra! lt
  exact (not_lt_of_ge lower) (Nat.pow_lt_pow_left lt (by decide))

private lemma higher {A x p q r s f i j k l : ℕ}
    (xl : 69 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (al : 899118225 ≤ A) (am : 104^4 ≤ x*p*q*r)
    (wt : 78^2*117^4 ≤ x*p*q*r*s*x)
    (hn : A*x^f*p^i*q^j*r^k*s^l < 10^21) :
    A*104^5 < 10^21 ∧ f+i+j+k+l ≤ 5 := by
  have sl : 104 ≤ s := by
    by_contra! ge
    have hu : x*p*q*r ≤ 103*103*103*103 := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
    exact (by decide : ¬104^4 ≤ 103*103*103*103) (am.trans hu)
  have hprod : 104^5 ≤ x*p*q*r*s := by
    rw [show 104^5 = 104^4*104 by decide]
    exact Nat.mul_le_mul am sl
  have he : A*x^f*p^i*q^j*r^k*s^l =
      A*(x*p*q*r*s)*(x^(f-1)*p^(i-1)*q^(j-1)*r^(k-1)*s^(l-1)) := by
    rw [show x^f = x*x^(f-1) by rw [← pow_succ', Nat.sub_add_cancel hf],
      show p^i = p*p^(i-1) by rw [← pow_succ', Nat.sub_add_cancel hi],
      show q^j = q*q^(j-1) by rw [← pow_succ', Nat.sub_add_cancel hj],
      show r^k = r*r^(k-1) by rw [← pow_succ', Nat.sub_add_cancel hk],
      show s^l = s*s^(l-1) by rw [← pow_succ', Nat.sub_add_cancel hl]]
    ring
  rw [he] at hn
  have bound : A*(x*p*q*r*s)*x^(f-1+(i-1)+(j-1)+(k-1)+(l-1)) < 10^21 := by
    apply lt_of_le_of_lt _ hn
    simp only [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (le_refl _) (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (by omega) _))
  have hx : 0 < x := by omega
  refine ⟨lt_of_le_of_lt ((Nat.mul_le_mul_left A hprod).trans
    (Nat.le_mul_of_pos_right _ (by positivity))) bound, ?_⟩
  by_contra! ge
  have ex : x ≤ x^(f-1+(i-1)+(j-1)+(k-1)+(l-1)) := Nat.le_self_pow (by omega) _
  have big := Nat.mul_le_mul al wt
  rw [← mul_assoc A] at big
  exact (by decide : ¬899118225*(78^2*117^4) < 10^21)
    (lt_of_le_of_lt (big.trans (Nat.mul_le_mul_left _ ex)) bound)

private lemma prefix_cases {b c d : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 1 ≤ d)
    (sm : core b c d*104^5 < 10^21) (bad : ¬3 ∣ sigma 1 (core b c d)) :
    (core b c d = 899118225 ∧ sigma 1 (core b c d) = 1731823184) ∨
    (core b c d = 22477955625 ∧ sigma 1 (core b c d) = 43630771184) := by
  have bc : b < 5 := by
    by_contra! ge
    exact (by decide : ¬ core 5 2 1 * 104^5 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower ge hc hd)) sm)
  have cc : c < 4 := by
    by_contra! ge
    exact (by decide : ¬ core 2 4 1 * 104^5 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower hb ge hd)) sm)
  have dc : d < 3 := by
    by_contra! ge
    exact (by decide : ¬ core 2 2 3 * 104^5 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower hb hc ge)) sm)
  have ce : c = 2 := by
    by_contra! ne
    rw [sigma_core,show c = 3 by omega,sigma_one_apply_prime_pow (by decide : Nat.Prime 47)] at bad
    exact bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _)
  have de : d = 1 := by
    by_contra! ne
    rw [sigma_core,show d = 2 by omega,sigma_one_apply_prime_pow (by decide : Nat.Prime 67)] at bad
    exact bad (dvd_mul_of_dvd_right (by decide) _)
  subst c d
  rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 47),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 67)] at bad ⊢
  rcases (show b = 2 ∨ b = 3 ∨ b = 4 by omega) with rfl | rfl | rfl
  · decide
  · exact (bad (by decide)).elim
  · decide

private lemma progressions {z r m u v : ℕ} (hr : r < m) (h : z + m*u = r + m*v) :
    ∃ y, z = r + m*y := by
  have hu : u ≤ v := by
    by_contra! lt
    have hle := Nat.mul_le_mul_left m (show v+1 ≤ u from lt)
    rw [mul_add,mul_one] at hle
    omega
  obtain ⟨y,ey⟩ := Nat.exists_eq_add_of_le hu
  rw [ey,mul_add] at h
  exact ⟨y,by omega⟩

private lemma product_cases {A B z : ℕ}
    (ab : (A = 899118225 ∧ B = 1731823184) ∨ (A = 22477955625 ∧ B = 43630771184))
    (hn : A*z < 10^21) (mz : z%3 = 1) (d : 16*B ∣ A*z+11) :
    ∃ j : Fin 13, z = 46300783909 + 83127512832*j.val := by
  obtain ⟨k,hk⟩ := d
  rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have ez : z + 27709170944*(435585571*z+6) = 18591612965 + 27709170944*(13423946609*k) := by
      linarith only [hk]
    obtain ⟨y,ey⟩ := progressions (by decide) ez
    clear ez hk k
    subst z
    have hy : y < 40 := by linarith only [hn]
    clear hn
    rw [Nat.add_mod,Nat.mul_mod] at mz
    change (2+2*(y%3)%3)%3 = 1 at mz
    have ym : y = 1+3*(y/3) := by omega
    refine ⟨⟨y/3, by omega⟩, ?_⟩
    change 18591612965 + 27709170944*y = 46300783909 + 83127512832*(y/3)
    linarith only [ym]
  · have ez : z + 698092338944*(1092547471*z+1) = 324851580141 + 698092338944*(33930978073*k) := by
      linarith only [hk]
    obtain ⟨y,ey⟩ := progressions (by decide) ez
    clear ez hk k
    linarith only [hn,ey,Nat.zero_le y]

private lemma product_sieve {x z : ℕ} (hx : x.Prime) (xl : 69 ≤ x) (xu : x ≤ 256)
    (mx : (x+1)%3 = 2) (ex : 2 ∣ x+1) (fx : ¬5 ∣ x+1) (dz : x ∣ z)
    (cases : ∃ j : Fin 13, z = 46300783909 + 83127512832*j.val) : False := by
  have check : ∀ j : Fin 13, ∀ i : Fin 32,
      (46300783909 + 83127512832*j.val) % (73+6*i.val) = 0 →
      (73+6*i.val).Prime → 5 ∣ 73+6*i.val+1 := by decide +kernel
  obtain ⟨j,rfl⟩ := cases
  let i : Fin 32 := ⟨(x-73)/6, by omega⟩
  have ei : 73+6*i.val = x := by change 73+6*((x-73)/6)=x; omega
  have c := check j i
  rw [ei] at c
  exact fx (c (Nat.mod_eq_zero_of_dvd dz) hx)

private lemma successor_even {x : ℕ} (hx : x.Prime) (hl : 69 ≤ x) : 2 ∣ x+1 := by
  rcases hx.eq_two_or_odd with h|h <;> omega

private lemma prime_residue {a : ℕ} (ha : a.Prime) (al : 39 ≤ a) (hh : ¬3 ∣ a+1) :
    (a+1)%3=2 := by
  have ne : ¬3 ∣ a := fun h => (by omega : 3 ≠ a)
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) ha).mp h)
  omega

private lemma small_gap {n s t : ℕ} (h : s=2*n+t)
    (ht : t=2 ∨ t=7 ∨ t=11 ∨ t=22) (dn : 3 ∣ n) (ds : 2 ∣ s)
    (sm : s%3=1) : t=22 := by omega

private lemma not_three {n s t : ℕ} (h : s=2*n+t) (ht : t=2 ∨ t=7 ∨ t=11 ∨ t=22)
    (dn : 3 ∣ n) : ¬3 ∣ s := by omega

private lemma mod_prod {A a b c d e : ℕ} (hm : A%3=2)
    (ha : a%3=2) (hb : b%3=2) (hc : c%3=2) (hd : d%3=2) (he : e%3=2) :
    (A*a*b*c*d*e)%3=1 := by
  rw [Nat.mul_mod _ e, Nat.mul_mod _ d, Nat.mul_mod _ c, Nat.mul_mod _ b,
    Nat.mul_mod _ a, hm,ha,hb,hc,hd,he]

private lemma forbidden {A B x p q r s t : ℕ}
    (ab : (A = 899118225 ∧ B = 1731823184) ∨ (A = 22477955625 ∧ B = 43630771184))
    (hn : A*x*p*q*r*s < 10^21)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (xl : 69 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (eq : B*(x+1)*(p+1)*(q+1)*(r+1)*(s+1) = 2*(A*x*p*q*r*s)+t) : False := by
  obtain ⟨da,db,mb,fa,al⟩ : 3 ∣ A ∧ 2 ∣ B ∧ B%3=2 ∧ 5 ∣ A ∧ 899118225 ≤ A := by
    rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have h₃ : 3 ∣ A*x*p*q*r*s := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da _) _) _) _) _
  have even : 2 ∣ B*(x+1)*(p+1)*(q+1)*(r+1)*(s+1) := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db _) _) _) _) _
  have bad : ¬3 ∣ B*(x+1)*(p+1)*(q+1)*(r+1)*(s+1) := not_three eq ht h₃
  have mx := prime_residue hx (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _))
  have mp := prime_residue hp (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _))
  have mq := prime_residue hq (by omega) (fun h => bad (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
  have mr := prime_residue hr (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have ms := prime_residue hs (by omega) (fun h => bad (dvd_mul_of_dvd_right h _))
  have tt := small_gap eq ht h₃ even (mod_prod mb mx mp mq mr ms)
  have ex := successor_even hx xl
  have ep := successor_even hp (by omega)
  have eq' := successor_even hq (by omega)
  have er := successor_even hr (by omega)
  have es := successor_even hs (by omega)
  have fx : ¬5 ∣ x+1 := by
    intro h
    have ds := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h B) (p+1)) (q+1)) (r+1)) (s+1)
    have dn := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left fa x) p) q) r) s
    omega
  have all : 32*B ∣ 2*(A*x*p*q*r*s)+t := by
    rw [← eq,show 32*B=B*2*2*2*2*2 by ring]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl B) ex) ep) eq') er) es
  have dz : 16*B ∣ A*(x*p*q*r*s)+11 := by
    obtain ⟨k,hk⟩ := all
    exact ⟨k,by linarith only [hk,tt]⟩
  have mz : (x*p*q*r*s)%3 = 1 := by
    rw [Nat.mul_mod _ s, Nat.mul_mod _ r, Nat.mul_mod _ q, Nat.mul_mod _ p,
      show x%3=1 by omega,show p%3=1 by omega,show q%3=1 by omega,
      show r%3=1 by omega,show s%3=1 by omega]
  have xu : x ≤ 256 := by
    by_contra! ge
    exact (by decide : ¬899118225*257*257*257*257*257 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul al ge) (by omega)) (by omega)) (by omega)) (by omega)) hn)
  have bound : A*(x*p*q*r*s) < 10^21 := by simpa only [← mul_assoc] using hn
  exact product_sieve hx xl xu mx ex fx (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right x p) q) r) s) (product_cases ab bound mz dz)

private lemma exclude {b c d x p q r s f i j k l : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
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
  have lm : 19130175 ≤ core b c d := lower hb hc hd
  have mx := Nat.mul_le_mul lm lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have mr := Nat.mul_le_mul mq lr
  have qu : q < 20000 := by
    by_contra! ge
    have qq := ge.trans (Nat.le_self_pow hj.ne' q)
    have rr := (ge.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    have ss := (ge.trans (qr.trans rs).le).trans (Nat.le_self_pow hl.ne' s)
    exact (by decide : ¬19130175*69*69*20000*20000*20000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) ss) hn)
  have ru : r < 1000000 := by
    by_contra! ge
    have rr := ge.trans (Nat.le_self_pow hk.ne' r)
    have ss := (ge.trans rs.le).trans (Nat.le_self_pow hl.ne' s)
    exact (by decide : ¬19130175*69*69*69*1000000*1000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mq rr) ss) hn)
  have su : s < 1000000000 := by
    by_contra! ge
    exact (by decide : ¬19130175*69*69*69*69*1000000000 < 10^21)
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
  have c2 : 2 ≤ c := by
    by_contra! sm
    rw [sigma_core,show c=1 by omega,pow_one,sigma_prime (by decide : Nat.Prime 47)] at bad
    exact bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _)
  have hdiv : core 2 2 1 ∣ core b c d := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 243) (pow_dvd_pow 5 hb))
      (pow_dvd_pow 47 c2)) (pow_dvd_pow 67 hd)
  have dv : core 2 2 1*x*p*q*r ∣ m := Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul hdiv (dvd_pow_self _ hf.ne')) (dvd_pow_self _ hi.ne'))
      (dvd_pow_self _ hj.ne')) (dvd_pow_self _ hk.ne')
  have hd' := deficient_bound hdef (dvd_mul_of_dvd_left dv (s^l))
    (lt_of_le_of_lt (Nat.le_of_dvd mp' dv)
      (lt_mul_of_one_lt_right mp' (hs.one_lt.trans_le (Nat.le_self_pow hl.ne' s))))
  obtain ⟨hm,hwt⟩ := four_primes hx hp hq hr xl xp pq qr hd'
  obtain ⟨smallA,deg⟩ := higher xl xp pq qr rs hf hi hj hk hl
    (show 899118225 ≤ core b c d from lower hb c2 hd) hm (weighted xl xp pq qr rs hwt) hn
  have ab' := prefix_cases hb c2 hd smallA bad
  rw [show f = 1 by omega,show i = 1 by omega,show j = 1 by omega,
    show k = 1 by omega,show l = 1 by omega] at eq hn
  simp only [pow_one,sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_prime hr,sigma_prime hs] at eq hn
  exact forbidden ab' hn hx hp hq hr hs xl xp pq qr rs gaps eq

end FivePrimes

open FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  obtain rfl : 47 = w := hc.2.1
  obtain rfl : 67 = y := hd.2.1
  obtain rfl : 5 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = core b c d * x^f * p^i * q^j * r^k * s^l := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hb.2.2.1 hc.2.2.1 hd.2.2.1 hf hi hj hk hl' hx hp hq hr hs xl
    (by omega) (by omega) (by omega) (by omega) hn hw hdef
