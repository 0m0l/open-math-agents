import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

-- Credit: @para1lel

/-
We prove the conclusion for all x ≥ 41 directly. Divisors of 8325
cover [37,2775] by subset sums. The interval lifts through all factors.
Deficiency gives 19(a+xw) ≤ xa, where a=pqr and w=pq+pr+qr. Besides
xpqr ≥ 76⁴, squaring and using AM–GM gives x³a ≥ 4332³. This bounds
the total degree of the five tail primes by eight. Modulo 3, 4 and 11
leave a single repeated prime or three squares. Euclidean product
congruences exclude every remaining case.
-/

namespace FivePrimes

open Finset ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 37 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 148) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [1,3,5], [1,9], [], [3,9], [1,3,9], [5,9], [1,5,9],
    [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [], [3,5,15], [1,3,5,15], [1,9,15], [1,25],
    [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15], [1,5,25], [3,5,9,15], [1,3,5,9,15], [1,3,5,25],
    [1,9,25], [], [3,9,25], [1,3,9,25], [5,9,25], [1,5,9,25], [1,15,25], [3,5,9,25], [1,3,5,9,25],
    [1,3,15,25], [5,15,25], [1,5,15,25], [1,9,37], [3,5,15,25], [1,3,5,15,25], [1,9,15,25], [5,9,37],
    [3,9,15,25], [1,3,9,15,25], [5,9,15,25], [1,5,9,15,25], [1,3,15,37], [3,5,9,15,25],
    [1,3,5,9,15,25], [5,9,45], [3,5,15,37], [1,3,5,15,37], [1,9,15,37], [1,25,37], [3,9,15,37],
    [1,3,9,15,37], [5,9,15,37], [1,5,9,15,37], [1,5,25,37], [3,5,9,15,37], [1,3,5,9,15,37],
    [1,3,5,25,37], [1,9,25,37], [1,3,9,15,45], [3,9,25,37], [1,3,9,25,37], [5,9,25,37], [1,5,9,25,37],
    [1,15,25,37], [3,5,9,25,37], [1,3,5,9,25,37], [1,3,15,25,37], [5,15,25,37], [1,5,15,25,37],
    [5,9,25,45], [3,5,15,25,37], [1,3,5,15,25,37], [1,9,15,25,37], [1,3,5,9,25,45], [3,9,15,25,37],
    [1,3,9,15,25,37], [5,9,15,25,37], [1,5,9,15,25,37], [3,5,15,25,45], [3,5,9,15,25,37],
    [1,3,5,9,15,25,37], [5,9,37,45], [3,9,15,25,45], [1,3,9,15,25,45], [5,9,15,25,45],
    [1,5,9,15,25,45], [1,3,15,37,45], [3,5,9,15,25,45], [1,3,5,9,15,25,45], [5,9,15,75],
    [3,5,15,37,45], [1,3,5,15,37,45], [1,9,15,37,45], [1,25,37,45], [3,9,15,37,45], [1,3,9,15,37,45],
    [5,9,15,37,45], [1,5,9,15,37,45], [1,5,25,37,45], [3,5,9,15,37,45], [1,3,5,9,15,37,45],
    [1,3,5,25,37,45], [1,9,25,37,45], [1,3,5,9,25,75], [3,9,25,37,45], [1,3,9,25,37,45],
    [5,9,25,37,45], [1,5,9,25,37,45], [1,15,25,37,45], [3,5,9,25,37,45], [1,3,5,9,25,37,45],
    [1,3,15,25,37,45], [5,15,25,37,45], [1,5,15,25,37,45], [5,9,15,25,75], [3,5,15,25,37,45],
    [1,3,5,15,25,37,45], [1,9,15,25,37,45], [1,3,5,9,15,25,75], [3,9,15,25,37,45], [1,3,9,15,25,37,45],
    [5,9,15,25,37,45], [1,5,9,15,25,37,45], [1,25,37,75], [3,5,9,15,25,37,45], [1,3,5,9,15,25,37,45],
    [5,9,15,37,75], [1,5,9,15,37,75], [1,5,25,37,75], [3,5,9,15,37,75], [1,3,5,9,15,37,75],
    [1,3,5,25,37,75], [1,9,25,37,75]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 147) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 ∧ t ≠ 36) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 8325 ∧ d ≤ 75) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 148, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 11 ∧ i.val ≠ 22 ∧ i.val ≠ 36) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 8325 ∧ d ≤ 75) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 148 := ⟨t, by omega⟩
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

private lemma base_cover : Covers 8325 2775 := by
  have h : Limited 8325 75 147 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 111 (by decide)
  have h := extend h 185 (by decide)
  have h := extend h 225 (by decide)
  have h := extend h 333 (by decide)
  have h := extend h 555 (by decide)
  have h := extend h 925 (by decide)
  have h := extend h 1665 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 8325 ∣ m) (ht : t ≤ 147) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 ∧ t ≠ 36) :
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

private lemma digits3 : Digits 3 5 := by
  let f : Fin 3 → List ℕ := fun i =>
    [[], [1], [5]][i.val]!
  have h : ∀ i : Fin 3, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 5) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 3 = i.val := by decide +kernel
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
      (f i).sum ≤ 73 ∧ (f i).sum % 5 = i.val := by decide +kernel
  intro t
  let i : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits37 : Digits 37 225 := by
  let f : Fin 37 → List ℕ := fun i =>
    [[], [1], [5,9,25], [3], [1,3], [5], [1,5], [1,3,15,25], [3,5], [1,3,5], [1,9], [3,5,15,25], [3,9],
    [1,3,9], [5,9], [1,5,9], [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [5,9,45],
    [3,5,15], [1,3,5,15], [1,9,15], [1,25], [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15], [1,5,25],
    [3,5,9,15], [1,3,5,9,15], [1,3,5,25], [1,9,25], [1,3,9,15,45]][i.val]!
  have h : ∀ i : Fin 37, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 225) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 37 = i.val := by decide +kernel
  intro t
  let i : Fin 37 := ⟨t % 37, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 37*p + 73 ≤ hi) (e : ℕ) :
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

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 8325 ∣ m)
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

private def Good (m : ℕ) := 8325 ∣ m ∧ ∃ hi, Covers m hi ∧ 3 * hi = m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 3*(2*p + 37) ≤ m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he]

private def core (b c : ℕ) := 81*5^b*37^c

private lemma prefix_good {b c : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) :
    Good (core b c) := by
  have h₀ := scale_initial base_cover (by decide : 0 < 3) digits3
    (by decide) (by decide) (by decide) 2
  have h₁ := scale_initial h₀ (by decide : 0 < 5) digits5 (by decide) (by decide)
    (by decide) (b-2)
  have h₂ := scale_initial h₁ (by decide : 0 < 37) digits37
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 37*37+73 ≤ 2775*3^2) (Nat.le_mul_of_pos_right _ (by positivity))) (c-1)
  have hm : 8325 * 3^2 * 5^(b-2) * 37^(c-1) = 81 * 5^b * 37^c := by
    have h₅ : 5^b = 5^2*5^(b-2) := by rw [← pow_add, Nat.add_sub_of_le hb]
    have h₃₇ : 37^c = 37^1*37^(c-1) := by rw [← pow_add, Nat.add_sub_of_le hc]
    rw [h₅,h₃₇]; ring
  rw [hm] at h₂
  have hd : 8325 ∣ 81*5^b*37^c := by
    rw [← hm]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have good : Good (81 * 5^b * 37^c) := ⟨hd,_,h₂,by rw [← hm]; ring⟩
  exact good

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 37 < p) (b c : ℕ) :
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
    121*sigma 1 (5^b)*sigma 1 (37^c) := by
  have cp : (81*5^b).Coprime (37^c) := ((by decide : Nat.Coprime 81 37).mul_left
    ((by decide : Nat.Coprime 5 37).pow_left b)).pow_right c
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

private lemma cubic_am (a b c : ℕ) : 27*(a*b*c) ≤ (a+b+c)^3 := by
  zify
  have ha := mul_nonneg (sq_nonneg ((a:ℤ)-b)) (show (0:ℤ) ≤ c by positivity)
  have hb := mul_nonneg (sq_nonneg ((a:ℤ)+b-2*c))
    (show (0:ℤ) ≤ 4*(a+b)+c by positivity)
  linarith only [ha,hb]

private lemma weighted {x p q r : ℕ}
    (hx : 0 < x) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : 19*(p*q*r+x*(p*q+p*r+q*r)) ≤ x*(p*q*r)) :
    4332^3 ≤ x^3*(p*q*r) := by
  let a := p*q*r
  let w := p*q+p*r+q*r
  change 19*(a+x*w) ≤ x*a at h
  have ap : 0 < a := by unfold a; positivity
  have bound : 4*19^2*w ≤ x*a := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < x*a by positivity)
    calc
      _ = 19^2*(4*(a*(x*w))) := by ring
      _ ≤ 19^2*(a+x*w)^2 := Nat.mul_le_mul_left _ (pair_mean _ _)
      _ = (19*(a+x*w))^2 := (mul_pow _ _ _).symm
      _ ≤ (x*a)^2 := Nat.pow_le_pow_left h 2
      _ = _ := by ring
  have hw : 27*a^2 ≤ w^3 := by
    unfold w a
    rw [show (p*q*r)^2 = p*q*(p*r)*(q*r) by ring]
    exact cubic_am _ _ _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a^2 by positivity)
  calc
    _ = (4*19^2)^3*(27*a^2) := by ring
    _ ≤ (4*19^2)^3*w^3 := Nat.mul_le_mul_left _ hw
    _ = (4*19^2*w)^3 := (mul_pow _ _ _).symm
    _ ≤ (x*a)^3 := Nat.pow_le_pow_left bound 3
    _ = _ := by unfold a; ring

private lemma four_primes {x p q r : ℕ} (hx : x.Prime) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (xl : 41 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (h : sigma 1 (core 2 1*x*p*q*r) < 2*(core 2 1*x*p*q*r)) : 76^4 ≤ x*p*q*r ∧ 4332^3 ≤ x^3*(p*q*r) := by
  have cx := prefix_coprime hx (by omega) 2 1
  have cp := (prefix_coprime hp (by omega) 2 1).mul_right
    ((Nat.coprime_primes hp hx).mpr xp.ne')
  have cq := ((prefix_coprime hq (by omega) 2 1).mul_right
    ((Nat.coprime_primes hq hx).mpr (by omega))).mul_right
    ((Nat.coprime_primes hq hp).mpr pq.ne')
  have cr := (((prefix_coprime hr (by omega) 2 1).mul_right
    ((Nat.coprime_primes hr hx).mpr (by omega))).mul_right
    ((Nat.coprime_primes hr hp).mpr (by omega))).mul_right
    ((Nat.coprime_primes hr hq).mpr qr.ne')
  have sig : sigma 1 (core 2 1) = 142538 := by
    rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 37)]
    decide
  rw [isMultiplicative_sigma.map_mul_of_coprime cr.symm,
    isMultiplicative_sigma.map_mul_of_coprime cq.symm,
    isMultiplicative_sigma.map_mul_of_coprime cp.symm,
    isMultiplicative_sigma.map_mul_of_coprime cx.symm,
    sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_prime hr,sig] at h
  change 142538*(x+1)*(p+1)*(q+1)*(r+1) < 2*(74925*x*p*q*r) at h
  have hl : 19*(p*q*r+x*q*r+x*p*r+x*p*q) ≤ x*p*q*r := by
    linarith only [h,Nat.zero_le (x*p*q*r),Nat.zero_le (x*p),Nat.zero_le (x*q),Nat.zero_le (x*r),
      Nat.zero_le (p*q),Nat.zero_le (p*r),Nat.zero_le (q*r),Nat.zero_le x,Nat.zero_le p,
      Nat.zero_le q,Nat.zero_le r]
  have ht : 19*(p*q*r+x*(p*q+p*r+q*r)) ≤ x*(p*q*r) := by
    linarith only [hl]
  refine ⟨?_,weighted hx.pos hp.pos hq.pos hr.pos ht⟩
  apply Nat.le_of_mul_le_mul_right _ (pow_pos
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hx.pos hp.pos) hq.pos) hr.pos) 3)
  calc
    _ = 19^4*(256*((p*q*r)*(x*q*r)*(x*p*r)*(x*p*q))) := by ring
    _ ≤ 19^4*(p*q*r+x*q*r+x*p*r+x*p*q)^4 := Nat.mul_le_mul_left _ (four_mean _ _ _ _)
    _ = (19*(p*q*r+x*q*r+x*p*r+x*p*q))^4 := (mul_pow _ _ _).symm
    _ ≤ (x*p*q*r)^4 := Nat.pow_le_pow_left hl _
    _ = _ := by ring

private lemma lower {u v b c : ℕ} (hb : u ≤ b) (hc : v ≤ c) :
    core u v ≤ core b c := Nat.mul_le_mul
      (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right (by decide : 0 < 5) hb))
      (Nat.pow_le_pow_right (by decide) hc)

private lemma force {A x p q r s f i j k l : ℕ}
    (al : 74925 ≤ A) (xl : 41 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hm : 76^4 ≤ x*p*q*r) (hw : 4332^3 ≤ x^3*(p*q*r)) (hn : A*x^f*p^i*q^j*r^k*s^l < 10^21) :
    A*76^5 < 10^21 ∧ f+i+j+k+l ≤ 8 := by
  have sl : 76 ≤ s := by
    by_contra! ge
    exact (by decide : ¬76^4 ≤ 75*75*75*75) (hm.trans (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)))
  have eq : A*x^f*p^i*q^j*r^k*s^l =
      A*(x*p*q*r*s)*(x^(f-1)*p^(i-1)*q^(j-1)*r^(k-1)*s^(l-1)) := by
    rw [show x^f = x*x^(f-1) by rw [← pow_succ', Nat.sub_add_cancel hf],
      show p^i = p*p^(i-1) by rw [← pow_succ', Nat.sub_add_cancel hi],
      show q^j = q*q^(j-1) by rw [← pow_succ', Nat.sub_add_cancel hj],
      show r^k = r*r^(k-1) by rw [← pow_succ', Nat.sub_add_cancel hk],
      show s^l = s*s^(l-1) by rw [← pow_succ', Nat.sub_add_cancel hl]]
    ring
  rw [eq] at hn
  have bd : A*76^5*41^(f-1+(i-1)+(j-1)+(k-1)+(l-1)) < 10^21 := by
    rw [pow_succ 76 4,pow_add,pow_add,pow_add,pow_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left A (Nat.mul_le_mul hm sl))
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_left xl _) (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (by omega) _))) hn
  refine ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) bd,?_⟩
  by_contra! ge
  have xs : 4332 ≤ x*s := by
    by_contra! small
    have big : 4332^3 ≤ (x*s)^3 := by
      rw [mul_pow,show s^3=s*s*s by ring]
      exact hw.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (by omega)
        (by omega)) (by omega)))
    exact (by decide : ¬4332^3 ≤ 4331^3) (big.trans (Nat.pow_le_pow_left (by omega) _))
  have rep : x^4 ≤ x^(f-1)*p^(i-1)*q^(j-1)*r^(k-1)*s^(l-1) := by
    have ex : 4 ≤ f-1+(i-1)+(j-1)+(k-1)+(l-1) := by omega
    apply (Nat.pow_le_pow_right (show 0 < x by omega) ex).trans
    simp only [pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (le_refl _) (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _)
  have prod : 4332^3*4332*41 ≤ x*p*q*r*s*x^4 := by
    rw [show x*p*q*r*s*x^4 = x^3*(p*q*r)*(x*s)*x by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul hw xs) xl
  rw [mul_assoc A] at hn
  exact (by decide : ¬74925*(4332^3*4332*41) < 10^21)
    (lt_of_le_of_lt (Nat.mul_le_mul al (prod.trans (Nat.mul_le_mul_left _ rep))) hn)

private def casesAB (a b : ℕ) : Prop :=
  (a = 74925 ∧ b = 142538) ∨
  (a = 3795176025 ∧ b = 7225254971) ∨
  (a = 1873125 ∧ b = 3591038) ∨
  (a = 94879400625 ∧ b = 182029810721) ∨
  (a = 46828125 ∧ b = 89803538) ∨
  (a = 1170703125 ∧ b = 2245116038) ∨
  (a = 29267578125 ∧ b = 56127928538)

private def total (b c : ℕ) := 121*(∑ i ∈ range (b+1), 5^i : ℕ) *
    (∑ i ∈ range (c+1), 37^i)

private lemma classify {b c : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c)
    (hn : core b c * 76^5 < 10^21) (hs : ¬3 ∣ sigma 1 (core b c))
    (ht : ¬5 ∣ sigma 1 (core b c)) : casesAB (core b c) (sigma 1 (core b c)) := by
  have bu : b < 12 := by
    by_contra! ge
    exact (by decide : ¬core 12 1 * 76^5 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower ge hc)) hn)
  have cu : c < 6 := by
    by_contra! ge
    exact (by decide : ¬core 2 6 * 76^5 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower hb ge)) hn)
  have sig : sigma 1 (core b c) = total b c := by
    rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 37)]
    rfl
  rw [sig] at hs ht ⊢
  have check : ∀ b : Fin 12, ∀ c : Fin 6,
      2 ≤ b.val → 1 ≤ c.val → core b c * 76^5 < 10^21 →
      ¬3 ∣ total b c → ¬5 ∣ total b c → casesAB (core b c) (total b c) := by
    unfold casesAB
    decide +kernel
  exact check ⟨b,bu⟩ ⟨c,cu⟩ hb hc hn hs ht

private def gap (b : ℕ) := if b%3 = 1 then 11 else 1

private lemma residue_one {p : ℕ} (hp : p.Prime) (pl : 41 ≤ p) (op : Odd p)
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

private def start (e : ℕ) := if e = 2 then 41 else 43

private def sieve (e n : ℕ) : List ℕ :=
  ((List.range (n/6+1)).map fun i => start e + 6*i).filter fun p =>
    decide (p ≤ n ∧ p.gcd 3710369067405 = 1)

private lemma residue {p e : ℕ} (hp : p.Prime) (op : Odd p) (lo : 41 ≤ p)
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

private lemma sieve_mem {p e n : ℕ} (hp : p.Prime) (op : Odd p) (lo : 41 ≤ p)
    (he : 1 ≤ e ∧ e ≤ 3) (bad : ¬3 ∣ sigma 1 (p^e)) (hi : p ≤ n) : p ∈ sieve e n := by
  have hm := residue hp op lo he bad
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨(p - start e) / 6, List.mem_range.mpr (by omega), ?_⟩, ?_⟩
  · unfold start
    split <;> split at hm <;> omega
  apply decide_eq_true
  refine ⟨hi,?_⟩
  apply hp.coprime_iff_not_dvd.mpr
  change ¬p ∣ 3*5*7*11*13*17*19*23*29*31*37
  simp only [hp.dvd_mul]
  intro h
  rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h <;>
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private lemma double_gap {a b t q r : ℕ} (ha : 3 ∣ a)
    (hq : q.Prime) (hr : r.Prime) (oq : Odd q) (or' : Odd r) (ql : 41 ≤ q) (qr : q < r)
    (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (h : b*(q+1)*(r+1) = 2*(a*(q*r))+t) : 18*b ∣ (a+17*b)*(q*r)+(gap b+17*b) := by
  have bn : ¬3 ∣ b*(q+1)*(r+1) := by
    have := dvd_mul_of_dvd_left ha (q*r)
    omega
  have qe := residue_one hq ql oq
    (fun h => bn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have re := residue_one hr (ql.trans qr.le) or' (fun h => bn (dvd_mul_of_dvd_right h _))
  obtain ⟨u,hu⟩ : ∃ u, q = 6*u+1 := ⟨q/6,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v, r = 6*v+1 := ⟨r/6,by omega⟩
  have tt : t = 2*gap b := by
    have be : b*(q+1)*(r+1) = 6*(b*(6*u*v+2*u+2*v))+4*b := by rw [hu,hv]; ring
    have := dvd_mul_of_dvd_left ha (q*r)
    unfold gap
    split <;> omega
  rw [tt] at h
  have hm : 18*b ∣ (a+17*b)*(q*r)+(gap b+17*b) := by
    refine ⟨35*u*v+6*u+6*v+2,?_⟩
    rw [hu,hv] at h ⊢
    linarith only [h]
  exact hm

private def smallmod (M L : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_ => false
  | fuel+1,u,v,a,b =>
    decide (0 < b ∧ b + v*L < M) ||
      smallmod M L fuel v (u%v) b ((a+M-(u/v*b)%M)%M)

private def blocked (a b : ℕ) : Bool :=
  smallmod (18*b) (10^21/a) 30 (18*b) ((a+17*b)%(18*b)) 0 (gap b+17*b)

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

private lemma blocked_sound {a b z : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : a*z < 10^21)
    (hd : 18*b ∣ (a+17*b)*z + (gap b+17*b)) (h : blocked a b = true) : False := by
  have hz : z ≤ 10^21/a := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hn.le)
  have hu : 18*b ∣ 18*b*z + 0 := by rw [add_zero]; exact dvd_mul_right _ _
  refine smallmod_sound (by positivity) hz _ _ _ _ _ hu ?_ h
  rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢
  rw [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]
  rw [Nat.add_mod,Nat.mul_mod] at hd
  exact hd

private lemma single_res {x : ℕ} (hx : x.Prime) (xl : 41 ≤ x) (ox : Odd x)
    (h : ¬3 ∣ sigma 1 x) : sigma 1 x % 3 = 2 := by
  rw [sigma_prime hx] at h ⊢
  have := residue_one hx xl ox h
  omega

private lemma power_res {x e : ℕ} (hx : x.Prime) (xl : 41 ≤ x) (ox : Odd x)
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

private lemma exponents {A B x p q r s e f t : ℕ} (da : 3 ∣ A) (mb : B%3=2)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 41 ≤ x) (pl : 41 ≤ p) (ql : 41 ≤ q) (qr : q < r) (rs : r < s)
    (ee : 1 ≤ e) (ff : 1 ≤ f) (fe : f ≤ e) (ef : e+f ≤ 5)
    (ht : t = 2) (he : B*sigma 1 (x^e)*sigma 1 (p^f)*sigma 1 q*sigma 1 r*sigma 1 s =
      2*(A*x^e*p^f*q*r*s)+t) : 2 ≤ e ∧ f=1 := by
  by_contra! ne
  have eu : e ≤ 3 := by omega
  have mul : 3 ∣ A*x^e*p^f*q*r*s := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da _) _) _) _) _
  have bad : ¬3 ∣ B*sigma 1 (x^e)*sigma 1 (p^f)*sigma 1 q*sigma 1 r*sigma 1 s := by omega
  have bx : ¬3 ∣ sigma 1 (x^e) := fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _)
  have bp : ¬3 ∣ sigma 1 (p^f) := fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _)
  have mx := power_res hx xl ox bx ⟨ee,eu⟩
  have mp := power_res hp pl op bp ⟨ff,fe.trans eu⟩
  have mq := single_res hq ql oq (fun h => bad (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
  have mr := single_res hr (by omega) or' (fun h => bad (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right h _) _))
  have ms := single_res hs (by omega) os (fun h => bad (dvd_mul_of_dvd_right h _))
  have eq : (B*sigma 1 (x^e)*sigma 1 (p^f)*sigma 1 q*sigma 1 r*sigma 1 s)%3=1 := by
    rw [Nat.mul_mod _ (sigma 1 s),Nat.mul_mod _ (sigma 1 r),Nat.mul_mod _ (sigma 1 q),
      Nat.mul_mod _ (sigma 1 (p^f)),Nat.mul_mod _ (sigma 1 (x^e)),mb,mx,mp,mq,mr,ms]
    split_ifs <;> omega
  omega

private lemma twice {a : ℕ} (o : Odd a) : 2 ∣ a+1 := by
  obtain ⟨k,h⟩ := o
  omega

private def early (a b : ℕ) := smallmod b (10^21/a) 24 b a 0 1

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

private def bound (a b : ℕ) := min 20000 (4*b/(2*a-b))

private def third (a b lo : ℕ) :=
  decide (bound a b ≤ lo) || (sieve 1 (bound a b)).all fun q =>
    decide (q ≤ lo ∨ 10^21 ≤ a*q^3 ∨ b*(q+1)^3 ≤ 2*a*q^3) || blocked (a*q) (b*(q+1))

private def second (a b : ℕ) :=
  (sieve 1 250).all fun p => decide (10^21 ≤ a*p^4) || third (a*p) (b*(p+1)) p

private def firstChoices (e : ℕ) :=
  if e=4 then (List.range 263).filter fun x => decide (41 ≤ x ∧ x.gcd 3710369067405 = 1)
  else sieve e (if e=3 then 1678 else 68726)

private def screen (A B e : ℕ) :=
  (firstChoices e).all fun x =>
    let a := A*x^e
    let b := B*(∑ i ∈ range (e+1), x^i)
    decide (10^21 ≤ a*41^4) || early a (8*b) || second a b

private def squares (A B : ℕ) :=
  (sieve 2 142).all fun x => (sieve 2 263).all fun p =>
    decide (p ≤ x ∨ 10^21 ≤ A*x^2*p^4*41^2) || (sieve 2 1677).all fun q =>
      decide (q ≤ p ∨ 10^21 ≤ A*x^2*p^2*q^2*41^2) ||
        blocked (A*x^2*p^2*q^2) (B*(1+x+x^2)*(1+p+p^2)*(1+q+q^2))

private def coeffs (A B : ℕ) :=
  74925 ≤ A ∧ 0 < B ∧ 3 ∣ A ∧ B%3=2 ∧ 25*B ≤ 48*A ∧
    screen A B 2 = true ∧ screen A B 3 = true ∧ screen A B 4 = true ∧ squares A B = true

private lemma third_sound {a b lo q r s t : ℕ} (ha : 12 ≤ a) (hb : 0 < b) (da : 3 ∣ a)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (ql : 41 ≤ q) (qlo : lo < q) (qu : q ≤ 20000) (qr : q < r) (rs : r < s)
    (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22) (hn : a*q*r*s < 10^21)
    (he : b*(q+1)*(r+1)*(s+1) = 2*(a*q*r*s)+t)
    (hc : third a b lo = true) : False := by
  have d : 0 < 2*a-b := by
    by_contra! ge
    have h₁ : q*r*s+1 ≤ (q+1)*(r+1)*(s+1) := by
      linarith only [Nat.zero_le (q*r),Nat.zero_le (q*s),Nat.zero_le (r*s),Nat.zero_le q,
        Nat.zero_le r,Nat.zero_le s]
    have h₂ := Nat.mul_le_mul (by omega : 2*a ≤ b) h₁
    linarith only [h₂,he,ha,show t ≤ 22 by omega]
  have lt : 2*a*q^3 < b*(q+1)^3 := by
    by_contra! ge
    have h₁ : (r+1)*q ≤ (q+1)*r := by linarith only [qr]
    have h₂ : (s+1)*q ≤ (q+1)*s := by linarith only [qr,rs]
    have h₃ := Nat.mul_le_mul_left (b*(q+1)) (Nat.mul_le_mul h₁ h₂)
    have h₄ := Nat.mul_le_mul_right (r*s) ge
    have tp : 0 < t := by omega
    linarith only [h₃,h₄,congrArg (fun u => u*q^2) he,show 0 < t*q^2 by positivity]
  have lim : q ≤ bound a b := by
    refine le_min qu ((Nat.le_div_iff_mul_le d).mpr ?_)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q^2 from pow_pos hq.pos _)
    have h₁ : (q+1)^3 ≤ q^3+4*q^2 := by nlinarith only [ql]
    have h₂ := congrArg (fun v => v*q^3) (Nat.sub_add_cancel (show b ≤ 2*a by omega))
    linarith only [lt,Nat.mul_le_mul_left b h₁,h₂]
  have mq : q ∈ sieve 1 (bound a b) := by
    refine sieve_mem hq oq ql (by decide) ?_ lim
    rw [pow_one,sigma_prime hq]
    intro h
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h b) (r+1)) (s+1)
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da q) r) s
    omega
  rw [third,Bool.or_eq_true,decide_eq_true_eq] at hc
  have h := List.all_eq_true.mp (hc.resolve_left (by omega)) q mq
  rw [Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (ge|ge|ge)|ok
  · omega
  · have h₁ := Nat.mul_le_mul (Nat.mul_le_mul_left (a*q) qr.le) (qr.trans rs).le
    rw [show a*q^3 = a*q*q*q by ring] at ge
    omega
  · exact lt.not_ge ge
  rw [mul_assoc (a*q)] at hn he
  exact blocked_sound (by positivity) (by positivity) hn
    (double_gap (dvd_mul_of_dvd_left da _) hr hs or' os (ql.trans qr.le) rs ht he) ok

private lemma single_bound {A B x p q r s e t : ℕ} (hx : x.Prime) (xl : 41 ≤ x)
    (pq : p < q) (qr : q < r) (rs : r < s) (ht : 0 < t) (ratio : 25*B ≤ 48*A)
    (he : B*sigma 1 (x^e)*(p+1)*(q+1)*(r+1)*(s+1) = 2*(A*x^e*p*q*r*s)+t) : p ≤ 250 := by
  by_contra! high
  have bound {y : ℕ} (hy : 250 ≤ y) : 250 * (y+1) ≤ 251*y := by omega
  have m := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul ratio (upper_one hx 40 xl e)) (bound (by omega : 250 ≤ p)))
    (bound (by omega : 250 ≤ q))) (bound (by omega : 250 ≤ r))) (bound (by omega : 250 ≤ s))
  linarith only [m,he,ht,Nat.zero_le (A*x^e*p*q*r*s)]

private lemma sorted {A B x p q r s e f t : ℕ} (c : coeffs A B)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 41 ≤ x) (pl : 41 ≤ p) (ql : 41 ≤ q) (qr : q < r) (rs : r < s)
    (ee : 1 ≤ e) (ff : 1 ≤ f) (fe : f ≤ e) (ef : e+f ≤ 5)
    (_xp : e=f → x < p) (pq : f=1 → p < q)
    (ht : t = 2)
    (hn : A*x^e*p^f*q*r*s < 10^21)
    (he : B*sigma 1 (x^e)*sigma 1 (p^f)*sigma 1 q*sigma 1 r*sigma 1 s =
      2*(A*x^e*p^f*q*r*s)+t) : False := by
  obtain ⟨al,bp,da,mb,ratio,c₂,c₃,c₄,_⟩ := c
  obtain ⟨el,rfl⟩ := exponents da mb hx hp hq hr hs ox op oq or' os xl pl ql qr rs ee ff fe ef ht he
  have run : screen A B e = true := by
    rcases (show e=2 ∨ e=3 ∨ e=4 by omega) with rfl|rfl|rfl
    · exact c₂
    · exact c₃
    · exact c₄
  have bad : ¬3 ∣ B*sigma 1 (x^e)*sigma 1 (p^1)*sigma 1 q*sigma 1 r*sigma 1 s := by
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da (x^e)) (p^1)) q) r) s
    omega
  have bx : ¬3 ∣ sigma 1 (x^e) := fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _)
  have bp' : ¬3 ∣ sigma 1 (p^1) := fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _)
  rw [pow_one] at hn he
  rw [sigma_prime hp,sigma_prime hq,sigma_prime hr,sigma_prime hs] at he
  have pu := single_bound hx xl (pq rfl) qr rs (by omega) ratio he
  have mp := sieve_mem hp op pl (by decide : 1 ≤ 1 ∧ 1 ≤ 3) bp' pu
  have lx := xl.trans (Nat.le_self_pow (by omega : e ≠ 0) x)
  have single : A*x^e*p^4 < 10^21 := by
    have h := (pq rfl).le
    rw [show A*x^e*p^4=A*x^e*p*p*p*p by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h)
      (h.trans qr.le)) (h.trans (qr.trans rs).le)) hn
  have small' := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pl _)) single
  have qu : q ≤ 20000 := by
    by_contra! ge
    exact (by decide : ¬74925*41*41*20001*20001*20001 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul al lx) pl)
        (by omega)) (by omega)) (by omega)) hn)
  have mx : x ∈ firstChoices e := by
    unfold firstChoices
    split
    · next h =>
      rw [h] at small'
      have xu4 : x < 263 := by
        by_contra! ge
        exact (by decide : ¬74925*263^4*41^4 < 10^21)
          (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul al (Nat.pow_le_pow_left ge _))) small')
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr xu4, decide_eq_true ⟨xl,?_⟩⟩
      apply hx.coprime_iff_not_dvd.mpr
      change ¬x ∣ 3*5*7*11*13*17*19*23*29*31*37
      simp only [hx.dvd_mul]
      intro h
      rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h <;>
        exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
    · refine sieve_mem hx ox xl (by omega) bx ?_
      split
      · next he3 =>
        rw [he3] at small'
        by_contra! ge
        exact (by decide : ¬74925*1679^3*41^4 < 10^21)
          (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul al (Nat.pow_le_pow_left ge _))) small')
      · rw [show e = 2 by omega] at small'
        by_contra! ge
        exact (by decide : ¬74925*68727^2*41^4 < 10^21)
          (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul al (Nat.pow_le_pow_left ge _))) small')
  have h := List.all_eq_true.mp run x mx
  simp only [Bool.or_eq_true,decide_eq_true_eq] at h
  rw [sigma_one_apply_prime_pow hx,ht] at he
  have mx' : 0 < ∑ i ∈ range (e+1), x^i := by
    exact sum_pos (fun _ _ => pow_pos hx.pos _) (nonempty_range_iff.mpr (by omega))
  rcases h with (ge|ok)|run'
  · exact small'.not_ge ge
  · exact four_early (lt_of_lt_of_le (by decide) (Nat.mul_le_mul al lx))
      (Nat.mul_pos bp mx') op oq or' os hn he ok
  have nxt := List.all_eq_true.mp run' p mp
  rw [Bool.or_eq_true,decide_eq_true_eq] at nxt
  exact third_sound (le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul al lx) pl))
    (Nat.mul_pos (Nat.mul_pos bp mx') (Nat.succ_pos p))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da _) _) hq hr hs oq or' os ql
    (pq rfl) qu qr rs (.inl rfl) hn he (nxt.resolve_left single.not_ge)

private lemma three_squares {A B x p q r s t : ℕ} (c : coeffs A B)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 41 ≤ x) (rl : 41 ≤ r) (xp : x < p) (pq : p < q) (rs : r < s)
    (ht : t = 2)
    (hn : A*x^2*p^2*q^2*r*s < 10^21)
    (he : B*sigma 1 (x^2)*sigma 1 (p^2)*sigma 1 (q^2)*sigma 1 r*sigma 1 s =
      2*(A*x^2*p^2*q^2*r*s)+t) : False := by
  obtain ⟨al,bp,da,_,_,_,_,_,run⟩ := c
  have bad : ¬3 ∣ B*sigma 1 (x^2)*sigma 1 (p^2)*sigma 1 (q^2)*sigma 1 r*sigma 1 s := by
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da (x^2)) (p^2)) (q^2)) r) s
    omega
  have small : A*x^2*p^2*q^2*41^2 < 10^21 := by
    rw [pow_two 41,← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ rl) (rl.trans rs.le)) hn
  have qu : q ≤ 1677 := by
    by_contra! ge
    exact (by decide : ¬74925*41^2*41^2*1678^2*41^2 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul al
        (Nat.pow_le_pow_left xl _)) (Nat.pow_le_pow_left (xl.trans xp.le) _))
        (Nat.pow_le_pow_left (by omega) _))) small)
  have bx : ¬3 ∣ sigma 1 (x^2) := fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _)
  have bp' : ¬3 ∣ sigma 1 (p^2) := fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _)
  have bq : ¬3 ∣ sigma 1 (q^2) := fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right h _) _) _)
  have psmall : A*x^2*p^4*41^2 < 10^21 := by
    rw [show A*x^2*p^4=A*x^2*p^2*p^2 by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pq.le _))) small
  have pu : p ≤ 263 := by
    by_contra! ge
    exact (by decide : ¬74925*41^2*264^4*41^2 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul al (Nat.pow_le_pow_left xl _))
        (Nat.pow_le_pow_left ge _))) psmall)
  have xu : x ≤ 142 := by
    by_contra! ge
    exact (by decide : ¬74925*143^2*143^4*41^2 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul al (Nat.pow_le_pow_left ge _))
        (Nat.pow_le_pow_left (show 143 ≤ p by omega) _))) psmall)
  have mx := sieve_mem hx ox xl (by decide : 1 ≤ 2 ∧ 2 ≤ 3) bx xu
  have mp := sieve_mem hp op (by omega) (by decide : 1 ≤ 2 ∧ 2 ≤ 3) bp' pu
  have mq := sieve_mem hq oq (by omega) (by decide : 1 ≤ 2 ∧ 2 ≤ 3) bq qu
  have first := List.all_eq_true.mp run x mx
  have second' := List.all_eq_true.mp first p mp
  rw [Bool.or_eq_true,decide_eq_true_eq] at second'
  have third' := List.all_eq_true.mp (second'.resolve_left (by omega)) q mq
  rw [Bool.or_eq_true,decide_eq_true_eq] at third'
  have ok := third'.resolve_left (by omega)
  have sig {z : ℕ} (hz : z.Prime) : sigma 1 (z^2) = 1+z+z^2 := by
    rw [sigma_one_apply_prime_pow hz]
    simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,zero_add]
  rw [sig hx,sig hp,sig hq,sigma_prime hr,sigma_prime hs] at he
  rw [mul_assoc (A*x^2*p^2*q^2)] at hn he
  have ap : 0 < A := by omega
  have x0 := hx.pos
  have p0 := hp.pos
  have q0 := hq.pos
  exact blocked_sound (by positivity) (by positivity) hn
    (double_gap (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da _) _) _)
      hr hs or' os rl rs (.inl ht) he) ok

private lemma order_11 {A B x p q r s f i j k l t : ℕ} (c : coeffs A B)
    (deg : f+i+j+k+l ≤ 8)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 41 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (ht : t = 2)
    (hn : A*x^f*p^i*q^j*r^k*s^l < 10^21)
    (he : B*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)*sigma 1 (s^l) =
      2*(A*x^f*p^i*q^j*r^k*s^l)+t)
    (vf : f=1) (vi : i=1) : False := by
  subst f
  subst i
  have plow : 41 ≤ p := by omega
  have qlow : 41 ≤ q := by omega
  have rlow : 41 ≤ r := by omega
  have slow : 41 ≤ s := by omega
  have ltxq : x < q := by omega
  have ltxr : x < r := by omega
  have ltxs : x < s := by omega
  have ltpr : p < r := by omega
  have ltps : p < s := by omega
  have ltqs : q < s := by omega
  rcases (by omega : j=1 ∨ j=2 ∨ j=3 ∨ j=4) with rfl|rfl|rfl|rfl
  · rcases (by omega : k=1 ∨ k=2 ∨ k=3 ∨ k=4) with rfl|rfl|rfl|rfl
    · rcases (by omega : l=1 ∨ l=2 ∨ l=3 ∨ l=4) with rfl|rfl|rfl|rfl
      · refine sorted (e := 1) (f := 1) c hx hp hq hr hs ox op oq or' os
          xl plow qlow qr rs (by decide) (by decide) (by decide) (by decide)
          (fun _ => xp) (fun _ => pq) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · refine sorted (e := 2) (f := 1) c hs hx hp hq hr os ox op oq or'
          slow xl plow pq qr (by decide) (by decide) (by decide) (by decide)
          (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · refine sorted (e := 3) (f := 1) c hs hx hp hq hr os ox op oq or'
          slow xl plow pq qr (by decide) (by decide) (by decide) (by decide)
          (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · refine sorted (e := 4) (f := 1) c hs hx hp hq hr os ox op oq or'
          slow xl plow pq qr (by decide) (by decide) (by decide) (by decide)
          (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · rcases (by omega : l=1 ∨ l=2 ∨ l=3) with rfl|rfl|rfl
      · refine sorted (e := 2) (f := 1) c hr hx hp hq hs or' ox op oq os
          rlow xl plow pq ltqs (by decide) (by decide) (by decide) (by decide)
          (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · refine sorted (e := 2) (f := 2) c hr hs hx hp hq or' os ox op oq
          rlow slow xl xp pq (by decide) (by decide) (by decide) (by decide)
          (fun _ => rs) (by intro h; contradiction) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · refine sorted (e := 3) (f := 2) c hs hr hx hp hq os or' ox op oq
          slow rlow xl xp pq (by decide) (by decide) (by decide) (by decide)
          (by intro h; contradiction) (by intro h; contradiction) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · rcases (by omega : l=1 ∨ l=2) with rfl|rfl
      · refine sorted (e := 3) (f := 1) c hr hx hp hq hs or' ox op oq os
          rlow xl plow pq ltqs (by decide) (by decide) (by decide) (by decide)
          (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · refine sorted (e := 3) (f := 2) c hr hs hx hp hq or' os ox op oq
          rlow slow xl xp pq (by decide) (by decide) (by decide) (by decide)
          (by intro h; contradiction) (by intro h; contradiction) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · have hl₁ : l=1 := by omega
      subst l
      refine sorted (e := 4) (f := 1) c hr hx hp hq hs or' ox op oq os
        rlow xl plow pq ltqs (by decide) (by decide) (by decide) (by decide)
        (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
  · rcases (by omega : k=1 ∨ k=2 ∨ k=3) with rfl|rfl|rfl
    · rcases (by omega : l=1 ∨ l=2 ∨ l=3) with rfl|rfl|rfl
      · refine sorted (e := 2) (f := 1) c hq hx hp hr hs oq ox op or' os
          qlow xl plow ltpr rs (by decide) (by decide) (by decide) (by decide)
          (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · refine sorted (e := 2) (f := 2) c hq hs hx hp hr oq os ox op or'
          qlow slow xl xp ltpr (by decide) (by decide) (by decide) (by decide)
          (fun _ => ltqs) (by intro h; contradiction) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · refine sorted (e := 3) (f := 2) c hs hq hx hp hr os oq ox op or'
          slow qlow xl xp ltpr (by decide) (by decide) (by decide) (by decide)
          (by intro h; contradiction) (by intro h; contradiction) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · rcases (by omega : l=1 ∨ l=2) with rfl|rfl
      · refine sorted (e := 2) (f := 2) c hq hr hx hp hs oq or' ox op os
          qlow rlow xl xp ltps (by decide) (by decide) (by decide) (by decide)
          (fun _ => qr) (by intro h; contradiction) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · refine three_squares c hq hr hs hx hp oq or' os ox op
          qlow xl qr rs xp ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · have hl₁ : l=1 := by omega
      subst l
      refine sorted (e := 3) (f := 2) c hr hq hx hp hs or' oq ox op os
        rlow qlow xl xp ltps (by decide) (by decide) (by decide) (by decide)
        (by intro h; contradiction) (by intro h; contradiction) ht ?_ ?_
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
  · rcases (by omega : k=1 ∨ k=2) with rfl|rfl
    · rcases (by omega : l=1 ∨ l=2) with rfl|rfl
      · refine sorted (e := 3) (f := 1) c hq hx hp hr hs oq ox op or' os
          qlow xl plow ltpr rs (by decide) (by decide) (by decide) (by decide)
          (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · refine sorted (e := 3) (f := 2) c hq hs hx hp hr oq os ox op or'
          qlow slow xl xp ltpr (by decide) (by decide) (by decide) (by decide)
          (by intro h; contradiction) (by intro h; contradiction) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · have hl₁ : l=1 := by omega
      subst l
      refine sorted (e := 3) (f := 2) c hq hr hx hp hs oq or' ox op os
        qlow rlow xl xp ltps (by decide) (by decide) (by decide) (by decide)
        (by intro h; contradiction) (by intro h; contradiction) ht ?_ ?_
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
  · have hk₁ : k=1 := by omega
    subst k
    have hl₁ : l=1 := by omega
    subst l
    refine sorted (e := 4) (f := 1) c hq hx hp hr hs oq ox op or' os
      qlow xl plow ltpr rs (by decide) (by decide) (by decide) (by decide)
      (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
    · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
    · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he

private lemma order_12 {A B x p q r s f i j k l t : ℕ} (c : coeffs A B)
    (deg : f+i+j+k+l ≤ 8)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 41 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (ht : t = 2)
    (hn : A*x^f*p^i*q^j*r^k*s^l < 10^21)
    (he : B*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)*sigma 1 (s^l) =
      2*(A*x^f*p^i*q^j*r^k*s^l)+t)
    (vf : f=1) (vi : i=2) : False := by
  subst f
  subst i
  have plow : 41 ≤ p := by omega
  have qlow : 41 ≤ q := by omega
  have rlow : 41 ≤ r := by omega
  have slow : 41 ≤ s := by omega
  have ltxq : x < q := by omega
  have ltxr : x < r := by omega
  have ltxs : x < s := by omega
  have ltpr : p < r := by omega
  have ltps : p < s := by omega
  have ltqs : q < s := by omega
  rcases (by omega : j=1 ∨ j=2 ∨ j=3) with rfl|rfl|rfl
  · rcases (by omega : k=1 ∨ k=2 ∨ k=3) with rfl|rfl|rfl
    · rcases (by omega : l=1 ∨ l=2 ∨ l=3) with rfl|rfl|rfl
      · refine sorted (e := 2) (f := 1) c hp hx hq hr hs op ox oq or' os
          plow xl qlow qr rs (by decide) (by decide) (by decide) (by decide)
          (by intro h; contradiction) (fun _ => ltxq) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · refine sorted (e := 2) (f := 2) c hp hs hx hq hr op os ox oq or'
          plow slow xl ltxq qr (by decide) (by decide) (by decide) (by decide)
          (fun _ => ltps) (by intro h; contradiction) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · refine sorted (e := 3) (f := 2) c hs hp hx hq hr os op ox oq or'
          slow plow xl ltxq qr (by decide) (by decide) (by decide) (by decide)
          (by intro h; contradiction) (by intro h; contradiction) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · rcases (by omega : l=1 ∨ l=2) with rfl|rfl
      · refine sorted (e := 2) (f := 2) c hp hr hx hq hs op or' ox oq os
          plow rlow xl ltxq ltqs (by decide) (by decide) (by decide) (by decide)
          (fun _ => ltpr) (by intro h; contradiction) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · refine three_squares c hp hr hs hx hq op or' os ox oq
          plow xl ltpr rs ltxq ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · have hl₁ : l=1 := by omega
      subst l
      refine sorted (e := 3) (f := 2) c hr hp hx hq hs or' op ox oq os
        rlow plow xl ltxq ltqs (by decide) (by decide) (by decide) (by decide)
        (by intro h; contradiction) (by intro h; contradiction) ht ?_ ?_
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
  · rcases (by omega : k=1 ∨ k=2) with rfl|rfl
    · rcases (by omega : l=1 ∨ l=2) with rfl|rfl
      · refine sorted (e := 2) (f := 2) c hp hq hx hr hs op oq ox or' os
          plow qlow xl ltxr rs (by decide) (by decide) (by decide) (by decide)
          (fun _ => pq) (by intro h; contradiction) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · refine three_squares c hp hq hs hx hr op oq os ox or'
          plow xl pq ltqs ltxr ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · have hl₁ : l=1 := by omega
      subst l
      refine three_squares c hp hq hr hx hs op oq or' ox os
        plow xl pq qr ltxs ht ?_ ?_
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
  · have hk₁ : k=1 := by omega
    subst k
    have hl₁ : l=1 := by omega
    subst l
    refine sorted (e := 3) (f := 2) c hq hp hx hr hs oq op ox or' os
      qlow plow xl ltxr rs (by decide) (by decide) (by decide) (by decide)
      (by intro h; contradiction) (by intro h; contradiction) ht ?_ ?_
    · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
    · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he

private lemma order_13 {A B x p q r s f i j k l t : ℕ} (c : coeffs A B)
    (deg : f+i+j+k+l ≤ 8)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 41 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (ht : t = 2)
    (hn : A*x^f*p^i*q^j*r^k*s^l < 10^21)
    (he : B*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)*sigma 1 (s^l) =
      2*(A*x^f*p^i*q^j*r^k*s^l)+t)
    (vf : f=1) (vi : i=3) : False := by
  subst f
  subst i
  have plow : 41 ≤ p := by omega
  have qlow : 41 ≤ q := by omega
  have rlow : 41 ≤ r := by omega
  have slow : 41 ≤ s := by omega
  have ltxq : x < q := by omega
  have ltxr : x < r := by omega
  have ltxs : x < s := by omega
  have ltpr : p < r := by omega
  have ltps : p < s := by omega
  have ltqs : q < s := by omega
  rcases (by omega : j=1 ∨ j=2) with rfl|rfl
  · rcases (by omega : k=1 ∨ k=2) with rfl|rfl
    · rcases (by omega : l=1 ∨ l=2) with rfl|rfl
      · refine sorted (e := 3) (f := 1) c hp hx hq hr hs op ox oq or' os
          plow xl qlow qr rs (by decide) (by decide) (by decide) (by decide)
          (by intro h; contradiction) (fun _ => ltxq) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · refine sorted (e := 3) (f := 2) c hp hs hx hq hr op os ox oq or'
          plow slow xl ltxq qr (by decide) (by decide) (by decide) (by decide)
          (by intro h; contradiction) (by intro h; contradiction) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · have hl₁ : l=1 := by omega
      subst l
      refine sorted (e := 3) (f := 2) c hp hr hx hq hs op or' ox oq os
        plow rlow xl ltxq ltqs (by decide) (by decide) (by decide) (by decide)
        (by intro h; contradiction) (by intro h; contradiction) ht ?_ ?_
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
  · have hk₁ : k=1 := by omega
    subst k
    have hl₁ : l=1 := by omega
    subst l
    refine sorted (e := 3) (f := 2) c hp hq hx hr hs op oq ox or' os
      plow qlow xl ltxr rs (by decide) (by decide) (by decide) (by decide)
      (by intro h; contradiction) (by intro h; contradiction) ht ?_ ?_
    · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
    · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he

private lemma order_14 {A B x p q r s f i j k l t : ℕ} (c : coeffs A B)
    (deg : f+i+j+k+l ≤ 8)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 41 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (ht : t = 2)
    (hn : A*x^f*p^i*q^j*r^k*s^l < 10^21)
    (he : B*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)*sigma 1 (s^l) =
      2*(A*x^f*p^i*q^j*r^k*s^l)+t)
    (vf : f=1) (vi : i=4) : False := by
  subst f
  subst i
  have plow : 41 ≤ p := by omega
  have qlow : 41 ≤ q := by omega
  have rlow : 41 ≤ r := by omega
  have slow : 41 ≤ s := by omega
  have ltxq : x < q := by omega
  have ltxr : x < r := by omega
  have ltxs : x < s := by omega
  have ltpr : p < r := by omega
  have ltps : p < s := by omega
  have ltqs : q < s := by omega
  have hj₁ : j=1 := by omega
  subst j
  have hk₁ : k=1 := by omega
  subst k
  have hl₁ : l=1 := by omega
  subst l
  refine sorted (e := 4) (f := 1) c hp hx hq hr hs op ox oq or' os
    plow xl qlow qr rs (by decide) (by decide) (by decide) (by decide)
    (by intro h; contradiction) (fun _ => ltxq) ht ?_ ?_
  · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
  · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he

private lemma order_2 {A B x p q r s f i j k l t : ℕ} (c : coeffs A B)
    (deg : f+i+j+k+l ≤ 8)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 41 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (ht : t = 2)
    (hn : A*x^f*p^i*q^j*r^k*s^l < 10^21)
    (he : B*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)*sigma 1 (s^l) =
      2*(A*x^f*p^i*q^j*r^k*s^l)+t)
    (vf : f=2) : False := by
  subst f
  have plow : 41 ≤ p := by omega
  have qlow : 41 ≤ q := by omega
  have rlow : 41 ≤ r := by omega
  have slow : 41 ≤ s := by omega
  have ltxq : x < q := by omega
  have ltxr : x < r := by omega
  have ltxs : x < s := by omega
  have ltpr : p < r := by omega
  have ltps : p < s := by omega
  have ltqs : q < s := by omega
  rcases (by omega : i=1 ∨ i=2 ∨ i=3) with rfl|rfl|rfl
  · rcases (by omega : j=1 ∨ j=2 ∨ j=3) with rfl|rfl|rfl
    · rcases (by omega : k=1 ∨ k=2 ∨ k=3) with rfl|rfl|rfl
      · rcases (by omega : l=1 ∨ l=2 ∨ l=3) with rfl|rfl|rfl
        · refine sorted (e := 2) (f := 1) c hx hp hq hr hs ox op oq or' os
            xl plow qlow qr rs (by decide) (by decide) (by decide) (by decide)
            (by intro h; contradiction) (fun _ => pq) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
        · refine sorted (e := 2) (f := 2) c hx hs hp hq hr ox os op oq or'
            xl slow plow pq qr (by decide) (by decide) (by decide) (by decide)
            (fun _ => ltxs) (by intro h; contradiction) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
        · refine sorted (e := 3) (f := 2) c hs hx hp hq hr os ox op oq or'
            slow xl plow pq qr (by decide) (by decide) (by decide) (by decide)
            (by intro h; contradiction) (by intro h; contradiction) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · rcases (by omega : l=1 ∨ l=2) with rfl|rfl
        · refine sorted (e := 2) (f := 2) c hx hr hp hq hs ox or' op oq os
            xl rlow plow pq ltqs (by decide) (by decide) (by decide) (by decide)
            (fun _ => ltxr) (by intro h; contradiction) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
        · refine three_squares c hx hr hs hp hq ox or' os op oq
            xl plow ltxr rs pq ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · have hl₁ : l=1 := by omega
        subst l
        refine sorted (e := 3) (f := 2) c hr hx hp hq hs or' ox op oq os
          rlow xl plow pq ltqs (by decide) (by decide) (by decide) (by decide)
          (by intro h; contradiction) (by intro h; contradiction) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · rcases (by omega : k=1 ∨ k=2) with rfl|rfl
      · rcases (by omega : l=1 ∨ l=2) with rfl|rfl
        · refine sorted (e := 2) (f := 2) c hx hq hp hr hs ox oq op or' os
            xl qlow plow ltpr rs (by decide) (by decide) (by decide) (by decide)
            (fun _ => ltxq) (by intro h; contradiction) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
        · refine three_squares c hx hq hs hp hr ox oq os op or'
            xl plow ltxq ltqs ltpr ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · have hl₁ : l=1 := by omega
        subst l
        refine three_squares c hx hq hr hp hs ox oq or' op os
          xl plow ltxq qr ltps ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · have hk₁ : k=1 := by omega
      subst k
      have hl₁ : l=1 := by omega
      subst l
      refine sorted (e := 3) (f := 2) c hq hx hp hr hs oq ox op or' os
        qlow xl plow ltpr rs (by decide) (by decide) (by decide) (by decide)
        (by intro h; contradiction) (by intro h; contradiction) ht ?_ ?_
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
  · rcases (by omega : j=1 ∨ j=2) with rfl|rfl
    · rcases (by omega : k=1 ∨ k=2) with rfl|rfl
      · rcases (by omega : l=1 ∨ l=2) with rfl|rfl
        · refine sorted (e := 2) (f := 2) c hx hp hq hr hs ox op oq or' os
            xl plow qlow qr rs (by decide) (by decide) (by decide) (by decide)
            (fun _ => xp) (by intro h; contradiction) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
        · refine three_squares c hx hp hs hq hr ox op os oq or'
            xl qlow xp ltps qr ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · have hl₁ : l=1 := by omega
        subst l
        refine three_squares c hx hp hr hq hs ox op or' oq os
          xl qlow xp ltpr ltqs ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · have hk₁ : k=1 := by omega
      subst k
      have hl₁ : l=1 := by omega
      subst l
      refine three_squares c hx hp hq hr hs ox op oq or' os
        xl rlow xp pq rs ht ?_ ?_
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
  · have hj₁ : j=1 := by omega
    subst j
    have hk₁ : k=1 := by omega
    subst k
    have hl₁ : l=1 := by omega
    subst l
    refine sorted (e := 3) (f := 2) c hp hx hq hr hs op ox oq or' os
      plow xl qlow qr rs (by decide) (by decide) (by decide) (by decide)
      (by intro h; contradiction) (by intro h; contradiction) ht ?_ ?_
    · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
    · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he

private lemma order_3 {A B x p q r s f i j k l t : ℕ} (c : coeffs A B)
    (deg : f+i+j+k+l ≤ 8)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 41 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (ht : t = 2)
    (hn : A*x^f*p^i*q^j*r^k*s^l < 10^21)
    (he : B*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)*sigma 1 (s^l) =
      2*(A*x^f*p^i*q^j*r^k*s^l)+t)
    (vf : f=3) : False := by
  subst f
  have plow : 41 ≤ p := by omega
  have qlow : 41 ≤ q := by omega
  have rlow : 41 ≤ r := by omega
  have slow : 41 ≤ s := by omega
  have ltxq : x < q := by omega
  have ltxr : x < r := by omega
  have ltxs : x < s := by omega
  have ltpr : p < r := by omega
  have ltps : p < s := by omega
  have ltqs : q < s := by omega
  rcases (by omega : i=1 ∨ i=2) with rfl|rfl
  · rcases (by omega : j=1 ∨ j=2) with rfl|rfl
    · rcases (by omega : k=1 ∨ k=2) with rfl|rfl
      · rcases (by omega : l=1 ∨ l=2) with rfl|rfl
        · refine sorted (e := 3) (f := 1) c hx hp hq hr hs ox op oq or' os
            xl plow qlow qr rs (by decide) (by decide) (by decide) (by decide)
            (by intro h; contradiction) (fun _ => pq) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
        · refine sorted (e := 3) (f := 2) c hx hs hp hq hr ox os op oq or'
            xl slow plow pq qr (by decide) (by decide) (by decide) (by decide)
            (by intro h; contradiction) (by intro h; contradiction) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · have hl₁ : l=1 := by omega
        subst l
        refine sorted (e := 3) (f := 2) c hx hr hp hq hs ox or' op oq os
          xl rlow plow pq ltqs (by decide) (by decide) (by decide) (by decide)
          (by intro h; contradiction) (by intro h; contradiction) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · have hk₁ : k=1 := by omega
      subst k
      have hl₁ : l=1 := by omega
      subst l
      refine sorted (e := 3) (f := 2) c hx hq hp hr hs ox oq op or' os
        xl qlow plow ltpr rs (by decide) (by decide) (by decide) (by decide)
        (by intro h; contradiction) (by intro h; contradiction) ht ?_ ?_
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
  · have hj₁ : j=1 := by omega
    subst j
    have hk₁ : k=1 := by omega
    subst k
    have hl₁ : l=1 := by omega
    subst l
    refine sorted (e := 3) (f := 2) c hx hp hq hr hs ox op oq or' os
      xl plow qlow qr rs (by decide) (by decide) (by decide) (by decide)
      (by intro h; contradiction) (by intro h; contradiction) ht ?_ ?_
    · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
    · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he

private lemma order_4 {A B x p q r s f i j k l t : ℕ} (c : coeffs A B)
    (deg : f+i+j+k+l ≤ 8)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 41 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (ht : t = 2)
    (hn : A*x^f*p^i*q^j*r^k*s^l < 10^21)
    (he : B*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)*sigma 1 (s^l) =
      2*(A*x^f*p^i*q^j*r^k*s^l)+t)
    (vf : f=4) : False := by
  subst f
  have plow : 41 ≤ p := by omega
  have qlow : 41 ≤ q := by omega
  have rlow : 41 ≤ r := by omega
  have slow : 41 ≤ s := by omega
  have ltxq : x < q := by omega
  have ltxr : x < r := by omega
  have ltxs : x < s := by omega
  have ltpr : p < r := by omega
  have ltps : p < s := by omega
  have ltqs : q < s := by omega
  have hi₁ : i=1 := by omega
  subst i
  have hj₁ : j=1 := by omega
  subst j
  have hk₁ : k=1 := by omega
  subst k
  have hl₁ : l=1 := by omega
  subst l
  refine sorted (e := 4) (f := 1) c hx hp hq hr hs ox op oq or' os
    xl plow qlow qr rs (by decide) (by decide) (by decide) (by decide)
    (by intro h; contradiction) (fun _ => pq) ht ?_ ?_
  · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
  · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he

private lemma arbitrary_order {A B x p q r s f i j k l t : ℕ} (c : coeffs A B)
    (deg : f+i+j+k+l ≤ 8)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 41 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (ht : t = 2)
    (hn : A*x^f*p^i*q^j*r^k*s^l < 10^21)
    (he : B*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)*sigma 1 (s^l) =
      2*(A*x^f*p^i*q^j*r^k*s^l)+t) : False := by
  rcases (by omega : f=1 ∨ f=2 ∨ f=3 ∨ f=4) with rfl|rfl|rfl|rfl
  · rcases (by omega : i=1 ∨ i=2 ∨ i=3 ∨ i=4) with rfl|rfl|rfl|rfl
    · exact order_11 c deg hx hp hq hr hs ox op oq or' os xl xp pq qr rs hf hi hj hk hl ht hn he rfl rfl
    · exact order_12 c deg hx hp hq hr hs ox op oq or' os xl xp pq qr rs hf hi hj hk hl ht hn he rfl rfl
    · exact order_13 c deg hx hp hq hr hs ox op oq or' os xl xp pq qr rs hf hi hj hk hl ht hn he rfl rfl
    · exact order_14 c deg hx hp hq hr hs ox op oq or' os xl xp pq qr rs hf hi hj hk hl ht hn he rfl rfl
  · exact order_2 c deg hx hp hq hr hs ox op oq or' os xl xp pq qr rs hf hi hj hk hl ht hn he rfl
  · exact order_3 c deg hx hp hq hr hs ox op oq or' os xl xp pq qr rs hf hi hj hk hl ht hn he rfl
  · exact order_4 c deg hx hp hq hr hs ox op oq or' os xl xp pq qr rs hf hi hj hk hl ht hn he rfl

private lemma cert74925 : coeffs 74925 142538 := by unfold coeffs; decide +kernel

private lemma cert3795176025 : coeffs 3795176025 7225254971 := by unfold coeffs; decide +kernel

private lemma cert1873125 : coeffs 1873125 3591038 := by unfold coeffs; decide +kernel

private lemma cert94879400625 : coeffs 94879400625 182029810721 := by unfold coeffs; decide +kernel

private lemma cert46828125 : coeffs 46828125 89803538 := by unfold coeffs; decide +kernel

private lemma cert1170703125 : coeffs 1170703125 2245116038 := by unfold coeffs; decide +kernel

private lemma cert29267578125 : coeffs 29267578125 56127928538 := by unfold coeffs; decide +kernel

private lemma checked {a b : ℕ} (h : casesAB a b) : coeffs a b := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact cert74925
  · exact cert3795176025
  · exact cert1873125
  · exact cert94879400625
  · exact cert46828125
  · exact cert1170703125
  · exact cert29267578125

private lemma even_one {p e : ℕ} (hp : p.Prime) (op : Odd p) (he : e = 1) :
    2 ∣ sigma 1 (p^e) := by
  rw [he,pow_one,sigma_prime hp]
  rw [Nat.odd_iff] at op
  omega

private lemma four {x p q r f i j k : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (deg : f+i+j+k ≤ 6) :
    4 ∣ sigma 1 (x^f) * sigma 1 (p^i) * sigma 1 (q^j) * sigma 1 (r^k) := by
  rw [mul_assoc (sigma 1 (x^f) * _)]
  by_cases hl : f=1 ∨ i=1
  · by_cases hr' : j=1 ∨ k=1
    · have l : 2 ∣ sigma 1 (x^f) * sigma 1 (p^i) := by
        rcases hl with h|h
        · exact dvd_mul_of_dvd_left (even_one hx ox h) _
        · exact dvd_mul_of_dvd_right (even_one hp op h) _
      have r' : 2 ∣ sigma 1 (q^j) * sigma 1 (r^k) := by
        rcases hr' with h|h
        · exact dvd_mul_of_dvd_left (even_one hq oq h) _
        · exact dvd_mul_of_dvd_right (even_one hr or' h) _
      exact Nat.mul_dvd_mul l r'
    · exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (even_one hx ox (by omega))
        (even_one hp op (by omega))) _
  · exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul (even_one hq oq (by omega))
      (even_one hr or' (by omega))) _

private lemma two_single {x p q r s f i j k l : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (deg : f+i+j+k+l ≤ 8) :
    4 ∣ sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)*sigma 1 (s^l) := by
  by_cases ge : 2 ≤ l
  · exact dvd_mul_of_dvd_left (four hx hp hq hr ox op oq or' hf hi hj hk (by omega)) _
  have hs' := even_one hs os (by omega : l=1)
  refine Nat.mul_dvd_mul (show 2 ∣ sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) from ?_) hs'
  by_cases fx : f=1
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (even_one hx ox fx) _) _) _
  by_cases ip : i=1
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (even_one hp op ip) _) _) _
  by_cases jq : j=1
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (even_one hq oq jq) _) _
  exact dvd_mul_of_dvd_right (even_one hr or' (by omega : k=1)) _

private lemma no_factor {a : ℕ} (ha : a.Prime) (hl : 39 ≤ a) : ¬11 ∣ a := by
  intro h
  exact (by omega : 11 ≠ a) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) ha).mp h)

private lemma exclude {b c x p q r s f i j k l : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 41 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hn : core b c * x^f * p^i * q^j * r^k * s^l < 10^21)
    (hw : (core b c * x^f * p^i * q^j * r^k * s^l).Weird)
    (hdef : ∀ u ∈ (core b c * x^f * p^i * q^j * r^k * s^l).properDivisors, u.Deficient) : False := by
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
  let m := core b c * x^f * p^i * q^j * r^k
  have lx := xl.trans (Nat.le_self_pow hf.ne' x)
  have lp := (xl.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
  have lq := ((xl.trans xp.le).trans pq.le).trans (Nat.le_self_pow hj.ne' q)
  have lr := (((xl.trans xp.le).trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' r)
  have ls := (show 41 ≤ s by omega).trans (Nat.le_self_pow hl.ne' s)
  have lm : 74925 ≤ core b c := lower hb hc
  have mx := Nat.mul_le_mul lm lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have mr := Nat.mul_le_mul mq lr
  have qu : q < 20000 := by
    by_contra! ge
    have qq := ge.trans (Nat.le_self_pow hj.ne' q)
    have rr := (ge.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    have ss := (ge.trans (qr.trans rs).le).trans (Nat.le_self_pow hl.ne' s)
    exact (by decide : ¬74925*41*41*20000*20000*20000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) ss) hn)
  have ru : r < 1000000 := by
    by_contra! ge
    have rr := ge.trans (Nat.le_self_pow hk.ne' r)
    have ss := (ge.trans rs.le).trans (Nat.le_self_pow hl.ne' s)
    exact (by decide : ¬74925*41*41*41*1000000*1000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mq rr) ss) hn)
  have su : s < 5000000000 := by
    by_contra! ge
    exact (by decide : ¬74925*41*41*41*41*5000000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul mr (ge.trans (Nat.le_self_pow hl.ne' _))) hn)
  have xu : x < 2500 := by
    by_contra! ge
    have xx := ge.trans (Nat.le_self_pow hf.ne' x)
    have pp := (ge.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
    have qq := (show 2500 ≤ q by omega).trans (Nat.le_self_pow hj.ne' q)
    have rr := (show 2500 ≤ r by omega).trans (Nat.le_self_pow hk.ne' r)
    have ss := (show 2500 ≤ s by omega).trans (Nat.le_self_pow hl.ne' s)
    exact (by decide : ¬74925*2500*2500*2500*2500*2500 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul lm xx) pp) qq) rr) ss) hn)
  have gx := (prefix_good hb hc).mul hx cx (by omega) f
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
    have upper := Nat.mul_le_mul ms.le (upper_one hs 40 (by omega) l)
    change sigma 1 m * (40 * sigma 1 (s^l)) ≤ 2 * m * (41 * s^l) at upper
    change sigma 1 m * sigma 1 (s^l) = 2*(m*s^l)+t at eq
    linarith only [eq,upper,Nat.zero_le (m*s^l)]
  have gaps : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22 := by
    by_contra! exc
    have hrep : Represents (m*s^l) t := by
      by_cases ge : 37 ≤ t
      · obtain ⟨_,hi',cover,hhi⟩ := gs
        exact cover t ge (by omega)
      by_cases sm : t = 36
      · have h₀ : Represents 81 36 := by
          refine ⟨{9,27},by decide,?_⟩
          decide
        rw [sm]
        exact h₀.lift (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_right _ _) _) _) _) _) _) _)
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
  have hdiv : core 2 1 ∣ core b c := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (dvd_refl 81) (pow_dvd_pow 5 hb)) (pow_dvd_pow 37 hc)
  have dv : core 2 1*x*p*q*r ∣ m := Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul hdiv (dvd_pow_self _ hf.ne')) (dvd_pow_self _ hi.ne'))
      (dvd_pow_self _ hj.ne')) (dvd_pow_self _ hk.ne')
  have hd' := deficient_bound hdef (dvd_mul_of_dvd_left dv (s^l))
    (lt_of_le_of_lt (Nat.le_of_dvd mp' dv)
      (lt_mul_of_one_lt_right mp' (hs.one_lt.trans_le (Nat.le_self_pow hl.ne' s))))
  obtain ⟨hm,hwt⟩ := four_primes hx hp hq hr xl xp pq qr hd'
  obtain ⟨hsmall,deg⟩ := force lm xl xp pq qr rs hf hi hj hk hl hm hwt hn
  have nodiv (a : ℕ) (dv : a ∣ core b c) (h : ¬a ∣ t) : ¬a ∣ sigma 1 (core b c) := by
    intro bad
    have dn := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv (x^f)) (p^i)) (q^j)) (r^k)) (s^l)
    have ds := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left bad (sigma 1 (x^f))) (sigma 1 (p^i)))
      (sigma 1 (q^j))) (sigma 1 (r^k))) (sigma 1 (s^l))
    rw [eq] at ds
    exact h ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right dn 2)).mpr ds)
  have cert := checked (classify hb hc hsmall (nodiv 3 (dvd_trans (by decide) hdiv) (by omega))
    (nodiv 5 (dvd_trans (by decide) hdiv) (by omega)))
  have ev := two_single hx hp hq hr hs ox op oq or' os hf hi hj hk hl deg
  have de := dvd_mul_of_dvd_right ev (sigma 1 (core b c))
  simp only [← mul_assoc] at de
  have dv11 : 11 ∣ sigma 1 (core b c) := by
    rw [sigma_core]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  have d11 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv11 (sigma 1 (x^f))) (sigma 1 (p^i)))
    (sigma 1 (q^j))) (sigma 1 (r^k))) (sigma 1 (s^l))
  have tt : t = 2 := by
    by_contra ne
    have pr : Nat.Prime 11 := by decide
    have n11 : 11 ∣ 2*(core b c*x^f*p^i*q^j*r^k*s^l) := by omega
    unfold core at n11
    simp only [pr.dvd_mul] at n11
    rcases n11 with a|(((((((a|a)|a)|a)|a)|a)|a)|a)
    · exact (by decide : ¬11 ∣ 2) a
    · exact (by decide : ¬11 ∣ 81) a
    · exact (by decide : ¬11 ∣ 5) (pr.dvd_of_dvd_pow a)
    · exact (by decide : ¬11 ∣ 37) (pr.dvd_of_dvd_pow a)
    · exact no_factor hx (by omega) (pr.dvd_of_dvd_pow a)
    · exact no_factor hp (by omega) (pr.dvd_of_dvd_pow a)
    · exact no_factor hq (by omega) (pr.dvd_of_dvd_pow a)
    · exact no_factor hr (by omega) (pr.dvd_of_dvd_pow a)
    · exact no_factor hs (by omega) (pr.dvd_of_dvd_pow a)
  exact arbitrary_order cert deg hx hp hq hr hs ox op oq or' os xl xp pq qr rs hf hi hj hk hl tt hn eq

end FivePrimes

open FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro _ xs ys h _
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
  obtain rfl := List.forall₂_nil_left_iff.mp s₃
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = v := hb.2.1
  obtain rfl : 37 = w := hc.2.1
  obtain rfl : 4 = u := ha.2.2.2 rfl
  have high : 41 ≤ x := by
    by_contra! ge
    interval_cases x <;> exact (by decide : ¬Nat.Prime _) hx
  intro n hn hw hdef
  have hn' : n = core b c * x^f * p^i * q^j * r^k * s^l := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hb.2.2.1 hc.2.2.1 hf hi hj hk hl' hx hp hq hr hs ox op oq or' os high
    (by omega) (by omega) (by omega) (by omega) hn hw hdef
