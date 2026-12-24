import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Credit: @para1lel

/-
Lift the divisor-sum interval of 6525 through the prime powers and
fill the gap at 36 by 9+27. Ordinary AM–GM on a deficient divisor gives
198³ ≤ xpq, while weights 2,1,1 give 264⁴ ≤ 4x²pq. Since x≥67 this rules
out two extra factors. A single square is excluded by size or modulo
three. For the four single primes use Euclidean division to test the
congruence on pqr. In the 27 surviving cases an abundance bound gives
p<1000, and the analogous congruence on qr always fails.
-/

namespace FourPrimes

open Finset ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 37 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 124) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [1,3,5], [1,9], [], [3,9], [1,3,9], [5,9], [1,5,9],
    [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [], [3,5,15], [1,3,5,15], [1,9,15], [1,25],
    [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15], [1,5,25], [3,5,9,15], [1,3,5,9,15], [1,3,5,25],
    [1,9,25], [], [3,9,25], [1,3,9,25], [5,9,25], [1,5,9,25], [1,15,25], [3,5,9,25], [1,3,5,9,25],
    [1,3,15,25], [5,15,25], [1,5,15,25], [1,3,5,9,29], [3,5,15,25], [1,3,5,15,25], [1,9,15,25],
    [1,5,45], [3,9,15,25], [1,3,9,15,25], [5,9,15,25], [1,5,9,15,25], [3,9,15,29], [3,5,9,15,25],
    [1,3,5,9,15,25], [1,5,9,15,29], [1,5,25,29], [3,5,9,15,29], [1,3,5,9,15,29], [1,3,5,25,29],
    [1,9,25,29], [5,15,45], [3,9,25,29], [1,3,9,25,29], [5,9,25,29], [1,5,9,25,29], [1,15,25,29],
    [3,5,9,25,29], [1,3,5,9,25,29], [1,3,15,25,29], [5,15,25,29], [1,5,15,25,29], [1,5,25,45],
    [3,5,15,25,29], [1,3,5,15,25,29], [1,9,15,25,29], [1,9,25,45], [3,9,15,25,29], [1,3,9,15,25,29],
    [5,9,15,25,29], [1,5,9,15,25,29], [1,5,9,25,45], [3,5,9,15,25,29], [1,3,5,9,15,25,29],
    [1,3,5,9,25,45], [1,3,15,25,45], [5,15,25,45], [1,5,15,25,45], [1,3,5,9,29,45], [3,5,15,25,45],
    [1,3,5,15,25,45], [1,9,15,25,45], [1,5,15,75], [3,9,15,25,45], [1,3,9,15,25,45], [5,9,15,25,45],
    [1,5,9,15,25,45], [3,9,15,29,45], [3,5,9,15,25,45], [1,3,5,9,15,25,45], [1,5,9,15,29,45],
    [1,5,25,29,45], [3,5,9,15,29,45], [1,3,5,9,15,29,45], [1,3,5,25,29,45], [1,9,25,29,45],
    [1,9,25,75], [3,9,25,29,45], [1,3,9,25,29,45], [5,9,25,29,45], [1,5,9,25,29,45], [1,15,25,29,45],
    [3,5,9,25,29,45], [1,3,5,9,25,29,45], [1,3,15,25,29,45], [5,15,25,29,45], [1,5,15,25,29,45],
    [1,5,15,25,75], [3,5,15,25,29,45], [1,3,5,15,25,29,45]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 123) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 ∧ t ≠ 36) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 6525 ∧ d ≤ 75) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 124, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 11 ∧ i.val ≠ 22 ∧ i.val ≠ 36) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 6525 ∧ d ≤ 75) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 124 := ⟨t, by omega⟩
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

private lemma base_cover : Covers 6525 2175 := by
  have h : Limited 6525 75 123 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 87 (by decide)
  have h := extend h 145 (by decide)
  have h := extend h 225 (by decide)
  have h := extend h 261 (by decide)
  have h := extend h 435 (by decide)
  have h := extend h 725 (by decide)
  have h := extend h 1305 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 6525 ∣ m) (ht : t ≤ 123) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 ∧ t ≠ 36) :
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
  ∀ t : ℕ, ∃ d, d ≤ 65 ∧ d % p = t % p ∧ Represents m d

private lemma digits3 : Digits 3 5 := by
  let f : Fin 3 → List ℕ := fun i =>
    [[], [1], [5]][i.val]!
  have h : ∀ i : Fin 3, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 5) ∧
      (f i).sum ≤ 65 ∧ (f i).sum % 3 = i.val := by decide +kernel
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
      (f i).sum ≤ 65 ∧ (f i).sum % 5 = i.val := by decide +kernel
  intro t
  let i : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits29 : Digits 29 225 := by
  let f : Fin 29 → List ℕ := fun i =>
    [[], [1], [1,5,25], [3], [1,3], [5], [1,5], [5,15,45], [3,5], [1,3,5], [1,9], [1,5,9,25], [3,9],
    [1,3,9], [5,9], [1,5,9], [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [1,5,45],
    [3,5,15], [1,3,5,15], [1,9,15], [1,25], [3,9,15], [1,3,9,15]][i.val]!
  have h : ∀ i : Fin 29, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 225) ∧
      (f i).sum ≤ 65 ∧ (f i).sum % 29 = i.val := by decide +kernel
  intro t
  let i : Fin 29 := ⟨t % 29, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 37*p + 65 ≤ hi) (e : ℕ) :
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

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 6525 ∣ m)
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

private def Good (m : ℕ) := 6525 ∣ m ∧ ∃ hi, Covers m hi ∧ 3 * hi = m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 3*(2*p + 37) ≤ m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he]

private def core (b c d : ℕ) := 81*5^b*29^c*37^d

private lemma cp37 (b c : ℕ) : Nat.Coprime 37 (81*5^b*29^c) :=
  (((by decide : Nat.Coprime 37 81).mul_right
    ((by decide : Nat.Coprime 37 5).pow_right b)).mul_right
    ((by decide : Nat.Coprime 37 29).pow_right c))

private lemma prefix_good {b : ℕ} (hb : 2 ≤ b) (d : ℕ) : Good (core b 2 d) := by
  have h₀ := scale_initial base_cover (by decide : 0 < 3) digits3
    (by decide) (by decide) (by decide) 2
  have h₁ := scale_initial h₀ (by decide : 0 < 5) digits5 (by decide) (by decide)
    (by decide) (b-2)
  have h₂ := scale_initial h₁ (by decide : 0 < 29) digits29
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 37*29+65 ≤ 2175*3^2) (Nat.le_mul_of_pos_right _ (by positivity))) 1
  have hm : 6525*3^2*5^(b-2)*29^1 = 81*5^b*29^2 := by
    have h₅ : 5^b = 5^2*5^(b-2) := by rw [← pow_add, Nat.add_sub_of_le hb]
    rw [h₅]; ring
  rw [hm] at h₂
  have hd : 6525 ∣ 81*5^b*29^2 := by
    rw [← hm]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have good : Good (81*5^b*29^2) := ⟨hd,_,h₂,by rw [← hm]; ring⟩
  have hl := Nat.le_of_dvd (by positivity) hd
  exact good.mul (by decide) (cp37 b 2) (by omega) d

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 37 < p) (b c d : ℕ) :
    p.Coprime (core b c d) := by
  apply hp.coprime_iff_not_dvd.mpr
  unfold core
  simp only [hp.dvd_mul]
  rintro (((h|h)|h)|h)
  · change p ∣ 3^4 at h
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)

private lemma sigma_core (b c d : ℕ) : sigma 1 (core b c d) =
    121*sigma 1 (5^b)*sigma 1 (29^c)*sigma 1 (37^d) := by
  have cp : (81*5^b).Coprime (29^c) := ((by decide : Nat.Coprime 81 29).mul_left
    ((by decide : Nat.Coprime 5 29).pow_left b)).pow_right c
  have sq : sigma 1 81 = 121 :=
    (sigma_one_apply_prime_pow (i := 4) (by decide : Nat.Prime 3)).trans (by decide)
  unfold core
  rw [isMultiplicative_sigma.map_mul_of_coprime ((cp37 b c).symm.pow_right d),
    isMultiplicative_sigma.map_mul_of_coprime cp,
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

private lemma lower {u v w b c d : ℕ} (hb : u ≤ b) (hc : v ≤ c) (hd : w ≤ d) :
    core u v w ≤ core b c d := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right (by decide : 0 < 5) hb))
      (Nat.pow_le_pow_right (by decide) hc)) (Nat.pow_le_pow_right (by decide) hd)

private lemma cubic_am (a b c : ℕ) : 27*(a*b*c) ≤ (a+b+c)^3 := by
  zify
  have ha := mul_nonneg (sq_nonneg ((a:ℤ)-b)) (show (0:ℤ) ≤ c by positivity)
  have hb := mul_nonneg (sq_nonneg ((a:ℤ)+b-2*c))
    (show (0:ℤ) ≤ 4*(a+b)+c by positivity)
  linarith only [ha,hb]

private lemma triple_lower {L p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : L*(p*q+p*r+q*r) ≤ p*q*r) : 27*L^3 ≤ p*q*r := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (p*q*r)^2 by positivity)
  linarith only [Nat.pow_le_pow_left h 3, Nat.mul_le_mul_left (L^3) (cubic_am (p*q) (p*r) (q*r))]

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

private lemma weighted {x p q : ℕ} (hx : 0 < x) (hp : 0 < p) (hq : 0 < q)
    (h : 66*(x*p+x*q+p*q) ≤ x*p*q) : 264^4 ≤ 4*(x*p*q*x) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < x^2*(p*q)^3 by positivity)
  linarith only [Nat.pow_le_pow_left h 4,
    Nat.mul_le_mul_left (66^4) (four_mean (p*q) (p*q) (2*x*q) (2*x*p))]

private lemma sigma_min : sigma 1 (core 2 2 1) = 124150598 := by
  rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 29),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 37)]
  decide

private lemma mean_bound {x p q r : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (xl : 39 ≤ x)
    (xp : x < p) (pq : p < q) (qr : q < r)
    (hd : sigma 1 (core 2 2 1*x*p*q) < 2*(core 2 2 1*x*p*q)) : 
    67 ≤ x ∧ 198^3 ≤ x*p*q ∧ 198 ≤ r ∧ 264^4 ≤ 4*(x*p*q*x) := by
  have cx := prefix_coprime hx (by omega) 2 2 1
  have cp := (prefix_coprime hp (by omega) 2 2 1).mul_right
    ((Nat.coprime_primes hp hx).mpr xp.ne')
  have cq := ((prefix_coprime hq (by omega) 2 2 1).mul_right
    ((Nat.coprime_primes hq hx).mpr (by omega))).mul_right
    ((Nat.coprime_primes hq hp).mpr pq.ne')
  rw [isMultiplicative_sigma.map_mul_of_coprime cq.symm,
    isMultiplicative_sigma.map_mul_of_coprime cp.symm,
    isMultiplicative_sigma.map_mul_of_coprime cx.symm,
    sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_min] at hd
  change 124150598*(x+1)*(p+1)*(q+1) < 2*(63011925*x*p*q) at hd
  have h : 66*(x*p+x*q+p*q) ≤ x*p*q := by
    linarith only [hd,Nat.zero_le (x*p*q),Nat.zero_le x,Nat.zero_le p,Nat.zero_le q]
  have ht : 198^3 ≤ x*p*q := triple_lower hx.pos hp.pos hq.pos h
  have hr : 198 ≤ r := by
    by_contra! ge
    have hl : x*p*q ≤ 197*197*197 := Nat.mul_le_mul
      (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    exact (by decide : ¬198^3 ≤ 197*197*197) (ht.trans hl)
  have xx : 66 ≤ x := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p*q from Nat.mul_pos hp.pos hq.pos)
    linarith only [h,Nat.zero_le (x*q),Nat.zero_le (x*p)]
  have xx' : 67 ≤ x := by rcases hx.eq_two_or_odd with h|h <;> omega
  exact ⟨xx',ht,hr,weighted hx.pos hp.pos hq.pos h⟩

private lemma force {A x p q r f i j k : ℕ}
    (xl : 39 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (al : 63011925 ≤ A)
    (bounds : 67 ≤ x ∧ 198^3 ≤ x*p*q ∧ 198 ≤ r ∧ 264^4 ≤ 4*(x*p*q*x))
    (hn : A*x^f*p^i*q^j*r^k < 10^21) :
    A*198^4 < 10^21 ∧ 67 ≤ x ∧ 198^3 ≤ x*p*q ∧ f+i+j+k ≤ 5 := by
  obtain ⟨xx,ht,hr,hw⟩ := bounds
  have bound : A*(x*p*q)*r*x^(f-1+(i-1)+(j-1)+(k-1)) < 10^21 := by
    apply lt_of_le_of_lt _ hn
    simp only [pow_add]
    have he : A*x^f*p^i*q^j*r^k = A*(x*p*q)*r*(x^(f-1)*p^(i-1)*q^(j-1)*r^(k-1)) := by
      rw [show x^f = x*x^(f-1) by rw [← pow_succ', Nat.sub_add_cancel hf],
        show p^i = p*p^(i-1) by rw [← pow_succ', Nat.sub_add_cancel hi],
        show q^j = q*q^(j-1) by rw [← pow_succ', Nat.sub_add_cancel hj],
        show r^k = r*r^(k-1) by rw [← pow_succ', Nat.sub_add_cancel hk]]
      ring
    rw [he]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.le_refl _) (Nat.pow_le_pow_left xp.le _)) (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (by omega) _))
  have xpos : 0 < x := by omega
  have lower := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) bound
  refine ⟨?_,xx,ht,?_⟩
  · rw [show 198^4 = 198^3*198 from by decide, ← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) hr) lower
  · by_contra! ge
    have lo : x*67 ≤ x^(f-1+(i-1)+(j-1)+(k-1)) := by
      apply le_trans (Nat.mul_le_mul_left x xx)
      rw [← pow_two]
      exact Nat.pow_le_pow_right xpos (by omega)
    have h := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt (Nat.mul_le_mul_left _ lo) bound)
      (by decide : 0 < 4)
    rw [show 4*(A*(x*p*q)*r*(x*67)) = A*(4*(x*p*q*x))*r*67 by ring] at h
    exact (by decide : ¬63011925*264^4*198*67 < 4*10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul al hw) hr)) h)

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

private def single_screen (A B : ℕ) := (List.range 323).all fun i =>
  let x := 67 + 6*i
  early (A*x) (4*(B*(x+1))) ||
    (decide (B*(x+1)*1001^3 ≤ 2*(A*x)*1000^3) &&
      (List.range 156).all fun j =>
        let p := 67 + 6*j
        early (A*x*p) (2*(B*(x+1)*(p+1))))

private def Allowed (A B : ℕ) : Prop :=
  63011925 ≤ A ∧ 0 < B ∧ 3 ∣ A ∧ ¬11 ∣ A ∧ 22 ∣ B ∧
    (B%3=2 ∨ 86263325325 ≤ A) ∧ single_screen A B = true

private lemma core_221 : Allowed 63011925 124150598 := by
  unfold Allowed
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩

private lemma core_223 : Allowed 86263325325 170086319260 := by
  unfold Allowed
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩

private lemma core_421 : Allowed 1575298125 3127794098 := by
  unfold Allowed
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩

private lemma core_621 : Allowed 39382453125 78218881598 := by
  unfold Allowed
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩

private lemma classify {b d : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d)
    (sm : core b 2 d*198^4 < 10^21) (bad : ¬3 ∣ sigma 1 (core b 2 d)) :
    Allowed (core b 2 d) (sigma 1 (core b 2 d)) := by
  have bc : b < 8 := by
    by_contra! ge
    exact (by decide : ¬ core 8 2 1 * 198^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower ge (le_refl 2) hd)) sm)
  have dc : d < 4 := by
    by_contra! ge
    exact (by decide : ¬ core 2 2 4 * 198^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower hb (le_refl 2) ge)) sm)
  have de : d = 1 ∨ d = 3 := by
    by_contra! ne
    rw [sigma_core,show d = 2 by omega,sigma_one_apply_prime_pow (by decide : Nat.Prime 37)] at bad
    exact bad (dvd_mul_of_dvd_right (by decide) _)
  have be : b=2 ∨ b=4 ∨ b=6 := by
    by_contra! ne
    rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5)] at bad
    apply bad
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
    rcases (show b=3 ∨ b=5 ∨ b=7 by omega) with rfl|rfl|rfl <;> decide
  rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 29),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 37)]
  rcases be with rfl | rfl | rfl <;> rcases de with rfl | rfl
  · exact core_221
  · exact core_223
  · exact core_421
  · exact False.elim ((by decide : ¬ core 4 2 3 * 198^4 < 10^21) sm)
  · exact core_621
  · exact False.elim ((by decide : ¬ core 6 2 3 * 198^4 < 10^21) sm)

private lemma no_factor {a : ℕ} (ha : a.Prime) (hl : 39 ≤ a) : ¬11 ∣ a := by
  intro h
  exact (by omega : 11 ≠ a) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) ha).mp h)

private lemma mod_three {x : ℕ} (hx : x.Prime) (xl : 43 ≤ x) (bad : ¬3 ∣ x+1) :
    (x+1)%3=2 := by
  have nd : ¬3 ∣ x := fun h => (by omega : 3 ≠ x)
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hx).mp h)
  omega

private lemma under_thousand {a b p q r : ℕ} (cap : b*1001^3 ≤ 2*a*1000^3)
    (pq : p < q) (qr : q < r)
    (eq : b*(p+1)*(q+1)*(r+1) = 2*(a*p*q*r)+2) : p < 1000 := by
  by_contra! ge
  have scaled {z : ℕ} (zl : 1000 ≤ z) : 1000*(z+1) ≤ 1001*z := by omega
  have h := Nat.mul_le_mul_left b (Nat.mul_le_mul (Nat.mul_le_mul (scaled ge)
    (scaled (show 1000 ≤ q by omega))) (scaled (show 1000 ≤ r by omega)))
  linarith only [h, Nat.mul_le_mul_right (p*q*r) cap, congrArg (fun v => 1000^3*v) eq]

private lemma singles {A B x p q r : ℕ} (hc : Allowed A B)
    (hx : x.Prime) (hp : p.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 67 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : A*x*p*q*r < 10^21)
    (eq : B*(x+1)*(p+1)*(q+1)*(r+1) = 2*(A*x*p*q*r)+2) : False := by
  obtain ⟨al,bp,da,_,_,_,checked⟩ := hc
  have ap : 0 < A := by omega
  have dn := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da x) p) q) r
  have bad : ¬3 ∣ B*(x+1)*(p+1)*(q+1)*(r+1) := by omega
  have mx := mod_three hx (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _))
  have mp := mod_three hp (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
  have xu : x < 2000 := by
    by_contra! ge
    have big := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul al ge)
      (show 2000 ≤ p by omega)) (show 2000 ≤ q by omega)) (show 2000 ≤ r by omega)
    exact (by decide : ¬63011925*2000*2000*2000*2000 < 10^21) (lt_of_le_of_lt big hn)
  have h := List.all_eq_true.mp checked ((x-67)/6) (List.mem_range.mpr (by omega))
  rw [show 67+6*((x-67)/6) = x by obtain ⟨_,_⟩ := ox; omega,
    Bool.or_eq_true] at h
  rcases h with h|h
  · have d : B*(x+1)*2*2*2 ∣ B*(x+1)*(p+1)*(q+1)*(r+1) :=
      Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _) (twice op)) (twice oq)) (twice or')
    rw [eq,show B*(x+1)*2*2*2=2*(4*(B*(x+1))) by ring,
      show 2*(A*x*p*q*r)+2=2*(A*x*(p*q*r)+1) by ring] at d
    exact early_sound (z := p*q*r) (Nat.mul_pos ap hx.pos) (by positivity)
      (by simpa only [← mul_assoc] using hn) (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) d) h
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  have pu := under_thousand h.1 pq qr eq
  have c := List.all_eq_true.mp h.2 ((p-67)/6) (List.mem_range.mpr (by omega))
  rw [show 67+6*((p-67)/6) = p by obtain ⟨_,_⟩ := op; omega] at c
  have d : B*(x+1)*(p+1)*2*2 ∣ B*(x+1)*(p+1)*(q+1)*(r+1) :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _) (twice oq)) (twice or')
  rw [eq,show B*(x+1)*(p+1)*2*2=2*(2*(B*(x+1)*(p+1))) by ring,
    show 2*(A*x*p*q*r)+2=2*(A*x*p*(q*r)+1) by ring] at d
  exact early_sound (z := q*r) (Nat.mul_pos (Nat.mul_pos ap hx.pos) hp.pos) (by positivity)
    (by simpa only [← mul_assoc] using hn) (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) d) c

private lemma prohibit {A B p x q r : ℕ} (hc : Allowed A B) (pp : 67 ≤ p)
    (zl : 198^3 ≤ x*q*r) (hx : x.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 43 ≤ x) (ql : 43 ≤ q) (rl : 43 ≤ r)
    (hn : A*p^2*(x*q*r) < 10^21)
    (eq : B*(1+p+p^2)*(x+1)*(q+1)*(r+1) = 2*(A*p^2*(x*q*r))+2) : False := by
  obtain ⟨_,_,da,_,_,hb,_⟩ := hc
  rcases hb with mb|ge
  · have dn := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da (p^2)) (x*q*r)
    have bad : ¬3 ∣ B*(1+p+p^2)*(x+1)*(q+1)*(r+1) := by omega
    have nd : ¬3 ∣ 1+p+p^2 := fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _)
    have ms : (1+p+p^2)%3=1 := by
      rw [Nat.dvd_iff_mod_eq_zero] at nd
      rw [Nat.add_mod, Nat.add_mod 1 p, Nat.pow_mod] at nd ⊢
      rcases (show p%3=0 ∨ p%3=1 ∨ p%3=2 by omega) with h|h|h <;> rw [h] at nd ⊢ <;> omega
    have mx := mod_three hx xl (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
    have mq := mod_three hq ql (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
    have mr := mod_three hr rl (fun h => bad (dvd_mul_of_dvd_right h _))
    have me : (B*(1+p+p^2)*(x+1)*(q+1)*(r+1))%3 = 1 := by
      rw [Nat.mul_mod _ (r+1),Nat.mul_mod _ (q+1),Nat.mul_mod _ (x+1),
        Nat.mul_mod _ (1+p+p^2), mb,ms,mx,mq,mr]
    omega
  · exact (by decide : ¬86263325325 * 67^2 * 198^3 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul ge (Nat.pow_le_pow_left pp 2)) zl) hn)

private lemma sig_square {p : ℕ} (hp : p.Prime) : sigma 1 (p^2) = 1+p+p^2 := by
  rw [sigma_one_apply_prime_pow hp]
  simp [sum_range_succ]

private lemma finish {A B x p q r f i j k : ℕ} (hc : Allowed A B)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xx : 67 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (lo : 198^3 ≤ x*p*q) (su : f+i+j+k ≤ 5)
    (hn : A*x^f*p^i*q^j*r^k < 10^21)
    (eq : B*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) =
      2*(A*x^f*p^i*q^j*r^k)+2) : False := by
  rcases (show (f=1 ∧ i=1 ∧ j=1 ∧ k=1) ∨ (f=2 ∧ i=1 ∧ j=1 ∧ k=1) ∨
    (f=1 ∧ i=2 ∧ j=1 ∧ k=1) ∨ (f=1 ∧ i=1 ∧ j=2 ∧ k=1) ∨ (f=1 ∧ i=1 ∧ j=1 ∧ k=2) by omega)
      with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · simp only [pow_one,sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_prime hr] at hn eq
    exact singles hc hx hp ox op oq or' (by omega) xp pq qr hn eq
  · simp only [pow_one,sig_square hx,sigma_prime hp,sigma_prime hq,sigma_prime hr] at hn eq
    rw [show A*x^2*p*q*r=A*x^2*(p*q*r) by ring] at hn eq
    have zl : 198^3 ≤ p*q*r := lo.trans
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
    exact prohibit hc (by omega : 67 ≤ x) zl hp hq hr (by omega) (by omega) (by omega) hn eq
  · simp only [pow_one,sigma_prime hx,sig_square hp,sigma_prime hq,sigma_prime hr] at hn eq
    rw [show A*x*p^2*q*r=A*p^2*(x*q*r) by ring] at hn eq
    rw [show B*(x+1)*(1+p+p^2)*(q+1)*(r+1)=B*(1+p+p^2)*(x+1)*(q+1)*(r+1) by ring] at eq
    have zl : 198^3 ≤ x*q*r := lo.trans
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
    exact prohibit hc (by omega : 67 ≤ p) zl hx hq hr (by omega) (by omega) (by omega) hn eq
  · simp only [pow_one,sigma_prime hx,sigma_prime hp,sig_square hq,sigma_prime hr] at hn eq
    rw [show A*x*p*q^2*r=A*q^2*(x*p*r) by ring] at hn eq
    rw [show B*(x+1)*(p+1)*(1+q+q^2)*(r+1)=B*(1+q+q^2)*(x+1)*(p+1)*(r+1) by ring] at eq
    have zl : 198^3 ≤ x*p*r := lo.trans
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
    exact prohibit hc (by omega : 67 ≤ q) zl hx hp hr (by omega) (by omega) (by omega) hn eq
  · simp only [pow_one,sigma_prime hx,sigma_prime hp,sigma_prime hq,sig_square hr] at hn eq
    rw [show A*x*p*q*r^2=A*r^2*(x*p*q) by ring] at hn eq
    rw [show B*(x+1)*(p+1)*(q+1)*(1+r+r^2)=B*(1+r+r^2)*(x+1)*(p+1)*(q+1) by ring] at eq
    have zl : 198^3 ≤ x*p*q := lo.trans
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
    exact prohibit hc (by omega : 67 ≤ r) zl hx hp hq (by omega) (by omega) (by omega) hn eq

private lemma by_powers {A B x p q r f i j k t : ℕ} (pair : Allowed A B)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 67 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (large : 198^3 ≤ x*p*q)
    (deg : f+i+j+k ≤ 5)
    (gaps : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (hn : A*x^f*p^i*q^j*r^k < 10^21)
    (eq : B*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) =
      2*(A*x^f*p^i*q^j*r^k)+t) : False := by
  have na := pair.2.2.2.1
  have db := pair.2.2.2.2.1
  have ds := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left db (sigma 1 (x^f))) (sigma 1 (p^i)))
    (sigma 1 (q^j))) (sigma 1 (r^k))
  have tt : t = 2 := by
    by_contra ne
    have pr : Nat.Prime 11 := by decide
    have n11 : 11 ∣ 2*(A*x^f*p^i*q^j*r^k) := by omega
    simp only [pr.dvd_mul] at n11
    rcases n11 with a|((((a|a)|a)|a)|a)
    · exact (by decide : ¬11 ∣ 2) a
    · exact na a
    · exact no_factor hx (by omega) (pr.dvd_of_dvd_pow a)
    · exact no_factor hp (by omega) (pr.dvd_of_dvd_pow a)
    · exact no_factor hq (by omega) (pr.dvd_of_dvd_pow a)
    · exact no_factor hr (by omega) (pr.dvd_of_dvd_pow a)
  subst t
  exact finish pair hf hi hj hk hx hp hq hr ox op oq or' xl xp pq qr large deg hn eq

private lemma exclude {b d x p q r f i j k : ℕ}
    (hb : 2 ≤ b) (hd : 1 ≤ d)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 39 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : core b 2 d * x^f * p^i * q^j * r^k < 10^21)
    (hwrd : (core b 2 d * x^f * p^i * q^j * r^k).Weird)
    (hdef : ∀ u ∈ (core b 2 d * x^f * p^i * q^j * r^k).properDivisors, u.Deficient) : False := by
  have cx := prefix_coprime hx (by omega) b 2 d
  have cp := (prefix_coprime hp (by omega) b 2 d).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := ((prefix_coprime hq (by omega) b 2 d).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((prefix_coprime hr (by omega) b 2 d).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  let m := core b 2 d * x^f * p^i * q^j
  have lx := xl.trans (Nat.le_self_pow hf.ne' x)
  have lp := (xl.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
  have lq := ((xl.trans xp.le).trans pq.le).trans (Nat.le_self_pow hj.ne' q)
  have lr := (((xl.trans xp.le).trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' r)
  have lm : 63011925 ≤ core b 2 d := lower hb (le_refl 2) hd
  have mx := Nat.mul_le_mul lm lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have qu : q < 1000000 := by
    by_contra! ge
    have qq := ge.trans (Nat.le_self_pow hj.ne' q)
    have rr := (ge.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    exact (by decide : ¬63011925*39*39*1000000*1000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) hn)
  have ru : r < 6000000000 := by
    by_contra! ge
    exact (by decide : ¬63011925*39*39*39*6000000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul mq (ge.trans (Nat.le_self_pow hk.ne' _))) hn)
  have xu : x < 440000 := by
    by_contra! ge
    have xx := ge.trans (Nat.le_self_pow hf.ne' x)
    have pp := (ge.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
    exact (by decide : ¬63011925*440000*440000*39*39 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul lm xx) pp) lq) lr) hn)
  have g := prefix_good hb d
  have gx := g.mul hx cx (by omega) f
  have gp := gx.mul hp cp (by omega) i
  have gq := gp.mul hq cq (by omega) j
  have gr : Good (m*r^k) := gq.mul hr cr (by omega) k
  have ab : m*r^k < ∑ u ∈ (m*r^k).properDivisors, u := hwrd.1
  obtain ⟨t, ht, hs⟩ : ∃ t, 0 < t ∧ sigma 1 (m*r^k) = 2*(m*r^k)+t := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m*r^k).properDivisors, u) - m*r^k, by omega, by omega⟩
  have eq := hs
  rw [isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k)] at eq
  have mp' : 0 < m := lt_of_lt_of_le (by decide) mq
  have ms := deficient_bound hdef (dvd_mul_right m (r^k))
    (lt_mul_of_one_lt_right mp' (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r)))
  have hu : 3*t ≤ m*r^k := by
    have upper := Nat.mul_le_mul ms.le (upper_one hr 38 (by omega) k)
    change sigma 1 m * (38 * sigma 1 (r^k)) ≤ 2 * m * (39 * r^k) at upper
    change sigma 1 m * sigma 1 (r^k) = 2*(m*r^k)+t at eq
    linarith only [eq,upper,Nat.zero_le (m*r^k)]
  have gaps : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22 := by
    by_contra! exc
    have hrep : Represents (m*r^k) t := by
      by_cases ge : 37 ≤ t
      · obtain ⟨_,hi',cover,hhi⟩ := gr
        exact cover t ge (by omega)
      by_cases sm : t = 36
      · have h₀ : Represents 81 36 := by
          refine ⟨{9,27},by decide,?_⟩
          decide
        rw [sm]
        exact h₀.lift (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_right _ _) _) _) _) _) _) _)
      exact small gr.1 (by omega) (by omega)
    obtain ⟨z,dz,st⟩ := hrep
    apply represented_excess hwrd hs _ st
    intro u h
    have ul : u ≤ t := by
      rw [← st]
      exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
    exact Nat.mem_properDivisors.mpr ⟨dz u h, lt_of_le_of_lt ul (by omega : t < m*r^k)⟩
  unfold m at eq
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)] at eq
  have nd {a : ℕ} (ha : a ∣ core b 2 d) (ht' : ¬a ∣ t) : ¬a ∣ sigma 1 (core b 2 d) := by
    intro hv
    have ha' : a ∣ 2*(core b 2 d*x^f*p^i*q^j*r^k) := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha _) _) _) _) _
    apply ht'
    apply (Nat.dvd_add_right ha').mp
    rw [← eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hv _) _) _) _
  have ds : 3 ∣ core b 2 d := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (by decide : 3 ∣ 81) _) _) _
  have bad := nd ds (by omega)
  have sd : core 2 2 1 ∣ core b 2 d := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 81) (pow_dvd_pow 5 hb))
      (dvd_refl (29^2))) (pow_dvd_pow 37 hd)
  have sm : core 2 2 1*x*p*q ∣ m := Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul sd (dvd_pow_self _ hf.ne')) (dvd_pow_self _ hi.ne')) (dvd_pow_self _ hj.ne')
  have dl := deficient_bound hdef (dvd_mul_of_dvd_left sm (r^k))
    (lt_of_le_of_lt (Nat.le_of_dvd mp' sm)
      (lt_mul_of_one_lt_right mp' (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r))))
  have bound := mean_bound hx hp hq xl xp pq qr dl
  obtain ⟨smaller,xx,large,deg⟩ := force xl xp pq qr hf hi hj hk lm bound hn
  have pair := classify hb hd smaller bad
  exact by_powers pair hx hp hq hr ox op oq or' xx xp pq qr hf hi hj hk large deg gaps hn eq

end FourPrimes

open FourPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  obtain rfl : 29 = w := hc.2.1
  obtain rfl : 37 = y := hd.2.1
  obtain rfl : 4 = u := ha.2.2.2 rfl
  obtain rfl : 2 = c := hc.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = core b 2 d * x^f * p^i * q^j * r^k := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hb.2.2.1 hd.2.2.1 hf hi hj hk hx hp hq hr ox op oq or' xl
    (by omega) (by omega) (by omega) hn hw hdef
