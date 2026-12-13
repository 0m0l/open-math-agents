import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1

-- Credit: @para1lel

/-
Divisors of 6525 give consecutive sums from 37. Deficiency of the
minimal prefix times three of the remaining primes forces their
product to be at least 114³ by AM-GM. At most two extra factors remain,
so two free primes have exponent one and the excess cannot be 36.
The eight surviving prefixes admit a short Euclidean congruence test
on the product of two single primes after sieving the other two.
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

private def core (b c d : ℕ) := 9*5^b*29^c*37^d

private lemma cp37 (b c : ℕ) : Nat.Coprime 37 (9*5^b*29^c) :=
  (((by decide : Nat.Coprime 37 9).mul_right
    ((by decide : Nat.Coprime 37 5).pow_right b)).mul_right
    ((by decide : Nat.Coprime 37 29).pow_right c))

private lemma prefix_good {b d : ℕ} (hb : 2 ≤ b) : Good (core b 2 d) := by
  have h₁ := scale_initial base_cover (by decide : 0 < 5) digits5 (by decide) (by decide)
    (by decide) (b-2)
  have h₂ := scale_initial h₁ (by decide : 0 < 29) digits29
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 37*29+65 ≤ 2175) (Nat.le_mul_of_pos_right _ (by positivity))) 1
  have hm : 6525 * 5^(b-2) * 29^1 = 9*5^b*29^2 := by
    have h₅ : 5^b = 5^2*5^(b-2) := by rw [← pow_add, Nat.add_sub_of_le hb]
    rw [h₅]; ring
  rw [hm] at h₂
  have div : 6525 ∣ 9*5^b*29^2 := by
    rw [← hm]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have h : Good (9*5^b*29^2) := ⟨div,_,h₂,by rw [← hm]; ring⟩
  exact h.mul (by decide : Nat.Prime 37) (cp37 b 2)
    (le_trans (by decide : 3*(2*37+37) ≤ 6525) (Nat.le_of_dvd (by positivity) div)) d

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 37 < p) (b c d : ℕ) :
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
    13*sigma 1 (5^b)*sigma 1 (29^c)*sigma 1 (37^d) := by
  have cp : (9*5^b).Coprime (29^c) := ((by decide : Nat.Coprime 9 29).mul_left
    ((by decide : Nat.Coprime 5 29).pow_left b)).pow_right c
  have sq : sigma 1 9 = 13 :=
    (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 3)).trans (by decide)
  unfold core
  rw [isMultiplicative_sigma.map_mul_of_coprime ((cp37 b c).symm.pow_right d),
    isMultiplicative_sigma.map_mul_of_coprime cp,
    isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 9 5).pow_right b),sq]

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

private def gap (b : ℕ) := if b%3 = 1 then 11 else 1

private lemma residue_one {p : ℕ} (hp : p.Prime) (pl : 43 ≤ p) (op : Odd p)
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

private def start (e : ℕ) := if e = 2 then 47 else 43

private def sieve (e n : ℕ) : List ℕ :=
  ((List.range (n/6+1)).map fun i => start e + 6*i).filter fun p =>
    decide (p ≤ n ∧ p.gcd 152125131763605 = 1)

private lemma residue {p e : ℕ} (hp : p.Prime) (op : Odd p) (lo : 43 ≤ p)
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

private lemma sieve_mem {p e n : ℕ} (hp : p.Prime) (op : Odd p) (lo : 43 ≤ p)
    (he : 1 ≤ e ∧ e ≤ 3) (bad : ¬3 ∣ sigma 1 (p^e)) (hi : p ≤ n) : p ∈ sieve e n := by
  have hm := residue hp op lo he bad
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨(p - start e) / 6, List.mem_range.mpr (by omega), ?_⟩, ?_⟩
  · unfold start
    split <;> split at hm <;> omega
  apply decide_eq_true
  refine ⟨hi,?_⟩
  apply hp.coprime_iff_not_dvd.mpr
  change ¬p ∣ 3*5*7*11*13*17*19*23*29*31*37*41
  simp only [hp.dvd_mul]
  intro h
  rcases h with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h <;>
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private lemma double_gap {a b t q r : ℕ} (ha : 3 ∣ a)
    (hq : q.Prime) (hr : r.Prime) (oq : Odd q) (or' : Odd r) (ql : 43 ≤ q) (qr : q < r)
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

private def limit (a b f : ℕ) :=
  if f = 1 then if b < 2*a then min 4500 (4*b/(2*a-b)) else 4500 else 1100

private def second (a b f lo : ℕ) :=
  (sieve f (limit a b f)).all fun p =>
    decide (p ≤ lo ∨ 10^21 ≤ a*p^f*43^2 ∨ (f=1 ∧ 10^21 ≤ a*p^3)) ||
      blocked (a*p^f) (b*(∑ i ∈ range (f+1), p^i))

private def screen (A B e f : ℕ) :=
  (sieve e (if e=1 then 1400 else 6700)).all fun x =>
    decide (10^21 ≤ A*x^e*43^(f+2) ∨ (e=1 ∧ 10^21 ≤ A*x^e*x^3)) ||
      second (A*x^e) (B*(∑ i ∈ range (e+1), x^i)) f (if e=f then x else 0)

private def coeffs (A B : ℕ) :=
  287054325 ≤ A ∧ 0 < B ∧ 3 ∣ A ∧
    screen A B 1 1 = true ∧ screen A B 2 1 = true ∧
    screen A B 3 1 = true ∧ screen A B 2 2 = true

private lemma limit_single {a b p q r t : ℕ} (pp : 43 ≤ p) (tp : 0 < t)
    (pq : p < q) (qr : q < r) (pu : p ≤ 4500)
    (he : b*(p+1)*(q+1)*(r+1) = 2*(a*p*q*r)+t) : p ≤ limit a b 1 := by
  unfold limit
  rw [if_pos rfl]
  split
  · next h =>
    refine le_min pu ((Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt h)).mpr ?_)
    have h₁ : (q+1)*p ≤ (p+1)*q := by linarith only [pq]
    have h₂ : (r+1)*p ≤ (p+1)*r := by linarith only [pq,qr]
    have h₃ := Nat.mul_le_mul_left (b*(p+1)) (Nat.mul_le_mul h₁ h₂)
    have h₄ : 2*a*p^3 < b*(p+1)^3 := by
      by_contra! ge
      have h₄ := Nat.mul_le_mul_right (q*r) ge
      linarith only [h₃,h₄,congrArg (fun u => u*p^2) he,show 0 < t*p^2 by positivity]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p^2 by positivity)
    have h₅ : (p+1)^3 ≤ p^3+4*p^2 := by nlinarith only [pp]
    have h₆ := congrArg (fun u => u*p^3) (Nat.sub_add_cancel h.le)
    linarith only [h₄,Nat.mul_le_mul_left b h₅,h₆]
  · exact pu

private lemma sorted {A B x p q r e f t : ℕ} (c : coeffs A B)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 43 ≤ x) (pl : 43 ≤ p) (ql : 43 ≤ q) (qr : q < r)
    (ee : 1 ≤ e) (ff : 1 ≤ f) (fe : f ≤ e) (ef : e+f ≤ 4)
    (xp : e=f → x < p) (pq : f=1 → p < q)
    (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (hn : A*x^e*p^f*q*r < 10^21)
    (he : B*sigma 1 (x^e)*sigma 1 (p^f)*sigma 1 q*sigma 1 r =
      2*(A*x^e*p^f*q*r)+t) : False := by
  obtain ⟨al,bp,da,c₁,c₂,c₃,c₄⟩ := c
  have run : screen A B e f = true := by
    rcases (by omega : (e=1 ∧ f=1) ∨ (e=2 ∧ f=1) ∨ (e=3 ∧ f=1) ∨ (e=2 ∧ f=2)) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact c₁
    · exact c₂
    · exact c₃
    · exact c₄
  have bad : ¬3 ∣ B*sigma 1 (x^e)*sigma 1 (p^f)*sigma 1 q*sigma 1 r := by
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da (x^e)) (p^f)) q) r
    omega
  have bx : ¬3 ∣ sigma 1 (x^e) := fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _)
  have bp' : ¬3 ∣ sigma 1 (p^f) := fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right h _) _) _)
  have lx := xl.trans (Nat.le_self_pow (by omega : e ≠ 0) x)
  have lr := ql.trans qr.le
  have small : A*x^e*p^f*43^2 < 10^21 := by
    rw [show A*x^e*p^f*43^2 = A*x^e*p^f*43*43 by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ ql) lr) hn
  have small' : A*x^e*43^(f+2) < 10^21 := by
    rw [pow_add,← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left pl _))) small
  have single : f=1 → A*x^e*p^3 < 10^21 := by
    intro h
    have hl := (pq h).le
    rw [h,pow_one] at hn
    rw [show A*x^e*p^3 = A*x^e*p*p*p by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) (hl.trans qr.le)) hn
  have min_x : e=1 → A*x^e*x^3 < 10^21 := fun h => lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (xp (by omega)).le _)) (single (by omega))
  have xu : x ≤ if e=1 then 1400 else 6700 := by
    split
    · next h =>
      have h₁ := min_x h
      rw [h,pow_one] at h₁
      by_contra! ge
      exact (by decide : ¬287054325*1401*1401^3 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul al (by omega))
          (Nat.pow_le_pow_left (by omega) _)) h₁)
    · by_contra! ge
      have h₁ : 6701^2 ≤ x^e := (Nat.pow_le_pow_left (by omega : 6701 ≤ x) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      exact (by decide : ¬287054325*6701^2*43^3 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul al h₁)
          (Nat.pow_le_pow_right (by decide) (by omega))) small')
  rw [sigma_prime hq,sigma_prime hr,sigma_one_apply_prime_pow hx] at he
  have pu : p ≤ limit (A*x^e) (B*(∑ i ∈ range (e+1), x^i)) f := by
    by_cases h : f=1
    · have ul : p ≤ 4500 := by
        by_contra! ge
        exact (by decide : ¬287054325*43*4501^3 < 10^21)
          (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul al lx)
            (Nat.pow_le_pow_left (by omega) _)) (single h))
      subst f
      rw [pow_one,sigma_prime hp] at he
      exact limit_single pl (by omega) (pq rfl) qr ul he
    · rw [limit,if_neg h]
      by_contra! ge
      have l₁ : 43^2 ≤ x^e := (Nat.pow_le_pow_left xl _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      have l₂ : 1101^2 ≤ p^f := (Nat.pow_le_pow_left (by omega : 1101 ≤ p) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      exact (by decide : ¬287054325*43^2*1101^2*43^2 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul al l₁) l₂)) small)
  have mx := sieve_mem hx ox xl (by omega : 1 ≤ e ∧ e ≤ 3) bx xu
  have mp := sieve_mem hp op pl (by omega : 1 ≤ f ∧ f ≤ 3) bp' pu
  have first := List.all_eq_true.mp run x mx
  rw [Bool.or_eq_true,decide_eq_true_eq] at first
  rcases first with (ge|⟨h,ge⟩)|ok
  · omega
  · exact (min_x h).not_ge ge
  have next' := List.all_eq_true.mp ok p mp
  rw [Bool.or_eq_true,decide_eq_true_eq] at next'
  rcases next' with (ge|ge|⟨h,ge⟩)|ok'
  · split at ge <;> first | exact (xp (by assumption)).not_ge ge | omega
  · omega
  · exact (single h).not_ge ge
  rw [sigma_one_apply_prime_pow hp] at he
  rw [mul_assoc (A*x^e*p^f)] at hn he
  have mx' : 0 < ∑ i ∈ range (e+1), x^i := by
    exact sum_pos (fun _ _ => pow_pos hx.pos _) (nonempty_range_iff.mpr (by omega))
  have mp' : 0 < ∑ i ∈ range (f+1), p^i := by
    exact sum_pos (fun _ _ => pow_pos hp.pos _) (nonempty_range_iff.mpr (by omega))
  exact blocked_sound (Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos hx.pos _)) (pow_pos hp.pos _))
    (Nat.mul_pos (Nat.mul_pos bp mx') mp') hn (double_gap
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da _) _) hq hr oq or' ql qr ht he) ok'

private lemma arbitrary_order {A B x p q r f i j k t : ℕ} (c : coeffs A B)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 43 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (deg : f+i+j+k ≤ 6)
    (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (hn : A*x^f*p^i*q^j*r^k < 10^21)
    (he : B*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) =
      2*(A*x^f*p^i*q^j*r^k)+t) : False := by
  have plow : 43 ≤ p := by omega
  have qlow : 43 ≤ q := by omega
  have rlow : 43 ≤ r := by omega
  have ltxq : x < q := by omega
  have ltxr : x < r := by omega
  have ltpr : p < r := by omega
  rcases (by omega : f=1 ∨ f=2 ∨ f=3) with rfl|rfl|rfl
  · rcases (by omega : i=1 ∨ i=2 ∨ i=3) with rfl|rfl|rfl
    · rcases (by omega : j=1 ∨ j=2 ∨ j=3) with rfl|rfl|rfl
      · rcases (by omega : k=1 ∨ k=2 ∨ k=3) with rfl|rfl|rfl
        · refine sorted (e := 1) (f := 1) c hx hp hq hr ox op oq or'
            xl plow qlow qr (by decide) (by decide) (by decide) (by decide)
            (fun _ => xp) (fun _ => pq) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
        · refine sorted (e := 2) (f := 1) c hr hx hp hq or' ox op oq
            rlow xl plow pq (by decide) (by decide) (by decide) (by decide)
            (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
        · refine sorted (e := 3) (f := 1) c hr hx hp hq or' ox op oq
            rlow xl plow pq (by decide) (by decide) (by decide) (by decide)
            (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · rcases (by omega : k=1 ∨ k=2) with rfl|rfl
        · refine sorted (e := 2) (f := 1) c hq hx hp hr oq ox op or'
            qlow xl plow ltpr (by decide) (by decide) (by decide) (by decide)
            (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
        · refine sorted (e := 2) (f := 2) c hq hr hx hp oq or' ox op
            qlow rlow xl xp (by decide) (by decide) (by decide) (by decide)
            (fun _ => qr) (by intro h; contradiction) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · have hk₁ : k=1 := by omega
        subst k
        refine sorted (e := 3) (f := 1) c hq hx hp hr oq ox op or'
          qlow xl plow ltpr (by decide) (by decide) (by decide) (by decide)
          (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · rcases (by omega : j=1 ∨ j=2) with rfl|rfl
      · rcases (by omega : k=1 ∨ k=2) with rfl|rfl
        · refine sorted (e := 2) (f := 1) c hp hx hq hr op ox oq or'
            plow xl qlow qr (by decide) (by decide) (by decide) (by decide)
            (by intro h; contradiction) (fun _ => ltxq) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
        · refine sorted (e := 2) (f := 2) c hp hr hx hq op or' ox oq
            plow rlow xl ltxq (by decide) (by decide) (by decide) (by decide)
            (fun _ => ltpr) (by intro h; contradiction) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · have hk₁ : k=1 := by omega
        subst k
        refine sorted (e := 2) (f := 2) c hp hq hx hr op oq ox or'
          plow qlow xl ltxr (by decide) (by decide) (by decide) (by decide)
          (fun _ => pq) (by intro h; contradiction) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · have hj₁ : j=1 := by omega
      subst j
      have hk₁ : k=1 := by omega
      subst k
      refine sorted (e := 3) (f := 1) c hp hx hq hr op ox oq or'
        plow xl qlow qr (by decide) (by decide) (by decide) (by decide)
        (by intro h; contradiction) (fun _ => ltxq) ht ?_ ?_
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
  · rcases (by omega : i=1 ∨ i=2) with rfl|rfl
    · rcases (by omega : j=1 ∨ j=2) with rfl|rfl
      · rcases (by omega : k=1 ∨ k=2) with rfl|rfl
        · refine sorted (e := 2) (f := 1) c hx hp hq hr ox op oq or'
            xl plow qlow qr (by decide) (by decide) (by decide) (by decide)
            (by intro h; contradiction) (fun _ => pq) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
        · refine sorted (e := 2) (f := 2) c hx hr hp hq ox or' op oq
            xl rlow plow pq (by decide) (by decide) (by decide) (by decide)
            (fun _ => ltxr) (by intro h; contradiction) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · have hk₁ : k=1 := by omega
        subst k
        refine sorted (e := 2) (f := 2) c hx hq hp hr ox oq op or'
          xl qlow plow ltpr (by decide) (by decide) (by decide) (by decide)
          (fun _ => ltxq) (by intro h; contradiction) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · have hj₁ : j=1 := by omega
      subst j
      have hk₁ : k=1 := by omega
      subst k
      refine sorted (e := 2) (f := 2) c hx hp hq hr ox op oq or'
        xl plow qlow qr (by decide) (by decide) (by decide) (by decide)
        (fun _ => xp) (by intro h; contradiction) ht ?_ ?_
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
  · have hi₁ : i=1 := by omega
    subst i
    have hj₁ : j=1 := by omega
    subst j
    have hk₁ : k=1 := by omega
    subst k
    refine sorted (e := 3) (f := 1) c hx hp hq hr ox op oq or'
      xl plow qlow qr (by decide) (by decide) (by decide) (by decide)
      (by intro h; contradiction) (fun _ => pq) ht ?_ ?_
    · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
    · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he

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

private def stem (w b d e : ℕ) := core b 2 d * w^e

private lemma lower {w b d e u v z : ℕ} (hw : 41 ≤ w) (hb : u ≤ b) (hd : v ≤ d) (he : z ≤ e) :
    stem 41 u v z ≤ stem w b d e :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 5) hb))) (Nat.pow_le_pow_right (by decide) hd))
      ((Nat.pow_le_pow_right (by decide : 0 < 41) he).trans (Nat.pow_le_pow_left hw _))

private lemma coprime_stem {w p : ℕ} (hw : w.Prime) (wl : 41 ≤ w) (hp : p.Prime)
    (hl : w < p) (b d e : ℕ) : p.Coprime (stem w b d e) :=
  (prefix_coprime hp (by omega) b 2 d).mul_right
    (((Nat.coprime_primes hp hw).mpr hl.ne').pow_right e)

private lemma sigma_stem {w : ℕ} (hw : w.Prime) (wl : 41 ≤ w) (b d e : ℕ) :
    sigma 1 (stem w b d e) =
      13*sigma 1 (5^b)*sigma 1 (29^2)*sigma 1 (37^d)*sigma 1 (w^e) := by
  rw [stem,isMultiplicative_sigma.map_mul_of_coprime
    ((prefix_coprime hw (by omega) b 2 d).symm.pow_right e),sigma_core]

private lemma sigma_min {w : ℕ} (hw : w.Prime) (wl : 41 ≤ w) :
    sigma 1 (stem w 2 1 1) = 13338494*(w+1) := by
  rw [sigma_stem hw wl,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 29),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 37),pow_one,sigma_prime hw]
  congr 1

private lemma mean_bound {w x p q r : ℕ} (hw : w.Prime) (wl : 41 ≤ w)
    (wc : w = 41 ∨ w = 43)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (xl : w < x)
    (xp : x < p) (pq : p < q) (qr : q < r)
    (hd : sigma 1 (stem w 2 1 1*x*p*q) < 2*(stem w 2 1 1*x*p*q)) : 114^4 ≤ x*p*q*r := by
  have cx := coprime_stem hw wl hx (by omega) 2 1 1
  have cp := (coprime_stem hw wl hp (by omega) 2 1 1).mul_right
    ((Nat.coprime_primes hp hx).mpr xp.ne')
  have cq := ((coprime_stem hw wl hq (by omega) 2 1 1).mul_right
    ((Nat.coprime_primes hq hx).mpr (by omega))).mul_right
    ((Nat.coprime_primes hq hp).mpr pq.ne')
  rw [isMultiplicative_sigma.map_mul_of_coprime cq.symm,
    isMultiplicative_sigma.map_mul_of_coprime cp.symm,
    isMultiplicative_sigma.map_mul_of_coprime cx.symm,
    sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_min hw wl] at hd
  rw [stem,pow_one] at hd
  change 13338494*(w+1)*(x+1)*(p+1)*(q+1) < 2*(7001325*w*x*p*q) at hd
  have h : 38*(x*p+x*q+p*q) ≤ x*p*q := by
    rcases wc with rfl|rfl <;>
      linarith only [hd,Nat.zero_le (x*p*q),Nat.zero_le x,Nat.zero_le p,Nat.zero_le q]
  have ht : 114^3 ≤ x*p*q := triple_lower hx.pos hp.pos hq.pos h
  have hr : 114 ≤ r := by
    by_contra! ge
    have hl : x*p*q ≤ 113*113*113 := Nat.mul_le_mul
      (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    exact (by decide : ¬114^3 ≤ 113*113*113) (ht.trans hl)
  exact Nat.mul_le_mul ht hr

private lemma force {w x p q r b d e f i j k : ℕ}
    (wl : 41 ≤ w) (hb : 2 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e)
    (xl : 43 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hl : 114^4 ≤ x*p*q*r) (hn : stem w b d e*x^f*p^i*q^j*r^k < 10^21) :
    b < 9 ∧ d < 4 ∧ e < 4 ∧ stem w b d e * 114^4 < 10^21 ∧ f+i+j+k ≤ 6 := by
  have small : stem w b d e * 114^4 * 43^(f-1+(i-1)+(j-1)+(k-1)) < 10^21 := by
    apply lt_of_le_of_lt _ hn
    simp only [pow_add]
    have eq : stem w b d e*x^f*p^i*q^j*r^k =
        stem w b d e*(x*p*q*r)*(x^(f-1)*p^(i-1)*q^(j-1)*r^(k-1)) := by
      rw [show x^f = x*x^(f-1) by rw [← pow_succ', Nat.sub_add_cancel hf],
        show p^i = p*p^(i-1) by rw [← pow_succ', Nat.sub_add_cancel hi],
        show q^j = q*q^(j-1) by rw [← pow_succ', Nat.sub_add_cancel hj],
        show r^k = r*r^(k-1) by rw [← pow_succ', Nat.sub_add_cancel hk]]
      ring
    rw [eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_left xl _) (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
  have base : stem w b d e * 114^4 < 10^21 := lt_of_le_of_lt
    (Nat.le_mul_of_pos_right _ (by positivity)) small
  refine ⟨?_,?_,?_,base,?_⟩
  · by_contra! ge
    exact (by decide : ¬stem 41 9 1 1 * 114^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower wl ge hd he)) base)
  · by_contra! ge
    exact (by decide : ¬stem 41 2 4 1 * 114^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower wl hb ge he)) base)
  · by_contra! ge
    exact (by decide : ¬stem 41 2 1 4 * 114^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower wl hb hd ge)) base)
  · by_contra! ge
    exact (by decide : ¬stem 41 2 1 1 * 114^4 * 43^3 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ (lower wl hb hd he))
        (Nat.pow_le_pow_right (by decide) (by omega))) small)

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

private def total (w b d e : ℕ) := 13*(∑ i ∈ range (b+1), 5^i : ℕ) *
    (∑ i ∈ range (2+1), 29^i) * (∑ i ∈ range (d+1), 37^i) * (∑ i ∈ range (e+1), w^i)

private def casesAB (a b : ℕ) : Prop :=
  (a = 11769227325 ∧ b = 22982225162) ∨
  (a = 301056975 ∧ b = 586893736) ∨
  (a = 556654346775 ∧ b = 1085753411600) ∨
  (a = 412146998775 ∧ b = 804044418320) ∨
  (a = 294230683125 ∧ b = 579003801662) ∨
  (a = 7526424375 ∧ b = 14785935736) ∨
  (a = 188160609375 ∧ b = 369761985736) ∨
  (a = 4704015234375 ∧ b = 9244163235736)

private lemma classify {w b d e : ℕ} (hw : w.Prime) (wl : 41 ≤ w) (wc : w = 41 ∨ w = 43)
    (hb : 2 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e) (bu : b < 9) (du : d < 4) (eu : e < 4)
    (hn : stem w b d e * 114^4 < 10^21) (hs : ¬3 ∣ sigma 1 (stem w b d e)) :
    casesAB (stem w b d e) (sigma 1 (stem w b d e)) := by
  have sig : sigma 1 (stem w b d e) = total w b d e := by
    rw [sigma_stem hw wl,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 29),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 37),sigma_one_apply_prime_pow hw]
    rfl
  rw [sig] at hs ⊢
  have check : ∀ u : Bool, ∀ b : Fin 9, ∀ d e : Fin 4,
      let w := if u then 41 else 43
      2 ≤ b.val → 1 ≤ d.val → 1 ≤ e.val → stem w b d e * 114^4 < 10^21 →
      ¬3 ∣ total w b d e → casesAB (stem w b d e) (total w b d e) := by
    unfold casesAB
    decide +kernel
  rcases wc with rfl | rfl
  · exact check true ⟨b,bu⟩ ⟨d,du⟩ ⟨e,eu⟩ hb hd he hn hs
  · exact check false ⟨b,bu⟩ ⟨d,du⟩ ⟨e,eu⟩ hb hd he hn hs

private lemma cert11769227325 : coeffs 11769227325 22982225162 := by unfold coeffs; decide +kernel

private lemma cert301056975 : coeffs 301056975 586893736 := by unfold coeffs; decide +kernel

private lemma cert556654346775 : coeffs 556654346775 1085753411600 := by unfold coeffs; decide +kernel

private lemma cert412146998775 : coeffs 412146998775 804044418320 := by unfold coeffs; decide +kernel

private lemma cert294230683125 : coeffs 294230683125 579003801662 := by unfold coeffs; decide +kernel

private lemma cert7526424375 : coeffs 7526424375 14785935736 := by unfold coeffs; decide +kernel

private lemma cert188160609375 : coeffs 188160609375 369761985736 := by unfold coeffs; decide +kernel

private lemma cert4704015234375 : coeffs 4704015234375 9244163235736 := by unfold coeffs; decide +kernel

private lemma checked {a b : ℕ} (h : casesAB a b) : coeffs a b := by
  rcases h with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact cert11769227325
  · exact cert301056975
  · exact cert556654346775
  · exact cert412146998775
  · exact cert294230683125
  · exact cert7526424375
  · exact cert188160609375
  · exact cert4704015234375

private lemma exclude {w b d e x p q r f i j k : ℕ}
    (hw : w.Prime) (ow : Odd w) (wl : 41 ≤ w) (wc : w=41 ∨ w=43)
    (hb : 2 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (wx : w < x) (xl : 43 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : stem w b d e * x^f * p^i * q^j * r^k < 10^21)
    (hwrd : (stem w b d e * x^f * p^i * q^j * r^k).Weird)
    (hdef : ∀ u ∈ (stem w b d e * x^f * p^i * q^j * r^k).properDivisors, u.Deficient) : False := by
  have cx := coprime_stem hw wl hx (by omega) b d e
  have cp := (coprime_stem hw wl hp (by omega) b d e).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := ((coprime_stem hw wl hq (by omega) b d e).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((coprime_stem hw wl hr (by omega) b d e).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  let m := stem w b d e * x^f * p^i * q^j
  have lx := xl.trans (Nat.le_self_pow hf.ne' x)
  have lp := (xl.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
  have lq := ((xl.trans xp.le).trans pq.le).trans (Nat.le_self_pow hj.ne' q)
  have lr := (((xl.trans xp.le).trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' r)
  have lm : 287054325 ≤ stem w b d e := lower wl hb hd he
  have mx := Nat.mul_le_mul lm lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have qu : q < 1000000 := by
    by_contra! ge
    have qq := ge.trans (Nat.le_self_pow hj.ne' q)
    have rr := (ge.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    exact (by decide : ¬287054325*43*43*1000000*1000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) hn)
  have ru : r < 1000000000 := by
    by_contra! ge
    exact (by decide : ¬287054325*43*43*43*1000000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul mq (ge.trans (Nat.le_self_pow hk.ne' _))) hn)
  have gm : 7001325 ≤ core b 2 d := Nat.mul_le_mul
    (Nat.mul_le_mul_right (29^2) (Nat.mul_le_mul_left 9
      (Nat.pow_le_pow_right (by decide : 0 < 5) hb))) (Nat.pow_le_pow_right (by decide : 0 < 37) hd)
  have g := (prefix_good (d := d) hb).mul hw (prefix_coprime hw (by omega) b 2 d)
    (by omega) e
  change Good (stem w b d e) at g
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
  have gaps : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22 ∨ t = 36 := by
    by_contra! exc
    have hrep : Represents (m*r^k) t := by
      by_cases hl : 37 ≤ t
      · obtain ⟨_,hi',cover,hhi⟩ := gr
        exact cover t hl (by omega)
      exact small gr.1 (by omega) exc
    obtain ⟨s,ds,st⟩ := hrep
    apply represented_excess hwrd hs _ st
    intro u h
    have ul : u ≤ t := by
      rw [← st]
      exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
    exact Nat.mem_properDivisors.mpr ⟨ds u h, lt_of_le_of_lt ul (by omega : t < m*r^k)⟩
  unfold m at eq
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)] at eq
  have sd : stem w 2 1 1 ∣ stem w b d e := Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 9) (pow_dvd_pow 5 (by omega)))
      (dvd_refl (29^2))) (pow_dvd_pow 37 hd)) (pow_dvd_pow w he)
  have sm : stem w 2 1 1*x*p*q ∣ m := Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul sd (dvd_pow_self _ hf.ne')) (dvd_pow_self _ hi.ne')) (dvd_pow_self _ hj.ne')
  have dl := deficient_bound hdef (dvd_mul_of_dvd_left sm (r^k))
    (lt_of_le_of_lt (Nat.le_of_dvd mp' sm)
      (lt_mul_of_one_lt_right mp' (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r))))
  have bound := mean_bound hw wl wc hx hp hq wx xp pq qr dl
  obtain ⟨bu,du,eu,cutoff,deg⟩ := force wl hb hd he xl xp pq qr hf hi hj hk bound hn
  have dv := dvd_mul_of_dvd_right (four hx hp hq hr ox op oq or' hf hi hj hk deg)
    (sigma 1 (stem w b d e))
  rw [← mul_assoc,← mul_assoc,← mul_assoc,eq] at dv
  have odd : Odd (stem w b d e*x^f*p^i*q^j*r^k) := by
    have od : Odd (stem w b d e) := by
      unfold stem core
      exact ((((show Odd 9 by decide).mul (show Odd 5 by decide).pow).mul
        (show Odd 29 by decide).pow).mul (show Odd 37 by decide).pow).mul ow.pow
    exact (((od.mul ox.pow).mul op.pow).mul oq.pow).mul or'.pow
  rw [Nat.odd_iff] at odd
  have ht' : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22 := by omega
  have ds : 3 ∣ stem w b d e := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 9) _) _) _) _
  have bad : ¬3 ∣ sigma 1 (stem w b d e) := by
    intro h
    have da := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left ds (x^f)) (p^i)) (q^j)) (r^k)
    have db := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left h (sigma 1 (x^f))) (sigma 1 (p^i))) (sigma 1 (q^j))) (sigma 1 (r^k))
    rw [eq] at db
    omega
  have cert := checked (classify hw wl wc hb hd he bu du eu cutoff bad)
  exact arbitrary_order cert hx hp hq hr ox op oq or' xl xp pq qr hf hi hj hk deg ht' hn eq

end FourPrimes

open FourPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  constructor
  all_goals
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
    obtain rfl : 29 = w := hc.2.1
    obtain rfl : 37 = y := hd.2.1
    have wc : z = 41 ∨ z = 43 := by first | exact Or.inl he.2.1.symm | exact Or.inr he.2.1.symm
    have wz : z < x := by
      have h := he.2.1
      omega
    obtain rfl : 2 = u := ha.2.2.2 rfl
    obtain rfl : 2 = c := hc.2.2.2 rfl
    intro n hn hw hdef
    have hn' : n = stem z b d e * x^f * p^i * q^j * r^k := by
      simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
      rfl
    rw [hn'] at hn hw hdef
    exact exclude (w := z) he.1 (by rcases wc with rfl|rfl <;> decide) (by omega) wc
      hb.2.2.1 hd.2.2.1 he.2.2.1 hf hi hj hk hx hp hq hr ox op oq or' wz
      (by omega) (by omega) (by omega) (by omega) hn hw hdef
