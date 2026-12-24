import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

-- Credit: @para1lel

/-
The divisors of 8325 cover [37,2775] by subset sums. Lifting this interval
to n/3 leaves five gaps. A free prime to the first power forces 41² ∣ n,
since otherwise 12 ∣ σ(n), impossible for any gap. AM-GM on a deficient
divisor gives a bound of 64⁴ for the first four free primes' product. At
most two extra powers occur in the tail. A linear congruence on the last
two single primes' product excludes each candidate by Euclidean division.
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

private def core (b c d : ℕ) := 9*5^b*37^c*41^d

private lemma cp41 (b c : ℕ) : Nat.Coprime 41 (9*5^b*37^c) :=
  (((by decide : Nat.Coprime 41 9).mul_right
    ((by decide : Nat.Coprime 41 5).pow_right b)).mul_right
    ((by decide : Nat.Coprime 41 37).pow_right c))

private lemma prefix_good {b c : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (d : ℕ) :
    Good (core b c d) := by
  have h₁ := scale_initial base_cover (by decide : 0 < 5) digits5 (by decide) (by decide)
    (by decide) (b-2)
  have h₂ := scale_initial h₁ (by decide : 0 < 37) digits37
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 37*37+73 ≤ 2775) (Nat.le_mul_of_pos_right _ (by positivity))) (c-1)
  have hm : 8325 * 5^(b-2) * 37^(c-1) = 9 * 5^b * 37^c := by
    have h₅ : 5^b = 5^2*5^(b-2) := by rw [← pow_add, Nat.add_sub_of_le hb]
    have h₃₇ : 37^c = 37^1*37^(c-1) := by rw [← pow_add, Nat.add_sub_of_le hc]
    rw [h₅,h₃₇]; ring
  rw [hm] at h₂
  have hd : 8325 ∣ 9*5^b*37^c := by
    rw [← hm]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have good : Good (9 * 5^b * 37^c) := ⟨hd,_,h₂,by rw [← hm]; ring⟩
  have hl := Nat.le_of_dvd (by positivity) hd
  exact good.mul (by decide) (cp41 b c) (by omega) d

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 41 < p) (b c d : ℕ) :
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
    13*sigma 1 (5^b)*sigma 1 (37^c)*sigma 1 (41^d) := by
  have cp : (9*5^b).Coprime (37^c) := ((by decide : Nat.Coprime 9 37).mul_left
    ((by decide : Nat.Coprime 5 37).pow_left b)).pow_right c
  have sq : sigma 1 9 = 13 :=
    (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 3)).trans (by decide)
  unfold core
  rw [isMultiplicative_sigma.map_mul_of_coprime ((cp41 b c).symm.pow_right d),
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
    (hr : r.Prime) (xl : 55 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (h : sigma 1 (core 2 1 2*x*p*q*r) < 2*(core 2 1 2*x*p*q*r)) : 64^4 ≤ x*p*q*r := by
  have cx := prefix_coprime hx (by omega) 2 1 2
  have cp := (prefix_coprime hp (by omega) 2 1 2).mul_right
    ((Nat.coprime_primes hp hx).mpr xp.ne')
  have cq := ((prefix_coprime hq (by omega) 2 1 2).mul_right
    ((Nat.coprime_primes hq hx).mpr (by omega))).mul_right
    ((Nat.coprime_primes hq hp).mpr pq.ne')
  have cr := (((prefix_coprime hr (by omega) 2 1 2).mul_right
    ((Nat.coprime_primes hr hx).mpr (by omega))).mul_right
    ((Nat.coprime_primes hr hp).mpr (by omega))).mul_right
    ((Nat.coprime_primes hr hq).mpr qr.ne')
  have sig : sigma 1 (core 2 1 2) = 26386022 := by
    rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 37),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 41)]
    decide
  rw [isMultiplicative_sigma.map_mul_of_coprime cr.symm,
    isMultiplicative_sigma.map_mul_of_coprime cq.symm,
    isMultiplicative_sigma.map_mul_of_coprime cp.symm,
    isMultiplicative_sigma.map_mul_of_coprime cx.symm,
    sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_prime hr,sig] at h
  change 26386022*(x+1)*(p+1)*(q+1)*(r+1) < 2*(13994325*x*p*q*r) at h
  have hl : 16*(p*q*r+x*q*r+x*p*r+x*p*q) ≤ x*p*q*r := by
    linarith only [h,Nat.zero_le (x*p*q*r),Nat.zero_le (x*p),Nat.zero_le (x*q),Nat.zero_le (x*r),
      Nat.zero_le (p*q),Nat.zero_le (p*r),Nat.zero_le (q*r),Nat.zero_le x,Nat.zero_le p,
      Nat.zero_le q,Nat.zero_le r]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hx.pos hp.pos) hq.pos) hr.pos) 3)
  calc
    _ = 16^4*(256*((p*q*r)*(x*q*r)*(x*p*r)*(x*p*q))) := by ring
    _ ≤ 16^4*(p*q*r+x*q*r+x*p*r+x*p*q)^4 := Nat.mul_le_mul_left _ (four_mean _ _ _ _)
    _ = (16*(p*q*r+x*q*r+x*p*r+x*p*q))^4 := (mul_pow _ _ _).symm
    _ ≤ (x*p*q*r)^4 := Nat.pow_le_pow_left hl _
    _ = _ := by ring

private lemma higher {A x p q r s f i j k l : ℕ}
    (xl : 55 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (al : 13994325 ≤ A) (am : 64^4 ≤ x*p*q*r)
    (hn : A*x^f*p^i*q^j*r^k*s^l < 10^21) :
    A*64^5 < 10^21 ∧ f+i+j+k+l ≤ 7 := by
  have bound : A*64^4*55^(f-1+(i-1)+(j-1)+(k-1)+l) < 10^21 := by
    apply lt_of_le_of_lt _ hn
    simp only [pow_add]
    have he : A*x^f*p^i*q^j*r^k*s^l =
        A*(x*p*q*r)*(x^(f-1)*p^(i-1)*q^(j-1)*r^(k-1)*s^l) := by
      rw [show x^f = x*x^(f-1) by rw [← pow_succ', Nat.sub_add_cancel hf],
        show p^i = p*p^(i-1) by rw [← pow_succ', Nat.sub_add_cancel hi],
        show q^j = q*q^(j-1) by rw [← pow_succ', Nat.sub_add_cancel hj],
        show r^k = r*r^(k-1) by rw [← pow_succ', Nat.sub_add_cancel hk]]
      ring
    rw [he]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ am)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.pow_le_pow_left xl _) (Nat.pow_le_pow_left (by omega) _))
        (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
        (Nat.pow_le_pow_left (by omega) _))
  constructor
  · have sl : 64 ≤ s := by
      by_contra! ge
      have hu : x*p*q*r ≤ 63*63*63*63 := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
      exact (by decide : ¬64^4 ≤ 63*63*63*63) (am.trans hu)
    have high : x*p*q*r ≤ x^f*p^i*q^j*r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow hf.ne' _)
        (Nat.le_self_pow hi.ne' _)) (Nat.le_self_pow hj.ne' _)) (Nat.le_self_pow hk.ne' _)
    rw [pow_succ 64 4,← mul_assoc A]
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left A (am.trans high)) (sl.trans (Nat.le_self_pow hl.ne' s))
    simp only [← mul_assoc] at h
    exact lt_of_le_of_lt h hn
  · by_contra! ge
    exact (by decide : ¬13994325*64^4*55^4 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ al) (Nat.pow_le_pow_right (by decide) (by omega))) bound)

private lemma lower {u v w b c d : ℕ} (hb : u ≤ b) (hc : v ≤ c) (hd : w ≤ d) :
    core u v w ≤ core b c d := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) hb))
      (Nat.pow_le_pow_right (by decide) hc)) (Nat.pow_le_pow_right (by decide) hd)

private def casesAB (a b : ℕ) : Prop :=
  (a = 13994325 ∧ b = 26386022) ∨
  (a = 23524460325 ∧ b = 44355546170) ∨
  (a = 19158230925 ∧ b = 36148850140) ∨
  (a = 708854544225 ∧ b = 1337508149549) ∨
  (a = 349858125 ∧ b = 664757522) ∨
  (a = 588111508125 ∧ b = 1117473598670) ∨
  (a = 478955773125 ∧ b = 910717805140) ∨
  (a = 8746453125 ∧ b = 16624045022) ∨
  (a = 218661328125 ∧ b = 415606232522)

private def total (b c d : ℕ) := 13*(∑ i ∈ range (b+1), 5^i : ℕ) *
    (∑ i ∈ range (c+1), 37^i) * (∑ i ∈ range (d+1), 41^i)

private lemma classify {b c d : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 2 ≤ d)
    (hn : core b c d * 64^5 < 10^21) (hs : ¬3 ∣ sigma 1 (core b c d)) :
    casesAB (core b c d) (sigma 1 (core b c d)) := by
  have bu : b < 9 := by
    by_contra! ge
    exact (by decide : ¬core 9 1 2 * 64^5 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower ge hc hd)) hn)
  have cu : c < 5 := by
    by_contra! ge
    exact (by decide : ¬core 2 5 2 * 64^5 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower hb ge hd)) hn)
  have du : d < 5 := by
    by_contra! ge
    exact (by decide : ¬core 2 1 5 * 64^5 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower hb hc ge)) hn)
  have sig : sigma 1 (core b c d) = total b c d := by
    rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 37),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 41)]
    rfl
  rw [sig] at hs ⊢
  have check : ∀ b : Fin 9, ∀ c : Fin 5, ∀ d : Fin 5,
      2 ≤ b.val → 1 ≤ c.val → 2 ≤ d.val → core b c d * 64^5 < 10^21 →
      ¬3 ∣ total b c d → casesAB (core b c d) (total b c d) := by
    unfold casesAB
    decide +kernel
  exact check ⟨b,bu⟩ ⟨c,cu⟩ ⟨d,du⟩ hb hc hd hn hs

private def gap (b : ℕ) := if b%3 = 1 then 11 else 1

private lemma residue_one {p : ℕ} (hp : p.Prime) (pl : 55 ≤ p) (op : Odd p)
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

private def start (e : ℕ) := if e = 2 then 59 else 55

private def sieve (e n : ℕ) : List ℕ :=
  ((List.range (n/6+1)).map fun i => start e + 6*i).filter fun p =>
    decide (p ≤ n ∧ p.gcd 16294579238595022365 = 1)

private lemma residue {p e : ℕ} (hp : p.Prime) (op : Odd p) (lo : 55 ≤ p)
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

private lemma sieve_mem {p e n : ℕ} (hp : p.Prime) (op : Odd p) (lo : 55 ≤ p)
    (he : 1 ≤ e ∧ e ≤ 3) (bad : ¬3 ∣ sigma 1 (p^e)) (hi : p ≤ n) : p ∈ sieve e n := by
  have hm := residue hp op lo he bad
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨(p - start e) / 6, List.mem_range.mpr (by omega), ?_⟩, ?_⟩
  · unfold start
    split <;> split at hm <;> omega
  apply decide_eq_true
  refine ⟨hi,?_⟩
  apply hp.coprime_iff_not_dvd.mpr
  change ¬p ∣ 3*5*7*11*13*17*19*23*29*31*37*41*43*47*53
  simp only [hp.dvd_mul]
  intro h
  rcases h with (((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h <;>
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private lemma double_gap {a b t q r : ℕ} (ha : 3 ∣ a)
    (hq : q.Prime) (hr : r.Prime) (oq : Odd q) (or' : Odd r) (ql : 55 ≤ q) (qr : q < r)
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
  smallmod (18*b) (10^21/a) 25 (18*b) ((a+17*b)%(18*b)) 0 (gap b+17*b)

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

private def bound (a b : ℕ) := min 2870 (4*b/(2*a-b))

private def third (a b lo : ℕ) :=
  decide (bound a b ≤ lo) || (sieve 1 (bound a b)).all fun q =>
    decide (q ≤ lo ∨ 10^21 ≤ a*q^3 ∨ b*(q+1)^3 ≤ 2*a*q^3) || blocked (a*q) (b*(q+1))

private def second (a b f lo : ℕ) :=
  (sieve f 1070).all fun p =>
    decide (p ≤ lo ∨ 10^21 ≤ a*p^f*55^3 ∨ (f=1 ∧ 10^21 ≤ a*p^4)) ||
      third (a*p^f) (b*(∑ i ∈ range (f+1), p^i)) (if f=1 then p else 0)

private def screen (A B e f : ℕ) :=
  (sieve e (if e=1 then 590 else 2800)).all fun x =>
    decide (10^21 ≤ A*x^e*55^4) ||
      second (A*x^e) (B*(∑ i ∈ range (e+1), x^i)) f (if e=f then x else 0)

private def coeffs (A B : ℕ) :=
  13994325 ≤ A ∧ 0 < B ∧ 3 ∣ A ∧
    screen A B 1 1 = true ∧ screen A B 2 1 = true ∧
    screen A B 3 1 = true ∧ screen A B 2 2 = true

private lemma third_sound {a b lo q r s t : ℕ} (ha : 12 ≤ a) (hb : 0 < b) (da : 3 ∣ a)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (ql : 55 ≤ q) (qlo : lo < q) (qu : q ≤ 2870) (qr : q < r) (rs : r < s)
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

private lemma sorted {A B x p q r s e f t : ℕ} (c : coeffs A B)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 55 ≤ x) (pl : 55 ≤ p) (ql : 55 ≤ q) (qr : q < r) (rs : r < s)
    (ee : 1 ≤ e) (ff : 1 ≤ f) (fe : f ≤ e) (ef : e+f ≤ 4)
    (xp : e=f → x < p) (pq : f=1 → p < q)
    (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (hn : A*x^e*p^f*q*r*s < 10^21)
    (he : B*sigma 1 (x^e)*sigma 1 (p^f)*sigma 1 q*sigma 1 r*sigma 1 s =
      2*(A*x^e*p^f*q*r*s)+t) : False := by
  obtain ⟨al,bp,da,c₁,c₂,c₃,c₄⟩ := c
  have run : screen A B e f = true := by
    rcases (by omega : (e=1 ∧ f=1) ∨ (e=2 ∧ f=1) ∨ (e=3 ∧ f=1) ∨ (e=2 ∧ f=2)) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact c₁
    · exact c₂
    · exact c₃
    · exact c₄
  have bad : ¬3 ∣ B*sigma 1 (x^e)*sigma 1 (p^f)*sigma 1 q*sigma 1 r*sigma 1 s := by
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da (x^e)) (p^f)) q) r) s
    omega
  have bx : ¬3 ∣ sigma 1 (x^e) := fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _)
  have bp' : ¬3 ∣ sigma 1 (p^f) := fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _)
  have lx := xl.trans (Nat.le_self_pow (by omega : e ≠ 0) x)
  have lp := pl.trans (Nat.le_self_pow (by omega : f ≠ 0) p)
  have lr := ql.trans qr.le
  have ls := lr.trans rs.le
  have small : A*x^e*p^f*55^3 < 10^21 := by
    rw [show A*x^e*p^f*55^3 = A*x^e*p^f*55*55*55 by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ql) lr) ls) hn
  have small' : A*x^e*55^4 < 10^21 := by
    rw [show A*x^e*55^4 = A*x^e*55*55^3 by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lp)) small
  have single : f=1 → A*x^e*p^4 < 10^21 := by
    intro h
    have hl := (pq h).le
    rw [h,pow_one] at hn
    rw [show A*x^e*p^4 = A*x^e*p*p*p*p by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hl)
      (hl.trans qr.le)) (hl.trans (qr.trans rs).le)) hn
  have xu : x ≤ if e=1 then 590 else 2800 := by
    split
    · next h =>
      have h₁ := single (by omega)
      rw [h,pow_one] at h₁
      by_contra! ge
      exact (by decide : ¬13994325*591*591^4 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul al (by omega))
          (Nat.pow_le_pow_left (by have := xp (by omega); omega) _)) h₁)
    · by_contra! ge
      have h₁ : 2801^2 ≤ x^e := (Nat.pow_le_pow_left (by omega : 2801 ≤ x) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      exact (by decide : ¬13994325*2801^2*55^4 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul al h₁)) small')
  have pu : p ≤ 1070 := by
    by_contra! ge
    by_cases h : f=1
    · exact (by decide : ¬13994325*55*1071^4 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul al lx)
          (Nat.pow_le_pow_left (by omega) _)) (single h))
    · have l₁ : 55^2 ≤ x^e := (Nat.pow_le_pow_left xl _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      have l₂ : 1071^2 ≤ p^f := (Nat.pow_le_pow_left (by omega : 1071 ≤ p) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      exact (by decide : ¬13994325*55^2*1071^2*55^3 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul al l₁) l₂)) small)
  have qu : q ≤ 2870 := by
    by_contra! ge
    exact (by decide : ¬13994325*55*55*2871*2871*2871 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul al lx) lp)
        (by omega)) (by omega)) (by omega)) hn)
  have mx := sieve_mem hx ox xl (by omega : 1 ≤ e ∧ e ≤ 3) bx xu
  have mp := sieve_mem hp op pl (by omega : 1 ≤ f ∧ f ≤ 3) bp' pu
  have first := List.all_eq_true.mp run x mx
  rw [Bool.or_eq_true,decide_eq_true_eq] at first
  have next' := List.all_eq_true.mp (first.resolve_left small'.not_ge) p mp
  rw [Bool.or_eq_true,decide_eq_true_eq] at next'
  rcases next' with (ge|ge|⟨h,ge⟩)|ok
  · split at ge <;> first | exact (xp (by assumption)).not_ge ge | omega
  · omega
  · exact (single h).not_ge ge
  rw [sigma_prime hq,sigma_prime hr,sigma_prime hs,
    sigma_one_apply_prime_pow hx,sigma_one_apply_prime_pow hp] at he
  have mx' : 0 < ∑ i ∈ range (e+1), x^i := by
    exact sum_pos (fun _ _ => pow_pos hx.pos _) (nonempty_range_iff.mpr (by omega))
  have mp' : 0 < ∑ i ∈ range (f+1), p^i := by
    exact sum_pos (fun _ _ => pow_pos hp.pos _) (nonempty_range_iff.mpr (by omega))
  have a12 : 12 ≤ A*x^e*p^f := le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul al lx) lp)
  exact third_sound a12 (Nat.mul_pos (Nat.mul_pos bp mx') mp')
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da _) _) hq hr hs oq or' os ql
    (by split; exact pq (by assumption); omega) qu qr rs ht hn he ok

private lemma arbitrary_order {A B x p q r s f i j k l t : ℕ} (c : coeffs A B)
    (deg : f+i+j+k+l ≤ 7)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 55 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (hn : A*x^f*p^i*q^j*r^k*s^l < 10^21)
    (he : B*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)*sigma 1 (s^l) =
      2*(A*x^f*p^i*q^j*r^k*s^l)+t) : False := by
  have plow : 55 ≤ p := by omega
  have qlow : 55 ≤ q := by omega
  have rlow : 55 ≤ r := by omega
  have slow : 55 ≤ s := by omega
  have ltxq : x < q := by omega
  have ltxr : x < r := by omega
  have ltxs : x < s := by omega
  have ltpr : p < r := by omega
  have ltps : p < s := by omega
  have ltqs : q < s := by omega
  rcases (by omega : f=1 ∨ f=2 ∨ f=3) with rfl|rfl|rfl
  · rcases (by omega : i=1 ∨ i=2 ∨ i=3) with rfl|rfl|rfl
    · rcases (by omega : j=1 ∨ j=2 ∨ j=3) with rfl|rfl|rfl
      · rcases (by omega : k=1 ∨ k=2 ∨ k=3) with rfl|rfl|rfl
        · rcases (by omega : l=1 ∨ l=2 ∨ l=3) with rfl|rfl|rfl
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
        · rcases (by omega : l=1 ∨ l=2) with rfl|rfl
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
        · have hl₁ : l=1 := by omega
          subst l
          refine sorted (e := 3) (f := 1) c hr hx hp hq hs or' ox op oq os
            rlow xl plow pq ltqs (by decide) (by decide) (by decide) (by decide)
            (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · rcases (by omega : k=1 ∨ k=2) with rfl|rfl
        · rcases (by omega : l=1 ∨ l=2) with rfl|rfl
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
        · have hl₁ : l=1 := by omega
          subst l
          refine sorted (e := 2) (f := 2) c hq hr hx hp hs oq or' ox op os
            qlow rlow xl xp ltps (by decide) (by decide) (by decide) (by decide)
            (fun _ => qr) (by intro h; contradiction) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · have hk₁ : k=1 := by omega
        subst k
        have hl₁ : l=1 := by omega
        subst l
        refine sorted (e := 3) (f := 1) c hq hx hp hr hs oq ox op or' os
          qlow xl plow ltpr rs (by decide) (by decide) (by decide) (by decide)
          (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · rcases (by omega : j=1 ∨ j=2) with rfl|rfl
      · rcases (by omega : k=1 ∨ k=2) with rfl|rfl
        · rcases (by omega : l=1 ∨ l=2) with rfl|rfl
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
        · have hl₁ : l=1 := by omega
          subst l
          refine sorted (e := 2) (f := 2) c hp hr hx hq hs op or' ox oq os
            plow rlow xl ltxq ltqs (by decide) (by decide) (by decide) (by decide)
            (fun _ => ltpr) (by intro h; contradiction) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · have hk₁ : k=1 := by omega
        subst k
        have hl₁ : l=1 := by omega
        subst l
        refine sorted (e := 2) (f := 2) c hp hq hx hr hs op oq ox or' os
          plow qlow xl ltxr rs (by decide) (by decide) (by decide) (by decide)
          (fun _ => pq) (by intro h; contradiction) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · have hj₁ : j=1 := by omega
      subst j
      have hk₁ : k=1 := by omega
      subst k
      have hl₁ : l=1 := by omega
      subst l
      refine sorted (e := 3) (f := 1) c hp hx hq hr hs op ox oq or' os
        plow xl qlow qr rs (by decide) (by decide) (by decide) (by decide)
        (by intro h; contradiction) (fun _ => ltxq) ht ?_ ?_
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
  · rcases (by omega : i=1 ∨ i=2) with rfl|rfl
    · rcases (by omega : j=1 ∨ j=2) with rfl|rfl
      · rcases (by omega : k=1 ∨ k=2) with rfl|rfl
        · rcases (by omega : l=1 ∨ l=2) with rfl|rfl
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
        · have hl₁ : l=1 := by omega
          subst l
          refine sorted (e := 2) (f := 2) c hx hr hp hq hs ox or' op oq os
            xl rlow plow pq ltqs (by decide) (by decide) (by decide) (by decide)
            (fun _ => ltxr) (by intro h; contradiction) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · have hk₁ : k=1 := by omega
        subst k
        have hl₁ : l=1 := by omega
        subst l
        refine sorted (e := 2) (f := 2) c hx hq hp hr hs ox oq op or' os
          xl qlow plow ltpr rs (by decide) (by decide) (by decide) (by decide)
          (fun _ => ltxq) (by intro h; contradiction) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · have hj₁ : j=1 := by omega
      subst j
      have hk₁ : k=1 := by omega
      subst k
      have hl₁ : l=1 := by omega
      subst l
      refine sorted (e := 2) (f := 2) c hx hp hq hr hs ox op oq or' os
        xl plow qlow qr rs (by decide) (by decide) (by decide) (by decide)
        (fun _ => xp) (by intro h; contradiction) ht ?_ ?_
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
  · have hi₁ : i=1 := by omega
    subst i
    have hj₁ : j=1 := by omega
    subst j
    have hk₁ : k=1 := by omega
    subst k
    have hl₁ : l=1 := by omega
    subst l
    refine sorted (e := 3) (f := 1) c hx hp hq hr hs ox op oq or' os
      xl plow qlow qr rs (by decide) (by decide) (by decide) (by decide)
      (by intro h; contradiction) (fun _ => pq) ht ?_ ?_
    · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
    · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he


private lemma cert13994325 : coeffs 13994325 26386022 := by unfold coeffs; decide +kernel

private lemma cert23524460325 : coeffs 23524460325 44355546170 := by unfold coeffs; decide +kernel

private lemma cert19158230925 : coeffs 19158230925 36148850140 := by unfold coeffs; decide +kernel

private lemma cert708854544225 : coeffs 708854544225 1337508149549 := by unfold coeffs; decide +kernel

private lemma cert349858125 : coeffs 349858125 664757522 := by unfold coeffs; decide +kernel

private lemma cert588111508125 : coeffs 588111508125 1117473598670 := by unfold coeffs; decide +kernel

private lemma cert478955773125 : coeffs 478955773125 910717805140 := by unfold coeffs; decide +kernel

private lemma cert8746453125 : coeffs 8746453125 16624045022 := by unfold coeffs; decide +kernel

private lemma cert218661328125 : coeffs 218661328125 415606232522 := by unfold coeffs; decide +kernel

private lemma checked {a b : ℕ} (h : casesAB a b) : coeffs a b := by
  rcases h with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact cert13994325
  · exact cert23524460325
  · exact cert19158230925
  · exact cert708854544225
  · exact cert349858125
  · exact cert588111508125
  · exact cert478955773125
  · exact cert8746453125
  · exact cert218661328125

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

private lemma restrictions {n t : ℕ} (hn : Odd n) (h : 8325 ∣ n)
    (g : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22 ∨ t = 36) :
    (¬ 12 ∣ 2*n+t) := by
  have h3 := dvd_trans (by decide : 3 ∣ 8325) h
  rw [Nat.odd_iff] at hn
  have nmod : 2*n % 12 = 6 := by
    clear h g
    omega
  intro ht
  have ht' := Nat.mod_eq_zero_of_dvd ht
  rw [Nat.add_mod,nmod] at ht'
  rcases g with rfl|rfl|rfl|rfl|rfl <;> revert ht' <;> decide

private lemma exclude {b c d x p q r s f i j k l : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 55 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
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
  have ls := (show 55 ≤ s by omega).trans (Nat.le_self_pow hl.ne' s)
  have lm : 341325 ≤ core b c d := lower hb hc hd
  have mx := Nat.mul_le_mul lm lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have mr := Nat.mul_le_mul mq lr
  have qu : q < 20000 := by
    by_contra! ge
    have qq := ge.trans (Nat.le_self_pow hj.ne' q)
    have rr := (ge.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    have ss := (ge.trans (qr.trans rs).le).trans (Nat.le_self_pow hl.ne' s)
    exact (by decide : ¬341325*55*55*20000*20000*20000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) ss) hn)
  have ru : r < 1000000 := by
    by_contra! ge
    have rr := ge.trans (Nat.le_self_pow hk.ne' r)
    have ss := (ge.trans rs.le).trans (Nat.le_self_pow hl.ne' s)
    exact (by decide : ¬341325*55*55*55*1000000*1000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mq rr) ss) hn)
  have su : s < 1000000000 := by
    by_contra! ge
    exact (by decide : ¬341325*55*55*55*55*1000000000 < 10^21)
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
    have upper := Nat.mul_le_mul ms.le (upper_one hs 54 (by omega) l)
    change sigma 1 m * (54 * sigma 1 (s^l)) ≤ 2 * m * (55 * s^l) at upper
    change sigma 1 m * sigma 1 (s^l) = 2*(m*s^l)+t at eq
    linarith only [eq,upper,Nat.zero_le (m*s^l)]
  have gaps : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22 ∨ t = 36 := by
    by_contra! exc
    have hrep : Represents (m*s^l) t := by
      by_cases ge : 37 ≤ t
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
  have odd : Odd (core b c d*x^f*p^i*q^j*r^k*s^l) := by
    have od : Odd (core b c d) := by
      unfold core
      exact (((show Odd 9 by decide).mul (show Odd 5 by decide).pow).mul
        (show Odd 37 by decide).pow).mul (show Odd 41 by decide).pow
    exact ((((od.mul ox.pow).mul op.pow).mul oq.pow).mul or'.pow).mul os.pow
  have not12 := restrictions odd gs.1 gaps
  have d2 : 2 ≤ d := by
    by_contra! lt
    have odd2 : 2 ∣ sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)*sigma 1 (s^l) := by
      by_cases fx : f=1
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (even_one hx ox fx) _) _) _) _
      by_cases ip : i=1
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (even_one hp op ip) _) _) _) _
      by_cases jq : j=1
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (even_one hq oq jq) _) _) _
      by_cases kr : k=1
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (even_one hr or' kr) _) _
      by_cases ll : l=1
      · exact dvd_mul_of_dvd_right (even_one hs os ll) _
      have ub {z w : ℕ} (z0 : 55 ≤ z) (w2 : 2 ≤ w) : 55^2 ≤ z^w :=
        (Nat.pow_le_pow_left z0 _).trans (Nat.pow_le_pow_right (by omega) w2)
      exact False.elim <| (by decide : ¬341325*55^2*55^2*55^2*55^2*55^2 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul lm (ub xl (by omega))) (ub (by omega) (by omega))) (ub (by omega) (by omega)))
          (ub (by omega) (by omega))) (ub (by omega) (by omega))) hn)
    have sig6 : 6 ∣ sigma 1 (core b c d) := by
      rw [sigma_core, show d = 1 by omega,pow_one,sigma_prime (by decide : Nat.Prime 41)]
      exact dvd_mul_of_dvd_right (by decide) _
    have mul12 := Nat.mul_dvd_mul sig6 odd2
    rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,eq] at mul12
    exact not12 mul12
  have hdiv : core 2 1 2 ∣ core b c d := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 9) (pow_dvd_pow 5 hb))
      (pow_dvd_pow 37 hc)) (pow_dvd_pow 41 d2)
  have dv : core 2 1 2*x*p*q*r ∣ m := Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul hdiv (dvd_pow_self _ hf.ne')) (dvd_pow_self _ hi.ne'))
      (dvd_pow_self _ hj.ne')) (dvd_pow_self _ hk.ne')
  have hd' := deficient_bound hdef (dvd_mul_of_dvd_left dv (s^l))
    (lt_of_le_of_lt (Nat.le_of_dvd mp' dv)
      (lt_mul_of_one_lt_right mp' (hs.one_lt.trans_le (Nat.le_self_pow hl.ne' s))))
  have hm := four_primes hx hp hq hr xl xp pq qr hd'
  obtain ⟨small',deg⟩ := higher xl xp pq qr rs hf hi hj hk hl (lower hb hc d2) hm hn
  have vd := dvd_mul_of_dvd_right (four hx hp hq hr ox op oq or' hf hi hj hk (by omega))
    (sigma 1 (core b c d))
  have vu := dvd_mul_of_dvd_left vd (sigma 1 (s^l))
  rw [← mul_assoc,← mul_assoc,← mul_assoc,eq] at vu
  rw [Nat.odd_iff] at odd
  have gaps' : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22 := by omega
  have bad : ¬3 ∣ sigma 1 (core b c d) := by
    intro dv
    have a : 3 ∣ core b c d := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide : 3 ∣ 9) _) _) _
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left a (x^f)) (p^i)) (q^j)) (r^k)) (s^l)
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv (sigma 1 (x^f))) (sigma 1 (p^i)))
        (sigma 1 (q^j))) (sigma 1 (r^k))) (sigma 1 (s^l))
    omega
  exact arbitrary_order (checked (classify hb hc d2 small' bad)) deg hx hp hq hr hs ox op oq or' os
    xl xp pq qr rs hf hi hj hk hl gaps' hn eq

end FivePrimes

open FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  obtain rfl : 37 = w := hc.2.1
  obtain rfl : 41 = y := hd.2.1
  obtain rfl : 2 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = core b c d * x^f * p^i * q^j * r^k * s^l := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hb.2.2.1 hc.2.2.1 hd.2.2.1 hf hi hj hk hl' hx hp hq hr hs ox op oq or' os xl
    (by omega) (by omega) (by omega) (by omega) hn hw hdef
