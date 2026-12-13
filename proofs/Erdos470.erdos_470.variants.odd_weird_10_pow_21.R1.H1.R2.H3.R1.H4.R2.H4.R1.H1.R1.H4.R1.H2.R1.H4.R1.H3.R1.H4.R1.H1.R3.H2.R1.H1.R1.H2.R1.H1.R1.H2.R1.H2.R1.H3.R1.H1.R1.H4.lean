import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

-- Credit: @para1lel

/-
The divisors of 8325 cover all but five small excesses and this coverage
lifts to n/3. The size bound implies at least one final prime is a
singleton. Thus 41 must be squared. Deficiency of the minimal prefix
multiplied by the first three free primes implies their product is at
least 81³, by AM-GM. This bounds the tail degree by six. The resulting
eight prefixes are excluded by Euclidean congruences on two single primes.
-/

namespace FourPrimes

open Finset ArithmeticFunction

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

private def core (b c d e : ℕ) := 9*5^b*37^c*41^d*43^e

private lemma cp41 (b c : ℕ) : Nat.Coprime 41 (9*5^b*37^c) :=
  (((by decide : Nat.Coprime 41 9).mul_right
    ((by decide : Nat.Coprime 41 5).pow_right b)).mul_right
    ((by decide : Nat.Coprime 41 37).pow_right c))

private lemma cp43 (b c d : ℕ) : Nat.Coprime 43 (9*5^b*37^c*41^d) :=
  ((((by decide : Nat.Coprime 43 9).mul_right
    ((by decide : Nat.Coprime 43 5).pow_right b)).mul_right
    ((by decide : Nat.Coprime 43 37).pow_right c)).mul_right
    ((by decide : Nat.Coprime 43 41).pow_right d))

private lemma prefix_good {b c : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (d e : ℕ) :
    Good (core b c d e) := by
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
  have g := good.mul (by decide) (cp41 b c) (by omega) d
  have hl' := Nat.le_of_dvd (by positivity) g.1
  exact g.mul (by decide) (cp43 b c d) (by omega) e

private lemma lower {b c d e u v w z : ℕ} (hb : u ≤ b) (hc : v ≤ c) (hd : w ≤ d) (he : z ≤ e) :
    core u v w z ≤ core b c d e :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) hb))
    (Nat.pow_le_pow_right (by decide) hc)) (Nat.pow_le_pow_right (by decide) hd))
    (Nat.pow_le_pow_right (by decide) he)

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 43 < p) (b c d e : ℕ) :
    p.Coprime (core b c d e) := by
  apply hp.coprime_iff_not_dvd.mpr
  unfold core
  simp only [hp.dvd_mul]
  rintro ((((h|h)|h)|h)|h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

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

private lemma sigma_core (b c d e : ℕ) : sigma 1 (core b c d e) =
    13*sigma 1 (5^b)*sigma 1 (37^c)*sigma 1 (41^d)*sigma 1 (43^e) := by
  have cp : (9*5^b).Coprime (37^c) := ((by decide : Nat.Coprime 9 37).mul_left
    ((by decide : Nat.Coprime 5 37).pow_left b)).pow_right c
  have sq : sigma 1 9 = 13 :=
    (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 3)).trans (by decide)
  unfold core
  rw [isMultiplicative_sigma.map_mul_of_coprime ((cp43 b c d).symm.pow_right e),
    isMultiplicative_sigma.map_mul_of_coprime ((cp41 b c).symm.pow_right d),
    isMultiplicative_sigma.map_mul_of_coprime cp,
    isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 9 5).pow_right b),sq]

private lemma sigma_min : sigma 1 (core 2 1 2 1) = 1160984968 := by
  rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 37),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 41),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 43)]
  decide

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

private lemma mean_bound {x p q r : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (xl : 49 ≤ x)
    (xp : x < p) (pq : p < q) (qr : q < r)
    (hd : sigma 1 (core 2 1 2 1*x*p*q) < 2*(core 2 1 2 1*x*p*q)) : 81^4 ≤ x*p*q*r := by
  have cx := prefix_coprime hx (by omega) 2 1 2 1
  have cp := (prefix_coprime hp (by omega) 2 1 2 1).mul_right
    ((Nat.coprime_primes hp hx).mpr xp.ne')
  have cq := ((prefix_coprime hq (by omega) 2 1 2 1).mul_right
    ((Nat.coprime_primes hq hx).mpr (by omega))).mul_right
    ((Nat.coprime_primes hq hp).mpr pq.ne')
  rw [isMultiplicative_sigma.map_mul_of_coprime cq.symm,
    isMultiplicative_sigma.map_mul_of_coprime cp.symm,
    isMultiplicative_sigma.map_mul_of_coprime cx.symm,
    sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_min] at hd
  change 1160984968*(x+1)*(p+1)*(q+1) < 2*(601755975*x*p*q) at hd
  have h : 27*(x*p+x*q+p*q) ≤ x*p*q := by
    linarith only [hd,Nat.zero_le (x*p*q),Nat.zero_le x,Nat.zero_le p,Nat.zero_le q]
  have ht : 81^3 ≤ x*p*q := triple_lower hx.pos hp.pos hq.pos h
  have hr : 81 ≤ r := by
    by_contra! ge
    have hl : x*p*q ≤ 80*80*80 := Nat.mul_le_mul
      (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    exact (by decide : ¬81^3 ≤ 80*80*80) (ht.trans hl)
  exact Nat.mul_le_mul ht hr

private lemma force {x p q r b c d e f i j k : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 2 ≤ d) (he : 1 ≤ e)
    (xl : 49 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hl : 81^4 ≤ x*p*q*r) (hn : core b c d e*x^f*p^i*q^j*r^k < 10^21) :
    b < 9 ∧ c < 4 ∧ d < 5 ∧ e < 4 ∧ core b c d e * 81^4 < 10^21 ∧ f+i+j+k ≤ 6 := by
  have small : core b c d e * 81^4 * 49^(f-1+(i-1)+(j-1)+(k-1)) < 10^21 := by
    apply lt_of_le_of_lt _ hn
    simp only [pow_add]
    have eq : core b c d e*x^f*p^i*q^j*r^k =
        core b c d e*(x*p*q*r)*(x^(f-1)*p^(i-1)*q^(j-1)*r^(k-1)) := by
      rw [show x^f = x*x^(f-1) by rw [← pow_succ', Nat.sub_add_cancel hf],
        show p^i = p*p^(i-1) by rw [← pow_succ', Nat.sub_add_cancel hi],
        show q^j = q*q^(j-1) by rw [← pow_succ', Nat.sub_add_cancel hj],
        show r^k = r*r^(k-1) by rw [← pow_succ', Nat.sub_add_cancel hk]]
      ring
    rw [eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_left xl _) (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
  have base : core b c d e * 81^4 < 10^21 := lt_of_le_of_lt
    (Nat.le_mul_of_pos_right _ (by positivity)) small
  refine ⟨?_,?_,?_,?_,base,?_⟩
  · by_contra! ge
    exact (by decide : ¬core 9 1 2 1 * 81^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower ge hc hd he)) base)
  · by_contra! ge
    exact (by decide : ¬core 2 4 2 1 * 81^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower hb ge hd he)) base)
  · by_contra! ge
    exact (by decide : ¬core 2 1 5 1 * 81^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower hb hc ge he)) base)
  · by_contra! ge
    exact (by decide : ¬core 2 1 2 4 * 81^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower hb hc hd ge)) base)
  · by_contra! ge
    exact (by decide : ¬core 2 1 2 1 * 81^4 * 49^3 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ (lower hb hc hd he))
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

private lemma below53 {x : ℕ} (hx : x.Prime) (xl : 49 ≤ x) : 53 ≤ x := by
  by_contra! lt
  interval_cases x <;> revert hx <;> decide

private lemma single {x p q r f i j k A : ℕ} (hx : x.Prime) (xl : 49 ≤ x)
    (xp : x < p) (pq : p < q) (qr : q < r) (la : 14676975 ≤ A)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hn : A*x^f*p^i*q^j*r^k < 10^21) : f=1 ∨ i=1 ∨ j=1 ∨ k=1 := by
  by_contra! bad
  have h₀ := below53 hx xl
  have low {u v e : ℕ} (uv : u ≤ v) (vp : 0 < v) (ee : 2 ≤ e) : u^2 ≤ v^e :=
    (Nat.pow_le_pow_left uv 2).trans (Nat.pow_le_pow_right vp ee)
  have h := Nat.mul_le_mul la (low h₀ hx.pos (by omega : 2 ≤ f))
  have h := Nat.mul_le_mul h (low (by omega : 54 ≤ p) (by omega) (by omega : 2 ≤ i))
  have h := Nat.mul_le_mul h (low (by omega : 55 ≤ q) (by omega) (by omega : 2 ≤ j))
  have h := Nat.mul_le_mul h (low (by omega : 56 ≤ r) (by omega) (by omega : 2 ≤ k))
  exact (by decide : ¬14676975*53^2*54^2*55^2*56^2 < 10^21) (lt_of_le_of_lt h hn)

private def gap (b : ℕ) := if b%3 = 1 then 11 else 1

private lemma residue_one {p : ℕ} (hp : p.Prime) (pl : 49 ≤ p) (op : Odd p)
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

private def start (e : ℕ) := if e = 2 then 53 else 49

private def sieve (e n : ℕ) : List ℕ :=
  ((List.range (n/6+1)).map fun i => start e + 6*i).filter fun p =>
    decide (p ≤ n ∧ p.gcd 307444891294245705 = 1)

private lemma residue {p e : ℕ} (hp : p.Prime) (op : Odd p) (lo : 49 ≤ p)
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

private lemma sieve_mem {p e n : ℕ} (hp : p.Prime) (op : Odd p) (lo : 49 ≤ p)
    (he : 1 ≤ e ∧ e ≤ 3) (bad : ¬3 ∣ sigma 1 (p^e)) (hi : p ≤ n) : p ∈ sieve e n := by
  have hm := residue hp op lo he bad
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨(p - start e) / 6, List.mem_range.mpr (by omega), ?_⟩, ?_⟩
  · unfold start
    split <;> split at hm <;> omega
  apply decide_eq_true
  refine ⟨hi,?_⟩
  apply hp.coprime_iff_not_dvd.mpr
  change ¬p ∣ 3*5*7*11*13*17*19*23*29*31*37*41*43*47
  simp only [hp.dvd_mul]
  intro h
  rcases h with ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h <;>
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private lemma double_gap {a b t q r : ℕ} (ha : 3 ∣ a)
    (hq : q.Prime) (hr : r.Prime) (oq : Odd q) (or' : Odd r) (ql : 49 ≤ q) (qr : q < r)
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

private def limit (a b f : ℕ) :=
  if f = 1 then if b < 2*a then min 3240 (4*b/(2*a-b)) else 3240 else 600

private def second (a b f lo : ℕ) :=
  (sieve f (limit a b f)).all fun p =>
    decide (p ≤ lo ∨ 10^21 ≤ a*p^f*49^2 ∨ (f=1 ∧ 10^21 ≤ a*p^3)) ||
      blocked (a*p^f) (b*(∑ i ∈ range (f+1), p^i))

private def screen (A B e f : ℕ) :=
  (sieve e (if e=1 then 1140 else 3760)).all fun x =>
    decide (10^21 ≤ A*x^e*49^(f+2) ∨ (e=1 ∧ 10^21 ≤ A*x^e*x^3)) ||
      second (A*x^e) (B*(∑ i ∈ range (e+1), x^i)) f (if e=f then x else 0)

private def coeffs (A B : ℕ) :=
  601755975 ≤ A ∧ 0 < B ∧ 3 ∣ A ∧
    screen A B 1 1 = true ∧ screen A B 2 1 = true ∧
    screen A B 3 1 = true ∧ screen A B 2 2 = true

private lemma limit_single {a b p q r t : ℕ} (pp : 49 ≤ p) (tp : 0 < t)
    (pq : p < q) (qr : q < r) (pu : p ≤ 3240)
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
    (xl : 49 ≤ x) (pl : 49 ≤ p) (ql : 49 ≤ q) (qr : q < r)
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
  have small : A*x^e*p^f*49^2 < 10^21 := by
    rw [show A*x^e*p^f*49^2 = A*x^e*p^f*49*49 by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ ql) lr) hn
  have small' : A*x^e*49^(f+2) < 10^21 := by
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
  have xu : x ≤ if e=1 then 1140 else 3760 := by
    split
    · next h =>
      have h₁ := min_x h
      rw [h,pow_one] at h₁
      by_contra! ge
      exact (by decide : ¬601755975*1141*1141^3 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul al (by omega))
          (Nat.pow_le_pow_left (by omega) _)) h₁)
    · by_contra! ge
      have h₁ : 3761^2 ≤ x^e := (Nat.pow_le_pow_left (by omega : 3761 ≤ x) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      exact (by decide : ¬601755975*3761^2*49^3 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul al h₁)
          (Nat.pow_le_pow_right (by decide) (by omega))) small')
  rw [sigma_prime hq,sigma_prime hr,sigma_one_apply_prime_pow hx] at he
  have pu : p ≤ limit (A*x^e) (B*(∑ i ∈ range (e+1), x^i)) f := by
    by_cases h : f=1
    · have ul : p ≤ 3240 := by
        by_contra! ge
        exact (by decide : ¬601755975*49*3241^3 < 10^21)
          (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul al lx)
            (Nat.pow_le_pow_left (by omega) _)) (single h))
      subst f
      rw [pow_one,sigma_prime hp] at he
      exact limit_single pl (by omega) (pq rfl) qr ul he
    · rw [limit,if_neg h]
      by_contra! ge
      have l₁ : 49^2 ≤ x^e := (Nat.pow_le_pow_left xl _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      have l₂ : 601^2 ≤ p^f := (Nat.pow_le_pow_left (by omega : 601 ≤ p) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      exact (by decide : ¬601755975*49^2*601^2*49^2 < 10^21)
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
    (xl : 49 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (deg : f+i+j+k ≤ 6)
    (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (hn : A*x^f*p^i*q^j*r^k < 10^21)
    (he : B*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) =
      2*(A*x^f*p^i*q^j*r^k)+t) : False := by
  have plow : 49 ≤ p := by omega
  have qlow : 49 ≤ q := by omega
  have rlow : 49 ≤ r := by omega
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

private def total (b c d e : ℕ) := 13*(∑ i ∈ range (b+1), 5^i : ℕ) *
    (∑ i ∈ range (c+1), 37^i) * (∑ i ∈ range (d+1), 41^i) * (∑ i ∈ range (e+1), 43^i)

private def casesAB (a b : ℕ) : Prop :=
  (a = 601755975 ∧ b = 1160984968) ∨
  (a = 1112646797775 ∧ b = 2147822190800) ∨
  (a = 1011551793975 ∧ b = 1951644031480) ∨
  (a = 823803929775 ∧ b = 1590549406160) ∨
  (a = 15043899375 ∧ b = 29249330968) ∨
  (a = 20595098244375 ∧ b = 40071583426160) ∨
  (a = 376097484375 ∧ b = 731457980968) ∨
  (a = 9402437109375 ∧ b = 18286674230968)

private lemma classify {b c d e : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 2 ≤ d) (he : 1 ≤ e)
    (bu : b < 9) (cu : c < 4) (du : d < 5) (eu : e < 4)
    (hn : core b c d e * 81^4 < 10^21) (hs : ¬3 ∣ sigma 1 (core b c d e)) :
    casesAB (core b c d e) (sigma 1 (core b c d e)) := by
  have sig : sigma 1 (core b c d e) = total b c d e := by
    rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 37),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 41),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 43)]
    rfl
  rw [sig] at hs ⊢
  have check : ∀ b : Fin 9, ∀ c : Fin 4, ∀ d : Fin 5, ∀ e : Fin 4,
      2 ≤ b.val → 1 ≤ c.val → 2 ≤ d.val → 1 ≤ e.val → core b c d e * 81^4 < 10^21 →
      ¬3 ∣ total b c d e → casesAB (core b c d e) (total b c d e) := by
    unfold casesAB
    decide +kernel
  exact check ⟨b,bu⟩ ⟨c,cu⟩ ⟨d,du⟩ ⟨e,eu⟩ hb hc hd he hn hs

private lemma cert601755975 : coeffs 601755975 1160984968 := by unfold coeffs; decide +kernel

private lemma cert1112646797775 : coeffs 1112646797775 2147822190800 := by unfold coeffs; decide +kernel

private lemma cert1011551793975 : coeffs 1011551793975 1951644031480 := by unfold coeffs; decide +kernel

private lemma cert823803929775 : coeffs 823803929775 1590549406160 := by unfold coeffs; decide +kernel

private lemma cert15043899375 : coeffs 15043899375 29249330968 := by unfold coeffs; decide +kernel

private lemma cert20595098244375 : coeffs 20595098244375 40071583426160 := by unfold coeffs; decide +kernel

private lemma cert376097484375 : coeffs 376097484375 731457980968 := by unfold coeffs; decide +kernel

private lemma cert9402437109375 : coeffs 9402437109375 18286674230968 := by unfold coeffs; decide +kernel

private lemma checked {a b : ℕ} (h : casesAB a b) : coeffs a b := by
  rcases h with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact cert601755975
  · exact cert1112646797775
  · exact cert1011551793975
  · exact cert823803929775
  · exact cert15043899375
  · exact cert20595098244375
  · exact cert376097484375
  · exact cert9402437109375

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

private lemma exclude {b c d e x p q r f i j k : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 49 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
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
  have lx := xl.trans (Nat.le_self_pow hf.ne' x)
  have lp := (xl.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
  have lq := ((xl.trans xp.le).trans pq.le).trans (Nat.le_self_pow hj.ne' q)
  have lr := (((xl.trans xp.le).trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' r)
  have lm : 14676975 ≤ core b c d e := lower hb hc hd he
  have mx := Nat.mul_le_mul lm lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have qu : q < 1000000 := by
    by_contra! ge
    have qq := ge.trans (Nat.le_self_pow hj.ne' q)
    have rr := (ge.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    exact (by decide : ¬14676975*49*49*1000000*1000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) hn)
  have ru : r < 2000000000 := by
    by_contra! ge
    exact (by decide : ¬14676975*49*49*49*2000000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul mq (ge.trans (Nat.le_self_pow hk.ne' _))) hn)
  have g := prefix_good hb hc d e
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
  have oddn : Odd (m*r^k) := by
    unfold m core
    simp only [Nat.odd_mul]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨by decide,(by decide : Odd 5).pow⟩,(by decide : Odd 37).pow⟩,
      (by decide : Odd 41).pow⟩,(by decide : Odd 43).pow⟩,ox.pow⟩,op.pow⟩,oq.pow⟩,or'.pow⟩
  have restr := restrictions oddn gr.1 gaps
  unfold m at restr
  have low := single hx xl xp pq qr lm hf hi hj hk hn
  have even : 2 ∣ sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) := by
    rcases (by omega : f=1 ∨ i=1 ∨ j=1 ∨ k=1) with h|h|h|h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (even_one hx ox h) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (even_one hp op h) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (even_one hq oq h) _) _
    · exact dvd_mul_of_dvd_right (even_one hr or' h) _
  have no6 : ¬6 ∣ sigma 1 (core b c d e) := by
    intro six
    apply restr
    rw [← eq]
    rw [mul_assoc (sigma 1 (core b c d e)), mul_assoc (sigma 1 (core b c d e)),
      mul_assoc (sigma 1 (core b c d e))]
    exact Nat.mul_dvd_mul six even
  have d2 : 2 ≤ d := by
    by_contra! lt
    apply no6
    rw [sigma_core,show d=1 by omega,pow_one,sigma_prime (by decide : Nat.Prime 41)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 6 ∣ 41+1) _) _
  have sd : core 2 1 2 1 ∣ core b c d e := Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 9) (pow_dvd_pow 5 hb))
      (pow_dvd_pow 37 hc)) (pow_dvd_pow 41 d2)) (pow_dvd_pow 43 he)
  have sm : core 2 1 2 1*x*p*q ∣ m := Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul sd (dvd_pow_self _ hf.ne')) (dvd_pow_self _ hi.ne')) (dvd_pow_self _ hj.ne')
  have dl := deficient_bound hdef (dvd_mul_of_dvd_left sm (r^k))
    (lt_of_le_of_lt (Nat.le_of_dvd mp' sm)
      (lt_mul_of_one_lt_right mp' (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r))))
  have bound := mean_bound hx hp hq xl xp pq qr dl
  obtain ⟨bu,cu,du,eu,cutoff,deg⟩ := force hb hc d2 he xl xp pq qr hf hi hj hk bound hn
  have dv : 4 ∣ 2*(core b c d e * x^f*p^i*q^j*r^k)+t := by
    rw [← eq,mul_assoc (sigma 1 (core b c d e)),mul_assoc (sigma 1 (core b c d e)),
      mul_assoc (sigma 1 (core b c d e))]
    exact dvd_mul_of_dvd_right (four hx hp hq hr ox op oq or' hf hi hj hk (by omega)) _
  have gaps' : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22 := by
    unfold m at oddn
    rw [Nat.odd_iff] at oddn
    omega
  have dt : 3 ∣ core b c d e * x^f*p^i*q^j*r^k := by
    exact dvd_trans (by decide : 3 ∣ 8325) gr.1
  have bad : ¬3 ∣ sigma 1 (core b c d e) := by
    intro h
    have dv := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left h (sigma 1 (x^f))) (sigma 1 (p^i))) (sigma 1 (q^j))) (sigma 1 (r^k))
    rw [eq] at dv
    omega
  have cert := checked (classify hb hc d2 he bu cu du eu cutoff bad)
  exact arbitrary_order cert hx hp hq hr ox op oq or' xl xp pq qr hf hi hj hk deg gaps' hn eq

end FourPrimes

open FourPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  obtain rfl : 37 = w := hc.2.1
  obtain rfl : 41 = y := hd.2.1
  obtain rfl : 43 = z := he.2.1
  obtain rfl : 2 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = core b c d e * x^f * p^i * q^j * r^k := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hb.2.2.1 hc.2.2.1 hd.2.2.1 he.2.2.1 hf hi hj hk hx hp hq hr ox op oq or' xl
    (by omega) (by omega) (by omega) hn hw hdef
