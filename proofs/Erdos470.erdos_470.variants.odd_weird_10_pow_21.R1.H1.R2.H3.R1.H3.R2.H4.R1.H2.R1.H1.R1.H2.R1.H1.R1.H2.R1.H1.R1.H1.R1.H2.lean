import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Credit: @para1lel

/-
For exponent 3 on 3, sums of divisors of 35343 cover [7,32130].
The only possible even gaps after adjoining the remaining primes are 2 and 6.
Common divisors of n and σ(n), and the deficient proper divisors, force
single 7 and squared 17 outside the supplied regions.
For a prefix a, b=σ(a), the remaining product z satisfies b ∣ 2az+t.
Successive Euclidean descents dispose of all but a few two-prime products.
In those cases the abundance ratio bounds the next prime, and the final
prime is eliminated by divisibility in the linear and higher-power cases.
-/

namespace FourPrimes

open Finset ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 7 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 25) : List ℕ :=
  [[], [1], [], [3], [1,3], [], [], [7], [1,7], [9], [3,7], [1,3,7], [3,9], [1,3,9], [3,11], [1,3,11],
    [7,9], [1,7,9], [7,11], [3,7,9], [1,3,7,9], [3,7,11], [1,3,7,11], [3,9,11], [1,3,9,11]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 24) (hg : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 35343 ∧ d ≤ 11) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 25, (i.val ≠ 2 ∧ i.val ≠ 5 ∧ i.val ≠ 6) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 35343 ∧ d ≤ 11) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 25 := ⟨t, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i hg
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]

private lemma extend {m cap hi : ℕ} (h : Limited m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 6 ≤ hi) : Limited m a (hi + a) := by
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
  ∀ t : ℕ, 7 ≤ t → t ≤ hi → Represents m t

private lemma base_cover : Covers 35343 32130 := by
  have h : Limited 35343 11 24 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 17 (by decide)
  have h := extend h 21 (by decide)
  have h := extend h 27 (by decide)
  have h := extend h 33 (by decide)
  have h := extend h 51 (by decide)
  have h := extend h 63 (by decide)
  have h := extend h 77 (by decide)
  have h := extend h 99 (by decide)
  have h := extend h 119 (by decide)
  have h := extend h 153 (by decide)
  have h := extend h 187 (by decide)
  have h := extend h 189 (by decide)
  have h := extend h 231 (by decide)
  have h := extend h 297 (by decide)
  have h := extend h 357 (by decide)
  have h := extend h 459 (by decide)
  have h := extend h 561 (by decide)
  have h := extend h 693 (by decide)
  have h := extend h 1071 (by decide)
  have h := extend h 1309 (by decide)
  have h := extend h 1683 (by decide)
  have h := extend h 2079 (by decide)
  have h := extend h 3213 (by decide)
  have h := extend h 3927 (by decide)
  have h := extend h 5049 (by decide)
  have h := extend h 11781 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 35343 ∣ m) (ht : t ≤ 24) (hg : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6) :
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

private lemma digits3 : Digits 3 1309 := by
  let f : Fin 3 → List ℕ := fun i =>
    [[], [1], [1,7]][i.val]!
  have h : ∀ i : Fin 3, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 1309) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 3 = i.val := by decide +kernel
  intro t
  let i : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits7 : Digits 7 5049 := by
  let f : Fin 7 → List ℕ := fun i =>
    [[], [1], [9], [3], [1,3], [3,9], [1,3,9]][i.val]!
  have h : ∀ i : Fin 7, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 5049) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 7 = i.val := by decide +kernel
  intro t
  let i : Fin 7 := ⟨t % 7, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits11 : Digits 11 3213 := by
  let f : Fin 11 → List ℕ := fun i =>
    [[], [1], [1,3,9], [3], [1,3], [7,9], [1,7,9], [7], [1,7], [9], [3,7]][i.val]!
  have h : ∀ i : Fin 11, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 3213) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 11 = i.val := by decide +kernel
  intro t
  let i : Fin 11 := ⟨t % 11, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits17 : Digits 17 2079 := by
  let f : Fin 17 → List ℕ := fun i =>
    [[], [1], [3,7,9], [3], [1,3], [1,3,7,11], [3,9,11], [7], [1,7], [9], [3,7], [1,3,7], [3,9], [1,3,9],
    [3,11], [1,3,11], [7,9]][i.val]!
  have h : ∀ i : Fin 17, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 2079) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 17 = i.val := by decide +kernel
  intro t
  let i : Fin 17 := ⟨t % 17, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 7*p + 73 ≤ hi) (e : ℕ) :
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
    have low : 7 ≤ u := Nat.le_of_mul_le_mul_left (by rw [mul_comm p 7]; omega) hp
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    rw [← ht]
    exact combine hp (dvd_mul_of_dvd_left hv _) hvp ds (ih u low high)

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 35343 ∣ m)
    (hp : 0 < p) (hm' : ¬ p ∣ m) (hl : 3*p + 7 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    let u := (t-7)/p
    let d := (t-7)%p + 7
    have hd : d < p+7 := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
    have ld : 7 ≤ d := by unfold d; omega
    have ht : d + p*u = t := by
      unfold d u
      have := Nat.mod_add_div (t-7) p
      omega
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 5 ∧ w ≠ 6) :
        Represents (m*p^e) w := by
      by_cases low : 7 ≤ w
      · exact ih w low (hw.trans high)
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 5 ∧ u ≠ 6
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · let a := if u = 6 then 2 else 1
      have ha : a ≤ 2 ∧ a ≤ u := by unfold a; split <;> omega
      have he : d + p*a + p*(u-a) = t := by
        rw [add_assoc, ← mul_add, Nat.add_sub_of_le ha.2]
        exact ht
      have hpa : p*a ≤ p*2 := Nat.mul_le_mul_left _ ha.1
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d+p*a) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by unfold a; split <;> omega))

private def Good (m : ℕ) := 35343 ∣ m ∧ ∃ hi, Covers m hi ∧ 11 * hi = 10 * m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 11*(3*p + 7) ≤ 10*m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he, mul_assoc]

private def core (a b c d : ℕ) := 3^a*7^b*11^c*17^d

private lemma prefix_good {a b c d : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    Good (core a b c d) := by
  have h₃ := scale_initial base_cover (by decide : 0 < 3) digits3 (by decide) (by decide)
    (by decide) (a-3)
  have h₇ := scale_initial h₃ (by decide : 0 < 7) digits7
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 7*7+73 ≤ 32130) (Nat.le_mul_of_pos_right _ (by positivity))) (b-1)
  have h₁₁ := scale_initial h₇ (by decide : 0 < 11) digits11
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) (by decide)
    (le_trans (by decide : 7*11+73 ≤ 32130) (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
      (Nat.le_mul_of_pos_right _ (by positivity)))) (c-1)
  have h₁₇ := scale_initial h₁₁ (by decide : 0 < 17) digits17
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) (by decide)
    (le_trans (by decide : 7*17+73 ≤ 32130)
      (le_trans (le_trans (le_trans (le_refl 32130) (Nat.le_mul_of_pos_right _ (by positivity)))
        (Nat.le_mul_of_pos_right _ (by positivity))) (Nat.le_mul_of_pos_right _ (by positivity)))) (d-1)
  have hm : 35343*3^(a-3)*7^(b-1)*11^(c-1)*17^(d-1) = core a b c d := by
    have e₃ : 3^a = 3^3*3^(a-3) := by rw [← pow_add,Nat.add_sub_of_le ha]
    have e₇ : 7^b = 7^1*7^(b-1) := by rw [← pow_add,Nat.add_sub_of_le hb]
    have e₁₁ : 11^c = 11^1*11^(c-1) := by rw [← pow_add,Nat.add_sub_of_le hc]
    have e₁₇ : 17^d = 17^1*17^(d-1) := by rw [← pow_add,Nat.add_sub_of_le hd]
    unfold core
    rw [e₃,e₇,e₁₁,e₁₇]; ring
  rw [hm] at h₁₇
  refine ⟨?_,_,h₁₇,by rw [← hm]; ring⟩
  rw [← hm]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 17 < p) (a b c d : ℕ) :
    p.Coprime (core a b c d) := by
  apply hp.coprime_iff_not_dvd.mpr
  unfold core
  simp only [hp.dvd_mul]
  rintro (((h|h)|h)|h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)

private lemma sigma_core (a b c d : ℕ) : sigma 1 (core a b c d) =
    sigma 1 (3^a)*sigma 1 (7^b)*sigma 1 (11^c)*sigma 1 (17^d) := by
  have c₇ := ((by decide : Nat.Coprime 3 7).pow_left a).pow_right b
  have c₁₁ := (((by decide : Nat.Coprime 3 11).pow_left a).mul_left
    ((by decide : Nat.Coprime 7 11).pow_left b)).pow_right c
  have c₁₇ := (((by decide : Nat.Coprime 3 17).pow_left a).mul_left
    ((by decide : Nat.Coprime 7 17).pow_left b)).mul_left
    ((by decide : Nat.Coprime 11 17).pow_left c)
  unfold core
  rw [isMultiplicative_sigma.map_mul_of_coprime (c₁₇.pow_right d),
    isMultiplicative_sigma.map_mul_of_coprime c₁₁,
    isMultiplicative_sigma.map_mul_of_coprime c₇]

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

private def Q (l : ℕ) := (List.range l).filter (fun q => q.gcd 6469693230 == 1)

private def terminal (q a b : ℕ) : Bool :=
  let D := 2*a-b
  let r := b/D+1
  decide (2*a ≤ b) || (decide (6 < b) && [2,6].all (fun t =>
    decide ((b-t)%D ≠ 0 ∧ ((b*(r+1)-t)%r^2 ≠ 0 ∨ r ≤ q ∨ r%3 = 0))))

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

private def X := [53,59,61,67,71,83,89,97,101,103,107,109,113]

private def congruences (a b : ℕ) :=
  [2,6].all (fun t => smallmod b (10^21/a) 48 b (2*a) 0 t)

private def residual (p a b : ℕ) : Bool :=
  let v := 2*b/(2*a-b)+2
  decide (2*a ≤ b) || congruences a b ||
    (decide (b*(v+1)^2 ≤ 2*a*v^2) &&
     primes (10^21) 3 p 1 5 (Q (v+1)) 52 a b terminal)

private def checkX (c x a b : ℕ) : Bool :=
  let v := 3*b/(2*a-b)+3
  let w := if c = 1 ∧ x = 61 then 399 else v+1
  decide (2*a ≤ b) || congruences a b ||
    (decide (b*(v+1)^3 ≤ 2*a*v^3) &&
     primes (10^21) 3 x 1 5 (Q w) (52*52) a b residual)

private def certificate :=
  (List.range 10).all fun c => decide (c=0) ||
    primes (10^21) 3 51 1 5 X (52*52*52) (27*7*11^c*17^2) (40*8*geom 11 c*307) (checkX c)

private lemma checked : certificate = true := by decide +kernel

private lemma q_mem {l q : ℕ} (hq : q.Prime) (ql : 29 < q) (qu : q < l) : q ∈ Q l := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr qu, ?_⟩
  apply beq_iff_eq.mpr
  change q.Coprime 6469693230
  apply hq.coprime_iff_not_dvd.mpr
  rw [show 6469693230 = 2*3*5*7*11*13*17*19*23*29 by decide]
  simp only [hq.dvd_mul]
  intro h
  rcases h with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h) <;>
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private lemma upper_two {a b q r j k v : ℕ} (hq : q.Prime) (hr : r.Prime)
    (qr : q < r) (hv : 0 < v) (coef : b*(v+1)^2 ≤ 2*a*v^2)
    (ab : 2*(a*q^j*r^k) < b*sigma 1 (q^j)*sigma 1 (r^k)) : q < v+1 := by
  by_contra! bad
  have lu := Nat.mul_le_mul (upper_one hq v bad j) (upper_one hr v (by omega) k)
  have la := Nat.mul_lt_mul_of_pos_left ab (pow_pos hv 2)
  linarith only [la,Nat.mul_le_mul_left b lu,Nat.mul_le_mul_right (q^j*r^k) coef]

private lemma upper_three {a b p q r i j k v : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p < q) (qr : q < r) (hv : 0 < v) (coef : b*(v+1)^3 ≤ 2*a*v^3)
    (ab : 2*(a*p^i*q^j*r^k) < b*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) : p < v+1 := by
  by_contra! bad
  have lu := Nat.mul_le_mul (Nat.mul_le_mul (upper_one hp v bad i)
    (upper_one hq v (by omega) j)) (upper_one hr v (by omega) k)
  have la := Nat.mul_lt_mul_of_pos_left ab (pow_pos hv 3)
  linarith only [la,Nat.mul_le_mul_left b lu,Nat.mul_le_mul_right (p^i*q^j*r^k) coef]

private lemma mod_forbid {a b t z w : ℕ} (ha : 0 < a) (ht : t = 2 ∨ t = 6)
    (hc : congruences a b = true) (hn : a*z < 10^21) (eq : b*w=2*(a*z)+t) : False := by
  have mt : t ∈ ([2,6] : List ℕ) := by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact ht
  have hb : 0 < b := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,zero_mul] at eq
    omega
  have size : z ≤ 10^21/a := by
    rw [Nat.le_div_iff_mul_le ha,mul_comm]
    exact hn.le
  have hu : b ∣ b*z+0 := by rw [add_zero]; exact dvd_mul_right _ _
  have hv : b ∣ 2*a*z+t := by rw [mul_assoc,← eq]; exact dvd_mul_right _ _
  exact smallmod_sound hb size _ _ _ _ _ hu hv (List.all_eq_true.mp hc _ mt)

private lemma last_power {q a b t r k : ℕ} (hc : terminal q a b = true)
    (hb : b < 2*a) (ql : 47 ≤ q) (qr : q < r)
    (hr : r.Prime) (hk : 0 < k) (ht : t = 2 ∨ t = 6)
    (eq : b*sigma 1 (r^k) = 2*(a*r^k)+t) : False := by
  let D := 2*a-b
  have ht' : t ∈ ([2,6] : List ℕ) := by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact ht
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

private lemma finish {a b p q r j k t : ℕ}
    (hc : residual p a b = true) (ha : 0 < a) (lt : b < 2*a)
    (hn : a*q^j*r^k < 10^21) (ht : t = 2 ∨ t = 6)
    (hq : q.Prime) (hr : r.Prime) (pl : 52 ≤ p) (pq : p < q) (qr : q < r)
    (hk : 0 < k) (hj : 0 < j) (uj : j ≤ 5) (sj : a*q^j*52 < 10^21)
    (ls : b*sigma 1 (q^j) < 2*(a*q^j))
    (eq : b*sigma 1 (q^j)*sigma 1 (r^k) = 2*(a*q^j*r^k)+t) : False := by
  dsimp only [residual] at hc
  rw [Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
  rcases hc with (bad|good)|more
  · exact lt.not_ge bad
  · exact mod_forbid (w:=sigma 1 (q^j)*sigma 1 (r^k)) (z:=q^j*r^k) ha ht good
      (by rw [← mul_assoc]; exact hn) (by rw [← mul_assoc,← mul_assoc a]; exact eq)
  rw [Bool.and_eq_true,decide_eq_true_eq] at more
  have uq := upper_two (v:=2*b/(2*a-b)+2) hq hr qr (Nat.succ_pos _) more.1 (by rw [eq]; omega)
  have mem := q_mem hq (by omega) uq
  have check := use_prime more.2 hq pq mem hj uj sj (by omega)
  exact last_power check ls (by omega) qr hr hk ht eq

private lemma middle {a b c x p q r i j k t : ℕ}
    (hc : checkX c x a b = true) (ha : 0 < a) (lt : b < 2*a)
    (hn : a*p^i*q^j*r^k < 10^21) (ht : t = 2 ∨ t = 6)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (xl : 52 ≤ x) (xp : x < p)
    (pq : p < q) (qr : q < r) (pu : c = 1 → x = 61 → p < 399)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (ui : i ≤ 5) (uj : j ≤ 5)
    (hs : b*sigma 1 (p^i) < 2*(a*p^i))
    (ls : b*sigma 1 (p^i)*sigma 1 (q^j) < 2*(a*p^i*q^j))
    (eq : b*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) = 2*(a*p^i*q^j*r^k)+t) : False := by
  dsimp only [checkX] at hc
  rw [Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
  rcases hc with (bad|good)|more
  · exact lt.not_ge bad
  · exact mod_forbid (w:=sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) (z:=p^i*q^j*r^k) ha ht good
      (by simp only [← mul_assoc]; exact hn) (by simp only [← mul_assoc b,← mul_assoc a]; exact eq)
  rw [Bool.and_eq_true,decide_eq_true_eq] at more
  have up := upper_three (v:=3*b/(2*a-b)+3) hp hq hr pq qr (Nat.succ_pos _) more.1 (by rw [eq]; omega)
  have mem := q_mem (l:=if c=1 ∧ x=61 then 399 else 3*b/(2*a-b)+3+1) hp (by omega)
    (by split_ifs with h; exact pu h.1 h.2; exact up)
  have rr := (show 52 ≤ r by omega).trans (Nat.le_self_pow hk.ne' r)
  have qq := (show 52 ≤ q by omega).trans (Nat.le_self_pow hj.ne' q)
  have sj := (Nat.mul_le_mul_left (a*p^i*q^j) rr).trans_lt hn
  have si : a*p^i*(52*52) < 10^21 := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ qq)).trans_lt sj
  have check := use_prime more.2 hp xp mem hi ui si (by omega)
  exact finish check (by have := hp.pos; positivity) hs hn ht hq hr (by omega) pq qr hk hj uj sj ls eq

private lemma arithmetic {c x p q r f i j k t : ℕ}
    (hc : 1 ≤ c) (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 52 ≤ x) (xu : x < 115) (xp : x < p) (pq : p < q) (qr : q < r)
    (hx73 : x ≠ 73) (hx79 : x ≠ 79) (pu : c = 1 → x = 61 → p < 399)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (ht : t = 2 ∨ t = 6)
    (hn : 27*7*11^c*17^2*x^f*p^i*q^j*r^k < 10^21)
    (hd : 40*8*sigma 1 (11^c)*307*sigma 1 (x^f) < 2*(27*7*11^c*17^2*x^f))
    (he : 40*8*sigma 1 (11^c)*307*sigma 1 (x^f)*sigma 1 (p^i) < 2*(27*7*11^c*17^2*x^f*p^i))
    (hs : 40*8*sigma 1 (11^c)*307*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j) <
      2*(27*7*11^c*17^2*x^f*p^i*q^j))
    (eq : 40*8*sigma 1 (11^c)*307*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) =
      2*(27*7*11^c*17^2*x^f*p^i*q^j*r^k)+t) : False := by
  let A := 27*7*11^c*17^2
  have mn : 600831 ≤ A := Nat.mul_le_mul_right (17^2)
    (Nat.mul_le_mul_left (27*7) (Nat.pow_le_pow_right (by decide : 0 < 11) hc))
  have xf := xl.trans (Nat.le_self_pow hf.ne' x)
  have pl := xl.trans xp.le
  have pp := pl.trans (Nat.le_self_pow hi.ne' p)
  have ql := pl.trans pq.le
  have qq := ql.trans (Nat.le_self_pow hj.ne' q)
  have rr := (ql.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
  have sx : A*x^f*(52*52*52) < 10^21 := by
    rw [← mul_assoc,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ pp) qq) rr).trans_lt hn
  have uc : c < 10 := by
    by_contra! h
    have ma : 27*7*11^10*17^2 ≤ A := Nat.mul_le_mul_right (17^2)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 11) h))
    exact (by decide : ¬ 27*7*11^10*17^2*52*(52*52*52) < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul ma xf)).trans_lt sx)
  have uf : f ≤ 5 := by
    by_contra! h
    have fx := (Nat.pow_le_pow_right (by decide : 0 < 52) h).trans (Nat.pow_le_pow_left xl f)
    exact (by decide : ¬ 600831*52^6*(52*52*52) < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul mn fx)).trans_lt sx)
  have ui : i ≤ 5 := by
    by_contra! h
    have px := (Nat.pow_le_pow_right (by decide : 0 < 52) h).trans (Nat.pow_le_pow_left pl i)
    exact (by decide : ¬ 600831*52*52^6*52*52 < 10^21)
      ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul mn xf) px) qq) rr).trans_lt hn)
  have uj : j ≤ 5 := by
    by_contra! h
    have qx := (Nat.pow_le_pow_right (by decide : 0 < 52) h).trans (Nat.pow_le_pow_left ql j)
    exact (by decide : ¬ 600831*52*52*52^6*52 < 10^21)
      ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul mn xf) pp) qx) rr).trans_lt hn)
  have mx : x ∈ X := by
    have h : ∀ y : Fin 115, 52 ≤ y.val → y.val.Prime → y.val ≠ 73 → y.val ≠ 79 →
        y.val ∈ X := by decide +kernel
    exact h ⟨x,xu⟩ xl hx hx73 hx79
  have ca := List.all_eq_true.mp checked _ (List.mem_range.mpr uc)
  rw [Bool.or_eq_true,decide_eq_true_eq,geom_eq (by decide : Nat.Prime 11)] at ca
  have cert := use_prime (ca.resolve_left (by omega)) hx (by omega) mx hf uf sx (by omega)
  exact middle cert (by have := hx.pos; positivity) hd hn ht hp hq hr xl xp pq qr pu hi hj hk ui uj he hs eq

private lemma eval_core (a b c d : ℕ) : sigma 1 (core a b c d) =
    geom 3 a * geom 7 b * geom 11 c * geom 17 d := by
  rw [sigma_core,geom_eq (by decide : Nat.Prime 3),geom_eq (by decide : Nat.Prime 7),
    geom_eq (by decide : Nat.Prime 11),geom_eq (by decide : Nat.Prime 17)]

private lemma core_dvd {a b c d u v w z : ℕ}
    (ha : u ≤ a) (hb : v ≤ b) (hc : w ≤ c) (hd : z ≤ d) :
    core u v w z ∣ core a b c d :=
  Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow _ ha) (pow_dvd_pow _ hb))
    (pow_dvd_pow _ hc)) (pow_dvd_pow _ hd)

private lemma small_prefix {b c d x f : ℕ}
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 2 ≤ d)
    (hx : x.Prime) (hl : 29 ≤ x) (hf : 0 < f)
    (defic : ∀ v, v ∣ core 3 b c d * x^f → sigma 1 v < 2*v) :
    (b = 1 ∨ (b = 2 ∧ c = 1)) ∧ 52 ≤ x := by
  have little : b ≤ 2 := by
    by_contra! h
    have lt := defic _ (dvd_mul_of_dvd_left (core_dvd le_rfl h hc hd) _)
    rw [eval_core] at lt
    exact (by decide : ¬ geom 3 3*geom 7 3*geom 11 1*geom 17 2 < 2*core 3 3 1 2) lt
  have pair : b = 1 ∨ (b = 2 ∧ c = 1) := by
    by_contra! h
    have lt := defic _ (dvd_mul_of_dvd_left (core_dvd le_rfl (by omega : 2 ≤ b)
      (by omega : 2 ≤ c) hd) _)
    rw [eval_core] at lt
    exact (by decide : ¬ geom 3 3*geom 7 2*geom 11 2*geom 17 2 < 2*core 3 2 2 2) lt
  have lt := defic _ (Nat.mul_dvd_mul (core_dvd le_rfl hb hc hd) (dvd_pow_self x hf.ne'))
  have cp := (prefix_coprime hx (by omega) 3 1 1 2).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime cp,eval_core,sigma_prime hx] at lt
  change 1178880*(x+1) < 2*(600831*x) at lt
  exact ⟨pair,by omega⟩

private lemma gap_excess {n t : ℕ} (hwrd : n.Weird) (ht : 0 < t)
    (hs : sigma 1 n = 2*n+t) (gr : Good n) (hu : 3*t ≤ n) :
    t = 2 ∨ t = 5 ∨ t = 6 := by
  by_contra! h
  have hrep : Represents n t := by
    by_cases ge : 7 ≤ t
    · obtain ⟨_,hi',cover,hhi⟩ := gr
      exact cover t ge (by linarith only [hu,hhi,Nat.zero_le n])
    exact small gr.1 (by omega) h
  obtain ⟨z,dz,st⟩ := hrep
  apply represented_excess hwrd hs _ st
  intro u h
  have ul : u ≤ t := by
    rw [← st]
    exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
  exact Nat.mem_properDivisors.mpr ⟨dz u h, lt_of_le_of_lt ul (by omega : t < n)⟩

private lemma narrow {b c d t w y : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 2 ≤ d)
    (dl : d < 4) (pair : b = 1 ∨ (b = 2 ∧ c = 1))
    (gap : t = 2 ∨ t = 5 ∨ t = 6)
    (eq : sigma 1 (core 3 b c d)*w = 2*(core 3 b c d*y)+t) :
    b = 1 ∧ d = 2 ∧ (t = 2 ∨ t = 6) := by
  have no9 (s : 9 ∣ sigma 1 (core 3 b c d)) : False := by
    have div : 9 ∣ core 3 b c d := dvd_trans (by decide : 9 ∣ core 3 1 1 2)
      (core_dvd le_rfl hb hc hd)
    have bad : 9 ∣ t := by
      apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left div y) 2)).mpr
      rw [← eq]
      exact dvd_mul_of_dvd_left s _
    omega
  have one : b = 1 := by
    rcases pair with e|⟨e,h⟩
    · exact e
    apply False.elim; apply no9
    rw [eval_core,e,h]
    exact dvd_mul_of_dvd_left (by decide : 9 ∣ geom 3 3*geom 7 2*geom 11 1) _
  have two : d = 2 := by
    by_contra! h
    apply no9
    rw [eval_core,show d = 3 by omega]
    exact dvd_mul_of_dvd_right (by decide : 9 ∣ geom 17 3) _
  have even : 2 ∣ t := by
    apply (Nat.dvd_add_iff_right (dvd_mul_right 2 (core 3 b c d*y))).mpr
    rw [← eq,eval_core]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide : 2 ∣ geom 3 3) _) _) _) _
  exact ⟨one,two,by omega⟩

private lemma exclude {b c d x p q r f i j k : ℕ}
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 2 ≤ d)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 29 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : core 3 b c d * x^f * p^i * q^j * r^k < 10^21)
    (hwrd : (core 3 b c d * x^f * p^i * q^j * r^k).Weird)
    (hdef : ∀ u ∈ (core 3 b c d * x^f * p^i * q^j * r^k).properDivisors, u.Deficient)
    (big17 : 4 ≤ d → 45 ≤ x → False) (highX : b = 1 → d = 2 → 115 ≤ x → False)
    (x73 : b = 1 → d = 2 → x = 73 → False) (x79 : b = 1 → d = 2 → x = 79 → False)
    (x61 : b = 1 → c = 1 → d = 2 → x = 61 → 399 ≤ p → False) : False := by
  have cx := prefix_coprime hx (by omega) 3 b c d
  have cp := (prefix_coprime hp (by omega) 3 b c d).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := ((prefix_coprime hq (by omega) 3 b c d).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((prefix_coprime hr (by omega) 3 b c d).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  let m := core 3 b c d * x^f * p^i * q^j
  have ab : m*r^k < ∑ u ∈ (m*r^k).properDivisors, u := hwrd.1
  obtain ⟨t, ht, hs⟩ : ∃ t, 0 < t ∧ sigma 1 (m*r^k) = 2*(m*r^k)+t := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m*r^k).properDivisors, u) - m*r^k, by omega, by omega⟩
  have eq := hs
  rw [isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k)] at eq
  have g := prefix_good (by decide : 3 ≤ 3) hb hc (by omega : 1 ≤ d)
  have u : 600831 ≤ core 3 b c d := Nat.le_of_dvd (by unfold core; positivity)
    (core_dvd le_rfl hb hc hd)
  have mpos : 0 < m := by unfold m core; have := hx.pos; have := hp.pos; have := hq.pos; positivity
  have ms := deficient_bound hdef (dvd_mul_right m (r^k))
    (lt_mul_of_one_lt_right mpos (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r)))
  have defic (v : ℕ) (dv : v ∣ core 3 b c d * x^f * p^i) : sigma 1 v < 2*v := by
    have vm : v ∣ m := dvd_mul_of_dvd_left dv _
    exact deficient_bound hdef (dvd_mul_of_dvd_left vm _) ((Nat.le_of_dvd mpos vm).trans_lt
      (lt_mul_of_one_lt_right mpos (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r))))
  have defx (v : ℕ) (dv : v ∣ core 3 b c d * x^f) : sigma 1 v < 2*v :=
    defic _ (dvd_mul_of_dvd_left dv _)
  obtain ⟨pair,high⟩ := small_prefix hb hc hd hx xl hf defx
  have dl : d < 4 := lt_of_not_ge (fun h => big17 h (by omega))
  have xu : x < 10000 := by
    by_contra! bad
    have step := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul u
      (bad.trans (Nat.le_self_pow hf.ne' x)))
      ((bad.trans xp.le).trans (Nat.le_self_pow hi.ne' p)))
      ((bad.trans (xp.trans pq).le).trans (Nat.le_self_pow hj.ne' q)))
      ((bad.trans (xp.trans (pq.trans qr)).le).trans (Nat.le_self_pow hk.ne' r))
    exact (by decide : ¬ 600831*10000*10000*10000*10000 < 10^21) (step.trans_lt hn)
  have ux := Nat.mul_le_mul u (high.trans (Nat.le_self_pow hf.ne' x))
  have up := Nat.mul_le_mul ux ((high.trans xp.le).trans (Nat.le_self_pow hi.ne' p))
  have pu : p < 100000 := by
    by_contra! h
    have step := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ux (h.trans (Nat.le_self_pow hi.ne' p)))
      ((h.trans pq.le).trans (Nat.le_self_pow hj.ne' q)))
      ((h.trans (pq.trans qr).le).trans (Nat.le_self_pow hk.ne' r))
    exact (by decide : ¬ 600831*52*100000*100000*100000 < 10^21) (step.trans_lt hn)
  have qu : q < 6000000 := by
    by_contra! h
    have step := Nat.mul_le_mul (Nat.mul_le_mul up (h.trans (Nat.le_self_pow hj.ne' q)))
      ((h.trans qr.le).trans (Nat.le_self_pow hk.ne' r))
    exact (by decide : ¬ 600831*52*52*6000000*6000000 < 10^21) (step.trans_lt hn)
  have gx := g.mul hx cx (by omega) f
  have gp := gx.mul hp cp (by omega) i
  have gq := gp.mul hq cq (by omega) j
  have ml : 84481645248 ≤ m := Nat.mul_le_mul up
    ((high.trans (xp.trans pq).le).trans (Nat.le_self_pow hj.ne' q))
  have ru : r < 12000000000 := by
    by_contra! h
    exact (by decide : ¬ 84481645248*12000000000 < 10^21)
      ((Nat.mul_le_mul ml (h.trans (Nat.le_self_pow hk.ne' r))).trans_lt hn)
  have gr : Good (m*r^k) := gq.mul hr cr (by omega) k
  have hu : 3*t ≤ m*r^k := by
    have upper := Nat.mul_le_mul ms.le (upper_one hr 28 (by omega) k)
    change sigma 1 m * (28*sigma 1 (r^k)) ≤ 2*m*(29*r^k) at upper
    linarith only [eq,upper,Nat.zero_le (m*r^k)]
  have gap := gap_excess hwrd ht hs gr hu
  unfold m at eq
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)] at eq
  have prod : sigma 1 (core 3 b c d) *
      (sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) =
      2*(core 3 b c d*(x^f*p^i*q^j*r^k))+t := by
    simp only [← mul_assoc (sigma 1 (core 3 b c d)), ← mul_assoc (core 3 b c d)]
    exact eq
  obtain ⟨one,two,even⟩ := narrow hb hc hd dl pair gap prod
  have xu' : x < 115 := lt_of_not_ge (highX one two)
  have pu' (e : c = 1) (s : x = 61) : p < 399 := lt_of_not_ge (x61 one e two s)
  have nx73 := x73 one two
  have nx79 := x79 one two
  subst b d
  have s1 := defx _ (dvd_refl _)
  have s2 := defic _ (dvd_refl _)
  unfold m at ms
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j)] at ms
  rw [isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i)] at s2 ms
  rw [isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)] at s1 s2 ms
  have sh : sigma 1 (core 3 1 c 2) = 40*8*sigma 1 (11^c)*307 := by
    rw [eval_core,geom_eq (by decide : Nat.Prime 11)]
    rfl
  rw [sh] at s1 s2 ms eq
  unfold core at hn s1 s2 ms eq
  simp only [pow_one] at hn s1 s2 ms eq
  exact arithmetic hc hx hp hq hr high xu' xp pq qr nx73 nx79 pu' hf hi hj hk even hn s1 s2 ms eq

end FourPrimes

open FourPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro given xs ys h primes
  obtain ⟨b17,b73,b79,bX,_,b61⟩ := given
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
  obtain rfl : 7 = v := hb.2.1
  obtain rfl : 11 = w := hc.2.1
  obtain rfl : 17 = y := hd.2.1
  obtain rfl : 3 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = core 3 b c d * x^f * p^i * q^j * r^k := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  have nn := hn
  have nw := hw
  have nd := hdef
  rw [hn'] at nn nw nd
  refine exclude hb.2.2.1 hc.2.2.1 hd.2.2.1 hf hi hj hk hx hp hq hr xl
    (by omega) (by omega) (by omega) nn nw nd ?_ ?_ ?_ ?_ ?_
  · intro dh xh
    refine b17 [(3,3),(7,b),(11,c),(17,d)] [(x,f),(p,i),(q,j),(r,k)]
      ⟨?_,?_,rfl⟩ primes hn hw hdef
    · exact .cons ⟨ha.1,rfl,by decide,by simp⟩ (.cons hb (.cons hc
        (.cons ⟨hd.1,rfl,dh,by simp⟩ .nil)))
    · exact ⟨xh,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩
  · intro h₁ h₂ xh
    refine bX [(3,3),(7,b),(11,c),(17,d)] [(x,f),(p,i),(q,j),(r,k)]
      ⟨?_,?_,rfl⟩ primes hn hw hdef
    · exact .cons ha (.cons ⟨hb.1,rfl,hb.2.2.1,fun _ => h₁.symm⟩
        (.cons hc (.cons ⟨hd.1,rfl,hd.2.2.1,fun _ => h₂.symm⟩ .nil)))
    · exact ⟨xh,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩
  · intro h₁ h₂ xh
    subst x
    refine b73 [(3,3),(7,b),(11,c),(17,d),(73,f)] [(p,i),(q,j),(r,k)]
      ⟨?_,?_,rfl⟩ primes hn hw hdef
    · exact .cons ⟨ha.1,rfl,by decide,by simp⟩ (.cons ⟨hb.1,rfl,hb.2.2.1,fun _ => h₁.symm⟩
        (.cons hc (.cons ⟨hd.1,rfl,hd.2.2.1,fun _ => h₂.symm⟩
          (.cons ⟨hx,rfl,hf,by simp⟩ .nil))))
    · exact ⟨xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩
  · intro h₁ h₂ xh
    subst x
    refine b79 [(3,3),(7,b),(11,c),(17,d),(79,f)] [(p,i),(q,j),(r,k)]
      ⟨?_,?_,rfl⟩ primes hn hw hdef
    · exact .cons ⟨ha.1,rfl,by decide,by simp⟩ (.cons ⟨hb.1,rfl,hb.2.2.1,fun _ => h₁.symm⟩
        (.cons hc (.cons ⟨hd.1,rfl,hd.2.2.1,fun _ => h₂.symm⟩
          (.cons ⟨hx,rfl,hf,by simp⟩ .nil))))
    · exact ⟨xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩
  · intro h₁ h₂ h₃ xh ph
    subst x
    refine b61 [(3,3),(7,b),(11,c),(17,d),(61,f)] [(p,i),(q,j),(r,k)]
      ⟨?_,?_,rfl⟩ primes hn hw hdef
    · exact .cons ha (.cons ⟨hb.1,rfl,hb.2.2.1,fun _ => h₁.symm⟩
        (.cons ⟨hc.1,rfl,hc.2.2.1,fun _ => h₂.symm⟩ (.cons ⟨hd.1,rfl,hd.2.2.1,fun _ => h₃.symm⟩
          (.cons ⟨hx,rfl,hf,by simp⟩ .nil))))
    · exact ⟨ph,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩
