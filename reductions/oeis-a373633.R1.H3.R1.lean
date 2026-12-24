import OMAReductions.R_oeis_a373633_R1

-- A373633, one practical summand and one 15-gonal summand.
-- Conditional reduction of the sole covering step.
namespace OMA.R_oeis_a373633_R1_H3_R1

open OMA.S_oeis_a373633 Finset

-- Multiplication by t embeds the old divisor set in the new one.
theorem sigScale (m t : ℕ) (hm : 0 < m) (ht : 0 < t) :
    t * (∑ d ∈ Nat.divisors m, d) ≤ (∑ d ∈ Nat.divisors (m * t), d) := by
  have hinj : Set.InjOn (fun d : ℕ => t * d) (m.divisors : Set ℕ) :=
    fun _ _ _ _ h => Nat.mul_left_cancel ht h
  have hsub : m.divisors.image (fun d => t * d) ⊆ (m * t).divisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    rw [mul_comm t d]
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors hd) t,
      (Nat.mul_pos hm ht).ne'⟩
  have hle := sum_le_sum_of_subset (f := fun d : ℕ => d) hsub
  rw [sum_image hinj] at hle
  rw [mul_sum]
  exact hle

theorem chainStep {m t : ℕ} (h : (∃ fs : List ℕ, fs.prod = m ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1)) (ht : 0 < t) (hle : t ≤ (∑ d ∈ Nat.divisors m, d) + 1) :
    (∃ fs : List ℕ, fs.prod = (m * t) ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := by
  obtain ⟨fs, rfl, hfs⟩ := h
  refine ⟨fs ++ [t], by simp, ?_⟩
  intro i hi
  by_cases hlt : i < fs.length
  · rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]
    exact hfs i hlt
  · have he : i = fs.length := by
      simp only [List.length_append, List.length_singleton] at hi
      omega
    subst i
    rw [List.take_left, List.getElem_append_right le_rfl]
    simpa using And.intro ht hle

theorem chainPow {m t : ℕ} (h : (∃ fs : List ℕ, fs.prod = m ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1)) (hm : 0 < m) (ht : 0 < t)
    (hle : t ≤ (∑ d ∈ Nat.divisors m, d) + 1) (b : ℕ) : (∃ fs : List ℕ, fs.prod = (m * t ^ b) ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    rw [pow_succ, ← mul_assoc]
    apply chainStep ih ht
    have hpos := pow_pos ht b
    have hs : (∑ d ∈ Nat.divisors m, d) ≤ (∑ d ∈ Nat.divisors (m * t ^ b), d) :=
      (Nat.le_mul_of_pos_left _ hpos).trans (sigScale m _ hm hpos)
    omega

theorem baseChain (a b : ℕ) (ha : 3 ≤ a) : (∃ fs : List ℕ, fs.prod = (2 ^ a * 13 ^ b) ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := by
  have hone : (∃ fs : List ℕ, fs.prod = 1 ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := by
    refine ⟨[], rfl, ?_⟩
    simp
  have htwo : (∃ fs : List ℕ, fs.prod = (2 ^ a) ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := by
    simpa using chainPow hone (by decide) (show 0 < 2 by decide) (by decide +kernel) a
  apply chainPow htwo (by positivity) (by decide)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [pow_add]
  have hp : 0 < (2 : ℕ) ^ j := by positivity
  have hs := sigScale (2 ^ 3) _ (by decide) hp
  rw [show (∑ d ∈ Nat.divisors (2 ^ 3), d) = 15 by decide +kernel] at hs
  omega

theorem baseSig (a b : ℕ) (ha : 3 ≤ a) :
    15 * (2 ^ a * 13 ^ b) ≤ 8 * (∑ d ∈ Nat.divisors (2 ^ a * 13 ^ b), d) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [pow_add, mul_assoc]
  have hs := sigScale (2 ^ 3) (2 ^ j * 13 ^ b) (by decide) (by positivity)
  rw [show (∑ d ∈ Nat.divisors (2 ^ 3), d) = 15 by decide +kernel] at hs
  nlinarith only [hs]

theorem baseDouble (a b : ℕ) (ha : 3 ≤ a) :
    2 * (2 ^ a * 13 ^ b) ≤ (∑ d ∈ Nat.divisors (2 ^ a * 13 ^ b), d) + 1 := by
  cases b with
  | zero =>
    rw [pow_zero, mul_one]
    rw [Nat.sum_divisors_prime_pow (f := fun d : ℕ => d) Nat.prime_two]
    have he := geom_sum_mul_add (1 : ℕ) (a + 1)
    rw [mul_one, pow_succ'] at he
    exact he.ge
  | succ b =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ha
    have hs := sigScale 104 (2 ^ j * 13 ^ b) (by decide) (by positivity)
    rw [show (∑ d ∈ Nat.divisors 104, d) = 210 by decide +kernel] at hs
    rw [show 2 ^ (3 + j) * 13 ^ (b + 1) = 104 * (2 ^ j * 13 ^ b) by
      rw [pow_add, pow_succ]
      ring]
    omega

theorem squarePolygonal (k : ℕ) : 2 * polygonal k + 11 * k = 13 * k ^ 2 := by
  by_cases hk : k = 0
  · simp [hk, polygonal]
  have hd : 2 ∣ k * (13 * k - 11) := by
    by_cases h : 2 ∣ k
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (by omega) _
  rw [polygonal, Nat.mul_div_cancel' hd, mul_comm 11 k, ← mul_add, Nat.sub_add_cancel (by omega)]
  ring

theorem pivot_shift (k t : ℕ) :
    polygonal (k + 2 * t) + 11 * t = polygonal k + 26 * (k + t) * t := by
  linarith only [squarePolygonal (k + 2 * t), squarePolygonal k]

-- The two digit corrections are 1 and 7, the inverses of 1 mod 2 and 2 mod 13.
theorem pivot_lift (n M k p c : ℕ)
    (hp : p = 2 ∧ c = 1 ∨ p = 13 ∧ c = 7) (hk : k < 2 * M)
    (hr : Nat.ModEq M (polygonal k) n) :
    let d := ((n / M + p - polygonal k / M % p) * c) % p
    k + 2 * (M * d) < 2 * (M * p) ∧
    (k + 2 * (M * d)) % 2 = k % 2 ∧
    Nat.ModEq (M * p) (polygonal (k + 2 * (M * d))) n := by
  intro d
  have hd : d < p := Nat.mod_lt _ (by omega)
  refine ⟨?_, by omega, ?_⟩
  · nlinarith only [hk, Nat.mul_le_mul_left M (Nat.succ_le_of_lt hd)]
  let r := if p = 2 then 1 else 2
  have hstep : Nat.ModEq p (26 * (k + M * d)) (r + 11) := by
    unfold Nat.ModEq r
    rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num <;> omega
  have hdiv : Nat.ModEq p (polygonal k / M + r * d) (n / M) := by
    let u := n / M + p - polygonal k / M % p
    have hrc : Nat.ModEq p (r * c) 1 := by
      unfold r
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    calc
      _ ≡ polygonal k / M % p + r * (u * c) [MOD p] :=
        (Nat.mod_modEq _ _).symm.add ((Nat.mod_modEq _ _).mul_left r)
      _ = polygonal k / M % p + (r * c) * u := by ring
      _ ≡ polygonal k / M % p + 1 * u [MOD p] := (hrc.mul_right u).add_left _
      _ = n / M + p := by
        rw [one_mul]
        exact Nat.add_sub_of_le ((Nat.mod_lt _ (by omega : 0 < p)).le.trans (Nat.le_add_left _ _))
      _ ≡ n / M [MOD p] := by simp [Nat.ModEq, Nat.add_mod_right]
  have hcorrect : Nat.ModEq (M * p) (polygonal k + M * (r * d)) n := by
    have hh := (hdiv.mul_left' M).add_left (polygonal k % M)
    rw [mul_add, ← add_assoc, Nat.mod_add_div, show polygonal k % M = n % M from hr,
      Nat.mod_add_div] at hh
    exact hh
  apply Nat.ModEq.add_right_cancel' (11 * (M * d))
  rw [pivot_shift]
  calc
    _ ≡ polygonal k + M * ((r + 11) * d) [MOD M * p] := by
      rw [show 26 * (k + M * d) * (M * d) = M * (26 * (k + M * d) * d) by ring]
      exact ((hstep.mul_right d).mul_left' M).add_left _
    _ = polygonal k + M * (r * d) + 11 * (M * d) := by ring
    _ ≡ _ [MOD M * p] := hcorrect.add_right _

-- This also preserves a chosen root for any additional modulus M.
theorem pivot_ext (n M k a b : ℕ) (hk : k < 2 * M) (hr : Nat.ModEq M (polygonal k) n) :
    ∃ j : ℕ, j < 2 * (M * (2 ^ a * 13 ^ b)) ∧ Nat.ModEq (2 * M) j k ∧
      Nat.ModEq (M * (2 ^ a * 13 ^ b)) (polygonal j) n := by
  have advance (T p c : ℕ) (hp : p = 2 ∧ c = 1 ∨ p = 13 ∧ c = 7)
      (h : ∃ j : ℕ, j < 2 * (M * T) ∧ Nat.ModEq (2 * M) j k ∧
        Nat.ModEq (M * T) (polygonal j) n) :
      ∃ j : ℕ, j < 2 * (M * (T * p)) ∧ Nat.ModEq (2 * M) j k ∧
        Nat.ModEq (M * (T * p)) (polygonal j) n := by
    obtain ⟨j, hj, hmod, hroot⟩ := h
    obtain ⟨hl, _, hr'⟩ := pivot_lift n _ j p c hp hj hroot
    rw [← mul_assoc M]
    refine ⟨_, hl, ?_, hr'⟩
    rw [← mul_assoc 2, ← mul_assoc 2, mul_assoc (2 * M), mul_comm (2 * M),
      Nat.add_mul_modulus_modEq_iff]
    exact hmod
  induction b with
  | zero =>
    induction a with
    | zero =>
      simp only [pow_zero, mul_one]
      exact ⟨k, hk, Nat.ModEq.rfl, hr⟩
    | succ a ih =>
      rw [pow_succ, mul_right_comm (2 ^ a)]
      exact advance _ 2 1 (by simp) ih
  | succ b ih =>
    rw [pow_succ, ← mul_assoc (2 ^ a)]
    exact advance _ 13 7 (by simp) ih

theorem pivot (n a b e : ℕ) (he : e < 2) :
    ∃ k : ℕ, k < 2 * (2 ^ a * 13 ^ b) ∧ k % 2 = e ∧
      Nat.ModEq (2 ^ a * 13 ^ b) (polygonal k) n := by
  obtain ⟨k, hk, hp, hr⟩ := pivot_ext n 1 e a b (by omega) (by rw [Nat.ModEq, Nat.mod_one, Nat.mod_one])
  rw [one_mul] at hk hr
  rw [mul_one, Nat.ModEq, Nat.mod_eq_of_lt he] at hp
  exact ⟨k, hk, hp, hr⟩

theorem pivot_unique (a b k l : ℕ)
    (hk : k < 2 * (2 ^ a * 13 ^ b)) (hl : l < 2 * (2 ^ a * 13 ^ b))
    (hp : k % 2 = l % 2)
    (hr : Nat.ModEq (2 ^ a * 13 ^ b) (polygonal k) (polygonal l)) :
    k = l := by
  wlog h : k ≤ l generalizing k l
  · exact (this l k hl hk hp.symm hr.symm (by omega)).symm
  obtain ⟨t, rfl⟩ : ∃ t, l = k + 2 * t := ⟨(l - k) / 2, by omega⟩
  by_cases ht : t = 0
  · simp [ht]
  let C := 26 * (k + t) - 11
  have hC : C + 11 = 26 * (k + t) := Nat.sub_add_cancel (by omega)
  have h2 : Nat.Coprime 2 C := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have h13 : Nat.Coprime 13 C :=
    (show Nat.Prime 13 by decide).coprime_iff_not_dvd.mpr (by omega)
  have hf : polygonal (k + 2 * t) = polygonal k + C * t := by
    linarith only [congrArg (fun x : ℕ => x * t) hC, pivot_shift k t]
  have hd : (2 ^ a * 13 ^ b) ∣ C * t := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.add_left_cancel' (polygonal k)
    rw [← hf, add_zero]
    exact hr.symm
  have hd' := ((h2.pow_left a).mul_left (h13.pow_left b)).dvd_of_dvd_mul_left hd
  have := Nat.le_of_dvd (by omega : 0 < t) hd'
  omega

theorem pivot13_bijective (b : ℕ) :
    Function.Bijective (fun k : Fin (13 ^ b) =>
      (⟨polygonal k.val % (13 ^ b), Nat.mod_lt _ (by positivity)⟩ : Fin (13 ^ b))) := by
  rw [Function.Bijective, Finite.injective_iff_surjective, and_self]
  intro n
  obtain ⟨k, _, _, hr⟩ := pivot n.val 0 b 0 (by decide)
  rw [pow_zero, one_mul] at hr
  have h := Nat.mod_modEq k (13 ^ b)
  have hp : Nat.ModEq (13 ^ b) (polygonal (k % (13 ^ b))) (polygonal k) := by
    apply Nat.ModEq.cancel_left_of_coprime
      (((show Nat.Coprime 13 2 by decide).pow_left b).gcd_eq_one)
    apply (h.mul_left 11).add_right_cancel
    rw [squarePolygonal, squarePolygonal]
    exact (h.pow 2).mul_left 13
  refine ⟨⟨k % (13 ^ b), Nat.mod_lt _ (by positivity)⟩, Fin.ext ?_⟩
  exact Eq.trans (hp.trans hr) (Nat.mod_eq_of_lt n.isLt)

-- M may be composite. Each chosen square root gives both parity branches.
theorem pivot_split (n M y a b e : ℕ) (he : e < 2) (hM : 0 < M)
    (hc : Nat.Coprime M 104) (hy : Nat.ModEq M (104 * n + 121) (y ^ 2)) :
    ∃ j : ℕ, j < 2 * (M * (2 ^ a * 13 ^ b)) ∧ j % 2 = e ∧
      Nat.ModEq M (26 * j) (y + 11) ∧
      Nat.ModEq (M * (2 ^ a * 13 ^ b)) (polygonal j) n := by
  have h26 := (Nat.Coprime.of_dvd_right (by decide : 26 ∣ 104) hc).symm
  have h2 := (Nat.Coprime.of_dvd_right (by decide : 2 ∣ 104) hc).symm
  have ho := Nat.prime_two.coprime_iff_not_dvd.mp h2
  obtain ⟨k, hk, hke, hr⟩ : ∃ k : ℕ, k < 2 * M ∧ k % 2 = e ∧
      Nat.ModEq M (26 * k) (y + 11) := by
    obtain ⟨k, hk, hr⟩ := Nat.exists_mul_mod_eq_of_coprime (y + 11) h26 hM.ne'
    by_cases h : k % 2 = e
    · exact ⟨k, by omega, h, hr⟩
    have hshift : Nat.ModEq M (k + M) k := Nat.add_modEq_left_iff.mpr dvd_rfl
    exact ⟨k + M, by omega, by omega, (hshift.mul_left 26).trans hr⟩
  have hp : Nat.ModEq M (polygonal k) n := by
    apply Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
    apply Nat.ModEq.add_right_cancel' 121
    apply (hr.mul_left 22).add_right_cancel
    calc
      _ = (26 * k) ^ 2 + 121 := by linarith only [squarePolygonal k]
      _ ≡ (y + 11) ^ 2 + 121 [MOD M] := (hr.pow 2).add_right _
      _ = y ^ 2 + 22 * (y + 11) := by ring
      _ ≡ _ [MOD M] := hy.symm.add_right _
  obtain ⟨j, hj, hmod, hroot⟩ := pivot_ext n M k a b hk hp
  exact ⟨j, hj, Eq.trans (hmod.of_mul_right M) hke,
    ((hmod.of_mul_left 2).mul_left 26).trans hr, hroot⟩

-- A square divisor y squared costs only one factor y in the modulus for k.
theorem squareRootPivot (n y a b : ℕ) (hy : 0 < y) (hd : y ^ 2 ∣ 104 * n + 121) :
    ∃ k : ℕ, k < 2 * (y * (2 ^ a * 13 ^ b)) ∧ Nat.ModEq y (26 * k) 11 ∧
      Nat.ModEq (2 ^ a * 13 ^ b * y ^ 2) (polygonal k) n := by
  have hc : Nat.Coprime y 104 := by
    apply Nat.Coprime.of_dvd_left ((show y ∣ y ^ 2 by exact dvd_pow_self y (by decide)).trans hd)
    rw [Nat.coprime_mul_left_add_left]
    decide
  obtain ⟨k, hk, hodd, hroot, hmod⟩ :=
    pivot_split n y 0 a b 1 (by decide) hy hc (by
      rw [zero_pow (by decide)]
      exact Nat.modEq_zero_iff_dvd.mpr ((dvd_pow_self y (by decide : 2 ≠ 0)).trans hd))
  rw [zero_add] at hroot
  have h11 : 11 ≤ 26 * k := by omega
  have hsq : (26 * k - 11) ^ 2 = 104 * polygonal k + 121 := by
    have hh := Nat.sub_add_cancel h11
    linarith only [congrArg (fun z : ℕ => z ^ 2) hh, hh, squarePolygonal k]
  have hdy : y ^ 2 ∣ 104 * polygonal k + 121 := by
    rw [← hsq]
    exact pow_dvd_pow_of_dvd hroot.symm.dvd' 2
  have hmod2 : Nat.ModEq (y ^ 2) (polygonal k) n := by
    apply Nat.ModEq.cancel_left_of_coprime (hc.pow_left 2).gcd_eq_one
    apply Nat.ModEq.add_right_cancel' 121
    exact hdy.modEq_zero_nat.trans hd.zero_modEq_nat
  have hc2 := (Nat.Coprime.of_dvd_right (by decide : 2 ∣ 104) hc).symm
  have hc13 := (Nat.Coprime.of_dvd_right (by decide : 13 ∣ 104) hc).symm
  have hcop := ((hc2.pow_left a).mul_left (hc13.pow_left b)).pow_right 2
  exact ⟨k, hk, hroot, (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    ⟨hmod.of_mul_left y, hmod2⟩⟩

theorem squareFinish {n k d : ℕ} (hd : 0 < d) (hk : polygonal k < n)
    (hr : Nat.ModEq d (polygonal k) n) (hc : (∃ fs : List ℕ, fs.prod = d ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1))
    (h : n ≤ polygonal k + d * ((∑ d ∈ Nat.divisors d, d) + 1)) :
    ∃ k m : ℕ, m + polygonal k = n ∧ (∃ fs : List ℕ, fs.prod = m ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := by
  obtain ⟨s, hs⟩ := hr.dvd'
  have hs0 : 0 < s := by
    by_contra! he
    rw [show s = 0 by omega, mul_zero] at hs
    omega
  refine ⟨k, d * s, by omega, chainStep hc hs0 ?_⟩
  apply Nat.le_of_mul_le_mul_left _ hd
  omega

-- When y is five the upper part of the dyadic interval needs a different scale.
theorem squareFive (n a : ℕ) (ha : 5 ≤ a) (hd : 5 ^ 2 ∣ 104 * n + 121)
    (hlo : 70 * (5 * 2 ^ a) ^ 2 < n) (hhi : n < 104 * (5 * 2 ^ a) ^ 2) :
    ∃ k m : ℕ, m + polygonal k = n ∧ (∃ fs : List ℕ, fs.prod = m ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ha
  let B := 2 ^ (2 + j)
  have hB : 0 < B := by unfold B; positivity
  have he : (2 : ℕ) ^ (5 + j) = 8 * B := by unfold B; rw [pow_add, pow_add]; ring
  rw [he] at hlo hhi
  have hsig : 40 * B ≤ (∑ d ∈ Nat.divisors (B * 5 ^ 2), d) := by
    have hh := sigScale 4 (2 ^ j * 5 ^ 2) (by decide) (by positivity)
    rw [show (∑ d ∈ Nat.divisors 4, d) = 7 by decide +kernel, ← mul_assoc] at hh
    unfold B
    rw [pow_add]
    norm_num at hh ⊢
    refine le_trans ?_ hh
    ring_nf
    omega
  have hc : (∃ fs : List ℕ, fs.prod = (B * 13 * 5 ^ 2) ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := by
    have h1 : (∃ fs : List ℕ, fs.prod = 1 ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := by exact ⟨[], rfl, by simp⟩
    have h2 : (∃ fs : List ℕ, fs.prod = B ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := by
      simpa [B] using chainPow h1 (by decide) (show 0 < 2 by decide) (by decide +kernel) (2+j)
    have h3 : 5 ≤ (∑ d ∈ Nat.divisors B, d) + 1 := by
      have hh := sigScale 4 (2 ^ j) (by decide) (by positivity)
      rw [show (∑ d ∈ Nat.divisors 4, d) = 7 by decide +kernel] at hh
      unfold B
      rw [pow_add, show (2 : ℕ) ^ 2 = 4 by decide]
      have : 0 < (2 : ℕ) ^ j := by positivity
      omega
    rw [mul_right_comm]
    exact chainStep (chainPow h2 hB (by decide) h3 2) (by decide) (by omega)
  have hs : 40 * (B * 13) ≤ (∑ d ∈ Nat.divisors (B * 13 * 5 ^ 2), d) := by
    rw [mul_right_comm B 13]
    nlinarith only [hsig, sigScale (B * 5 ^ 2) 13 (by positivity) (by decide)]
  obtain ⟨k, hk, _, hr⟩ := squareRootPivot n 5 (2 + j) 1 (by decide) hd
  rw [pow_one] at hk hr
  change k < 2 * (5 * (B * 13)) at hk
  have hsmall : polygonal k < n := by
    nlinarith only [Nat.pow_lt_pow_left hk (by decide : 2 ≠ 0), squarePolygonal k,
      hlo, Nat.zero_le k]
  apply squareFinish (by positivity) hsmall hr hc
  change n ≤ polygonal k + B * 13 * 5 ^ 2 * ((∑ d ∈ Nat.divisors (B * 13 * 5 ^ 2), d) + 1)
  nlinarith only [hhi, Nat.mul_le_mul_left B hs, Nat.zero_le (polygonal k), Nat.zero_le B]

-- Try the next dyadic lift first. On overshooting, move back exactly one period.
theorem mediumSquare (n y : ℕ) (hn0 : 1486748 < n) (hy : 5 ≤ y) (hn : 26 * y ^ 4 ≤ n)
    (hd : y ^ 2 ∣ 104 * n + 121) :
    ∃ k m : ℕ, m + polygonal k = n ∧ (∃ fs : List ℕ, fs.prod = m ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := by
  have hy0 : 0 < y := by omega
  have hy2 : 25 ≤ y ^ 2 := Nat.pow_le_pow_left hy 2
  let a := Nat.log 4 (n / (26 * y ^ 2))
  let M := 2 ^ a
  let m := y * M
  have hyq : y ^ 2 ≤ n / (26 * y ^ 2) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    convert hn using 1
    ring
  have ha : 3 ≤ a := by
    apply Nat.le_log_of_pow_le (by decide)
    by_cases h : 64 ≤ y ^ 2
    · exact h.trans hyq
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    norm_num
    omega
  have ha5 : y = 5 → 5 ≤ a := by
    intro h
    apply Nat.le_log_of_pow_le (by decide)
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [h]
    norm_num
    omega
  have hM : 0 < M := by unfold M; positivity
  have hm : 0 < m := Nat.mul_pos hy0 hM
  have hpow : 4 ^ a = M ^ 2 := by
    unfold M
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, mul_comm 2 a]
  have hlo : 26 * m ^ 2 ≤ n := by
    have hh : M ^ 2 * (26 * y ^ 2) ≤ n := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mp
      rw [← hpow]
      exact Nat.pow_log_le_self 4 (by omega)
    unfold m
    convert hh using 1
    ring
  have hupper : n / (26 * y ^ 2) < 4 * M ^ 2 := by
    rw [← hpow, ← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _
  have hhi : n < 104 * m ^ 2 := by
    have hh := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 26 * y ^ 2)).mp hupper
    unfold m
    convert hh using 1
    ring
  have hfit : y ≤ 2 * M := by
    by_contra! h
    nlinarith only [hyq, hupper, Nat.pow_le_pow_left h.le 2]
  have hbase : (∃ fs : List ℕ, fs.prod = M ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := by simpa using baseChain a 0 ha
  have hdbl : 2 * M ≤ (∑ d ∈ Nat.divisors M, d) + 1 := by simpa using baseDouble a 0 ha
  have hchain := chainPow hbase hM hy0 (hfit.trans hdbl) 2
  have hy7 : y ≠ 5 → 7 ≤ y := by
    intro h
    have h2 : ¬ 2 ∣ y := fun hh => by
      have := (hh.trans (dvd_pow_self y (by decide : 2 ≠ 0))).trans hd
      omega
    omega
  have h78 : y ≠ 5 → 78 * M ≤ (∑ d ∈ Nat.divisors (M * y ^ 2), d) := by
    intro h
    have hsig : 15 * M ≤ 8 * (∑ d ∈ Nat.divisors M, d) := by simpa using baseSig a 0 ha
    have hmul := Nat.mul_le_mul_right ((∑ d ∈ Nat.divisors M, d)) (Nat.pow_le_pow_left (hy7 h) 2)
    have hsc := sigScale M (y ^ 2) hM (by positivity)
    norm_num at hmul
    omega
  have h60 : 60 * M ≤ (∑ d ∈ Nat.divisors (M * y ^ 2), d) := by
    by_cases h : y = 5
    · have h4 : 4 ≤ a := by have := ha5 h; omega
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h4
      have hh := sigScale (16 * 5 ^ 2) (2 ^ j) (by decide) (by positivity)
      rw [show (∑ d ∈ Nat.divisors (16 * 5 ^ 2), d) = 961 by decide +kernel, mul_right_comm 16] at hh
      unfold M
      rw [hj, pow_add, h, show (2 : ℕ) ^ 4 = 16 by decide]
      omega
    · have := h78 h
      omega
  have he : M * y ^ 2 * M = m ^ 2 := by unfold m; ring
  obtain ⟨u, hu, hroot, hr⟩ := squareRootPivot n y (a+1) 0 hy0 hd
  rw [pow_zero, mul_one, pow_succ'] at hu hr
  change u < 2 * (y * (2 * M)) at hu
  change Nat.ModEq (2 * M * y ^ 2) (polygonal u) n at hr
  have hu' : u < 4 * m := by unfold m; nlinarith only [hu]
  by_cases h : polygonal u < n
  · have hc : (∃ fs : List ℕ, fs.prod = (2 * M * y ^ 2) ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := by
      rw [show 2 * M * y ^ 2 = M * y ^ 2 * 2 by ring]
      exact chainStep hchain (by decide) (by omega)
    apply squareFinish (by positivity) h hr hc
    have hh : 60 * M ≤ (∑ d ∈ Nat.divisors (2 * M * y ^ 2), d) := by
      rw [show 2 * M * y ^ 2 = M * y ^ 2 * 2 by ring]
      have := sigScale (M * y ^ 2) 2 (by positivity) (by decide)
      omega
    nlinarith only [hhi, he, Nat.mul_le_mul_left (M * y ^ 2) hh,
      Nat.zero_le (polygonal u), Nat.zero_le (M * y ^ 2)]
  have hu2 : 2 * m ≤ u := by
    by_contra! h'
    nlinarith only [h, hlo, Nat.pow_lt_pow_left h' (by decide : 2 ≠ 0), squarePolygonal u,
      Nat.zero_le u]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hu2
  rw [add_comm] at hk
  rw [hk] at h hroot hr hu'
  have hk' : k < 2 * m := by omega
  have hpk : polygonal k < n := by
    nlinarith only [hlo, Nat.pow_lt_pow_left hk' (by decide : 2 ≠ 0), squarePolygonal k,
      Nat.zero_le k]
  have hdk : Nat.ModEq y (26 * (k + m)) 11 := by
    have hm0 : Nat.ModEq y m 0 := (show y ∣ m from dvd_mul_right _ _).modEq_zero_nat
    have hh := ((hm0.add_left (k + m)).mul_left 26).symm
    rw [add_zero, show k + m + m = k + 2 * m by ring] at hh
    exact hh.trans hroot
  have hmod : Nat.ModEq (M * y ^ 2) (polygonal k) n := by
    rw [mul_assoc 2 M] at hr
    apply Nat.ModEq.trans _ (hr.of_mul_left 2)
    symm
    rw [show M * y ^ 2 = y * m by unfold m; ring]
    apply Nat.ModEq.add_right_cancel' (11 * m)
    rw [pivot_shift]
    exact (hdk.mul_right' m).add_left _
  have hdiff : n ≤ polygonal k + 26 * (k + m) * m := by
    have := pivot_shift k m
    omega
  by_cases heq : y = 5
  · by_cases hb : 70 * m ^ 2 < n
    · have hmm : m = 5 * 2 ^ a := by unfold m M; rw [heq]
      rw [hmm] at hb hhi
      rw [heq] at hd
      exact squareFive n a (ha5 heq) hd hb hhi
    have h60' : n ≤ polygonal k + 60 * m ^ 2 := by
      by_cases hsm : 10 * k ≤ 13 * m
      · nlinarith only [hdiff, Nat.mul_le_mul_right m hsm]
      have hmL : 160 ≤ m := by
        have hl : 32 ≤ M := Nat.pow_le_pow_right (by decide : 0 < 2) (ha5 heq)
        unfold m
        rw [heq]
        omega
      nlinarith only [hb, squarePolygonal k, Nat.pow_le_pow_left (lt_of_not_ge hsm).le 2,
        hk', Nat.mul_le_mul_right m hmL]
    apply squareFinish (by positivity) hpk hmod hchain
    nlinarith only [h60', he, Nat.mul_le_mul_left (M * y ^ 2) h60, Nat.zero_le (M * y ^ 2)]
  apply squareFinish (by positivity) hpk hmod hchain
  nlinarith only [hdiff, Nat.mul_le_mul_right m hk'.le, he,
    Nat.mul_le_mul_left (M * y ^ 2) (h78 heq), Nat.zero_le (M * y ^ 2)]

-- A square discriminant gives a product u times w, with u odd.
-- Force the full dyadic divisor onto w and attach u last.
theorem squareCase (n y : ℕ) (hn : 1486748 < n) (hy : 104*n+121=y^2) :
    ∃ k m : ℕ, m + polygonal k = n ∧ (∃ fs : List ℕ, fs.prod = m ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := by
  have hy0 : 12000 ≤ y := by
    by_contra! h
    nlinarith [Nat.mul_le_mul h.le h.le]
  have hr : y % 26 = 11 ∨ y % 26 = 15 := by
    have h : (y % 26) ^ 2 % 26 = 17 := by rw [← Nat.pow_mod, ← hy]; omega
    have ht : ∀ t : Fin 26, t.val ^ 2 % 26 = 17 → t.val = 11 ∨ t.val = 15 := by decide +kernel
    exact ht ⟨_, Nat.mod_lt _ (by decide)⟩ h
  obtain ⟨K, hK, hform⟩ : ∃ K : ℕ, 256 ≤ K ∧ (y = 26*K+11 ∨ y+11 = 26*K) := by
    rcases hr with hr | hr
    · exact ⟨y/26, by omega, Or.inl (by omega)⟩
    · exact ⟨y/26+1, by omega, Or.inr (by omega)⟩
  let a := Nat.log 2 (K/4)
  have ha : 6 ≤ a := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hm : 64 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have hm1 : 4 * 2 ^ a ≤ K := by
    have : 2 ^ a ≤ K/4 := Nat.pow_log_le_self _ (by omega)
    omega
  have hm2 : K < 8 * 2 ^ a := by
    have : K/4 < 2 ^ (a+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ] at this
    omega
  obtain ⟨k, hk, he, hd⟩ := pivot n a 0 ((K+1)%2) (by omega)
  simp only [pow_zero, mul_one] at hk hd
  have hp := squarePolygonal k
  obtain ⟨u, w, hu0, hu, hodd, hw1, hw2, hprod⟩ :
      ∃ u w : ℕ, 0 < u ∧ u ≤ 10 * 2 ^ a ∧ ¬ 2 ∣ u ∧
        24 * 2 ^ a ≤ w ∧ w ≤ 130 * 2 ^ a ∧ w * u + 2 * polygonal k = 2 * n := by
    rcases hform with h | h
    · refine ⟨K+k, 13*(K-k)+11, by omega, by omega, by omega, by omega, by omega, ?_⟩
      rw [h] at hy
      zify [show k ≤ K by omega] at hp hy ⊢
      linarith only [hy, hp]
    · refine ⟨K-k, 13*(K+k)-11, by omega, by omega, by omega, by omega, by omega, ?_⟩
      have hy' : y = 26*K-11 := by omega
      rw [hy'] at hy
      zify [show k ≤ K by omega, show 11 ≤ 13*(K+k) by omega, show 11 ≤ 26*K by omega] at hp hy ⊢
      linarith only [hy, hp]
  have hc : Nat.Coprime (2 * 2 ^ a) u := by
    rw [← pow_succ']
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left _
  have hdw : 2 * 2 ^ a ∣ w := by
    apply hc.dvd_of_dvd_mul_right
    rw [show w*u = 2 * (n - polygonal k) by omega]
    exact Nat.mul_dvd_mul_left _ hd.dvd'
  obtain ⟨q, rfl⟩ := hdw
  have hq0 : 0 < q := by
    by_contra! h
    rw [show q = 0 by omega, mul_zero] at hw1
    omega
  have hq : q ≤ 65 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * 2 ^ a by omega)
    linarith only [hw2]
  have hs := baseSig a 0 (by omega)
  have hb := baseChain a 0 (by omega)
  simp only [pow_zero, mul_one] at hs hb
  have hqC := chainStep hb hq0 (by omega)
  refine ⟨k, 2 ^ a * q * u, ?_, chainStep hqC hu0 ?_⟩
  · linarith only [hprod]
  · have hscale := sigScale (2 ^ a) q (by omega) hq0
    nlinarith only [hscale, Nat.mul_le_mul_left q hs, hw1, hu]

-- A discriminant dilation can be used even when the smaller discriminant
-- is nonsquare. The two new factors r are attached after m.
theorem scaleDiscriminant (n n₀ r k m : ℕ)
    (he : 104*n + 121 = r^2 * (104*n₀ + 121)) (hr : r % 26 = 1)
    (hk : 0 < k) (hm : 0 < m) (hs : r ≤ (∑ d ∈ Nat.divisors m, d) + 1)
    (hn : m + polygonal k = n₀) (hc : (∃ fs : List ℕ, fs.prod = m ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1)) :
    ∃ j p : ℕ, p + polygonal j = n ∧ (∃ fs : List ℕ, fs.prod = p ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := by
  let j := r*k - 11*(r/26)
  have hr0 : 0 < r := by omega
  have hj : 26*j + 11*r = 26*(r*k) + 11 := by
    have := Nat.le_mul_of_pos_right r hk
    unfold j
    omega
  refine ⟨j, m * r ^ 2, ?_, chainPow hc hm hr0 hs 2⟩
  have hP (x : ℕ) : 104*(polygonal x : ℤ) + 121 = (26*(x : ℤ)-11)^2 := by
    have h := squarePolygonal x
    zify at h
    linarith only [h]
  zify at hj he hn ⊢
  have hx : 26*(j : ℤ)-11 = (r : ℤ) * (26*(k : ℤ)-11) := by linarith only [hj]
  have hj' := hP j
  rw [hx, mul_pow] at hj'
  linarith only [he, hj', congrArg (fun z : ℤ => (r : ℤ)^2 * z) (hP k),
    congrArg (fun z : ℤ => (r : ℤ)^2 * z) hn]

-- A composite quotient in this range can always shed its least prime.
-- If the chain stops, the entire outstanding quotient must be one prime.
theorem primeGap {m s : ℕ} (hm : 0 < m) (hc : (∃ fs : List ℕ, fs.prod = m ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1)) (hs : 0 < s)
    (hb : s < ((∑ d ∈ Nat.divisors m, d) + 2) ^ 2) (hbad : ¬ (∃ fs : List ℕ, fs.prod = (m * s) ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1)) :
    ∃ A q : ℕ, 0 < A ∧ A ≤ (∑ d ∈ Nat.divisors m, d) + 1 ∧ s = A * q ∧ q.Prime ∧
      (∑ d ∈ Nat.divisors (m * A), d) + 1 < q := by
  induction s using Nat.strong_induction_on generalizing m with
  | h s ih =>
    have hbig : (∑ d ∈ Nat.divisors m, d) + 1 < s := lt_of_not_ge fun h => hbad (chainStep hc hs h)
    by_cases hp : s.Prime
    · exact ⟨1, s, Nat.one_pos, by omega, by simp, hp, by simpa⟩
    have hp2 := (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
    have hfit : s.minFac ≤ (∑ d ∈ Nat.divisors m, d) + 1 := by
      by_contra! h
      have hle : (∑ d ∈ Nat.divisors m, d) + 2 ≤ s.minFac := h
      exact hb.not_ge ((Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self hs hp))
    obtain ⟨t, ht⟩ := Nat.minFac_dvd s
    have ht0 : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ hs : 0 < s.minFac * t)
    have hlt : t < s := by nlinarith only [ht, Nat.mul_le_mul_right t hp2, ht0]
    have hp0 : 0 < s.minFac := by omega
    have hstep := chainStep hc hp0 hfit
    have hmono : (∑ d ∈ Nat.divisors m, d) ≤ (∑ d ∈ Nat.divisors (m * s.minFac), d) :=
      (Nat.le_mul_of_pos_left _ hp0).trans (sigScale _ _ hm hp0)
    have hbt : t < ((∑ d ∈ Nat.divisors (m * s.minFac), d) + 2) ^ 2 :=
      (hlt.trans hb).trans_le (Nat.pow_le_pow_left (by omega) _)
    obtain ⟨A, q, ha, _, he, hq, hg⟩ := ih t hlt (Nat.mul_pos hm hp0) hstep ht0 hbt
      (by rw [mul_assoc, ← ht]; exact hbad)
    rw [mul_assoc] at hg
    have heq : s = s.minFac * A * q := by rw [mul_assoc, ← he, ← ht]
    have ha0 := Nat.mul_pos hp0 ha
    have hle : s.minFac * A ≤ (∑ d ∈ Nat.divisors m, d) + 1 := by
      have hmono' : (∑ d ∈ Nat.divisors m, d) ≤ (∑ d ∈ Nat.divisors (m * (s.minFac * A)), d) :=
        (Nat.le_mul_of_pos_left _ ha0).trans (sigScale _ _ hm ha0)
      by_contra! h
      rw [pow_two] at hb
      exact hb.not_ge (heq.symm ▸ (Nat.mul_le_mul (show (∑ d ∈ Nat.divisors m, d) + 2 ≤ s.minFac * A by omega)
        (show (∑ d ∈ Nat.divisors m, d) + 2 ≤ q by omega)) : ((∑ d ∈ Nat.divisors m, d) + 2) * ((∑ d ∈ Nat.divisors m, d) + 2) ≤ s)
    exact ⟨_, q, ha0, hle, heq, hq, hg⟩

-- No primality assumption is needed for either of the two appended factors.
theorem twoStep {m A q : ℕ} (hm : 0 < m) (hc : (∃ fs : List ℕ, fs.prod = m ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1)) (ha : 0 < A)
    (hfit : A ≤ (∑ d ∈ Nat.divisors m, d) + 1) (hq : 0 < q) (hh : A * q ≤ A ^ 2 * (∑ d ∈ Nat.divisors m, d) + A) :
    (∃ fs : List ℕ, fs.prod = (m * (A * q)) ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := by
  rw [← mul_assoc]
  apply chainStep (chainStep hc ha hfit) hq
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    A * q ≤ A ^ 2 * (∑ d ∈ Nat.divisors m, d) + A := hh
    _ = A * (A * (∑ d ∈ Nat.divisors m, d) + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left A (Nat.add_le_add_right (sigScale _ _ hm ha) 1)

theorem fourStepBound {m A q : ℕ} (hm : 0 < m) (hc : (∃ fs : List ℕ, fs.prod = m ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1))
    (hr : 15 * m ≤ 8 * (∑ d ∈ Nat.divisors m, d)) (ha : 4 ≤ A) (hfit : A ≤ (∑ d ∈ Nat.divisors m, d) + 1)
    (hq : 0 < q) (hh : A * q ≤ 30 * m) : (∃ fs : List ℕ, fs.prod = (m * (A * q)) ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := by
  apply twoStep hm hc (by omega) hfit hq
  have ht := Nat.mul_le_mul_right ((∑ d ∈ Nat.divisors m, d)) (Nat.pow_le_pow_left ha 2)
  norm_num at ht
  omega

theorem narrowGap {m s : ℕ} (hm : 8 ≤ m) (hc : (∃ fs : List ℕ, fs.prod = m ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1))
    (hr : 15 * m ≤ 8 * (∑ d ∈ Nat.divisors m, d)) (hs : 0 < s) (hb : s ≤ 30 * m)
    (hbad : ¬ (∃ fs : List ℕ, fs.prod = (m * s) ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1)) :
    ∃ A q : ℕ, 1 ≤ A ∧ A ≤ 3 ∧ s = A * q ∧ q.Prime ∧ (∑ d ∈ Nat.divisors (m * A), d) + 1 < q := by
  have hsize : s < ((∑ d ∈ Nat.divisors m, d) + 2) ^ 2 := by
    have h1 : 15 ≤ (∑ d ∈ Nat.divisors m, d) := by omega
    nlinarith only [Nat.mul_le_mul_right ((∑ d ∈ Nat.divisors m, d)) h1, hb, hr, h1]
  obtain ⟨A, q, ha, hfit, he, hq, hg⟩ := primeGap (by omega) hc hs hsize hbad
  refine ⟨A, q, ha, ?_, he, hq, hg⟩
  by_contra! h
  rw [he] at hbad hb
  exact hbad (fourStepBound (by omega) hc hr h hfit hq.pos hb)

-- An auxiliary factor need not be prime or coprime to the base.
theorem extendedBase (a b t : ℕ) (ha : 3 ≤ a) (ht : 0 < t)
    (hfit : t ≤ 2 * (2 ^ a * 13 ^ b)) :
    let m := t * (2 ^ a * 13 ^ b)
    8 ≤ m ∧ 15 * m ≤ 8 * (∑ d ∈ Nat.divisors m, d) ∧ (∃ fs : List ℕ, fs.prod = m ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := by
  intro m
  have hB : 8 ≤ 2 ^ a * 13 ^ b :=
    (show 8 ≤ 2 ^ a from Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hs := sigScale (2 ^ a * 13 ^ b) t (by positivity) ht
  have hd := Nat.mul_le_mul_left t (baseSig a b ha)
  unfold m
  rw [mul_comm t (2 ^ a * 13 ^ b)]
  exact ⟨hB.trans (Nat.le_mul_of_pos_right _ ht), by linarith only [hs, hd],
    chainStep (baseChain a b ha) ht (hfit.trans (baseDouble a b ha))⟩

-- Any failure in the full dyadic window forces a prime times at most seven.
theorem windowGap {m n k : ℕ} (hm : 32 ≤ m) (hc : (∃ fs : List ℕ, fs.prod = m ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1))
    (hr : 15 * m ≤ 8 * (∑ d ∈ Nat.divisors m, d)) (hlo : 26 * m ^ 2 ≤ n) (hhi : n < 104 * m ^ 2)
    (hk : k < 2 * m) (hd : Nat.ModEq m (polygonal k) n)
    (hbad : ¬ ∃ j p : ℕ, p + polygonal j = n ∧ (∃ fs : List ℕ, fs.prod = p ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1)) :
    ∃ A q : ℕ, 1 ≤ A ∧ A ≤ 7 ∧ m * (A * q) + polygonal k = n ∧ q.Prime ∧
      (∑ d ∈ Nat.divisors (m * A), d) + 1 < q ∧ 15 * m * A ^ 2 < 8 * (A * q) := by
  have hp : polygonal k < n := by
    nlinarith only [squarePolygonal k, Nat.pow_lt_pow_left hk (by decide : 2 ≠ 0), hlo,
      Nat.zero_le k]
  obtain ⟨s, hs⟩ := hd.dvd'
  have hs0 : 0 < s := Nat.pos_of_mul_pos_left (show 0 < m * s by omega)
  have hs1 : s < 104 * m := by
    apply Nat.lt_of_mul_lt_mul_left (a := m)
    nlinarith only [hs, hhi, Nat.sub_le n (polygonal k)]
  have hs2 : s < ((∑ d ∈ Nat.divisors m, d) + 2) ^ 2 := by
    have h : 60 ≤ (∑ d ∈ Nat.divisors m, d) := by omega
    nlinarith only [h, Nat.mul_le_mul_right ((∑ d ∈ Nat.divisors m, d)) h, hr, hs1]
  have hfail : ¬ (∃ fs : List ℕ, fs.prod = (m * s) ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := fun h => hbad ⟨k, _, by omega, h⟩
  obtain ⟨A, q, ha, _, he, hq, hg⟩ := primeGap (by omega) hc hs0 hs2 hfail
  have hscl := sigScale m A (by omega) ha
  have hq' : 15 * m * A < 8 * q := by
    linarith only [Nat.mul_le_mul_right A hr, hscl, hg]
  have hA : 15 * m * A ^ 2 < 8 * (A * q) := by
    linarith only [Nat.mul_lt_mul_of_pos_left hq' ha]
  refine ⟨A, q, ha, ?_, by rw [← he]; omega, hq, hg, hA⟩
  by_contra! h
  rw [he] at hs1
  have hl : 64 ≤ A ^ 2 := Nat.pow_le_pow_left (show 8 ≤ A by omega) 2
  linarith only [hA, hs1, Nat.mul_le_mul_left m hl, hm]

-- In the absence of small split primes every prime of the short cofactor
-- belongs to the original support. The bound is uniform in the exponents.
theorem supportGap (n m k A q : ℕ) (hm : 8 ≤ m) (hr : 15 * m ≤ 8 * (∑ d ∈ Nat.divisors m, d))
    (he : m * (A * q) + polygonal k = n) (ha : 0 < A)
    (hs : A * q < ((∑ d ∈ Nat.divisors m, d) + 2) ^ 2) (hg : (∑ d ∈ Nat.divisors (m * A), d) + 1 < q)
    (hrough : ∀ p r : ℕ, p.Prime → p ^ 4 ≤ 16 * n → Nat.ModEq p (polygonal r) n →
      p = 2 ∨ p = 13) :
    ∀ p : ℕ, p.Prime → p ∣ A → p = 2 ∨ p = 13 := by
  have hS : 15 ≤ (∑ d ∈ Nat.divisors m, d) := by omega
  have hq : A * (∑ d ∈ Nat.divisors m, d) < q := by have := sigScale m A (by omega) ha; omega
  have hb : A ^ 2 ≤ 2 * (∑ d ∈ Nat.divisors m, d) := by
    by_contra! h
    nlinarith only [Nat.mul_lt_mul_of_pos_right h (show 0 < (∑ d ∈ Nat.divisors m, d) by omega),
      Nat.mul_lt_mul_of_pos_left hq ha, hs, Nat.mul_le_mul_right ((∑ d ∈ Nat.divisors m, d)) hS, hS]
  have ha4 : A ^ 4 ≤ n := by
    have h : A ^ 2 ≤ m * (∑ d ∈ Nat.divisors m, d) := hb.trans (Nat.mul_le_mul_right _ (by omega))
    linarith only [Nat.mul_le_mul_left (A ^ 2) h,
      Nat.mul_le_mul_left (m * A) hq.le, he, Nat.zero_le (polygonal k)]
  intro p hp hd
  apply hrough p k hp ((Nat.pow_le_pow_left (Nat.le_of_dvd ha hd) 4).trans (ha4.trans (by omega)))
  rw [← he, add_comm]
  exact Nat.ModEq.symm (Nat.add_modEq_left_iff.mpr
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd q) m))

-- The verifier only needs the scaled lower bound on each prefix sum.
theorem fourFactors (n k a b c : ℕ) (ha : 0 < a) (ha' : a ≤ 16)
    (hb : 0 < b) (hb' : b ≤ 15 * a + 1) (hc : 0 < c) (hc' : c ≤ 15 * a * b + 1)
    (hp : polygonal k < n) (hd : 8 * a * b * c ∣ n - polygonal k)
    (hq : (n - polygonal k) / (8 * a * b * c) ≤ 15 * a * b * c + 1) :
    ∃ j m : ℕ, m + polygonal j = n ∧ (∃ fs : List ℕ, fs.prod = m ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := by
  have h8 : (∃ fs : List ℕ, fs.prod = 8 ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := baseChain 3 0 (by decide)
  have hs : (∑ d ∈ Nat.divisors 8, d) = 15 := by decide +kernel
  have h1 := chainStep h8 ha (by omega)
  have h2 : 15 * a ≤ (∑ d ∈ Nat.divisors (8 * a), d) := by
    rw [mul_comm, ← hs]
    exact sigScale 8 a (by decide) ha
  have h3 := chainStep h1 hb (by omega)
  have h4 : 15 * a * b ≤ (∑ d ∈ Nat.divisors (8 * a * b), d) := by
    rw [mul_comm _ b]
    exact (Nat.mul_le_mul_left b h2).trans (sigScale _ _ (by positivity) hb)
  have h5 := chainStep h3 hc (by omega)
  have h6 : 15 * a * b * c ≤ (∑ d ∈ Nat.divisors (8 * a * b * c), d) := by
    rw [mul_comm _ c]
    exact (Nat.mul_le_mul_left c h4).trans (sigScale _ _ (by positivity) hc)
  refine ⟨k, n - polygonal k, by omega, ?_⟩
  have hd' := Nat.mul_div_cancel' hd
  have hpos : 0 < (n - polygonal k) / (8 * a * b * c) := by
    apply Nat.pos_of_mul_pos_left (a := 8 * a * b * c)
    rw [hd']
    omega
  exact hd' ▸ chainStep h5 hpos (hq.trans (Nat.add_le_add_right h6 1))

-- Each 27-bit word stores k and three factors minus one, in widths 9,4,7,7.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem firstBlock (n : ℕ) (hn : 1486748 < n) (hu : n ≤ 1506748) :
    ∃ k m : ℕ, m + polygonal k = n ∧ (∃ fs : List ℕ, fs.prod = m ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := by
  let run := fun (r : ℕ) (f : ℕ → Bool) =>
    Nat.rec (motive := fun _ => Bool) true (fun i prev => prev && f i) r
  have sound (r : ℕ) (f : ℕ → Bool) : run r f = true → ∀ i < r, f i = true := by
    induction r with
    | zero => intro _ i hi; omega
    | succ r ih =>
      change (run r f && f r) = true → _
      rw [Bool.and_eq_true]
      intro h i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact h.2
      · exact ih h.1 i hlt
  let ok := fun (x w : ℕ) =>
    let k := w % 512
    let a := w / 512 % 16 + 1
    let b := w / 8192 % 128 + 1
    let c := w / 1048576 % 128 + 1
    let v := x - polygonal k
    let d := 8 * a * b * c
    decide (polygonal k < x) && decide (b ≤ 15 * a + 1) &&
      decide (c ≤ 15 * a * b + 1) && (v % d == 0) && decide (v / d ≤ 15 * a * b * c + 1)
  have decode (w : ℕ) (hw : ok n w = true) :
      ∃ k m : ℕ, m + polygonal k = n ∧ (∃ fs : List ℕ, fs.prod = m ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := by
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
    obtain ⟨⟨⟨⟨hp, hb⟩, hc⟩, hd⟩, hq⟩ := hw
    exact fourFactors n _ _ _ _ (Nat.succ_pos _) (by omega) (Nat.succ_pos _) hb
      (Nat.succ_pos _) hc hp (Nat.dvd_of_mod_eq_zero hd) hq
  let blocks : List ℕ := [
    0x32fed25de2c80e00b681e009c82803060a00eb61600af82e00e18d401ec05dcdd0093ca1cfe71e7037a79c0a2e9d21100b940e09a300a14e60e00a9829004f81e497783403ca01801bc21006182183f709405850dd1cd40991fa43001d40b4e1cc020268c0104d18000232088009d05f2f78190043030011e0280429099ed9406003380e0141014024f0d802120900ba01e01520b406a8020021606007102e01e5009559f0667cfe7e003341000b682a412102006bc16031204001e3888310606309de099957430032d0f575dd0a007940100f2801a3af014010f058054c0e012f811f8f0934e1cc018035621d3a7cae02cf088020c06003860e00908505a7286891210a64e5e060097421d7c6048047c159cc9029014bc5000af02806a80180198260841060007785402431d805501900ca81e01b5036412101805ca06012702070e6008070b058057419007a41e02328a803c611f3f581601190207b65014b3470db491e0e00a181e00a402aff8f019c3980138730000354008009c0592fd409b9ba01001d1837475e020019c0600b90a12090809a466158027209004f83e0242028057a1180d500101aa00059550880189061c5ce19a39a810028f034028201c82420190484017fc7808027a0e30c1819390905000f6028019c11d6b1606003340f9397814016b0642f743e0042410003f83402a40a5ff1e01bfe3c00004e88803440580478090041c3ec2c68eb475e018078626012f80e0141008839a158071619613bc10004e828010b020054411bde7c2e0175048e3ce06002da0924a343178b203401cd0a005040100a080000f791492ef060248c0e00dbc1f0b16834065b1200138210057041a3af008064d0e005b40e891301f478486a756809803d61101634218f9f849559f058045e19010f0de0087828f6ca01e8ebc01d1d78000177a08310605802bc09014a43e79e6868010b018015816b9ba00f5ac5814049906102c42ecdbfc50008506802e50262f9c11018186041ef854020c058013e2e25fa810008f874033f0a0019a06a39a80e7b65008006f258029009004e410038582a41e1098024e21004946e008580803dc1e001be0e69a68300153037272f019ed94013db2800d29689405250580908090033030004e02803af2980216010042c01a7e6854036a062ec981e,
    0x30d000011e022cd1c38017706406a80400bba3d81b7006003f0189349438093e05b9ba0167b650264121040021e0d00718460047804008f00009d80500aa436008582405ac07805741a2526c284236818071808005b005a39a816009313aff8f040033e2d00ebc88009401803ca03c0db802c5d3c37abde83803a50f8093c1a0049c0600f181800bf482e9d212004241702ef0e4007f0780e160d6543807036e00606dc002ebba1500b9c7793978240282041c5ce1a04aa808008305802da080051e12613bc1640908f8035c14001380d0127c0800c30479fac0b8024e0200efc380172826f1640780c9a1d013b009f880844013e0832a1c0200430b601ff8e7475e040019a0a00b60080093804012700005565500520189266078049d0c007161a0072406ca87005950e00108da050037c58006702403c40f8097c0a04aa806032388406a80380250050121018497783801e50c006880d0127c06fac5086412103803c60500ea0364946865764c0f80f541a013b00601e501801250b803920225fa8175ac5824f6ca040045e1a00b6006012e846ff8f038255402004e4179bbf064010b04005cc1de0b980600e480401c9000093e0200a9cb6024c83802a6078061c2a00a0d06095500412aa00009d8020027418005e8e401c307dcdd00a211b408024f804049f00005b0020182438013f0b9964b0c0620c0d004a008027600404ec00705cc02008f016027387b272f0451cd40a0078c08016c00402d8000039a1500ab8991b6583800ac14004180d001f807c17300782e6000011e32005b41601b503802e504002120a004b466035401801090b80794058d5b836006606413a61461fbc1d211b407209081801461048382450113838005e078022d07b09de0a004a00641ef85802af10000fc02005bcb6006682400ce04006341a0078c077fc781803c3080025212005781602d603804280feaf7a0d0061006003f004007e00108da020083438025f026058f0f800fe1d004ac4600b3844010b0380250020027018023787ab58b04003120d006b4264236804846d00003c6020052016003f838b1c10c0011a1a00f280800940040128000030802f1fac5743f4078025d14002d60d04d180600f180401e30000d50050121016008706412460792fd40a0071c4600c20040184004824205,
    0x152e3018020e060126420014200803a80e00250090072410c27783404880180d542600a2c6e01c6808f6ca05803c60904aa81070e6029242e02005080100a100001e1848010b0580308090127c1167ff8b40343020071a0100e3400a971808022f0d805b449013b010035402bcfeb018045a118db2c20024400802d915803d80e00b60112090828035a022a5c60154b8c019892014028a15daf1e6ee0b98119bbf06a1d4f118091001012200001b784b272f058268c09204049f7fc7829242e01808de61654380fe7f5809a466160013a0e008301e4bf50340343018011e0600e8c20008381402e50580c142904a98b0009c834028f09f9fd601f3fac000037856356e0e0074c19011bc3e0141028035a0180908360147820921700a155f160079409001f81002ee0a80464118248c11003304e01a180800ce058021e0ea1fa03ed34d06a2d2f01a485c01490b801f880848012b1580a1c4e211b411a3af02b56bf12006860100d0c0001ad008031a0dd820229004a01003ac87403ec020027c110127c0e0186816b58b059c848290078c1000b6834010702006b40100d6801169780800bd0e00e160e006101000671a802de0a0024e0600b600e00478168e6a061c39809005ac1e024d12b312401c5a5e018b4bc0000d5888008d0d801380e001f83e7b6502803c612001be11014b82e012e84801090600d5009d9e3450008582803ec01805b83620f7c2e00ad90803ff0dc82420904d181001530a80107018c91c210073041989200984ef06163821924bbc1e0087068030d026a20a1600a942e023204805850e5ff1e090181c3000a4035240e29e624801cc4900001f6008034c0d806880e008601f9397828008f02025540600a98200083808024f0e66dfe2900f28100242034016609807d80100fb000009381400cd058050409012641e017282a35cd120020e010041c00ca87016c1212d807b82900af83000f6034030d01805b0060078c0e032d89404be05c8fd219752349e02268aa06dc02705cc06006100f20f085497ea0668ebc0900334300067028008f0180d8e316923c215b050480139060620c0e8db2c1e004e83401eb09e7e9c41bbe7c6e0186808b4e50d80f322e3873010015587406cc098078611008b42000e481403a515804180e00710315ac58280127020061a01,
    0x35a0464e5e0d002744801d780403af004ed5402004a01601248a405e617b2c961a0093406497784552e30380386120078c174ae587a2d2f04005ca0d0023c673b5500676aa0046c100500610160186824014d0c003ce3a2d33808005f01884bc138073a05bfe3c1810e3124010b27803920a00f0c2600b78d8009e0b8049a020023438004782401ec27825540a0142c28024c847cfeb03b491e12004a4576fef864015e078093e0a0137c080126804024d001ca9c2504d1817473503b312404009d80a5d3a4280156898008f138045a1201470580084867076f14005b00a2d338060142019242e038011e15016e877036e02403ec04705cc0a8d8200801c68180343038043445d1d7818006f8780107040015c1d00e740801b5044011b0b80c8c0500f2816c277838048407963821a0137c06a971818035a039699c02004a8360142978052e0c1674e2a004f8c80244018310608001ba15005b056009382401ec07805442d00618265a67004b4ce0066242320119836ca87024007f17800fc0a8d8200602d6044020c08009be023db281801738a402a50c6deda3a00e7407e7f5818060728005b4120042c1946ae0e4030d04108da0a194b086026f80404df000050805387301600e28a74fcd0c002500a0191808003f84405250846c100293634584bf5038008f04003c60a002f808921701b3124038073a0201aa01600e4824028227803080a00a9ce91b040063608002a5c60590484160955024010f078097c0d009742601ce804039d00009100500aa438024f824075b0c4caba1a002bc4601ad018010703801be12bfe3c16027602606dc04005dc1a01918060136118956f1000c743500ae836016c02402ba1c0268c0a002f8071697818016b0879fd6050123077c173024070b07806945d00e340920f085aae0a1be3e7e1500a081600b6838011f0f8077e1d007904802c7059764c1000c8c02008b83801978780127045cdd00d54b8c08009e884e3ce080017c0238b9c36012e8a5950e04007940a012200803230040646000068605d1d781763348e400ab1451cd40d00a1006005f00400be000050c120109438003f02405d90f8033a1d00e340600e1844008f03806b4050079079b0e08e4008f17802120df3fac0801f6018048710004b02200e2c364236824034407c8bb01d,
    0xb1c10d8017c09009e83e9217028010b1180494010092800019300801c9061668e1e0137c1001a182800ab0212ade2125fa82002c685412aa060013a29014603e5a728740427018064c0100c9800010c814030d059c3d63900a903001ad028038c018019e3600b6c8071e704804ec0600a5c198d8201001e503403c30a00e16114933040016e014008f05805080900e74111697828007f02003cc06002f82e021380b82e6060071a090073430015487400ab018075e06008f02001c6008010c0d8054a19012f81fb3b6929a48f098084e010109c001152014011d1daa5c60900cbc3e015f068036f0a007180100e3000024c84a06dc0580910099da685f60808a8021902001ba162d3380e005580a655d0de4e5e0ed4414319892028007f0180a1a26006302e00a3088007e067e246390192830011707402dc020015601002ac000157888049e0e79fd609019181001f6028e34a020049a060137c0f1b6584801270580eb619002f810008382b5fad0200e30360139c40003f809950e05802c819009305e021287402190180510169d5a02e01d781401e3062485c09a39a81f7fc783403c811800fe01001fc019fb70540184060068609019f03f478487402dc01aab3e1100e740f3b55015f6c80d9e5082e004241e01d4074e34a018620c110121020010c808038b0e006b40900a101001410375fad01805d41600d0ca0028f04801c905806bc1900e3410018682822a40180432010086400016e00812aa05c5a5e09c3f783fab970a801e6024b97e26016382e71a5008049f05802303e54b8c10004782803af02005b80100b7001afd680804ec058027e2901220113b3517402e8099c6940138d2800115200802d8058091e3908a1030013706a76aa026bf5a01d7eb40178b204b82e6058089c1e001fc3e024e86800bf0a045480108a90010b1684800af25e624809f3fac11036e02801e601c6c100600874400094857377e0d803c62925fa81e7b6503403af018073a060043c2000ce094008e0e007d809004e41e0085834024d0200d522100bfc6e5a6701756af1d8020e09490b8117bcf86a76aa01802d61101930ae00f3008007e0580eb21e00d0c10009382801e909929361600a100e01d7808e1cc060097c0ed858430ca87028028609803cc010079800026f814846d058024a19,
    0x3da138013a12002f8174784878007f0430c181d0061807a7a70074f4e001655425010bc36003f03806090f9699c0a00b6c0722d681ab58b0846a1e328b4bc1800f3026ff8f07c0db80d559b4094a9401baf8c0b807861500c385801d7827670e1400eb61a00a300800e20840427038030c027db20380094038021904009be0a19238460147858038c03805b60200a10173b55024028207c6c185d031a40600c300401860051c944500e341600c203802dc040024e0d24bbc26016d80402db00006de15cc4901801478b8e34a0446c100a559b406009c84400ab038038a0554b8c1601520a75fad040073a0a00a3006019301821c423818d2020122016012682422a404006bc1a008b42801ad91802880bc8b5a050041c1809a3038024327805ce2ab17a80806348040c69002acda0224a3438019f12407590f802b83a9b4b128011e044007f038051802f3fac1600830b8028514003920d0027048ab36805566d007e202150127437af8f0a4f6ca07825540d01c60280146004028c005cf9e05913bc5601e5038010b078093e0d007140801c60180106138049405490b816114206401e60400c8c0ab17a80601e28c4021903c3a5e5200d0c165a6702403af040017c0a916b408015f8871f3f0b8064c05bde7c370a36067a79c0c705cc0da54a008005581802dc03c69d42200d681760220a676aa04004901a00e8c27cb96884e34a03d8bd40269a6838026f82401c30f805dc6a007140600b305b5fad03aab3e128b4bc1670e603802e507805145db9f3c0962f5006c5ea000620c126592c3601cf8a605ee0f805080a916b406003f81a8e6a080084e0581b70191b04024024d040071a0aa54a0060242044021c100038a02015305601ce82400ce07807fe1d00c9809367709801090842b7c2500c3456012787923a40c2a5c60a005904600e280401c50048b5a02cc490177fc783891210c009100ab9f3c06010c81984ef0852a50020049c1800a6866b58b07803c60d009280722d680645ad00005fe2200fb0171bad0b802ab0f803080d0191c474a940069528006af7a120041c160141038e5ad1479fd60a00c980671a501a955c0bdcf9e0200a285801438a4b4ce04002121a00e3009afd681a76aa038049402004a8380323024055b14009ca2d00a182973e7806e7cf00002ce15,
    0x56f22007861600a3c2e00df008049d0e0020e0e04aa81e02dc8f401890a0049606002a840008484804df06006da190127c1ea971835e3c9020037c01006f800005601401e605dcf9e09013b01e0244034016b0a5afde2600b6c0ec27784803af05804940900b601e003f82b2f1f020019c11387302001d288a36080600cd22ee0b981e008d06805da118099e0685930e001a489676aa058064c09b17a811e7f5834060d02663c22101aa020d24785402a6160061a0e0093c3e0187969e3c901e9e9c06031a40e011e89402480d807fe1e00ba830010c82b9f9c198015a36cfdb82e0116855964b0e0011e0e004b15e92170372f1f018030c16559b40e0125814024d05f4f38190071410016e028070b09fe2021600a300ef1e480801250d8084e09c7cfc3071a5028060d018038e26014344e009c8480467360071809916b411afd682804ee01bc7920178f2401978f80806460640db80ea54a0101152028008f1a005b60681b3060026781400be06002ce390078c1f169783400ac01e5e3e01cbc7c00030680800de0e0015609006101e02c612a36cb0a2499821d1d7820027700803dc15aebba19b9f3c100095074024b0200c1a010183400016d054b4ce058024e0e009281000a686801c402009dc01013b800005600800ac0db2a1c0e5d1a87002330740146118093816004a42e009f054028406000fe0900c981000f302803a30a0015801002b0000173a4804df05a86882901da03e01d782804cf0200518063db282000c3015776a15e7dde29010a43001f6034024b018068646007140e016d81552e3060013c1900420313b5502801c401d0a1a36d5e7480006f856360805804320900f281e01070a83106098061016916b40e01e3894039d05825540e0109c1000c207400de12009ce21a54a00e012580806070d805b80900e301000378e804cf01dcdd011c9cbc2000e200bcfeb061c694090162c50012682af1640a00496010092c00024204800cf1debf5a09001bc3041ef86b4f4e0180388010071000ab36814015d160454809002ac10018683402db02002ce16009280e0267809242e064297ea9387301e0152868643f1a00212110196c4e01430540343060039a1901ee450004783757bd098099e010133c01a7a70080646058024a8e01aa01fa7e68680259118038a06,
    0xb4e50ff4f381a017b06670f4004e1e800002be32001fc19b3870a4060d042acda0a00870080093019950e08001dc05d858436026782404ee04005180aa44840602e615804bc5864e5e12b9f3c16032303802e3378049a0d0027c0802a501803bf10004b4220092817a7a702400ac04163821d0149c6800e781801860b805ca12008641800d686401e517805483a613bc26011685bf1010bd22420200c981600c48a7312407aebba1a008700610f208401c908002d20500b701801a28e402ad14247481a50ab8474890806912100004d80538d281800c207803ec07922421a0027c0600df019e3c9038057872d7eb41800c3024010707d8bd40ab5efca670e604404ec08004380208a9018016d824034a141699c0d01c2c2801e21072f1f03d6b16120109c164a4d864024b04002181d0033d08010e004021c000013e0200e3016a97183801c4040013c1a25fa8272090844060d038039e050047c560244038073a340038a0a003b806004f804009f0046d961500cf078063482401eb0c4caba1d009b0097fc784404640b806d415002ac174aae06404cf0448b5a0a0073046009f05800ac038038e420079818ab36824f3cd0fd2a500a0049808004f8c4007e08001dc0200ebc1801460274f4e040073a0d008f0260141044048720007461500a943600f18bb37bd2f802361a005a406007700400ee0000b5815001fc1692170380559445cf9e0a009b006006f85801280800a3c15d3f343601a183b3e7f3f804940a0151849978f81801e3080019a120071038003e2e606dc07bed901d004980600c6098018408002d20254d205601ad0380186040064c0a5567c280306818024b03804d8020086416005f06402db04003388d015280600b48040169000028c5201d6c3762f5026356e0f80c8c0d0073c060136004026c000024c0200b7017132e0f80127078017c0d0083028005601813460842c5a1538d281672d68a5950e078067e1a0052026009300401260000a9402d7eb41600660b80c69040084e0a004e4e692740c4050b0b8039e0208a901600e2827af8c0c007180a006f80602a5004054a0065e3e05014bc579892039566d040013a2a2c7a8a800e780401cf0000dd6222d3381922d6824028c04005080d007b0279397847271f1800c1a05009b8394a9402401c907801560a,
    0x2169c1580a94090137c1ef1e4828010b09ce3c6019c78c00004e854009e0d8039e0900e2c3e4a4d86a8e6a0a002b406003306e033600804cf05e0fdc29009e85f978f82800ff02125de16490b82106ef00883df0e0054419003b810021486882dd0180cd801019b00001538174f4e05802521900e741e030682802490241bbc018377800008785402a50e0037c090097430027702984ef0a0024e1100d682001f6816c5ea06003cc0e006ac5e00e207400bc021c3d00600bbd2e416e808011b0d8075e0e0127030005602800ff01c29cc21008700e0084948044b158061029005a4100055835e70801905ba0120b74016141014018605ced540e009b01000378680249018047a260027c0e00ad01402db05962c23e002383e02ef0a802a70246d9616004f82e007f808075b0e52c942e0049810005f0e800bc0180392110071c4ef38400a45ad061251a1e002f81e003f83403ed02001fe01003fc00012480a9528060049a0e0152810005f06801390a3ce100179c200187af8940c6905e6efc1e0073c100125828012e0180492010092400005e008033f0dbc79209ad8283000e202802a701805b0110041c212090849566d05807bef90122c50010c834015a020017801002f00000b68d4028c05e5e3e0900a101e024e87403ed0180438060199840009700802bf360011e19006f810026782803c411800fe160093c40015380803260600c1a09016343071a5034022c020025c01004b8000056108053d15809dc0954b8c1fa7a702ac282018054e0100a9c0001f6808016425801981e012201e1152034015a01800fc1100c342148908140249158015809c9e78513ab406800cd09807da0100fb401938790b9fac0e009be0e5d3a43001b6868015e0a108da110023c21614100ac5ea05805bc19f3fac1e01d3074022c01801dc06015280e00ad008038c06229d85900a3c3000c3028048711d850401b0a0800010e01422840dc6c100e394a83e016d828e1e801802b401005680002928542186158073a0e490b81e00f3034017f1a0069c2181b7020011600801c505e62021978f241001d783691210200c9a2100ea0607b6504801250e004960900b707000f50b403ee220045801008b00070f400a45ad058038809cbc7c10063482ae6e809804d80600dbc2e00c4856952805805d419,
    0x66c03d1cd415015281600e283801e32c0050c2d915380600f200401e400006b0050073c16011602400bc040013e0a00a7c08024404404990b8021215013b81922d683802da0c0030c0d0061048005e0c4065c180638c02257383870f4024021907805b60d55bb00703268d8b4ce0848a9c02002b0180184064012e04007b43a04d182618e300431c60040db812006f8177bcf87802a7040050a2a00e900722a7006454e0000c9a220071cb973e7838e34a07801dc0a00a7c0738f181804df082add8020063036012503803ed04018d20d00d6008921704400af200065e22b01105601d307822a4078011e1a00f2826ab7600556ec0000748020097458019303a155f17aacda0d00d1c080336019e708038053e0200790994890826c28204005180d014640601d200403a40012fd4150092c1802c6864015a04002d20a014b488014f804029f000027215007101800f29a4021a1c004d80a00d6007169784400bc038084a0508a10380285864032a0c0025e2d003fc6601df884007f0b80a320254d2058010e024022c040024c0a00d1c06416e818020b13ce3c60578f241601c603803af07805be2a0046c48028c804051900006b0029078436004f824e1e80400a940a01aa02777d789802a7038093e12cbc7c16014786676aa078039e0a904842601ac0040358000068e02003bc38005583be3a417e62021aa1fa046007f81803ed03c1bbc05018341658e087b4ecf1400bb82d010940801a3804034700705cc12013b81602bf8b803c30c5bfbe1d00610080124818022e101c50e52014bc580077024024d078037c0a9c78c08021509ac28203802bc15002b016003f83806ea17802121d00a0826005e018015a03905ba0500b6c1801220ba91210448b5a0d005bc480292858028408000fe22005343800928a4036f0c52a500d01094061893084038d08000fc1200db0b79fb7066244c0c3a3824d00610060097018022c038050a555d7743600b4824049e0f8035a1a9c78c06015381952e308001fe05031a4180136024021c045cf9e0d004f84800c4858e1e8038084a022448436016e038b4ce07804940d00a0c4601f6818010a1000308020092c160093024009f045cf7e2d019b00602128040425004e3c6020071017afd683bf1010c0064c0d837780600c20040184000017805,
    0x1e30a168ca0638d188000b2008044b16001be190146410007f828030d098cb9a0119734009123808022c058084a092c7043ef38402b573e01802c801005900001c684b812116003080900d60100124828008f09a448e014891c019397854e1e805ce3c60900e8c30028586800af31807303100aa040a971848058e0e5bfbe1e00d1c10005e02b679d0251e122155bb00fab9f0080106358099e0e0147830ba74868043e218075021001fc20022708802880d80cd809004ac5000928b4018a01eae7c01d5cf800014624b31010dc1bbc09001fc300097028055a2192fd41600a7c0e5a32814016906002365e007141e015382803ca0a1699c1138b9c400106888026c06002522e005385000a6877679d01c9a5c31008642000c500a9121058011a59916b41e01f68280127098638c06abfbcee9217048012606105ba09a54a01e00ad0f403ee020031401006280001a184804ed158030c0e00bb83e0306834015f19804781638d2821b3ce808054a06005b60e0033c71614102804252a002cc2100d600e01ad048021c058061c2e010941000ad028b465026cf3a01d9e740000f201401ad0d801fe0900610100056034018f118073a1100d1c0f1697848009f05bce10099c78c1091518b403ee018074806008bc40035e0d400cf2d804920900c981e011602812aa098053e068753c4e01418c801be060019a1e00a98300297074049f09802bc16014942e18e3014009e0e0017809019b01070f4028b465019ce742601ce48e01f700800af16005180e837781059d38b402d8098017a210079821989204800ee058030c190161c7e0152874040f01807dc0100fb80000b39140107358025c090109c1e012583402820a00c8c11006242e5a3280804290d8054e0900e301e00e203403c412006b0069daa820008384801080d845c82e20b7410015106b612132168ca012d19400020780a955c0d807da09008b430009486831c6020068e06010940e014f81401690580cd02e002ac1f489082801e4018081e010103c000155888026c05d8bd40ecddf83e00f586b31613a00ccc219c78c0e0157895e3c9065850409003fc11a7a7034846d09805081124bbc2f7374054012605802b40979c20104a338e956ec020071a11ebd70a000f200b2f1f0600938190092410010e02831c60180f1426,
    0x3679d040053e0a2cb7c080213018078a138021005c7cfc3800830e404ee07922421d00c342800d78180c690812c7a050109416009303803440c006901d38ab0c60172858028218005da02006101778b206400ac07807861a00a1026015481b573e038268c159c78c1600f202401c40f80a320a00eac08017680402ed0000b0a22004b81800e783a864a2c0013c1d2cb7c06006705801ab138049a1200a9c180152878009d14006b00a54b8c26018d084928d100049e22019b01600b316403ee04006de1a004200832e6818010c300079415837781618e302431060c0068e0a258f40800b2018018a03965be022526c3922a7024063a1c002c82a00eac06912381a4fc9138035e0500b7c5601d38e4b465040013e0df3fac26596f804b2df000085025b0a0818015306401c407802361d0049c28003f847679d03805520520b7416ab76024040f040030c1a004200601ff88402a5200075602a55703800b207805250c7e2021a258f407ab9f01800cd181c3981500a883601d202404cf07e8dbe2a00d0c2601d580403ab001668e22008b018014f82757bd0c001dc0d0109808010c84401c5080021002003fc16d2478674f4e0780aba4a006bc083247098009d3012c7a0279c2017a7678a401e4046a20a1d007242800840040108002448e050092416011686404bf278084a0a00aa4084b1e804963d0046c10120091898028c824016b0c003080a0127c29afd684404840b8073a12002f01640b09e7776d144e3c60a010980611520440446138025e42002f83801ac02431c604004d80d006bc07b3ce818b46503eae7c0500eb078038c066454e04008c81a19734085a72884024a080077e22004b81601a382492ef0c00cd80a00aa4060122918040f038084c0200a9c16027703801ef2441bbc0a4891c0800b68d80326080035e02005a478092306556ec0400a940d00fb0260213004042600002144200fb41600560380c69078039e0d0041c2600d780401af000055202005f0f8012407803a4040065a3a197340601d78440466100017c120087018009f064029f04105ba0a0059006015480402a90048bb022b0a081601218a4028c07d6c141a4891c073b550440427086cf3a050056816009287a964a178037c0d004a0280084858038c080cb9a02ebe3036017406636cb0c002ce1a,
    0x7981e005520900d783e00c502801e6098260c0104c180001d1914051906585040e002bc5106ef034939c02003ce010079c00019304bf1010d802b40e004201000e1868034d018050a0678f2420003f0940358060067e1e258f411b3ce82a76aa098048c06ad62c2e015488801e4058cb9a09005b430017f8eb077f018079416cbc7c20008e814034706002c809012605e416e834007f1238c5406005904e01a6808056a162448e09e7eb03ed247868939c01818d2112cb7c0e021384b17ce0e1c3d00e005a41ef0810e8024d098069a0100d340183bf80831c6058038e29009b01e0116868060911aacda110191c4f9b87816454e058031219009203e007f834054601e0efe01c1dfc0049ce008049c0deae7c09010981001f702bcfeb0a005da0600eac0e014281404640d802d619006bc100124834011d02127380124e7000012301556ec05aaab229015281e038c06800aa3980d50160042c4e02a3008058b15802341e00aa4105a32829242e0a4824216004200ee31501403a405d22420e019a05fabf61b4040e0200a8c010151800003f848029f058031409007b030020782b370f025ff1e16012f82e00e4854018406428d81e252185e0097034011d01965be060092c20095505671e3060043019197341001538340285020093c210071020024f856b60a0decf3a090059010009f0680246020050416009604e017681405190580932194891c1001f6834040e019c5ce2191fa440008e808066c060013e0e004243e00f202b370f0180756060133c20016e048035805ec2c21e00e31be0174068039d098023a01004740071a5048058d0d805043e0043c316141034028501c8b5a11006bc0e0207008034705c6d9619d5cf81000ad0340246018021006a39a82f9b87808050b0d806d419007989018e302800ff1a0081c010103800596f81482dd06007dc09008983f22a7029c62a01e6e1e01cdc3c00014280974e90d803382901c2c30011603401070a5cf9e118557c600123008018915807461978f241e019506800aa118050a0100a14004236854028f0d968ca090062810ab760280646098048c010091800e31500800ff0600a3c19cbc7c1e014306800be098064c11005900e00f3049e708060081e0900af83e01d202802ed01b8c5401718a80001d7848024906004d80e,
    0x3ca0b808f80500aa416012302400bc07808589d0037808bb26098010910287540501c603602978b800ef0f8638c0d009282600f1898021c0816b180200c2038e31502485862c007560a817b849036e05804e7301255602005905600a4064012e07f5f181d00c98265ac6004b58c000185205197341720f087802a7079c79c1a0037c48495580492ab000030c120059016021283896ac14002100a003780603e481b077f038048a054891c1600c2038011d0412c7a0a011f008098301806071049bd84200fb818017682400cd0c007480d50ea80800f3818939c03800de05d1b7c57d3ce07a4fc9140053e0d0109c2600c209800ee08001bc020163438f2c5178040e04009321a00e3027978f844006f23818d212d5cf816033603b370f04005101d030a408006f00400de0042f74420037c3706ef038009c0fe62021d011f006030684402591390a56050103c1921218e402850400a320d50ea806027704400cd1000518125d3a438596f8240246040084c0a0093c4601a681801690800f9205004945600878661e6c240035e0a001bc080056044026c08008f8020062816416e839c62a040049a5a030a40783bf81801c410287540200ca8364890878052e0f805520a001fc26023e004047c0045a5e15007901801d58268e6a0c007461a0091406a1d500543aa00009ce25d9e74160385864009c1400b581a214ac099bbf084054a08018520201aa856007f83801090c00a3c1a001bc071b5591801cf0858bd412755ac56008402402ed040cb9a0a01f240806148040c29000048a020c718184b1e82584ef0c002c80a04c18080125847370f038069a05915381800de97a912107a448e0a0079c080122804024500000de0200f0c36005e03802431f802d84d214ac060354898028503e0efe05002b076bbb50b8012c0fde2c81ad7eb4260037804006f000020e1500fb81601a2064075b0fc2c5a1a01f24060267844026e101273805899b0560097038b2df046ae7c0a04c180600f1859c62a0390a560200e9018015383b173f1c003080d0079c06008e81891611850fd0252d194160213024009f07ce3c60d00d34084295804852b0000f920200c205600d782401390c52ab81d002f82800b7898015c138260c020103c16aacf86403ab04003c62dc1dfc0803e480407c900003ce02,
    0x4cf098017a01002f40000f480802460590a56090072890004e86ae7cf0a002d42124aac0e03f400892df258097c19011f01000830eb5f2e02003d201007a4000171809c62a0580f920950ea81002a302a351f0180fd00101fa0000066088963d060260c0900d1c1fab9f034032c01805c60100b8c00015314801e90e003ce09bfe3c30008786802e51a019d0060092420004e01402860e102023e030a41002e592a473a0279fd61601d6c411a8f80803a30d8047a29cda7cf107560eb5f2e018043811003780e019600802ed05803c80e0091410aaac8a803c50246a3e018d47c000324908051e0d805ce2e0046c3e00c503404270a006580100cb000003f897279e15d1cd419001bc10008e828038c0a16b1806004b821af970080426060069a09d1d7830004e06a473a01925560600a9c20f1e484801af060638c0e0042c51b3ce835234401ebe5c01d7cb8013ac610b873d1de0efe09d9d74b0020702803c5018074c21011f00e0674014b2df05b09de19214ac119b87829566d09801dc1150ea80f239d00a162d0d9273809006101e4a92968028c09f2e5a2600bfc4e91a200a244c0e2add80e01f24100142828022e11c8e740191ce80001e280802e4260023e2e04c18100123028009c01a46880148d100041e61d403ab0580a8c090079c10015107401c7220078a0100f14005ac60140164060053e0e019b01ee315028042511802d211009140e4955815224706008c829837781e02bd0a80ce802004d811008b020004e00801080592fd419c9cbc30aacf86802190a007d816001bc0e00c2088963d058027219004bc5e5a3283400ae0180138010027000014e8d401c30d80a320e00b943160220b402dc0a008f806006102e015408b573e06005182900d34100176828e34a0a28754060049440015d08b76ee158023a096cf285e01228e80ce8018039e11214ac0e005700802ad158047819c1dfc1001cf8b492ab021e54a36001bcc000e2049a48f0d8068e0e004683e029286b6424220015c01002b8000323054015f358081c0924e701001d48b645ad098061a1604c180e0674008042605e6e1e0979c201e00f20369528098048a060079c0e026784801af05805c829009241e596f828b58c01819d001033a00000c214800bf0e0050a09015181000c486892ab01800de06,
    0x6f0fd1cd41a00e1808008d01802e3038049415214ac16021303a473a04005da0d0090c08014111803a4086df1a02858b4380674025234404002121a0047c0798f0898029f080064c1501f2417a3af06403c504009d43d006f827b7c68076f8d00005045204c18160154838049f0c309de1a002b008416e846351f0380386250079c1600f587804ec0c008f80a00e18074764984032c038023e020091cb6036607803ee07a87540a0090c06005e81805190800a9e0500474185ac6024009c04165be0d0061828008f804011f000054c05d3c38b6495582402e72c2e9cc4a087100800f481b5f2e038070c0200a983800b2038b46507818520a002b00603f401a2d2f0b804860201038189123838042a3451ab83d00a906601c3004038600004381200d341601e58e4040f078048a0a859a0060121804024300001561501aa85802258b800ae04002721a031a428005e046473a038015802c1dfc17939786675680f800de0a0871006026f85923440380546420091818006f024846d0c002100d00a9808005600400ac0042cd00224e701601728640ce80412c7a0d0046808019601b616110000fe15718a818004e0a401e407804781a8747cc70b340061668000438802019b078004787801840c10a560a018342601ce85801070b80fd0050151816006706641e10f802da1a0153c0610e200421c400005c6050090c5600c5038058e0f80f920a00a980603638d8014d1000432150062436023e024b58c040260c0a00468060273898042508003ca3200bb418a1d502492ab04003ce0a002f409614104401840800a9e02005ac37b3ce83ba79c0f8084c0db17a829239d01a71e3080054c020491838016f07802ad378035e0d007a40802a7804054f00002340200b6838061482556ec07802ce1d01fa008015300402a600045481500474164a1612403ca0c005520d00b8c08008d004011a000024c1224bbc36012282403a40780b1a1d002f40600e20840ce803ebe5c052cb7c19988087800de040069a0a0092c2670f404401cc1380a94120103816003782575dd0f80a161d007a406004e018052e100039e12cdc3c1601f703923a40fe0efe0a01fa00748f0ada06dc0b8017a020126436017507891210f802c80d00b8c06014205882dd0848e740500a14160066864051907927380a,
    0x97ea0d8081c0e009e8dfaf9702a4242018638c11007104e02e580801390de6e1e0e859a0100116876d7ff01806960600c184000938c80ce805802c829258f41e011e8a8055a0200b96010172c00b9e601543aa060017a090871011939786805850180cf8260047c0f212100802ed158048c0e0047c5f239d028007e0264f5c0600c706f6bff808023c0d803d20900b783e91a2028034c124848401909080000978140c290600fd0090041c5001e2828010c21daffe01b5ffc0002c2808b58c05805c609007b85e028e1f4055a018053e110090c0e416e84892ab05803c6190153c1049ce03404e60180b0a01016140001cd154016b0e003081900a9810016d074007e01edf1a0648e904001a5814006f0600b1a1e0046810004e029956d020054a21002b00e02ad008015e0dc6a3e090041c3002a3034016f2a00a32118d8202e0273008e3ce0e006580900aa41f90f0934012f0200ab4010156800003f00892ef0e0268c1954d205f21218e9e3c90a009cc010139800012484800de05ae9d21e00bfc50017407573cc01800fc01001f800024e88802180e6be5c09c7cfc3e0057029956d018068e112d19420005e04807c9060051e1e002f41000568a8034b020070c06010e8ae00f2888130606165be0e005901e00460b4012f0180486060103c20b9e600801e7062448c49007a410067402804ee0a005b816005fc6ecab680804cf1dc8e740901fa01001460ab27ae022e798015cf30000153848047c05a46880900b8c10019507400ac0a32ada01655b400009780943aa058078a09005b0500207034034b018454816004680e008f814036a0e0019c2ed5cf81f9b878340466118025e01004bc00cb2588801652e1c3981981b70305ac602b97bc118074a3100e944e01579480c2905802100e8d47c10495582b27ae01843880600d3cc001a5808010f0d801380900cb0100123034026c098084a1100a102e0121814024505c824219004203e01ad0b68f0912006960100d2c0122d6854051e0e001bc29006281ee315034012609ce3c611002f40f93d7008006f05dff1e19d7cb8107ad60f4011f020075e1654b8c2e0056014070b0d803de290051851737406b6f8d01e4f5c01c9eb80041ee195228a1d8015c09d9e741e006f02801cf098054c0601fa00f0b340140546060050419,
    0x49a00003c812ad62c360037839764c1416b180d00c7c06415700482ae00003cc0291ce81993d702401e314125560d85ab00800e6886424203805ca0248d101801f606404df0c001580a006104800f300401e6000043e92002f41600838672f8e140268c1a0059c08017280402e5000063e020043096429583973cc0442cd00a00a7407cfc61180585038041e05007a41600f4879956d040085a2dd9c7808018f804031f0073f582201fa017b7c6824039d0c043880a85ab006032508401081000ab44500b8c160983038012f04001bc0d012784800c50440108080053a02002743800f3838040e0780c8e3d0059c0602e5818055a038049022005a0760186867370f07ddf5e2a20b7426014e804029d0042d58020033436008f82400aa27807461dd9c7807b3ce844007e038053e128d47c160047864034b0400a9e0a0083c090b5600616ac00002ce0200cb01601d60f80246078054c0a00870296bff818011f138025475856f85601c302406460c002340a003fc2600b38040167006ce3c02c9fb4b8012182727ae04287540d754300802c2818e34a0b80a3212d7cb817036e06402a20f80d501a0092427b38f007671e0000c1a1501c2c3983bf83801290fc82421a0083c06012e9c5956d0380b9605d4c18780056024035c17818520d002f02601f704691e33bdbfbe22b9ba03649ce03801eb0fdff1e1a995744602ad018012f038068e1291ce8170b340276f8d040017a0a75430060273018012a180041e0248d1016ca87064038d0c129d44d451b808003f018018c105affe0500f141610e202717ce0f803d20a00a9c260107804020f0000ccc25004243722e40f952e30c00fd00a00238480207844034b03baa180200d103802a30a4011f04005c60a0172c0922d68580164080015c25613bc3602160e4643f1c68ebc1a005a428ea86005d50c000044c22002701600e4864b2df0790a560d451b806b9e601b27ae03804961500d1c7602a7824038604003861d9090808cab6818015a5380ab4050037818015302402430446a3e0ab5ffc0800f204731211b809cc055567c38008d02402a31c006580a0172c06009781b573e08228dc020c41838016c06403ab07803ce0d016140800a6884024d0b8030812002b817c17306400ac04002161a008b0268a37005146e004e3c612,
    0xbf01803860600b940e004700802e32671f185ed9c781002ad02801840a007364100b984f80f080b27ae05de2c81e50ea81e02730280669018011c0100238009123848e1cc0da28dc09006183e003f02801ab19e03c201c078400005f80821c4060020e29fc4043e004e07404ba018023606019f04e01e781406a80dd1ab83e030a41f1a8f834066c0a0017e01002fc00033480a41210d80b96090086430019603431c609809340600a740fab9f04b6f8d058017c190083c1002430f4033e0200cd201019a400025d00aff8f0d807324e00b7030b9e602800cd11dcf7e3185ab00e00e1814054f064848409001bc1ecab682b377e120097401012e80001a609402a6065affe097543010009386803ea02005ca060059c0e00df148011f0596b180e08a9030009782803cf0265e3e160023c4000c504984ef0e00b0a09012703e01a50b4033e018063e06d9c780e008d81403c7158071a19214ac1f239d034029f098021011b17a82e006601403860580bb429002fc3e91a203400ff0a12c7a110196c8e024d014024305aa5c61901f241e01a582803ea0180512360103820019f008021a1d80ab409451b81000e486803cf018053a06cdc3c20029708800bd06009cc090079c1e09550680164018067c0100cf80000f301400ac05800fc0900ebc3193d702800bc0a42d58060083c0e01f500801e90679fd6190172c10004e034011b022ebba21009182001e780a1668058027a299daa830016c06801c301807d40100fa80000b200802e30600e301e004e49fc173068049a020079e0100f3c0001f704821c405a485c199090811abde87482ae02002c80100590018ba78960e9c25ae79809b5ffc11b7c6828028f198049616b9f3c2e00e180b272f0db2ada0900934300057034011b018055211009282e014e816351f06287540e016141000f78a800cc0180386010070c0003ad888032c060025e090142c3e003f068049a018017aa600bb4210b56014054f05c5a5e1924e701e008f82882ae018099e16451b80e008d80802a605818520e5d3a43e4236868015a0a0041e060063c4e0066008011a05803fe390156810009406801e60180236010046c00024d008015e0e0069609013981001c302802e50180198010033000415700b4ecf16001be1e001f8100121828029d020093401,
    0x2473a07c2d580a004b0460145804028b000025a02d1d7838008d8252344078068a3d0046007478489800bf03803dc0200ebd160066024033e04002ce0a2d0a8060096804012d000013c22451b816024d02407180f8071a1a005902600f700401ee000055e05bbebc56415702404ed17ece3c0a00530060085019e3c90b80230025cf30180242aa403ea042a5c61a87930c6022681804ba0396854020172c1600f302403cf04009101a0c71828008c0040118000044c050127c3601728240164040070c0d0086c065a15004b42a000029802004bc1800c487803d817804860ddbc3808004701943aa08105ba159090816018f824013e0ff9fd61a006708600a6004014c00165be12b5ffc1603f403801c3040041e0a00abc0802a3044028f100043602c9cbc38017183800ae07801580d0033066005f8180c29084eeb20501614173b5506402e80fa485c1a8d93008010d804021b00002140500b9438014e82645ad0c3aa180adbc38060334818033e038089a0501234564977878011b0434c0c5a2c704484a4d88491c11b8049215c9eb8190b5602400cc04043880d00abc06025d018006f0800c942201568160196038049a040050a6dd9e7426021488403ea03ede1c02013981600b382482ae0445a5e1a8d93006008e84403cf03e03c205001f816024c878024a0c002901d0089807b7870076f0e000055e020078c37b38f02401e604228dc0a004280801e5158852b080017e05dbe34190b0e8e402e50400a9e0d0113408015780402af0046c9802088985603548a400ee140054c0d00d1c299b8784401c3038044c020071c591b65878031f0400b960a0113c671b26006364c00007da155cf3017239d038017f1c00cce3a9dd640601130040226000097405655b41691a203800bc14007d81a004280601230474f4e0b8084c12009f078010782404270c484840a011340602a5058011b038035e12004bc16026f864029d045affe0a002fc0801f501800cc03ceeb20200e181802d6078066a1780e104a004244601e7818049a0380214020090c18ea8602616ac0400b0a0a00238073bac8067759000089a020033438004e03800ab0c0021e1dc0784060085004010a00004581500d2c1601ce864016704003d20d012e8080226804044d00000fe35002b018009f0a401c41400fd00d,
    0x4bf1e4eeb209859a01e01d786804cd01925561100a184000f3848011b05802140900b7c5e00670740109120023801004700177df80800cc058089a09087101f212103465cd0a00af806004600fa377814049a058038a19dbc38116bff83401640a5df7e01bbefc00026680882ae05809081e8db2c3f5ac58740109018039206089106e18e305401280e0011c0900abc10019f02802ed098099a01013340122a705401e605e03c209710bc7e0126868022612005160691ce82001a684802e505802c82e8d93010017f8a8010611802522148d1020008480803a71e0017e09008981001f502b573e0a0025a060086c0f83bf848031f05dcf9e19004681e01e782805ec01802120100424000083015d50c0600cd209014783e00b202b616111bce1016003b82e02be01731240d8011e39001fc50003f034b2df0980492160047480014f85402e41600974090092c31265f96801e51a0023006002702002f6008029d058021e1e9dd641000e1828018a0a1685406015a08e02a304801070d8023e0e0042810006687746ef0180bd801017b000014581616ac059ea5a590113410009e8a803ab098029806005a42e028c855146e0651c94490133c30b9e6034010602018521100abc0e00968140167058070c0e007a41e008d828057c020054e16002b821a377808078a15804860e0023810006602801080980436068d9300e02c708b671e05801381ec078410024d02801c90268dde01d1bbc0001a3854030d0d8067c0901c2850415702b8f9c2a000de11033a020008c014e1cc0e001580e002fc11a7678b40106018011e210073c2e5a15016424206002122e00ffc7e00f3028057c01d8504168922ca0004f8cad7ff06007d409019a4100172828012d02002b416012704000a601641210e0079e0900cb01f473507401c901ede1c069dd640e0083008020f05802c809012e810018f82a151f39801ba21004280e02be00a06dc0d92ade2993c287193d7034028b018020c010041800010d8164fc9158078829d7cb81e032306801180200af801015f00000e4809d50c058038609031a430005f068012d01c6c980600c204091d2088055a0600432190087050014e82801ee0180392010072400014580804e60600a9e0e559b43177cf8f4014c020051021c07840e00c2054007e060054c0e,
    0x2efbf038093a259dd6416ea86038051f24004360a003b80600b480401690042ade02004281600e4824009c0f803082a010f006012d81804cd03803d402011341602938e695cb140063e0d0079c270ab7806156f0016b18121923856014582573cc078011a3a5d7744600f500401ea00001dc020049c58012586746ef045afde2d018ac09aa9301800ac08008780200238160096824f34f1c008502a9121808007700400ee000025e32c07841600f7024012f07ede1c0a00d2046021e004043c001669005005901802458b800aa140084e1a0059048008e018961d238051022002fc16026786605ee140055e0a00d3426014f85821c408662022200e7436008c02401690c482421d018ac0777df81b3ecf28004b605019a4165a15024034b07c6c980a91218075b0508405ec03802144565730592e5f8b80106040044c0a2cb7c280266818012e0b8031415012e81600a6024057c046ce3c0d24e702691a204402a70b80c560281b70396bff83b27ae079e5184d2cd200801e2844054f084890c020046c18015d0f801c904005041d00a90460315804062b006cf3a150033018010d82401cf0c000fe1a0151827224300644860000238050126818016d864028b044eeb20a0096c0801a385ac04418287541220ab81802738a405250f802140a0073446004e046c2820bddf7e05654383800770a4012d040089a0a2cd2006ba74884015a0b8073035007981802ad03801ee04004321ad54980801c5898039f180099a0500cf81602730380518146ad7e2d00c640802f6018013e100054c32002b477b78702401890f8011c0a0096c0602978c400bd08166900200c7c18ab36864011804603c20a00470080057044010603929362200fa8160157824b42a046bf5a1a00cfc4659a4004b34800002120500f3c16011e078064d140017e0ad54980601a798407e808004b60200590171b26024014c04003cc2a00c6407a37781801c903802102200a7418011302402430780cd20a0133408012d804025b000081e1500b6038cab683892ef0fa28dc0d004700600c2058028b03eaa4c020070c1600e20a4021b04009740a00a142738f1858016d200063202f3fac36009783800ac07805ca1dbbefc07aa9300755260000f92120059c1962f506403a32780b960d0042408018c8040319000023802,
    0x1c601a448e16007a80fa76f80800ab0d803860e9121811a7a706807c90a0025001004a00002c781401c905eaa4c0925fa83e005f835440d0269dbe01d3b7c0079d280802e31e0063209002f03002f602801e70a00ab006010f00e00e3008028b05e624239013949e0334834009f199e74a013ce94000176854007f0d80238090123c7e59550b4b58c098038c0100718000084894012d05801980e0083c1e025d03492ab098070c1100330619fb708801ee05ddf7e0900a9c30016d869440d01802d20638f384003cd016364c061055c0e19830b1a377828058f021c5cc51014642e01960480226060099a092cd201000e487573e80242ade0600ffc4e91518c8011805803cc0e00efc500955077af5c29803d4065cf3020a206808b42a05805ca0e01aa85e063486b077f0a0050c21018ac0e02ac014e34a0d8037c190096c10027607400de09a881a0151034000087908014c0580212090056830ab36868058f018087806004bc2000b308a775906005ca1e0067450019f03573e8018438811394a84e01d5854010a064d9dc2ed549810008302804e51a66efc2600f0c6000b4814021b05803c65900c641002be02805460a00786218db2c4002c780bcfeb0e0053a0e00e68be01f5036155f1a009184100d2c20b9f400802af1580bd809004701000e482805580200b1e010163c0000f5014008e0642d580e247047000b2034079a01ae7d0015cfa000036608b01e10656b161ebbefc10014582a7568118054c112cd200e007701403af0d802ce0e909081f62f5068036d1180c5606016b040021e0176f0e05bc79219013341000968280169024890c06010942e03cd00a76aa0de8dde09002743e00f702805580180338860096c0e007799402af05e5e3e19016141e00c2076156f0200f340101e680001430ca2d2f0e0031e29a44843000e286801ea020030c21dbe34200213056364c0580c1a190042410008c028006f09fe20221d54980e02ac008022605809dc190043c3e5a150280169018017a1100c640e00f6916efaf16007582e015681e024d034043c0200ab0010156000015485403a4258041e0e013981e00a602a156f01803d211004700e031581731240e0020c09001f81e02438a801ea0196690060093c6e00b480804461600af809017b01000f303406691a005c611,
    0x10a27803dc0d8d22c0602d6084f3a503a85040208a903801f6864033e07c897e6a010680987b78070f6f00005d202d54981600e38b805190c0037c1a00c1848a141005428200003d80200c6416003f078058f0400c560a0096408017480402e90046916020078cb600b482573e8044890c0a0149c0600f600401ec000054a250047016008503803cf07a485c1d00b8c271a45806348b0000c143250ab8570ab7824016407802980d010680778b2087671e080023c05bbefc1600f5024065b17804864a1913c08009401b679d0b80a4e0200ebc380116066ff0f3f806b41d0096407a76f819440d03808d46201334160077024079a04004360d8d47c2602938040527000083402b17a836021e02401661445a5e1d00cb02679d281800ff58004861201aa456012d0fa356e140047a2d2448448020d004041a00004b2020041818005f83800cd0f966900a1913c0601438c4020f08008c8220042416018c8f8055804009ce2a0841006012c80402590070fd8050071436033483800cc07e5e3e1a01470680084058058f0380a8c15007241801e30b8049a07804b60a00a2046b9e604573e8038c89e02916b436025d03882ae0780c1a1acc40446cab6844e2e713842080200a2c1948908640169040055e0d91ce8263227804644f000438812017b016031582401e607eaa4c0a004780610820042104001e74a05004b4192243026156f04006320a00f1426d247884040f0b8038c05007b81800ce0b801ea040044c0de1fb00858e0898079a03e6dfe320092836010e064031f07802380a0046c480116885146e080023c0200ab05870e607800ee0400af85d004a00801a5844016c2000a9e12d1bbc16004f864043c045df7e0ad3b7c08008f004011e000054c122d0a818019f03801090f8061a1d009142802c781805580380234120041c572090878029d078099a0ae1fb006b9f4018021a3066e1e15005301801430e482dd0c002140d007180923f4898020c102881a058d8203859a402616ac078089a0d004a006008609a4242080050a150109c3601e7838035b1f805182dd3b7c060923084016903f0fd8020086c1800b2038016707802120a00cfc4832e685a454e0b8051e220041816012d82400ff0c0011c0d3ce9407c3f600787ec000025002015f01610f20a4062b04603c20d,
    0x55805e6f9a590059070a20682a1e4c326bd7e01d7afc000325096448606007d81ed9e743003c50b40125018063e118d22c0e0046817972d15f0fd8091913c10026683644ef19aab3e212cb7c2e7aae80b2f1f0d80af80e084101002938e801e90a0620c21899b0605ac6054016905802500900abc1e003f8a8656e019eaba013d574000092808060d0de9dbe0900a885e00668f402e30a0053a110149c0f6bff84a156f058019e5e8d9301e02c78280346018024a010049400016d08801ea059e74a09008981eb9f402801081261ede06010680e32b700800ac0d8038c09004781002dc9a8008d02285040600f1cee59e301400ee058025a0ebfe3c3e026f876351f0a0cadc01195b80001a3008043c05803dc0e0090c5f27e48b4032c0a003d80600fa820006f05401291e0033a292d1943002f603756cf018068c0100d180002ad048025b06003182e9dd641e03cd028024309803122100590200212014011c2d802300e004281e004f868008d0180c0e261913c0e003f04801e926168540e011341e00f6934027e02002d621084100fab6780b5526062881a09e1fb01000e18f4b3c60200a4e060070c2187b7814031906002980e00af0d002ac02800be126ad9e01d5b3c00004680803c41580c1229004a01000ad1f61668098083406010982e0174814062b05905ba19d3b7c10007706923440a0011a01002340000f6016448605804360e0057c713b058e8027e01804b206004780f1a45816efbf0655c143e3ce941000b4828b3c601baa1811003302006148574f4e0d80b1e090071810005f074018c120081c160126820009784804cd062e7d009019a41f0ab782b0f6f0266e1e1620ab820013f008007f0e3ce1019915383000f50294282020c89e06002bca059e30080487158049219012e81e02be034042401804fc01009f8000037854038f3e6de1c0ec9cbc3e007702801ec021678c012cf1800020d014010906001781955bb030021e02a348b02228dc11e1fb00e006f8d4b3480580f340900b943e01c68770f6f01b8c541600c7c20021200805dc25805b01e51034100145835428201802d426004a00f93d704802dc0e46c980e00a7c3000e786802e901808480101090011226088025b058044c0e003383e009683401ec018074621d5cf82f87b780805ec0600ab009,
    0x25f001055c12008703601f706403ab0c003d40d005b808005f844f55d03dfebe520046c58021202756cf04004b20a0070c08495585b077f0b925d405e1fb016012d838046614001dc0d8393407270601801250380b90020163c185a32864008d04008780d0172c2600af084939c0b805c615004a01787b7824963d0c41bbc1a00c300802e400405c8000063e12d3b7c16a141024057a178c89e0a005b80600c2018656e03c1c9a020133c38017482401c90f842080a0070c07af5f81805460b8050e053ce941600f602412aa0f805562ab5ffc2707268060e4d0046a3e1500718171a45824049f0f905ba1a24ba80802420876f0e08002dc0201e681800b4124027e0400c8e2d00c3006032e0d803a6138038602a5ea07977df838b3c6043eb142dfc4044600b7004016e0049c1805002f05601c6878057c078023c0a00e182800e180401c3006be5c15005a436029382401af0c4890c0d0162008009281b56cf0380618020156018a97187801c907bce101a24ba806023e058022608003080500b6c38020d024042404004921a019ac060186004030c006bd7e05510341722a7064028b079c6941d001f82632b701807991bc8e74158d3a858012c824007e0f801781a009744601e7844040e0b925d402005a419e7f587b0f6f04045481d016200601a301b370f0b80cd6020073c36ab7606542820470fd80a00a1c06497500492ea001eaba05855bc1802131a402e9040025c1a00868080335804066b000044c72007a818322782401ec04002500a006100800e1844027e0380b10020163c161082026348b0469dbe0ad7afc080037858b3c6038050e025cfa01601278a4b42a07807da1a938300602c40040588000054c22010f01801ad078022f141e74a0a004bc2601438040287000cadc0550e8c7602b7924014c078038c0a0086806004681b01e108002362500bfc58028c864052704585041a00610060066044042403c9c18020122098008f02401671feaa4c0dd7afc06024d04400bf080015c1501e681601ac064041a04006320d004940927060064e0c000043402b17a838004e8b8008e14007902d0059c46098305b0f6f03803080200d0c9601a3864025904002380d006b448010d004021a006bd7e0201270799892078042b1c0049a1d3d5740600c20040184006ad9e05,
    0xcc098085a0600424218f9f894026c0e6bf5a1e015183079d2837875d02005c616017200e01758080424058043409006a05e00e3034027c01e5f3c06006104180f0848644f060030809490b83e01df8a8016712005d60100bac0002960142104066bd7e0924ba810063487401e6098067e26839340e01a28170f6f058035e19019ac11ab6782802e5098029811017b020013e009428205807fe2900d683f22a706b875d01804be0604d1840033484802e9058055219007b070004682805ee01804f801009f000015101401ec059eaba090162010024512ad7ff0a00436110070c0e0216816348b058075e1e00a1c10a20683574e9126be5c16011f02fc3ae80802a70d8024a09007905eaac78f4052c0200f7231d1bbc2002f700803cc2d803d40e0096c1e01d206803450270eba01e1d7400023501403ed0d802c819cdc3c30014f86802440200bdc01017b80018830880527058cadc099383010013f02a16ac09c8e7416030a42ebb658d4b2d92e008780ed54981e59e302802a20241c9a060181c4e012f814041a058068c09008681002c7834052c018078a1624ba80f60220cb87ec06169ca290061010b9f40340345018055e11019ac0e019f048025905eae7c19d7afc1163ff928024401802dc06004182002928880128060091a2e0027c700212028046a020038606015f020029600b4edf063a9d84ebbefc1e01b70e802a2018044c11016200e01a2809e3c90e6ad9e09005385e01a3868042d0180a5801014b0000122008644f05805b83e3d5741187b7828025f020068a0100d140000b20482104058011a0900bb430a14102b2f9e01804880100910000151008042c1e4890c0e00494100174828046a01c6b906601f242e0216808060d0e0015e2e0023c3e00f6028012f0a005440100a880000e184804ee0e6cf3a19004241f1a45828032a118085a01010b40197cf008010d3d803864e195b811168f8f4025f0180cd606008680e0235008011e05818523e00bb45e0193074028611e5f3c01cbe7800497788a91210d804fc0900d18110a730a8034b0a008d401011a800008d849440d061678c09d5afc5e029382a0e4d0200b10062d0a820012f80924cc15d1e1229017b01e021286800cf1a0050e0600538c0024d048011f15966900e08a107e020d02805c801804be01,
    0x20b24003860a0113427b7c685a351f0b805442500a7c37cbde0a4026e14003d80d01268280266844032c0b8025a12008681600e2878058f07c69160d00c98070aaf8d8030d1044f54020061016012f82573e807806180a006b80987f7018027c03803d625d7afc179b8786543aa0c46adc2a001bc0913d500627aa0000d982501464374a94078052c043c7921d002a8080084844062b080064c02008b039c3f603803450400a4e0d3891409a3af086448608168541200d60360123064024404125d40a0157006019300403260010242053d5741602e4024079a0780cd60a006b806012185805ee03802981200d1c37a76f83802a20400c1a1d001bc06017581923440bc2f5452004941600e18f8042d04004b20d002a80602f604403c50b80ab8022cf18190726824006f0c00b100a389140600560580164300035c02019345600e303b2f9e040050e0a00da84602ae004055c00000de02195b81671738a4046a040074a5a85ab02800d700401ae00001540200cbc5600b7024054a1c0c89e0d20484080037804006f001c48a0200d181600e1824852b0c042080d0059c28005500400aa000029022001f8580213878025f0449c180a016b0467122804e245002868832006a89801c607807c90c00ccc2ad9c7829c3ae818034503805d605c3dbc180186026156f07804340ac3fb80802f7018024403d8c0c5250a0818a20683801ea07803080a204840713360c400ae0b8055e12d5b3c16596f864b1c1146bd7e0a010f86602a785802a203b2ada15007b01801178a405c804004984a00fa8260153058042d03804f80500234164975024043c07807dc1a00f3c2600830440ce80b902420200d3898033582401c6178099e1dc3fb80602be0472f9e03807b032019b03601d58660e4d041eaba0a00bac0840908048121000051025837783602c7838034d0c168ca1a011904800e4846efbf0870eba050149c1802c402647e9140024a0a0070c260296018020f1be1fdc020037c760143824016e0470fd80d002b06601a2818025f03ceeb212009f8164b1e86401c30434c162d009f00987f70070fee0000214122cf181600b40f8939c0c0cadc0a00bac06009684611c1238089a120096418016e078062b07e9dbe0d0046c260151018846d1000e1622005a4392706024030c040068c0a,
    0x46a05e1fdc09002a81002f702803db01809d82189ea80fc7a6814018a0d9678c0e38914107aae834028b09801dc112519c815ac588a453e1d804b22e084101ebb260b4010f118087811510342032a6008025f05800de1948d1030009283400af025affe1600c980e01ed80892ea06003881e00f1430017686803ae020ca980119530000083814066b06008480eb7f7c5197c70b5266601807b60100f6c00018f85404250e005d609001fc3e32b703400bf0a00c9246002b02e00b389401840e10a5619004781e02438b78f4d02000fc2154b8c408b0501405c805e1ede0e0027030029602800af0180cb631015700e9333008028706285040e204841001a282803ae0180ab416006b80e014e85406ac25804f809008643e0122028014c09a4ccc01499980002858960e4d05803d80e002bc5e00770740107024890c11002a80e005780a0dde0e469160e00b703e015102b8f4d018030821389140e01d700a4e0c06003902ec3fb8100216828021b098015e01002bc0001a6014016e05f0eba09e1fb01e01d58680469018075c0100eb800014789401c30580bdc0908a903f97cf0280718121668ea10153c2fc7a680801840600a4e0e004a01e0235028010701ae7981600a982e016f8cb5ebf060069a19d3b7c1e0084068010d2271e9a01e3d34000234808030c05808340ebd7a4b04b1e868033e0a00ab806015602113d501402e955e0efe1900bac10012f829160a01808d201011a400008380800ff0e004b20e007181e01170a8034c02000de06204840e00b60d4f55d0612738192d63030013f03402af098020e010041c00019301492ea05805181e24aac3059e303403cf0a1c48a06005a4208b05008066b0580a5809009f01002128aa364c098069616002f42e008488800bc0e0068a099daa83e02e402801df01a2c14014582800ea8605431c60d8048809007145e0213068034c01eaa4c11007a8200083048058805805c6ae009089e021203401c30a006321101fa02e02ae0140287058054409e1d74110726828044b198031826003b82000ef8080346060085a09017b81001548680326020023811010f02001a600956ec0dd8bd41e85c2c9f87b7836775909803be010077c00005501403ed0e65f3c0981b307000b702a27aa01806980100d300071228164e0c05808d409,
    0x52708002d212c3fb816004e06756cf0780ab80a0879006015f00402be000061a352d1943800ef8240c690f8035c0a00a2c28007f94403db03c2ade12004f09601a60278f4d04000de0a0023c08018f85803af100048e0200eac372706039566d0f801540a00d0c06003f818025908043c802002f45600478e40469041c48a0abbefc260123804024700001dc12014b018010d03803c817801fe1d004a40610f200421e400002b80500bac1600c20380107043ce101d0133426014e8592666038068602009101913d502401e71c002dc0d0023c06a206844644f08009d60500790380674064027e07803860d2d0a82801a1804034300002520200a881800f60e5160a0460efe1a004e44600f291800af038078625009f016019302402a60c005062de5cf40800948040129000011e0201998567aae838011a0c006180d0047c6801ed81973cc0b800fe05cbe781800b60b8075b14102420a00570080047804008f0000bb835011a81800928380424078054e1d0086c2802c78478f4d03caa5c05e1d7416495586401df0400a8c1a013ac08b9f4044012f0bc890c12017b81602ae024034c04125d40de5cf4060137918046903eaf78850097c1800d70270f6f07e1fdc0a8db2c48933301923a4138067c1500aa4360037825428207809d23a00570060047898010703e02c24500e9038005502402e907d85041d001fc080107858034b0bf2e7a0200a7c38712282401ec0780b100d013ac06005781802a21b807b6052cd1c56006f06627aa040050e0d00a1007cb9e807973d00002b802017201801578b802e30c0023a1a00abc28ea8605b27ae0b802c8150059037978f878024a0f805d60a005204600ae004015c00009d602014b017ab67838032604001fe3a001fc07c7a681b4edf08005080200d14160306878052707c9c180d0089828027580404eb0024ccc050091016004683a351f0c66e1e1a954b8060142004028400004b61200a1876023e064041a07804f80a00f6c080144098034c03800fe0200a88164090824024814003080d00418260083818011b138015e05010b41601770a4055c046bd7e0d015f026003f804007f004aa5c0293c287600ad8b801ae04165d23d9dd64290ab78440646100063212cbe78160614864006f0470eba0a19530072a97006552e000093415,
    0xad02003d811195b82000cf00800aa06000fe09001f83000f48f4b1e10180230060091c0fa76f84801df0580a9e19d4414500057828018f020033c0100678000093808034c05caa5c0924ba81e01d7028011c0a0033e06009284002ad81405460d808d40e019ac1e013e036156f098024e010049c0058f080802a90e0021229cbc7c3e495586800ad0180a4e1100d0c0e01d6108b4e51580eb03ee5cf411c7a682a128302163c2012c78401c0e101407994e004be0e016201e01278e8018f018057c06004a40e006e81627aa058ca980900570100234828043c0980c8e41d9c782e005680865cd0e007b609004bc3002f7036b58b11804b2110023c0e008c0148121060017a19013ac100083828055b020015a01002b40000c780803260580c0e2900a1010006f06a1283018048e0600e304000cf817174f1580b900e938301e00a50e8014e018031e010063c00010d854048a2580fd01900d2c308b0502b81c2020c89e11010a44ed2478970fee0624ccc09001fc10d34d0a800dd0204208110083c2f094180b370f0dc1c9a0e006101e00660a8055b018068606009f82000a7008055c05d22421e954b81000f7934011802425060184a0c00003f08801ae058015e090092c3e02960364486098029c01005380002c7848006f058075c09007103e00ef82b81c2018079e16001fc4002ad80800aa05803860e004185001a602800dd018011e06005700e0123814e24505804381e3d5741e020e934034c4180ab6010156c0010f201403a815f1e9a09195301001510340118018051436013ac0fc0e1008f3cd15806180e00f6c10021683402be02003861600a100e006e80b679d0e008d209d3d383e0122868019f01f038401e07080001a1814027c06003cc2e0070c9f13d5029559f12001ba010037400008c00802ed0d8020e09195b81e0235034b34809a485c21001fc0e009481402ab16125d40e0053450005e0b40247020023001004600000cf80a5cee2d80cd60e4999810019302802be01f2e7a06954b80e0047814812105a2c140900e1830012f834025b098033e010067c013bac85405ee060020e2e0090c304295868057c0a002b806909082e008505403ee0e00b100e002bc1002378b403430245a5e21b5ffc2e015f008b2df0d8050e0e00eb81003e4868024701809d606,
    0x1670c0017a1ae1fb0267aae844012703e1ede12001fc1600978661283040011e0a5171806010c884016e08008fc02cdc3c3841ef8a4014e04003d21a004a026029f818b1e10380af405954b816b9878e401061c00fd01a553a806023f004047e00003d81200a1438015f024052c078064c0d855bc285a15058012913a8b8c02011a41801a5864055b04003141d3ce9426cb75018030c080099a15011f037a7e68a40244078021e3a0071826a2e300545c6002a9d4020041c18021287800ac1c66edc3d003b82801a304406cc13c5a5e221953016012382781c20446a3e1a0153406aa7500554ea0000a4e1200f6c1610f202400dd0472e7a0a015e808010d85892ea08002121545828180175838039d1c0035c0dd9c38660093818066b0800a7e05008bc5600b20a4011804002b80ac1aa00800f20c4052a2800a9a02009143601a1824046a07801540d00ea46858f081a128303804b2122cd1c59b7c6864019f04009d60a5cd380602a6804054d0032dd4054999816009482401690f805080a015e806004684402870800bd8150077c193b4d0e4025f07807dc1d004e449b787059566d100020e2200d3018004782523a41448e741ac1aa0060056818055b03ae69c02002bc16008f86402be04000fe0a014fc08015785801c30b80af40200eb817c3ae8380348140078a1a00a1c68b9a7005734e000024e0500f187602f7038054a0fcaa5c0a0163c2602bd004057a0060d500201f243601c306405c8078081e1d65ba808013f04400dd03963c205e3d34160121864024704102420d005b449835400706a8000061a220079c36f38407821e404001381a014fc0709418180118038023c12011a416012487a0e4d07ccaba2a006780800a7018049a0b8011e2200c9819cb9e826d7ff0c0ca980a005b486032d118019f038015a050041c16005e078034304007b60a65ba806021204404851b80a7e02258f43800ae024016e07800fe7d0083c8602ad818f55d080031e0500ffc5602960380129040015c1a2c78408029f804053f0000af81545828160275824021a1f80d303a006780787b784402be03b2dd40201570180142024008f040638c1d0156027c0e1018031f0bf0fd812006b81800b6178030c07a4ccc0a0049c06cb7500596ea004250605001bc18015103804e60c005d60d,
    0x19f05a2c140e389141e00c7828032f0200118060073c411aee80b5f2e0d8067e2921134b032a603407ba018050c36e1d74205a1310b377e15b2dd409c7cfc5001ed83401a801c6bba018d774010ab7854039c2dbaa18195cd3811b7c686942820980e34060191c607aae84802be058081e1e015e811094182805e6019020446553a80e03dd00a473a0d8033c09009243e00a7028032f018078e31003bcce00d400b973d06006980ec1aa01003038a8008d0200f740101ee800021e05403c50d8024e0900f3c3093330340127118035001006a00002f30080247058073039204841e02ad829950e11c8b5a215d73480019780821e405963c209006ac7000550b73eef1a00bcc0101798011b0408804eb06003ce39004b83e00578340527098065e0100cbc0001a304802840644f540e0070c31c0e1028008d0180bd81600d1420038d01403430580b9619014fc10006e828016b0228b8c06009102001738d403a8160015a0900fb43e02ac169440d0a00494210142c4fa7678c80129058064c0ea557050008c0292649022a9d4065cd380e0046808034d0e0031e0965ba81000e20a8008c0200cd611015e80fab67848008f05daffe19003303000cf82804ec118011a01002340122c6257077f0e2add81e012683003358e8016b018045a26c1aa00e023f01402ba3580b0a1900678100083834071a0200b1011011a820005f0880ce80dc250609005189e00d787526490180a9a06013b84058b09164ccf258029c090049c10015f028008c018084e219dd642e00b5808654c06000de0e00b94308b0503421241980718210097c20027510803db06001540e2c78410028c0b4010769802d601005ac00932480800ff1d80ab60900c7c3002a7868071a01c9c1811014fc0e004600b973d05800fc1900bfc5e0123828047e0224c9201499240059e304892ab0df07489e004f07010f2028079a0a0011801002300001218c8015c05f038409002b41000ef834012811803081165ba80e038d009266606001ba09017b81e01a603545c60260d5006007bc6002a681404eb058068e1e0063c1001a182801841180e340101c68000212048028405802300985ab03002ed8f4047e018054c36006780faa9305400af0632ada190196090009482b37ed220025a16019a42e018c85403ae060033e09,
    0x2e8138078e020090c36038d0240166140069a1d8b6380600e200401c400002500284a0c180142038008d0400a9a0ad7afc2601e380403c70069dbe1565ba8160213078029f0f843c80d205840600940040128000015802002b03600e18640469079668e2d50a0828021e05801a803c5b1c0201474b6003f83b6f0e0c127381d00ba428005600400ac000038c1500678160154878010707806860d3d5742716c70062d8e00102c202033a038023f02402af0c2e69c0a8d22c29c3ae844032f03c1c9a120049c16008d864016b0400af40a005f00840b080481610042d3835e0708180066065160a0780b0a1a00b7c691aee8180c4818489fe052c78416a2e302526490460d500a490b8464a751469121100029405010a4b64157064008c041c3cc4a195b82600b589822e41b80386120046018aa7502401e317806bc2a004a886031585b46ef0ba881a150153c3601ed83a155f1c00ab41a005f00603dd018008d0380ad605002b4160172864071a04009cc1a00ab46600d4018021c1072f9805004683648908a4034c07800fc1a0096428497789881210804548220063c16018f864010a0c00a7e0a913fc0802f3018009f10002f802afffcb602a6824044d0c1e5c84d00528080197818036f13c6bba0500af8189333038008f1472e7a0dd5b3c2600be004017c00125d4120037838004f0a4018417b2dd40a1913c2800c3084016b0380cd61284a0c16014e864047e04002b80d015ac080151044057c0b8027e350053816005783b01e10c32ada1a913fc06021684526490380f74050091c18b9a702401840f8033c0a005280659d38d8008c038035005087901802bd02545c604005080d0041c46004681bf101138050e120156c1600b386402de140024e0a8d774080235044028b0bc89fe0200b8c37835402554ea040027c3d015ac064090a44071a03802940200d0c19b38f064066c0f963c20ae5f3007227f80644ff00009d655e070816023483804ba0c006961a2cf182600a5004014a0049c181200374160244138055c07caa5c0d01ee808018c85804651b80ad6028d47c36008383801ae07805da1d8d7740600b5818027c0872f9802004601600551a4054d040015a0a0049ca602b5804056b0000308120091438029f82400aa07801582a0179809cbe600797cc000011a05,
    0x21a0a62ebe06001fc4fb183008071a05c6c9819017b0300093834025f099e74a16002b00e01cd008055a0d80ad609a59287079528f615ce01ec60c01d8c1800017584804e60df2f9809005f01058f0834024b02007340100e68000174855734e060033e0e00c20500172868006f01802f831205840e00f6054057a060050a1ee5cf41e0046828008f12002d22100eb8210ae7008010f1dc6bba09d1bbc30018f869544802004d821019b0403276814047e05ceeb219005701e0056834024319c2b9c018573800003780800bd0e0057c0e004309011420a8024b018078e06e3d34218baf81573cc0d8089a19013ac1e00c78360e4d09800de01001bc00029385545c60580f740900a101e014e868015c21800de11011a421c3ae84807e80e0035009913fc1000b5829544801801580620b7440012580954ea058048e0e00528110b56068010e0245b1c060041c200172894053f0600bcc09001fc1e932482864ed0200496010092c00012c8540466160065e09015f030004602804df11902c206005f00eaa2400b97bc160017e19015ac11b0b08ab175f0200b1e16458282000e201596ea06006860ee5f3011b38f068030c09aa89001551200001e3814054d0580cd21900a3c50038d028010e0192d58310092440009401400cf3e002520e00a2c30003787464ed0180e1626008b44e1082054019e0600974198d7741000a68a801c91258202360096c2e00560175f2e0e0011a09195301fc0e1037175f0190242110077c20008700801270646eb43900f6c1e006e834066b0980f341600d30203276809734e05802526900d74b0010786801c4020021c01004380040b0814057a05807561e01ee810023f02803c7020c9da01193b4018baf80b6f8d0d809d83e006a01003e4874012802002f80654f0cce021684b06a80580318292d0a83000cf834028709e2ebe01c5d7c0000f20c803c50e002d6090179810a2e302800ac020033a51015ac0f97cf04800ad060067c1900cbc1001278b401c401e5e3e21e5f300e0235048011f0da4c9209915383eaa7502803c701ddf5e31b0a08400066894018f060011809002bc1e015f034012801802d21600c98200213888009c0e002b80e00eb81e029397402851a005d6118d7740e00e2008053f058079e1955bb03e8a3706800ac01c2ade16,
    0x2128307808fc0d015980632a6044310613aecb80285ab03600948a554480446a3e1d0097c2800b5004016a000078802015ac16003787a44860c0011c1a0057408bb2e005765c000054602e5f3016029f83803a33c28b8c0dbdebc0601e200403c40000acc02014987600e2024055b07806342d00bac26015180402a3001eaba15d9c783601e382403ab0faa9d40d012300802b3004056600003c6258d77416009402401e914002f80a01720289333046278a205ef5e02004305922ec0b8010e0400cd21a0057407614108431c6105bfde05005ac18005602464ed042ebba2a009f0277bd7806f7af0000b745500a0c7716c7024963d0f809741a004180801cd018024b038cadc1501ee8160145867175f0400a9a0d012300601d7044058f0b802ba02006a01640b0824057f1c0078a1d8d830c60116087973d080027805e7eb0560096864019f07806dc3de1d742600ae804015d000035c12017981658f0838025b0c006982dcde38090ae7018015c08009180200cbc16013f97802441c489fe0a00418063227858029f1000154120047c3800478a574e627802940a006ac060246004048c001c48a12014b496008c06402be0780af40d00c302800b20c40284086c60c057db2058005683801c4040067c1a008644600838440218138020c0200e183983bf87803c70400ad60acde3806aa06144010e0380356020090c3800c783801280472f980ab7fbc0600830040106000078e32002341649ce078024707807d41a24ba82800d580401ab000099e220027c7600be02400ac040079e1a014b026009c89b175f03e6f1c02002b038010d8662d8e0446bba0a00d1426aa240180347105bfde025171819094183804cd0c019d01d004f0079bc7007378e00000de05859a03800a703881610400a7e0d00e68096ff7806dfef00004fc15553a81998808a522470f803861a00a882600ef844016f181678c15005ac170a730b801290780f740a010b42601a6044654c080027802b5ffc3602ad83801090c003500a00fb049c3f605803db0800496054992417b787064008f0796b181dd8c1806009e004013c00005b6220023017227f827573e0f80bcc0a00e6806327681803c7038084815015341800a5024049c140065e0a001bc09a76f858012803aa890050153c38006e838046414009341a,
    0x1565d1d802780901230100145868058a020048e1100a8c0e0083895d50c0e001180e00a8c90012582804e8019249a012493400010e08822841596690195cd381e0096868e1ef01e8ebc260063c2127e48c8017c0610382d9015e81e03dd0340186118024a16010682e009601401c40580e340e0041810aa2402802de018068611bdebc0e027400803c705ec60c09006ac1002148a8058a01808ca41009642e70f78080128058073409002a89002f303401e419809d001013a0000186895146e0e019d01e005b0700197834011c421c3de01387bc00016f00800ac05eaa4c19cde38100083968032609aecb806005740e02c500a2d8e058063219b7fbc1000a6068024d12005bc0100b7800933304803cf0dc2b9c0901e6830008702b4fdd0180b1401016280000b70548161058023819014fc1e3276828028c1180acc06012300e00e1854014a06000de09004743e010d86b875d0a003082101bac60005784a42420e28b8c0e004f0118baf828055c09ead9e16e070821a7ee80801c30d8051e2965ba81e035613402ce025ef5e0600374200186054056b062a9d40e010383e005f0a8012c01e9fba01d3f740000b501797cc060049609cdc3c3e02a787400aa09f2e7a11006ac0ebb2e014009c158015c2e006781e0153074e24509c1bbc21d9e744001e2014011b0d8024e8ed8c1811b78706ac5ea11802ba060067c20009600a35dd062a8900900e681000b583402ce018068e41cde380e02b3014049a0d80a9a0e855bc3000e202a42a2320025801004b0000083848017c05802b83e2c7841e01e3828052c0a0091806017188e0246114007e0e67edc29013fcf00094028016a021678c1600af820016700807ba060024e3985738100113069765c02008963648a8c6e8b0504801a80600bd819010f030005602803c4020059c0100b3800024f89402a5158021c09001bc1116c702802a3020020c06d3b7c2e027609405e6060c9da0900bb43e00f487405660200356060091c2000ae814032f06003c63e0063c1e40b0828016a01804922108790212706055956d0e62ebe0900274b13bac869765c018087e51007182e00ef84a44ff05e8dde190092c10008506803c401e6f1c06d8c180e0246014014a058027e4e00ba050022686802a301dbfde0600e680e00b5008075b158048a1e,
    0x24610008ca05004f01602a787b4fdd04002ba0a002f80801d480403a90000218455512019227f83800de0f801580d00a306658f0844656e0b80c8e325d7745600a503801e73445b1c0db9f3c48794614404e803bc91a0248e905600f48a4644f0c009180a204880801f7084e1ef038048e12244845600b502421040c102c20d0181c08f246805e48d00043c812d8c1816bb2e024012c040099a1a002f8070fe501802de03802fe0500e681601e2024016b07809cc1d01194085a32884058a03804f81500438180151824047c0f8020c0a00b9066492681ae6e8138068612193b41802b3025264907803560a204880600e1859734e080017c0200abc371aee83802ce04002121a0181c0600b78c4057a080025212857381600b4864016b140011e2a0109c48005f00400be0070eba158d930377bd78240c290fe6f1c0a011940709418474fdd039024402001bc170ab7864071a07dbfde0a005fc080274018b2df1000c0e0200c7c3803dd03802450fb2ada1d0157028409100481220043f94050046c5600d403892ef14002f80d002bc260303804060700008ca029da687600ae824006f0f8025e1d016b808016f01804e7181249a050092c1602f303b87ec0c002780a002a8280232804046500002b42200710180197838016a0459ffe3a005fc0618e3084053f08002f83200f1c180246025765c04282024ae3d3427c0e1044052f1ba485c255512017f8808a403c40468dde1a0071866006e84401081072e7a12d441457af9707802a304662022a016b806014385802ce03802fe02002b01802128b80566046c60c0aa54b0c7a7ee81804240b9c3de058b63818008302401c60c007340a249340800bf804017f000021865c07843600d582554ea07802940d0092c4600cf844019e0800b5c0220584180315866f7af04042083d0071047270605b0f6f0b80b14050043817224306400cf1c009305a87f280602d700405ae00003de32193b4179bc702403a31442b9c0ad7eb448009601802e90be5f3c15019a4376ff782405ac1472f980d2493406015f044b1e108000fe12c5d7c1602320a4015d04000de0a387bc09af5f858016a03c3f9402012e83600b5839440d0c003921ac3fb8280096159765c03e9fba050033458004e078007f1446bba0d00b78090fe50061fca001249a02,
    0x12719805d616017982002ec808048c0662ebe0e2ce9c7000b486801af01ea2c606792340f0766016955c158023c19011941000b38a805ea0180bb2010176400014f888020f1dc3f9409d5b3c310ab786801ed018020e26005b82e009384805ec0d806961e0093c5fa7ee82806670200614060070c2e00d7808016a059249a0900234310b56076912111801dc3600910c002f5009765c05f3f383e004a87000378340247098035e01006bc0000f680803c405e4f5c1e91ce83e021e068e55e0180bd401017a800019305402a305803880e005fc10ba748aa0ecc02003da01007b40001ac0880566058078e0e00f143e009602806670180a9a110042c4fa8b1816dfef06009d009913fc1e01258340343098055221204880e72af00b01e10e1c3de09016b81001d30b4009f11bc91a060181c0e00c784af7af05801580e2cf1830cb258b4045f021cabc013957800033380800bf0e005bc09002703e016702a0ecc01803c631011940e00d7054013c0600b1409015ac1e018e128008f0980cce010199c00003785406690e102c20ee5f301e031586800af0a00af411499242001d4814015d058023e1e87f2811224306b5163022448e2100230210766008057c0d804883901da05e006f8e8045f018017c060151840012391402a51649e143e2493410ea86074066c21c1d980183b30000177954048c05e9fba09c3dbc300087034030a020048816005fc0ef246814039a06004861e50a083032768340165321024406938302e022f808028b0d801545e00ba43000b502b51630180c0e06ad62c4e00c208af77f262881a1901ee81ebb2e028024e01808be010117c01c0e1048010605801581e013a01001e202801070a008ca06006102e006e84801ab058025809387bc100151828030a01e5f3c16d7afc2fa8b1808033e0e002f80e017981e02b302802ba21808d416011f8200127008006f06001ba3900b781163ff935e48d026a2c601d458c0106ef08b378e05843881e0162810012d86803a9018049c010093800018500adfef058059c096cf28717bd782801c512004be165171820409101403cf0e2e7d019010683000e2034046419806140100c28000303814024b06007b27e5567c5001e3834007f09f05cc26553a82001d480801652d807fe2e00964300094035e48d018024e11,
    0x1544807807880d002bc06032e81806a7480038a25d3f74180185024030c0c005460d2d4b40913d50580ce81000692020073c78ea8607802430f902440a00af82800ad01801af038274c0287f2816013f0660ecc0400c0e0a3d1900601a48040349000015e02018ac3601d4824013a1c1e74a1abbe7c8609d300413a600499de052493416428d8f892ea0c008ca0ae9eb006005780400af0028b8c12004b01800c48a4010e07c8c183d2d4b4060197844b58c101e8c802ebe305600de964045f045bfbe2d2c784279b8788492ab102a9d41200a2c38f24682736ff1c001582d001f8067a32004f4640074f58020037457b18303b175f07802ba0d009600802ae05801841396a5a02013a01601cd03802870c0067c1d00d0c29d3d6007a7ac00002b405387bc1787b7867516304002fe0a933bc085a96804b52d00000fc0200eb478a141064024e04009180d004a42800d7818052c0b8084e0500b7816017486584ef14007d41d0061806003f004007e000015e150162816005f024030a0400b5c0a009600600f681a0ecc038075c152d0a8391a4586402a60f802c81d01974080244098010730168ca220096c36003783801c4078020c0d933bc06003f0c644ff080030c020053038409102403a904003560d00568080176884014a08004b002005a818030382401280780b1e1a002700600c300401860000af412d3f74160293864007f2443f940a0109c08012c004025800499de0200f1018023282400ac07e6f1c0d01974060333818056b080035e0500a8c18020d065e48d041249a0a0156c2726778064cef00001380201598180273078f55d0c002361d005680601a189b516303803da05006b456aa24038816107801981d0176408004e004009c0000cba02004b01601d18a401250c00f341a0109c07076601a35dd0822c1415bdebc1802d60a407e80f802780d0037426032e804065d00002b402013343600bf82402e30f809d00a013ac29169789a4121139cabc0500b8c96322786400be041c3de0a006bc0800ad004015a000084e0200b3816108206522a31c00ab01a0176406022f81803a90380cce05005741802d702403460c005bc0a007b408021380404270032dd4120042436327683881220400b140a001fc28023f044067c18006981500898380097878060704007340d,
    0x607060059c0e00f709072af02801080180a3a010147400015f054030a058084e0901ea85f87b7868022c1245b1c11002bc0f1aee8480465060050e19d1d78500333828012702007b616002f44000b2014025b0e74f183e0061810027403401eb018067a060092c20008400803a905803d829009601070f783717de020048a213d1900e012385400bc1e00bb209001f83f1a45868024c020021001004200003dd04b55260e49c1819933bc11076602801c302000de21e9eb00e00f5808058f0d801981ecde381e02c5034012701a4ccc162d4b40e0084089e48d05802d40e0027010d2478a803a411803d601007ac000245014011c0e0035e09002b11e029386b17de018069206001f80e019784800ac1d80bd4090197410022f828024c018274c068d47c40009380805ae06003da09010b430020d06801c3018015e0600cb040019e8173f6e1580acc0e0056811a7ee834028c1a0024e010049c018bef008079a0d804de49cbe7830012c868018f0a002f811193b420012600800be059eaba190109c11a8b1828016401e2fbc01c5f780000e180800ab2d9cabc098d8f0700127028048a0200498010093000004684a1fca060024a19002345e0113074009f1200386010070c0000d788881220580cce09d8c181e018502a12830a16a5a06933bc0e00b20080607058053a1e01764101082068033d020020e1691ce84009d3014016615802ba0e01af07e0153129734e09802c80100590000057814046505c2d581ec9eb83e01d4828048a018069a21c3fb82fcb9e85401690dc1d980900d305e0167034055b0a489fe11019740e00b584805ec0e009180e006bc10008507706a809802941100710207a3201404e806004b86e017a810008f068033d018023e31005680e0245008e1ef066ce3c1e007b410f2468280349020030c06004a021d3d601406cc15808be09839343162dd17413a602009140101228005a96814017f058020c0e844851e004707400af0272f9811002b020019e808058a06003560e008b4bf80f087401180a499de068b63820003f0149121160011a19395781000b20f4053f098067a0100cf400003f85405ae05ea2c6090070c3000b50340349018013806017640e49a691402e5260049c090199c10005f02813a6018075866009f02f2a9705606cc1e5bfde0e,
    0x10a1800bb4020106836019e824024c046bd7e1a017a406028c0c727ae100078e120109c1602d703801c304000fc0a010944802ed00405da000029e0200964360151064e2450c002121debe70071385818015d0843abe0583b30180216864007e14002d62a8d7742600a7804014f0000bd202015603973740a40164041eaba1a0126006003784401eb03c5b1c12017641797cf064846d140067e2d00abc6602f480405e90075f38021913c3601a4827671e0f8030c0a019b048028e81803ae0b902c2120117c1809d302401e314004b00a69aa807d7ce007af9c000093002005a438005782402ce0780c8e5d015a00801258440127038037c25006bc16012f864058724499de0a8757c08024c0040498000015a15017a8160047078048a04102440d0179826004e14717de03b4d5402007b4167a32024020e1c001380a00cbc260084018024c038031e15009381802178b8020f0fe8dde1dd9e7446d355005a6aa000050665003b839d3d6024033d0400cba0a015a00610f20c7378e080031c0500c28185a968270fee0c00afe3a8757c0600f581adfef0800a3a0539578160334879d50c0f802b40a003fc480333904016403c2506150037c76003f024016a07ead9e1a79c20485ac6085160a0b80ad0020199c1602c5039765c078084e0a89c2c080087044079a2043abe020119056009c8a403c4078011a1a002bc6802b40040568000048c22e1fb03600b50b8034904002fe0d71098070eaf8061d5f000021005e04909800b706413a60400af81d00638098bef01821c41038c542283b301600c302400af0400bb20a01474080126018048a0380af435d3b7c36012c024e1cc1400b5c0d89c2c0600e1818034c0bb884c02912183801370baf7af07800fe2a005ac26006f087630608001ba153ce94372677824f46404004fc1a0103c46e213005c42600489fe120117c16019f07a4121140035e0a006380600b2018054f1044e1602002b096004e027a7ac0400bd40a0147406019e11802a6100024e05002f8180096038b52d04003da0a001fcc91385806270b000033e15004f076032e827875d0c0074a3a014fc2801e384615ce080031c02d458c160335864007e041249a0d007ac08009404406063380a3a02009381600ad024048c07802301dab8288600c7004018e000038605,
    0x56b0a76f1801ede3000010f014033d05d820239011941e0093828015b0200acc110162821b18304804851dea2c60e00fb0513ab40b4045d018084856017a40e01cd049a48f158031c090041c518bef02802a201963c216004a42e023f05401860600a3a09015a0100126028012809def5e11ebe700e00e6814025806006140e8757c1000e1828016f1980a9e210023c2e022e80b56cf0d8021629011a430013f0f4015b018054c21012600e0151008034905e1fdc19005fc1e00878a8021e02008ba010117400023e08813a605807520e0041c3000b202802dc01805440100a8800003784800af05802100900c345072af0348161098031e1669aa80e00ad80b4edf0e64e5e29710981001830b4017c1a0029e0600ebc4e02ec8c8065d060025a1e4582830033383401cd02002b6010056c00016e008f46405803d60900f3c3e00e1868021e0180bd2069daa84e0125848015a06005d61989c2c10004e0a8010719805b80100b700002a6857a7ac05f6ed83e00a1c70024502803a41275f38062d394614890894b52d05802301e87f281f07660340108118020c11015a00e010f00a155f1d8024e09006381003848f401cd0180930068757c0e02ed014007e05804f8190147410019e829452a018043c010087800017190802e815e2fbc09002747001a20a8008d0a003863100a102e00a781405d90600498090049c50022f834017c09b4d540600934c000e6809440d0e00386090046c3e033586881032a5bfde11c5d3c60a29500800cc1d902440e003303e03340e80358120039a010073400008704801860580c0e0e004201032de8f401ab1a28a5401514a801d7ce014025805802c809387bc1e01a482805da020023016005a82000f388805ea06008ca0e01c1cbe09d3028016b0a002781189c2c0e024c0164cef05dcf1e5e007ac100057828014f0200ad00600f10200077096348b0dd8ffe4e016281e018503526490a43abe0600a8c20010e8c8009c05ede1c1e0127c5120e10f405e90216a3a36006380ed35501401273d8019a2900c7c3e7a3202805da019020246014740fb0e0914065d0580914090049c1001d4837af9c026c60c1100f6c2e01a688805270d802fe0e0157031d3d6028014f018073411bdebc20cb75054015a058068a19c5f78105a968280498023884c06,
    0x14c0f806920d00aa448023f058011b10005cc050093018032e83801c417b4d540a012fc86b9e608400be0863e9e050070c1801738e4021e040015e0d00a1408027404400ad0b8078812006381600ad038021b0f805d61a018240670f7844045d03c2fd4050147416012d87943441c002122a7972806009788402a20380acc12005901802ed0240646141e8c80d00d344600958180607080068605010903800c20a401cd04309de2a002b029dbc601802e51000c1202693b15800a7825452a0400ad00a00a140600e7898015b03bcb940224ba83600ef864056a1c43abe0ac7d3c0803048040609000078a22004201602f4824015c0c4ed343d2058428f2e5005e5ca0000bcc1550a0838008e07b516307800fc0d85fa80802a6858024a138050a020122819d7ce024024e07f0eba1a00d1867a7ee844e2e718002ba12007ac1777df87802840c00bdc1a00b98060142804028500001382200a1c36024c024030a07b884c0ac7d3c06022e818021e03802560500cf41802f503802260f802722a0092c26015101a16ac1076f1805016b05600f6838007f0c0030c0d85fa806b9a705b81c20b805cc020049c16d35502403a907c4e160a01970a6009604405ae0863e9e0293830360193066552e0c00f341d00d0c06017300402e6000015c22c5f7816008487805da04499de0d00710078fa78071f4f0042fd402009301672af03a77590f8031c0a005f028016e018022f1800356120070c1670e60a4014f0400a3a0a004ac090bf500617ea00006860204e98180333838044d0f8068a1aede3008f1e489a1fca080038802002bc1802b402405e90400cba0d010384601a1804034300005440500590170eaf82403db0c008d86a004382600e200401c4005bfde120142c580037867af9c04002b40d193b426029f85802be0ba4c92153d19019076603b01e10f802100a004ac060306898007f13802b605084103871228640498040084e0dede3006027709bf1e12b9255622e9eb01841ef8b800bf0fe5f3c1a913fc2800e6819d50c10005b8052d4b418e21302526660c003d60a0117408a29501804e80800256020122816022f839a6aa04009082a00a8808bb2e04405da03f6f1802001f818012613806070780bb20d0103c480095804012b0067d9e550047839138582400af0c004be1a,
    0x3875d0d8020e29004243e7b650a80246120073606553a82e492684805ee0d809140ed7eb450016e028016601aea5e015d4bc0001e385402d91d802560900b98100084034016a098055a063957820e247008028a1df6f1809c7d3c1003349a8011d0200f741600b9d2f27e48d40568060067a0e00b7c7113d506807b901b891c01712380000b300805da0580ab01e85fa810010f02802a309dafde36797280e0234014021a0e0061a290156c30012c874056609802cc010059800012e014014f05800fe1900d0c10019306802ed120065e16002fc4003dc80b5ebf0e0011e29007101003660b4011d0180af88600a140e01cd81405e905caa5c19019741e00e682a74ee0200f720101ee40002c5049c42606008ba090037430a295028006f0a00c0e115cd382e0156817af9c058054409005681f8bef034007e198078846015e82e008e808f55d0e0015e0e00460300126034046802008ca110117c212795014049805803c6390109c1e00e1834025c020023a01004740002a7888042d0d802b6090067c30003786a74ee0180c1206c7d3c0fa7ee848010f459e8c80e004ac100055068039b023cb9406006184e008d089a6aa05805b809ede301000b2034048c09d22422685fa80e02150d4051d0674f580e017641fcfc6134046801aaab23600938213a7700831061596a5a0e00af8310be50f4025c018050a0600d0c0e014f89403460e004923901a609e00478b64f2a024e9dc019d3b8000096048025f0d8043c09007243e020d8e8039b018043826031a44e023400821661e003d469006bc1e02ed02801ab0980b5c1100568c0012e0080568058039229017a81e024503402ad01808d001011a00003048161d5f058015e19011741000a7828010e0a004b801009700001cd80b56cf0e0039a0900a8810409086a4f2a01e3e9e06005904003f408801eb0628a5409007b83e02f482adfef09807360100e6c000156808008d0e004b00e00d0c31a76f877175f0a42fd406004ac0e0142814018915f1e9a190056c11d7ce02b873d220055a0100ab4012795009c42605c99de0e004a43187f706807c91180686060033cce033e0c8012706008d21900b7010024c02806090249e540193ca80002b5854028f1e001380e0023c300116135e5ca0271e3a51b17a84fcbe6056270b058020e19,
    0x1a80b92afe0500a8838e21303801c3078050a0a00db80600f1905c48e03b0b5a020157037279502403c51f803082a00b8c479334018b52d086c60c15004ac16006e86401c51400bd20d2493426c2d680585ad000073415ede301713858380164078017a3d6596c06019e018007e08006dc02002a836008c06674ee0475f380d007980640b0858012d10000fc2238914374aae0b8057a0c005cc0a00f240601b7004036e000055835007341800c703a44860fe3e9e0a255fc0800e1884054a13b2cb602514a818028e838046804002743a013a026ba9781801cf13803cc02004e45601420a4025c0442fd40a387bc26cb2d805965b0000792020078c780094078048a07b4d540d2ce940600f300401e60064cd0050117416015f064039b04006860a550b00601e480403c900003940500a88160304824032614003880a255fc0600660864cef0800678050172038f2e502402ad0400b1a2dc1dfc4800b30180282339674a02204843600e3078053f0c0015e1a04918090766044009c082a858020056c1601238664f2a040075c1a0161c0859d2804b3a50012afe028393438014282484bc1c00ad00d00f1446aa16005542c002ea5e0500b701601438e596ea0c43abe0dc99a0084abf804957f000069622c3fb83602c3924025b0ff1e9a1a0072808022f844015a080020c82017681801a1864034907802560a0491806018f884046803b891c050070c38009383813a607f6f180a0161c06008e818025c03e4f5c220087816017302400af07dff1e2ad5f3408321f904071a0b802cc0500520578fa782401270c3884c0dc99a007a8b1844039b038248c02017a4180126038075b17808481d0072806012704402af1000b0e0200bac370bf5024f46407805042a00cf006092300412460000f7205007341600478f806090444e160dcde382802c380405870064cd002514a81601a1825e5ca0461ede1dd5f34073a7701a4f2a038039402012601800e2024b52d07808ba0a0139c6793340072668000067802009f036b9f407800ad0c005440a5d4bc0600e500401ca000023a05002745798920a402850400a3a0dcdc3c48019e004033c006af9a0269aa81800f60f8018f0c003be1a004f028012e01801ed0843f94120162039cb9e86402dc14002b60a7123807abe680757cd002ea5e02,
    0xf34502002de01005bc00017201481210e0067809550b010015f068010d018015e11d54984002ec84a4f2a05804fc1e255fc10008e82803a9098055e2100db80eabc580802e6066af9a09015a01e01738e8014802168ca260049c2001e20571f4f0600786398757c1e022e834024c31aaf160155e2c00008680b0fee0e2ea5e0900710500151034f345018044c216596c0e00d784a17ea0600a7e190046c5e10f2069e48d098021a01004340002f504b8f4d0d808481e00eb19e01950b402e40216a5a1100f240e01438140343063891c090133c513a770280148018054f01013344079a280801c40600bb40e049181001a1868e1ef0a30b5a060181c61074e149559f16002cc090161c10016e034067c199e68a013cd140000ff90801070d8029e0e4992430023402802de0a00214212ce940e00a40080609058033c19c99a010012e02802e401806dc06550b00e00ae855e5ca0580f72090072810004786804872a002900100520000333849160a0d8024e1900cf01001cd8280287020030c11b1d3d4041a5908027c0e75f380e006381e012e8e8812209b2cb60600334600172008028505963c219d5f34100156828060709803cc0601228201142117b78c060023a09010b47001438774fdd0a005c80100b9000c2d681400cd1580a4e1e5d4bc1127950280465098017e21913fc2e03330c801df0de62022e015603ea295034028701801381100cf4200083054034c0db4d540e031a450024f8a8047c120c9da16049180e01b701402e60580c96497123811cb9e868054f119674a060161c0e022f84b1f4f058031e19559b450016c0a8012c0a2a85806015ac2e0143809a46f2dce9dc09005981000ae068011a1192afe06c99a00ecb2d81617ea05e0ede39007ac1e00c207585ad020050e0100a1c0000f301402a20663e7e2e855bc3e0275868010c320084e1100cf00e01e4814034305808d00901ee410014206802ce0a0015a3604e9820012704801c405804b809851b05e02978e8036e02006b026d5f340f2121088015b06009d2590049c1e0304828006f1230c1831003b84e018504803450e0073609010f03ef2e502985ad0180bb2115d4bc0e59d281402dc0600ab619004741002ed035965b020248c063d19020aa1601404851e0055a09009301f2a9706801e60200b0e06,
    0x5270f804f81d0172c4601e2059578b03802940200cf01600b5864021e07800fe2d010ac080046018006f0b92732020023c3722d68a402e4040033c1a00ea42800a5004014a000069212d5f34169324864025c441674a0a011380649cc8049399000274c1200f28560046064017c0c2a8580a00a080800f58474fcd180015e125d4bc17270607801cd0792afe0a007a4497bd7858024b0b80698320077c38c2d6825452a07bcb940d010ac0600b7818f345038089c0200d3039dbc603801cf142a5c62a006bc2600860c4012c181e8c812712381600c2078644f0f809102a01b70060227004044e00003ce25009701801b70240287040050a0d00a080600ae8580148038085602005981600979a67568178015a1a0156846abc581a1d5f0816a5a1200e6c18004f9e401be1479fd62a01398460215804042b0000db8020057036cb2d82644ff0c0248c0a002f8280086818052533805040201ee41600f3024014a0c00b0e0afce9006036e00406dc00001be75013ac3601e4824011e0f805cc0d002a8660141004028200002de0593ca818015103a41e117e4cd00a0199c2600b2045c4260869fba150121058a2e3064056b0c003940a002300879a2818e4ef23fe74802004741601d623805da07806780a5cf304600d585b175f0b8030c12001fc3659d28240306178085a1d00df807f9d2007f3a4002af16059d63096aa1602585ad046af9a0a83b302600a401801c71b8023622954b8364abf82635dd0c003880d004bc479bc70580287038021a05006b838027312405e907aea5e0a00230060245044018e08006fc02001bc38003f8a4036e04002783d001f86800a6084051d0800138129d3b81602a6867af9c07f03841a0117c2601bf004037e005bf3e623891438010f03807ba0c3891c0a005fc28019e84401c40b80118020182419ab67879965b040430c3a55e2c08009e05803c70b805ca22011a016010c8a401e604002cc0a005bc060046004008c00002b4120097016092302403c904002560d004340800938d80108080029005004bc7602c3825a6aa07f6f180d0093826012110400ac0b8084e1200e6c16a29503801641c00f720a0119ce602468da2d8e0b802de02011f0b7933402402e31c0087c3a55e2c06014381985ad03803506200ab41600e5024b3a5040020c3d,
    0xb3a50600c7259195b83e0193074e46c0180cb401019680001d4855542c06007360e00b981e00a4028049b0180bd2110056c200364008957f060085a1ec7d3c1e01d78a8008d020081c2600f1c6e0144808008d2e002de09fce901000b303405d90a00d900101b2000723600892ac2e489fe1985fa81f3b550a8009f02005120100a2400024d80a12830dc9e540e00a205e017202801e3019c8d801391b000067409585ad058033e3e00d0c1e03dc83400af0980936010126c019b6798a552e0e2af1609007101e0037874008d0180b1416010ac0e004f014016c1e00ad61900df810aa7506800bc020029406247846e00f1808036e058021a09193b4307122874009f01927320601b700e71738c805870600b163900268de008e834912201803c6010078c00004680b36ff1d801543e002301001d48e80508026aa4c2100734200093849965b05c6bba19c7cfc5e0143828b52d098011a010023400004f80801e6059e68a090090c7002a686800bc01805da2601c2080489100803c90580f7239004ac1e79230e9a646018013e010027c00012604801180d80c120eede301e5a670a806670a1224401244880000e184b57cd060029009005bc113a77034050801ddf7e21b7fbc2e005e008019f0d80350190023c7e409087400ac120085606d858460d323008b3a50590978390071030b9a7068036c218017801002f00000b2049542c058050a0e00f1c300234034009e01b4c8c0169918000284008957f05805c80955e2c10012e034008f020050406004f02e0226889c48e06009382e00a0c7f835406821c41200a1001014200000e60d403ae0e008c82e0043410c2d682a4cef098021221002300e004f008016606006181e00a881e03348f4014a0244e161101768200047088846d15805cc0e50a083e01568349399020013c010027800024504802470de3e9e0e205843001b7028008f0180c8e460053c20021581407b9060011a193cd14112795034065d098031c1100e682e005f8881246058050e098d22c3e029f86b51630a00a3a11005bc0e036e01405870580cd61e00b701ecb2d828014a01e624241dddb46e004780803430d806860e005201000f3028939901806fc06ebe70200122897266805803880e8daac9e01e48280427098011e010023c010fe505401ca0580b101e,
    0x6c803c4c1a02003743802c383891220400fd44a004e406012200402440000bb41254b8c563276864048c0c00db80a01474271306806260d0000bb21500b9018004782401c30f805040a00e6006022e844049b038029e12005bc1600e503800bc0424ccc1d004980601510470f6f1000272020067c38019e039a646040064c2a00d242801878194282100074e05f3fac5600a502401060c32cb60d3c7b806009c804013900007300200f1cf649cc8240508047e7480a00ba008032d01801e3038024c0255e2c170b87c78025c07807920da3c246601cc004039800003da15015e836ba97838018414003d82dbfe7c0600930040126001e3dc0200434171bad0f8009e0400bcc1a007ac26036401800af1be8dde22c1aa03600e2066dfef0c0065e1a004286678f7004f1ee00005c62500d6856022702402ad07806fc0a00ba0067236018912203dff3e020091c380094064066c142a8580d2d4b428024d8180343080061e053cd141600b303a4f2a0792afe0d0049c277fcf806ff9f00003080500974760215824013c0c001180a001f82801ed11800bc03805d002555249916c7064008f040021e2d008f8090ab7885a6460380658250052016036e02406cc178011a1a00e9c06017400402e8000020c220182c98014102482dd1422c141d0070c26a29504405080380d9005004a438f1e48a4014a040024e5d00f3c46004681ac669238051205616b419c3ae878939904002de0a00c3c0800bf858644f100074e0200b9016008e838039a0c0248c0d008f806004f818009e0380936050041c57f9d202401840f80b0e0d019680801d380403a700008be1500db81803068a75ebf0f802d61a933bc2802d7058011b1848e7425c9cbc5802770a4060907aaf160a655b44802a309801c51b8047c020049c360151938044e04003940d00c3c06005e018016a0b803c6056596c1800560a400bc140021a0a0061006011f004023e006a2c615007981801bf024006f0c045482a01968070f36144008f038011a0500a1c1600be064042b046af9a0d0126c08028401802a30b8061e02e5cf438029607801250f80e341a005682802ed044045d0800308020023c56004602406dc041e68a0a01b20060187804030f0000cb402002b436012e038028204001584d00a240600c200401840000a3a12,
    0x12d11805440100a88017bcf8c802823e5850429255fc1e0046828018e0a005c60100b8c0142c6008b3a71e0061e0900ba01001e386b476e026c2c231004e40e0056814008f058030809017b83e004f82800aa01d0b1801a16300001a4857f3a40600cb40954ab4b048910280118119069e0600e600e038d81401c91600458290103c500056068014f098035406004980e0057854014a05925de2e85f287f16c706800cc020029a31204882e005500893990580d900900e9c10005e02b476e0180488063c7b80e015104804ec160051209049181ed32302ac7bf3a0015401002a8007a32054037e061c8d8090161c1e016d8a800ad021cabc16011942e0143014019e0e00936090079050028402801eb0a0013831bfe7c0fa3b7008f3062d8050449008f81147350b400cc0180cce162d0988e5a96854044e05ec60c19007281e49c612821c62268edc01d1db80041a781404df15806dc0e00cf01e004f028029d12005cc1100ba00e00d501526490d803c6090c71850017203400ad01807300600970200066008042b05806d42e00c3c10ab368aa16ac120024c06005fc2e01220163608158011a09006101000ae074071b0180198010033001130681406dc05803cc0e01968100086928024c0a1e3dc0693f246e00568080282058013e09cbe783e00be06801c30a006861100e9c0e00c305401e3161224409005a8300047828834f020015a01002b400038d808018f0e0013e2901b2010006e8f401aa025ff3e0693ca820009c815578b0600ab81e00a2410014383402860180e360101c6c00a29504bf3a4058017809391b01000a50280244020013a51008f80e01cc014010d0634c8c090126c1049cc82a260d02005d00687f282e0093014047e0d92afe0e0071c712a97074834f018049c1600eac4e0143008014e0e00a100901ee41e427393401aa01a881a21249342e78f701400af1daa89019bdebc31227f869c426098050c0100a180000e20d4037e05803ce5e0078c1000a5068024401f6f1811006100e41a7808055b0e0013c095556470022702a260d018074e06019680e00d500954ea0d8085a59002341032a60740398021069e0120d3c000213854008c05802d229005743002b58680126020035401006a800012200b81c20e0248c0e0027c100215828008e1180b1e21,
    0x81220c127320d004ac2601d401801e60800a3a15244881841a782400cc04005042dede3027c27300784e60000e520500c3c1600d5025458927dff3e0a04d200600b3044025f1048d56020061016016706404650c007341a819b406da37818006f13803c6450196816012202400ad040037c2a004b0c7235580646ab00005de6269918191306824006f0f805d00a00f180803dc844b3a50802690028b4bc58003f878071b04007983af5fac080151019542c0840cda0201b201600b7838e2450fc2b9c1ac9cfc0609a400413480000c121200a24172a97078028707808560d01ca4090336806066d000075005391b016009c824017f0c000de1a00a882742c601807c913a4202050126c1603360a465cd140074e0a00f1806003f05a0ecc0be4e7e02011f83801cc024028604005040df5fac06021208401e713b68de05001fc56009302405ae0c045c83d0056c27939f807273f000024e1500fb058008683891e11c004961a01ca4060171898016e100078c020078c1678f7024834f040047c0a00b702600550181246087afd602913fc3602b306401aa047e7480d00ea00801e300403c600005c605002341601a20bb573e142a8901a4840409ebf5807d7eb0000e520200a1c777fcf824024404001ba1dd1bbc4600f6084071b03d0b18050027c177bd7866260d040061e0a6d1bc08039480407290000ab02224488169333078924d0c003080a2cd1c68012e044033c0842fd41224e6418017402481613780cb40a00ea006004e058010b1b809cc25015343801248a4036e078033e1d484040601cd84757cd080068612002f01600ae8640139040021c1a00b8c0800660180286038015405699181601d707801e71f80d900a6d1bc060156845752f08007500291aa9160172038039804005120aa16300800ad05803a90ba420202014201601d38240126041c8d80a015f04601d400403a80000914155cd3839c7a687803c907809360a00a88069080805210100368de0201ee83601538a4f1ee04005b23d00b8c06038d81b27ec50001dc2200278160234878058a0c002de0d0070c48da37805b46f000067a15c1aa038011f024027c0f8048e1da16300600e60da260d03805440201b701800d5866ff9f04003c60a008bc6602ec85a4e0c10005c60200a08180143839542c07e04844a,
    0x2e71e368de0900f1811a3b7028012b0a125d42191aac0e0294008834f05802fe19f5fac100144836e7df02128980600a8d2e00b380801aa058081e29fce901e7236034010c1980a5001014a0000115008014a0e005440901ca410024d83400ee11802ce010059c000124014024405805c60983b3030006602801ce020045401008a800008d896260d058033e1e00eb83e02b3068012d12003cc11001f82e00b3048056b0e50b1809009185002a6876e7df0180792110163460008581403a706003c82900df81e005682801ca31f09cc0600b9021d7ce0563608160078c390117c317bd7868045d0a0050476c9cfc0e03dc848013905802940e001fc5e038d82801ce018024e16009f04173ef80a35dd0e127320e00ea01000c20b402480248d5606006182e017289403980580154094840410004f834048a21dcfbe01b9f7c0001d5114012605c8a9c29d458c304891034015b0a12afe11f5fac0e00e7008060c3d8048e1e6d1bc10010e0a8010b020269006933bc2e008f088f1ee05843c81e002bc70014302aaec9018039c0100738000067914030f0668edc09005bc1e005e0340248018057e36002702fc273014018406009d01900a8810d323034944c02002c81600ae88e014e896ff9f059c3de1900b8c1041a782a166c321eaba21019742f5764808032f0e008560e00ea43000d5028010b01e4e7e069333ca0012400803dc258019809a163010008306b1f4f09d5d9201abb24010eaf85402e80580db80e0077c3e0122028f3cd1a00490010092001c3f6088028906005040e004341f1306828944c018078c0600ea00e0085808e46c060015a09792343000678f784e6027afd606484040f0336814049b067e3c25900eac519bc706803430980216010042c01a76f888008d0e00e3609002a8116ff786801c40980e52066d1bc0e4a2600803a705fe7480e3cd141e009c82a46ab020067a16017642e79d288a2d8e0d8068e2989ea83e00cf07402261212898012513001939f81401e306009082e258f45001cc02b84e601843882600a880f138585481610d8043649d1db81000930281348022ea5e1100b8c0f2795048023e058050c0900c983f7fc78b6066d026ad9e21006bc2e01e3014016b0e006fc0e8753c7078f702a46ab01800f8b1a16300fc273008009f06002b81e,
    0x16703bc382056d1bc16022f86402451464e7e0a00630064aef00495de000c97e820033018011f03801290f9249a1a3ce94460086844042b08002f80500b90b802bf8f800bc07802720d556180602f485802a613923824200a881601548a5a646078078c0a005a86601d681806dc08003180200b8c17c273026aec9047afd60a0127409d7ce058028208006dc12e04847801878380248040024c0d009fc0600c6004018c002ab0c02a16301600c2038852b1400e520a7870408024c05b17de0b808ba1500b7c7723558264cef0c1e3dc0d0059826aac30055586000023405004183600b20a4010b040050c3d005f008029401bf3a408004fe02006ac3691238a4009c0c005bc1a012740600b38180326100079212004a03809a402401e7145ff3e0d006b806013f804027f00002b615002a8170336824944c0400c725a787040602e589801640b8075a05cde38367236038078a1c0011e2d0042448017204407e8138093a02b7fbc36024d838015a0c007500a005f0078f9f8c4037e080035c0220d3c18f246864008f07a42020a0046808024e804049d003c38202d1db817939f82404270c69fba1a004240600d700401ae0012afe12007149801d28f802840fb68de0a5cfa046f0e0805e1c100002f802009101800f183b84e60424c921d017b04973ef818048a0b802ce05898341801e30249399078074e0d00eb40800be004017c0000212020033017ebf582405d90c005440a00468060143844010b03808482200ebc58005f06646ab04005c60ac7f380800848040109000039a1500d70780394826552e0f80e341d85fa828e213058016f0828a5415002b416489103800ac1fd0b180ad1bbc480273098944c03802340200e683640910641348040055a3a00eb40600b7084025d1800b0e1201c6c160303866066d040059c1a0059c08008d004011a00005d2220049818005e03801ed0c0021e7dc7f38075764819578b085cfbe050133c56d323038042b078061e0d00e6c26012401803490b8075a023c7b818012392403db0f801540a015f0c600c7058010d080067812d3d385601d4027273f0400cb40d014a00601d680403ad0063f9c0200a18169080824028207809d82d0059c060085818016c1beaf9a12bfe7c18aaac8e4011d1428b8c1d008a8078fe70071fce0000a4e22,
    0x14282118090c06ebe702e00bf00803c6060075a09006b81001d486803ec02107540120ea800021e817d7eb060050c0e7870410c2c6928f6da02002fc01005f80000e1888028c1663f9c090070c3000e7029752f0a00386260023420062401407290600cba19005f010025c92985ad098085006556180e007f90b84e6059069e0e002b8500055034028d3180544160027c20008684803cc1d80a50090042411ab970f403ec01902422124488211ab70d4039f1e002ce0984a0c3e18e30a8f6da0192bbc06009fc0e014589646ab058045409005383f5764828043d02002b61600f6c40024301403a91e44c1a0e00330de0124028041a1180db811002f02001f6008012c0d8078e39004681120b09b40c4802005041169918207b6d008134805805da290156c3e005f06801e609807d80100fb00048908ca066d0580bb2190122830008582803c9099edb4013db6800021401401ff2e002720e2d630500066034043d01805ca26787040e02c4089b46f061c3982e00eb4104091068010919aab0c060121c6e014388a15ce0e5cfbe09006101e4a260280c48018063e26005f00e4aef017273f058024c0ec7f38100056834b3a509805d621002bc40021e80802a20600bd419004603e0232869542c09804fe06004240e017305402e3060039c090059070038d834957f098087a01010f400062400803c605dff1e2e014a011227f874042802006fc113d23f60010d897d7eb058c85e590059c1000a50740486018189001031200000c6014024b0e5ff3e0e008a811c27302a74ee0a0093a06004680e00c20880729059cabc190126c1e01a38a895de020035c06011a440aac3015765c0dd5d9209002bc300143034b1613a3c38206006382e024300803c40d80490090043c5f2355828042801f0eba210052820014e90800aa0612c7a290042c7091518f41246098090c010121800013f81405660d80eb45e0078c1e41a78340587098028c46859a04e7aae88a169c1e00216090091c3e09a402895de018021206c7f380e021400804271641d9819b9f7c11033682b266809805ca41087104e009288803a8058074e0e2d4b43001220355586020085001010a000024e81521010592898090027c1f1306834033c0980bb416014a00e4aef00864ed0e002162e00738110fe506a4f2a0a0023406,
    0xcc07c2b9c1d01b1c86009781802a20b80cf87200eb4160214024054f1448d560d004a0067236044f1ee080c93c0200b8c76908083802a61400bb21a3d57446015281b57bd181273212c7f3817227f878043d040093a0aa5c2408324f004649e00007fe350181c364aef024054d0f8035c0a002fc0601e6186ff9f080025002abb2418aab31240c48043c3820a0086008030485802dc0beaa4c25014a01603e48a61d5f0c0035e1a00bb0080094004012800002cc150059c160151038007f24002f80a004342641d501803ec038017e02008a8160171839a60b1c003da1aa5c240600bf018f6da038025e050042c1800c6025734e0f802120a00d1846005f80400bf0000f72155d9703942c6038048604003cc2d0086006004f84492ef180054a0500f1038aac3025c4260c0075e2d00bb006489104403431052e1202251301801a616706a80f8078c0d00f242801a608403a70800db812015983801a4864834f07802340a50f38074b84806970900004300220404b6013f82404280400cce1a0052026005e044043d03805d802b9f7c16005503806472400e520d004bc08010c0040218001075405bdebc3800d40780244078c9da1d995b406017600402ec002879c0200a9c5609550b895de040075a0a00a940801f601802831bfe748120073816024e824051d0c41d981a0859808a1e700543ce00008d42200fb45600d70268e6a17e3f9c0a01d6c6601a1858036a184cada0287f2836f0e0824015b1c00a5e3d004bc06004f044030f0800cce4591aac185a9686401390780c143d0163c4932b6806656d00004be22249343600be024018c0400a500a00a940602c68c4065a08006fc12abb24160066038039807802ce0a0859806028c0db973d100025e0200920160084825558604004540a0059d68021e818007e138448842819b418004687a473a14368de0d00a1c260097804012f000054a02008b0560056838f1ee07ea2c61a0161c280624018028908042cc020042c1600b6124027f040049c1a20ea806015280402a5000055a15387bc36008d024b1e10f805440d005f80610b30042166000075035c9cfc18012c066ff9f07805c60d007282800a504405e90bc9e5415251301600f18b801270c45b1c1d00cf02849cc845956d13907540201628372677864049d045cfbe0a,
    0x49d06042cc0900860107b6d028008d02005ce0100b9c0003660c8042805800de4900bb0100115034016f0a0027211797282e0183009e1c106128980e01ca41e012392ac1e30272e7a21004a00fa7af00806670db884c1950f381001a4868651f018060c0100c1800014484895de05907540900d2c5009d306804890269ebc01d3d7800723604956ec15802fc0901aa4700057868008d0180af826002fc0e024d84801090644e1619995b410021e82802e9121e3dc110033020328f80a0ecc0dec3824900734314a940b6c1e30180508210046c4e8a17814029f15f09cc0e514a8300624028016e118ca3e011947c000046808018c058031c1900ea01fa7f61f40489018c93c06a5c240e00f1848011a0600a3a19004bc11d3d6068033f198011a01002340160f1809558605c8d560e005bc7000e7034f3450a0025a26008600e0285814051915a485c2e00a94100083074042b09d83c601b078c000244808026c16001581e08598100243028052f2a004984100b944e004f848027f05807d809007987000e62f4020e0180912010122400489104b51630d9edb40900a881e73061340282098017e06007102eaa160571fce06102c21e00b8c1f576483492ea11ce9dc1600a18204abf85402de0e001bc2920ea8100214028066b118074e11995b40e0107008049d05803d619005f81000c3068050b02007b62184a0c40d32304801ae05e4e7e0e0176830012c069142f018041c0100838000067b15e1c10580356390090c504aef028058811804b816006a8200094014022a060087a090053c3126778680287118043006004bc0e0315894017c058078c0ec9cbc5e00558b401e322005d80600910208a1780b4fdd0e0189009002a81e4a26034050b01a4ccc2100a940e005f814010905e2fbc1900b945e0151934649e022285e01450bc0002c3855e48d0d80e520eebe703000c602802870a0061e11e07084001d7948042515803861900ae891b183074011e12003081100374400285808018415818522900fb010aac30280128024cada06004e4214b84814011a058090c093db681000d78a801841180a16010142c00019e054049e2d802c8190176871c273034649e018055e26005f80e010c01401061de4f1c4969aa830013f82800bf0200d90110049820017601401ce06000de29,
    0xbd00004881208598160285824b1cf2c00a3a1a016780600e481b4f5e03c4c1a12003fc596ff787806681fd2e120a004ac08019601807b90b8054602001f8373b550b9d50c14003180d003fc0601b705b273f080078605010f41800a413aaec907804300a0033408015180402a30000b3c0220ea81601d6838020e04005d80a01b2027c0e1084651f038027212005f816009e078049f17802101a00a242602cf004059e00001fe0200d0cb8324f02617ea0c2879c0a004ac060173818008d038011e05006183600be4e4010b07804fe0d0126c26007f80400ff000024c12009603600f48a403430c003d61a0033406018c89ac1e303803920500a9c580094025142f044cada0a00f0c08018301801cc238025602012181800b3838944c078078e3ae7eb069a7af0180489039e74a25d9e7456011503805cb140093a0d0078c260095804012b000019a020027036005f82493dd2c0035c0d010ac28aa1605b01e113dff3e1200428b800a7864050b040025e0a0023c08006680400cd004e3080500fb0171a8f8a642421462fbc1a00f0c06328f81804680b805ce053db681602f4866d7ff140054a0a0072408003fa04020e03805d01200568374b8482784e607842cc0a00cb0080046819210108005c8152577819d7ce067b78c0c002120d014b0460123884039b0b80786020109c36010c0240184178021a5a0023c0760f1819b46f0869ebc0501998b60176024649e04002c81a002f02601e180403c300003be22387a05801ce8b8056b0f907540a00724060244819142f038074e12010f416a1e702797cc0f802fc0a00cb006014304402a2080011e020063018d3550640128040013a3a014202600e18c402e3080ca3e05031201691a20a6066d078023a2a00928060047804008f000039202556181932b6824045d0c005182d00c180841a7844050b03806580200b9c96014e97800bf040075a0d9c6100600e480401c90044f5422006bc37576483803ca17aecb81d00b9c060196004032c000049402009fc18012403b273f07e3f9c0d00230280122044039c30005443201218160097824015b0c0067a1a0097c460125004024a004e3080200230790eaf86697090400acc1d00c1806ba9785800aa08005ce02005fc38015282403c607807d80ad3d780738c200671840000cb412,
    0x25a01c8d561100a8c0e0116814050b058049409787041f60f182801840a2af16166596c2e009488802ec0600388190139c7002ed06b2f2f018027406016780e011e014016f464e30809005f01e024482801e502003900600f242e012d00943ce06005ce090092c3e00a786804263240cda11003fc0e01d30d4024c0d808500e00f0c1002230e803e801804b4010096801979780801c30d802d8399d3b83002f4869778a020017a06015f04e0127814649e058060c09551203e4091074022d0265e5e01cbcbc004a9301702422669ebc090033050010702801e501e4e7e11004ac0e01f400801640d80256190023c107b6d034023c0200a7e21255fc2ea141094012805f6f18190097030024c068012609807d00100fa000009d014012f062ecb81e0072410003f935778a018078c11009202000f2808057a1d8ca3e0900cb01002468e8022d0180b3c0601798411a4589400bf05803180e00eb41e8a17828024f02003ca010079400036e0542166060011a0900928100084974023c01801fe060042c20bbc5008048a0daab0c0ec7f381e021e836ff9f098033c210070c6e011680801ed0e583c6099c6101000bf874009f0a2ef14015de2800014208a970905808ba1900b9c100285828013a020045a01008b400011e00883aa060091209014a01e00578e8024f01802560600bb12e0151814021805807345e0059c1e02b40689526018047801008f000003f88802ec05804322e00c18110eaf86800bc0a0019a060023c0e02cf01671e316002b619d3d781001520f400bd02007501100cf02e012780943ce058093a0e00a0c700243034013a01a420211007240e4a9300801af158041c09007103e324f02801c8018049e010093c0001bf05403490dbc3820e00f1c3f0fe507402a51a12a4c0125498003227896656d0584388291947c10e21306802a3020031e21009280e009d00800af0d802f80e0182430009402800bd01807860691aac2000e400803442d8043c19002341000378a8059e020027401004e80001ed88803ec062285e098b6383f138586aef8f2a003900100720000066814012f05803561eb078c10005f82800ff02425062104d2020005e808045f0e00a9e29007381e00560b402a3018011e06819b420008f09402a5058039a19012241000c7068030f098017a01,
    0x2364c14002560a006a828038501805851bd84840500928160097839778a04003da1d006fc06008f098025a03801583569aa836012e064022d040019a0a00b8c260213144f3450b8031e229c61016005e824957f0c002500d087980800950db2f2f03ecf5a0500b9c1610b3038023c04003d22a9d8ac0800b588403c7100037e020083818025e1a4056d2c1cabc1d0093c8600e3818049d081c8d815c1dfc560156864048c0f8017e0d00bac4800df80401bf002ac1c0500c18160151824010a14008ba1ab09080973ef845e1c10840cda12d3d781641d5038024f04007860a0879806021585a2d8e1000e14058757c3602cf024952604004582d9d8ac06029694401e503b491e32450bc18492687812460c52e120dd9eb40800e7044816110003c61500d2438007f82405870c002b61a002bc46012d018010908043cc021947c1721210a4013a040011e0ab09080600cf985778a03cec5602002bc396bff8a401c804005d80d558380810f300421e6000038e05002341601460b801ca0c003920ae1d74493b15806762b000078c1201070b60095824033c0c006580ad9eb4075764844023c03d848402b078c1670f787800bd0400f143a01b1c8801f401802870b802302289c2c36006682757cd0c004940a00330276121006c2420000e5212012241601f603804ba144cada0d558380600f60c4e1cc186cf5a022d4b4387b6d039752f0c4e3080a0041c4600f2818024f03804b405192781802730a402a304005ce0a01c2807b3d680767ad004e202620147436003f0a4018c078039a1a00cfc68aa750871fce082ac1c02cdc3c560142864059e040025e0d01c6c26bbc5018019d1b8057c22008381601e18255586078060c0a00e9c28ab07005560e0000e140200a1457a7ee87800ff0469ebc0a00d1448012795801c803807d0050091856021e838039a0f842cc0d0071c060385004070a002420212002fc18b9e60a4027f07804304a009680802a6884022a080048e220096038004782407b90c00bbc3d00a182602c789800bd03803ca05450bc178fa7864012b040ca3e0acbcbc09c27304644ff100038e02007ac3600e482615ce0f907540d00728a60127818036e0b80a9442a5c2418019602400cd040011a0a20d3c2600e380401c7002ef1405002703973e78b801ae078c85e5a,
    0x1c805a285e0e00bb01e0183036955c1a002d001005a0000122055c4260e00dd639016283e00f282802a20a0087401010e8014ab600802dc0d8038e09b090810017623784e6099c8d816006fc0e00b384800bd0580b0e1900b9031d3d607401e70252ad801a55b000011504a270b0e00a160e0041850bbc5028053e01cbbd806d8c184000b58c803c30664cd019d9eb41001168280425020028c0601b702e009c854021e0d8039419d3f743e003f074034311804fe1100a082e59a681402a30580678190072450011e02a27aa12003c616010946e029f008051d0e004b4095583810030486801e7018029421010f4200093054059e05eaf9a19004bc1f60f1836066d0980a7c01014f80002bd08801cd0de5e5e0901c281000c20b40425018093a119d8ac0f73ef84800ff05aea5e1900a941e012782801e62a0035c11001bc4000f3808032c060063e29085981e4a9302a41c12a0037e06855bc4f2ef601401080e007d00900b987001218a8032801803ce010079c000212808024a063891c19006b0912677874210422002f8110049c610726894012b059cc184e0071c10009d028055c120084a010109400b98790a718406003ca0920ea81e00e402803c6098021211d9eb40e019400800cd05809dc2e005f81e017306bd7eb09e6efc36015fc80029f888b2d82e42d582900530518fa7868b34d01806500100ca0015764848024515aef140900ebc5e005e82a5dec02043cc06558380e01240480306060045a09616b4310bf50680146024ec5606007246000df8174f5e060090e3900968108a1783574e9198013c1601c280e59a680805da0d8047809006f4b001a1868071b0a00bcc212577820008584803c305805d80ecbcbc1001518280284119669a012cd340000cf088014f0d80308395d9703ef3840b65dec018075a110043840003f8c8651f062879c0e00f103e02cf0280146018051e41193b4404a2604805e90d8049e0900fa01002ec87403a809ecf5a060071c0e0335894008f0592a4c093db681e007f82801bf020011e1600630212ef600baf9c0dccada0e00f243000858ea552e118019e71894288000a300801c905ce9dc19007941001a1935b46f09cbbd801977b0000187854032c058027409bdebc3e0095868834f0a0028c01005180000c20540489060039009,
    0x2aa0012bbc1200b8c56004e078042504005460d3891806028c804051900005c6155de28192ef602400be0f843cc0a0049c460143898011e13e6242450071c1600a302431261c4ec560a006f408009c85801e30b808fe0201518593bac8a40328041684c4a016f00600870869709081c48c02008f018012503bf3a40c001fe0d0059c26023f804047f000cc980500cb05602268a406070fd84840a00578067123004e2460038f300500b983738c2038044e1c002cc1a0037c6600b401802ec0800b7802c7d3c36017383804650fe2fbc1d006f406021d01891220b8015415009681600470a4b34d046cf5a0a007a00602de00405bc00002bc02254981800df824037e0c00f721a819b4294ab601801e703804fe12cbcbc160183038011c140019a0d5cb900600af004015e000037a0200d0c37a7af03807591c2ac1c0a199300801d30d8042503803d002004e818c2d6864050b07802c81d71e600800de80401bd00002d62200fa01603348a4017f0f80e140ac9cfc2800f400401e8002e5c80200f145600d787a5dec0400ab42a005384601e3884032803802d005ebe7038328f838014604009cc2a0073826b97200572e4000087405007941610f302405ae0f807860d19930060093904009e0bec2c23501260393b15824016f0c007bc3a71e6006005608402a50852ad8050027056cb2d864649e078038e0a00f0c6601d38582166080015a155de281760f1838024a17ce9dc1a01ca42800f3818b34d038cc9802008b417612102400aa1c0011e0d0062408024304402492bb8f300200cfcf602448380128078067a1d005a0083326004664c0000ade52008f016033387801bf04003920d010e808e3cc005c79800003ce42002b857b3d6824010d0c006580d004604793978c4017e0800a7c05003fc1859d286400bf07804b40aa55b008019401800ac28008fc22008f476aa1606403dc1f804940d0062407ab6789a5dec038050c150093c16ab07024042717e5e5e0a005a006018785801460380a5825254981601e78a4f3450c4e3080d010e8064aef044058f13803ce05004ac180385026970907805ce0dfc40466032d05973e8138031202009bcf800e78b821e604007d00aa55b00659a6818010718002d002004e816022f87a762b040068e2d014f80800c48040189000087402,
    0x19f122edd6015dbac005a320170f5f1dce3c62e5cb9011d7ce0771fce0a0020c21011fc0e00bf04a5dec05806fc19244883000f3828027e026ae9c06389180f1bad1080146058031209395783ec2d686801c3018085a26b078c2183c7814011f15802d00900f0c1e021282803ea01803084624934412355854e73a1d8087409002f03000f30a801670a0065a06016f00e02c481767ad060067a1e699183001b7068025d020055406bfe7c2e00e1808012b0e52ad80919930100194028027e0180a3206005780e01f500bb78c0e004bc5e71e6010018f8a802471200386010070c010336855560e060025a2983b303ecb2d86803dc01807d40100fa8016fcf99401bf05802de19007241e00f2837078f020027821007a00e013f008070a06005460e00cb01e01e4868025d01808fe06c3dbc4e7b6d04804680d806921e855bc5059a6828b46401804fc01009f80001ee008025c0d80a7c09009281ebbc5036e7df0a001981601628400196814006f162af16190092c5e0116834012912007b80100f7000012e808039b0d801fe0e9c6101e59d286b078f0180b7806450bc205a3200801c7060021a190062410011e034049d09804ba010097401ebf585421e605803ce09005a0104abf868058901968c8012d19000021e84a762b05e63c239010e8112ef6029e1c10980e3616199300f83c780a4f2a0d8084a0900c181e00a302b06a8118037a0671e600e023f814054f159e68a19a55b0100127834032d0260f1e01c1e3c0002c480ac242058019a0e24e64304a9303402aa020025e11010684fcbe6088025a0600650090070c911a750eb574e0180b12010162400005509402da3d802901900ea43e00c50b401eb1a0054a11006102e02de01767ad05807863e1947c1e009d037973d12042cc11019682e0243048021e0e6de1c29912185000e4034032d0180388361927821aba7009ffef85d85042e014f81000df82802aa019069e16010fcae9080855560e059669a09792343f9334068051901eae9c01d5d380000de81400bd15804b01eb078c1e005e834944c0a0cc9806005a00e0196808070a05c6c9829010ac30019e06802841238f3006010e80e015500801e506499de1e0079c10008407405bc020065a0100cb400028c80807e8158011e0e01b7031abe6868047f018055401,
    0x1778a07802de1afc7080800b281800aa0b809d62501094180385038025d040037a0a00d1c0923558580588138027e0200e6c380196824b46404003d00a002ac060083818012b08003500200624160155024023c078037e0d005f826009f804013f00002ce15005a016028c824007e0fae5c80a01ee84600d400401a8000045415010e817138587b078f04603c22afc70807033685803ea038015602255fc3600e383800ee178021a1a00d1c06bb7581a4e0c13aa89022a55b016425e0f80589040017e2a0063028005580400ab00008523500f1c78023f8249526078048c2d006280960f1844027e03fe384022cd3418712302401860f80cd22a556bc09939f8580184138068e02013985777df8a402580f8cc980a0092a27f8e1007f1c2000020e05001f85601d20b8013a07b8f300a014946601a38040347000025c0500eb09602de027574e0400e52ba00a200801e3058025d03d2e1212014f81649cc864f3a514002901a0062807ebf5858b464038c9da220161c3600af024009c0fd84840d556bc0600e1818008f082edd605977b018f081124032d0428a541d005940801f501a44ef20005d812005181800de82402aa0400b104a012742801e2087078f0380314020079c1600f40240519046cf5a0d00a20060151884032c082ab5e0200cf0360227064065a0c003c63a004b80800c5004018a000020c420109416b97202402a307803120a010f426aad780555af0055d9215d5f343600f283804270f802d00a005940601ee018007f18005100200590760215864047f04008740a5dbac097bd78867184080075c2500ca01748e1938e2460400e140d0041c0601440040288000038605006fc18bbc503800ff07d2ad80a004b8065a3201b574e03802ca022d630580116838049b0c0050e1aad82868028584402440b8025e127123836332602405bc04007562d012646600b28040165000020e02c7d3c38e3cc02401e31f80bb41d5dbac0783c7818032d038025c022cd3416003f8e4015e040038e0d00374480083804010700042cc1285fa839f9d206401e30c0029e1d01634680097004012e00007b80500ffc9601ad0f801bd0400a7c0a0070c08017185801390baedd6020879818012783801e80400bd21d00fa808324f044651f08004ba059d8ac184a93039e3c917802362a,
    0x12460e0025c09003fc5e013f028016702002ce16006a00f9b8f80972e4060cb9a2eb09081e0304875a48f1a00b3c1100cf4a001d7814032d05802c82e003303001ee02a71c10266e3e01cdc7c00018304802aa05aedd609006281049cc869f46d01801fe11002ac0fa7af0480519058047c19556bc10012e82b27be02002fe21c9cfc2e0093908033c0e4bbd80e002b4305a32028016701809be31cbe784e00c605402e40d8028c0e009303e029f034047e120067e36fc7080efa36808664c06002d22900a2010012d0ea71c101802561100d1c0f52a6014047f058061e1900a9c5f83c782803af023e8da017d1b40000b3808e24605803081901c281e5a150ab27be018027e06008f020004684801671580cb419005941002c482802e601802ce010059c0138e0809a60b1d803860950a0850021586954ea120039c1600b6c6160f184805bc05807d4090041c10021283403ec0a4e382019c7040193df00802870d8037e0e004b810036e06803af0180156060093c200173008015e0580512190071c1e014106aa54c0264f7c01c9ef800024e85402af1d804fc0920d3c31aba7028017c11805cc0100b980000d705401bd0580936195dbac1000e2074021809fe384060199c4001d780801e805807b809008b05e010e8e802ec098068e06004e820009f814043a06009301e0091030019682802a4218075e0100ebc0000d401572e405804ba098983430015502aa54c018011e11007fc8e0047896956c06168c809009681e028c828010f1980216166d1bc2e0084854011d0e4ec560e00ffc70003f0e80c480a0039211005940e005581401e9160011a19cbcbc1e01578aa656d09806581100a98a152a600985ad0de0f1e09004e43001bf06a44ff1192898160041c0e8a1784802e316584840e0070c10023f828013f0254a9801a953001f8e1014664c0580b120900fa810712302801a8022ab5e0600a8c2001a3815c79805801be3900498312ef6034012f09ce30811a16302e021314a74ee0e6cf5a0e002bc3e00a3034056b11805ce115dbac0e028584a351f160017819009f81002de02800ab020051006d458c4001d6855965b0db4c8c1900a1c7e015f8e8013f01f09cc16003fc2000ae09401e7066ae9c0900f701000af02801a8018060c11003bc818fe705403c90d80a1019,
    0x33d10003fe02004b81600e207802e60400cb41a9c61027b7ce818007e2810754150097418005e8e403c60c008fe0d00b9c2600ff80401ff0048c58022d19018005e9240328079c48c0de5f304997978448121138020c025dbac1601ed0f803af0400d901a001fc892316006462c000068805ddfb098014306407290c005121a387a80800830040106000065605c1e3c19c3f60a64e0c1400b780dd3d7826025701803491069fba220046c76009f82404272f803140a0183008003f898016703801fe12016241800d4024b34d07aab5e0a004a028013f85ac2420800a16355cf3058021d038018414000fefd01118099b8f81a71c103edf3a05655b45801278e6a54c040037a0d387a806d2c6119571b3bae9d235616b43800558261d5f0f805100a00d1008018508727be0380256120070c17130686403a80c002122a0183006bbc504402e6039edb41500fa8160093a3921010c2e5c80d0179848011684402480b9c3d40200db839f8e10265dec07802ca0a0111806f0e0859560e080095c05005bc7601a38240146078013e1aa5c242870f5004e1ea0000c1802009f816009c865c4260f8020e0a00d100600be058070a0800bb85500aa818029f03b97bc1c0025c0a00cac060306004060c000088c0200f701601cc06402a20c007524a00bb0280084858025d200087a1500f2438009306402e30c0cc980d014988802230040446000068802009741600ad878013f042edd60a50f38284a9304402e32b80656022d1901600f383801a8040055a1ddbe740601a20040344000093e32011fc1800c502401bf0780a101a002a8860195804032b00009d8323891818aad7824051d0fc9e541d995b428009d0455348203e8da05c1e3c177fcf86400ab04006fe6dcdc7c0800e40464cef106df3a0255e2c3602c78a402ba1c0013c1a010e48601d781b84e60b802ce050162416014402400aa0c004183d012b807b7ce8076f9d00006581200434360174067f1c204005da3d004bc28005e844025a084e38205005781800e6124034704003860a49924498fe705a46ab0b804941220ab85600b282421e607807d40acdc7c06023489b2f2f080095c02006f41800e687a762b07808740d7d1b4080232884015a10005cc05d5d3816008382401eb0f8011e1a00f1c46025700404ae00005ce12,
    0x1765c1180a4e06918b00e421700a16ac16004b81e007383138e082800bd09801be010037c00005f088008d0d803ce2e0183011130686802e70a1085c01210b80001430d4008c0e0095c09010b45193df028312801c99de21009fc2e324f054018a06007501901118100173028067c0180230260079c20012d04955af062420219cbe785000e183401ed020013821387a060c1d6014014c15e6e3e0900d101001f50374f5e0a0033e2601094201894008013f05805540e00cac1001d7829656f0200cba21012742e033e00801a80580a320e008783e01cc06800ac1206250010c4a0000293815a6460da8504290097c50013f03400ff0980cf801019f00001f4048016c2600544190042c304abf87401ed01c8c5806087192e595481400ab05805c619dbe741001ee0348161120020c06387a80e01b78d5578b0e3e8da09007343e01978e9656f0180d8e46a44846000f28480107061c48c0e251303152a6028012b09d848411018300e00f680bf1c205802ce0901720505a3203400aa020048e262cd34200276a1403470580a8c2e006241e01718b4052702003da01007b400b2b780804cd3dce38209012b810004e8f404890a6cf5a11008706000ff81576eb0600c121e010e81f83c783583ac01acade01595bc01f8808d4f3450e64f7c0938d189e02c387401ab11806862600cac0f2316016364c15805cc09cdc7c1002c483400aa01aac1c110070c400083014008f0d8037a0e005b851933407405270180bd421977b020c1d600801480e003d00e0070c5000e507403c3099c3d406005182132b6854018a058075e0991aac3001d3868b2a901b07580160eb000005500955af05ae5c80e0199c90009f82801ff0200c1806c7f382e029380893990d8c89e29017683e00d402800ce198015401002a80000f410801c30604208297d1b41001ee936462c0200a4e010149c0059548080288058019819819b430011f0680106020038e11014a02e009d048044d15e3e9e1e0059c10005582801c90996552012caa40000e4048f3cc4654a9809017a43e015503401ff018065606006fc2010b30540165058cc980e9c70410028c83644ff1212bbc16009b06070f5014008e15b8f300ec9cfc31f8e102a462c01f2e7a26cdc7c0e005e84801070580e3619c9ef81001a3828010601c1d9821,
    0x1ed040027e0d0071c2706c78060d8f00005ce1500b981800b2838b46407803500d002f4280096004012c00008bc0501334560085865656f040025e2d0112c08f27601802832b80c3a02012b8160083839e1c10c1c3d40a93fa406009405801bd080060c1500ebc18009703b078f07801560d013a046030e804061d0069ebc150139c7600ff824017c0c00c180a5ca8808034c018067c038037e12cdc7c16019e078058907802901d0043c08005f85972e40849fd2020023c39231602583ac040088c0a0112c06006f818007f1380a360500798f8008302402e60f8068e0d011780927f48064fe9000ca3e1500fa859168f92400aa04006880a003fc2800f3846552e13c6bba25a953018ba97878052704006560a5ca88074b84858043d0b808960200e9c37c273067574e078015e3d0043c06021284401ed038013c527d1b4160236124b2a90468edc1a001bc480225804044b00043cc12011bc76e24707803430f8041a3a01178060176059656f03ae544020059c172355864032d07edf3a0a0146c081894018654c138021e02008f83600e183802aa07803140d0033428b95100572a200001be059c7041601f5038051907aab5e0d0092c480087804010f00008bc02008747609a40671fce0c0050e1d793b00809d308404860b8049c22c9ef81670f502401ff040023e2d008b426022f004045e00002544500b9816013f03af79f1c0095c0a0146c0659a68440249186cf5a12004fc180306026462c0400b1e2a01a600800478d800aa03805b435006a01801ee03801060400e361a00f0c2800f6818052703809085500ebc160223024022a0c66e3e0a793b006009785801680800a36020041856012e839964b1c003863a210b808b2b7818b2a90380cf805002ac1801a202405bc078020e0d0093c26028d804051b0000e141200a24360195824042c240025c0d01a60072ef6046956c083c9d802391b037ebf5864015e078050c1a193b44800a304404ea483c91a22fc7081983c783807b91fb0b5a1d0037c06f276005e4ec00002c862a953016039486401bd07be8da0a210b806c1d601800ef1b80d300200afc77b7ce82401e8079069e1a0c4a00841d505801ff03803da05004b456025fa6402a20f802ce0a019f008034c004069800001be020078c360234078e1ea04005563a,
    0xe1ea0654a980e5ca881002120a8014609baeb006018740e021d04b476e0d8050e1e0043c11c27306a2d2f199c48c11002fc2e0151808060c0600d3009006281e005e8e8023d01a4c9226009f8200297008043c158023419011781000f682b012502005460100a8c0000b5014044606001be09010f431235586822860200a5c01014b80000e681401ff059085c0900e68d0b2b782801ef020ca3e16a5c242e011e808034406004be2900a201e036e074025a0a41b1e0600974200141916462c058075a190077c5000b383401bf098047a01008f4019a42014010605c6a3e2e00d3051033686b0125018037a110112c0eebac01402af1663f9c190146c1138e0834228601803d0110117440012c088071b0d8027e0e9d3b83ec1d602801ef0180c3a06c1e3c2002138cb6f9d0606250090041c1f93df03401cd022e5c8115ca880f809280802890e00cf809793b01000550280607118031c210043c0e1143008e46c0e002ce19011a03e02938280129326024a01c04940000f7808049b0e001560e009703e00d58f4033e018450c0108a180106c781402860d8038e3e01a60105954828016a01803de01007bc00009601404ae0648e742e00e6c3febf586801cd018041c1600a7c6000ad1167759167e3840e0037c116bff8b5778a0a0cc9811d5d3820019f008e1ea05803da09210b810039486ac24209808960600d0c4e00b500b371f06007921e002b07000460773484018067c0100cf80000e6808060c05acade0993ca83e10820a9d75801802d401005a800018710802440ddcfbe19015705000ff82a0d8f020039a01007340001d18d4044605801382e006b850010c168012c020021e0601464219a4200891220e1674a1e0070c1f231602805ae1180746b6793b00eebac0080344058039c190c4a0100083029560e09e690801cd2100000be094032b05b075809019f01001d4068061d023aeb00175d600000e485401390daab5e0e0181c70908086a0d8f01803121101a600e02258140167060015409009f81e007faa8012c01802d011389182000d788803980d80a4e09009fc30da37868013a0a00874110037c0f2ef604b6f9d05805100e00f701e02230f64fe9020038621210b80f06c780805da1e1655209018243e0086874061d0180a3606016f020009600b27be061c5ce39,
    0x2a30380a3212007b41801bf07801ef04008960ad9cb8060151858052e038028c05c9cfc37b7ce83802180c0020c0d0049c06007f8c40347080099e3201a6016016d16403af0780a501a010e82602cf058008d0b8024e22017b05906c78240284142e5440a006bc4708b0818023d03ece5c020037c160096024033e040021e0aa55b026028501ac1e30b8024e02210b81601720f8016a040011a1d9d53407b397007672e00008ce05006a838025703801cd04008bc0a0023006009380401270065e5e1560eb018030e826656d0c0013e1d0051808013f0452247180019a05009103800b787aa54c07922441d38730680095858018a084ea9a02002a8199b8f83b348404001982d3957846015181b01250380118020149c184aef065d75804009342d00790073aa6806754d00489be550c4a01727f4824012f0c1c3d40d0199c460046004008c00422c205019f016abc5878006f1780a360a00518065a3204402880800a1405004e438013e0a402a50c00c180d0162848011e818012713803c80200ea036008687821660c0039c1a003340802ed0840285102e5c8124840436022582405870fbc9d80a9d8ac2800f200401e4000028c0200498390b340ba0d8f040063e2d010942601e1858016a038045a156d1bc3600b3838012c04006880d0119c0600a30040146000054605007b416b951024013f0780d300a845840802f4884012e0800a5c05019f076008782401a807d5d921a0033407809281802e6100049625595bc16013f864061d04001be0abbf3c08114301b348403808ce020041818022f02757cd0f9085c0ad9eb42800f7819d758038047a05004b458017303800ab07edf3a0de7e30a602338040467000019a02a16303602a78b9752f0f802161a8458406019605a453e2392a4c1500ba038024e8664fe904002ce2d0142806006680400cd00006922260eb01601d783bf1c207e1ebe3dbbf3c06019f01801c4100274c220046058f0e0864034707928981a01c282800b5018649e0bc22c202002a816028d82403da1f862500a00b384800e681a0d8f0380a14020149c1600be064044b0400cf80a008f40908b08061161005df9e0200e9c380056924f6da0c1ce743d00a8c060285004050a00003de052caa416f27602401071466e3e0d014b80777e7806efcf00002d012,
    0x32d0992c9a01259340001b601572a206422c20900790104aef06802aa0980386060059c2001a1814010f0600a14090037451809282803ee01804b416d9cb80f73740d521010e5df9e0900518101143028043a0a6ef1a060049c0ed35508a0d8f058025e19005203e00f7828b48f0265e5e16004ac2f47350d4012c05803be2900d101e1894036956c0a67e1e06c9ef82001f70080527158054a1900cac1e033e03403d8027e3841100b982000df85400bc1e0054609c09089f7fcf874036c02007dc0100fb80000e1848061d0580a5c090119c10019f0280343020038c46002300e0084016aec90d803fe0e0046c7000b5028b48f018068e3100ebc2000e1814051b060025a59003341000e682805bc09803ca165d5b88f0eaf88a858c0e0047a09450bc30013f86803d8018078e2600a886fbbc68164fe9058020c0e01ea07e00f6834036c01ece5c06007900e5a47809e4ec0600ab42e01228919a420280343018024e06011f84f9f87814644f158064c298458410ebac02801bd099691e012d23c0001ec008210415800fc2e0142810024e8680108022ab5e11a95302001b6008044b05809184ebbf3c1000d706801c302007b00100f600001a180802ef2e6024a0900cfc70f0e0868007e01806d80100db001612105400df060450c09cdc7c1e03348b7778d02006860100d0c01138588972a205803de0924e309ec1d60364cef118084a310119c0f83c7848010f05808561e00a8c1106c78280108018049e16694b480003f00b3ecf2d807d819014b810009602801c301802ca11003340e0093814045e059c3d40e0023c500293834024d19800fc01001f800028e88801c31d8067c092d6305e0187877778d018020e119c6102e008400800cc0e002d409008f410030e829c798098028c0600b9c2e00e18083128060039a09616b43e008d06b3f0f01802100100420013aa6814067c060088c0e0059c1e01438a8017f1200386010070c01bbc680800ad0e7e7481e002fc312f2526b672e022edd611bbf3c0e0084088051b05e6908099c7041f27f48280127026ef1a01dde34019f8780a066d0dbaeb0090090c7e01d686805ae12008ce06002ac20019684b4edf158189019c04941000ff83413461a67e1e01cfc3c0000f2015e4ec05902422908a18118fe706a5dec0a0019a06,
    0xcd0c001180a0086c06a1a2104028250002d015845841601420a403d80400c3a0da15600801d180403a300008741501428179f87824036c04002fc1a01464296ff789803e80b8027e12bbf3c16f276038034304002b84d004204600e201803ee0380436020127436003f8a406dc0f803c80af3fac68008f81a44ff1380cb05200cf81800f78f802820fc9fd20d0181806010d804021b001649805005a818034c03983ac078028c0aa1560064b2681801e718001561200a8c160285864007e0400af82d389182801cd884060c080084c05014b816006f83800aa07802de3d00d0c6938e0845778a0b80c0c02e139839b397024052707808960d0070c26015688404460850ab002cd210180093824010804004fe5da59a80603030040606000068e12008f41632a60a401c304008ce0a007b44942ac006855800003880591aac38036407801c90c2e5440d2c9300801cd09803d8038023e05d5b3c56324f067778d040019a0a009f82601f7018036c03d2cd40200468373aa6824037e0f80e361d010980801d784403430392c9a0504d203800460273f0f04008bc0d00f70274b35006966a000084a15819b438033e03b56bf1f8020e3d01ea8090ae709b6f9d08005bc25c04941693330a401ff07c22c20a2c93007b3d6858b3a510003141208a1816004616402e70c00a140a00710080037898007e03aab5e12007bc1600f2026462c07ddf9e0a0109806010c0d8013a0b8027442c7f383600578a4010607818901a0041c685a4781801c80b9649802018741800a302403060c00a360d01ea8060304884010803807dc052cf185600f683b672e041069e1d19578865926004b24c000084c0200cf8174b84864012704005460a007100601b601800bd0b9669a15005a816b2b7838057a1f80a5c0a0047c06021300404260000f54020073416010c0661283140090c1a0117c480142884028f1b8029e2201ca4380233824651f0c44c1a1d259340603d500407aa000038802010f058005e07a754d040047a0a002ac6600e385802a30b8023e02cd210160066824008c04005743a00fb80800e200401c4001691e0575d6016c1d6038055b14001be0dd458c48008f804011f0012c9a0250a08560284078e1ea079085c0d0093848009f845f46d08007b00500ba456005503b5f2e178055e2d,
    0x3778d058038809a59a8100151834033d12007960100f2c00010d00801e4060023e090078c3e0297034008d01803980100730019b8f84b3f0f058011e19011781e5a47828016b6200434010086800014288801460612c9a09008b430324f068030a020075631c5d7c4f38f18ca0e4d158039219cc4849001ec028009c021cc1851004f86e004680803ad0e0065819008f03001b602801a8099c5ca06007b4207123054644f161069e1e244883e01a18292283020011a01002340003360c8043d0dc1b1e0e2c930104ab78f40498118074606a15600fb78f014046706002580e0146c1e01e3074030a01e4cd021004344002de057672e05ce308190109810005f868009c018039421b09082e00b3848012705807dc092549830003f02803ea0a1c3d411007104ed2d601401670e00c3a0e01ea81011430352283018043606a59a80e0185008022a0e043c829014203e00f783403470980c181160eb020004e008025c2e0060c1900710100084028027e0a006140100c28007172816754d05e9ebc190047c1000e182b6f1e02001380100270009141808008c05c9fd20e002783e010c06803dc0a00650160149c2001d1816efcf06007301e2593411bbc6828056811a45060148a0c00f3840ca8f091d9691e09210b81e00b5035a5ac0250ab0062caa42001d784804280d8ca3e19006307f9f87828b4640a00154512c9300e008514801e405807b009002b4b090808776f1e01802cc2100b9040010d81402a306006d809006a07e00848b4e2e5021669a16010980e0095888014605806860900a8c319a42037078f0a52cd406011f060332605401ce0e2e5440e0153450ebac035a5ac0180f722101ea80fb78f008f2a72e0021e0e00fb81102c78f4028809a448e31007fc2152a6048023d060091219019f01e01510764cef126de3c01dbc7800030301401c616000fc09003fc31b397028e2e50180394560047c0ed2d6008046705802184e0047c5e0093828021b020095c110041820012e90aaec90e72e7a295cd3850015286803a301b4b5801696b00000879c800cd058021009015e85106c78340107099649806009682e717280891614d8038609004ac300096034012e09e6e3e11001bc614b350170125060074e1e2d23c113aa6828015a121c5ca0138b940001d18082286066ef1a09,
    0x236cb1b90b8c050071016006683a762b0c005ce1a691a40601b5004036a00003fe120047c1601278652283044aa5c2a00a3006023f858053e0b8038e0200db0187172824019f3fece5c0d00638487123058008d03c2d780525934169080878033e07d2cd40acdc7c2600e380401c700348d202008603601d1824016a07e9ebc1a0163406033e044014a10005180200bb036028503801cd0780cce4addc3806d234805a469000011e35009189777e783b67ad0c0ca982a002bc060146004028c000071a52001f8185a150b802e80fcea9a0d005a46600e601804250b80b1a022577838010d827348407801180d002ac28010d018045e086ee1c020070c96005e8676f1e04003883d85af00802c6804058d000015e0200fb8160151838010a37964980a00b6407bb87007770e000073a450070c180297038070a0c002d22d2171806005780400af00004fc1501d647858f08a5a5ac040084c0a00d1c280046819228303808d022dde3418030302401661c004901d9c7042602070c4042b10005b202004bc3742ac0261d4f1f80f540a85af0079b878c4051b0810b8c02cfc3c1802cf064e2e5040015e2ac9ef826016c80402d900003980500a94360055078012c07803880a00b982642e300485c60000434052d23c16007f86403a3040023e0ac5f7848c1d6045e4ec0842d7802009fc394b3502405e6140093a3a00734463326058006f139cabc2500f6016019f8e4061d0792c9a0a00ebc270b5e00616bc00006881200db0178092838030f0f803ca3af8a9808004e01b6f1e038011a0500d0c161143038021b040019a0d00f2c08cb2d8865dec0b80b1215d9cb81800f7838025a0c5ef3e3a0073008914181800df080068e320049c1800668664fe9078020e2a008680801e4885a5ac03805b0357870438006607b2f2f0c2285e1a01474c7a7ee89803ac206df3a12001f816592602406c80fc22c20df8a98077787a58037e10003c642005f038019f038060604007dc0a00f2c060126944e2e503eae9c159d5341802130268558045df9e0d007300600c485802bf3b8061405004201600e6838049b0f80a161a008680600ff84403a303fc54c020070c1603d502402e41fddfdc6a004b828021d058312808007960201564b6006e8a572a207809146a0176847f153007e2a6000039802,
    0x2c1012180c3a110071c0e01e200a966a06002100e00b6410aac3074e668018038656016f02e421704ac1e30d803860e2171810018502b060901807880100f10000153814e2e505fc54c09d1db83e004e02801ff0980ab85600a300e009f85404890d8079609fc4047001f703404e501c9fd211c049420733400803a305803980985af010914182a462c09803861608a18218304809a69a1d804340993f247e02cf068012f019ccd001399a000aa1608800cc1d8017c390119c1e01238a8040e01e0c1201c1824000272808b24c060027c4900fa85e007f869566d1a0089611002bc0e033e048021b058038e19003341e00d707402a702009ca01013940000978080426060011a092cd3430f0e0875f46d0a0038e0600cf8200207008006f158020e3e00f1c505a47837af9c120025e01004bc0001a385407aa06003183901c6c3e009586801e9018081c0101038000057894e24515ece5c0e845841fb78f0280498120051806217180fe7f58d40606058024e0e014281e01b603402a701808bc11199302e00f684a855805804b419bbf3c1e01a183402e611e4e5e36cd2102000f4808b3471e026901ef8a9810d2d6028e1ea0980b1a0685af00eb2b7848964d06006140900f2c1001a61770f7f02003d201007a4000153808050b0d80138090073010008d074060c098015e06244884000e3816966a05801180e0086810717282a2648018054e0100a9c00aad7854f6da0e2450609014b81e01e186804460980a361100434a0d234814812115e4e7e1e006a83e01d182801c4118260c31002f04001460171f8e2d80b1c39007985e00840370f7f01805b2068363c21132400aae0a26003c80e002341000e1834032b0990b8c06004b020005504803ee060078c1e006fc300047868043a31c4c9001899200002c68170fee158028c0e00c7c5e010d82801c7020013876010e82f87bf808b24c05aef14190142c7000e486aa54c0a42d78060187420005781401280d8045a19005f0519f87834036a01e1efe01c3dfc000083854042605ede3c09004e43e00b3874028c02001be1100f2c0e0097054016c2d8047819c04941e012506bb78c119085c11007300e00838d407aa05808ce0e00c2810030302801c701805c821008680e01b5008b48f0634b5809002701142ac028058d020049846,
    0x3d8078015e0a0023c08029704401c30b803d805004ac37227f8a4036c07b2dd42a00b9c8600d405a754d08002720548a0c1803d503801e904004360d00a88065a8e904e66803f1fd802f8a98170ab78bb273f0f80c9a3d39d680797d701b06090380c3a1200f2c1601b502402a704005b20a0c59807c7f60078fec000075e350073016008f83806471f90b8c0a0023c0632ee81804e5038054402008681601d6878007e078024e2a0041828004f08401e4081ceb402499985600e3827d7eb0f80c0c0d007b008015100402a200062cc0200e78992ef6064664c0c42d780a004e40873ad004e75a000011e0200f0c36d234826264804008482d0c4a02618b3004316600003c6450023416014602401c307807d01a019f0260047804008f00002ce151927838029407b6306140087a1d004744600f784401261065f5c05004307600b387b0f7f0452cd40d007b006733401b078f0bce38215696b01802c682400df1c003ca1a004e407830481801e9038cbba05004a039bb870273f0f078031e2a0056c48007fcd805890bae544120072436005782402581f803d82d0061066027281802a703803d80238b941800df86403a80faef141a007b42600b5046ff9f10002720200c281601978a4036a040045a1a9d3b84600f600401ec00008bc1200270178f9f8e401680c0090c1d0179806009c8040139000075e15009b0d6016c824043a0c7c54c0a019b066014405a1161080024e2548a0c1642e302401c704007960a19774099a420462648039ccd00500b9c365a4783b672e07803980a0097046ebac046efcf0800bcc020086c199f4f9e5a46904004340a00d102800b2858032d0b804982500860390b5e024028c0400f540dcbeb80602f300405e600009ca0500c183601b603800bf1792a4c1a0073448008385805190bd4a9815d3d783601a183a858c0f803880d1977406015381802a3080025e0550f38384a4d8e4058d040011a0a0149c26036e084052e0865f5c0201818196121067770e04002741a399a00906c7844012f18006dc22dbc7817576487800af0412c9a0d00f100797d70072fae000cbba021947c36003f038036f1c042082d79c206600ad198023d0800d301200610b9b3d686400aa0f803181d013940832ee80465dd0032cb622696b01693248a401e4078017a1a,
    0x8f0e65f5c0900f7030020702a852d018087e06e3fb00e59ed81402d90638f3019006b49091d20e806ca01ece5c11005b0ce00ff85485c6060cbba09007b010005f874012c098024e11fc7082e0151848032c0e34b580e004e4100046834842e0a008d40600a880f4296808036a059e74a2e8db2c710ade2e8040f01807d83639d680e036500a16bc060078809007383e00f4828061d09d0a5a01a14b40000c4908022d0d9c5ca0e2c9301e00df869965b1180d940101b2800011e84801c7058038829d1bbc5e0153828b3db02001181100db0200207808023c0d807460e0179810010c07403c9118028c6100d0c20021f815a469059ccd009016b0700176075758e018081e010103c000142908028c05e0c120901ea81e0185034067c0a71fd806006282e00a789403060e0087419009203e004e034060912003c811556bc2e0235014024f0d809ca09007101f1324028b3db01805cc16001f820bac7008058d05d2ad819cbeb8109141834044b098054406007b00e114304b770e058025e090042c3f3b15868957f11aeb1c015d6380000f784800af058081c09197741187bf828043f02062cc06004202059ed80be2a6062ab0c1e00cb43000e18f572a2098011e060070c20030605403cb0600c0c0e00aa8316121068010f09967b6012cf6c0002a30c801cc0650ab00e00f10100097874046a02008ce11dde3421c7f601402d90580a7c1900a2c5e03250e8045e098093621017980e00b504885c605803d20901030de01b5028043f018019a11cfc3c2000e684804eb15803d6390057451b78f034124611d4a9816002b440015101404890e0054e09399a01001a30b4058711800fc262caa88073ad01616bc05803ce19c18241000e3828046a01803d8065dbac2e021f80802a30d8035c1e0123050d2d60372668118027206cbeb80e0047814007f158084a190139410d23482b8fec020087e01010fc01b7ce854059e0d801ba89016f030014602805270a5df9e11197740e0235008020e0e44c9009004bc107172834029f198013e21d9cb820008688800ff0d80650190103810013d0f402a202008d401011a8019b878c80c2926164980e2d23c1e02c6828e75a0200bcc0600f100e010fa88030a0661efe09006f431bb8702b8fec01805461100a0c8f06c7848009c060084c0e,
    0x24cef1380c8e05cbeb81602350252283078038e0d084100600bf004017e00001be1500a089987b78b8027f0f808741a8363c2802ad01a852d039085c1519774160097878b3db04348d20d0072c08004601806ca0380574029d8ac36009e0a405ae14005180d50a3c06003f0c784e610042080200a9c180152878018a0c46bba2a00e2006015d00402ba006ce5c1200f1017aba706555af0c003d80a010a406108200421040070eda05b090837f15303801ae0f802720a0191c0800ce10727be0ba851e02002f439c7f6025e1c10feee1c0d0072c06014308402e60b80710020063c5600e603b6f1e078015e0d008f426a147805428f000085202399a016010d038017c0f80a7c1a006700601c400403880000ab405c1824160151024043f04004be2d01338060214804042900003960200a8c3873ad025a5ac0780bcc0a0191c07429681805d91380a1022013941618b302431061c005b20de1db40800e580401cb00003380201678380047824046a0410b8c0d0112c2801a1844b3db038099c02004bc16023f864e2e507805464ad3bbc0800ce004019c0000c8e0201038167123064011a0f8084a1a0059008026700404ce0000338520156c56005f8e403a307e5f5c0a015680803238040647000028c1200da81832278b976eb0c2285e1de1db406003f04403c610002b6250077c5802de06402de140cbba0a4891c66019585801c40828b12550071c3601f607803ad0f8077e3dd3bbc060087ac4011f0850a5a05007a41600f60278fec04002da4a0059006bac701807291070eda020033438009c8271fce0f807880a015680600e1844043f03808ce1200a9c1600de866efbf17803862d0023007c3b6807876d0069dde0200a3018914183802a2041669a1a004a88859ed818066713802c8020067c5600b38e4e75a04002d62a008b069a7778074eef0000ab4020096836b9720643166041ccd00a00c780600b20040164000011802016341802f3024008f0460c120aa14b40802ad004055a0016552158992016008692492ef1c7c54c0d01b28080046004008c00422c212002bc180624078010917809ca0a793b02800b209803ee080063c020181c7632768a4027e0c003980d0027886017408401c3185df9e12c3dfc17c3f60ba966a078025e0a0103c08018f004031e0048b5a35,
    0x183c80180e522100eb44106c7854046a0580510190133810028c86aefcf0a004361100ae80e49a5008070a0e2285e1e0191c113b05928031d02005b836084100e012301401ec060063c093db683ebac702803c321926940124d2800c1e4008013906002ca1985af01f8304834035a026bf5a3600c2820030e85404250d9eaba2e00ebc30023f86802a30a307900160f20000094814016c2e0020e190163c5e59ed828052e0a00c0c1100e200e01f704801c70e0025c1900c28500066874031d01802fc06010a40e003f8178fec05806d40ee1db4100097834012709a420221007b86127f485405e60650a5a09010f43e0207034035a01803c8410072c0e024c114054d1580d9409d3bbc1040b08aa365c02368de2100a908e018e80802a2058038e0e005901000af06806dc118057406006700f1a8f8c8e75a058c93c1e015681001440e80129020063a0100c740001ad0083166058081e09002301000de868008c0980544210191c0e5a47848008f05805180e7923450021f828024601806b40100d6800017190b2f2f0e002501ef8a981e01411b6365c01a851e06dbc782000bf01465dd06001be3900c7810015383422860a00710060078c6e01b604801642600b1a0e007301e023502801290180852060073840012300803e80e2eb1c09008681e013e0b4b3a5121649811696b0211b2e00803c4060015e0e0046c7e00e4874007f018048c010091800015d01401460d8013e79010a03e0196074957f1246cb8018d97000009480801ec05967b609004fc311324034033e0a0033806d3bbc0e003f048013905804fc19a14b4103326068017e020025201004a400003f808e66806005b20e01b2810e3cc06801cd0a00c8e06015680ea14781706090610b8c0e0181c51c7f6028046709800fe01001fc0001c4014022d0e005d81e002ac30017387404251a0023e1100abc60021481404e506004ba190103c10004792802ba024848431cdc7c2e014488805e605c2d780e0043c700151028017e0192c9a1100c780e00e5814012f060078639fc7083073ad02805871200ad026006184e024d888040e060087e0900c281e18b3028016f11f0eda06251304000ce014019e15e0f1e19002701e0047829428f02003fe1600ebcae00bf008024f0e5bfde295d6381000c486802ba01e9dde06,
    0xbf0faedd61acfc3c28008400401080010382050063c58004787801e907803960a2593426005680400ad0048abc02006f436007f9a6b58b1c0051e3a013bc06004684400af08582c60500c781752a606402a707803380a009240922af006455e000054615006a05600bf0240246040099c0a0126c46014610403191800436125cb903602e40ba365c0400c8e0ae3d7408014101a5eca2b809de02977b03832ee83802180f862cc0d00b7c86019f0c402d9086adbe0500518391b658e40129040011e0d0083006027780404ef000047a1500924b6015d026264807803861a00924064a26084031d03aea5e25a14b4161082024007f04007d41ab058c0849a5019656f0b80c0c1201b281601411f802bf1f8045a1de3d7406004e044035a038041802010fc1800b70bb0f7f07f0eda0a0121ca6c1e401801071b804920271e6036a1478276f9d0c004fc1a20704060106004020c0000bba520103c1601c402401ec4c69dde0a5973806012480402490071eba02011a818021482404be1c002c80ab058c07c27308583ac0bd2cd412004605801860b801af1400ab40a2d23c27c7ae8078f5d001038202012747800e5824036a07801180a002f046022e89a365c03acb9c020067c580055864017e04168c81a00f602640e080481c100582c6025d6381600ce02402a50faa8902ad5b7c06b2e700565ce00001fec5005ac56026702401c7078063c0a00d0c2760b1806c16300307900500624360323827371f0c00bcc0d00a080801ad018007f03802d4152cf6c1601a386402ba04003901d00d1ce6028d85be2a6086adbe02010e837a7ee8a421040400b121a0027846016e09803cb08004882200e9878024487883aa0f80ab82d001f827ab6f80756df000084c1200a881800f4838017e0f8017a1d24d2808f276058021a08669081539d6818028c0f9428f0450a5a0a00a0806012301801ff0b80f54120c59819c3b682403880400d940a60f20091b2e01801c3138063a050023c1800960a40429040cbba0d0070c26034c05a462c0b8038812d9eb439a77782401670c005461d0023c460094818017e038050402010fc1600b202401cb040081e0a24d2806006f8580164138073022014f83602ad02671c10c007880d8458428014100402820012c9a1255838380046024019c04005541a]
  let row := fun (j i : ℕ) =>
    ok (1486749 + j * 250 + i) ((blocks.getD j 0) >>> (27 * i))
  have verified : run 80 (fun j => run 250 (row j)) = true := by decide +kernel
  let j := (n - 1486749) / 250
  let i := (n - 1486749) % 250
  have hj : j < 80 := by unfold j; omega
  have hi : i < 250 := by unfold i; omega
  have h := sound 250 (row j) (sound 80 (fun z => run 250 (row z)) verified j hj) i hi
  unfold row at h
  rw [show 1486749 + j * 250 + i = n by unfold i j; omega] at h
  exact decode _ h

-- If there is no small auxiliary root, rule out simultaneous primality
-- at all the quotients with the powers of two and thirteen removed.
def H1 : Prop :=
  ∀ n : ℕ, 1506748 < n →
    (∀ y : ℕ, 104 * n + 121 ≠ y ^ 2) →
    (∀ y : ℕ, 5 ≤ y → 26 * y ^ 4 ≤ n → ¬ y ^ 2 ∣ 104 * n + 121) →
    (∀ p r : ℕ, p.Prime → p ^ 4 ≤ 16 * n → Nat.ModEq p (polygonal r) n →
      p = 2 ∨ p = 13) →
    (∀ a b e : ℕ, 3 ≤ a → e < 2 →
      let m := 2 ^ a * 13 ^ b
      26 * m ^ 2 ≤ n → n < 104 * m ^ 2 →
      ∃ k A q : ℕ, k < 2 * m ∧ k % 2 = e ∧ (A = 1 ∨ A = 2 ∨ A = 4) ∧
        m * (A * q) + polygonal k = n ∧ q.Prime ∧ (∑ d ∈ Nat.divisors (m * A), d) + 1 < q) →
    ∃ a b k s : ℕ, 3 ≤ a ∧ 0 < s ∧ ¬ 2 ∣ s ∧ ¬ 13 ∣ s ∧
      let m := 2 ^ a * 13 ^ b
      m * s + polygonal k = n ∧ s < ((∑ d ∈ Nat.divisors m, d) + 2) ^ 2 ∧
        (¬ s.Prime ∨ s ≤ (∑ d ∈ Nat.divisors m, d) + 1)

-- If a small auxiliary root is available, the obstruction must persist
-- for every lift of every usable square root, including composite moduli.
def H2 : Prop :=
  ∀ n : ℕ, 1506748 < n →
    (∀ y : ℕ, 104 * n + 121 ≠ y ^ 2) →
    (∀ y : ℕ, 5 ≤ y → 26 * y ^ 4 ≤ n → ¬ y ^ 2 ∣ 104 * n + 121) →
    (∃ p r : ℕ, p.Prime ∧ p ^ 4 ≤ 16 * n ∧ Nat.ModEq p (polygonal r) n ∧
      p ≠ 2 ∧ p ≠ 13) →
    (∀ a b t y e : ℕ, 3 ≤ a → 0 < t → t ≤ 2 * (2 ^ a * 13 ^ b) →
      t.Coprime 104 → Nat.ModEq t (104 * n + 121) (y ^ 2) → e < 2 →
      let m := t * (2 ^ a * 13 ^ b)
      26 * m ^ 2 ≤ n → n < 104 * m ^ 2 →
      ∃ k A q : ℕ, k < 2 * m ∧ k % 2 = e ∧ Nat.ModEq t (26 * k) (y + 11) ∧
        1 ≤ A ∧ A ≤ 7 ∧ m * (A * q) + polygonal k = n ∧ q.Prime ∧
        (∑ d ∈ Nat.divisors (m * A), d) + 1 < q ∧ 15 * m * A ^ 2 < 8 * (A * q)) →
    ∃ a b t k s : ℕ, 3 ≤ a ∧ 0 < t ∧ t ≤ 2 * (2 ^ a * 13 ^ b) ∧ 0 < s ∧
      let m := t * (2 ^ a * 13 ^ b)
      m * s + polygonal k = n ∧ s < ((∑ d ∈ Nat.divisors m, d) + 2) ^ 2 ∧
      ∀ A q : ℕ, 0 < A → A ≤ (∑ d ∈ Nat.divisors m, d) + 1 → s = A * q → q.Prime → q ≤ (∑ d ∈ Nat.divisors (m * A), d) + 1

theorem noRoughFailure (h : H1) (n : ℕ) (hn : 1506748 < n)
    (hy : ∀ y : ℕ, 104 * n + 121 ≠ y ^ 2)
    (hsq : ∀ y : ℕ, 5 ≤ y → 26 * y ^ 4 ≤ n → ¬ y ^ 2 ∣ 104 * n + 121)
    (hr : ∀ p r : ℕ, p.Prime → p ^ 4 ≤ 16 * n → Nat.ModEq p (polygonal r) n →
      p = 2 ∨ p = 13) :
    ∃ k m : ℕ, m + polygonal k = n ∧ (∃ fs : List ℕ, fs.prod = m ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := by
  by_contra bad
  specialize h n hn hy hsq hr
  have hw : ∀ a b e : ℕ, 3 ≤ a → e < 2 →
      let m := 2 ^ a * 13 ^ b
      26 * m ^ 2 ≤ n → n < 104 * m ^ 2 →
      ∃ k A q : ℕ, k < 2 * m ∧ k % 2 = e ∧ (A = 1 ∨ A = 2 ∨ A = 4) ∧
        m * (A * q) + polygonal k = n ∧ q.Prime ∧ (∑ d ∈ Nat.divisors (m * A), d) + 1 < q := by
    intro a b e ha he m hlo hhi
    have hm : 32 ≤ m := by
      by_contra! hsmall
      nlinarith only [Nat.pow_le_pow_left hsmall.le 2, hhi, hn]
    obtain ⟨k, hk, hke, hd⟩ := pivot n a b e he
    have hsig := baseSig a b ha
    obtain ⟨A, q, hA, h7, hnq, hq, hg, _⟩ :=
      windowGap hm (baseChain a b ha) hsig hlo hhi hk hd bad
    have hsmall : A * q < ((∑ d ∈ Nat.divisors m, d) + 2) ^ 2 := by
      have hl : A * q < 104 * m := by
        apply Nat.lt_of_mul_lt_mul_left (a := m)
        nlinarith only [hnq, hhi, Nat.zero_le (polygonal k)]
      change 15 * m ≤ 8 * (∑ d ∈ Nat.divisors m, d) at hsig
      have h60 : 60 ≤ (∑ d ∈ Nat.divisors m, d) := by omega
      nlinarith only [h60, Nat.mul_le_mul_right ((∑ d ∈ Nat.divisors m, d)) h60, hsig, hl]
    have hh := supportGap n m k A q (by omega) hsig hnq hA hsmall hg hr
    have h3 := hh 3 (by decide)
    have h5 := hh 5 (by decide)
    have h7' := hh 7 (by decide)
    exact ⟨k, A, q, hk, hke, by omega, hnq, hq, hg⟩
  obtain ⟨a, b, k, s, ha, hs, h2, h13, he, hb, htest⟩ := h hw
  let m := 2 ^ a * 13 ^ b
  have hm : 8 ≤ m :=
    (show 8 ≤ 2 ^ a from Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hf : ¬ (∃ fs : List ℕ, fs.prod = (m * s) ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) := fun hc => bad ⟨k, m * s, he, hc⟩
  obtain ⟨A, q, ha0, _, heq, hq, hg⟩ :=
    primeGap (by omega : 0 < m) (baseChain a b ha) hs hb hf
  rw [heq] at he hb
  have hh := supportGap n m k A q hm (baseSig a b ha) he ha0 hb hg hr
  have hA : A = 1 := by
    by_contra hne
    have hdiv : A.minFac ∣ s := heq.symm ▸ dvd_mul_of_dvd_left (Nat.minFac_dvd A) q
    rcases hh _ (Nat.minFac_prime hne) (Nat.minFac_dvd A) with h' | h'
    · exact h2 (h' ▸ hdiv)
    · exact h13 (h' ▸ hdiv)
  rw [hA, one_mul] at heq
  rw [hA, mul_one] at hg
  rw [heq] at htest
  exact htest.elim (fun hp => hp hq) hg.not_ge

theorem main : H1 → H2 → OMA.R_oeis_a373633_R1.H3 := by
  intro h1 h2 n hn
  suffices ∃ k m : ℕ, m + polygonal k = n ∧ (∃ fs : List ℕ, fs.prod = m ∧
      ∀ i (hi : i < fs.length), 0 < fs[i] ∧ fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors, d) + 1) by
    obtain ⟨k, m, he, fs, rfl, hc⟩ := this
    exact ⟨k, fs, he, hc⟩
  by_cases hb : n ≤ 1506748
  · exact firstBlock n hn hb
  by_cases hy : ∀ y : ℕ, 104 * n + 121 ≠ y ^ 2
  case neg =>
    push Not at hy
    obtain ⟨y, he⟩ := hy
    exact squareCase n y hn he
  by_cases hsq : ∀ y : ℕ, 5 ≤ y → 26 * y ^ 4 ≤ n → ¬ y ^ 2 ∣ 104 * n + 121
  case neg =>
    push Not at hsq
    obtain ⟨y, ha, hb', hd⟩ := hsq
    exact mediumSquare n y hn ha hb' hd
  by_cases hr : ∀ p r : ℕ, p.Prime → p ^ 4 ≤ 16 * n → Nat.ModEq p (polygonal r) n →
    p = 2 ∨ p = 13
  · exact noRoughFailure h1 n (by omega) hy hsq hr
  push Not at hr
  by_contra bad
  specialize h2 n (by omega) hy hsq hr
  refine Exists.elim (h2 ?_) ?_
  · intro a b t y e ha ht hfit hcop hroot he m hlo hhi
    obtain ⟨k, hk, hke, hkroot, hd⟩ := pivot_split n t y a b e he ht hcop hroot
    obtain ⟨_, hs, hc⟩ := extendedBase a b t ha ht hfit
    have hm : 32 ≤ m := by
      by_contra! hsmall
      nlinarith only [Nat.pow_le_pow_left hsmall.le 2, hhi, hn]
    obtain ⟨A, q, hw⟩ := windowGap hm hc hs hlo hhi hk hd bad
    exact ⟨k, A, q, hk, hke, hkroot, hw⟩
  · intro a hex
    obtain ⟨b, t, k, s, ha, ht, ht', hs, he, hbound, htest⟩ := hex
    obtain ⟨hm, _, hc⟩ := extendedBase a b t ha ht ht'
    obtain ⟨A, q, ha', hfit, heq, hq, hg⟩ :=
      primeGap (by omega) hc hs hbound (fun hf => bad ⟨k, _, he, hf⟩)
    exact hg.not_ge (htest A q ha' hfit heq hq)

end OMA.R_oeis_a373633_R1_H3_R1
