import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1

/-!
A supplier-chain bound for Erdős 1052. A prime t can occur in at most
one of the factors r+1, and then 2t ≤ r+1. Charging r/(r-1) against
t/(t-1) pays for the factor (r+1)/r. After cancellation we need only
bound the leaves, where r+1 has no prime divisors other than 2 and q.

Credit: @tibbar213. The balance and supplier formulation is from the
parent reduction by @cipherianable.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R2

open Finset

variable {S : Finset ℕ} {a e q p : ℕ}

/-- A prime other than 2,q occurring in the balance lies in S exactly once. -/
lemma multiplicity (hq : q.Prime) (hS : ∀ r ∈ S, Nat.Prime r ∧ r ≠ 2 ∧ r ≠ q)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p ≠ q) :
    (p ∣ 2 ^ (a + 1) * q ^ e * (∏ r ∈ S, r) → p ∈ S) ∧
    ¬ p ^ 2 ∣ 2 ^ (a + 1) * q ^ e * (∏ r ∈ S, r) := by
  have mem (T : Finset ℕ) (ht : T ⊆ S)
      (hd : p ∣ 2 ^ (a + 1) * q ^ e * (∏ r ∈ T, r)) : p ∈ T := by
    rcases hp.dvd_mul.mp hd with hd | hd
    · rcases hp.dvd_mul.mp hd with h | h
      · exact (hp2 (((Nat.dvd_prime Nat.prime_two).mp
          (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one)).elim
      · exact (hpq (((Nat.dvd_prime hq).mp (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one)).elim
    obtain ⟨r, hr, hd⟩ := (hp.prime.dvd_finsetProd_iff (fun r => r)).mp hd
    rwa [((Nat.dvd_prime (hS r (ht hr)).1).mp hd).resolve_left hp.ne_one]
  refine ⟨mem _ (Subset.refl _), fun h => ?_⟩
  have hm := mem S (Subset.refl _) ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h)
  rw [sq, ← mul_prod_erase _ (fun r => r) hm, mul_left_comm] at h
  exact (notMem_erase p S) (mem _ (erase_subset p S) ((Nat.mul_dvd_mul_iff_left hp.pos).mp h))

lemma prime_two_mod_three {n : ℕ} (h : n % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n.Prime
    · exact ⟨n, hn, h, dvd_refl n⟩
    obtain ⟨m, hmn, hm, hlt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hn
    obtain ⟨k, rfl⟩ := hmn
    have hkm : k < m * k := by
      have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
      nlinarith
    rw [Nat.mul_mod] at h
    by_cases h2 : m % 3 = 2
    · obtain ⟨p, hp, hr, hd⟩ := ih m hlt h2
      exact ⟨p, hp, hr, hd.trans (dvd_mul_right _ _)⟩
    have h3 : k % 3 = 2 := by
      have : m % 3 = 0 ∨ m % 3 = 1 := by omega
      rcases this with h0 | h1
      · simp [h0] at h
      · simpa [h1] using h
    obtain ⟨p, hp, hr, hd⟩ := ih k hkm h3
    exact ⟨p, hp, hr, hd.trans (dvd_mul_left _ _)⟩

lemma q_dvd_seed (ha : Even a) (ha5 : 5 ≤ a)
    (hs : ∀ p ∈ S, p % 3 ≠ 2)
    (hseed : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) :
    q ∣ 1 + 2 ^ a := by
  have hm : 2 ^ a ≡ 1 [MOD 3] := by
    obtain ⟨b, hb⟩ := ha
    rw [hb, ← two_mul, pow_mul]
    simpa using (Nat.ModEq.pow b (show 2 ^ 2 ≡ 1 [MOD 3] by decide))
  have h : (1 + 2 ^ a) % 3 = 2 := by
    rw [Nat.add_mod, show 2 ^ a % 3 = 1 from hm]
  obtain ⟨p, hp, hr, hd⟩ := prime_two_mod_three h
  have h2 : p ≠ 2 := by
    rintro rfl
    have ht := dvd_pow_self 2 (by omega : a ≠ 0)
    have : 2 ∣ 1 := (Nat.dvd_add_iff_left ht).mpr hd
    omega
  by_cases hq : p = q
  · exact hq ▸ hd
  exact (hs p (hseed p hp h2 hq hd) hr).elim

lemma odd_div {b : ℕ} (h : a % (2 * b) = b) :
    1 + 2 ^ b ∣ 1 + 2 ^ a := by
  have heq : a = b * (2 * (a / (2 * b)) + 1) := by
    have := Nat.mod_add_div a (2 * b)
    rw [h] at this
    exact this.symm.trans (by ring)
  conv_rhs => rw [heq, pow_mul]
  simpa using (show Odd (2 * (a / (2 * b)) + 1) from ⟨_, rfl⟩).nat_add_dvd_pow_add_pow 1 (2 ^ b)


/-- Since a is divisible by 8, the order obstruction forces 16 ∣ q-1. -/
lemma large_q (hq : q.Prime) (hn : q ≠ 2) (hr : q % 3 = 2) (h17 : q ≠ 17)
    (ha : 8 ∣ a) (hd : q ∣ 1 + 2 ^ a) : 101 ≤ q := by
  have h2 : ¬q ∣ 2 :=
    fun h => hn (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hq.ne_one)
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hq (hq.coprime_iff_not_dvd.mpr h2).symm
  have no (d : ℕ) (ho : Odd d) (ht : q - 1 ∣ 8 * d) : False := by
    have hx : q - 1 ∣ a * d := ht.trans (mul_dvd_mul_right ha d)
    obtain ⟨m, hm⟩ := hx
    have hb : 2 ^ (a * d) ≡ 1 [MOD q] := by
      rw [hm, pow_mul]
      simpa using hf.pow m
    have hc : q ∣ 1 + 2 ^ (a * d) := by
      rw [pow_mul]
      exact hd.trans (by simpa using ho.nat_add_dvd_pow_add_pow 1 (2 ^ a))
    apply h2
    rw [Nat.dvd_iff_mod_eq_zero] at hc ⊢
    exact Eq.trans ((Nat.ModEq.refl 1).add hb).symm hc
  have h16 : 16 ∣ q - 1 := by
    by_contra h
    have make (k : ℕ) (hk : k ∣ 8) (hdiv : k ∣ q - 1) (hodd : Odd ((q - 1) / k)) :
        False := by
      apply no _ hodd
      have ht := mul_dvd_mul_right hk ((q - 1) / k)
      rwa [Nat.mul_div_cancel' hdiv] at ht
    by_cases h8 : 8 ∣ q - 1
    · exact make 8 (by decide) h8 (by rw [Nat.odd_iff]; omega)
    by_cases h4 : 4 ∣ q - 1
    · exact make 4 (by decide) h4 (by rw [Nat.odd_iff]; omega)
    by_cases ht : 2 ∣ q - 1
    · exact make 2 (by decide) ht (by rw [Nat.odd_iff]; omega)
    exact make 1 (by decide) (one_dvd _) (by rw [Nat.odd_iff]; omega)
  by_contra! hc
  have : q = 65 := by omega
  subst q
  exact (by decide : ¬Nat.Prime 65) hq


/-- An integer with no prime divisors outside {2,q}. -/
lemma two_powers {n : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p = 2 ∨ p = q) :
    ∃ i j : ℕ, n = 2 ^ i * q ^ j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, 0, by simp [h1]⟩
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
    have hh := h p hp hd
    obtain ⟨m, rfl⟩ := hd
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    obtain ⟨i, j, he⟩ := ih m (by nlinarith [hp.two_le]) hm
      (fun r hr hd => h r hr (hd.trans (dvd_mul_left _ _)))
    rcases hh with rfl | rfl
    · exact ⟨i + 1, j, by rw [he, pow_succ]; ring⟩
    · exact ⟨i, j + 1, by rw [he, pow_succ]; ring⟩

/-- Among pure powers of two, after 3 and 7 we need only odd exponents ≥ 5. -/
lemma leaf_form (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h7 : p ≠ 7)
    (h : ∀ t : ℕ, t.Prime → t ∣ 1 + p → t = 2 ∨ t = q) :
    (∃ i : ℕ, 1 + p = 2 ^ (5 + 2 * i)) ∨
    (∃ i j : ℕ, 1 + p = 2 ^ (i + 1) * q ^ (j + 1)) := by
  obtain ⟨m, hm⟩ := (hp.odd_of_ne_two h2).add_one
  have he : 1 + p = 2 * m := by omega
  obtain ⟨i, j, hij⟩ := two_powers (by omega : 0 < m)
    (fun t ht hd => h t ht (he.symm ▸ hd.trans (dvd_mul_left m 2)))
  rw [hij, ← mul_assoc, ← pow_succ'] at he
  cases j with
  | succ j => exact Or.inr ⟨i, j, he⟩
  | zero =>
    simp only [pow_zero, mul_one] at he
    have odd : (i + 1) % 2 = 1 := by
      by_contra hc
      have eq : i + 1 = 2 * ((i + 1) / 2) := by omega
      have ht : 2 ^ (i + 1) ≡ 1 [MOD 3] := by
        conv_lhs => rw [eq, pow_mul]
        simpa using (Nat.ModEq.pow ((i + 1) / 2) (show 2 ^ 2 ≡ 1 [MOD 3] by decide))
      have hmod : (1 + p) % 3 = 1 := by rw [he]; exact ht
      have hd : 3 ∣ p := by omega
      exact h3 (((Nat.dvd_prime hp).mp hd).resolve_left (by decide)).symm
    have h5 : 5 ≤ i + 1 := by
      by_contra hc
      have : i = 0 ∨ i = 2 := by omega
      rcases this with rfl | rfl <;> norm_num at he <;> have := hp.two_le <;> omega
    exact Or.inl ⟨(i - 4) / 2, he.trans (congrArg (fun t : ℕ => 2 ^ t) (by omega))⟩


lemma geom_bound (x : ℝ) (hx : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    ∑ i ∈ range n, x ^ i ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith : 0 < 1 - x)]
  nlinarith [geom_sum_mul x n, pow_nonneg hx n]

lemma cover_bound {ι : Type} [DecidableEq ι] [Nonempty ι] {T : Finset ℕ} (b : ι → ℕ)
    (h : ∀ p ∈ T, ∃ i, 1 + p = b i) (C : ℝ)
    (hc : ∀ F : Finset ι, ∑ i ∈ F, 2 / (b i : ℝ) ≤ C) :
    ∑ p ∈ T, 2 / (1 + (p : ℝ)) ≤ C := by
  choose! f hf using h
  have inj : Set.InjOn f T := by
    intro x hx y hy he
    have hxy : 1 + x = 1 + y := by rw [hf x hx, hf y hy, he]
    omega
  refine le_trans ?_ (hc (T.image f))
  rw [sum_image inj]
  exact le_of_eq (sum_congr rfl (fun p hp => by rw [← hf p hp]; simp))

lemma pure_bound {T : Finset ℕ}
    (h : ∀ p ∈ T, ∃ i : ℕ, 1 + p = 2 ^ (5 + 2 * i)) :
    ∑ p ∈ T, 2 / (1 + (p : ℝ)) ≤ 1 / 12 := by
  refine cover_bound (fun i => 2 ^ (5 + 2 * i)) h _ (fun F => ?_)
  obtain ⟨n, hn⟩ := exists_nat_subset_range F
  refine le_trans (sum_le_sum_of_subset_of_nonneg hn (by intros; positivity)) ?_
  calc
    _ = (1 / 16 : ℝ) * ∑ i ∈ range n, (1 / 4 : ℝ) ^ i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      push_cast
      rw [pow_add, pow_mul, div_pow, one_pow]
      norm_num
      ring
    _ ≤ 1 / 12 := by linarith [geom_bound (1/4) (by norm_num) (by norm_num) n]

lemma mixed_bound {T : Finset ℕ} (hq : 101 ≤ q)
    (h : ∀ p ∈ T, ∃ i j : ℕ, 1 + p = 2 ^ (i + 1) * q ^ (j + 1)) :
    ∑ p ∈ T, 2 / (1 + (p : ℝ)) ≤ 1 / 50 := by
  refine cover_bound (fun z : ℕ × ℕ => 2 ^ (z.1 + 1) * q ^ (z.2 + 1))
    (fun p hp => ?_) _ (fun F => ?_)
  · obtain ⟨i, j, hij⟩ := h p hp
    exact ⟨(i, j), hij⟩
  obtain ⟨m, hm⟩ := exists_nat_subset_range (F.image Prod.fst)
  obtain ⟨n, hn⟩ := exists_nat_subset_range (F.image Prod.snd)
  have hsub : F ⊆ range m ×ˢ range n := fun z hz =>
    mem_product.mpr ⟨hm (mem_image_of_mem _ hz), hn (mem_image_of_mem _ hz)⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)) ?_
  rw [sum_product]
  have hq' : (101 : ℝ) ≤ q := by exact_mod_cast hq
  calc
    _ ≤ (∑ i ∈ range m, (1 / 2 : ℝ) ^ i) *
        ((1 / 101 : ℝ) * ∑ j ∈ range n, (1 / 101 : ℝ) ^ j) := by
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun j _ => ?_
      push_cast
      calc
        _ ≤ 2 / ((2 : ℝ) ^ (i + 1) * 101 ^ (j + 1)) := by gcongr
        _ = _ := by rw [pow_succ, pow_succ, div_pow, div_pow, one_pow, one_pow]; ring
    _ ≤ 1 / 50 := by
      have hn' := geom_bound (1/101) (by norm_num) (by norm_num) n
      have hm' := geom_bound (1/2) (by norm_num) (by norm_num) m
      exact (mul_le_mul hm' (mul_le_mul_of_nonneg_left hn' (by norm_num : (0:ℝ) ≤ 1/101))
        (by positivity) (by norm_num)).trans (by norm_num)


lemma one_sub_sum {T : Finset ℕ} {w : ℕ → ℝ}
    (h : ∀ p ∈ T, 0 ≤ w p ∧ w p ≤ 1) :
    1 - ∑ p ∈ T, w p ≤ ∏ p ∈ T, (1 - w p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    have hx' := h x (mem_insert_self _ _)
    have ht := fun p hp => h p (mem_insert_of_mem hp : p ∈ insert x T)
    rw [sum_insert hx, prod_insert hx]
    have hh := mul_le_mul_of_nonneg_left (ih ht) (sub_nonneg.mpr hx'.2)
    have hs : 0 ≤ ∑ p ∈ T, w p := sum_nonneg (fun p hp => (ht p hp).1)
    nlinarith [mul_nonneg hx'.1 hs]

/-- The 7-leaf costs at most a factor 4/3. For the rest we use the sum
of the pure and mixed geometric majorants, without any primality test. -/
lemma leaf_bound {L : Finset ℕ} (hq : 101 ≤ q)
    (hs : ∀ p ∈ L, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3)
    (hl : ∀ p ∈ L, ∀ t : ℕ, t.Prime → t ∣ 1 + p → t = 2 ∨ t = q) :
    (269 / 400 : ℝ) ≤ ∏ p ∈ L, (1 - 2 / (1 + (p : ℝ))) := by
  classical
  let P := fun p : ℕ => ∃ i : ℕ, 1 + p = 2 ^ (5 + 2 * i)
  let T := L.erase 7
  have hp := pure_bound (T := T.filter P) (fun _ hp => (mem_filter.mp hp).2)
  have hm := mixed_bound (T := T.filter (fun p => ¬P p)) hq (by
    intro p h
    obtain ⟨hp, hnp⟩ := mem_filter.mp h
    obtain ⟨h7, hL⟩ := mem_erase.mp hp
    obtain ⟨hp', h2, h3⟩ := hs p hL
    exact (leaf_form hp' h2 h3 h7 (hl p hL)).resolve_left hnp)
  have hadd := add_le_add hp hm
  rw [sum_filter_add_sum_filter_not] at hadd
  have ht : (269 / 300 : ℝ) ≤ ∏ p ∈ T, (1 - 2 / (1 + (p : ℝ))) := by
    refine le_trans (by linarith : (269 / 300 : ℝ) ≤ 1 - ∑ p ∈ T, 2 / (1 + (p : ℝ)))
      (one_sub_sum ?_)
    intro p h
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hs p (mem_of_mem_erase h)).1.two_le
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  by_cases h7 : 7 ∈ L
  · rw [← mul_prod_erase _ _ h7]
    change _ ≤ _ * ∏ p ∈ T, _
    norm_num
    linarith
  · simpa [T, erase_eq_of_notMem h7] using
      (show (269 / 400 : ℝ) ≤ ∏ p ∈ T, (1 - 2 / (1 + (p : ℝ))) by linarith)


/-- An injective assignment to one child of each nonleaf suffices.
No disjointness assumptions about the *other* children are required. -/
lemma potential {V L : Finset ℕ} (hL : L ⊆ V) (hv : ∀ p ∈ V, 2 ≤ p)
    (f : ℕ → ℕ) (hf : ∀ r ∈ V \ L, f r ∈ V ∧ 2 * f r ≤ 1 + r)
    (hinj : Set.InjOn f (V \ L : Finset ℕ)) :
    (∏ p ∈ V, (1 + (p : ℝ)) / p) * (∏ p ∈ L, (1 - 2 / (1 + (p : ℝ)))) ≤ 1 := by
  let A := fun r : ℕ => (1 + (r : ℝ)) / r
  let W := fun r : ℕ => (r : ℝ) / (r - 1 : ℝ)
  let C := fun r : ℕ => 1 - 2 / (1 + (r : ℝ))
  have h2 (r : ℕ) (hr : r ∈ V) : (2 : ℝ) ≤ r := by exact_mod_cast hv r hr
  have hW (r : ℕ) (hr : r ∈ V) : 1 ≤ W r := by
    have := h2 r hr
    exact (le_div_iff₀ (by linarith : 0 < (r : ℝ) - 1)).mpr (by linarith)
  have hpos (r : ℕ) (hr : r ∈ V) : 0 < W r := lt_of_lt_of_le zero_lt_one (hW r hr)
  have hsub : (V \ L).image f ⊆ V := by
    intro t ht
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ht
    exact (hf r hr).1
  have hcharge : (∏ r ∈ V \ L, A r * W r) ≤ ∏ r ∈ V, W r := by
    refine le_trans ?_ (prod_le_prod_of_subset_of_one_le hsub
      (fun r hr => (hpos r (hsub hr)).le) (fun r hr _ => hW r hr))
    rw [prod_image hinj]
    refine prod_le_prod (fun r hr => mul_nonneg (by unfold A; positivity)
      (hpos r (mem_sdiff.mp hr).1).le) ?_
    intro r hr
    have hr2 := h2 r (mem_sdiff.mp hr).1
    have ht2 := h2 _ (hf r hr).1
    have he : (2 : ℝ) * f r ≤ 1 + r := by exact_mod_cast (hf r hr).2
    have hpr : 0 < (r : ℝ) := by linarith
    have hpr' : 0 < (r : ℝ) - 1 := by linarith
    have hpt : 0 < (f r : ℝ) - 1 := by linarith
    unfold A W
    field_simp
    linarith
  have hl : (∏ r ∈ L, A r * W r) * (∏ r ∈ L, C r) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun r hr => ?_
    have hr2 := h2 r (hL hr)
    have hpr : 0 < (r : ℝ) := by linarith
    have hpr' : 0 < (r : ℝ) - 1 := by linarith
    unfold A W C
    field_simp
    ring
  change (∏ p ∈ V, A p) * (∏ p ∈ L, C p) ≤ 1
  apply le_of_mul_le_mul_right _ (prod_pos hpos : 0 < ∏ p ∈ V, W p)
  rw [one_mul, mul_right_comm, ← prod_mul_distrib, ← prod_sdiff hL, mul_assoc, hl, mul_one]
  exact hcharge


lemma ratio_bound (hq : 101 ≤ q) (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ q)
    (h3 : 3 ∈ S)
    (hh : ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ q → ∀ r ∈ S, t ∣ 1 + r →
      t ∈ S ∧ t ≠ 3 ∧ 2 * t ≤ 1 + r ∧ ∀ u ∈ S, t ∣ 1 + u → u = r) :
    (∏ p ∈ S, (1 + (p : ℝ)) / p) ≤ 1600 / 807 := by
  classical
  let V := S.erase 3
  let L := V.filter (fun p => ∀ t : ℕ, t.Prime → t ∣ 1 + p → t = 2 ∨ t = q)
  have hv : V ⊆ S := erase_subset _ _
  have hl : L ⊆ V := filter_subset _ _
  have hex : ∀ r ∈ V \ L, ∃ t : ℕ, t.Prime ∧ t ∣ 1 + r ∧ t ≠ 2 ∧ t ≠ q := by
    intro r hr
    obtain ⟨hr, hn⟩ := mem_sdiff.mp hr
    by_contra! h
    exact hn (mem_filter.mpr ⟨hr, fun t ht hd => or_iff_not_imp_left.mpr (h t ht hd)⟩)
  choose! f hf using hex
  have hr (r : ℕ) (hr : r ∈ V \ L) :=
    let h := hf r hr
    hh _ h.1 h.2.2.1 h.2.2.2 r (hv (mem_sdiff.mp hr).1) h.2.1
  have hc := potential hl (fun p hp => (hS p (hv hp)).1.two_le) f
    (fun r h => ⟨mem_erase.mpr ⟨(hr r h).2.1, (hr r h).1⟩, (hr r h).2.2.1⟩) (by
      intro x hx y hy hxy
      exact (hr y hy).2.2.2 x (hv (mem_sdiff.mp hx).1) (hxy ▸ (hf x hx).2.1))
  have hb := leaf_bound (L := L) hq (fun r h =>
    ⟨(hS r (hv (hl h))).1, (hS r (hv (hl h))).2.1, (mem_erase.mp (hl h)).1⟩)
    (fun _ h => (mem_filter.mp h).2)
  have hn : 0 ≤ ∏ p ∈ V, (1 + (p : ℝ)) / p := prod_nonneg (by intros; positivity)
  have h := (mul_le_mul_of_nonneg_left hb hn).trans hc
  rw [← mul_prod_erase _ _ h3]
  norm_num
  unfold V at h
  rw [prod_div_distrib] at h
  linarith


lemma balance_ratio (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ q)
    (hb : (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)) :
    (1 + (2 : ℝ) ^ a) * (1 + (q : ℝ) ^ e) *
      (∏ p ∈ S, (1 + (p : ℝ)) / p) = 2 * (2 : ℝ) ^ a * (q : ℝ) ^ e := by
  have hp : 0 < ∏ p ∈ S, (p : ℝ) :=
    prod_pos fun p h => by exact_mod_cast (hS p h).1.pos
  rw [prod_div_distrib, ← mul_div_assoc, div_eq_iff hp.ne', ← pow_succ']
  have hr := congrArg (Nat.cast : ℕ → ℝ) hb
  push_cast at hr
  exact hr

/-- Any balance under these hypotheses must have q = 5. -/
lemma force_five (hq : q.Prime) (hq2 : q ≠ 2) (hqm : q % 3 = 2)
    (he : 3 ≤ e) (hdq : 1 + q ∣ 1 + q ^ e)
    (ha5 : 5 ≤ a) (ha : Even a) (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ q)
    (hseed : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S)
    (hb : (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p))
    (htree : ∀ p ∈ S, ¬ p ∣ 1 + 2 ^ a → ¬ p ∣ 1 + q ^ e →
        (∃! r, r ∈ S ∧ p ∣ 1 + r) ∧ ∀ r ∈ S, p ∣ 1 + r → 2 * p ≤ 1 + r) :
    q = 5 := by
  have hm (t : ℕ) (ht : t.Prime) (ht2 : t ≠ 2) (htq : t ≠ q) := by
    have h := multiplicity (a := a) (e := e) hq hS ht ht2 htq
    rw [← hb] at h
    exact h
  have h3q : 3 ≠ q := by omega
  have h3 := hm 3 Nat.prime_three (by decide) h3q
  have hd3 : 3 ∣ 1 + q ^ e := dvd_trans (by omega : 3 ∣ 1 + q) hdq
  have h3S := h3.1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd3 _) _)
  have child (t : ℕ) (ht : t.Prime) (ht2 : t ≠ 2) (htq : t ≠ q)
      (r : ℕ) (hr : r ∈ S) (hd : t ∣ 1 + r) :
      t ∈ S ∧ t ≠ 3 ∧ 2 * t ≤ 1 + r ∧ ∀ u ∈ S, t ∣ 1 + u → u = r := by
    have hp := hd.trans (dvd_prod_of_mem (fun p : ℕ => 1 + p) hr)
    obtain ⟨hmem, hsq⟩ := hm t ht ht2 htq
    have hmt := hmem (dvd_mul_of_dvd_right hp _)
    have hn : ¬ t ∣ (1 + 2 ^ a) * (1 + q ^ e) :=
      fun h => hsq (by rw [sq]; exact mul_dvd_mul h hp)
    have hq' : ¬ t ∣ 1 + q ^ e := fun h => hn (dvd_mul_of_dvd_right h _)
    have hu := htree t hmt (fun h => hn (dvd_mul_of_dvd_left h _)) hq'
    exact ⟨hmt, fun he => hq' (he.symm ▸ hd3), hu.2 _ hr hd,
      fun _ hu' hd' => hu.1.unique ⟨hu', hd'⟩ ⟨hr, hd⟩⟩
  have hs (r : ℕ) (hr : r ∈ S) : r % 3 ≠ 2 := by
    intro hm
    exact (child 3 Nat.prime_three (by decide) h3q r hr (by omega)).2.1 rfl
  have hqd := q_dvd_seed ha ha5 hs hseed
  by_contra h5
  have h17 : q ≠ 17 := by
    rintro rfl
    exact h3.2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_trans (by decide : 3 ^ 2 ∣ 1 + 17) hdq) _) _)
  have ha8 : 8 ∣ a := by
    have h5' : a % 4 ≠ 2 := fun h =>
      hs 5 (hseed 5 (by decide) (by decide) (Ne.symm h5) (odd_div (b := 2) h)) rfl
    have h17' : a % 8 ≠ 4 := fun h =>
      hs 17 (hseed 17 (by decide) (by decide) (Ne.symm h17) (odd_div (b := 4) h)) rfl
    rw [Nat.even_iff] at ha
    omega
  have hq' := large_q hq hq2 hqm h17 ha8 hqd
  have hu := ratio_bound hq' hS h3S child
  have hx : (256 : ℝ) ≤ 2 ^ a := by
    calc
      _ = (2 : ℝ) ^ 8 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega : 8 ≤ a)
  have hy : (10201 : ℝ) ≤ (q : ℝ) ^ e := by
    have : (101 : ℝ) ≤ q := by exact_mod_cast hq'
    calc
      _ = (101 : ℝ) ^ 2 := by norm_num
      _ ≤ _ := (pow_le_pow_left₀ (by norm_num) this 2).trans
        (pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ e))
  have h := mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ (1 + (2 : ℝ) ^ a) * (1 + (q : ℝ) ^ e))
  rw [balance_ratio hS hb] at h
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]


/- A gap lemma for Cunningham chains of the second kind

For the next four lemmas the odd part need not be a prime power. Only
the fixed rational target D/C of the product is relevant. We give the
argument without a compactness theorem or infinite products. -/

/-- A run t, 2t-1, 4t-3, ... of odd primes stops before index t-1:
the term at that index is a multiple of t by Fermat. -/
lemma chain_start (hs : ∀ r ∈ S, Nat.Prime r ∧ r ≠ 2) (hp : p ∈ S) :
    ∃ t ∈ S, (¬ ∃ u ∈ S, 1 + t = 2 * u) ∧
      ∃ i : ℕ, i < t - 1 ∧ p = 1 + (t - 1) * 2 ^ i := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have hp' := (hs p hp).1.two_le
    by_cases h : ∃ u ∈ S, 1 + p = 2 * u
    · obtain ⟨u, hu, he⟩ := h
      obtain ⟨t, ht, hst, i, hi, hui⟩ := ih u (by omega) hu
      have hpe : p = 1 + (t - 1) * 2 ^ (i+1) := by rw [pow_succ, ← mul_assoc]; omega
      refine ⟨t, ht, hst, i+1, ?_, hpe⟩
      by_contra! hn
      have eq : i+1 = t-1 := by omega
      obtain ⟨htp, ht2⟩ := hs t ht
      have ht' := htp.two_le
      have hnt : ¬ t ∣ 2 := fun hd =>
        ht2 (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left htp.ne_one)
      have hf := Nat.ModEq.pow_card_sub_one_eq_one htp (htp.coprime_iff_not_dvd.mpr hnt).symm
      have hm : p ≡ t [MOD t] := by
        rw [hpe, eq]
        simpa [Nat.add_sub_of_le (show 1 ≤ t by omega)] using
          (Nat.ModEq.refl 1).add (hf.mul_left (t - 1))
      have hd : t ∣ p := (hm.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
      have htpeq := ((Nat.dvd_prime (hs p hp).1).mp hd).resolve_left htp.ne_one
      have htu : t - 1 ≤ (t - 1) * 2 ^ i := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    · exact ⟨p, hp, h, 0, by omega, by rw [pow_zero, mul_one]; omega⟩

/-- If no chain starts in (m,N], every small prime belongs to a run
whose first term is ≤ m. This creates a gap for *all* primes. -/
lemma chain_gap (hs : ∀ r ∈ S, Nat.Prime r ∧ r ≠ 2) {m N : ℕ}
    (hg : ∀ t ∈ S, (¬ ∃ u ∈ S, 1 + t = 2 * u) → m < t → N < t)
    (hp : p ∈ S) (hpN : p ≤ N) : p ≤ 1 + m * 2 ^ m := by
  obtain ⟨t, ht, st, i, hi, he⟩ := chain_start hs hp
  have hl : t - 1 ≤ (t - 1) * 2 ^ i := Nat.le_mul_of_pos_right _ (by positivity)
  have htm : t ≤ m := le_of_not_gt (fun h => (by have := hg _ ht st h; omega))
  rw [he]
  gcongr <;> omega


/-- A finite initial product cannot hit the limiting target: it is
strictly below it, so after clearing denominators it misses by ≥ 1. -/
lemma rational_gap {P Q : ℕ} {X Z N B : ℝ} (hP : 0 < P)
    (hN : 0 < N) (hX : N ≤ X) (hZ : 1 ≤ Z)
    (hsmall : Z * (N - 2 * B) ≤ N)
    (hbal : (1 + X) * P * Z = X * Q) :
    N ≤ (1 + 2 * B) * Q := by
  have hp : (0 : ℝ) < P := by exact_mod_cast hP
  have hx := lt_of_lt_of_le hN hX
  have hpq : (P : ℝ) < Q := by
    apply lt_of_mul_lt_mul_left _ hx.le
    calc
      X * P < (1 + X) * P := by linarith
      _ ≤ (1 + X) * P * Z := le_mul_of_one_le_right (by positivity) hZ
      _ = _ := hbal
  have h1 : (P : ℝ) + 1 ≤ Q := by
    exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast hpq : P < Q))
  have h := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ (1 + X) * P)
  rw [← mul_assoc, hbal] at h
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ X * N)
  have h3 := mul_le_mul_of_nonneg_right hX hp.le
  apply le_of_mul_le_mul_left _ hx
  linarith [mul_le_mul_of_nonneg_left hpq.le hx.le]

/-- A tail containing at most B starts, all larger than N, has reciprocal
abundance at least 1-2B/N, independently of the lengths of its chains. -/
lemma chain_tail {V : Finset ℕ} {N B : ℕ}
    (hs : ∀ p ∈ V, 2 ≤ p) (hn : 0 < N) (hv : ∀ p ∈ V, N < p)
    (hc : (V.filter (fun p => ¬ ∃ t ∈ V, 1 + p = 2 * t)).card ≤ B) :
    (∏ p ∈ V, (1 + (p : ℝ)) / p) * ((N : ℝ) - 2 * B) ≤ N := by
  let L := V.filter (fun p => ¬ ∃ t ∈ V, 1 + p = 2 * t)
  have hl : L ⊆ V := filter_subset _ _
  have he : ∀ p ∈ V \ L, ∃ t ∈ V, 1 + p = 2 * t := by
    intro p h
    obtain ⟨hp, hL⟩ := mem_sdiff.mp h
    by_contra hx
    exact hL (mem_filter.mpr ⟨hp, hx⟩)
  choose! f hf using he
  have hu := potential hl hs f (fun p h => ⟨(hf p h).1, (hf p h).2.ge⟩) (by
    intro x hx y hy h
    have h1 := (hf x hx).2
    have h2 := (hf y hy).2
    omega)
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  have hsum : ∑ p ∈ L, 2 / (1 + (p : ℝ)) ≤ (2 * B : ℝ) / N := by
    calc
      _ ≤ ∑ _p ∈ L, (2 : ℝ) / N := by
        refine sum_le_sum fun p h => ?_
        have h' : (N : ℝ) < p := by exact_mod_cast hv p (hl h)
        exact div_le_div_of_nonneg_left (by norm_num) hN (by linarith)
      _ = (2 * L.card : ℝ) / N := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := by gcongr
  have hbound : 1 - (2 * B : ℝ) / N ≤ ∏ p ∈ L, (1 - 2 / (1 + (p : ℝ))) := by
    refine (sub_le_sub_left hsum 1).trans (one_sub_sum ?_)
    intro p hp
    have h' : (2 : ℝ) ≤ p := by exact_mod_cast hs p (hl hp)
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  have h := (mul_le_mul_of_nonneg_left hbound
    (prod_nonneg (fun p (_ : p ∈ V) => by positivity) :
      0 ≤ ∏ p ∈ V, (1 + (p : ℝ)) / p)).trans hu
  rw [one_sub_div hN.ne', ← mul_div_assoc, div_le_iff₀ hN, one_mul] at h
  exact h


lemma gap_estimate {m N B C D : ℕ} (hC : 0 < C)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2)
    (hbal : (1 + 2 ^ a) * C * (∏ p ∈ S, (1 + p)) = 2 ^ a * D * (∏ p ∈ S, p))
    (hn : 2 * (1 + m * 2 ^ m) < N) (ha : N ≤ a)
    (hc : (S.filter (fun t => m < t ∧ ¬ ∃ u ∈ S, 1 + t = 2 * u)).card ≤ B)
    (hg : ∀ t ∈ S, (¬ ∃ u ∈ S, 1 + t = 2 * u) → m < t → N < t) :
    N ≤ (1 + 2 * B) * (D * (2 + m * 2 ^ m).factorial) := by
  let T := S.filter (fun p => p ≤ N)
  let V := S.filter (fun p => ¬ p ≤ N)
  let P := C * (∏ p ∈ T, (1 + p))
  let Q := D * (∏ p ∈ T, p)
  let Z := ∏ p ∈ V, (1 + (p : ℝ)) / p
  have hv : V ⊆ S := filter_subset _ _
  have hvN (p : ℕ) (hp : p ∈ V) : N < p := lt_of_not_ge (mem_filter.mp hp).2
  have ht (p : ℕ) (hp : p ∈ T) : p ≤ 1 + m * 2 ^ m :=
    chain_gap hs hg (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have hN : 0 < N := by omega
  have hz : 1 ≤ Z := by
    apply one_le_prod
    intro p hp
    have hp' : 0 < (p : ℝ) := by exact_mod_cast (hs p (hv hp)).1.pos
    exact (le_div_iff₀ hp').mpr (by linarith)
  have hsmall : Z * ((N : ℝ) - 2 * B) ≤ N := by
    refine chain_tail (fun p h => (hs p (hv h)).1.two_le) hN hvN ((card_le_card ?_).trans hc)
    intro p h
    obtain ⟨hp, hst⟩ := mem_filter.mp h
    have hpN := hvN p hp
    have := Nat.le_mul_of_pos_right m (by positivity : 0 < 2 ^ m)
    refine mem_filter.mpr ⟨hv hp, by omega, ?_⟩
    rintro ⟨t, ht', he⟩
    apply hst
    refine ⟨t, mem_filter.mpr ⟨ht', ?_⟩, he⟩
    intro h
    have := ht t (mem_filter.mpr ⟨ht', h⟩)
    omega
  have hbal' : (1 + (2 : ℝ) ^ a) * P * Z = (2 : ℝ) ^ a * Q := by
    have hpV : 0 < ∏ p ∈ V, (p : ℝ) := prod_pos fun p h => by exact_mod_cast (hs p (hv h)).1.pos
    unfold P Z Q
    rw [prod_div_distrib, ← mul_div_assoc, div_eq_iff hpV.ne']
    have h1 : (∏ p ∈ T, (1 + p)) * ∏ p ∈ V, (1 + p) = ∏ p ∈ S, (1 + p) :=
      prod_filter_mul_prod_filter_not _ _ _
    have h2 : (∏ p ∈ T, p) * ∏ p ∈ V, p = ∏ p ∈ S, p :=
      prod_filter_mul_prod_filter_not _ _ _
    rw [← h1, ← h2] at hbal
    have h := congrArg (Nat.cast : ℕ → ℝ) hbal
    push_cast at h ⊢
    simpa only [mul_assoc] using h
  have hx : (N : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast ha.trans (Nat.lt_two_pow_self.le)
  have hp : 0 < P := Nat.mul_pos hC (prod_pos fun _ _ => by omega)
  have h := rational_gap hp (by exact_mod_cast hN) hx hz hsmall hbal'
  have hq : Q ≤ D * (2 + m * 2 ^ m).factorial := by
    apply Nat.mul_le_mul_left
    rw [← prod_range_add_one_eq_factorial]
    refine le_trans (prod_le_prod (s := T) (f := fun p => p) (g := fun p => p + 1)
      (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)) ?_
    refine prod_le_prod_of_subset_of_one_le ?_ (by intros; omega) (by intros; omega)
    exact fun p h => mem_range.mpr (by have := ht p h; omega)
  exact le_trans (by exact_mod_cast h : N ≤ (1 + 2 * B) * Q) (Nat.mul_le_mul_left _ hq)


/-- Uniformly few chain starts imply a uniformly bounded binary exponent.
This also applies to any fixed odd powerful part with abundancy 2C/D. -/
lemma bounded_starts (C D : ℕ) (hC : 0 < C) (B m : ℕ) :
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
      (1 + 2 ^ a) * C * (∏ p ∈ S, (1 + p)) = 2 ^ a * D * (∏ p ∈ S, p) →
      (S.filter (fun t => m < t ∧ ¬ ∃ u ∈ S, 1 + t = 2 * u)).card ≤ B → a ≤ K := by
  induction B using Nat.strong_induction_on generalizing m with
  | h B ih =>
    let N := 2 * (1 + m * 2 ^ m) + (1 + 2 * B) * (D * (2 + m * 2 ^ m).factorial) + 1
    have hn : 2 * (1 + m * 2 ^ m) < N := by unfold N; omega
    have hm : m < N := by have := Nat.le_mul_of_pos_right m (by positivity : 0 < 2 ^ m); omega
    have hhi : (1 + 2 * B) * (D * (2 + m * 2 ^ m).factorial) < N := by unfold N; omega
    by_cases hB : B = 0
    · refine ⟨N, fun a S hs hb hc => ?_⟩
      by_contra! ha
      refine hhi.not_ge (gap_estimate hC hs hb hn ha.le hc ?_)
      intro t ht hst htm
      have hpos := card_pos.mpr (show (S.filter (fun t => m < t ∧
          ¬ ∃ u ∈ S, 1 + t = 2 * u)).Nonempty from ⟨t, mem_filter.mpr ⟨ht, htm, hst⟩⟩)
      omega
    obtain ⟨K, hk⟩ := ih (B - 1) (by omega) N
    refine ⟨max N K, fun a S hs hb hc => ?_⟩
    by_cases ha : a ≤ N
    · exact ha.trans (le_max_left _ _)
    have hgap : ¬ ∀ t ∈ S, (¬ ∃ u ∈ S, 1 + t = 2 * u) → m < t → N < t :=
      fun hg => hhi.not_ge (gap_estimate hC hs hb hn (by omega) hc hg)
    push Not at hgap
    obtain ⟨t, ht, hst, htm, htn⟩ := hgap
    have hsub : S.filter (fun t => N < t ∧ ¬ ∃ u ∈ S, 1 + t = 2 * u) ⊂
        S.filter (fun t => m < t ∧ ¬ ∃ u ∈ S, 1 + t = 2 * u) := by
      constructor
      · intro x hx
        obtain ⟨hx, hnx, hst⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx, hm.trans hnx, hst⟩
      · intro h
        have ht' := h (mem_filter.mpr ⟨ht, htm, by simpa using hst⟩)
        exact (not_lt.mpr htn) (mem_filter.mp ht').2.1
    have := (card_lt_card hsub).trans_le hc
    exact (hk a S hs hb (by omega)).trans (le_max_right _ _)


/-- Nodes divisible by q after shifting can occur only e times. -/
lemma fuel (hq : q.Prime) (hq2 : q ≠ 2)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hb : (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)) :
    (S.filter (fun p => q ∣ 1 + p)).card ≤ e := by
  let J := S.filter (fun p => q ∣ 1 + p)
  have hd : q ^ J.card ∣ ∏ p ∈ J, (1 + p) := by
    rw [← prod_const]
    exact prod_dvd_prod_of_dvd _ _ (fun _ h => (mem_filter.mp h).2)
  have hd' : q ^ J.card ∣ ∏ p ∈ S, (1 + p) := by
    rw [← prod_sdiff (show J ⊆ S from filter_subset _ _)]
    exact dvd_mul_of_dvd_right hd _
  have h := dvd_mul_of_dvd_right hd' ((1 + 2 ^ a) * (1 + q ^ e))
  rw [hb, mul_right_comm] at h
  have hcop : q.Coprime (2 ^ (a + 1) * ∏ p ∈ S, p) := by
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact hq2 (((Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one)
    obtain ⟨p, hp, h⟩ := (hq.prime.dvd_finsetProd_iff (fun r => r)).mp h
    exact (hs p hp).2.2 (((Nat.dvd_prime (hs p hp).1).mp h).resolve_left hq.ne_one).symm
  exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp ((hcop.pow_left _).dvd_of_dvd_mul_left h)

open scoped Classical

/-- A node with no children and no q in its shift is Mersenne. A node
with exactly one child t and no q in its shift has shift 2^i t. -/
lemma child_forms (hS : ∀ t ∈ S, Nat.Prime t ∧ t ≠ 2 ∧ t ≠ q)
    (hp : p ∈ S) (hn : ¬ q ∣ 1 + p)
    (hd : ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ q → t ∣ 1 + p → t ∈ S ∧ ¬ t ^ 2 ∣ 1 + p) :
    ((S.filter (fun t => t ∣ 1 + p)).card = 0 → ∃ i : ℕ, 1 + p = 2 ^ i) ∧
    ((S.filter (fun t => t ∣ 1 + p)).card = 1 → (¬ ∃ u ∈ S, 1 + p = 2 * u) →
      ∃ t ∈ S, ∃ i : ℕ, 2 ≤ i ∧ 1 + p = 2 ^ i * t) := by
  have child (t : ℕ) (ht : t.Prime) (h2 : t ≠ 2) (hd' : t ∣ 1 + p) :
      t ∈ S.filter (fun x => x ∣ 1 + p) :=
    mem_filter.mpr ⟨(hd t ht h2 (fun h => hn (h ▸ hd')) hd').1, hd'⟩
  constructor
  · intro h0
    obtain ⟨i, j, he⟩ := two_powers (q := 2) (by omega : 0 < 1 + p) (by
      intro t ht h
      by_cases he : t = 2
      · exact .inl he
      · have := card_pos.mpr ⟨t, child t ht he h⟩
        omega)
    exact ⟨i + j, by rwa [pow_add]⟩
  · intro h1 hx
    obtain ⟨t, ht⟩ := card_eq_one.mp h1
    have hm : t ∈ S.filter (fun x => x ∣ 1 + p) := by rw [ht]; simp
    obtain ⟨htS, htD⟩ := mem_filter.mp hm
    obtain ⟨htp, ht2, htq⟩ := hS t htS
    obtain ⟨i, j, he⟩ := two_powers (q := t) (by omega : 0 < 1 + p) (by
      intro u hu h
      by_cases h2 : u = 2
      · exact .inl h2
      · exact .inr (mem_singleton.mp (ht ▸ child u hu h2 h)))
    have hj : j = 1 := by
      by_cases h0 : j = 0
      · rw [he, h0, pow_zero, mul_one] at htD
        exact (ht2 (((Nat.dvd_prime Nat.prime_two).mp
          (htp.dvd_of_dvd_pow htD)).resolve_left htp.ne_one)).elim
      by_contra h
      apply (hd _ htp ht2 htq htD).2
      rw [he]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : 2 ≤ j)) _
    rw [hj, pow_one] at he
    refine ⟨t, htS, i, ?_, he⟩
    have h0 : i ≠ 0 := by
      rintro rfl
      rw [pow_zero, one_mul] at he
      have ht' := Nat.odd_iff.mp (htp.odd_of_ne_two ht2)
      have hp' := Nat.odd_iff.mp ((hS p hp).1.odd_of_ne_two (hS p hp).2.1)
      omega
    have h1 : i ≠ 1 := fun h => hx ⟨t, htS, by simpa [h] using he⟩
    omega


/-- Count the starts without bounding either branching or the sizes of
the primes. Every extra child pays for one branching node. -/
lemma count_starts (hq : q.Prime) (hq2 : q ≠ 2)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hb : (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p))
    (hu : ∀ p ∈ S, ¬ p ∣ 1 + 2 ^ a → ¬ p ∣ 1 + q ^ e →
        (∃! r, r ∈ S ∧ p ∣ 1 + r) ∧ ∀ r ∈ S, p ∣ 1 + r → 2 * p ≤ 1 + r) :
    (S.filter (fun p => ¬ ∃ t ∈ S, 1 + p = 2 * t)).card ≤
      2 * ((S.filter (fun p => ∃ i : ℕ, 1 + p = 2 ^ i)).card + e) +
        (S.filter (fun p => ∃ t ∈ S, ∃ i : ℕ, 2 ≤ i ∧ 1 + p = 2 ^ i * t)).card := by
  let children (p : ℕ) := S.filter (fun t => t ∣ 1 + p)
  let E (p : ℕ) := ¬ ∃ t ∈ S, 1 + p = 2 * t
  let F (p : ℕ) := ∃ i : ℕ, 1 + p = 2 ^ i
  let G (p : ℕ) := ∃ t ∈ S, ∃ i : ℕ, 2 ≤ i ∧ 1 + p = 2 ^ i * t
  let J (p : ℕ) := q ∣ 1 + p
  have hd (p : ℕ) (hp : p ∈ S) (t : ℕ) (ht : t.Prime) (ht2 : t ≠ 2)
      (htq : t ≠ q) (htp : t ∣ 1 + p) :
      (t ∈ S ∧ ¬ t ^ 2 ∣ 1 + p) ∧ ∀ r ∈ S, t ∣ 1 + r → r = p := by
    have hm := multiplicity (a := a) (e := e) hq hs ht ht2 htq
    rw [← hb] at hm
    have hdp := dvd_prod_of_mem (fun p : ℕ => 1 + p) hp
    have hd' := htp.trans hdp
    have hmt := hm.1 (dvd_mul_of_dvd_right hd' _)
    have hn : ¬ t ∣ (1 + 2 ^ a) * (1 + q ^ e) := fun h =>
      hm.2 (by rw [sq]; exact mul_dvd_mul h hd')
    have hx := (hu t hmt (fun h => hn (dvd_mul_of_dvd_left h _))
      (fun h => hn (dvd_mul_of_dvd_right h _))).1
    exact ⟨⟨hmt, fun h => hm.2 (dvd_mul_of_dvd_right (h.trans hdp) _)⟩,
      fun r hr h => hx.unique ⟨hr, h⟩ ⟨hp, htp⟩⟩
  have hdis : (S : Set ℕ).PairwiseDisjoint children := by
    intro p hp r hr hne
    apply Finset.disjoint_left.mpr
    intro t htp htr
    obtain ⟨ht, htp⟩ := mem_filter.mp htp
    obtain ⟨htp', h2, htq⟩ := hs t ht
    exact hne ((hd _ hp _ htp' h2 htq htp).2 _ hr (mem_filter.mp htr).2).symm
  have hc : (∑ p ∈ S, (children p).card) ≤ S.card := by
    rw [← card_biUnion hdis]
    apply card_le_card
    intro t ht
    obtain ⟨p, _, hp⟩ := mem_biUnion.mp ht
    exact (mem_filter.mp hp).1
  have cost (p : ℕ) (hp : p ∈ S) :
      (if E p then 1 else 0) + 1 ≤
        2 * ((if F p then 1 else 0) + (if J p then 1 else 0)) +
        (if G p then 1 else 0) + (children p).card := by
    by_cases hj : J p
    · rw [if_pos hj]; split_ifs <;> omega
    rw [if_neg hj]
    have hh := child_forms hs hp hj (fun t ht h2 hq h => (hd p hp t ht h2 hq h).1)
    have h0 : (children p).card = 0 → F p := hh.1
    have h1 : (children p).card = 1 → E p → G p := hh.2
    by_cases hc0 : (children p).card = 0
    · rw [if_pos (h0 hc0)]; split_ifs <;> omega
    by_cases hc1 : (children p).card = 1
    · by_cases he : E p
      · rw [if_pos he, if_pos (h1 hc1 he)]; split_ifs <;> omega
      · rw [if_neg he]; split_ifs <;> omega
    split_ifs <;> omega
  have htotal := sum_le_sum cost
  simp only [sum_add_distrib, ← Finset.mul_sum, sum_const, smul_eq_mul, mul_one] at htotal
  rw [← card_filter, ← card_filter, ← card_filter, ← card_filter] at htotal
  change (S.filter E).card + S.card ≤
    2 * ((S.filter F).card + (S.filter J).card) + (S.filter G).card +
    ∑ p ∈ S, (children p).card at htotal
  have hj : (S.filter J).card ≤ e := fuel hq hq2 hs hb
  change (S.filter E).card ≤ 2 * ((S.filter F).card + e) + (S.filter G).card
  omega


/-- For every divisor d of the odd exponent on 5, the quotient
(1+5^d)/6 is 1 modulo 3. A 3 in it gives a repeated 3; a residue of
2 forces another exceptional prime. -/
lemma five_exp (ho : Odd e) (h9 : ¬ 3 ^ 2 ∣ 1 + 5 ^ e)
    (hs : ∀ p ∈ S, p % 3 ≠ 2)
    (hseed : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ 1 + 5 ^ e → r ∈ S) :
    ∀ d, d ∣ e → d % 6 = 1 := by
  intro d hd
  have hod := ho.of_dvd_nat hd
  have hd' : 1 + 5 ^ d ∣ 1 + 5 ^ e := by
    obtain ⟨k, hk⟩ := hd
    have hk' := ho.of_dvd_nat (show k ∣ e from hk.symm ▸ dvd_mul_left _ _)
    rw [hk, pow_mul]
    simpa using hk'.nat_add_dvd_pow_add_pow 1 (5 ^ d)
  have h6 : 6 ∣ 1 + 5 ^ d := by simpa using hod.nat_add_dvd_pow_add_pow 1 5
  obtain ⟨m, hm⟩ := h6
  have h4 : 5 ^ d % 4 = 1 := by
    have ht : 5 ^ d ≡ 1 [MOD 4] := by
      simpa using (Nat.ModEq.pow d (show 5 ≡ 1 [MOD 4] by decide))
    exact ht
  have hm1 : m % 3 = 1 := by
    have h0 : ¬ 3 ∣ m := by
      intro h
      apply h9
      refine dvd_trans ?_ hd'
      rw [hm, sq]
      exact mul_dvd_mul (by decide) h
    by_contra h
    obtain ⟨p, hp, hr, hp'⟩ := prime_two_mod_three (show m % 3 = 2 by omega)
    have h2 : p ≠ 2 := by rintro rfl; omega
    have hpd : p ∣ 1 + 5 ^ d := by rw [hm]; exact dvd_mul_of_dvd_right hp' _
    have h5 : p ≠ 5 := by
      rintro rfl
      have := (Nat.dvd_add_iff_left (dvd_pow_self 5 hod.pos.ne')).mpr hpd
      omega
    exact hs p (hseed p hp h2 h5 (hpd.trans hd')) hr
  have hmod : 5 ^ d % 18 = 5 ^ (d % 6) % 18 := by
    have he : d = 6 * (d / 6) + d % 6 := by omega
    conv_lhs => rw [he, pow_add, pow_mul]
    exact ((show 5 ^ 6 ≡ 1 [MOD 18] by decide).pow (d / 6)).mul_right _ |>.trans
      (by simp [Nat.ModEq])
  rw [Nat.odd_iff] at hod
  have h : d % 6 = 1 ∨ d % 6 = 3 ∨ d % 6 = 5 := by omega
  rcases h with h | h | h
  · exact h
  · rw [h] at hmod; norm_num at hmod; omega
  · rw [h] at hmod; norm_num at hmod; omega

lemma binary_exp (ha : Even a) (h5 : 5 ∣ 1 + 2 ^ a)
    (hs : ∀ p ∈ S, p % 3 ≠ 2)
    (hseed : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ 1 + 2 ^ a → r ∈ S) :
    a % 4 = 2 ∧ ¬ 5 ∣ a := by
  have hm : a % 4 = 2 := by
    rw [Nat.even_iff] at ha
    by_contra h
    have h4 : 4 ∣ a := by omega
    obtain ⟨m, rfl⟩ := h4
    have hmod : 2 ^ (4 * m) % 5 = 1 := by
      rw [pow_mul]
      have h : (2 ^ 4) ^ m ≡ 1 [MOD 5] := by
        simpa using (Nat.ModEq.pow m (show 2 ^ 4 ≡ 1 [MOD 5] by decide))
      exact h
    omega
  refine ⟨hm, fun ha5 => ?_⟩
  have hd : 41 ∣ 1 + 2 ^ a :=
    (by decide : 41 ∣ 1 + 2 ^ 10).trans (odd_div (by omega))
  exact hs 41 (hseed 41 (by decide) (by decide) (by decide) hd) rfl


/-- Bound just the number of Mersenne primes, not their exponents. -/
def H1 : Prop :=
  ∀ e : ℕ, 3 ≤ e → Odd e → (∀ d, d ∣ e → d % 6 = 1) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → a % 4 = 2 → ¬ 5 ∣ a →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 5) → (∀ p ∈ S, p % 3 ≠ 2) →
      (1 + 2 ^ a) * (1 + 5 ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * 5 ^ e * (∏ p ∈ S, p) →
      (S.filter (fun p => ∃ i : ℕ, 1 + p = 2 ^ i)).card ≤ K

/-- Bound the number of unary shifts by a power of two at least four.
There is no restriction on the number of consecutive doublings minus one. -/
def H2 : Prop :=
  ∀ e : ℕ, 3 ≤ e → Odd e → (∀ d, d ∣ e → d % 6 = 1) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → a % 4 = 2 → ¬ 5 ∣ a →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 5) → (∀ p ∈ S, p % 3 ≠ 2) →
      (1 + 2 ^ a) * (1 + 5 ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * 5 ^ e * (∏ p ∈ S, p) →
      (S.filter (fun p => ∃ t ∈ S, ∃ i : ℕ, 2 ≤ i ∧ 1 + p = 2 ^ i * t)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1.H3 := by
  intro h1 h2 q e hq hq2 hqm he ho hdq hsq
  by_cases h5 : q = 5
  swap
  · refine ⟨0, ?_⟩
    intro a S ha5 ha _ _ _ _ hs hb _ h hu
    exact (h5 (force_five hq hq2 hqm he hdq ha5 ha hs hb h hu)).elim
  subst q
  have h9 := hsq 3 Nat.prime_three (by decide) (by decide)
  have hmod (S : Finset ℕ) (a : ℕ) (hs : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 5)
      (h : (1 + 2 ^ a) * (1 + 5 ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * 5 ^ e * (∏ p ∈ S, p)) :
      ∀ p ∈ S, p % 3 ≠ 2 := by
    intro p hp hm
    have hx := (multiplicity (a := a) (e := e) hq hs Nat.prime_three
      (by decide) (by decide)).2
    rw [← h, sq] at hx
    apply hx
    exact mul_dvd_mul (dvd_mul_of_dvd_right ((by decide : 3 ∣ 1 + 5).trans hdq) _)
      ((by omega : 3 ∣ 1 + p).trans (dvd_prod_of_mem (fun p : ℕ => 1 + p) hp))
  by_cases hdiv : ∀ d, d ∣ e → d % 6 = 1
  swap
  · refine ⟨0, ?_⟩
    intro a S _ _ _ _ _ _ hs _ hf h _
    exact (hdiv (five_exp ho h9 (hmod S a hs h) hf)).elim
  obtain ⟨b, hb⟩ := h1 e he ho hdiv
  obtain ⟨c, hc⟩ := h2 e he ho hdiv
  obtain ⟨A, hA⟩ := bounded_starts (1 + 5 ^ e) (2 * 5 ^ e) (by positivity) (2 * (b + e) + c) 0
  refine ⟨(1 + 2 ^ A) * (1 + 5 ^ e) + 1, ?_⟩
  intro a S ha5 ha _ _ _ hsub hs hseed _ h hu
  have hm := hmod S a hs h
  obtain ⟨ha4, hn⟩ := binary_exp ha (q_dvd_seed ha ha5 hm hseed) hm hseed
  have hF := hb a S ha5 ha4 hn hs hm h
  have hG := hc a S ha5 ha4 hn hs hm h
  have haA : a ≤ A := by
    apply hA a S (fun p hp => ⟨(hs p hp).1, (hs p hp).2.1⟩)
    · rw [h, pow_succ, mul_assoc (2 ^ a) 2]
    refine le_trans (card_le_card ?_) ((count_starts hq hq2 hs h hu).trans ?_)
    · intro p hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2⟩
    · exact Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hF _)) hG
  refine le_trans (card_filter_le _ _) ?_
  rw [← card_range ((1 + 2 ^ A) * (1 + 5 ^ e) + 1)]
  apply card_le_card
  intro p hp
  exact mem_range.mpr (Nat.lt_succ_of_le ((mem_Icc.mp (hsub hp)).2.trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) haA) _))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R2

