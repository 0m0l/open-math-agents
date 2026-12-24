import OMAReductions.R_oeis_a220848_R2

/-!
OEIS A220848, the prime-square branch.
Source: https://oeis.org/A220848
The parity argument for odd inputs and the initial divisors for multiples
of 12 build on reductions/oeis-a220848.R2.H1.R1.lean (PR #305860).
The least-factor test and the seven-divisor cube gap build on the
A220848.R2.H1 notes by @AnonChihaya160.

At p² the three prefix products are 1, p and p³. We restrict collisions
using the smallest divisors, the largest prefix products and the involution
pairing each divisor with its complement in a square. If m has fewer than
20 divisors, only counts 8 and 16 remain. With 8 divisors we must have
m = 2tu with primes 5 ≤ t < u ≤ 2t-9. A lift modulo t³ gives stronger
separation bounds when t divides p-1.
-/

namespace OMA.R_oeis_a220848_R2_H1_R2

open Finset OMA.S_oeis_a220848

-- Once every later prefix product vanishes modulo r, only the first divisors matter.
lemma a_prefix_mod {m k r : ℕ} {S : Finset ℕ}
    (small : m.divisors.filter (· ≤ k) = S)
    (tail : ∀ d ∈ m.divisors, k < d → r ∣ ∏ e ∈ m.divisors.filter (· ≤ d), e) :
    a m % r = (∑ d ∈ S, ∏ e ∈ S.filter (· ≤ d), e) % r := by
  have initial : (∑ d ∈ m.divisors.filter (· ≤ k), ∏ e ∈ m.divisors.filter (· ≤ d), e) =
      ∑ d ∈ S, ∏ e ∈ S.filter (· ≤ d), e := by
    rw [← small]
    apply Finset.sum_congr rfl
    intro d hd
    have hle := (Finset.mem_filter.mp hd).2
    rw [Finset.filter_filter]
    have eq : m.divisors.filter (· ≤ d) = m.divisors.filter (fun e => e ≤ k ∧ e ≤ d) :=
      Finset.filter_congr fun e _ => ⟨fun h => ⟨h.trans hle, h⟩, And.right⟩
    rw [eq]
  have rest : r ∣ ∑ d ∈ m.divisors.filter (fun d => ¬ d ≤ k),
      ∏ e ∈ m.divisors.filter (· ≤ d), e := by
    apply Finset.dvd_sum
    intro d hd
    obtain ⟨hd, hgt⟩ := Finset.mem_filter.mp hd
    exact tail d hd (lt_of_not_ge hgt)
  unfold a
  rw [← Finset.sum_filter_add_sum_filter_not _ (· ≤ k), initial, Nat.add_mod,
    Nat.mod_eq_zero_of_dvd rest, Nat.add_zero, Nat.mod_mod]

-- Related argument for multiples of 12 in reductions/oeis-a220848.R2.H1.R1.lean.
-- The first three prefix products sum to 9. Later products contain either 4 or both 2 and 6.
lemma six_four_or_no_five {m : ℕ} (hm : 0 < m) (h6 : 6 ∣ m)
    (h : 4 ∣ m ∨ ¬ 5 ∣ m) : a m % 4 = 1 := by
  have mem {d : ℕ} (hd : d ∣ 6) : d ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨hd.trans h6, hm.ne'⟩
  have small : m.divisors.filter (· ≤ 3) = ({1, 2, 3} : Finset ℕ) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, hle⟩
      have := Nat.pos_of_mem_divisors hd
      omega
    · rintro (rfl | rfl | rfl) <;> exact ⟨mem (by decide), by decide⟩
  refine (a_prefix_mod (r := 4) small ?_).trans (by decide)
  intro d hd hgt
  by_cases h4 : 4 ∣ m
  · have hf : 4 ∈ m.divisors.filter (· ≤ d) :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h4, hm.ne'⟩, hgt⟩
    exact Finset.dvd_prod_of_mem (fun e => e) hf
  have h5 := h.resolve_left h4
  have hd4 : d ≠ 4 := fun he => h4 (he ▸ Nat.dvd_of_mem_divisors hd)
  have hd5 : d ≠ 5 := fun he => h5 (he ▸ Nat.dvd_of_mem_divisors hd)
  have hsub : ({2, 6} : Finset ℕ) ⊆ m.divisors.filter (· ≤ d) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨mem (by decide), by omega⟩
  exact dvd_trans (by decide : 4 ∣ ∏ e ∈ ({2, 6} : Finset ℕ), e)
    (Finset.prod_dvd_prod_of_subset _ _ (fun e => e) hsub)

-- The divisors through 6 are 1, 2, 3, 5, 6. The fifth prefix product is 180.
lemma six_no_four_five {m : ℕ} (hm : 0 < m) (h6 : 6 ∣ m)
    (h4 : ¬ 4 ∣ m) (h5 : 5 ∣ m) : a m % 180 = 39 := by
  have mem {d : ℕ} (hd : d ∣ 6) : d ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨hd.trans h6, hm.ne'⟩
  have h5m : 5 ∈ m.divisors := Nat.mem_divisors.mpr ⟨h5, hm.ne'⟩
  have small : m.divisors.filter (· ≤ 5) = ({1, 2, 3, 5} : Finset ℕ) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, hle⟩
      have := Nat.pos_of_mem_divisors hd
      have hd4 : d ≠ 4 := fun he => h4 (he ▸ Nat.dvd_of_mem_divisors hd)
      omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨mem (by decide), by decide⟩
      · exact ⟨mem (by decide), by decide⟩
      · exact ⟨mem (by decide), by decide⟩
      · exact ⟨h5m, le_rfl⟩
  refine (a_prefix_mod (r := 180) small ?_).trans (by decide)
  intro d _ hgt
  have hsub : ({2, 3, 5, 6} : Finset ℕ) ⊆ m.divisors.filter (· ≤ d) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨mem (by decide), by omega⟩
    · exact Finset.mem_filter.mpr ⟨mem (by decide), by omega⟩
    · exact Finset.mem_filter.mpr ⟨h5m, by omega⟩
    · exact Finset.mem_filter.mpr ⟨mem (by decide), hgt⟩
  exact dvd_trans (by decide : 180 ∣ ∏ e ∈ ({2, 3, 5, 6} : Finset ℕ), e)
    (Finset.prod_dvd_prod_of_subset _ _ (fun e => e) hsub)

-- Modulo four, an odd product differs from one by the sum of the
-- differences of its factors from one. A divisor contributes to every
-- prefix ending at or above it. Pair it with its complementary divisor.
set_option maxHeartbeats 1000000 in
lemma odd_pair {s : ℕ} (hs : s % 4 = 1) (hD : (s^2).divisors.card % 4 = 1) :
    a (s^2) % 4 = 1 := by
  let S := (s^2).divisors
  let c := fun d : ℕ => s^2 / d
  have hs4 : (s : ZMod 4) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff' s 1 4).2 hs
  have hD4 : (S.card : ZMod 4) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff' S.card 1 4).2 hD
  have hc : ∀ d ∈ S, c d ∈ S := fun d hd =>
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd),
      Nat.ne_zero_of_mem_divisors hd⟩
  have hinv : ∀ d ∈ S, c (c d) = d := fun d hd =>
    Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (Nat.ne_zero_of_mem_divisors hd)
  have heq : ∀ d ∈ S, d * c d = s^2 := fun _ hd =>
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hres : ∀ d ∈ S, ((d : ZMod 4) = 1 ∨ (d : ZMod 4) = 3) ∧
      (c d : ZMod 4) = d := by
    intro d hd
    apply (by decide : ∀ x y : ZMod 4, x * y = 1 → (x = 1 ∨ x = 3) ∧ y = x)
    rw [← Nat.cast_mul, heq d hd, Nat.cast_pow, hs4, one_pow]
  have hprod (T : Finset ℕ) (hT : T ⊆ S) :
      ((∏ e ∈ T, (e : ZMod 4)) = 1 ∨ (∏ e ∈ T, (e : ZMod 4)) = 3) ∧
      (∏ e ∈ T, (e : ZMod 4)) = 1 + ∑ e ∈ T, ((e : ZMod 4) - 1) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert e T hne ih =>
      have ⟨he, ht⟩ := Finset.insert_subset_iff.mp hT
      obtain ⟨hp, ht'⟩ := ih ht
      rw [prod_insert hne, sum_insert hne, ← sub_eq_of_eq_add' ht']
      exact (by decide : ∀ x y : ZMod 4, (x = 1 ∨ x = 3) → (y = 1 ∨ y = 3) →
        (x*y = 1 ∨ x*y = 3) ∧ x*y = 1 + (x-1 + (y-1))) _ _ (hres e he).1 hp
  have hsum : (∑ e ∈ S, ∑ d ∈ S, if e ≤ d then (e : ZMod 4) - 1 else 0) = 0 := by
    refine sum_involution (fun e _ => c e) ?_ ?_ hc hinv
    · intro e he
      have hrev : (∑ d ∈ S, if c e ≤ d then (c e : ZMod 4) - 1 else 0) =
          ∑ d ∈ S, if d ≤ e then (e : ZMod 4) - 1 else 0 := by
        symm
        refine sum_bij' (fun d _ => c d) (fun d _ => c d) hc hc hinv hinv ?_
        intro d hd
        have hiff : c e ≤ c d ↔ d ≤ e := by
          refine ⟨fun h => ?_, fun h => Nat.div_le_div_left h (Nat.pos_of_mem_divisors hd)⟩
          have h' : c (c d) ≤ c (c e) :=
            Nat.div_le_div_left h (Nat.pos_of_mem_divisors (hc e he))
          rwa [hinv d hd, hinv e he] at h'
        simp only [hiff, (hres e he).2]
      rw [hrev, ← sum_add_distrib]
      trans ∑ d ∈ S, (((e : ZMod 4) - 1) + if d = e then (e : ZMod 4) - 1 else 0)
      · refine sum_congr rfl fun d _ => ?_
        rcases lt_trichotomy d e with h|h|h
        · simp [h.not_ge, h.le, h.ne]
        · simp [h]
        · simp [h.not_ge, h.le, h.ne']
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, hD4, sum_ite_eq' _ e, if_pos he]
      rcases (hres e he).1 with h|h <;> rw [h] <;> decide
    · intro e he hn hfix
      have h := heq e he
      rw [hfix] at h
      have hes : e = s := by nlinarith
      apply hn
      simp [hes, hs4]
  have ha : (a (s^2) : ZMod 4) = 1 := by
    unfold a
    rw [Nat.cast_sum]
    trans ∑ d ∈ S, (1 + ∑ e ∈ S, if e ≤ d then (e : ZMod 4) - 1 else 0)
    · refine sum_congr rfl fun d _ => ?_
      rw [Nat.cast_prod, ← sum_filter]
      exact (hprod _ (filter_subset _ _)).2
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, hD4, sum_comm, hsum, one_mul, add_zero]
  rw [← ZMod.val_natCast, ha]
  rfl

lemma odd_card_square {m : ℕ} (hm : 0 < m) (hc : Odd m.divisors.card) :
    ∃ s : ℕ, m = s ^ 2 := by
  obtain ⟨k, hk⟩ := hc
  have he := OMA.T67Bounds.product_square m
  rw [hk, pow_succ m (2*k), mul_comm 2 k, pow_mul] at he
  have hd : m ^ k ∣ ∏ d ∈ m.divisors, d := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [he]
    exact dvd_mul_right _ _
  obtain ⟨s, hs⟩ := hd
  rw [hs, mul_pow] at he
  exact ⟨s, Nat.eq_of_mul_eq_mul_left (by positivity) he.symm⟩

lemma prime_square_test {m p : ℕ} (hm : 1024 < m) (hlt : m < p ^ 2)
    (hp : p.Prime) (he : a m = 1 + p + p ^ 3) :
    m.minFac ∣ p ^ 2 + 1 ∧ m.minFac % 4 ≠ 3 := by
  have hnp : ¬ m.Prime := by
    intro h
    rw [OMA.T67Bounds.prime_value h] at he
    have := Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 3)
    omega
  have hsmall : m.minFac < p := by
    have h := Nat.minFac_sq_le_self (by omega : 0 < m) hnp
    by_contra! hge
    have := Nat.pow_le_pow_left hge 2
    omega
  have hr := Nat.minFac_prime (by omega : m ≠ 1)
  have hprod := OMA.T67Bounds.minFac_dvd_sub_one (by omega : 0 < m)
  rw [he, show 1 + p + p ^ 3 - 1 = p * (p ^ 2 + 1) by
    rw [add_assoc, Nat.add_sub_cancel_left]; ring] at hprod
  have hdiv := (hr.dvd_mul.mp hprod).resolve_left fun h =>
    (hp.eq_one_or_self_of_dvd _ h).elim hr.ne_one hsmall.ne
  refine ⟨hdiv, ?_⟩
  let _ : Fact m.minFac.Prime := ⟨hr⟩
  have hz : ((p ^ 2 + 1 : ℕ) : ZMod m.minFac) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  push_cast at hz
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left hz)

lemma residue_ninety {p : ℕ} (ho : Odd p) (h : (1 + p + p ^ 3) % 180 = 39) : p % 90 = 19 := by
  have tab : ∀ x : Fin 180, x.val % 2 = 1 → (1 + x.val + x.val ^ 3) % 180 = 39 →
      x.val % 90 = 19 := by decide +kernel
  have h' := tab ⟨p % 180, Nat.mod_lt _ (by decide)⟩
  change p % 180 % 2 = 1 → (1 + p % 180 + (p % 180) ^ 3) % 180 = 39 → p % 180 % 90 = 19 at h'
  rw [Nat.mod_mod_of_dvd p (by decide : 90 ∣ 180), Nat.mod_mod_of_dvd p (by decide : 2 ∣ 180)] at h'
  apply h' (Nat.odd_iff.mp ho)
  simpa only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod] using h

lemma residue_four {p : ℕ} (ho : Odd p) (h : (1 + p + p ^ 3) % 8 = 3) : p % 4 = 1 := by
  have tab : ∀ x : Fin 8, x.val % 2 = 1 → (1 + x.val + x.val ^ 3) % 8 = 3 → x.val % 4 = 1 := by decide
  have h' := tab ⟨p % 8, Nat.mod_lt _ (by decide)⟩
  change p % 8 % 2 = 1 → (1 + p % 8 + (p % 8) ^ 3) % 8 = 3 → p % 8 % 4 = 1 at h'
  rw [Nat.mod_mod_of_dvd p (by decide : 4 ∣ 8), Nat.mod_mod_of_dvd p (by decide : 2 ∣ 8)] at h'
  apply h' (Nat.odd_iff.mp ho)
  simpa only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod] using h

-- The first divisor t after 2 contributes a factor 2t to every remaining product.
lemma even_prefix {m t : ℕ} (hm : 0 < m) (h2 : 2 ∣ m) (ht : t ∣ m) (hgt : 2 < t)
    (hmin : ∀ d ∈ m.divisors, 2 < d → t ≤ d) :
    a m % (2 * t) = 3 := by
  have htwo : m.divisors.filter (· ≤ 2) = ({1,2} : Finset ℕ) := by
    ext d
    rw [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hd,hle⟩
      have := Nat.pos_of_mem_divisors hd
      omega
    · rintro (rfl | rfl)
      · exact ⟨Nat.one_mem_divisors.mpr hm.ne', by decide⟩
      · exact ⟨Nat.mem_divisors.mpr ⟨h2,hm.ne'⟩, le_rfl⟩
  refine (a_prefix_mod (r := 2*t) htwo ?_).trans ?_
  · intro d hd hle
    have sub : ({2,t} : Finset ℕ) ⊆ m.divisors.filter (· ≤ d) := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h2,hm.ne'⟩, hle.le⟩
      · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ht, hm.ne'⟩, hmin d hd hle⟩
    have hdvd := prod_dvd_prod_of_subset _ _ (fun e => e) sub
    rw [prod_insert (by simp [hgt.ne]), prod_singleton] at hdvd
    exact hdvd
  · have hs : (∑ d ∈ ({1,2} : Finset ℕ), ∏ e ∈ ({1,2} : Finset ℕ).filter (· ≤ d), e) = 3 := by decide
    rw [hs, Nat.mod_eq_of_lt (by omega)]

lemma third_residue {m p : ℕ} (hm : 1024 < m) (h2 : 2 ∣ m)
    (h3 : ¬ 3 ∣ m) (h4 : ¬ 4 ∣ m) (hp : p.Prime) (he : a m = 1 + p + p ^ 3) :
    ∃ t : ℕ, t.Prime ∧ 5 ≤ t ∧ t ∣ m ∧
      (∀ d : ℕ, d ∣ m → 2 < d → t ≤ d) ∧ (t ∣ p - 1 ∨ t ∣ p ^ 2 + p + 2) := by
  let S := m.divisors.filter (2 < ·)
  have hn : S.Nonempty := ⟨m, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩, by omega⟩⟩
  let t := S.min' hn
  obtain ⟨ht, hgt⟩ := mem_filter.mp (S.min'_mem hn)
  have htdiv : t ∣ m := Nat.dvd_of_mem_divisors ht
  have hl : 2 < t := hgt
  have hmin : ∀ d ∈ m.divisors, 2 < d → t ≤ d :=
    fun d hd h => S.min'_le d (mem_filter.mpr ⟨hd,h⟩)
  have low : 5 ≤ t := by
    have hne3 : t ≠ 3 := fun h => h3 (h ▸ htdiv)
    have hne4 : t ≠ 4 := fun h => h4 (h ▸ htdiv)
    omega
  have hfac := (Nat.minFac_eq_two_iff m).mpr h2
  have hprime : t.Prime := by
    have shape := OMA.T67Third.third_shape (by omega : 1 < m) htdiv (by omega) (by
      intro d hd hlt
      have hdpos := Nat.pos_of_dvd_of_pos hd (by omega : 0 < m)
      have := hmin d (Nat.mem_divisors.mpr ⟨hd,by omega⟩)
      omega)
    rw [hfac] at shape
    exact shape.resolve_right (by norm_num; omega)
  refine ⟨t, hprime, low, htdiv, fun d hd => hmin d (Nat.mem_divisors.mpr ⟨hd,by omega⟩), ?_⟩
  have hv := even_prefix (by omega : 0 < m) h2 htdiv hl hmin
  have hdvd : t ∣ a m - 3 := by
    have hx := Nat.mod_add_div (a m) (2 * t)
    rw [hv] at hx
    refine ⟨2 * (a m / (2 * t)), ?_⟩
    rw [← mul_assoc, mul_comm t 2]
    omega
  have hf : a m - 3 = (p - 1) * (p ^ 2 + p + 2) := by
    have hpos := hp.two_le
    rw [he, Nat.sub_mul, one_mul]
    have eq : p * (p ^ 2 + p + 2) + 3 = 1 + p + p ^ 3 + (p ^ 2 + p + 2) := by ring
    omega
  rw [hf] at hdvd
  exact hprime.dvd_mul.mp hdvd

-- No composite divisor can lie strictly between t and 2t. An odd
-- factor would be too small, and an even divisor would have a smaller half.
lemma close_prime {m t u : ℕ} (ht : 5 ≤ t)
    (hmin : ∀ d : ℕ, d ∣ m → 2 < d → t ≤ d)
    (hlo : t < u) (hhi : u < 2*t) (hud : u ∣ m) : u.Prime := by
  by_contra h
  have hf := (Nat.minFac_prime (by omega : u ≠ 1)).two_le
  have hs := Nat.minFac_sq_le_self (by omega : 0 < u) h
  have heq : u.minFac = 2 := by
    by_contra hne
    have := hmin _ ((Nat.minFac_dvd u).trans hud) (by omega)
    nlinarith
  obtain ⟨k, hk⟩ := (Nat.minFac_eq_two_iff u).mp heq
  have hkm : k ∣ m := dvd_trans ⟨2, hk.trans (mul_comm 2 k)⟩ hud
  have := hmin k hkm (by omega)
  omega

-- An odd input has one odd prefix product for every divisor.
lemma odd_input {m : ℕ} (hm : Odd m) : a m % 2 = m.divisors.card % 2 := by
  have h (d : ℕ) (_hd : d ∈ m.divisors) :
      (∏ e ∈ m.divisors.filter (· ≤ d), e) % 2 = 1 := by
    apply prod_induction id (fun y => y % 2 = 1)
    · intro u v hu hv
      simp [Nat.mul_mod, hu, hv]
    · rfl
    · intro e he
      exact Nat.odd_iff.mp (hm.of_dvd_nat (Nat.dvd_of_mem_divisors (mem_filter.mp he).1))
  unfold a
  rw [sum_nat_mod, sum_congr rfl h, sum_const, smul_eq_mul, mul_one]

/- Divisor counts and gaps between cubes -/

-- With six divisors the two largest prefix products are m³ and m².
-- This puts a(m) above f(m), but below f(m+1), for f(p) = 1+p+p³.
lemma six_gap {m p : ℕ} (hm : 1024 < m) (hc : m.divisors.card = 6)
    (he : a m = 1+p+p^3) : False := by
  have hp : (∏ d ∈ m.divisors, d) = m^3 := by
    apply Nat.pow_left_injective (by decide : 2 ≠ 0)
    dsimp only
    rw [OMA.T67Bounds.product_square, hc, ← pow_mul]
  have h := OMA.T67Recovery.residual_value (n := m) (by omega)
  dsimp only at h
  rw [hp, show m^3 / m = m^2 from by
    rw [pow_succ, Nat.mul_div_cancel _ (by omega : 0 < m)]] at h
  by_cases hle : p ≤ m
  · have := Nat.pow_le_pow_left hle 3
    have := show m+1 < m^2 by nlinarith
    omega
  · have hu := OMA.T67Bounds.upper m (by omega)
    rw [hc, show 6 = 3*2 by rfl, pow_mul] at hu
    have ht : (m+1)^3 < a m := by
      have := Nat.pow_le_pow_left (show m+1 ≤ p by omega) 3
      omega
    exact (not_lt_of_ge hu) (Nat.pow_lt_pow_left ht (by decide))

-- For twelve divisors the leading terms give a much narrower interval.
-- It forces 3p = 3m² + m + 2, which has the wrong parity for even m.
lemma twelve_gap {m p : ℕ} (hm : 1024 < m) (h2 : 2 ∣ m) (ho : Odd p)
    (hc : m.divisors.card = 12) (he : a m = 1+p+p^3) : False := by
  have hp : (∏ d ∈ m.divisors, d) = m^6 := by
    apply Nat.pow_left_injective (by decide : 2 ≠ 0)
    dsimp only
    rw [OMA.T67Bounds.product_square, hc, ← pow_mul]
  have hr := OMA.T67Recovery.recover_minFac (n := m) (by omega) (by omega)
  dsimp only at hr
  rw [hp, (Nat.minFac_eq_two_iff m).mpr h2, show m^6 / m = m^5 from by
    rw [pow_succ, Nat.mul_div_cancel _ (by omega : 0 < m)]] at hr
  let R := a m - m^6 - m^5
  have hlow : 2 * m^4 ≤ R := by
    have h := (Nat.le_div_iff_mul_le (by positivity : 0 < m^6)).mp hr.ge
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < m^2)
    change 2 * m^4 * m^2 ≤ (a m - m^6 - m^5)*m^2
    simpa only [mul_assoc, ← pow_add] using h
  have hhigh : R < 3 * m^4 := by
    have h := (Nat.div_lt_iff_lt_mul (by positivity : 0 < m^6)).mp (hr.trans_lt (by decide : 2 < 3))
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ m^2)
    change (a m - m^6 - m^5)*m^2 < 3 * m^4 * m^2
    simpa only [mul_assoc, ← pow_add] using h
  have hpos : 0 < m^4 := by positivity
  have hh : 3*m^2 + m + 1 < 3*p := by
    by_contra! h
    have hcube := Nat.pow_le_pow_left h 3
    rw [mul_pow] at hcube
    have hb : (3*m^2+m+1)^3 + 9*(3*m^2+m+1) + 27 < 27*(m^6+m^5+2*m^4) := by
      obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le (show 10 ≤ m by omega)
      rw [hx]
      ring_nf
      omega
    dsimp [R] at hlow
    omega
  have hl : 3*p < 3*m^2 + m + 3 := by
    by_contra! h
    have hcube := Nat.pow_le_pow_left h 3
    rw [mul_pow] at hcube
    have hb : 27*(m^6+m^5+3*m^4) < (3*m^2+m+3)^3 := by
      ring_nf
      omega
    dsimp [R] at hhigh
    omega
  have h22 : 2 ∣ m^2 := dvd_pow h2 (by decide)
  obtain ⟨k,hk⟩ := ho
  omega

lemma prime_card_pow {n : ℕ} (hn : 1 < n) (hc : Nat.Prime n.divisors.card) :
    n = n.minFac ^ (n.divisors.card-1) := by
  let q := n.minFac
  have hn0 : n ≠ 0 := by omega
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ n := Nat.minFac_dvd n
  have he := hq.factorization_pos_of_dvd hn0 hqd
  have hd : n.factorization q + 1 ∣ n.divisors.card := by
    rw [Nat.card_divisors hn0]
    exact Finset.dvd_prod_of_mem (fun p ↦ n.factorization p + 1)
      (Nat.mem_primeFactors.mpr ⟨hq,hqd,hn0⟩)
  have hf := (Nat.dvd_prime hc).mp hd
  have hf' : n.divisors.card = n.factorization q + 1 := by omega
  rw [hf', Nat.add_sub_cancel]
  have hdiv : q ^ n.factorization q ∣ n := Nat.ordProj_dvd _ _
  have sub := Nat.divisors_subset_of_dvd hn0 hdiv
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [Nat.divisors_prime_pow hq, Finset.card_map, Finset.card_range, hf'])
  apply Nat.dvd_antisymm _ hdiv
  apply Nat.dvd_of_mem_divisors
  rw [eq]
  exact Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩

lemma cube_gap {x y p : ℕ} (hx : 4 ≤ x) (hxy : 5*x^2 ≤ y)
    (lo : y^3 + x*y^2 ≤ 1 + p + p^3)
    (hi : 1 + p + p^3 < y^3 + (x+1)*y^2) :
    3 ∣ x := by
  have hyp : y ≤ p := by
    by_contra! h
    have := Nat.pow_le_pow_left (show p+1 ≤ y by omega) 3
    nlinarith
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hyp
  have hzx : 3*z ≤ x := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_right (y^2) (show x+1 ≤ 3*z by omega)
    nlinarith only [h₁,hi,Nat.zero_le (y*z^2),Nat.zero_le (z^3),Nat.zero_le (y+z)]
  have he : x ≤ 3*z := by
    by_contra! h
    have hzy : z ≤ x := by omega
    have h₁ := Nat.mul_le_mul_right (y^2) (show 3*z+1 ≤ x by omega)
    have h₂ := Nat.mul_le_mul_right (3*y) (Nat.pow_le_pow_left hzy 2)
    have h₃ := Nat.mul_le_mul_right (x^2) (show x ≤ y by nlinarith)
    have h₄ := Nat.pow_le_pow_left hzy 3
    have h₅ := Nat.mul_le_mul_right y hxy
    have h₆ : 1+y+z < y*x^2 := by
      nlinarith [Nat.mul_le_mul_left y (show 3 ≤ x^2 by nlinarith)]
    nlinarith only [h₁,h₂,h₃,h₄,h₅,h₆,lo]
  exact ⟨z,by omega⟩

lemma avoiding_cube {m x p : ℕ} (hm : 1024 < m) (h3 : ¬ 3 ∣ m)
    (hc : 5 ≤ m.divisors.card) (hx : 4 ≤ x) (hxd : x ∣ m) (hxm : 5*x ≤ m)
    (hq : (m.minFac+1)*x ≤ m) (hpow : m^m.divisors.card = ((x*m)^3)^2) :
    a m ≠ 1 + p + p^3 := by
  intro he
  have hm' : 1 < m := by omega
  have hp := OMA.T67Bounds.product_square m
  rw [hpow,Nat.pow_left_inj (by decide : 2 ≠ 0)] at hp
  have hdiv : (x*m)^3 / m = x*(x*m)^2 := by
    rw [show (x*m)^3 = x*(x*m)^2*m by ring, Nat.mul_div_cancel _ (by omega : 0 < m)]
  have hlo := OMA.T67Recovery.residual_value hm'
  dsimp only at hlo
  rw [hp,hdiv] at hlo
  have hbound : (x*m)^3 + x*(x*m)^2 ≤ a m := by omega
  have hr := OMA.T67Recovery.recover_minFac hm' hc
  dsimp only at hr
  rw [hp,hdiv] at hr
  let r := a m - (x*m)^3 - x*(x*m)^2
  have h₁ : r*m^2 < (m.minFac+1)*(x*m)^3 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (x*m)^3)).mp
    unfold r
    rw [hr]
    omega
  have h₂ : (m.minFac+1)*(x*m)^3 ≤ (x*m)^2*m^2 := by
    nlinarith only [Nat.mul_le_mul_right (x^2*m^3) hq]
  have h₃ := Nat.lt_of_mul_lt_mul_right (h₁.trans_le h₂)
  unfold r at h₃
  have hhi : a m < (x*m)^3 + (x+1)*(x*m)^2 := by
    rw [add_mul,one_mul]
    omega
  rw [he] at hbound hhi
  apply h3
  apply dvd_trans _ hxd
  exact cube_gap hx (by nlinarith only [Nat.mul_le_mul_left x hxm]) hbound hhi

lemma seven_or_nine {m p : ℕ} (hm : 1024 < m) (h3 : ¬ 3 ∣ m)
    (hc : m.divisors.card = 7 ∨ m.divisors.card = 9) :
    a m ≠ 1 + p + p^3 := by
  rcases hc with hc | hc
  · have hprime : Nat.Prime m.divisors.card := by rw [hc]; decide
    have hs := prime_card_pow (show 1 < m by omega) hprime
    rw [hc] at hs
    change m = m.minFac ^ 6 at hs
    have hx : 4 ≤ m.minFac := by
      by_contra! h
      have := Nat.pow_le_pow_left (show m.minFac ≤ 3 by omega) 6
      omega
    have h₁ : m.minFac + 1 ≤ m.minFac ^ 5 := by
      have := Nat.pow_le_pow_right (show 0 < m.minFac by omega) (by decide : 2 ≤ 5)
      nlinarith
    have h₂ : (m.minFac+1)*m.minFac ≤ m := by
      calc
        _ ≤ m.minFac^5*m.minFac := Nat.mul_le_mul_right _ h₁
        _ = m := (pow_succ _ _).symm.trans hs.symm
    refine avoiding_cube hm h3 (by omega) hx (Nat.minFac_dvd m)
      (by nlinarith) h₂ ?_
    rw [hc]
    calc
      m^7 = (m.minFac^6)^7 := congrArg (·^7) hs
      _ = ((m.minFac*m)^3)^2 := by
        conv_rhs => arg 1; arg 1; rhs; rw [hs]
        ring
  · obtain ⟨s,hs⟩ := odd_card_square
      (show 0 < m by omega) (by rw [hc]; decide)
    have hs5 : 5 ≤ s := by nlinarith
    have hnp : ¬ s.Prime := by
      intro hp
      rw [hs,Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range] at hc
      omega
    have hd : s ∣ m := by rw [hs]; exact dvd_pow_self s (by decide)
    have hlt : m.minFac + 1 ≤ s := by
      have h₁ := Nat.minFac_le_of_dvd (show 1 < s.minFac from
        (Nat.minFac_prime (by omega : s ≠ 1)).one_lt) ((Nat.minFac_dvd s).trans hd)
      have h₂ := Nat.minFac_sq_le_self (by omega : 0 < s) hnp
      nlinarith
    refine avoiding_cube hm h3 (by omega) (show 4 ≤ s by omega) hd
      (by nlinarith) (by nlinarith) ?_
    rw [hc,hs]
    ring

lemma possible_count {m p : ℕ} (hm : 1024 < m) (hlt : m < p ^ 2)
    (hp : p.Prime) (ho : Odd p) (ha : a m % 4 = 3) (he : a m = 1 + p + p ^ 3) :
    8 ≤ m.divisors.card ∧ m.divisors.card ≠ 9 ∧ m.divisors.card ≠ 12 := by
  have hpos : 0 < m := by omega
  have hmin := (prime_square_test hm hlt hp he).2
  have hq := Nat.minFac_prime (by omega : m ≠ 1)
  have heven (hd : m.divisors.card % 2 = 0) : 2 ∣ m := by
    by_contra hn
    have := odd_input (Nat.odd_iff.mpr (by omega : m % 2 = 1))
    omega
  by_contra! h
  have hc : m.divisors.card ≤ 3 ∨ m.divisors.card = 4 ∨ m.divisors.card = 5 ∨
      m.divisors.card = 6 ∨ m.divisors.card = 12 ∨
      (m.divisors.card = 7 ∨ m.divisors.card = 9) := by omega
  rcases hc with hc | hc | hc | hc | hc | hc
  · have hpc : (p^2).divisors.card = 3 := by
      rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    have hlt' := OMA.T67Bounds.increasing m _ hpos hlt (by omega)
    have hv := (OMA.T67Four.value_three hpc).2
    have hmp := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hv.1
    rw [hv.2, ← hmp, he] at hlt'
    omega
  · have h2 := heven (by omega)
    have hm2 := (Nat.minFac_eq_two_iff m).mpr h2
    have h4 : 4 ∣ m^2 := pow_dvd_pow_of_dvd h2 2
    have hs := OMA.T67Four.four_divisor_shape hc
    dsimp only at hs
    rw [hm2] at hs
    rw [OMA.T67Four.value_four hc, hm2] at ha
    rcases hs.2.2 with ⟨hr, hgt⟩ | heq
    · have := hr.eq_two_or_odd
      omega
    · omega
  · have hs := prime_card_pow (show 1 < m by omega) (by rw [hc]; decide)
    rw [hc] at hs
    change m = m.minFac ^ 4 at hs
    have hq1 : m.minFac % 4 = 1 := by
      rcases hq.eq_two_or_odd with hq2 | ho'
      · rw [hq2] at hs
        omega
      · omega
    have hs1 : m.minFac ^ 2 % 4 = 1 := by rw [pow_two,Nat.mul_mod,hq1]
    have hsq : m = (m.minFac ^ 2)^2 := by rw [← pow_mul]; exact hs
    have hv := odd_pair hs1 (by rw [← hsq,hc])
    rw [← hsq] at hv
    omega
  · exact six_gap hm hc he
  · exact twelve_gap hm (heven (by omega)) ho hc he
  · apply seven_or_nine hm _ hc he
    intro h3
    have := Nat.minFac_le_of_dvd (by decide : 1 < 3) h3
    have := hq.two_le
    have h2 := (Nat.minFac_eq_two_iff m).mp (by omega)
    obtain ⟨s, hs⟩ := odd_card_square hpos (Nat.odd_iff.mpr (by omega))
    have hs2 := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ s^2 by rw [← hs]; exact h2)
    have h4 : 4 ∣ m := by rw [hs]; exact pow_dvd_pow_of_dvd hs2 2
    have := six_four_or_no_five hpos (by omega) (.inl h4)
    omega

-- When 2 divides m exactly once, two distinct odd primes divide its odd part.
-- Its divisor count cannot be prime. Four divisors force that part to equal tu.
lemma twice_odd_count {m t u : ℕ} (hm : 1024 < m) (h2 : 2 ∣ m) (h4 : ¬ 4 ∣ m)
    (ht : t.Prime) (hu : u.Prime) (ht2 : 2 < t) (htu : t < u) (htm : t ∣ m) (hum : u ∣ m)
    (hc : 8 ≤ m.divisors.card) (h12 : m.divisors.card ≠ 12) :
    ¬ (m.divisors.card / 2).Prime ∧
      (16 ≤ m.divisors.card ∨ (m.divisors.card = 8 ∧ m = 2*t*u)) := by
  obtain ⟨n,rfl⟩ := h2
  have hn : 1 < n := by omega
  have hco : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have he : (2*n).divisors.card = 2*n.divisors.card := by
    rw [hco.card_divisors_mul, show (Nat.divisors 2).card = 2 by decide]
  have htn := (ht.dvd_mul.mp htm).resolve_left (fun h => ht2.not_ge (Nat.le_of_dvd (by decide) h))
  have hun := (hu.dvd_mul.mp hum).resolve_left (fun h => (ht2.trans htu).not_ge (Nat.le_of_dvd (by decide) h))
  have hnp : ¬ n.divisors.card.Prime := by
    intro hp
    have h := prime_card_pow hn hp
    rw [h] at htn hun
    have hq := Nat.minFac_prime (by omega : n ≠ 1)
    have h₁ := (hq.eq_one_or_self_of_dvd _ (ht.dvd_of_dvd_pow htn)).resolve_left ht.ne_one
    have h₂ := (hq.eq_one_or_self_of_dvd _ (hu.dvd_of_dvd_pow hun)).resolve_left hu.ne_one
    omega
  rw [he, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  refine ⟨hnp, ?_⟩
  by_cases hl : 16 ≤ 2*n.divisors.card
  · exact Or.inl hl
  have hd : n.divisors.card = 4 := by
    have h5 : n.divisors.card ≠ 5 := fun h => hnp (h.symm ▸ (by decide : Nat.Prime 5))
    have h7 : n.divisors.card ≠ 7 := fun h => hnp (h.symm ▸ (by decide : Nat.Prime 7))
    omega
  obtain ⟨hr, hprod, hshape⟩ := OMA.T67Four.four_divisor_shape hd
  rw [← hprod] at htn hun
  have hh (r : ℕ) (h : r.Prime) (hdv : r ∣ n.minFac * (n/n.minFac)) :
      r = n.minFac ∨ r = n/n.minFac := by
    rcases h.dvd_mul.mp hdv with h'|h'
    · exact Or.inl ((Nat.dvd_prime hr).mp h' |>.resolve_left h.ne_one)
    rcases hshape with ⟨hq,_⟩|hs
    · exact Or.inr ((Nat.dvd_prime hq).mp h' |>.resolve_left h.ne_one)
    · rw [hs] at h'
      exact Or.inl ((Nat.dvd_prime hr).mp (h.dvd_of_dvd_pow h') |>.resolve_left h.ne_one)
  have ht' := hh t ht htn
  have hu' := hh u hu hun
  right
  refine ⟨by omega, ?_⟩
  rw [mul_assoc]
  rcases ht' with h|h <;> rcases hu' with g|g
  · omega
  · rw [h, g, hprod]
  · rw [h, g, mul_comm (n/n.minFac), hprod]
  · omega

-- When 4 divides m, split off the full power of 2. If its exponent is
-- at least three, the prefix test supplies a factor 7 in the odd part.
lemma four_count {m : ℕ} (hm : 1024 < m) (h4 : 4 ∣ m) (h7 : 8 ∣ m → 7 ∣ m)
    (hc : 8 ≤ m.divisors.card) (h9 : m.divisors.card ≠ 9) (h12 : m.divisors.card ≠ 12) :
    15 ≤ m.divisors.card := by
  let k := m.factorization 2
  let n := ordCompl[2] m
  have h0 : m ≠ 0 := by omega
  have hkm : 2^k*n = m := Nat.ordProj_mul_ordCompl_eq_self m 2
  have hco : Nat.Coprime (2^k) n := (Nat.coprime_ordCompl Nat.prime_two h0).pow_left _
  have he : m.divisors.card = (k+1)*n.divisors.card := by
    have h := hco.card_divisors_mul
    rwa [hkm, Nat.divisors_prime_pow Nat.prime_two, card_map, card_range] at h
  have hk : 2 ≤ k := (Nat.prime_two.pow_dvd_iff_le_factorization h0).mp h4
  by_contra! hsmall
  have h3 : 3 ≤ k := by
    by_contra! h
    rw [show k = 2 by omega] at he
    omega
  have h7n : 7 ∣ n := Nat.dvd_ordCompl_of_dvd_not_dvd
    (h7 ((Nat.prime_two.pow_dvd_iff_le_factorization h0).mpr h3)) (by decide)
  have hn : n ≠ 0 := by rintro h; rw [h, mul_zero] at hkm; omega
  have hsub : ({1,7} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.one_mem_divisors.mpr hn
    · exact Nat.mem_divisors.mpr ⟨h7n,hn⟩
  have hsize := card_le_card hsub
  rw [show ({1,7} : Finset ℕ).card = 2 by decide] at hsize
  have hk6 : k ≤ 6 := by nlinarith
  have hn7 : 7 < n := by
    have := Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide : 0 < 2) hk6)
    omega
  have h3n : 3 ≤ n.divisors.card := by
    have hsub' : insert n ({1,7} : Finset ℕ) ⊆ n.divisors :=
      insert_subset (Nat.mem_divisors_self n hn) hsub
    have h := card_le_card hsub'
    rw [card_insert_of_notMem (by simp; omega), show ({1,7} : Finset ℕ).card = 2 by decide] at h
    exact h
  have hk3 : k = 3 := by nlinarith
  rw [hk3] at he
  omega

/- Prime powers and triangular exponents -/

-- The exponents in consecutive prefix products are the triangular numbers.
lemma power_prefix {q : ℕ} (hq : q.Prime) (k : ℕ) :
    a (q^k) = ∑ i ∈ range (k+1), q^((i+1)*i/2) := by
  rw [a, Nat.divisors_prime_pow hq, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.filter_map, Finset.prod_map]
  change (∏ j ∈ (range (k+1)).filter (fun j => q^j ≤ q^i), q^j) = _
  have hf : (range (k+1)).filter (fun j => q^j ≤ q^i) = range (i+1) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, Nat.pow_le_pow_iff_right hq.one_lt]
    rw [Finset.mem_range] at hi
    omega
  rw [hf, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id, Nat.add_sub_cancel]

-- Since q^8 is 1 modulo 32, a term depends only on the index modulo 16.
lemma power_term {q i j : ℕ} (hq : q % 4 = 1) (hij : i ≡ j [MOD 16]) :
    q ^ ((i+1)*i/2) % 32 = (q%32)^(((j+1)*j/2)%8) % 32 := by
  have h8 : ∀ a : Fin 32, a.val % 4 = 1 → a.val^8 % 32 = 1 := by decide +kernel
  have hq8 : (q%32)^8 ≡ 1 [MOD 32] :=
    h8 ⟨q%32, by omega⟩ (by dsimp; omega)
  have ht := (hij.add_right 1).mul hij
  unfold Nat.ModEq at ht
  have he : (i+1)*i/2 % 8 = (j+1)*j/2 % 8 := by omega
  rw [← he, Nat.pow_mod]
  let e := (i+1)*i/2
  change (q%32)^e ≡ (q%32)^(e%8) [MOD 32]
  conv_lhs => rhs; rw [← Nat.mod_add_div e 8]
  rw [pow_add, pow_mul]
  simpa using (hq8.pow (e/8)).mul_left ((q%32)^(e%8))

-- After the initial three terms, every block of four contributes 4 modulo 32.
lemma power_block {q i : ℕ} (hq : q % 4 = 1) (hi : i % 4 = 3) :
    (∑ j ∈ range 4, q^((i+j+1)*(i+j)/2)) % 32 = 4 := by
  have h : ∀ a : Fin 32, a.val % 4 = 1 → ∀ b : Fin 16, b.val % 4 = 3 →
      (∑ j ∈ range 4, a.val^(((b.val+j+1)*(b.val+j)/2)%8)) % 32 = 4 := by
    decide +kernel
  refine Eq.trans ?_ (h ⟨q%32,by omega⟩ (by dsimp; omega) ⟨i%16,by omega⟩ (by dsimp; omega))
  rw [Finset.sum_nat_mod, Finset.sum_nat_mod (f := fun j => (q%32)^(((i%16+j+1)*(i%16+j)/2)%8))]
  exact congrArg (· % 32) (Finset.sum_congr rfl fun j _ =>
    power_term hq ((Nat.mod_modEq i 16).symm.add_right j))

lemma prime_power_mod {q k : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1) (hk : k % 4 = 2) :
    a (q^k) % 32 = (k+1) % 32 := by
  rw [power_prefix hq]
  obtain ⟨n, rfl⟩ : ∃ n, k = 4*n+2 := ⟨k/4,by omega⟩
  clear hk
  induction n with
  | zero =>
    have h : ∀ a : Fin 32, a.val % 4 = 1 → (1+a.val+a.val^3)%32 = 3 := by decide +kernel
    have hm := h ⟨q%32,by omega⟩ (by dsimp; omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
    have hq' := (Nat.mod_modEq q 32).symm
    exact Eq.trans ((hq'.add_left 1).add (hq'.pow 3)) hm
  | succ n ih =>
    rw [show 4*(n+1)+2+1 = 4*n+2+1+4 by omega, Finset.sum_range_add,
      Nat.add_mod, ih, power_block hq4 (by omega)]
    omega

lemma power_count {q k : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1) (ha : a (q^k) % 4 = 3) :
    a (q^k) % 32 = (k+1) % 32 := by
  apply prime_power_mod hq hq4
  have ht (i : ℕ) (_ : i ∈ range (k+1)) : q^((i+1)*i/2) % 4 = 1 := by
    rw [Nat.pow_mod,hq4,one_pow]
    decide
  rw [power_prefix hq, Finset.sum_nat_mod, Finset.sum_congr rfl ht,
    Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at ha
  omega

-- A prime divisor count makes m a prime power.
lemma odd_prime_count {m p : ℕ} (hm : 1024 < m) (h1 : m.minFac % 4 = 1)
    (ho : Odd p) (ha : a m % 4 = 3) (he : a m = 1 + p + p^3)
    (hd : m.divisors.card.Prime) :
    m.divisors.card % 32 = 3 ∨ m.divisors.card % 32 = 31 := by
  have hmk := prime_card_pow (show 1 < m by omega) hd
  have hp := Nat.minFac_prime (by omega : m ≠ 1)
  have h := power_count (k := m.divisors.card-1) hp h1 (by rw [← hmk]; exact ha)
  rw [← hmk, he] at h
  have htab : ∀ i : Fin 32, i.val%2 = 1 →
      (1+i.val+i.val^3)%32 = 3 ∨ (1+i.val+i.val^3)%32 = 31 := by decide
  have ht := htab ⟨p%32,by omega⟩ (by have := Nat.odd_iff.mp ho; dsimp; omega)
  have hx : (1+p+p^3)%32 = 3 ∨ (1+p+p^3)%32 = 31 := by
    simpa only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod] using ht
  have := hd.two_le
  omega

/- Initial divisors of multiples of 6 -/

lemma prefix_multiple {m k r : ℕ} {S : Finset ℕ}
    (small : m.divisors.filter (· ≤ k) = S)
    (h : r ∣ ∏ e ∈ S, e) :
    a m % r = (∑ d ∈ S, ∏ e ∈ S.filter (· ≤ d), e) % r := by
  refine a_prefix_mod small ?_
  intro d _ hd
  refine h.trans (Finset.prod_dvd_prod_of_subset _ _ (fun e => e) ?_)
  rw [← small]
  intro e he
  obtain ⟨he, hle⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨he, hle.trans hd.le⟩

lemma six_seven_nine {m p : ℕ} (hm : m % 60 = 30) (hp : p % 90 = 19)
    (he : a m = 1 + p + p^3) :
    ¬ 7 ∣ m ∧ p % 180 = if 9 ∣ m then 19 else 109 := by
  have hn : ¬7 ∣ m := by
    intro hy
    have hs : m.divisors.filter (· ≤ 7) = {1,2,3,5,6,7} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
      by_cases hl : d ≤ 7
      · interval_cases d <;> omega
      · omega
    have h : a m % 7 = 2 := (prefix_multiple (r := 7) hs (by decide)).trans (by decide)
    rw [he] at h
    have tab : ∀ x : Fin 7, (1 + x.val + x.val ^ 3) % 7 ≠ 2 := by decide
    apply tab ⟨p % 7, Nat.mod_lt _ (by decide)⟩
    simpa only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod] using h
  refine ⟨hn, ?_⟩
  have hm8 : a m % 8 = (if 9∣m then 7 else 3) := by
    split
    · have hs : m.divisors.filter (· ≤ 10) = {1,2,3,5,6,9,10} := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
        by_cases hl : d ≤ 10
        · interval_cases d <;> omega
        · omega
      exact (prefix_multiple (r := 8) hs (by decide)).trans (by decide)
    · have hs : m.divisors.filter (· ≤ 10) = {1,2,3,5,6,10} := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
        by_cases hl : d ≤ 10
        · interval_cases d <;> omega
        · omega
      exact (prefix_multiple (r := 8) hs (by decide)).trans (by decide)
  rw [he] at hm8
  have ht : ∀ x : Fin 8, x.val % 2 = 1 → (1+x.val+x.val^3)%8 = (1+2*x.val)%8 := by decide
  have h' := ht ⟨p % 8, Nat.mod_lt _ (by decide)⟩ (by change p % 8 % 2 = 1; omega)
  change (1+p%8+(p%8)^3)%8 = (1+2*(p%8))%8 at h'
  have ht' : (1+p+p^3)%8 = (1+2*p)%8 := by
    simpa only [Nat.add_mod, Nat.pow_mod, Nat.mul_mod, Nat.mod_mod] using h'
  rw [ht'] at hm8
  split_ifs at * <;> omega

lemma prefix_odd_cubic {m k p : ℕ} {S : Finset ℕ}
    (small : m.divisors.filter (· ≤ k) = S)
    (hp : Odd p) (he : a m = 1 + p + p^3) (r : ℕ) (hr : 0 < r)
    (h : r ∣ ∏ e ∈ S, e) :
    ∃ x : Fin r, (1 + (2*x.val+1) + (2*x.val+1)^3) % r =
      (∑ d ∈ S, ∏ e ∈ S.filter (· ≤ d), e) % r := by
  obtain ⟨q, rfl⟩ := hp
  refine ⟨⟨q % r, Nat.mod_lt _ hr⟩, ?_⟩
  rw [← prefix_multiple small h, he]
  dsimp
  simp only [Nat.pow_mod, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]

lemma multiple_nine {m p : ℕ} (hm : m % 60 = 30) (hn : ¬7 ∣ m) (h9 : 9 ∣ m)
    (hp : Odd p) (he : a m = 1 + p + p^3) :
    (11 ∣ m ↔ 13 ∣ m) ∧ ¬17 ∣ m := by
  let T := ({11,13,17} : Finset ℕ).filter (· ∣ m)
  have hs : m.divisors.filter (· ≤ 18) = {1,2,3,5,6,9,10,15,18} ∪ T := by
    ext d
    simp only [T, mem_union, mem_filter, Nat.mem_divisors, mem_insert, mem_singleton]
    by_cases hl : d ≤ 18
    · interval_cases d <;> omega
    · omega
  have tab : ∀ U ∈ ({11,13,17} : Finset ℕ).powerset,
      let S := ({1,2,3,5,6,9,10,15,18} : Finset ℕ) ∪ U
      (∀ r ∈ ({13,16,17} : Finset ℕ), r ∣ ∏ e ∈ S, e →
        ∃ x : Fin r, (1 + (2*x.val+1) + (2*x.val+1)^3) % r =
          (∑ d ∈ S, ∏ e ∈ S.filter (· ≤ d), e) % r) →
      (11 ∈ U ↔ 13 ∈ U) ∧ 17 ∉ U := by decide +kernel
  have hu := tab T (mem_powerset.mpr (filter_subset _ _)) (fun r hr =>
    prefix_odd_cubic hs hp he r (by
      simp only [mem_insert, mem_singleton] at hr
      omega))
  simpa [T] using hu

lemma not_multiple_nine {m p : ℕ} (hm : m % 60 = 30) (hn : ¬7 ∣ m) (h9 : ¬9 ∣ m)
    (hp : Odd p) (he : a m = 1 + p + p^3) :
    ¬11 ∣ m ∧ (13 ∣ m ∨ 17 ∣ m ∨ 23 ∣ m ∨ 25 ∣ m) := by
  have h11 : ¬11 ∣ m := by
    intro hy
    have hs : m.divisors.filter (· ≤ 11) = {1,2,3,5,6,10,11} := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, mem_insert, mem_singleton]
      by_cases hl : d ≤ 11
      · interval_cases d <;> omega
      · omega
    exact (by decide : ¬ ∃ x : Fin 11, (1 + (2*x.val+1) + (2*x.val+1)^3) % 11 = 6)
      (prefix_odd_cubic hs hp he 11 (by decide) (by decide))
  refine ⟨h11, ?_⟩
  by_contra! h
  obtain ⟨h13, h17, h23, h25⟩ := h
  let T := ({19,29} : Finset ℕ).filter (· ∣ m)
  have hs : m.divisors.filter (· ≤ 30) = {1,2,3,5,6,10,15,30} ∪ T := by
    ext d
    simp only [T, mem_union, mem_filter, Nat.mem_divisors, mem_insert, mem_singleton]
    by_cases hl : d ≤ 30
    · interval_cases d <;> omega
    · omega
  have tab : ∀ U ∈ ({19,29} : Finset ℕ).powerset,
      let S := ({1,2,3,5,6,10,15,30} : Finset ℕ) ∪ U
      ¬ (∀ r ∈ ({16,19,29} : Finset ℕ), r ∣ ∏ e ∈ S, e →
        ∃ x : Fin r, (1 + (2*x.val+1) + (2*x.val+1)^3) % r =
          (∑ d ∈ S, ∏ e ∈ S.filter (· ≤ d), e) % r) := by decide +kernel
  exact tab T (mem_powerset.mpr (filter_subset _ _)) (fun r hr =>
    prefix_odd_cubic hs hp he r (by
      simp only [mem_insert, mem_singleton] at hr
      omega))

/- Initial divisors of multiples of 4 away from 3 -/

lemma four_cubic_mod {p : ℕ} (hp : p % 4 = 1) :
    (1 + p + p ^ 3) % 32 = 3 := by
  have tab : ∀ x : Fin 32, x.val % 4 = 1 → (1 + x.val + x.val ^ 3) % 32 = 3 := by decide
  have h := tab ⟨p % 32, Nat.mod_lt _ (by decide)⟩
  change p % 32 % 4 = 1 → (1 + p % 32 + (p % 32) ^ 3) % 32 = 3 at h
  rw [Nat.mod_mod_of_dvd p (by decide : 4 ∣ 32)] at h
  simpa only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod] using h hp

lemma seven_cubic_mod {p : ℕ} (hp : p % 4 = 1) (h : (1 + p + p ^ 3) % 448 = 67) :
    p % 112 = 37 ∨ p % 112 = 65 := by
  have tab : ∀ x : Fin 448, x.val % 4 = 1 → (1 + x.val + x.val ^ 3) % 448 = 67 →
      x.val % 112 = 37 ∨ x.val % 112 = 65 := by decide +kernel
  have ht := tab ⟨p % 448, Nat.mod_lt _ (by decide)⟩
  change p % 448 % 4 = 1 → (1 + p % 448 + (p % 448) ^ 3) % 448 = 67 →
    p % 448 % 112 = 37 ∨ p % 448 % 112 = 65 at ht
  rw [Nat.mod_mod_of_dvd p (by decide : 112 ∣ 448), Nat.mod_mod_of_dvd p (by decide : 4 ∣ 448)] at ht
  apply ht hp
  simpa only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod] using h

-- Each later prefix contains all of S and the next divisor t.
lemma next_prefix_mod {m k t r : ℕ} {S : Finset ℕ}
    (small : m.divisors.filter (· ≤ k) = S) (ht : t ∈ m.divisors)
    (hnext : ∀ d ∈ m.divisors, k < d → t ≤ d)
    (hr : r ∣ ∏ e ∈ insert t S, e) :
    a m % r = (∑ d ∈ S, ∏ e ∈ S.filter (· ≤ d), e) % r := by
  apply a_prefix_mod small
  intro d hd hkd
  refine hr.trans (prod_dvd_prod_of_subset _ _ (fun e => e) ?_)
  intro e he
  rcases mem_insert.mp he with rfl | he
  · exact mem_filter.mpr ⟨ht, hnext d hd hkd⟩
  · rw [← small] at he
    obtain ⟨he, hle⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨he, hle.trans hkd.le⟩

lemma first_seven {m : ℕ} (hm : 0 < m) (h4 : 4 ∣ m) (h3 : ¬ 3 ∣ m) :
    m.divisors.filter (· ≤ 7) =
      (if 5 ∣ m then (if 7 ∣ m then {1,2,4,5,7} else {1,2,4,5})
       else (if 7 ∣ m then {1,2,4,7} else {1,2,4})) := by
  have h2 : 2 ∣ m := by omega
  have h6 : ¬ 6 ∣ m := by omega
  ext d
  by_cases hd : d ≤ 7
  · interval_cases d <;> split_ifs <;> simp [Nat.mem_divisors, hm.ne', *]
  · split_ifs <;> simp only [mem_filter, mem_insert, mem_singleton] <;> omega

-- Modulo 32 the prefix through 7 must give 3, since 8 is the next divisor.
-- This forces 1, 2, 4, 7, 8, whose last product is 448.
lemma eight_case {m p : ℕ} (hm : 0 < m) (h8 : 8 ∣ m) (h3 : ¬ 3 ∣ m)
    (hp : p % 4 = 1) (he : a m = 1 + p + p ^ 3) :
    7 ∣ m ∧ ¬ 5 ∣ m ∧ (p % 112 = 37 ∨ p % 112 = 65) := by
  have hs := first_seven hm (by omega) h3
  have ht : 8 ∈ m.divisors := Nat.mem_divisors.mpr ⟨h8, hm.ne'⟩
  have hu : ∀ d ∈ m.divisors, 7 < d → 8 ≤ d := fun _ _ h => h
  have h32 : a m % 32 = 3 := he.symm ▸ four_cubic_mod hp
  split_ifs at hs with h5 h7 h7
  · have hx : a m % 32 = 11 := (next_prefix_mod hs ht hu (by decide : 32 ∣ _)).trans (by decide)
    omega
  · have hx : a m % 32 = 19 := (next_prefix_mod hs ht hu (by decide : 32 ∣ _)).trans (by decide)
    omega
  · have hx : a m % 448 = 67 := (next_prefix_mod hs ht hu (by decide : 448 ∣ _)).trans (by decide)
    rw [he] at hx
    exact ⟨h7, h5, seven_cubic_mod hp hx⟩
  · have hx : a m % 32 = 11 := (next_prefix_mod hs ht hu (by decide : 32 ∣ _)).trans (by decide)
    omega

-- A prime t dividing p³+p−10 either divides p−2 or admits a square root of −1.
lemma fourth_factor {p t : ℕ} (ht : t.Prime) (ht5 : 5 ≤ t)
    (hv : (1 + p + p ^ 3) % t = 11 % t) :
    t ∣ p - 2 ∨ (t % 4 = 1 ∧ t ∣ (p + 1)^2 + 4) := by
  have hd : t ∣ 1 + p + p ^ 3 - 11 := Nat.ModEq.dvd' hv.symm
  have eq : 1 + p + p ^ 3 - 11 = (p - 2) * ((p+1)^2 + 4) := by
    rw [Nat.sub_mul]
    have hid : p * ((p + 1)^2 + 4) + 11 = 1 + p + p^3 + 2 * ((p + 1)^2 + 4) := by ring
    omega
  rw [eq] at hd
  rcases ht.dvd_mul.mp hd with h | h
  · exact Or.inl h
  refine Or.inr ⟨?_, h⟩
  let _ : Fact t.Prime := ⟨ht⟩
  have hz : (((p + 1)^2 + 4 : ℕ) : ZMod t) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  have h2 : (2 : ZMod t) ≠ 0 := by
    have hn : ¬ t ∣ 2 := fun hh => (show ¬ t ≤ 2 by omega) (Nat.le_of_dvd (by decide) hh)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 t).mp hn
  have hx : ((p : ZMod t) + 1)^2 = - (2 : ZMod t)^2 := by linear_combination hz
  have := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' h2 hx
  obtain ⟨k, hk⟩ := ht.odd_of_ne_two (by omega)
  omega

-- If 4 divides m exactly, the next divisor after 4 must be an odd prime.
lemma exact_four_case {m p : ℕ} (hm : 4 < m) (h4 : 4 ∣ m) (h8 : ¬ 8 ∣ m) (h3 : ¬ 3 ∣ m)
    (he : a m = 1 + p + p ^ 3) :
    ∃ t : ℕ, t.Prime ∧ 5 ≤ t ∧ t ∣ m ∧
      (∀ d : ℕ, d ∣ m → 4 < d → t ≤ d) ∧
      (t ∣ p - 2 ∨ (t % 4 = 1 ∧ t ∣ (p + 1)^2 + 4)) := by
  let S := m.divisors.filter (4 < ·)
  have hn : S.Nonempty := ⟨m, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩, hm⟩⟩
  let t := S.min' hn
  have ht : t ∈ S := S.min'_mem hn
  obtain ⟨htm, ht5⟩ := mem_filter.mp ht
  have htd : t ∣ m := Nat.dvd_of_mem_divisors htm
  have hmin : ∀ d ∈ m.divisors, 4 < d → t ≤ d :=
    fun d hd h => S.min'_le d (mem_filter.mpr ⟨hd,h⟩)
  have hmin' : ∀ d : ℕ, d ∣ m → 4 < d → t ≤ d :=
    fun d hd => hmin d (Nat.mem_divisors.mpr ⟨hd,by omega⟩)
  have hnp : ¬ 2 ∣ t := by
    rintro ⟨k, hk⟩
    have hd : k ∣ m := dvd_trans ⟨2, hk.trans (mul_comm 2 k)⟩ htd
    have hne6 : t ≠ 6 := fun h => h3 ((by decide : 3 ∣ 6).trans (h ▸ htd))
    have hne8 : t ≠ 8 := fun h => h8 (h ▸ htd)
    have := hmin' k hd (by omega)
    omega
  have htpr : t.Prime := by
    by_contra h
    have hs := Nat.minFac_sq_le_self (by omega : 0 < t) h
    have hf := Nat.minFac_prime (by omega : t ≠ 1)
    have hf2 := hf.two_le
    have hfne2 := (Nat.minFac_eq_two_iff t).not.mpr hnp
    have hfne3 : t.minFac ≠ 3 := fun e => h3 (e ▸ (Nat.minFac_dvd t).trans htd)
    have hfne4 : t.minFac ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hf)
    have := hmin' t.minFac ((Nat.minFac_dvd t).trans htd) (by omega)
    nlinarith
  refine ⟨t, htpr, ht5, htd, hmin', fourth_factor htpr ht5 ?_⟩
  have h2 : 2 ∣ m := by omega
  have hsmall : m.divisors.filter (· ≤ 4) = ({1,2,4} : Finset ℕ) := by
    ext d
    by_cases hd : d ≤ 4
    · interval_cases d <;> simp [Nat.mem_divisors, h2, h3, h4, show m ≠ 0 by omega]
    · simp only [mem_filter, mem_insert, mem_singleton]
      omega
  rw [← he, next_prefix_mod hsmall htm hmin (dvd_prod_of_mem (fun e => e) (mem_insert_self _ _))]
  have hsum : (∑ d ∈ ({1,2,4} : Finset ℕ), ∏ e ∈ ({1,2,4} : Finset ℕ).filter (· ≤ d), e) = 11 :=
    by decide
  rw [hsum]

/- The first two odd primes when 2 divides m exactly once -/

-- Below 2t the only even divisor is 2. Thus each prefix from t up to
-- (but excluding) 2t contributes exactly 2 modulo 4. All later ones vanish.
lemma cluster {m t : ℕ} (hm : 0 < m) (h2 : 2 ∣ m) (ht : t.Prime) (ht5 : 5 ≤ t)
    (htm : t ∣ m) (hmin : ∀ d : ℕ, d ∣ m → 2 < d → t ≤ d) (ha : a m % 4 = 3) :
    Even (m.divisors.filter (fun d => t ≤ d ∧ d < 2*t)).card := by
  have ho := ht.odd_of_ne_two (by omega)
  have h2t : 2 * t ∣ m := ho.coprime_two_left.mul_dvd_of_dvd_of_dvd h2 htm
  have two : 2 ∈ m.divisors := Nat.mem_divisors.mpr ⟨h2,hm.ne'⟩
  have one : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr hm.ne'
  have step (d : ℕ) (hd : d ∈ m.divisors) :
      (∏ e ∈ m.divisors.filter (· ≤ d), e) % 4 =
      (if d = 1 then 1 else 0) + (if d = 2 then 2 else 0) +
        (if t ≤ d ∧ d < 2*t then 2 else 0) := by
    have hpos := Nat.pos_of_mem_divisors hd
    by_cases h : d = 1
    · subst d
      have hf : m.divisors.filter (· ≤ 1) = {1} := by
        ext x
        rw [mem_filter, mem_singleton]
        exact ⟨fun ⟨hx,hl⟩ => le_antisymm hl (Nat.pos_of_mem_divisors hx), by rintro rfl; exact ⟨one,le_rfl⟩⟩
      simp [hf, show ¬ t ≤ 1 by omega]
    by_cases hb : d < 2*t
    · have htwo : 2 ∈ m.divisors.filter (· ≤ d) := mem_filter.mpr ⟨two,by omega⟩
      have hodd : Odd (∏ e ∈ (m.divisors.filter (· ≤ d)).erase 2, e) := by
        refine prod_induction id Odd (fun _ _ => Odd.mul) (by decide) ?_
        intro e he
        obtain ⟨hn,he⟩ := mem_erase.mp he
        obtain ⟨he,hle⟩ := mem_filter.mp he
        rcases lt_or_gt_of_ne hn with hl|hl
        · have : e = 1 := by have := Nat.pos_of_mem_divisors he; omega
          change Odd e
          rw [this]
          decide
        have htm' := Nat.dvd_of_mem_divisors he
        have hl' := hmin e htm' hl
        rcases hl'.eq_or_lt with heq|hgt
        · exact heq ▸ ho
        exact (close_prime ht5 hmin hgt (by omega) htm').odd_of_ne_two (by omega)
      rw [← mul_prod_erase _ (fun x => x) htwo]
      obtain ⟨k,hk⟩ := hodd
      rw [hk]
      have := hmin d (Nat.dvd_of_mem_divisors hd)
      split_ifs <;> omega
    · have hsub : ({2, 2*t} : Finset ℕ) ⊆ m.divisors.filter (· ≤ d) := by
        intro e he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl
        · exact mem_filter.mpr ⟨two, by omega⟩
        · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h2t,hm.ne'⟩, by omega⟩
      have hv : 4 ∣ ∏ e ∈ m.divisors.filter (· ≤ d), e := by
        apply dvd_trans _ (prod_dvd_prod_of_subset _ _ (fun e => e) hsub)
        rw [prod_insert (by simp; omega), prod_singleton]
        exact ⟨t, by ring⟩
      rw [Nat.mod_eq_zero_of_dvd hv]
      split_ifs <;> omega
  unfold a at ha
  rw [sum_nat_mod, sum_congr rfl step, sum_add_distrib, sum_add_distrib,
    sum_ite_eq' _ 1, sum_ite_eq' _ 2, if_pos one, if_pos two, ← sum_filter,
    sum_const, smul_eq_mul] at ha
  rw [Nat.even_iff]
  omega

-- Reducing the sum through t modulo 2tu tests the two primes simultaneously.
lemma fourth_residue {m t : ℕ} (hm : 0 < m) (ht5 : 5 ≤ t)
    (h2 : 2 ∣ m) (htm : t ∣ m) (hmin : ∀ d : ℕ, d ∣ m → 2 < d → t ≤ d)
    (hc : Even (m.divisors.filter (fun d => t ≤ d ∧ d < 2*t)).card) :
    ∃ u : ℕ, u.Prime ∧ t < u ∧ u < 2*t ∧ u ∣ m ∧
      (∀ d : ℕ, d ∣ m → t < d → u ≤ d) ∧ a m % (2*t*u) = 3 + 2*t := by
  let S := m.divisors.filter (fun d => t ≤ d ∧ d < 2*t)
  have ht : t ∈ S := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨htm,hm.ne'⟩,le_rfl,by omega⟩
  have hn : (S.erase t).Nonempty := by
    have hpos : 0 < S.card := card_pos.mpr ⟨t, ht⟩
    have hcard := card_erase_add_one ht
    change Even S.card at hc
    rw [Nat.even_iff] at hc
    exact card_pos.mp (by omega)
  let u := (S.erase t).min' hn
  obtain ⟨hne,hu⟩ := mem_erase.mp ((S.erase t).min'_mem hn)
  obtain ⟨hud,hlo,hhi⟩ := mem_filter.mp hu
  have hu' : t < u := lt_of_le_of_ne hlo (Ne.symm hne)
  have hud' : u ∣ m := Nat.dvd_of_mem_divisors hud
  have humin : ∀ d : ℕ, d ∣ m → t < d → u ≤ d := by
    intro d hd htd
    by_cases h : d < 2*t
    · exact (S.erase t).min'_le d (mem_erase.mpr ⟨htd.ne',
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩, htd.le,h⟩⟩)
    · exact hhi.le.trans (le_of_not_gt h)
  refine ⟨u, close_prime ht5 hmin hu' hhi hud', hu', hhi, hud', humin, ?_⟩
  have small : m.divisors.filter (· ≤ t) = ({1, 2, t} : Finset ℕ) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, hle⟩
      have := Nat.pos_of_mem_divisors hd
      have := hmin d (Nat.dvd_of_mem_divisors hd)
      omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨Nat.one_mem_divisors.mpr hm.ne', by omega⟩
      · exact ⟨Nat.mem_divisors.mpr ⟨h2, hm.ne'⟩, by omega⟩
      · exact ⟨Nat.mem_divisors.mpr ⟨htm, hm.ne'⟩, le_rfl⟩
  have first : (∑ d ∈ ({1, 2, t} : Finset ℕ),
      ∏ e ∈ ({1, 2, t} : Finset ℕ).filter (· ≤ d), e) = 3 + 2*t := by
    have h1 : 1 ∉ ({2, t} : Finset ℕ) := by simp; omega
    have h2' : 2 ∉ ({t} : Finset ℕ) := by simp; omega
    rw [Finset.sum_insert h1, Finset.sum_insert h2', Finset.sum_singleton]
    simp [Finset.filter_insert, Finset.filter_singleton, show ¬ t ≤ 1 by omega,
      show ¬ t ≤ 2 by omega, show 1 ≤ t by omega, show 2 ≤ t by omega, h1, h2']
    omega
  have hs : 2*t*u ∣ ∏ e ∈ insert u ({1,2,t} : Finset ℕ), e := by
    have hu1 : u ∉ ({1,2,t} : Finset ℕ) := by simp; omega
    rw [prod_insert hu1, prod_insert (by simp; omega), prod_insert (by simp; omega),
      prod_singleton, one_mul, mul_comm u]
  have hu2 : u ∈ m.divisors := hud
  rw [next_prefix_mod small hu2 (fun d hd => humin d (Nat.dvd_of_mem_divisors hd)) hs,
    first, Nat.mod_eq_of_lt (by nlinarith : 3 + 2*t < 2*t*u)]

-- Peeling the largest entry, as in the parent reduction.
lemma insert_last {S : Finset ℕ} {x : ℕ} (h : ∀ y ∈ S, y < x) :
    (∑ d ∈ insert x S, ∏ e ∈ (insert x S).filter (· ≤ d), e) =
      x * (∏ e ∈ S, e) + ∑ d ∈ S, ∏ e ∈ S.filter (· ≤ d), e := by
  have hn : x ∉ S := fun hx => (h _ hx).false
  rw [sum_insert hn, filter_eq_self.mpr (by
    intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · exact le_rfl
    · exact (h d hd).le), prod_insert hn]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  rw [filter_insert, if_neg (h d hd).not_ge]

set_option maxHeartbeats 900000 in
lemma eight_value {m t u : ℕ} (ht : 5 ≤ t) (hlo : t < u) (hhi : u < 2*t)
    (hd : m.divisors.card = 8) (hm : m = 2*t*u) :
    a m = m^4 + m^3 + 2*m^2 + 2*t*m + m + 2*t + 3 := by
  let S : Finset ℕ := {m, t*u, 2*u, 2*t, u, t, 2, 1}
  have hl : 2*u < t*u := by nlinarith
  have hh : t*u < m := by nlinarith
  have hs : S ⊆ m.divisors := by
    intro x hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_, by omega⟩
    simp only [S, mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact dvd_refl _
    · exact ⟨2, by rw [hm]; ring⟩
    · exact ⟨t, by rw [hm]; ring⟩
    · exact ⟨u, hm⟩
    · exact ⟨2*t, by rw [hm]; ring⟩
    · exact ⟨2*u, by rw [hm]; ring⟩
    · exact ⟨t*u, by rw [hm]; ring⟩
    · exact one_dvd _
  have eq := eq_of_subset_of_card_le hs (by
    rw [hd]
    unfold S
    repeat rw [card_insert_of_notMem (by simp <;> omega)]
    rw [card_singleton])
  rw [a, ← eq]
  unfold S
  repeat rw [insert_last (by simp only [mem_insert, mem_singleton]; intros; omega)]
  simp only [sum_singleton, filter_singleton, le_refl, if_true, prod_singleton]
  repeat rw [prod_insert (by simp <;> omega)]
  try simp only [prod_singleton]
  rw [hm]
  ring

-- With eight divisors only two residues of u modulo 16 survive for any t.
lemma eight_residues {m t u p : ℕ} (ht : 5 ≤ t) (hlo : t < u) (hhi : u < 2*t)
    (ht' : Odd t) (hu' : Odd u) (ho : Odd p) (he : a m = 1 + p + p^3)
    (hd : m.divisors.card = 8) (hm : m = 2*t*u) :
    (u+2*t) % 16 = 7 ∨ u % 16 = (4*t+3) % 16 := by
  let f := fun t u : ℕ =>
    let n := 2*t*u
    n^4 + n^3 + 2*n^2 + 2*t*n + n + 2*t + 3
  have hc : ∀ i : Fin 32, i.val % 2 = 1 →
      (1+i.val+i.val^3)%32 = 3 ∨ (1+i.val+i.val^3)%32 = 31 := by decide
  have hp := hc ⟨p%32,by omega⟩ (by have := Nat.odd_iff.mp ho; dsimp; omega)
  have heq : f (t%32) (u%32) % 32 = (1+p%32+(p%32)^3)%32 := by
    have h := (eight_value ht hlo hhi hd hm).symm.trans he
    rw [hm] at h
    have xt := Nat.mod_modEq t 32
    have xu := Nat.mod_modEq u 32
    have xp := Nat.mod_modEq p 32
    have xm := (xt.mul_left 2).mul xu
    have hl := ((((((xm.pow 4).add (xm.pow 3)).add ((xm.pow 2).mul_left 2)).add
      ((xt.mul_left 2).mul xm)).add xm).add (xt.mul_left 2)).add_right 3
    have hr := (xp.add_left 1).add (xp.pow 3)
    rw [h] at hl
    exact hl.trans hr.symm
  have tab : ∀ a b : Fin 32, a.val%2 = 1 → b.val%2 = 1 →
      (f a.val b.val % 32 = 3 ∨ f a.val b.val % 32 = 31) →
      (b.val+2*a.val)%16 = 7 ∨ b.val%16 = (4*a.val+3)%16 := by
    unfold f
    decide +kernel
  have h := tab ⟨t%32,by omega⟩ ⟨u%32,by omega⟩
    (by have := Nat.odd_iff.mp ht'; dsimp; omega) (by have := Nat.odd_iff.mp hu'; dsimp; omega)
    (by dsimp only; rw [heq]; exact hp)
  dsimp only at h
  omega

/- Cube gaps for 15 and 18 divisors, and multiples of 6 with 16 divisors -/

-- The leading three terms force 9p = 9s^5 + 3s^3 + (3q-1)s.
lemma fifteen_cube {s q p E : ℕ} (hs : 33 ≤ s) (hq : 2 ≤ q) (hqs : 3*q ≤ s)
    (h3 : ¬ 3 ∣ s) (hE : 3*E ≤ s^10)
    (he : 1+p+p^3 = s^15+s^13+q*s^11+E) : False := by
  obtain ⟨t,ht⟩ : ∃ t, 3*q*s = s+1+t := Nat.exists_eq_add_of_le (by nlinarith)
  have ht2 : t ≤ s^2 := by nlinarith [Nat.mul_le_mul_right s hqs]
  let L := 9*s^5+3*s^3
  have ha : (9*p)^3 + 81*(9*p) + 729 =
      729*s^15 + 729*s^13 + 243*s^10*(s+1+t) + 729*E := by
    rw [←ht]
    nlinarith only [he]
  have hi : 9*p < L+t+2 := by
    by_contra! h
    have hu : 729*s^15 + 729*s^13 + 243*s^10*(s+1+t) + 243*s^10 ≤ (L+t+2)^3 := by
      unfold L
      ring_nf
      omega
    have := Nat.pow_le_pow_left h 3
    omega
  have lo : L+t < 9*p := by
    by_contra! h
    have h₁ : (L+t)^3 + 243*s^10*s^2 ≤ (L+s^2)^3 + 243*s^10*t := by
      have ha₁ := Nat.mul_le_mul_left (162*s^8+27*s^6) ht2
      have ha₂ := Nat.mul_le_mul_left (3*L) (Nat.pow_le_pow_left ht2 2)
      have ha₃ := Nat.pow_le_pow_left ht2 3
      unfold L at *
      nlinarith only [ha₁,ha₂,ha₃]
    have h₂ : (L+s^2)^3 + 81*(L+s^2) + 729 <
        729*s^15 + 729*s^13 + 243*s^10*(s+1) + 243*s^10*s^2 := by
      unfold L
      obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hs
      rw [hx]
      ring_nf
      omega
    have := Nat.pow_le_pow_left h 3
    rw [mul_add _ (s+1) t] at ha
    omega
  unfold L at *
  have ht3 : 3 ∣ 3*q*s := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  omega

-- Find a divisor strictly beyond the least prime factor, but small enough
-- for its complementary divisor to give a sharp bound on the tail.
lemma fifteen_divisor {m s : ℕ} (hm : m = s^2) (hs : 33 ≤ s) (h3 : ¬ 3 ∣ m)
    (hc : m.divisors.card = 15) :
    ∃ d : ℕ, d ∣ m ∧ m.minFac < d ∧ 4*m.minFac*d ≤ s := by
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime (by nlinarith)
  have hqs : q ∣ s := hq.dvd_of_dvd_pow (hm ▸ Nat.minFac_dvd m : q ∣ s^2)
  by_cases h2 : q = 2
  · have h4 : 4 ∣ m := by rw [hm]; exact pow_dvd_pow_of_dvd (h2 ▸ hqs : 2 ∣ s) 2
    exact ⟨4,h4,by change q < 4; omega,by change 4*q*4 ≤ s; omega⟩
  have hq4 : 4 ≤ q := by
    have hn : q ≠ 3 := fun e => h3 (e ▸ (Nat.minFac_dvd m : q ∣ m))
    have := hq.two_le
    omega
  have hsmall (i : ℕ) (hi : i < 7) : s ≠ q^i := by
    intro he
    rw [hm,he,←pow_mul,Nat.divisors_prime_pow hq,card_map,card_range] at hc
    omega
  obtain ⟨r, hr⟩ := hqs
  have hr1 : 1 < r := by
    have h := hsmall 1 (by decide)
    rw [pow_one] at h
    by_contra! hle
    interval_cases r <;> simp_all
  have hrm : r ∣ m := dvd_trans ⟨q,hr.trans (mul_comm q r)⟩
    (by rw [hm]; exact dvd_pow_self s (by decide))
  have hrp : ¬ r.Prime := by
    intro hp
    have hne : q ≠ r := fun e => hsmall 2 (by decide) (by rw [hr,e,pow_two])
    have co := ((Nat.coprime_primes hq hp).mpr hne).pow 2 2
    rw [hm,hr,mul_pow,co.card_divisors_mul,Nat.divisors_prime_pow hq,
      Nat.divisors_prime_pow hp,card_map,card_map,card_range] at hc
    omega
  obtain ⟨d,hd⟩ := Nat.minFac_dvd r
  have hd1 : 1 < d := by
    by_contra! hle
    interval_cases d
    · simp at hd; omega
    · rw [mul_one] at hd
      exact hrp (hd.symm ▸ (Nat.minFac_prime (by omega : r ≠ 1)))
  have hdr : d ∣ r := ⟨r.minFac, hd.trans (mul_comm _ _)⟩
  have hl : q ≤ r.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : r ≠ 1)).one_lt ((Nat.minFac_dvd r).trans hrm)
  have hu := Nat.minFac_le_of_dvd hd1 hdr
  have hne : q < d := by
    by_contra! h
    apply hsmall 3 (by decide)
    rw [hr,hd,show r.minFac = q by omega,show d = q by omega]
    ring
  refine ⟨d,hdr.trans hrm,hne,?_⟩
  change 4*q*d ≤ s
  rw [hr,hd]
  nlinarith only [Nat.mul_le_mul_right (q*d) (hq4.trans hl)]

-- After the two largest divisors are removed, the next two are at
-- least 4qs and s. This controls the sum of all remaining prefixes.
lemma fifteen_tail {T : Finset ℕ} {s q : ℕ} (hs : 33 ≤ s) (hq : 2 ≤ q)
    (hT : ∀ i ∈ T, 0 < i) (hc : T.card = 13) (hsm : s ∈ T)
    (hl : ∃ v ∈ T, 4*q*s ≤ v) (hp : (∏ i ∈ T, i) = q*s^11) :
    ∃ E, (∑ d ∈ T, ∏ i ∈ T.filter (· ≤ d), i) = q*s^11 + E ∧ 3*E ≤ s^10 := by
  let w := T.max' ⟨s,hsm⟩
  have hw : w ∈ T := T.max'_mem _
  have hw' : ∀ i ∈ T, i ≤ w := fun i hi => T.le_max' i hi
  obtain ⟨v,hv,hv'⟩ := hl
  have hbw := hv'.trans (hw' _ hv)
  let U := T.erase w
  have hsu : s ∈ U := mem_erase.mpr ⟨by nlinarith,hsm⟩
  let u := U.max' ⟨s,hsu⟩
  have hu : u ∈ U := U.max'_mem _
  have hbu : s ≤ u := U.le_max' s hsu
  let V := U.erase u
  let f := fun d => ∏ i ∈ T.filter (· ≤ d), i
  have bound (d : ℕ) (S : Finset ℕ) (hS : S ⊆ T) (hsub : T.filter (· ≤ d) ⊆ S) :
      f d ≤ ∏ i ∈ S, i := Nat.le_of_dvd
    (Finset.prod_pos (fun i hi => hT _ (hS hi))) (Finset.prod_dvd_prod_of_subset _ _ id hsub)
  have hUT : U ⊆ T := erase_subset _ _
  have hVU : V ⊆ U := erase_subset _ _
  have hU (d : ℕ) (hd : d ∈ U) : T.filter (· ≤ d) ⊆ U := by
    have := hw' _ (hUT hd)
    have := (mem_erase.mp hd).1
    intro i hi
    obtain ⟨hi,hle⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨by omega,hi⟩
  have hfu := bound u U hUT (hU u hu)
  have hV : (∑ d ∈ V, f d) ≤ 11 * ∏ i ∈ V, i := by
    have hcv : V.card = 11 := by
      dsimp [V]
      rw [card_erase_of_mem hu]
      dsimp [U]
      rw [card_erase_of_mem hw,hc]
    rw [← hcv, ← smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro d hd
    apply bound d V (hVU.trans hUT)
    intro i hi
    have := U.le_max' d (hVU hd)
    have := (mem_erase.mp hd).1
    have := (mem_filter.mp hi).2
    exact mem_erase.mpr ⟨by omega,hU d (hVU hd) hi⟩
  refine ⟨∑ d ∈ U, f d, ?_, ?_⟩
  · rw [← add_sum_erase _ _ hw, filter_eq_self.mpr hw', hp]
  · have h₁ : 33*(∏ i ∈ V, i) ≤ ∏ i ∈ U, i := by
      calc
        _ ≤ u * (∏ i ∈ V, i) := Nat.mul_le_mul_right _ (hs.trans hbu)
        _ = _ := mul_prod_erase _ id hu
    have h₂ : 3*(∑ d ∈ U, f d) ≤ 4*(∏ i ∈ U, i) := by
      rw [← add_sum_erase _ _ hu]
      change 3 * (f u + ∑ d ∈ V, f d) ≤ _
      omega
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < q*s)
    calc
      _ ≤ q*s*(4*(∏ i ∈ U, i)) := Nat.mul_le_mul_left _ h₂
      _ = 4*q*s*(∏ i ∈ U, i) := by ring
      _ ≤ w*(∏ i ∈ U, i) := Nat.mul_le_mul_right _ hbw
      _ = ∏ i ∈ T, i := mul_prod_erase _ id hw
      _ = q*s*s^10 := by rw [hp]; ring

lemma fifteen_gap {m p : ℕ} (hm : 1024 < m) (h3 : ¬ 3 ∣ m) (hc : m.divisors.card = 15)
    (he : a m = 1+p+p^3) : False := by
  have hm0 : 0 < m := by omega
  obtain ⟨s,hsq⟩ := odd_card_square hm0 (by rw [hc]; decide)
  have hs : 33 ≤ s := by nlinarith
  obtain ⟨d,hd,hqd,hb⟩ := fifteen_divisor hsq hs h3 hc
  let q := m.minFac
  have hq : 2 ≤ q := (Nat.minFac_prime (by omega : m ≠ 1)).two_le
  have hqm : q ∣ m := Nat.minFac_dvd m
  change q < d at hqd
  change 4*q*d ≤ s at hb
  have hqs : 3*q ≤ s := by nlinarith
  let z := m/q
  let T := (m.divisors.erase m).erase z
  have hmem {t : ℕ} (ht : t ∣ m) (hgt : q < t) : m/t ∈ T := by
    have hne : m/t ≠ m/q := by
      intro h
      have := congrArg (m / ·) h
      rw [Nat.div_div_self ht hm0.ne', Nat.div_div_self hqm hm0.ne'] at this
      omega
    exact mem_erase.mpr ⟨hne,mem_erase.mpr ⟨(Nat.div_lt_self hm0 (by omega)).ne,
      Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd ht,hm0.ne'⟩⟩⟩
  have hsm : s ∈ T := by
    have h := hmem (t := s) (by rw [hsq]; exact dvd_pow_self s (by decide)) (by omega)
    rw [show m/s = s by rw [hsq,pow_two,Nat.mul_div_cancel _ (by omega : 0 < s)]] at h
    exact h
  have hbig : ∃ v ∈ T, 4*q*s ≤ v := by
    refine ⟨m/d,hmem hd hqd,(Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr ?_⟩
    nlinarith only [Nat.mul_le_mul_right s hb,hsq]
  have hmn := Nat.mem_divisors_self m hm0.ne'
  have hzm : z ∈ m.divisors.erase m := mem_erase.mpr ⟨(Nat.div_lt_self hm0 hq).ne,
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hqm,hm0.ne'⟩⟩
  have hcard : T.card = 13 := by
    dsimp only [T]
    rw [card_erase_of_mem hzm,card_erase_of_mem hmn,hc]
  have hpos : ∀ i ∈ T, 0 < i := fun i hi =>
    Nat.pos_of_mem_divisors (mem_of_mem_erase (mem_of_mem_erase hi))
  have hP : (∏ i ∈ m.divisors, i) = s^15 := by
    apply Nat.pow_left_injective (by decide : 2 ≠ 0)
    dsimp only
    rw [OMA.T67Bounds.product_square,hc,hsq]
    ring
  have hB : (∏ i ∈ m.divisors.erase m, i) = s^13 := by
    apply Nat.eq_of_mul_eq_mul_left hm0
    rw [mul_prod_erase _ (fun i => i) hmn, hP, hsq]
    ring
  have hC : (∏ i ∈ T, i) = q*s^11 := by
    have hz : z*q = m := Nat.div_mul_cancel hqm
    apply Nat.eq_of_mul_eq_mul_left (show 0 < z by nlinarith)
    calc
      _ = ∏ i ∈ m.divisors.erase m, i := mul_prod_erase _ id hzm
      _ = _ := by rw [hB,←mul_assoc,hz,hsq]; ring
  obtain ⟨E,hE,hbound⟩ := fifteen_tail hs hq hpos hcard hsm hbig hC
  have hr := OMA.T67Recovery.residual_value (n := m) (by omega)
  dsimp only at hr
  rw [hP,show s^15/m = s^13 by
    rw [show s^15 = s^13*m by rw [hsq]; ring, Nat.mul_div_cancel _ hm0],hE] at hr
  have h3s : ¬ 3 ∣ s := by
    intro hd
    exact h3 (by rw [hsq]; exact dvd_pow hd (by decide))
  exact fifteen_cube (p := p) hs hq hqs h3s hbound (by omega)

-- Write m = 30k. One of the extra small factors forces k to be composite.
-- A prime factor outside 3 and 5 would already give sixteen divisors in a
-- proper divisor of m. Two factors from 3 and 5 give the same obstruction.
lemma sixteen_six {m : ℕ} (hm : 1024 < m) (hm60 : m%60 = 30) (hc : m.divisors.card = 16)
    (h : 9 ∣ m ∨ 13 ∣ m ∨ 17 ∣ m ∨ 23 ∣ m ∨ 25 ∣ m) : False := by
  obtain ⟨k,rfl⟩ : 30 ∣ m := by omega
  have hn : ¬ k.Prime := by
    intro hp
    have hs : 3 ∣ k ∨ 13 ∣ k ∨ 17 ∣ k ∨ 23 ∣ k ∨ 5 ∣ k := by omega
    simp only [Nat.dvd_prime hp] at hs
    omega
  have full {d : ℕ} (hd : d ∣ 30*k) (hcard : 16 ≤ d.divisors.card) : d = 30*k :=
    Nat.divisors_injective (Finset.eq_of_subset_of_card_le
      (Nat.divisors_subset_of_dvd (by omega) hd) (by omega))
  have small {q : ℕ} (hq : q.Prime) (hd : q ∣ k) : q = 3 ∨ q = 5 := by
    by_contra! hne
    have co : q.Coprime 30 := hq.coprime_iff_not_dvd.mpr (by
      intro hq30
      rw [show 30 = 2*(3*5) by decide, hq.dvd_mul, hq.dvd_mul] at hq30
      simp only [Nat.dvd_prime (by decide : Nat.Prime 2), Nat.dvd_prime (by decide : Nat.Prime 3),
        Nat.dvd_prime (by decide : Nat.Prime 5)] at hq30
      have := hq.two_le
      rcases hq30 with h | h | h <;> try omega
      rw [show q = 2 by omega] at hd
      omega)
    have hcard : 16 ≤ (30*q).divisors.card := by
      rw [co.symm.card_divisors_mul, hq.divisors, card_insert_of_notMem
        (by simp [hq.ne_one.symm]), card_singleton]
      decide +kernel
    have he := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 30) (full (Nat.mul_dvd_mul_left 30 hd) hcard)
    exact hn (he ▸ hq)
  obtain ⟨q,hq,hqk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  have hq' := small hq hqk
  obtain ⟨u,hu⟩ := hqk
  obtain ⟨r,hr,hru⟩ := Nat.exists_prime_and_dvd (by
    intro h1
    rw [h1,mul_one] at hu
    exact hn (hu ▸ hq) : u ≠ 1)
  have hr' := small hr (hru.trans ⟨q,hu.trans (mul_comm q u)⟩)
  have hd : 30*(q*r) ∣ 30*k := Nat.mul_dvd_mul_left 30 (by
    rw [hu]; exact Nat.mul_dvd_mul_left _ hru)
  have hcard : 16 ≤ (30*(q*r)).divisors.card := by
    rcases hq' with rfl | rfl <;> rcases hr' with rfl | rfl <;> decide +kernel
  have he := full hd hcard
  rcases hq' with rfl | rfl <;> rcases hr' with rfl | rfl <;> omega

-- A sum of prefix products is less than twice the complete product.
-- Adapted from OMA.T67Recovery.geometric_tail in the parent reduction.
lemma eighteen_tail (s : Finset ℕ) (hs : ∀ x ∈ s, 0 < x) :
    (∑ d ∈ s, ∏ e ∈ s.filter (· ≤ d), e) < 2 * (∏ e ∈ s, e) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert z s hz ih =>
    have hnot : z ∉ s := fun h => (hz z h).false
    rw [insert_last hz, prod_insert hnot]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
      have := hs z (mem_insert_self _ _)
      omega
    obtain ⟨x, hx⟩ := hne
    have hz2 : 2 ≤ z := by have := hs x (mem_insert_of_mem hx); have := hz x hx; omega
    have h := ih (fun x hx => hs x (mem_insert_of_mem hx))
    have := Nat.mul_le_mul_right (∏ e ∈ s, e) hz2
    omega

lemma eighteen_peel {z : ℕ} {S : Finset ℕ} (hz : z ∈ S) (hle : ∀ x ∈ S, x ≤ z) :
    (∑ d ∈ S, ∏ e ∈ S.filter (· ≤ d), e) = (∏ e ∈ S, e) +
      ∑ d ∈ S.erase z, ∏ e ∈ (S.erase z).filter (· ≤ d), e := by
  have lt : ∀ y ∈ S.erase z, y < z := fun y h =>
    lt_of_le_of_ne (hle y (mem_erase.mp h).2) (mem_erase.mp h).1
  have h := insert_last lt
  rw [insert_erase hz, mul_prod_erase _ (fun x => x) hz] at h
  exact h

-- The complementary divisors m, m/2, m/t give the leading four terms.
-- Any later small divisor u bounds the rest using its complement m/u.
lemma eighteen_leading {m t u k : ℕ} (hm : 1024 < m) (h2 : 2 ∣ m)
    (hc : m.divisors.card = 18) (ht : 2 < t) (htm : t ∣ m)
    (hmin : ∀ d : ℕ, d ∣ m → 2 < d → t ≤ d)
    (htu : t < u) (hum : u ∣ m) (hk : k*t*u ≤ m) :
    ∃ r : ℕ, a m = m^9 + m^8 + 2*m^7 + 2*t*m^6 + r ∧ k*r < 4*m^6 := by
  have hm0 : 0 < m := by omega
  have prod : (∏ d ∈ m.divisors, d) = m^9 := by
    apply Nat.pow_left_injective (by decide : 2 ≠ 0)
    dsimp only
    rw [OMA.T67Bounds.product_square, hc, ← pow_mul]
  have h := OMA.T67Recovery.residual_value (n := m) (by omega)
  dsimp only at h
  rw [prod, (Nat.minFac_eq_two_iff m).mpr h2, show m^9 / m = m^8 from by
    rw [pow_succ, Nat.mul_div_cancel _ hm0]] at h
  let T := (m.divisors.erase m).erase (m/2)
  let U := T.erase (m/t)
  have hn := Nat.mem_divisors_self m hm0.ne'
  have hmem {d : ℕ} (hd : d ∣ m) : m/d ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd, hm0.ne'⟩
  have hlt {x y : ℕ} (hxd : x ∣ m) (hxy : x < y) (hy : y ∣ m) : m/y < m/x := by
    have hx := Nat.pos_of_dvd_of_pos hxd hm0
    have hn' : 0 < m/y := Nat.div_pos (Nat.le_of_dvd hm0 hy) (by omega)
    have hle : m/y ≤ m/x := Nat.div_le_div_left hxy.le hx
    refine lt_of_le_of_ne hle fun e => ?_
    have he := Nat.mul_lt_mul_of_pos_left hxy hn'
    rw [Nat.div_mul_cancel hy, e, Nat.div_mul_cancel hxd] at he
    exact he.false
  have h2' : m/2 ∈ m.divisors.erase m :=
    mem_erase.mpr ⟨(Nat.div_lt_self hm0 (by decide)).ne,hmem h2⟩
  have htm' : m/t ∈ T := mem_erase.mpr ⟨(hlt h2 ht htm).ne,
    mem_erase.mpr ⟨(Nat.div_lt_self hm0 (by omega)).ne,hmem htm⟩⟩
  have hum' : m/u ∈ U := mem_erase.mpr ⟨(hlt htm htu hum).ne,
    mem_erase.mpr ⟨(hlt h2 (by omega : 2 < u) hum).ne,
    mem_erase.mpr ⟨(Nat.div_lt_self hm0 (by omega)).ne,hmem hum⟩⟩⟩
  have hmax : ∀ d ∈ T, d ≤ m/t := by
    intro d hd
    obtain ⟨hne,hd⟩ := mem_erase.mp hd
    obtain ⟨hne',hd⟩ := mem_erase.mp hd
    have hdiv := Nat.dvd_of_mem_divisors hd
    have hdpos := Nat.pos_of_mem_divisors hd
    have he := Nat.div_div_self hdiv hm0.ne'
    have hgt : 2 < m/d := by
      have hp := Nat.div_pos (Nat.le_of_dvd hm0 hdiv) hdpos
      by_contra! hsmall
      rcases (by omega : m/d = 1 ∨ m/d = 2) with e | e
      · rw [e, Nat.div_one] at he; exact hne' he.symm
      · rw [e] at he; exact hne he.symm
    rw [← he]
    exact Nat.div_le_div_left (hmin _ (Nat.div_dvd_of_dvd hdiv) hgt) (by omega)
  have hT : (∏ d ∈ T, d) = 2*m^7 := by
    apply Nat.eq_of_mul_eq_mul_left hm0
    have h₁ := mul_prod_erase m.divisors (fun x => x) hn
    have h₂ := mul_prod_erase (m.divisors.erase m) id h2'
    change m * (∏ d ∈ m.divisors.erase m, d) = _ at h₁
    change m/2 * (∏ d ∈ T, d) = (∏ d ∈ m.divisors.erase m, d) at h₂
    have h₃ : (∏ d ∈ m.divisors.erase m, d) = m^8 := by
      apply Nat.eq_of_mul_eq_mul_left hm0
      rw [h₁, prod, pow_succ' m 8]
    rw [h₃] at h₂
    calc
      _ = 2 * (m/2 * (∏ d ∈ T, d)) := by rw [← mul_assoc, Nat.mul_div_cancel' h2]
      _ = _ := by rw [h₂]; ring
  have hU : (∏ d ∈ U, d) = 2*t*m^6 := by
    apply Nat.eq_of_mul_eq_mul_left hm0
    have h₁ : m/t * (∏ d ∈ U, d) = ∏ d ∈ T, d := mul_prod_erase _ id htm'
    calc
      _ = t * (m/t * (∏ d ∈ U, d)) := by rw [← mul_assoc, Nat.mul_div_cancel' htm]
      _ = _ := by rw [h₁, hT]; ring
  let y := U.max' ⟨_,hum'⟩
  have hy : y ∈ U := U.max'_mem _
  have hymax : ∀ d ∈ U, d ≤ y := fun d hd => U.le_max' d hd
  refine ⟨∑ d ∈ U.erase y, ∏ e ∈ (U.erase y).filter (· ≤ d), e, ?_, ?_⟩
  · rw [h,eighteen_peel htm' hmax, hT, eighteen_peel hy hymax, hU]
    omega
  have hye : k*t ≤ y := (Nat.le_div_iff_mul_le (by omega : 0 < u)).mpr hk |>.trans (hymax _ hum')
  have htail := eighteen_tail (U.erase y) (fun d hd => Nat.pos_of_mem_divisors
    (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hd)))))
  have hyprod : y * (∏ d ∈ U.erase y, d) = 2*t*m^6 := (mul_prod_erase _ id hy).trans hU
  have hypos : 0 < y := Nat.pos_of_mem_divisors
    (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hy)))
  apply Nat.lt_of_mul_lt_mul_left (a := t)
  have h₁ := Nat.mul_lt_mul_of_pos_left htail hypos
  have h₂ := Nat.mul_le_mul_right (∑ d ∈ U.erase y, ∏ e ∈ (U.erase y).filter (· ≤ d), e) hye
  nlinarith only [h₁, h₂, hyprod]

-- After the first three powers, the constant in nine times the cube root
-- lies just above 6t−4. If 3 does not divide m, the next integer cannot
-- be divisible by 3. Otherwise the sharper remainder bound suffices.
set_option maxHeartbeats 1500000 in
lemma eighteen_gap {m t r p : ℕ} (ht : 3 ≤ t) (hm : 48*t ≤ m)
    (hr : 3*r < m^6) (hr' : 3 ∣ m → 8*r < m^6)
    (he : m^9 + m^8 + 2*m^7 + 2*t*m^6 + r = 1+p+p^3) : False := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ht
  let x := 9*m^3 + 3*m^2 + 5*m + 6*s + 14
  let b := m^9 + m^8 + 2*m^7 + 2*(3+s)*m^6
  change b + r = 1+p+p^3 at he
  have lo : x < 9*p := by
    by_contra! h
    have h₁ := Nat.pow_le_pow_left h 3
    rw [mul_pow] at h₁
    have h₂ : x^3 + 81*x + 729 < 729*b := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hm
      unfold x b
      rw [hj]
      ring_nf
      omega
    omega
  have hi : 9*p < x+2 := by
    by_contra! h
    have h₁ := Nat.pow_le_pow_left h 3
    rw [mul_pow] at h₁
    have h₂ : 729*b + 243*m^6 < (x+2)^3 := by
      unfold x b
      ring_nf
      omega
    omega
  have h3 : 3 ∣ m := by unfold x at lo hi; omega
  have h₀ := hr' h3
  have h₁ := Nat.pow_le_pow_left (show x+1 ≤ 9*p by omega) 3
  rw [mul_pow] at h₁
  have h₂ : 8*729*b + 729*m^6 < 8*(x+1)^3 := by
    unfold x b
    ring_nf
    omega
  omega

lemma eighteen_odd_factor {n : ℕ} (hn : 1 < n) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    5 ≤ n.minFac := by
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have := hp.two_le
  have hne2 := (Nat.minFac_eq_two_iff n).not.mpr h2
  have hne3 : n.minFac ≠ 3 := fun e => h3 (e ▸ Nat.minFac_dvd n)
  have hne4 : n.minFac ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
  omega

-- Find the third divisor and one further divisor with a large complement.
lemma eighteen_inputs {m : ℕ} (hm : 1024 < m) (h2 : 2 ∣ m) (hc : m.divisors.card = 18) :
    ∃ t u : ℕ, 2 < t ∧ t ∣ m ∧ (∀ d : ℕ, d ∣ m → 2 < d → t ≤ d) ∧
      t < u ∧ u ∣ m ∧ 12*t*u ≤ m ∧ (3 ∣ m → 32*t*u ≤ m) := by
  by_cases h3 : 3 ∣ m
  · exact ⟨3,6,by decide,h3,fun _ _ h => h,by decide,by omega,by omega,by omega⟩
  by_cases h4 : 4 ∣ m
  · have hmin : ∀ d : ℕ, d ∣ m → 2 < d → 4 ≤ d := by
      intro d hd hlt
      have : d ≠ 3 := fun e => h3 (e ▸ hd)
      omega
    by_cases h8 : 8 ∣ m
    · exact ⟨4,8,by decide,h4,hmin,by decide,h8,by omega,by omega⟩
    obtain ⟨n,rfl⟩ := h4
    have ht := eighteen_odd_factor (n := n) (by omega) (by omega) (by omega)
    have co : Nat.Coprime 4 n := (Nat.prime_two.coprime_iff_not_dvd.mpr
      (by omega : ¬ 2 ∣ n)).pow_left 2
    rw [co.card_divisors_mul, show (Nat.divisors 4).card = 3 by decide] at hc
    have hnp : ¬ n.Prime := by
      intro hp
      rw [hp.divisors] at hc
      simp [hp.ne_one.symm] at hc
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    refine ⟨4,n.minFac,by decide,by omega,hmin,ht,
      (Nat.minFac_dvd n).trans (dvd_mul_left _ _),?_,by omega⟩
    by_cases h : n.minFac ≤ 12
    · omega
    · nlinarith
  obtain ⟨n,rfl⟩ := h2
  have hn : ¬ 2 ∣ n := by omega
  have ht := eighteen_odd_factor (n := n) (by omega) hn (by omega)
  have co : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr hn
  rw [co.card_divisors_mul, show (Nat.divisors 2).card = 2 by decide] at hc
  have hcard : n.divisors.card = 9 := by omega
  obtain ⟨s,hs⟩ := odd_card_square (show 0 < n by omega) (by rw [hcard]; decide)
  have hnp : ¬ s.Prime := by
    intro hp
    rw [hs, Nat.divisors_prime_pow hp, card_map, card_range] at hcard
    omega
  have hs1 : 1 < s := by nlinarith
  have hs2 := Nat.minFac_sq_le_self (by omega : 0 < s) hnp
  have hns : n.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : s ≠ 1)).one_lt
      ((Nat.minFac_dvd s).trans (by rw [hs]; exact dvd_pow_self s (by decide)))
  have hbound : 5*n.minFac ≤ s := by nlinarith
  have hmin : ∀ d : ℕ, d ∣ 2*n → 2 < d → n.minFac ≤ d := by
    intro d hd hd2
    by_cases hd' : 2 ∣ d
    · obtain ⟨k,rfl⟩ := hd'
      have hk := (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd)
      have := Nat.minFac_le_of_dvd (show 1 < k by omega) hk
      omega
    · exact Nat.minFac_le_of_dvd (by omega)
        ((Nat.prime_two.coprime_iff_not_dvd.mpr hd').symm.dvd_of_dvd_mul_left hd)
  refine ⟨n.minFac,2*n.minFac,by omega,(Nat.minFac_dvd n).trans (dvd_mul_left _ _),hmin,
    by omega,mul_dvd_mul_left _ (Nat.minFac_dvd n),?_,by omega⟩
  nlinarith [Nat.pow_le_pow_left hbound 2]

lemma eighteen_exclusion {m p : ℕ} (hm : 1024 < m) (h2 : 2 ∣ m)
    (hc : m.divisors.card = 18) (he : a m = 1+p+p^3) : False := by
  obtain ⟨t,u,ht,htm,hmin,htu,hum,hk,hk'⟩ := eighteen_inputs hm h2 hc
  have htm' : 48*t ≤ m := by nlinarith
  by_cases h3 : 3 ∣ m
  · obtain ⟨r, hr, h⟩ := eighteen_leading hm h2 hc ht htm hmin htu hum (hk' h3)
    exact eighteen_gap ht htm' (by omega : 3*r < m^6) (by omega) (hr.symm.trans he)
  obtain ⟨r, hr, h⟩ := eighteen_leading hm h2 hc ht htm hmin htu hum hk
  exact eighteen_gap ht htm' (by omega : 3*r < m^6) (by omega) (hr.symm.trans he)

-- An even candidate has an odd prime factor: if 8 divides m this is 7,
-- otherwise a pure power of 2 would be too small. Hence its divisor count
-- is composite. Together with the cube gaps this excludes 17, 18 and 19.
lemma even_large_count {m p : ℕ} (hm : 1024 < m) (h2 : 2 ∣ m) (h7 : 8 ∣ m → 7 ∣ m)
    (he : a m = 1+p+p^3) (hd : 16 ≤ m.divisors.card) :
    m.divisors.card = 16 ∨ 20 ≤ m.divisors.card := by
  by_contra! h
  have hn : m.divisors.card ≠ 18 := fun h18 => eighteen_exclusion hm h2 h18 he
  have hpr : m.divisors.card.Prime := by
    rcases (by omega : m.divisors.card = 17 ∨ m.divisors.card = 19) with h'|h' <;> rw [h'] <;> decide
  have heq := prime_card_pow (show 1 < m by omega) hpr
  rw [(Nat.minFac_eq_two_iff m).mpr h2] at heq
  have h8 : 8 ∣ m := by
    exact dvd_trans (show 2^3 ∣ 2^(m.divisors.card-1) from pow_dvd_pow _ (by omega))
      (dvd_of_eq heq.symm)
  have h7m := h7 h8
  rw [heq] at h7m
  exact (by decide : ¬7 ∣ 2) ((by decide : Nat.Prime 7).dvd_of_dvd_pow h7m)

/- Separation of the two odd primes in the eight-divisor case -/

-- Write u = t + d. If t divides p-1, the first three coefficients in
-- the expansion of 16p at t=0 are forced by the collision equation.
lemma lift_eight {t d p : ℕ} (ht : Odd t) (hpos : 0 < t) (hp : 0 < p) (hlin : t ∣ p-1)
    (he : let m := 2*t*(t+d)
          1+p+p^3 = m^4+m^3+2*m^2+2*t*m+m+2*t+3) :
    16*p ≡ 16 + 8*t*(d+1) + (29*d^2+10*d+5)*t^2 [MOD t^3] := by
  obtain ⟨c,hc⟩ := hlin
  have hp' : p = 1+t*c := by omega
  rw [hp'] at he
  let R := 4 + 16*d + 8*t + 8*(t+d)^3 + 16*t*(t+d)^4
  have h : 4*c + t*(3*c^2) + t^2*c^3 =
      2*(d+1) + t*(2+4*d+8*d^2) + t^2*R := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    dsimp only [R]
    dsimp only at he
    linear_combination he
  have h' : 4*c + t*(3*c^2) ≡ 2*(d+1) + t*(2+4*d+8*d^2) [MOD t^2] := by
    rw [← Nat.add_modulus_mul_modEq_iff (b := c^3), h, Nat.add_modulus_mul_modEq_iff]
  have h2 : 2*c ≡ d+1 [MOD t] := by
    have hu := h'.of_dvd (dvd_pow_self t (by decide : 2 ≠ 0))
    rw [Nat.add_modulus_mul_modEq_iff, Nat.modEq_add_modulus_mul_iff,
      show 4*c = 2*(2*c) by ring] at hu
    exact Nat.ModEq.cancel_left_of_coprime ht.coprime_two_right hu
  have hx : 16*c ≡ 8*(d+1) + t*(29*d^2+10*d+5) [MOD t^2] := by
    have hsq := ((h2.pow 2).mul_left 3).mul_left' t
    rw [← pow_two] at hsq
    apply Nat.ModEq.add_right_cancel hsq
    convert h'.mul_left 4 using 1 <;> ring
  have hy := (hx.mul_left' t).add_left 16
  rw [show t*t^2 = t^3 by ring] at hy
  rw [hp']
  convert hy using 1 <;> ring

-- The second factor has discriminant -7. Quadratic reciprocity transfers
-- its solubility from the unknown prime t to a fixed test modulo 7.
lemma quadratic_seven {t p : ℕ} (ht : t.Prime) (ht5 : 5 ≤ t)
    (h : t ∣ p^2+p+2) :
    t % 7 = 0 ∨ t % 7 = 1 ∨ t % 7 = 2 ∨ t % 7 = 4 := by
  let _ : Fact t.Prime := ⟨ht⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hz : ((p^2+p+2 : ℕ) : ZMod t) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  have hs : IsSquare (-(7:ℕ) : ZMod t) := by
    refine ⟨2*(p : ZMod t)+1, ?_⟩
    push_cast
    linear_combination -4 * hz
  by_cases hte : t = 7
  · subst t; decide
  have hsq : IsSquare (t : ZMod 7) := by
    by_cases h3 : t%4 = 3
    · by_contra hn
      have hh := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h3
        (by decide : 7%4 = 3) hte).mpr hn
      have h7 : (7:ZMod t) ≠ 0 := by
        have hn' : ¬t ∣ 7 := by
          intro h'
          have := (Nat.dvd_prime (by decide : Nat.Prime 7)).mp h'
          omega
        simpa using mt (ZMod.natCast_eq_zero_iff 7 t).mp hn'
      have hminus : IsSquare (-1:ZMod t) := by
        have := hs.div hh
        simpa [neg_div, h7] using this
      exact (ZMod.exists_sq_eq_neg_one_iff.mp hminus) h3
    · have h1 : t%4 = 1 := by have := ht.eq_two_or_odd; omega
      apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h1 (by decide : 7 ≠ 2)).mp
      simpa using hs.mul (ZMod.exists_sq_eq_neg_one_iff.mpr h3)
  obtain ⟨x,hx⟩ := hsq
  have tab : ∀ a : ZMod 7, (a*a).val = 0 ∨ (a*a).val = 1 ∨ (a*a).val = 2 ∨ (a*a).val = 4 :=
    by decide
  rw [← ZMod.val_natCast, hx]
  exact tab x

-- The congruence modulo 3 fixes all three nonzero residues. A separate
-- test modulo 7 detects when the second factor cannot vanish.
lemma eight_mod {t u p : ℕ} (ht : t.Prime) (hu : u.Prime) (hp : p.Prime)
    (ht5 : 5 ≤ t) (hlo : t < u) (hp3 : 3 < p)
    (he : let m := 2*t*u
          1+p+p^3 = m^4+m^3+2*m^2+2*t*m+m+2*t+3) :
    (t%3 = 1 ∧ u%3 = 2 ∧ p%3 = 1) ∧
    (t ∣ p^2+p+2 → t > 7 → p > 7 →
      (t%7 = 1 ∨ t%7 = 2 ∨ t%7 = 4) ∧
      u%7 ≠ t%7 ∧ (2*t)%7 ≠ (u+3)%7 ∧ (2*t+3)%7 ≠ u%7) := by
  let A := fun x y : ℕ =>
    let n := 2*x*y
    n^4+n^3+2*n^2+2*x*n+n+2*x+3
  have hr (r : ℕ) : (1+p%r+(p%r)^3)%r = A (t%r) (u%r) % r := by
    have x := Nat.mod_modEq t r
    have y := Nat.mod_modEq u r
    have z := Nat.mod_modEq p r
    have m := (x.mul_left 2).mul y
    have ha : A (t%r) (u%r) ≡ A t u [MOD r] :=
      ((((((m.pow 4).add (m.pow 3)).add ((m.pow 2).mul_left 2)).add
        ((x.mul_left 2).mul m)).add m).add (x.mul_left 2)).add_right 3
    have hb := (z.add_left 1).add (z.pow 3)
    change 1+p+p^3 = A t u at he
    rw [he] at hb
    exact hb.trans ha.symm
  have nz {x r : ℕ} (hx : x.Prime) (hr : 1 < r) (hlt : r < x) : x%r ≠ 0 :=
    fun h => ((Nat.dvd_prime hx).mp (Nat.dvd_of_mod_eq_zero h)).elim hr.ne' hlt.ne
  constructor
  · have tab : ∀ a b c : Fin 3, a.val ≠ 0 → b.val ≠ 0 → c.val ≠ 0 →
        (1+c.val+c.val^3)%3 = A a.val b.val % 3 →
        a.val = 1 ∧ b.val = 2 ∧ c.val = 1 := by unfold A; decide
    exact tab ⟨t%3,by omega⟩ ⟨u%3,by omega⟩ ⟨p%3,by omega⟩
      (nz ht (by decide) (by omega)) (nz hu (by decide) (by omega)) (nz hp (by decide) hp3) (hr 3)
  · intro h h7 hp7
    have ht7 := quadratic_seven ht ht5 h
    have := nz ht (by decide : 1 < 7) h7
    have tab : ∀ a b c : Fin 7, (a.val = 1 ∨ a.val = 2 ∨ a.val = 4) → b.val ≠ 0 → c.val ≠ 0 →
        (1+c.val+c.val^3)%7 = A a.val b.val % 7 →
        b.val ≠ a.val ∧ (2*a.val)%7 ≠ (b.val+3)%7 ∧ (2*a.val+3)%7 ≠ b.val := by
      unfold A
      decide +kernel
    have h' := tab ⟨t%7,by omega⟩ ⟨u%7,by omega⟩ ⟨p%7,by omega⟩
      (by dsimp; omega) (nz hu (by decide) (by omega)) (nz hp (by decide) hp7) (hr 7)
    dsimp only at h'
    omega

-- If the coefficient b is below q*t, the least nonnegative representative
-- gives a nonnegative quotient k. Cubing bounds it by a small constant.
lemma eight_quotient {t u b q p : ℕ} (ht : t.Prime) (ho : Odd t) (ht3 : t%3 = 1)
    (hu3 : u%3 = 2) (hp3 : p%3 = 1) (hlo : t < u) (hhi : u < 2*t)
    (hp : 2*t*u < p) (hup : p^3 < (2*t*u+1)^4)
    (hq : q = 3 ∨ q = 12) (hb : b < q*t) (hbq : q ∣ b)
    (hv : 16*p ≡ 16 + 8*t*(u+1) + b*t^2 [MOD t^3]) :
    ∃ k : ℕ, 16*p = 16 + 8*t*(u+1) + b*t^2 + t^3*(q*k) ∧ (q*k)^3*t < 1048576 := by
  let z := 16*p - (16 + 8*t*(u+1))
  have hz : 16 + 8*t*(u+1) + z = 16*p := by
    have := ht.two_le
    exact Nat.add_sub_of_le (by nlinarith)
  rw [← hz] at hv
  have hzt := Nat.ModEq.add_left_cancel' _ hv
  have hc : Nat.Coprime q (t^3) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply ht.coprime_iff_not_dvd.mpr
    have ho' := Nat.odd_iff.mp ho
    have ht2 := ht.two_le
    rcases hq with rfl|rfl <;> intro hdv
    · exact (by omega : ¬ (t = 1 ∨ t = 3)) ((Nat.dvd_prime Nat.prime_three).mp hdv)
    · have h' := (show t ∣ 3*(2^2) from hdv)
      rcases ht.dvd_mul.mp h' with h|h
      · have := (Nat.dvd_prime Nat.prime_three).mp h
        omega
      · have := (Nat.dvd_prime Nat.prime_two).mp (ht.dvd_of_dvd_pow h)
        have := ht.two_le
        omega
  have h3 : 3 ∣ z := by
    have ht' : 3 ∣ u+1 := by omega
    have := dvd_mul_of_dvd_right ht' (8*t)
    omega
  have hqz : q ∣ z := by
    rw [mul_assoc 8] at hz
    rcases hq with rfl|rfl <;> omega
  have hm : z ≡ b*t^2 [MOD q*t^3] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨hqz.modEq_zero_nat.trans (dvd_mul_of_dvd_left hbq (t^2)).zero_modEq_nat, hzt⟩
  have htpos := ht.pos
  have hbt : b*t^2 < q*t^3 := by
    simpa only [mul_assoc, ← pow_succ'] using Nat.mul_lt_mul_of_pos_right hb (by positivity : 0 < t^2)
  let k := z/(q*t^3)
  have he : 16*p = 16 + 8*t*(u+1) + b*t^2 + t^3*(q*k) := by
    have h := Nat.mod_add_div z (q*t^3)
    rw [hm, Nat.mod_eq_of_lt hbt] at h
    change b*t^2 + q*t^3*k = z at h
    rw [← hz, ← h]
    ring
  refine ⟨k,he,?_⟩
  have hlow := Nat.pow_le_pow_left (show t^3*(q*k) ≤ 16*p by omega) 3
  have hhigh := Nat.pow_le_pow_left (show 2*t*u+1 ≤ 4*t^2 by nlinarith) 4
  apply Nat.lt_of_mul_lt_mul_right (show (q*k)^3*t*t^8 < 1048576*t^8 from ?_)
  nlinarith only [hhigh, hlow, hup]

-- The two distances g are u-t (q=3) and 2t-u (q=12). When k > 0,
-- the size bound leaves at most eleven choices for g in each progression.
-- The mod-32 test leaves (q,k,g) = (3,1,22), (3,1,28), (12,1,3).
-- None of those satisfies the collision equation modulo 7.
set_option maxHeartbeats 1800000 in
lemma no_small_gap {t u b q p k g : ℕ} (ht : t.Prime) (ht17 : 17 ≤ t)
    (hu : Odd u) (hp : Odd p) (hr : (u+2*t)%16 = 7 ∨ u%16 = (4*t+3)%16)
    (hg : (q = 3 ∧ u = t+g ∧ g%6 = 4 ∧ b+3 = 29*g^2+10*g) ∨
          (q = 12 ∧ u+g = 2*t ∧ g%6 = 3 ∧ b+10*g+3 = 29*g^2))
    (hb : b < q*t) (hk : (q*k)^3*t < 1048576)
    (hy : 16*p = 16 + 8*t*(u+1) + b*t^2 + t^3*(q*k))
    (he : let m := 2*t*u
          1+p+p^3 = m^4+m^3+2*m^2+2*t*m+m+2*t+3) : False := by
  let Y := fun x y c j : ℕ => 16 + 8*x*(y+1) + c*x^2 + x^3*j
  let A := fun x y : ℕ =>
    let n := 2*x*y
    n^4+n^3+2*n^2+2*x*n+n+2*x+3
  have ht2 := Nat.odd_iff.mp (ht.odd_of_ne_two (by omega))
  have hu2 := Nat.odd_iff.mp hu
  have hY {x y c r : ℕ} (hx : x ≡ t [MOD r]) (hy' : y ≡ u [MOD r]) (hc : c ≡ b [MOD r]) :
      Y x y c (q*k) ≡ 16*p [MOD r] := by
    rw [hy]
    exact (((((hx.mul_left 8).mul (hy'.add_right 1)).add_left 16).add
      (hc.mul (hx.pow 2))).add ((hx.pow 3).mul_right _))
  have h32 {y c : ℕ} (hy' : y ≡ u [MOD 32]) (hc : c ≡ b [MOD 32]) :
      Y (t%32) y c (q*k) % 32 = 16 := by
    have := Nat.odd_iff.mp hp
    exact (hY (Nat.mod_modEq t 32) hy' hc).trans (show 16*p ≡ 16 [MOD 32] by
      unfold Nat.ModEq; omega)
  have hkpos : 0 < k := by
    by_contra! h
    have hy32 := h32 (y := u%32) (c := b%32) (Nat.mod_modEq u 32) (Nat.mod_modEq b 32)
    rw [show k = 0 by omega, mul_zero] at hy32
    have hbe : b%2 = 0 := by
      by_contra! hn
      rw [show k = 0 by omega, mul_zero, mul_zero, mul_assoc 8] at hy
      have hpar : b*t^2 % 2 = 1 := by
        rw [Nat.mul_mod, Nat.pow_mod, ht2, show b%2 = 1 by omega]
      omega
    have hdelta : u+g = 2*t ∧ b+10*g+3 = 29*g^2 := by
      rcases hg with h|h
      · have ho : (29*g^2+10*g)%2 = 0 := by
          simp only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, show g%2 = 0 by omega]
        omega
      · exact ⟨h.2.1,h.2.2.2⟩
    let v := (2*(t%32)+32-u%32)%32
    have hv : v ≡ g [MOD 32] := by dsimp [v,Nat.ModEq]; omega
    have hb' : (29*v^2)%32 = (b%32+10*v+3)%32 := by
      have h₁ := (hv.pow 2).mul_left 29
      have h₂ := ((Nat.mod_modEq b 32).add (hv.mul_left 10)).add_right 3
      rw [hdelta.2] at h₂
      exact h₁.trans h₂.symm
    have tab : ∀ x y : Fin 32, x.val%2 = 1 → y.val%2 = 1 →
        ((y.val+2*x.val)%16 = 7 ∨ y.val%16 = (4*x.val+3)%16) →
        let z := (2*x.val+32-y.val)%32
        Y x.val y.val ((29*z^2+22*z+29)%32) 0 % 32 ≠ 16 := by
      unfold Y
      decide +kernel
    have hB : b%32 = (29*v^2+22*v+29)%32 := by clear * - hb'; omega
    rw [hB] at hy32
    exact tab ⟨t%32,by omega⟩ ⟨u%32,by omega⟩ (by dsimp; omega) (by dsimp; omega)
      (by dsimp; clear * - hr; omega) hy32
  have hq : q = 3 ∨ q = 12 := by clear * - hg; omega
  have hk14 : k < 14 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.pow_le_pow_left (show 42 ≤ q*k from Nat.mul_le_mul (by omega : 3 ≤ q) h) 3) ht17
    omega
  have hg64 : g < 64 := by
    by_contra! h
    have ht' : 38837 ≤ t ∨ (q = 12 ∧ 607 ≤ t) := by
      rcases hg with ⟨rfl,_,_,hb'⟩|⟨rfl,_,_,hb'⟩
      · left; have := Nat.pow_le_pow_left h 2; omega
      · right; exact ⟨rfl, by nlinarith⟩
    rcases ht' with h'|⟨hq',h'⟩
    · have := Nat.mul_le_mul (Nat.pow_le_pow_left (show 3 ≤ q*k from (by omega : 3 ≤ q).trans (Nat.le_mul_of_pos_right _ hkpos)) 3) h'
      omega
    · have := Nat.mul_le_mul (Nat.pow_le_pow_left (show 12 ≤ q*k from hq'.symm.le.trans (Nat.le_mul_of_pos_right _ hkpos)) 3) h'
      omega
  let V := fun a x d r : ℕ => if a = 3 then x+d else 2*x+(r-d%r)
  let B := fun a d : ℕ => if a = 3 then 29*d^2+10*d-3 else 29*d^2-(10*d+3)
  have hB : B q g = b := by unfold B; split <;> omega
  have hV (r : ℕ) (hpos : 0 < r) : V q (t%r) g r ≡ u [MOD r] := by
    unfold V
    split
    · have h' : u = t+g := by omega
      rw [h']
      exact (Nat.mod_modEq t r).add_right _
    · apply Nat.ModEq.add_right_cancel (Nat.mod_modEq g r)
      rw [add_assoc, Nat.sub_add_cancel (Nat.mod_lt g hpos).le,
        show u+g = 2*t by omega, Nat.modEq_iff_dvd]
      exact Nat.modEq_iff_dvd.mp (by
        rw [Nat.add_modulus_modEq_iff]
        exact (Nat.mod_modEq t r).mul_left 2)
  have tab : ∀ a ∈ ({3,12} : Finset ℕ), ∀ j : Fin 14, 0 < j.val → ∀ d : Fin 64,
      (if a = 3 then d.val%6 = 4 else d.val%6 = 3) →
      (a*j.val)^3*(B a d.val+1) < a*1048576 →
      (∃ x : Fin 32, x.val%2 = 1 ∧
        let y := V a x.val d.val 32
        ((y+2*x.val)%16 = 7 ∨ y%16 = (4*x.val+3)%16) ∧
        Y x.val y (B a d.val) (a*j.val) % 32 = 16) →
      ∀ z : Fin 7, z.val ≠ 0 →
        let y := V a z.val d.val 7
        let w := Y z.val y (B a d.val) (a*j.val)
        (4096 + 256*w + w^3) % 7 ≠ (4096*A z.val y) % 7 := by
    unfold B V Y A
    decide +kernel
  have h32' := hV 32 (by decide)
  have h32eq := h32 h32' (show B q g ≡ b [MOD 32] by rw [hB])
  have ht7 : t%7 ≠ 0 := by
    intro h
    have := (Nat.dvd_prime ht).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  apply tab q (by simp only [mem_insert,mem_singleton]; exact hq) ⟨k,hk14⟩ hkpos ⟨g,hg64⟩
    (by dsimp only; split <;> omega) (by
      dsimp only
      rw [hB]
      exact (Nat.mul_le_mul_left _ (show b+1 ≤ q*t from hb)).trans_lt (by
        rw [mul_left_comm]
        exact Nat.mul_lt_mul_of_pos_left hk (by omega)))
    ⟨⟨t%32,by omega⟩,by dsimp; omega,by dsimp only; unfold Nat.ModEq at h32'; clear * - hr h32'; omega,h32eq⟩
    ⟨t%7,by omega⟩ ht7
  have hx := Nat.mod_modEq t 7
  have hv := hV 7 (by decide)
  have hm := (hx.mul_left 2).mul hv
  have hA : A (t%7) (V q (t%7) g 7) ≡ A t u [MOD 7] :=
    ((((((hm.pow 4).add (hm.pow 3)).add ((hm.pow 2).mul_left 2)).add
      ((hx.mul_left 2).mul hm)).add hm).add (hx.mul_left 2)).add_right 3
  have hY' := hY hx hv (show B q g ≡ b [MOD 7] by rw [hB])
  have hL := ((hY'.mul_left 256).add_left 4096).add (hY'.pow 3)
  have heq : 4096 + 256*(16*p) + (16*p)^3 = 4096*A t u := by
    change 1+p+p^3 = A t u at he
    rw [← he]
    ring
  rw [heq] at hL
  exact hL.trans (hA.mul_left 4096).symm

-- In the linear-factor case both endpoints of the prime interval
-- are separated from u. The quotient test treats the two ends together.
lemma eight_separation {t u p : ℕ} (ht : t.Prime) (hu : u.Prime) (hp : p.Prime)
    (ht17 : 17 ≤ t) (hlo : t < u) (hhi : u < 2*t) (hlt : 2*t*u < p)
    (hup : p^3 < (2*t*u+1)^4) (hlin : t ∣ p-1)
    (hr : (u+2*t)%16 = 7 ∨ u%16 = (4*t+3)%16)
    (he : let m := 2*t*u
          1+p+p^3 = m^4+m^3+2*m^2+2*t*m+m+2*t+3)
    (ht3 : t%3 = 1) (hu3 : u%3 = 2) (hp3 : p%3 = 1) :
    3*t+3 ≤ 29*(u-t)^2+10*(u-t) ∧
    12*t+10*(2*t-u)+3 ≤ 29*(2*t-u)^2 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hlo.le
  let e := 2*t-(t+d)
  have heq : t+d+e = 2*t := by unfold e; omega
  have ht2 := ht.odd_of_ne_two (by omega)
  have hu2 := hu.odd_of_ne_two (by omega)
  have hp2 := hp.odd_of_ne_two (by omega)
  have hd6 : d%6 = 4 := by have := Nat.odd_iff.mp ht2; have := Nat.odd_iff.mp hu2; omega
  have he6 : e%6 = 3 := by omega
  let b := 29*d^2+10*d-3
  let c := 29*e^2-(10*e+3)
  have hb : b+3 = 29*d^2+10*d := by unfold b; omega
  have hc : c+10*e+3 = 29*e^2 := by
    have := Nat.pow_le_pow_left (show 3 ≤ e by omega) 2
    have : 10*e+3 ≤ 29*e^2 := by nlinarith
    unfold c
    omega
  have hv : 16*p ≡ 16 + 8*t*(t+d+1) + b*t^2 [MOD t^3] := by
    have h := lift_eight ht2 ht.pos hp.pos hlin he
    rw [show 29*d^2+10*d+5 = b+8 by omega] at h
    convert h using 1
    ring
  have hw : 16*p ≡ 16 + 8*t*(t+d+1) + c*t^2 [MOD t^3] := by
    have he' : d+e = t := by omega
    have hbc : b ≡ c [MOD t] := by
      have hh : b+t*(29*e) = c+t*(29*d+10) := by
        rw [← he']
        nlinarith only [hb,hc]
      rw [← Nat.add_modulus_mul_modEq_iff (b := 29*e), hh, Nat.add_modulus_mul_modEq_iff]
    have hct := hbc.mul_right' (t^2)
    rw [show t*t^2 = t^3 by ring] at hct
    exact hv.trans (hct.add_left _)
  rw [Nat.add_sub_cancel_left]
  constructor
  · by_contra! h
    have hb3 : 3 ∣ b := by
      have : d^2%3 = 1 := by rw [Nat.pow_mod, show d%3 = 1 by omega]
      omega
    have hb' : b < 3*t := by omega
    obtain ⟨k,hy,hk⟩ := eight_quotient ht ht2 ht3 hu3 hp3 hlo hhi hlt hup (.inl rfl) hb' hb3 hv
    exact no_small_gap ht ht17 hu2 hp2 hr (.inl ⟨rfl,rfl,hd6,hb⟩) hb' hk hy he
  · by_contra! h
    have hc12 : 12 ∣ c := by
      have : e^2%12 = 9 := by
        rw [Nat.pow_mod]
        rcases (by omega : e%12 = 3 ∨ e%12 = 9) with hh|hh <;> rw [hh]
      omega
    change 29*e^2 < 12*t+10*e+3 at h
    have hc' : c < 12*t := by omega
    obtain ⟨k,hy,hk⟩ := eight_quotient ht ht2 ht3 hu3 hp3 hlo hhi hlt hup (.inr rfl) hc' hc12 hw
    exact no_small_gap ht ht17 hu2 hp2 hr (.inr ⟨rfl,heq,he6,hc⟩) hc' hk hy he

lemma eight_restrictions {m t u p : ℕ} (ht : t.Prime) (ht5 : 5 ≤ t)
    (hu : u.Prime) (hlo : t < u) (hhi : u < 2*t) (hp : p.Prime) (ho : Odd p)
    (he : a m = 1+p+p^3) (hm : 1024 < m) (hd : m.divisors.card = 8)
    (hm' : m = 2*t*u) (hf : t ∣ p-1 ∨ t ∣ p^2+p+2) :
    t%3 = 1 ∧ u%3 = 2 ∧ p%3 = 1 ∧ u+9 ≤ 2*t ∧
    ((u+2*t)%16 = 7 ∨ u%16 = (4*t+3)%16) ∧
    ((t ∣ p-1 ∧ 3*t+3 ≤ 29*(u-t)^2+10*(u-t) ∧
       12*t+10*(2*t-u)+3 ≤ 29*(2*t-u)^2) ∨
     (t ∣ p^2+p+2 ∧ (t%7 = 1 ∨ t%7 = 2 ∨ t%7 = 4) ∧
       u%7 ≠ t%7 ∧ (2*t)%7 ≠ (u+3)%7 ∧ (2*t+3)%7 ≠ u%7)) := by
  have ht17 : 17 ≤ t := by
    by_contra! h
    have := Nat.mul_le_mul (show 2*t ≤ 32 by omega) (show u ≤ 31 by omega)
    omega
  have hup : p^3 < (m+1)^4 := by
    have ha := OMA.T67Bounds.upper m (by omega)
    rw [hd, show 8 = 4*2 by rfl, pow_mul] at ha
    by_contra! hle
    have : (m+1)^4 < a m := by omega
    exact ha.not_gt (Nat.pow_lt_pow_left this (by decide))
  have hv := (eight_value ht5 hlo hhi hd hm').symm.trans he
  have hp' : m < p := by
    by_contra! h
    have := Nat.pow_le_pow_left h 3
    omega
  rw [hm'] at hv hp' hup
  obtain ⟨⟨ht3,hu3,hp3⟩,hq⟩ := eight_mod ht hu hp ht5 hlo (by omega) hv.symm
  have hr := eight_residues ht5 hlo hhi (ht.odd_of_ne_two (by omega))
    (hu.odd_of_ne_two (by omega)) ho he hd hm'
  have hu2 := Nat.odd_iff.mp (hu.odd_of_ne_two (by omega))
  refine ⟨ht3,hu3,hp3,?_,hr,?_⟩
  · by_contra! h
    have hgap : 2*t-u = 3 := by omega
    have hlin : t ∣ p-1 := hf.resolve_right (fun hf' =>
      (hq hf' (by omega) (by omega)).2.2.1 (by omega))
    have hb := (eight_separation ht hu hp ht17 hlo hhi hp' hup hlin hr hv.symm ht3 hu3 hp3).2
    rw [hgap] at hb
    have : u = 35 := by omega
    exact (by decide : ¬ Nat.Prime 35) (this ▸ hu)
  · rcases hf with h|h
    · exact Or.inl ⟨h, eight_separation ht hu hp ht17 hlo hhi hp' hup h hr hv.symm ht3 hu3 hp3⟩
    · exact Or.inr ⟨h,hq h (by omega) (by omega)⟩

/- Four remaining cases -/

/-- Odd candidates are squares. A prime divisor count must be 3 or 31 modulo 32. -/
def H1 : Prop :=
  ∀ m : ℕ, 1024 < m → Odd m → m.minFac % 4 = 1 →
    21 ≤ m.divisors.card →
    (m.divisors.card.Prime → m.divisors.card % 32 = 3 ∨ m.divisors.card % 32 = 31) →
    (∃ s : ℕ, m = s ^ 2 ∧ (s % 4 = 1 → m.divisors.card % 4 = 3)) →
    let p := Nat.nthRoot 3 (a m)
    m < p ^ 2 → p.Prime → m.minFac ∣ p ^ 2 + 1 → a m ≠ 1 + p + p ^ 3

/-- Among multiples of 6, the prefix through 10 distinguishes the two
residues of p. Subsequent divisors give additional restrictions. -/
def H2 : Prop :=
  ∀ m : ℕ, 1024 < m → m % 60 = 30 → ¬ 7 ∣ m →
    20 ≤ m.divisors.card → ¬ (m.divisors.card / 2).Prime →
    let p := Nat.nthRoot 3 (a m)
    m < p ^ 2 → p.Prime →
    ((9 ∣ m ∧ p % 180 = 19 ∧ (11 ∣ m ↔ 13 ∣ m) ∧ ¬ 17 ∣ m) ∨
     (¬ 9 ∣ m ∧ p % 180 = 109 ∧ ¬ 11 ∣ m ∧ (13 ∣ m ∨ 17 ∣ m ∨ 23 ∣ m ∨ 25 ∣ m))) →
    a m ≠ 1 + p + p ^ 3

/-- Multiples of 4 away from 3. The next divisor is either an odd prime
or, when 8 divides m, necessarily 7. -/
def H3 : Prop :=
  ∀ m : ℕ, 1024 < m → 4 ∣ m → ¬ 3 ∣ m → (m.divisors.card = 16 ∨ 20 ≤ m.divisors.card) →
    let p := Nat.nthRoot 3 (a m)
    m < p ^ 2 → p.Prime → p % 4 = 1 →
    ((8 ∣ m ∧ 7 ∣ m ∧ ¬ 5 ∣ m ∧ (p % 112 = 37 ∨ p % 112 = 65)) ∨
     (¬ 8 ∣ m ∧ ∃ t : ℕ, t.Prime ∧ 5 ≤ t ∧ t ∣ m ∧
        (∀ d : ℕ, d ∣ m → 4 < d → t ≤ d) ∧
        (t ∣ p - 2 ∨ (t % 4 = 1 ∧ t ∣ (p + 1)^2 + 4)))) →
    a m ≠ 1 + p + p ^ 3

/-- The remaining even indices have an even number of primes in [t,2t)
dividing m, starting with t and u. Only 2tu can have fewer than 16 divisors. -/
def H4 : Prop :=
  ∀ m t u : ℕ, 1024 < m → 2 ∣ m → t.Prime → 5 ≤ t → t ∣ m →
    (∀ d : ℕ, d ∣ m → 2 < d → t ≤ d) →
    u.Prime → t < u → u < 2*t → u ∣ m → (∀ d : ℕ, d ∣ m → t < d → u ≤ d) →
    Even (m.divisors.filter (fun d => t ≤ d ∧ d < 2*t)).card →
    ¬ (m.divisors.card / 2).Prime →
    let p := Nat.nthRoot 3 (a m)
    (m.divisors.card = 16 ∨ 20 ≤ m.divisors.card ∨
      (m.divisors.card = 8 ∧ m = 2*t*u ∧
       t%3 = 1 ∧ u%3 = 2 ∧ p%3 = 1 ∧ u+9 ≤ 2*t ∧
       ((u+2*t)%16 = 7 ∨ u%16 = (4*t+3)%16) ∧
       ((t ∣ p-1 ∧ 3*t+3 ≤ 29*(u-t)^2+10*(u-t) ∧
         12*t+10*(2*t-u)+3 ≤ 29*(2*t-u)^2) ∨
        (t ∣ p^2+p+2 ∧ (t%7 = 1 ∨ t%7 = 2 ∨ t%7 = 4) ∧
         u%7 ≠ t%7 ∧ (2*t)%7 ≠ (u+3)%7 ∧ (2*t+3)%7 ≠ u%7)))) →
    m < p ^ 2 → p.Prime → (t ∣ p - 1 ∨ t ∣ p ^ 2 + p + 2) →
    (1 + p + p^3) % (2*t*u) = 3 + 2*t → a m ≠ 1 + p + p ^ 3

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a220848_R2.H1 := by
  intro h₁ h₂ h₃ h₄ m hm
  let p := Nat.nthRoot 3 (a m)
  change m < p ^ 2 → p.Prime → a m ≠ 1 + p + p ^ 3
  intro hlt hp he
  have hpos : 0 < m := by omega
  have ho : Odd p := by
    rcases hp.eq_two_or_odd with h | h
    · rw [h] at hlt
      omega
    · exact Nat.odd_iff.mpr h
  have ha : a m % 4 = 3 := by
    rw [he]
    obtain ⟨k, hk⟩ := ho
    rw [hk, show 1 + (2*k+1) + (2*k+1)^3 = 4*(2*k^3 + 3*k^2 + 2*k) + 3 by ring]
    omega
  obtain ⟨hc8, hc9, hc12⟩ := possible_count hm hlt hp ho ha he
  by_cases h2 : 2 ∣ m
  · by_cases h3 : 3 ∣ m
    · have h6 : 6 ∣ m := by omega
      have h45 : ¬ (4 ∣ m ∨ ¬ 5 ∣ m) := by
        intro h
        have := six_four_or_no_five hpos h6 h
        omega
      have hx := six_no_four_five hpos h6 (by omega) (by omega)
      rw [he] at hx
      have hm60 : m % 60 = 30 := by omega
      obtain ⟨h7,h180⟩ := six_seven_nine hm60 (residue_ninety ho hx) he
      obtain ⟨hnp,hd⟩ := twice_odd_count hm h2 (by omega) (by decide : Nat.Prime 3)
        (by decide : Nat.Prime 5) (by decide) (by decide) h3 (by omega) hc8 hc12
      have hlarge := even_large_count hm h2 (by intro; omega) he (by omega)
      have hd20 : 20 ≤ m.divisors.card := by
        rcases hlarge with hc|hc
        · exfalso
          apply sixteen_six hm hm60 hc
          by_cases h9 : 9 ∣ m
          · exact Or.inl h9
          · exact Or.inr (not_multiple_nine hm60 h7 h9 ho he).2
        · exact hc
      refine h₂ m hm hm60 h7 hd20 hnp hlt hp ?_ he
      by_cases h9 : 9 ∣ m
      · rw [if_pos h9] at h180
        exact Or.inl ⟨h9,h180,multiple_nine hm60 h7 h9 ho he⟩
      · rw [if_neg h9] at h180
        exact Or.inr ⟨h9,h180,not_multiple_nine hm60 h7 h9 ho he⟩
    · by_cases h4 : 4 ∣ m
      · have hx := even_prefix hpos h2 h4 (by decide) (by
          intro d hd hgt
          have hd3 : d ≠ 3 := fun h => h3 (h ▸ Nat.dvd_of_mem_divisors hd)
          omega)
        rw [he] at hx
        have hp4 := residue_four ho hx
        have h8 := fun h => eight_case hpos h h3 hp4 he
        have hd := four_count hm h4 (fun h => (h8 h).1) hc8 hc9 hc12
        have h15 : m.divisors.card ≠ 15 := fun h => fifteen_gap hm h3 h he
        have hlarge := even_large_count hm h2 (fun h => (h8 h).1) he (by omega)
        refine h₃ m hm h4 h3 hlarge hlt hp hp4 ?_ he
        by_cases he8 : 8 ∣ m
        · exact Or.inl ⟨he8, h8 he8⟩
        · exact Or.inr ⟨he8, exact_four_case (by omega) h4 he8 h3 he⟩
      · obtain ⟨t, ht, ht5, htm, hmin, hres⟩ := third_residue hm h2 h3 h4 hp he
        have hcl := cluster hpos h2 ht ht5 htm hmin ha
        obtain ⟨u, hu, hlu, hhu, hud, humin, hmod⟩ :=
          fourth_residue hpos ht5 h2 htm hmin hcl
        obtain ⟨hnp,hd⟩ := twice_odd_count hm h2 h4 ht hu (by omega) hlu htm hud hc8 hc12
        rw [he] at hmod
        refine h₄ m t u hm h2 ht ht5 htm hmin hu hlu hhu hud humin hcl hnp ?_ hlt hp hres hmod he
        rcases hd with hd|⟨hc,hm'⟩
        · exact (even_large_count hm h2 (by intro; omega) he hd).imp_right Or.inl
        · exact Or.inr (Or.inr ⟨hc,hm',eight_restrictions ht ht5 hu hlu hhu hp ho he hm hc hm' hres⟩)
  · have hodd : Odd m := Nat.odd_iff.mpr (by omega)
    obtain ⟨hdvd, hne⟩ := prime_square_test hm hlt hp he
    have hr := Nat.odd_iff.mp (hodd.of_dvd_nat (Nat.minFac_dvd m))
    have hpar := odd_input hodd
    have hc : Odd m.divisors.card := Nat.odd_iff.mpr (by omega)
    obtain ⟨s, hs⟩ := odd_card_square hpos hc
    have h1 : m.minFac % 4 = 1 := by omega
    have hpc := odd_prime_count hm h1 ho ha he
    have h3 : ¬ 3 ∣ m := by
      intro h
      have := Nat.minFac_le_of_dvd (by decide : 1 < 3) h
      have := (Nat.minFac_prime (by omega : m ≠ 1)).two_le
      omega
    have h15 : m.divisors.card ≠ 15 := fun h => fifteen_gap hm h3 h he
    have hd : 21 ≤ m.divisors.card := by
      by_contra! h
      have hp' : m.divisors.card.Prime := by
        rcases (by omega : m.divisors.card = 11 ∨ m.divisors.card = 13 ∨
          m.divisors.card = 17 ∨ m.divisors.card = 19) with e|e|e|e <;> rw [e] <;> decide
      have := hpc hp'
      omega
    refine h₁ m hm hodd h1 hd hpc ⟨s, hs, ?_⟩ hlt hp hdvd he
    intro hs4
    by_contra hn
    have hc4 : m.divisors.card % 4 = 1 := by omega
    rw [hs] at ha hc4
    have := odd_pair hs4 hc4
    omega

end OMA.R_oeis_a220848_R2_H1_R2
