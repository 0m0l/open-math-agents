import OMAReductions.R_oeis_a220848_R2

/-!
OEIS A220848, the prime-square branch.
Source: https://oeis.org/A220848
The parity argument for odd inputs and the initial divisors for multiples
of 12 build on reductions/oeis-a220848.R2.H1.R1.lean (PR #305860).
The least-factor observation was also recorded in the A220848.R2.H1
notes by @AnonChihaya160.

At p² the three prefix products are 1, p and p³. We restrict collisions
using the first few divisors of m and the involution pairing each divisor
with its complement in a square.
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

-- A gap after the first divisor above 2 would leave only 1, 2 and 2t modulo 4.
lemma nearby {m t : ℕ} (hm : 0 < m) (h2 : 2 ∣ m) (ht : t.Prime) (ht5 : 5 ≤ t)
    (htm : t ∣ m) (hmin : ∀ d : ℕ, d ∣ m → 2 < d → t ≤ d) (ha : a m % 4 = 3) :
    ∃ u : ℕ, t < u ∧ u < 2*t ∧ u ∣ m := by
  by_contra hgap
  have ho := ht.odd_of_ne_two (by omega)
  have h2t : 2 * t ∣ m := ho.coprime_two_left.mul_dvd_of_dvd_of_dvd h2 htm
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
  have tail : ∀ d ∈ m.divisors, t < d → 4 ∣ ∏ e ∈ m.divisors.filter (· ≤ d), e := by
    intro d hd htd
    have hle : 2*t ≤ d :=
      le_of_not_gt fun h => hgap ⟨d, htd, h, Nat.dvd_of_mem_divisors hd⟩
    have hsub : ({2, 2*t} : Finset ℕ) ⊆ m.divisors.filter (· ≤ d) := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h2, hm.ne'⟩, by omega⟩
      · exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h2t, hm.ne'⟩, hle⟩
    apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ (fun e => e) hsub)
    rw [Finset.prod_insert (by simp; omega), Finset.prod_singleton]
    exact ⟨t, by ring⟩
  have first : (∑ d ∈ ({1, 2, t} : Finset ℕ),
      ∏ e ∈ ({1, 2, t} : Finset ℕ).filter (· ≤ d), e) = 3 + 2*t := by
    have h1 : 1 ∉ ({2, t} : Finset ℕ) := by simp; omega
    have h2' : 2 ∉ ({t} : Finset ℕ) := by simp; omega
    rw [Finset.sum_insert h1, Finset.sum_insert h2', Finset.sum_singleton]
    simp [Finset.filter_insert, Finset.filter_singleton, show ¬ t ≤ 1 by omega,
      show ¬ t ≤ 2 by omega, show 1 ≤ t by omega, show 2 ≤ t by omega, h1, h2']
    omega
  rw [a_prefix_mod small tail, first] at ha
  obtain ⟨j, hj⟩ := ho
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

/-- Odd candidates are squares. Their least prime factor is 1 modulo 4.
If the root is 1 modulo 4, the divisor count must be 3 modulo 4. -/
def H1 : Prop :=
  ∀ m : ℕ, 1024 < m → Odd m → m.minFac % 4 = 1 →
    (∃ s : ℕ, m = s ^ 2 ∧ (s % 4 = 1 → m.divisors.card % 4 = 3)) →
    let p := Nat.nthRoot 3 (a m)
    m < p ^ 2 → p.Prime → m.minFac ∣ p ^ 2 + 1 → a m ≠ 1 + p + p ^ 3

/-- If 6 divides m, the only remaining inputs are 30 modulo 60. -/
def H2 : Prop :=
  ∀ m : ℕ, 1024 < m → m % 60 = 30 →
    let p := Nat.nthRoot 3 (a m)
    m < p ^ 2 → p.Prime → p % 90 = 19 → a m ≠ 1 + p + p ^ 3

/-- Multiples of 4 away from 3. -/
def H3 : Prop :=
  ∀ m : ℕ, 1024 < m → 4 ∣ m → ¬ 3 ∣ m →
    let p := Nat.nthRoot 3 (a m)
    m < p ^ 2 → p.Prime → p % 4 = 1 → a m ≠ 1 + p + p ^ 3

/-- For the remaining even indices, the third divisor is a prime at least 5.
It must divide one of the two indicated factors, and a second prime divisor
must occur strictly between t and 2t. -/
def H4 : Prop :=
  ∀ m t : ℕ, 1024 < m → 2 ∣ m → t.Prime → 5 ≤ t → t ∣ m →
    (∀ d : ℕ, d ∣ m → 2 < d → t ≤ d) →
    (∃ u : ℕ, u.Prime ∧ t < u ∧ u < 2*t ∧ u ∣ m) →
    let p := Nat.nthRoot 3 (a m)
    m < p ^ 2 → p.Prime → (t ∣ p - 1 ∨ t ∣ p ^ 2 + p + 2) → a m ≠ 1 + p + p ^ 3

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
  by_cases h2 : 2 ∣ m
  · by_cases h3 : 3 ∣ m
    · have h6 : 6 ∣ m := by omega
      have h45 : ¬ (4 ∣ m ∨ ¬ 5 ∣ m) := by
        intro h
        have := six_four_or_no_five hpos h6 h
        omega
      have hx := six_no_four_five hpos h6 (by omega) (by omega)
      rw [he] at hx
      exact h₂ m hm (by omega) hlt hp (residue_ninety ho hx) he
    · by_cases h4 : 4 ∣ m
      · have hx := even_prefix hpos h2 h4 (by decide) (by
          intro d hd hgt
          have hd3 : d ≠ 3 := fun h => h3 (h ▸ Nat.dvd_of_mem_divisors hd)
          omega)
        rw [he] at hx
        exact h₃ m hm h4 h3 hlt hp (residue_four ho hx) he
      · obtain ⟨t, ht, ht5, htm, hmin, hres⟩ := third_residue hm h2 h3 h4 hp he
        obtain ⟨u, hlu, hhu, hud⟩ := nearby hpos h2 ht ht5 htm hmin ha
        have hu := close_prime ht5 hmin hlu hhu hud
        exact h₄ m t hm h2 ht ht5 htm hmin ⟨u, hu, hlu, hhu, hud⟩ hlt hp hres he
  · have hodd : Odd m := Nat.odd_iff.mpr (by omega)
    obtain ⟨hdvd, hne⟩ := prime_square_test hm hlt hp he
    have hr := Nat.odd_iff.mp (hodd.of_dvd_nat (Nat.minFac_dvd m))
    have hpar := odd_input hodd
    have hc : Odd m.divisors.card := Nat.odd_iff.mpr (by omega)
    obtain ⟨s, hs⟩ := odd_card_square hpos hc
    refine h₁ m hm hodd (by omega) ⟨s, hs, ?_⟩ hlt hp hdvd he
    intro hs4
    by_contra hn
    have hc4 : m.divisors.card % 4 = 1 := by omega
    rw [hs] at ha hc4
    have := odd_pair hs4 hc4
    omega

end OMA.R_oeis_a220848_R2_H1_R2
