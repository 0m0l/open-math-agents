import OMAReductions.R_oeis_a099742_R1

/-!
# Proof of OEIS A099742 reduction step H1 (n <= 1000)

Certifies the first 1000 lesser twin primes up to `79559` via verified `6k ± 1`
trial division (`isTwinBool`) and `Nat.nth_count`, then verifies an explicit
witness `B` for each `1 <= n <= 1000` via Pratt primality certificates.
-/

namespace OMA.P_oeis_a099742_R1

open OMA.S_oeis_a099742 OMA.R_oeis_a099742_R1

private inductive BinTree (α : Type) where
  | leaf : BinTree α
  | node : α → BinTree α → BinTree α → BinTree α

private def BinTree.get? {α : Type} : BinTree α → ℕ → Option α
  | .leaf, _ => none
  | .node x _ _, 0 => some x
  | .node _ l r, n + 1 =>
    if n % 2 == 0 then l.get? (n / 2) else r.get? (n / 2)

private def checkDiv6 (n d : ℕ) : Bool :=
  if d * d > n then true
  else if n % d == 0 || n % (d + 2) == 0 then false
  else checkDiv6 n (d + 6)
termination_by n + 6 - d
decreasing_by
  have _hle : d * d ≤ n := Nat.le_of_not_lt ‹_›
  have hdn : d ≤ n := by nlinarith
  omega

private def isPrimeSmall (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 || n == 3 then true
  else if n % 2 == 0 || n % 3 == 0 then false
  else checkDiv6 n 5

private lemma checkDiv6_spec (n : ℕ) (hn2 : 2 ≤ n) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∀ m d : ℕ, m = n + 6 - d → 5 ≤ d → d % 6 = 5 → (∀ k : ℕ, 2 ≤ k → k < d → ¬ k ∣ n) →
      (checkDiv6 n d = true ↔ n.Prime) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro d hm hd5 hdmod hprev
    rw [checkDiv6]
    split_ifs with hgt hdvd
    · have hp : n.Prime := by
        by_contra hnp
        have hmin_sq := Nat.minFac_sq_le_self (by omega) hnp
        have hmin_ge : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
        have hmin_lt : n.minFac < d := by nlinarith
        exact hprev n.minFac hmin_ge hmin_lt (Nat.minFac_dvd n)
      simp [hp]
    · have hle : d * d ≤ n := Nat.le_of_not_lt hgt
      have hnp : ¬ n.Prime := by
        intro hp
        rcases Bool.or_eq_true_iff.mp hdvd with h | h
        · have hd1 : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
          rcases hp.eq_one_or_self_of_dvd d hd1 with rfl | rfl <;> nlinarith
        · have hd2 : (d + 2) ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
          rcases hp.eq_one_or_self_of_dvd (d + 2) hd2 with h1 | h2e <;> nlinarith
      simp [hnp]
    · have hle : d * d ≤ n := Nat.le_of_not_lt hgt
      have hdn : d ≤ n := by nlinarith
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hdvd
      refine ih (n + 6 - (d + 6)) (by omega) (d + 6) rfl (by omega) (by omega) ?_
      intro k hk2 hklt
      rcases Nat.lt_or_ge k d with hlt | hge
      · exact hprev k hk2 hlt
      · have hcase : k = d ∨ k = d + 1 ∨ k = d + 2 ∨ k = d + 3 ∨ k = d + 4 ∨ k = d + 5 := by omega
        rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
        · exact fun h => hdvd.1 (Nat.mod_eq_zero_of_dvd h)
        · exact fun h => h2 (dvd_trans ⟨(d + 1) / 2, by omega⟩ h)
        · exact fun h => hdvd.2 (Nat.mod_eq_zero_of_dvd h)
        · exact fun h => h2 (dvd_trans ⟨(d + 3) / 2, by omega⟩ h)
        · exact fun h => h3 (dvd_trans ⟨(d + 4) / 3, by omega⟩ h)
        · exact fun h => h2 (dvd_trans ⟨(d + 5) / 2, by omega⟩ h)

private lemma isPrimeSmall_iff (n : ℕ) : isPrimeSmall n = true ↔ n.Prime := by
  unfold isPrimeSmall
  split_ifs with h0 h23 hmod
  · exact ⟨by simp, fun hp => by have := hp.two_le; omega⟩
  · rcases Bool.or_eq_true_iff.mp h23 with h | h
    · rw [beq_iff_eq.mp h]; simp [Nat.prime_two]
    · rw [beq_iff_eq.mp h]; simp [Nat.prime_three]
  · constructor
    · intro h; simp at h
    · intro hp
      have hn2 : 2 ≤ n := Nat.le_of_not_lt h0
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h23
      rcases Bool.or_eq_true_iff.mp hmod with h | h
      · have hd2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
        rcases hp.eq_one_or_self_of_dvd 2 hd2 with h1 | rfl <;> omega
      · have hd3 : 3 ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
        rcases hp.eq_one_or_self_of_dvd 3 hd3 with h1 | rfl <;> omega
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h23 hmod
    refine checkDiv6_spec n (by omega) (fun h => hmod.1 (Nat.mod_eq_zero_of_dvd h))
      (fun h => hmod.2 (Nat.mod_eq_zero_of_dvd h)) (n + 6 - 5) 5 rfl (by omega) (by omega) ?_
    intro k hk2 hk5
    have hk : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk with rfl | rfl | rfl
    · exact fun h => hmod.1 (Nat.mod_eq_zero_of_dvd h)
    · exact fun h => hmod.2 (Nat.mod_eq_zero_of_dvd h)
    · exact fun h => hmod.1 (Nat.mod_eq_zero_of_dvd (dvd_trans ⟨2, rfl⟩ h))

private def isTwinBool (m : ℕ) : Bool :=
  (m == 3) || (m % 6 == 5 && isPrimeSmall m && isPrimeSmall (m + 2))

private lemma isTwinBool_iff (m : ℕ) : isTwinBool m = true ↔ IsLesserTwin m := by
  unfold isTwinBool IsLesserTwin
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
    isPrimeSmall_iff, isPrimeSmall_iff]
  constructor
  · rintro (rfl | ⟨⟨_, hp⟩, hp2⟩)
    · exact ⟨Nat.prime_three, by norm_num⟩
    · exact ⟨hp, hp2⟩
  · rintro ⟨hp, hp2⟩
    by_cases hm3 : m = 3
    · exact Or.inl hm3
    · refine Or.inr ⟨⟨?_, hp⟩, hp2⟩
      have hm2ge : 2 ≤ m := hp.two_le
      have hm2 : m ≠ 2 := by rintro rfl; norm_num at hp2
      have hnot2 : ¬ 2 ∣ m := fun h => hm2 ((hp.eq_one_or_self_of_dvd 2 h).resolve_left (by omega)).symm
      have hnot3 : ¬ 3 ∣ m := fun h => hm3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by omega)).symm
      have hnot3p2 : ¬ 3 ∣ m + 2 := fun h => by
        rcases hp2.eq_one_or_self_of_dvd 3 h with h1 | h3 <;> omega
      have hlt6 : m % 6 < 6 := Nat.mod_lt m (by omega)
      have hdiv6 : 6 * (m / 6) + m % 6 = m := Nat.div_add_mod m 6
      rcases (by omega : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5) with h6 | h6 | h6 | h6 | h6 | h6
      · exact absurd ⟨3 * (m / 6), by omega⟩ hnot2
      · exact absurd ⟨2 * (m / 6) + 1, by omega⟩ hnot3p2
      · exact absurd ⟨3 * (m / 6) + 1, by omega⟩ hnot2
      · exact absurd ⟨2 * (m / 6) + 1, by omega⟩ hnot3
      · exact absurd ⟨3 * (m / 6) + 2, by omega⟩ hnot2
      · exact h6

private def powMod (a e m : ℕ) : ℕ :=
  if m ≤ 1 then 0
  else match e with
    | 0 => 1
    | e + 1 =>
      let h := powMod ((a * a) % m) ((e + 1) / 2) m
      if (e + 1) % 2 == 0 then h else (a * h) % m
termination_by e

private lemma powMod_eq (a e m : ℕ) (hm : 1 < m) : powMod a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on generalizing a with
  | h e ih =>
    cases e with
    | zero => simp [powMod, Nat.not_le.mpr hm, Nat.mod_eq_of_lt hm]
    | succ e =>
      have hm0 : ¬ m ≤ 1 := Nat.not_le.mpr hm
      rw [powMod]; simp only [hm0, ↓reduceIte]
      have hhalf : (e + 1) / 2 < e + 1 := Nat.div_lt_self (Nat.succ_pos e) (by omega)
      rw [ih _ hhalf ((a * a) % m)]
      have hsq : ((a * a) % m) ^ ((e + 1) / 2) % m = (a ^ 2) ^ ((e + 1) / 2) % m := by
        simp only [Nat.pow_mod, Nat.mod_mod, sq]
      rw [hsq, ← pow_mul]
      split_ifs with hev
      · have h2 : 2 * ((e + 1) / 2) = e + 1 := by have := beq_iff_eq.mp hev; omega
        rw [h2]
      · have hodd : 2 * ((e + 1) / 2) + 1 = e + 1 := by
          have : (e + 1) % 2 ≠ 0 := fun h => hev (beq_iff_eq.mpr h)
          omega
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ', hodd]

private def prodFacs : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e, _) :: rest => q ^ e * prodFacs rest

private lemma mem_prodFacs_of_dvd {q : ℕ} (hq : q.Prime) (facs : List (ℕ × ℕ × ℕ))
    (hfacs : ∀ x ∈ facs, x.1.Prime) (hdvd : q ∣ prodFacs facs) :
    ∃ x ∈ facs, x.1 = q := by
  induction facs with
  | nil => simp [prodFacs] at hdvd; exact absurd hdvd hq.ne_one
  | cons x rest ih =>
    simp only [prodFacs] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hx : x.1.Prime := hfacs x (by simp)
      have hq' := hq.dvd_of_dvd_pow h1
      exact ⟨x, by simp, ((hx.eq_one_or_self_of_dvd q hq').resolve_left hq.ne_one).symm⟩
    · obtain ⟨y, hy, hyq⟩ := ih (fun z hz => hfacs z (by simp [hz])) h2
      exact ⟨y, by simp [hy], hyq⟩

private lemma prime_of_pratt {p a : ℕ} (hp1 : 1 < p)
    (hpow1 : a ^ (p - 1) % p = 1)
    (hneq : ∀ q : ℕ, q.Prime → q ∣ p - 1 → a ^ ((p - 1) / q) % p ≠ 1) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have hp_pos : 0 < p - 1 := by omega
  have hcop : Nat.Coprime a p := by
    have he : p - 1 = (p - 2) + 1 := by omega
    have ha1 : (a * a ^ (p - 2)) % p = 1 := by rwa [← pow_succ', ← he]
    refine Nat.coprime_of_dvd' fun k hk hka hkp => ?_
    have hk_dvd : k ∣ a * a ^ (p - 2) := dvd_mul_of_dvd_left hka _
    have hdiv : p * ((a * a ^ (p - 2)) / p) + 1 = a * a ^ (p - 2) := by
      have := Nat.div_add_mod (a * a ^ (p - 2)) p
      rwa [ha1] at this
    have hkd : k ∣ p * ((a * a ^ (p - 2)) / p) := dvd_mul_of_dvd_left hkp _
    have hk1 : k ∣ 1 := by
      have := Nat.dvd_sub hk_dvd hkd
      rwa [show a * a ^ (p - 2) - p * ((a * a ^ (p - 2)) / p) = 1 by omega] at this
    exact hk1
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime a hcop
  have hu_pow : u ^ (p - 1) = 1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, u, ZMod.coe_unitOfCoprime, Units.val_one]
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow1]
    simp
  have hord_dvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_eq : orderOf u = p - 1 := by
    by_contra hne
    have hlt : orderOf u < p - 1 := lt_of_le_of_ne (Nat.le_of_dvd hp_pos hord_dvd) hne
    obtain ⟨m, hm⟩ := hord_dvd
    have hm1 : 1 < m := by
      by_contra hmle
      have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl <;> simp_all
    let q := m.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqm : q ∣ m := Nat.minFac_dvd m
    have hqp : q ∣ p - 1 := hm ▸ dvd_mul_of_dvd_right hqm (orderOf u)
    have hord_q : orderOf u ∣ (p - 1) / q := by
      obtain ⟨r, hr⟩ := hqm
      have hdiv_eq : (p - 1) / q = orderOf u * r := by
        rw [hm, hr]
        exact Nat.div_eq_of_eq_mul_left hq.pos (by ring)
      rw [hdiv_eq]
      exact dvd_mul_right _ _
    have huq : u ^ ((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_q
    have hza : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      have hz := congrArg Units.val huq
      simpa [u, ZMod.coe_unitOfCoprime] using hz
    have hmod : a ^ ((p - 1) / q) % p = 1 := by
      have hme := (ZMod.natCast_eq_natCast_iff _ _ p).mp hza
      change a ^ ((p - 1) / q) % p = 1 % p at hme
      rwa [Nat.mod_eq_of_lt hp1] at hme
    exact hneq q hq hqp hmod
  have hdiv_tot : p - 1 ∣ p.totient := by
    have hd := orderOf_dvd_card (x := u)
    rwa [hord_eq, ZMod.card_units_eq_totient] at hd
  have htot_pos : 0 < p.totient := Nat.totient_pos.mpr (by omega)
  by_contra hnp
  let q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqp : q ∣ p := Nat.minFac_dvd p
  have hq_lt : q < p := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hqp) fun h => hnp (h ▸ hq)
  have hne0 : (q : ZMod p) ≠ 0 := by
    intro h0
    have : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
    have := Nat.le_of_dvd hq.pos this
    omega
  have hnot_u : ∀ x : (ZMod p)ˣ, x.val ≠ (q : ZMod p) := by
    intro x hx
    obtain ⟨r, hr⟩ := hqp
    have hxr : (x.val : ZMod p) * (r : ZMod p) = 0 := by
      rw [hx, ← Nat.cast_mul, ← hr, ZMod.natCast_self]
    have hr0 : (r : ZMod p) = 0 := by
      calc (r : ZMod p) = (x⁻¹.val : ZMod p) * (x.val * (r : ZMod p)) := by
            rw [← mul_assoc]; simp
        _ = 0 := by rw [hxr, mul_zero]
    have hpr : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp hr0
    have hr_pos : 0 < r := by nlinarith [hq.pos]
    have := Nat.le_of_dvd hr_pos hpr
    nlinarith [hq.two_le]
  have hzero_ne_one : (0 : ZMod p) ≠ 1 := by
    intro h01
    have hme := (ZMod.natCast_eq_natCast_iff 0 1 p).mp (by simpa using h01)
    change 0 % p = 1 % p at hme
    rw [Nat.zero_mod, Nat.mod_eq_of_lt hp1] at hme
    omega
  have hx_ne0 : ∀ x : (ZMod p)ˣ, x.val ≠ (0 : ZMod p) := by
    intro x h0
    apply hzero_ne_one
    calc (0 : ZMod p) = x.val * x⁻¹.val := by rw [h0, zero_mul]
      _ = 1 := by simp
  have hsub : Finset.univ.image (fun x : (ZMod p)ˣ => x.val) ⊆
      (Finset.univ.erase (0 : ZMod p)).erase (q : ZMod p) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨hnot_u x, Finset.mem_erase.mpr ⟨hx_ne0 x, Finset.mem_univ _⟩⟩
  have hcard1 : Fintype.card (ZMod p)ˣ ≤ Fintype.card (ZMod p) - 2 := by
    have himg := Finset.card_image_of_injective (Finset.univ : Finset (ZMod p)ˣ) Units.val_injective
    have hle := Finset.card_le_card hsub
    rw [himg, Finset.card_univ] at hle
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _)] at hle
    exact hle
  rw [ZMod.card_units_eq_totient, ZMod.card] at hcard1
  have hle_tot : p - 1 ≤ p.totient := Nat.le_of_dvd htot_pos hdiv_tot
  omega

private def twinTree_s0 : BinTree (ℕ) :=
  (.node 71 (.node 227 (.node 821 (.node 2087 (.node 5021 (.node 13757 (.node 33149 .leaf .leaf) (.node 56099 .leaf .leaf)) (.node 22637 (.node 44279 .leaf .leaf) (.node 69191 .leaf .leaf))) (.node 9041 (.node 18131 (.node 38567 .leaf .leaf) (.node 62927 .leaf .leaf)) (.node 28109 (.node 49937 .leaf .leaf) (.node 75167 .leaf .leaf)))) (.node 3557 (.node 6869 (.node 16187 (.node 35507 .leaf .leaf) (.node 58907 .leaf .leaf)) (.node 25601 (.node 47711 .leaf .leaf) (.node 71549 .leaf .leaf))) (.node 11117 (.node 20717 (.node 41759 .leaf .leaf) (.node 65717 .leaf .leaf)) (.node 31121 (.node 52901 .leaf .leaf) (.node 78539 .leaf .leaf))))) (.node 1451 (.node 2801 (.node 6089 (.node 14867 (.node 34259 .leaf .leaf) (.node 57329 .leaf .leaf)) (.node 23741 (.node 46271 .leaf .leaf) (.node 70457 .leaf .leaf))) (.node 10067 (.node 19541 (.node 40037 .leaf .leaf) (.node 64301 .leaf .leaf)) (.node 29567 (.node 51347 .leaf .leaf) (.node 76829 .leaf .leaf)))) (.node 4241 (.node 8009 (.node 17489 (.node 37019 .leaf .leaf) (.node 60647 .leaf .leaf)) (.node 27059 (.node 48989 .leaf .leaf) (.node 73061 .leaf .leaf))) (.node 12239 (.node 21599 (.node 43049 .leaf .leaf) (.node 67409 .leaf .leaf)) (.node 32189 (.node 54539 .leaf .leaf) .leaf))))) (.node 461 (.node 1091 (.node 2381 (.node 5519 (.node 14249 (.node 33749 .leaf .leaf) (.node 56711 .leaf .leaf)) (.node 23201 (.node 45179 .leaf .leaf) (.node 69857 .leaf .leaf))) (.node 9629 (.node 19079 (.node 39161 .leaf .leaf) (.node 63419 .leaf .leaf)) (.node 28619 (.node 50591 .leaf .leaf) (.node 76001 .leaf .leaf)))) (.node 4001 (.node 7457 (.node 16901 (.node 36107 .leaf .leaf) (.node 59441 .leaf .leaf)) (.node 26681 (.node 48539 .leaf .leaf) (.node 72227 .leaf .leaf))) (.node 11777 (.node 21059 (.node 42281 .leaf .leaf) (.node 66749 .leaf .leaf)) (.node 31721 (.node 53591 .leaf .leaf) (.node 79559 .leaf .leaf))))) (.node 1787 (.node 3329 (.node 6569 (.node 15647 (.node 34757 .leaf .leaf) (.node 58169 .leaf .leaf)) (.node 24977 (.node 46829 .leaf .leaf) (.node 70979 .leaf .leaf))) (.node 10499 (.node 20147 (.node 41141 .leaf .leaf) (.node 65099 .leaf .leaf)) (.node 30389 (.node 51971 .leaf .leaf) (.node 77489 .leaf .leaf)))) (.node 4637 (.node 8597 (.node 17909 (.node 37691 .leaf .leaf) (.node 61379 .leaf .leaf)) (.node 27581 (.node 49391 .leaf .leaf) (.node 74381 .leaf .leaf))) (.node 13007 (.node 22157 (.node 43787 .leaf .leaf) (.node 68447 .leaf .leaf)) (.node 32609 (.node 55439 .leaf .leaf) .leaf))))))

private def twinTree_s1 : BinTree (ℕ) :=
  (.node 149 (.node 311 (.node 1019 (.node 2237 (.node 5417 (.node 13931 (.node 33347 .leaf .leaf) (.node 56477 .leaf .leaf)) (.node 22961 (.node 44699 .leaf .leaf) (.node 69497 .leaf .leaf))) (.node 9419 (.node 18521 (.node 38711 .leaf .leaf) (.node 63029 .leaf .leaf)) (.node 28349 (.node 50129 .leaf .leaf) (.node 75539 .leaf .leaf)))) (.node 3821 (.node 7211 (.node 16631 (.node 35801 .leaf .leaf) (.node 59207 .leaf .leaf)) (.node 25997 (.node 48119 .leaf .leaf) (.node 72089 .leaf .leaf))) (.node 11489 (.node 20897 (.node 42017 .leaf .leaf) (.node 65981 .leaf .leaf)) (.node 31319 (.node 53231 .leaf .leaf) (.node 78977 .leaf .leaf))))) (.node 1619 (.node 3167 (.node 6299 (.node 15329 (.node 34499 .leaf .leaf) (.node 57791 .leaf .leaf)) (.node 24179 (.node 46589 .leaf .leaf) (.node 70841 .leaf .leaf))) (.node 10301 (.node 19889 (.node 40529 .leaf .leaf) (.node 64781 .leaf .leaf)) (.node 30011 (.node 51719 .leaf .leaf) (.node 77261 .leaf .leaf)))) (.node 4421 (.node 8291 (.node 17681 (.node 37361 .leaf .leaf) (.node 60899 .leaf .leaf)) (.node 27407 (.node 49199 .leaf .leaf) (.node 73847 .leaf .leaf))) (.node 12611 (.node 21839 (.node 43577 .leaf .leaf) (.node 67931 .leaf .leaf)) (.node 32411 (.node 55049 .leaf .leaf) .leaf))))) (.node 617 (.node 1289 (.node 2687 (.node 5741 (.node 14549 (.node 34031 .leaf .leaf) (.node 56921 .leaf .leaf)) (.node 23561 (.node 45821 .leaf .leaf) (.node 70139 .leaf .leaf))) (.node 9857 (.node 19379 (.node 39371 .leaf .leaf) (.node 63689 .leaf .leaf)) (.node 29129 (.node 51131 .leaf .leaf) (.node 76367 .leaf .leaf)))) (.node 4127 (.node 7589 (.node 17207 (.node 36779 .leaf .leaf) (.node 60089 .leaf .leaf)) (.node 26861 (.node 48779 .leaf .leaf) (.node 72647 .leaf .leaf))) (.node 12041 (.node 21491 (.node 42641 .leaf .leaf) (.node 67187 .leaf .leaf)) (.node 32027 (.node 54011 .leaf .leaf) .leaf)))) (.node 1949 (.node 3461 (.node 6761 (.node 15971 (.node 35051 .leaf .leaf) (.node 58439 .leaf .leaf)) (.node 25307 (.node 47387 .leaf .leaf) (.node 71339 .leaf .leaf))) (.node 10889 (.node 20477 (.node 41387 .leaf .leaf) (.node 65519 .leaf .leaf)) (.node 30839 (.node 52361 .leaf .leaf) (.node 78137 .leaf .leaf)))) (.node 4799 (.node 8861 (.node 18041 (.node 38237 .leaf .leaf) (.node 62129 .leaf .leaf)) (.node 27791 (.node 49667 .leaf .leaf) (.node 74717 .leaf .leaf))) (.node 13679 (.node 22481 (.node 44087 .leaf .leaf) (.node 68879 .leaf .leaf)) (.node 32909 (.node 55817 .leaf .leaf) .leaf))))))

private def twinTree_s2 : BinTree (ℕ) :=
  (.node 107 (.node 269 (.node 857 (.node 2129 (.node 5231 (.node 13877 (.node 33287 .leaf .leaf) (.node 56237 .leaf .leaf)) (.node 22739 (.node 44531 .leaf .leaf) (.node 69401 .leaf .leaf))) (.node 9281 (.node 18287 (.node 38651 .leaf .leaf) (.node 62981 .leaf .leaf)) (.node 28277 (.node 50021 .leaf .leaf) (.node 75389 .leaf .leaf)))) (.node 3671 (.node 6959 (.node 16361 (.node 35591 .leaf .leaf) (.node 59021 .leaf .leaf)) (.node 25847 (.node 47777 .leaf .leaf) (.node 71807 .leaf .leaf))) (.node 11171 (.node 20771 (.node 41957 .leaf .leaf) (.node 65837 .leaf .leaf)) (.node 31181 (.node 53147 .leaf .leaf) (.node 78779 .leaf .leaf))))) (.node 1487 (.node 2999 (.node 6197 (.node 15269 (.node 34367 .leaf .leaf) (.node 57527 .leaf .leaf)) (.node 23909 (.node 46349 .leaf .leaf) (.node 70571 .leaf .leaf))) (.node 10139 (.node 19751 (.node 40151 .leaf .leaf) (.node 64577 .leaf .leaf)) (.node 29759 (.node 51437 .leaf .leaf) (.node 76961 .leaf .leaf)))) (.node 4271 (.node 8219 (.node 17597 (.node 37307 .leaf .leaf) (.node 60761 .leaf .leaf)) (.node 27239 (.node 49121 .leaf .leaf) (.node 73607 .leaf .leaf))) (.node 12377 (.node 21647 (.node 43397 .leaf .leaf) (.node 67577 .leaf .leaf)) (.node 32321 (.node 54629 .leaf .leaf) .leaf))))) (.node 569 (.node 1229 (.node 2591 (.node 5651 (.node 14387 (.node 33809 .leaf .leaf) (.node 56891 .leaf .leaf)) (.node 23369 (.node 45341 .leaf .leaf) (.node 70001 .leaf .leaf))) (.node 9719 (.node 19181 (.node 39239 .leaf .leaf) (.node 63599 .leaf .leaf)) (.node 28751 (.node 50969 .leaf .leaf) (.node 76157 .leaf .leaf)))) (.node 4049 (.node 7547 (.node 17027 (.node 36467 .leaf .leaf) (.node 59627 .leaf .leaf)) (.node 26711 (.node 48677 .leaf .leaf) (.node 72269 .leaf .leaf))) (.node 11939 (.node 21317 (.node 42461 .leaf .leaf) (.node 66947 .leaf .leaf)) (.node 31769 (.node 53717 .leaf .leaf) .leaf)))) (.node 1877 (.node 3371 (.node 6689 (.node 15737 (.node 34847 .leaf .leaf) (.node 58367 .leaf .leaf)) (.node 25169 (.node 47147 .leaf .leaf) (.node 71261 .leaf .leaf))) (.node 10709 (.node 20357 (.node 41201 .leaf .leaf) (.node 65267 .leaf .leaf)) (.node 30491 (.node 52181 .leaf .leaf) (.node 77687 .leaf .leaf)))) (.node 4721 (.node 8819 (.node 17957 (.node 37811 .leaf .leaf) (.node 61559 .leaf .leaf)) (.node 27737 (.node 49529 .leaf .leaf) (.node 74507 .leaf .leaf))) (.node 13337 (.node 22277 (.node 43961 .leaf .leaf) (.node 68711 .leaf .leaf)) (.node 32801 (.node 55631 .leaf .leaf) .leaf))))))

private def twinTree_s3 : BinTree (ℕ) :=
  (.node 191 (.node 419 (.node 1049 (.node 2309 (.node 5477 (.node 14009 (.node 33599 .leaf .leaf) (.node 56531 .leaf .leaf)) (.node 23039 (.node 45119 .leaf .leaf) (.node 69761 .leaf .leaf))) (.node 9437 (.node 18911 (.node 38921 .leaf .leaf) (.node 63311 .leaf .leaf)) (.node 28547 (.node 50459 .leaf .leaf) (.node 75707 .leaf .leaf)))) (.node 3917 (.node 7331 (.node 16691 (.node 35897 .leaf .leaf) (.node 59357 .leaf .leaf)) (.node 26249 (.node 48407 .leaf .leaf) (.node 72167 .leaf .leaf))) (.node 11699 (.node 21011 (.node 42179 .leaf .leaf) (.node 66359 .leaf .leaf)) (.node 31511 (.node 53279 .leaf .leaf) (.node 79229 .leaf .leaf))))) (.node 1697 (.node 3257 (.node 6449 (.node 15581 (.node 34589 .leaf .leaf) (.node 58109 .leaf .leaf)) (.node 24419 (.node 46769 .leaf .leaf) (.node 70919 .leaf .leaf))) (.node 10427 (.node 19991 (.node 40697 .leaf .leaf) (.node 64919 .leaf .leaf)) (.node 30137 (.node 51827 .leaf .leaf) (.node 77417 .leaf .leaf)))) (.node 4517 (.node 8429 (.node 17789 (.node 37571 .leaf .leaf) (.node 61151 .leaf .leaf)) (.node 27527 (.node 49331 .leaf .leaf) (.node 74159 .leaf .leaf))) (.node 12917 (.node 22091 (.node 43649 .leaf .leaf) (.node 68207 .leaf .leaf)) (.node 32531 (.node 55331 .leaf .leaf) .leaf))))) (.node 659 (.node 1319 (.node 2729 (.node 5867 (.node 14591 (.node 34157 .leaf .leaf) (.node 57221 .leaf .leaf)) (.node 23669 (.node 46091 .leaf .leaf) (.node 70199 .leaf .leaf))) (.node 10007 (.node 19427 (.node 39827 .leaf .leaf) (.node 64151 .leaf .leaf)) (.node 29387 (.node 51239 .leaf .leaf) (.node 76541 .leaf .leaf)))) (.node 4217 (.node 7877 (.node 17387 (.node 36899 .leaf .leaf) (.node 60167 .leaf .leaf)) (.node 26891 (.node 48857 .leaf .leaf) (.node 72869 .leaf .leaf))) (.node 12107 (.node 21557 (.node 42839 .leaf .leaf) (.node 67217 .leaf .leaf)) (.node 32117 (.node 54419 .leaf .leaf) .leaf)))) (.node 2027 (.node 3527 (.node 6791 (.node 16067 (.node 35279 .leaf .leaf) (.node 58601 .leaf .leaf)) (.node 25469 (.node 47657 .leaf .leaf) (.node 71411 .leaf .leaf))) (.node 11057 (.node 20549 (.node 41519 .leaf .leaf) (.node 65579 .leaf .leaf)) (.node 30869 (.node 52709 .leaf .leaf) (.node 78437 .leaf .leaf)))) (.node 4967 (.node 8999 (.node 18059 (.node 38447 .leaf .leaf) (.node 62189 .leaf .leaf)) (.node 27941 (.node 49787 .leaf .leaf) (.node 74759 .leaf .leaf))) (.node 13709 (.node 22571 (.node 44201 .leaf .leaf) (.node 69029 .leaf .leaf)) (.node 32969 (.node 55931 .leaf .leaf) .leaf))))))

private def twinTree_s4 : BinTree (ℕ) :=
  (.node 101 (.node 239 (.node 827 (.node 2111 (.node 5099 (.node 13829 (.node 33179 .leaf .leaf) (.node 56207 .leaf .leaf)) (.node 22697 (.node 44381 .leaf .leaf) (.node 69257 .leaf .leaf))) (.node 9239 (.node 18251 (.node 38609 .leaf .leaf) (.node 62969 .leaf .leaf)) (.node 28181 (.node 49991 .leaf .leaf) (.node 75209 .leaf .leaf)))) (.node 3581 (.node 6947 (.node 16229 (.node 35531 .leaf .leaf) (.node 59009 .leaf .leaf)) (.node 25799 (.node 47741 .leaf .leaf) (.node 71711 .leaf .leaf))) (.node 11159 (.node 20747 (.node 41849 .leaf .leaf) (.node 65729 .leaf .leaf)) (.node 31151 (.node 53087 .leaf .leaf) (.node 78569 .leaf .leaf))))) (.node 1481 (.node 2969 (.node 6131 (.node 15137 (.node 34301 .leaf .leaf) (.node 57347 .leaf .leaf)) (.node 23831 (.node 46307 .leaf .leaf) (.node 70487 .leaf .leaf))) (.node 10091 (.node 19697 (.node 40127 .leaf .leaf) (.node 64451 .leaf .leaf)) (.node 29669 (.node 51419 .leaf .leaf) (.node 76871 .leaf .leaf)))) (.node 4259 (.node 8087 (.node 17579 (.node 37199 .leaf .leaf) (.node 60659 .leaf .leaf)) (.node 27107 (.node 49031 .leaf .leaf) (.node 73361 .leaf .leaf))) (.node 12251 (.node 21611 (.node 43319 .leaf .leaf) (.node 67427 .leaf .leaf)) (.node 32297 (.node 54581 .leaf .leaf) .leaf))))) (.node 521 (.node 1151 (.node 2549 (.node 5639 (.node 14321 (.node 33767 .leaf .leaf) (.node 56807 .leaf .leaf)) (.node 23291 (.node 45317 .leaf .leaf) (.node 69929 .leaf .leaf))) (.node 9677 (.node 19139 (.node 39227 .leaf .leaf) (.node 63587 .leaf .leaf)) (.node 28661 (.node 50891 .leaf .leaf) (.node 76079 .leaf .leaf)))) (.node 4019 (.node 7487 (.node 16979 (.node 36341 .leaf .leaf) (.node 59471 .leaf .leaf)) (.node 26699 (.node 48647 .leaf .leaf) (.node 72251 .leaf .leaf))) (.node 11831 (.node 21191 (.node 42407 .leaf .leaf) (.node 66851 .leaf .leaf)) (.node 31727 (.node 53609 .leaf .leaf) .leaf)))) (.node 1871 (.node 3359 (.node 6659 (.node 15731 (.node 34841 .leaf .leaf) (.node 58229 .leaf .leaf)) (.node 25031 (.node 47057 .leaf .leaf) (.node 70997 .leaf .leaf))) (.node 10529 (.node 20231 (.node 41177 .leaf .leaf) (.node 65171 .leaf .leaf)) (.node 30467 (.node 52067 .leaf .leaf) (.node 77549 .leaf .leaf)))) (.node 4649 (.node 8627 (.node 17921 (.node 37781 .leaf .leaf) (.node 61469 .leaf .leaf)) (.node 27689 (.node 49409 .leaf .leaf) (.node 74411 .leaf .leaf))) (.node 13217 (.node 22271 (.node 43889 .leaf .leaf) (.node 68489 .leaf .leaf)) (.node 32717 (.node 55619 .leaf .leaf) .leaf))))))

private def twinTree_s5 : BinTree (ℕ) :=
  (.node 179 (.node 347 (.node 1031 (.node 2267 (.node 5441 (.node 13997 (.node 33587 .leaf .leaf) (.node 56501 .leaf .leaf)) (.node 23027 (.node 44771 .leaf .leaf) (.node 69737 .leaf .leaf))) (.node 9431 (.node 18539 (.node 38747 .leaf .leaf) (.node 63197 .leaf .leaf)) (.node 28409 (.node 50261 .leaf .leaf) (.node 75617 .leaf .leaf)))) (.node 3851 (.node 7307 (.node 16649 (.node 35837 .leaf .leaf) (.node 59219 .leaf .leaf)) (.node 26111 (.node 48311 .leaf .leaf) (.node 72101 .leaf .leaf))) (.node 11549 (.node 20981 (.node 42071 .leaf .leaf) (.node 66107 .leaf .leaf)) (.node 31391 (.node 53267 .leaf .leaf) (.node 79151 .leaf .leaf))))) (.node 1667 (.node 3251 (.node 6359 (.node 15359 (.node 34511 .leaf .leaf) (.node 57899 .leaf .leaf)) (.node 24371 (.node 46679 .leaf .leaf) (.node 70877 .leaf .leaf))) (.node 10331 (.node 19961 (.node 40637 .leaf .leaf) (.node 64877 .leaf .leaf)) (.node 30089 (.node 51767 .leaf .leaf) (.node 77267 .leaf .leaf)))) (.node 4481 (.node 8387 (.node 17747 (.node 37547 .leaf .leaf) (.node 60917 .leaf .leaf)) (.node 27479 (.node 49277 .leaf .leaf) (.node 74099 .leaf .leaf))) (.node 12821 (.node 22037 (.node 43607 .leaf .leaf) (.node 68111 .leaf .leaf)) (.node 32441 (.node 55217 .leaf .leaf) .leaf))))) (.node 641 (.node 1301 (.node 2711 (.node 5849 (.node 14561 (.node 34127 .leaf .leaf) (.node 57191 .leaf .leaf)) (.node 23627 (.node 46049 .leaf .leaf) (.node 70181 .leaf .leaf))) (.node 9929 (.node 19421 (.node 39509 .leaf .leaf) (.node 63839 .leaf .leaf)) (.node 29207 (.node 51197 .leaf .leaf) (.node 76421 .leaf .leaf)))) (.node 4157 (.node 7757 (.node 17291 (.node 36791 .leaf .leaf) (.node 60101 .leaf .leaf)) (.node 26879 (.node 48821 .leaf .leaf) (.node 72671 .leaf .leaf))) (.node 12071 (.node 21521 (.node 42701 .leaf .leaf) (.node 67211 .leaf .leaf)) (.node 32057 (.node 54401 .leaf .leaf) .leaf)))) (.node 1997 (.node 3467 (.node 6779 (.node 16061 (.node 35081 .leaf .leaf) (.node 58451 .leaf .leaf)) (.node 25409 (.node 47417 .leaf .leaf) (.node 71387 .leaf .leaf))) (.node 10937 (.node 20507 (.node 41411 .leaf .leaf) (.node 65537 .leaf .leaf)) (.node 30851 (.node 52541 .leaf .leaf) (.node 78191 .leaf .leaf)))) (.node 4931 (.node 8969 (.node 18047 (.node 38327 .leaf .leaf) (.node 62141 .leaf .leaf)) (.node 27917 (.node 49739 .leaf .leaf) (.node 74729 .leaf .leaf))) (.node 13691 (.node 22541 (.node 44129 .leaf .leaf) (.node 68897 .leaf .leaf)) (.node 32939 (.node 55901 .leaf .leaf) .leaf))))))

private def twinTree_s6 : BinTree (ℕ) :=
  (.node 137 (.node 281 (.node 881 (.node 2141 (.node 5279 (.node 13901 (.node 33329 .leaf .leaf) (.node 56267 .leaf .leaf)) (.node 22859 (.node 44621 .leaf .leaf) (.node 69491 .leaf .leaf))) (.node 9341 (.node 18311 (.node 38669 .leaf .leaf) (.node 62987 .leaf .leaf)) (.node 28307 (.node 50051 .leaf .leaf) (.node 75401 .leaf .leaf)))) (.node 3767 (.node 7127 (.node 16451 (.node 35729 .leaf .leaf) (.node 59051 .leaf .leaf)) (.node 25931 (.node 47807 .leaf .leaf) (.node 71879 .leaf .leaf))) (.node 11351 (.node 20807 (.node 41981 .leaf .leaf) (.node 65927 .leaf .leaf)) (.node 31247 (.node 53171 .leaf .leaf) (.node 78887 .leaf .leaf))))) (.node 1607 (.node 3119 (.node 6269 (.node 15287 (.node 34469 .leaf .leaf) (.node 57557 .leaf .leaf)) (.node 24107 (.node 46439 .leaf .leaf) (.node 70619 .leaf .leaf))) (.node 10271 (.node 19841 (.node 40427 .leaf .leaf) (.node 64661 .leaf .leaf)) (.node 29879 (.node 51479 .leaf .leaf) (.node 77237 .leaf .leaf)))) (.node 4337 (.node 8231 (.node 17657 (.node 37337 .leaf .leaf) (.node 60887 .leaf .leaf)) (.node 27281 (.node 49169 .leaf .leaf) (.node 73679 .leaf .leaf))) (.node 12539 (.node 21737 (.node 43541 .leaf .leaf) (.node 67757 .leaf .leaf)) (.node 32369 (.node 54917 .leaf .leaf) .leaf))))) (.node 599 (.node 1277 (.node 2657 (.node 5657 (.node 14447 (.node 33827 .leaf .leaf) (.node 56909 .leaf .leaf)) (.node 23537 (.node 45587 .leaf .leaf) (.node 70121 .leaf .leaf))) (.node 9767 (.node 19211 (.node 39341 .leaf .leaf) (.node 63647 .leaf .leaf)) (.node 29021 (.node 51059 .leaf .leaf) (.node 76259 .leaf .leaf)))) (.node 4091 (.node 7559 (.node 17189 (.node 36527 .leaf .leaf) (.node 59669 .leaf .leaf)) (.node 26729 (.node 48731 .leaf .leaf) (.node 72467 .leaf .leaf))) (.node 11969 (.node 21377 (.node 42569 .leaf .leaf) (.node 67139 .leaf .leaf)) (.node 31847 (.node 53897 .leaf .leaf) .leaf)))) (.node 1931 (.node 3389 (.node 6701 (.node 15887 (.node 34961 .leaf .leaf) (.node 58391 .leaf .leaf)) (.node 25301 (.node 47351 .leaf .leaf) (.node 71327 .leaf .leaf))) (.node 10859 (.node 20441 (.node 41231 .leaf .leaf) (.node 65447 .leaf .leaf)) (.node 30557 (.node 52289 .leaf .leaf) (.node 77711 .leaf .leaf)))) (.node 4787 (.node 8837 (.node 17987 (.node 37991 .leaf .leaf) (.node 61979 .leaf .leaf)) (.node 27749 (.node 49547 .leaf .leaf) (.node 74609 .leaf .leaf))) (.node 13397 (.node 22367 (.node 44027 .leaf .leaf) (.node 68819 .leaf .leaf)) (.node 32831 (.node 55661 .leaf .leaf) .leaf))))))

private def twinTree_s7 : BinTree (ℕ) :=
  (.node 197 (.node 431 (.node 1061 (.node 2339 (.node 5501 (.node 14081 (.node 33617 .leaf .leaf) (.node 56597 .leaf .leaf)) (.node 23057 (.node 45137 .leaf .leaf) (.node 69827 .leaf .leaf))) (.node 9461 (.node 18917 (.node 39041 .leaf .leaf) (.node 63389 .leaf .leaf)) (.node 28571 (.node 50549 .leaf .leaf) (.node 75989 .leaf .leaf)))) (.node 3929 (.node 7349 (.node 16829 (.node 36011 .leaf .leaf) (.node 59417 .leaf .leaf)) (.node 26261 (.node 48479 .leaf .leaf) (.node 72221 .leaf .leaf))) (.node 11717 (.node 21017 (.node 42221 .leaf .leaf) (.node 66569 .leaf .leaf)) (.node 31541 (.node 53549 .leaf .leaf) (.node 79397 .leaf .leaf))))) (.node 1721 (.node 3299 (.node 6551 (.node 15641 (.node 34649 .leaf .leaf) (.node 58151 .leaf .leaf)) (.node 24917 (.node 46817 .leaf .leaf) (.node 70949 .leaf .leaf))) (.node 10457 (.node 20021 (.node 40847 .leaf .leaf) (.node 65027 .leaf .leaf)) (.node 30269 (.node 51869 .leaf .leaf) (.node 77477 .leaf .leaf)))) (.node 4547 (.node 8537 (.node 17837 (.node 37589 .leaf .leaf) (.node 61331 .leaf .leaf)) (.node 27539 (.node 49367 .leaf .leaf) (.node 74201 .leaf .leaf))) (.node 13001 (.node 22109 (.node 43781 .leaf .leaf) (.node 68279 .leaf .leaf)) (.node 32561 (.node 55337 .leaf .leaf) .leaf))))) (.node 809 (.node 1427 (.node 2789 (.node 5879 (.node 14627 (.node 34211 .leaf .leaf) (.node 57269 .leaf .leaf)) (.node 23687 (.node 46181 .leaf .leaf) (.node 70379 .leaf .leaf))) (.node 10037 (.node 19469 (.node 39839 .leaf .leaf) (.node 64187 .leaf .leaf)) (.node 29399 (.node 51341 .leaf .leaf) (.node 76649 .leaf .leaf)))) (.node 4229 (.node 7949 (.node 17417 (.node 36929 .leaf .leaf) (.node 60257 .leaf .leaf)) (.node 26951 (.node 48869 .leaf .leaf) (.node 73037 .leaf .leaf))) (.node 12161 (.node 21587 (.node 42899 .leaf .leaf) (.node 67271 .leaf .leaf)) (.node 32141 (.node 54497 .leaf .leaf) .leaf)))) (.node 2081 (.node 3539 (.node 6827 (.node 16139 (.node 35447 .leaf .leaf) (.node 58787 .leaf .leaf)) (.node 25577 (.node 47699 .leaf .leaf) (.node 71471 .leaf .leaf))) (.node 11069 (.node 20639 (.node 41609 .leaf .leaf) (.node 65699 .leaf .leaf)) (.node 31079 (.node 52859 .leaf .leaf) (.node 78509 .leaf .leaf)))) (.node 5009 (.node 9011 (.node 18119 (.node 38459 .leaf .leaf) (.node 62297 .leaf .leaf)) (.node 28097 (.node 49919 .leaf .leaf) (.node 75011 .leaf .leaf))) (.node 13721 (.node 22619 (.node 44267 .leaf .leaf) (.node 69149 .leaf .leaf)) (.node 33071 (.node 56039 .leaf .leaf) .leaf))))))

private def twinTree : BinTree (ℕ) :=
(.node 3
  (.node 5
    (.node 17
      twinTree_s0
      twinTree_s1)
    (.node 41
      twinTree_s2
      twinTree_s3))
  (.node 11
    (.node 29
      twinTree_s4
      twinTree_s5)
    (.node 59
      twinTree_s6
      twinTree_s7)))

private def witTree_s0 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (148,32,33) (.node (367,100,102) (.node (88,242,246) (.node (103,565,567) (.node (205,1251,1253) .leaf .leaf) (.node (307,2014,2015) .leaf .leaf)) (.node (142,886,887) (.node (202,1631,1632) .leaf .leaf) (.node (262,2416,2417) .leaf .leaf))) (.node (133,411,413) (.node (127,729,731) (.node (190,1430,1431) .leaf .leaf) (.node (256,2210,2211) .leaf .leaf)) (.node (7,1074,1075) (.node (103,1821,1822) .leaf .leaf) (.node (232,2614,2615) .leaf .leaf)))) (.node (58,0,0) (.node (112,334,337) (.node (118,646,647) (.node (196,1351,1353) .leaf .leaf) (.node (280,2106,2108) .leaf .leaf)) (.node (106,982,983) (.node (226,1727,1728) .leaf .leaf) (.node (292,2521,2522) .leaf .leaf))) (.node (385,483,485) (.node (100,804,806) (.node (127,1538,1541) .leaf .leaf) (.node (262,2315,2316) .leaf .leaf)) (.node (151,1153,1155) (.node (235,1914,1916) .leaf .leaf) (.node (322,2711,2712) .leaf .leaf)))))

private def witTree_s1 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (37,0,0) (.node (52,0,0) (.node (37,294,295) (.node (121,0,0) (.node (160,1301,1302) .leaf .leaf) (.node (25,2057,2059) .leaf .leaf)) (.node (175,929,930) (.node (259,1679,1680) .leaf .leaf) (.node (235,2464,2466) .leaf .leaf))) (.node (301,442,444) (.node (139,0,0) (.node (238,1483,1484) .leaf .leaf) (.node (298,2258,2260) .leaf .leaf)) (.node (172,0,0) (.node (241,1867,1870) .leaf .leaf) (.node (295,2669,2670) .leaf .leaf)))) (.node (61,205,206) (.node (85,376,377) (.node (112,692,693) (.node (220,1389,1390) .leaf .leaf) (.node (160,2157,2158) .leaf .leaf)) (.node (205,1033,1034) (.node (220,1774,1775) .leaf .leaf) (.node (211,2569,2570) .leaf .leaf))) (.node (52,522,524) (.node (97,843,844) (.node (622,1582,1585) .leaf .leaf) (.node (265,2367,2368) .leaf .leaf)) (.node (160,1199,1200) (.node (550,1961,1963) .leaf .leaf) .leaf))))

private def witTree_s2 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (34,0,0) (.node (52,116,117) (.node (670,270,273) (.node (70,587,589) (.node (175,1275,1276) .leaf .leaf) (.node (247,2033,2034) .leaf .leaf)) (.node (61,908,909) (.node (190,1651,1652) .leaf .leaf) (.node (286,2439,2440) .leaf .leaf))) (.node (112,424,426) (.node (175,748,749) (.node (154,1455,1456) .leaf .leaf) (.node (7,2232,2235) .leaf .leaf)) (.node (817,1100,1101) (.node (187,1849,1850) .leaf .leaf) (.node (283,2637,2638) .leaf .leaf)))) (.node (58,182,183) (.node (58,351,352) (.node (136,670,672) (.node (190,0,0) .leaf .leaf) (.node (232,2133,2134) .leaf .leaf)) (.node (382,1007,1008) (.node (220,0,0) .leaf .leaf) (.node (262,2546,2548) .leaf .leaf))) (.node (103,505,506) (.node (145,0,0) (.node (175,1556,1558) .leaf .leaf) (.node (307,2341,2342) .leaf .leaf)) (.node (133,1174,1176) (.node (202,1936,1937) .leaf .leaf) (.node (445,2734,2735) .leaf .leaf)))))

private def witTree_s3 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (46,85,86) (.node (130,152,153) (.node (82,0,0) (.node (22,629,630) (.node (178,1325,1330) .leaf .leaf) (.node (100,2085,2086) .leaf .leaf)) (.node (262,955,958) (.node (280,1706,1707) .leaf .leaf) (.node (142,2495,2496) .leaf .leaf))) (.node (37,461,462) (.node (142,0,0) (.node (208,1512,1513) .leaf .leaf) (.node (217,2279,2281) .leaf .leaf)) (.node (562,1137,1139) (.node (262,1893,1895) .leaf .leaf) (.node (307,2690,2692) .leaf .leaf)))) (.node (76,223,225) (.node (85,389,390) (.node (685,709,711) (.node (178,1410,1413) .leaf .leaf) (.node (367,2183,2186) .leaf .leaf)) (.node (154,1050,1051) (.node (184,1796,1798) .leaf .leaf) (.node (247,2593,2594) .leaf .leaf))) (.node (112,543,544) (.node (157,865,866) (.node (241,1605,1606) .leaf .leaf) (.node (241,2389,2392) .leaf .leaf)) (.node (142,1228,1229) (.node (55,1984,1986) .leaf .leaf) .leaf))))

private def witTree_s4 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (67,37,40) (.node (43,108,109) (.node (46,256,257) (.node (97,576,577) (.node (616,1264,1266) .leaf .leaf) (.node (241,2024,2026) .leaf .leaf)) (.node (100,898,899) (.node (202,1638,1640) .leaf .leaf) (.node (265,2425,2426) .leaf .leaf))) (.node (97,0,0) (.node (124,739,740) (.node (196,1440,1441) .leaf .leaf) (.node (157,2218,2220) .leaf .leaf)) (.node (205,1086,1089) (.node (190,1835,1836) .leaf .leaf) (.node (292,2625,2626) .leaf .leaf)))) (.node (40,173,174) (.node (85,0,0) (.node (100,658,659) (.node (199,1362,1363) .leaf .leaf) (.node (232,2120,2122) .leaf .leaf)) (.node (160,996,399) (.node (190,1739,1741) .leaf .leaf) (.node (280,2532,2535) .leaf .leaf))) (.node (37,496,497) (.node (148,814,815) (.node (205,0,0) .leaf .leaf) (.node (289,2325,2326) .leaf .leaf)) (.node (385,1165,1166) (.node (229,1924,1925) .leaf .leaf) (.node (301,2722,2724) .leaf .leaf)))))

private def witTree_s5 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (22,75,76) (.node (82,144,145) (.node (175,304,307) (.node (67,615,616) (.node (157,1313,1314) .leaf .leaf) (.node (322,2069,2071) .leaf .leaf)) (.node (160,940,941) (.node (235,1693,1695) .leaf .leaf) (.node (265,2477,2478) .leaf .leaf))) (.node (97,450,451) (.node (340,775,777) (.node (175,1497,1498) .leaf .leaf) (.node (226,2268,2270) .leaf .leaf)) (.node (175,1127,1128) (.node (82,1883,1885) .leaf .leaf) (.node (271,2678,2679) .leaf .leaf)))) (.node (58,215,216) (.node (91,0,0) (.node (133,0,0) (.node (187,1398,1399) .leaf .leaf) (.node (802,2169,2171) .leaf .leaf)) (.node (166,0,0) (.node (202,1783,1784) .leaf .leaf) (.node (253,2585,2586) .leaf .leaf))) (.node (109,532,533) (.node (25,855,856) (.node (148,1595,1596) .leaf .leaf) (.node (265,2376,2378) .leaf .leaf)) (.node (178,1214,1215) (.node (232,1972,1973) .leaf .leaf) .leaf))))

private def witTree_s6 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (310,56,59) (.node (61,125,126) (.node (76,0,0) (.node (10,597,599) (.node (7,1288,1290) .leaf .leaf) (.node (163,2046,2048) .leaf .leaf)) (.node (154,0,0) (.node (208,1661,1662) .leaf .leaf) (.node (487,2449,2451) .leaf .leaf))) (.node (100,0,0) (.node (112,759,761) (.node (160,1469,1471) .leaf .leaf) (.node (262,2245,2246) .leaf .leaf)) (.node (172,1109,1110) (.node (226,0,0) .leaf .leaf) (.node (253,2654,2655) .leaf .leaf)))) (.node (67,192,193) (.node (577,363,364) (.node (133,681,682) (.node (70,1381,1382) .leaf .leaf) (.node (232,2146,2147) .leaf .leaf)) (.node (163,1019,1020) (.node (142,1763,1764) .leaf .leaf) (.node (295,2557,2558) .leaf .leaf))) (.node (97,515,516) (.node (157,830,831) (.node (211,1570,1572) .leaf .leaf) (.node (265,2359,2360) .leaf .leaf)) (.node (250,1188,1189) (.node (223,1946,1950) .leaf .leaf) .leaf))))

private def witTree_s7 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (52,92,93) (.node (10,159,160) (.node (82,0,0) (.node (22,638,639) (.node (163,1341,1342) .leaf .leaf) (.node (265,2096,2097) .leaf .leaf)) (.node (82,969,971) (.node (223,1714,1716) .leaf .leaf) (.node (445,2509,2511) .leaf .leaf))) (.node (310,471,473) (.node (136,793,794) (.node (208,1524,1525) .leaf .leaf) (.node (277,2299,2300) .leaf .leaf)) (.node (127,1143,1144) (.node (232,1904,1905) .leaf .leaf) (.node (310,2703,2705) .leaf .leaf)))) (.node (70,0,0) (.node (25,401,402) (.node (184,719,720) (.node (205,1422,1423) .leaf .leaf) (.node (232,2198,2200) .leaf .leaf)) (.node (163,1064,1065) (.node (220,1807,1808) .leaf .leaf) (.node (187,2605,2607) .leaf .leaf))) (.node (127,552,553) (.node (100,874,876) (.node (220,1619,1620) .leaf .leaf) (.node (817,2404,2405) .leaf .leaf)) (.node (595,1239,1241) (.node (292,2000,2002) .leaf .leaf) .leaf))))

private def witTree_s8 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (16,34,35) (.node (37,104,105) (.node (73,0,0) (.node (145,571,572) (.node (163,1258,1259) .leaf .leaf) (.node (76,2020,2021) .leaf .leaf)) (.node (427,892,894) (.node (211,0,0) .leaf .leaf) (.node (271,2420,2421) .leaf .leaf))) (.node (58,419,421) (.node (133,735,736) (.node (130,1436,1437) .leaf .leaf) (.node (250,2214,2215) .leaf .leaf)) (.node (190,1080,1081) (.node (256,1829,1830) .leaf .leaf) (.node (145,2620,2622) .leaf .leaf)))) (.node (58,168,169) (.node (85,0,0) (.node (133,653,654) (.node (175,1356,1357) .leaf .leaf) (.node (247,2113,2115) .leaf .leaf)) (.node (175,990,991) (.node (175,1735,1736) .leaf .leaf) (.node (262,2525,2526) .leaf .leaf))) (.node (151,490,491) (.node (145,0,0) (.node (226,1543,1544) .leaf .leaf) (.node (262,2320,2321) .leaf .leaf)) (.node (175,1158,1159) (.node (178,1920,1921) .leaf .leaf) (.node (10,2715,2717) .leaf .leaf)))))

private def witTree_s9 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (7,69,71) (.node (460,138,140) (.node (73,298,299) (.node (100,610,611) (.node (193,1306,1308) .leaf .leaf) (.node (268,2063,2065) .leaf .leaf)) (.node (205,933,937) (.node (217,1684,1686) .leaf .leaf) (.node (265,2470,2471) .leaf .leaf))) (.node (100,0,0) (.node (175,771,772) (.node (289,1490,1494) .leaf .leaf) (.node (256,2263,2264) .leaf .leaf)) (.node (175,1123,1124) (.node (43,1876,1878) .leaf .leaf) (.node (283,2671,2673) .leaf .leaf)))) (.node (31,210,211) (.node (97,380,381) (.node (133,0,0) (.node (193,0,0) .leaf .leaf) (.node (238,2162,2163) .leaf .leaf)) (.node (10,1037,1039) (.node (226,1778,1779) .leaf .leaf) (.node (253,2576,2577) .leaf .leaf))) (.node (97,530,531) (.node (121,847,850) (.node (163,1589,1591) .leaf .leaf) (.node (235,2371,2372) .leaf .leaf)) (.node (178,1207,1208) (.node (232,1966,1967) .leaf .leaf) .leaf))))

private def witTree_s10 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (445,48,50) (.node (52,0,0) (.node (58,277,278) (.node (133,593,594) (.node (250,1283,1284) .leaf .leaf) (.node (208,2038,2041) .leaf .leaf)) (.node (145,913,914) (.node (214,1656,1657) .leaf .leaf) (.node (262,2444,2445) .leaf .leaf))) (.node (175,429,432) (.node (133,755,756) (.node (97,1461,1463) .leaf .leaf) (.node (265,2239,2240) .leaf .leaf)) (.node (175,1104,1105) (.node (22,1855,1857) .leaf .leaf) (.node (298,2644,2647) .leaf .leaf)))) (.node (427,187,189) (.node (22,356,357) (.node (97,675,676) (.node (205,1375,1376) .leaf .leaf) (.node (265,2140,2141) .leaf .leaf)) (.node (175,1011,1014) (.node (82,1757,1759) .leaf .leaf) (.node (280,2552,2553) .leaf .leaf))) (.node (70,510,511) (.node (73,825,826) (.node (97,1564,1566) .leaf .leaf) (.node (811,2350,2352) .leaf .leaf)) (.node (157,1178,1180) (.node (247,1941,1943) .leaf .leaf) .leaf))))

private def witTree_s11 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (43,0,0) (.node (58,0,0) (.node (130,318,320) (.node (100,633,634) (.node (517,1334,1335) .leaf .leaf) (.node (241,2091,2092) .leaf .leaf)) (.node (97,962,965) (.node (217,0,0) .leaf .leaf) (.node (262,2504,2505) .leaf .leaf))) (.node (97,465,467) (.node (220,791,792) (.node (226,1519,1521) .leaf .leaf) (.node (292,2287,2291) .leaf .leaf)) (.node (175,0,0) (.node (205,1898,1900) .leaf .leaf) (.node (316,2698,2700) .leaf .leaf)))) (.node (79,230,231) (.node (277,395,396) (.node (136,714,715) (.node (190,1416,1417) .leaf .leaf) (.node (442,2191,2193) .leaf .leaf)) (.node (292,1056,1057) (.node (25,1804,1806) .leaf .leaf) (.node (256,2597,2598) .leaf .leaf))) (.node (73,546,548) (.node (91,869,871) (.node (238,1612,1614) .leaf .leaf) (.node (265,2396,2397) .leaf .leaf)) (.node (175,1233,1234) (.node (280,1992,1994) .leaf .leaf) .leaf))))

private def witTree_s12 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (82,42,44) (.node (55,112,113) (.node (103,263,264) (.node (25,581,582) (.node (100,1271,1272) .leaf .leaf) (.node (238,0,0) .leaf .leaf)) (.node (217,904,905) (.node (202,1643,1646) .leaf .leaf) (.node (205,2433,2435) .leaf .leaf))) (.node (97,0,0) (.node (151,744,745) (.node (178,1449,1450) .leaf .leaf) (.node (280,2224,2226) .leaf .leaf)) (.node (55,1096,1098) (.node (370,1841,1843) .leaf .leaf) (.node (271,2630,2632) .leaf .leaf)))) (.node (133,176,178) (.node (103,345,347) (.node (136,664,665) (.node (220,1369,1370) .leaf .leaf) (.node (307,2128,2129) .leaf .leaf)) (.node (70,999,1000) (.node (220,0,0) .leaf .leaf) (.node (256,2541,2542) .leaf .leaf))) (.node (127,501,502) (.node (88,816,818) (.node (232,1549,1550) .leaf .leaf) (.node (355,2333,2336) .leaf .leaf)) (.node (55,1169,1170) (.node (175,1929,1932) .leaf .leaf) (.node (280,2730,2731) .leaf .leaf)))))

private def witTree_s13 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (97,81,82) (.node (193,146,148) (.node (82,0,0) (.node (103,624,625) (.node (250,1319,1320) .leaf .leaf) (.node (427,2079,2081) .leaf .leaf)) (.node (70,948,951) (.node (805,1702,1705) .leaf .leaf) (.node (187,2484,2485) .leaf .leaf))) (.node (121,454,455) (.node (133,782,783) (.node (238,1505,1507) .leaf .leaf) (.node (265,2274,2275) .leaf .leaf)) (.node (142,1131,1132) (.node (226,1889,1890) .leaf .leaf) (.node (286,2684,2685) .leaf .leaf)))) (.node (16,219,220) (.node (97,385,386) (.node (40,703,705) (.node (79,1403,1404) .leaf .leaf) (.node (229,2175,2177) .leaf .leaf)) (.node (145,1044,1045) (.node (229,1789,1790) .leaf .leaf) (.node (232,2589,2590) .leaf .leaf))) (.node (82,537,540) (.node (130,858,859) (.node (142,1600,1601) .leaf .leaf) (.node (406,2382,2383) .leaf .leaf)) (.node (172,1221,1222) (.node (175,1977,1978) .leaf .leaf) .leaf))))

private def witTree_s14 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (1687,61,63) (.node (97,128,130) (.node (358,287,289) (.node (79,602,605) (.node (190,1294,1295) .leaf .leaf) (.node (247,2051,2052) .leaf .leaf)) (.node (37,922,924) (.node (250,1671,1672) .leaf .leaf) (.node (175,2455,2458) .leaf .leaf))) (.node (100,0,0) (.node (142,762,763) (.node (22,1475,1477) .leaf .leaf) (.node (307,2250,2251) .leaf .leaf)) (.node (127,1114,1115) (.node (130,1861,1862) .leaf .leaf) (.node (292,2661,2662) .leaf .leaf)))) (.node (55,200,201) (.node (91,371,372) (.node (100,685,686) (.node (172,1385,1386) .leaf .leaf) (.node (142,2152,2153) .leaf .leaf)) (.node (148,1025,1027) (.node (232,1770,1771) .leaf .leaf) (.node (292,2563,2564) .leaf .leaf))) (.node (88,519,521) (.node (67,837,838) (.node (415,1575,1577) .leaf .leaf) (.node (31,2363,2364) .leaf .leaf)) (.node (10,1194,1196) (.node (232,1954,1955) .leaf .leaf) .leaf))))

private def witTree_s15 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (43,0,0) (.node (91,163,164) (.node (79,328,329) (.node (52,643,645) (.node (475,1345,1347) .leaf .leaf) (.node (268,2101,2102) .leaf .leaf)) (.node (280,976,977) (.node (175,1721,1722) .leaf .leaf) (.node (256,2515,2516) .leaf .leaf))) (.node (247,476,478) (.node (190,797,799) (.node (232,1529,1532) .leaf .leaf) (.node (37,2307,2310) .leaf .leaf)) (.node (112,1148,1149) (.node (172,1908,1909) .leaf .leaf) (.node (262,2707,2709) .leaf .leaf)))) (.node (88,237,238) (.node (427,406,408) (.node (112,724,725) (.node (265,1426,1427) .leaf .leaf) (.node (52,2204,2206) .leaf .leaf)) (.node (172,1068,1069) (.node (220,1815,1816) .leaf .leaf) (.node (130,2610,2611) .leaf .leaf))) (.node (175,559,561) (.node (187,880,881) (.node (241,1625,1626) .leaf .leaf) (.node (595,2409,2411) .leaf .leaf)) (.node (40,1246,1248) (.node (253,2005,2006) .leaf .leaf) .leaf))))

private def witTree_s16 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (28,0,0) (.node (46,0,0) (.node (82,248,249) (.node (370,568,570) (.node (145,1254,1256) .leaf .leaf) (.node (610,2017,2018) .leaf .leaf)) (.node (157,890,891) (.node (133,1633,1634) .leaf .leaf) (.node (271,2418,2419) .leaf .leaf))) (.node (355,416,418) (.node (130,732,734) (.node (130,1432,1433) .leaf .leaf) (.node (190,2212,2213) .leaf .leaf)) (.node (175,1077,1078) (.node (217,1823,1827) .leaf .leaf) (.node (160,2618,2619) .leaf .leaf)))) (.node (58,0,0) (.node (91,338,339) (.node (292,650,652) (.node (187,1354,1355) .leaf .leaf) (.node (70,2110,2112) .leaf .leaf)) (.node (667,986,988) (.node (196,1730,1733) .leaf .leaf) (.node (283,2523,2524) .leaf .leaf))) (.node (70,486,487) (.node (166,808,809) (.node (205,0,0) .leaf .leaf) (.node (175,2317,2319) .leaf .leaf)) (.node (178,1156,1157) (.node (208,1918,1919) .leaf .leaf) (.node (262,2713,2714) .leaf .leaf)))))

private def witTree_s17 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (43,67,68) (.node (637,135,137) (.node (82,296,297) (.node (163,608,609) (.node (178,1304,1305) .leaf .leaf) (.node (247,2060,2061) .leaf .leaf)) (.node (160,931,932) (.node (136,1682,1683) .leaf .leaf) (.node (235,2467,2469) .leaf .leaf))) (.node (46,446,447) (.node (97,767,769) (.node (202,1485,1486) .leaf .leaf) (.node (280,2261,2262) .leaf .leaf)) (.node (292,1121,1122) (.node (175,1873,1875) .leaf .leaf) (.node (277,0,0) .leaf .leaf)))) (.node (52,207,208) (.node (85,378,379) (.node (157,694,695) (.node (247,1392,1393) .leaf .leaf) (.node (175,2160,2161) .leaf .leaf)) (.node (166,1035,1036) (.node (223,1776,1777) .leaf .leaf) (.node (268,2573,2574) .leaf .leaf))) (.node (265,526,529) (.node (109,845,846) (.node (157,1587,1588) .leaf .leaf) (.node (238,2369,2370) .leaf .leaf)) (.node (142,1204,1205) (.node (256,1964,1965) .leaf .leaf) .leaf))))

private def witTree_s18 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (34,0,0) (.node (10,118,120) (.node (37,275,276) (.node (139,591,592) (.node (175,1278,1279) .leaf .leaf) (.node (232,2035,2037) .leaf .leaf)) (.node (25,910,912) (.node (205,1653,1654) .leaf .leaf) (.node (100,2441,2443) .leaf .leaf))) (.node (91,427,428) (.node (967,751,754) (.node (256,1457,1459) .leaf .leaf) (.node (256,2237,2238) .leaf .leaf)) (.node (145,1102,1103) (.node (223,1851,1852) .leaf .leaf) (.node (325,2640,2641) .leaf .leaf)))) (.node (22,184,185) (.node (76,353,355) (.node (205,673,674) (.node (175,1373,1374) .leaf .leaf) (.node (289,2136,2138) .leaf .leaf)) (.node (85,1009,1010) (.node (172,1751,1754) .leaf .leaf) (.node (235,2550,2551) .leaf .leaf))) (.node (94,508,509) (.node (136,822,824) (.node (115,1560,1562) .leaf .leaf) (.node (274,2346,2348) .leaf .leaf)) (.node (178,0,0) (.node (262,1938,1939) .leaf .leaf) .leaf))))

private def witTree_s19 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (31,88,89) (.node (67,154,155) (.node (235,313,317) (.node (133,631,632) (.node (169,1331,1332) .leaf .leaf) (.node (265,2088,2090) .leaf .leaf)) (.node (139,959,961) (.node (376,1708,1709) .leaf .leaf) (.node (391,2499,2502) .leaf .leaf))) (.node (112,463,464) (.node (169,787,789) (.node (178,1515,1517) .leaf .leaf) (.node (241,2283,2285) .leaf .leaf)) (.node (181,1141,1142) (.node (232,1896,1897) .leaf .leaf) (.node (7,2694,2695) .leaf .leaf)))) (.node (217,227,228) (.node (61,391,392) (.node (22,712,713) (.node (199,1414,1415) .leaf .leaf) (.node (505,2188,2190) .leaf .leaf)) (.node (277,1052,1054) (.node (202,1801,1803) .leaf .leaf) (.node (274,2595,2596) .leaf .leaf))) (.node (115,0,0) (.node (148,867,868) (.node (142,1608,1610) .leaf .leaf) (.node (505,2394,2395) .leaf .leaf)) (.node (145,1230,1232) (.node (265,1987,1989) .leaf .leaf) .leaf))))

private def witTree_s20 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (31,0,0) (.node (55,110,111) (.node (82,259,260) (.node (106,579,580) (.node (142,1268,1269) .leaf .leaf) (.node (232,2027,2028) .leaf .leaf)) (.node (133,901,902) (.node (193,1641,1642) .leaf .leaf) (.node (241,2429,2431) .leaf .leaf))) (.node (91,422,423) (.node (112,741,743) (.node (136,1444,1447) .leaf .leaf) (.node (211,2221,2222) .leaf .leaf)) (.node (355,1090,1094) (.node (232,1837,1838) .leaf .leaf) (.node (226,2628,2629) .leaf .leaf)))) (.node (64,0,0) (.node (58,343,344) (.node (97,661,663) (.node (223,1366,1367) .leaf .leaf) (.node (142,2124,2126) .leaf .leaf)) (.node (163,997,998) (.node (202,1742,1745) .leaf .leaf) (.node (199,2538,2539) .leaf .leaf))) (.node (70,498,499) (.node (145,0,0) (.node (37,1545,1547) .leaf .leaf) (.node (265,2328,2330) .leaf .leaf)) (.node (178,1167,1168) (.node (226,1927,1928) .leaf .leaf) (.node (292,2725,2729) .leaf .leaf)))))

private def witTree_s21 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (31,78,79) (.node (55,0,0) (.node (160,309,311) (.node (730,619,622) (.node (139,1315,1316) .leaf .leaf) (.node (2017,2075,2077) .leaf .leaf)) (.node (634,943,947) (.node (37,1697,1699) .leaf .leaf) (.node (292,2481,2482) .leaf .leaf))) (.node (100,452,453) (.node (88,779,781) (.node (235,1500,1503) .leaf .leaf) (.node (253,2271,2272) .leaf .leaf)) (.node (37,1129,1130) (.node (127,1887,1888) .leaf .leaf) (.node (262,2681,2683) .leaf .leaf)))) (.node (70,217,218) (.node (31,383,384) (.node (565,700,702) (.node (181,1401,1402) .leaf .leaf) (.node (133,2172,2173) .leaf .leaf)) (.node (142,1042,1043) (.node (100,1786,1788) .leaf .leaf) (.node (277,2587,2588) .leaf .leaf))) (.node (91,535,536) (.node (148,0,0) (.node (211,1597,1598) .leaf .leaf) (.node (244,2379,2380) .leaf .leaf)) (.node (31,1218,1219) (.node (175,1974,1975) .leaf .leaf) .leaf))))

private def witTree_s22 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (34,0,0) (.node (52,0,0) (.node (70,283,284) (.node (49,600,601) (.node (187,1291,1292) .leaf .leaf) (.node (253,2049,2050) .leaf .leaf)) (.node (37,918,920) (.node (727,1665,1669) .leaf .leaf) (.node (259,2452,2453) .leaf .leaf))) (.node (52,435,437) (.node (139,0,0) (.node (310,1472,1474) .leaf .leaf) (.node (250,2248,2249) .leaf .leaf)) (.node (136,1111,1113) (.node (226,0,0) .leaf .leaf) (.node (211,2657,2659) .leaf .leaf)))) (.node (487,196,198) (.node (247,365,370) (.node (76,683,684) (.node (196,1383,1384) .leaf .leaf) (.node (163,2149,2151) .leaf .leaf)) (.node (145,1021,1024) (.node (265,1766,1767) .leaf .leaf) (.node (265,2559,2561) .leaf .leaf))) (.node (112,517,518) (.node (52,833,835) (.node (97,1573,1574) .leaf .leaf) (.node (316,2361,2362) .leaf .leaf)) (.node (181,1190,1192) (.node (316,1951,1953) .leaf .leaf) .leaf))))

private def witTree_s23 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (58,94,95) (.node (61,0,0) (.node (10,324,326) (.node (97,641,642) (.node (193,1343,1344) .leaf .leaf) (.node (157,2098,2100) .leaf .leaf)) (.node (202,972,973) (.node (223,1719,1720) .leaf .leaf) (.node (265,2513,2514) .leaf .leaf))) (.node (28,474,475) (.node (202,795,796) (.node (202,1526,1527) .leaf .leaf) (.node (286,2302,2304) .leaf .leaf)) (.node (166,1146,1147) (.node (154,1906,1907) .leaf .leaf) (.node (280,0,0) .leaf .leaf)))) (.node (70,0,0) (.node (40,403,404) (.node (91,721,722) (.node (193,1424,1425) .leaf .leaf) (.node (238,2201,2202) .leaf .leaf)) (.node (163,1066,1067) (.node (505,1811,1814) .leaf .leaf) (.node (280,2608,2609) .leaf .leaf))) (.node (82,555,557) (.node (154,878,879) (.node (202,1622,1624) .leaf .leaf) (.node (265,2406,2407) .leaf .leaf)) (.node (142,1242,1244) (.node (130,2003,2004) .leaf .leaf) .leaf))))

private def witTree_s24 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (28,0,0) (.node (55,106,107) (.node (430,252,253) (.node (109,573,574) (.node (190,1261,1262) .leaf .leaf) (.node (280,2022,2023) .leaf .leaf)) (.node (307,895,896) (.node (208,1635,1636) .leaf .leaf) (.node (271,2423,2424) .leaf .leaf))) (.node (97,0,0) (.node (151,737,738) (.node (202,1438,1439) .leaf .leaf) (.node (253,2216,2217) .leaf .leaf)) (.node (502,1083,1085) (.node (226,1831,1832) .leaf .leaf) (.node (289,2623,2624) .leaf .leaf)))) (.node (37,170,172) (.node (115,341,342) (.node (127,655,656) (.node (667,1359,1361) .leaf .leaf) (.node (103,2118,2119) .leaf .leaf)) (.node (178,993,995) (.node (190,1737,1738) .leaf .leaf) (.node (70,2529,2531) .leaf .leaf))) (.node (1,492,494) (.node (121,812,813) (.node (205,0,0) .leaf .leaf) (.node (253,2322,2324) .leaf .leaf)) (.node (55,1161,1163) (.node (49,1922,1923) .leaf .leaf) (.node (316,2718,2720) .leaf .leaf)))))

private def witTree_s25 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (58,72,73) (.node (25,141,142) (.node (175,300,301) (.node (97,612,614) (.node (190,1309,1310) .leaf .leaf) (.node (310,2066,2068) .leaf .leaf)) (.node (208,938,939) (.node (727,1690,1692) .leaf .leaf) (.node (352,2472,2476) .leaf .leaf))) (.node (73,448,449) (.node (142,773,774) (.node (187,1495,1496) .leaf .leaf) (.node (292,2265,2267) .leaf .leaf)) (.node (175,1125,1126) (.node (157,1880,1882) .leaf .leaf) (.node (313,2675,2677) .leaf .leaf)))) (.node (76,212,214) (.node (91,0,0) (.node (100,697,698) (.node (706,1395,1397) .leaf .leaf) (.node (226,2165,2166) .leaf .leaf)) (.node (85,1040,1041) (.node (232,1780,1781) .leaf .leaf) (.node (1315,2580,2583) .leaf .leaf))) (.node (112,0,0) (.node (187,851,853) (.node (190,1592,1594) .leaf .leaf) (.node (235,2374,2375) .leaf .leaf)) (.node (55,1211,1212) (.node (253,1969,1971) .leaf .leaf) .leaf))))

private def witTree_s26 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (292,52,54) (.node (106,122,124) (.node (157,280,281) (.node (175,595,596) (.node (160,1285,1286) .leaf .leaf) (.node (250,2043,2044) .leaf .leaf)) (.node (73,915,917) (.node (145,1658,1660) .leaf .leaf) (.node (253,2446,2448) .leaf .leaf))) (.node (112,433,434) (.node (139,0,0) (.node (118,1466,1468) .leaf .leaf) (.node (583,2241,2244) .leaf .leaf)) (.node (160,1106,1108) (.node (262,1859,1860) .leaf .leaf) (.node (55,2650,2652) .leaf .leaf)))) (.node (13,190,191) (.node (55,358,360) (.node (280,678,680) (.node (253,1378,1380) .leaf .leaf) (.node (232,2143,2145) .leaf .leaf)) (.node (1375,1016,1018) (.node (232,1760,1762) .leaf .leaf) (.node (262,2554,2555) .leaf .leaf))) (.node (100,512,514) (.node (142,828,829) (.node (25,1568,1569) .leaf .leaf) (.node (310,2355,2357) .leaf .leaf)) (.node (163,1183,1184) (.node (223,1944,1945) .leaf .leaf) .leaf))))

private def witTree_s27 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (37,90,91) (.node (127,157,158) (.node (73,322,323) (.node (133,636,637) (.node (208,1337,1338) .leaf .leaf) (.node (247,2094,2095) .leaf .leaf)) (.node (160,966,967) (.node (223,1711,1713) .leaf .leaf) (.node (265,2506,2507) .leaf .leaf))) (.node (85,468,469) (.node (142,0,0) (.node (181,1522,1523) .leaf .leaf) (.node (247,2294,2296) .leaf .leaf)) (.node (175,0,0) (.node (247,1901,1903) .leaf .leaf) (.node (217,2701,2702) .leaf .leaf)))) (.node (226,233,236) (.node (73,398,400) (.node (130,717,718) (.node (169,1419,1421) .leaf .leaf) (.node (262,2194,2195) .leaf .leaf)) (.node (85,1058,1061) (.node (223,0,0) .leaf .leaf) (.node (322,2599,2602) .leaf .leaf))) (.node (121,549,550) (.node (148,872,873) (.node (163,1617,1618) .leaf .leaf) (.node (175,2399,2401) .leaf .leaf)) (.node (223,1236,1237) (.node (133,1996,1999) .leaf .leaf) .leaf))))

private def witTree_s28 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (64,45,46) (.node (52,114,115) (.node (226,265,268) (.node (427,584,585) (.node (175,1273,1274) .leaf .leaf) (.node (121,2030,2032) .leaf .leaf)) (.node (100,906,907) (.node (238,1647,1648) .leaf .leaf) (.node (340,2436,2438) .leaf .leaf))) (.node (97,0,0) (.node (91,746,747) (.node (193,1451,1453) .leaf .leaf) (.node (265,2227,2229) .leaf .leaf)) (.node (169,0,0) (.node (187,1845,1847) .leaf .leaf) (.node (7,2634,2635) .leaf .leaf)))) (.node (130,179,181) (.node (160,349,350) (.node (472,666,669) (.node (196,1371,1372) .leaf .leaf) (.node (85,2131,2132) .leaf .leaf)) (.node (175,1003,1005) (.node (127,1748,1750) .leaf .leaf) (.node (190,2543,2545) .leaf .leaf))) (.node (7,503,504) (.node (163,819,821) (.node (193,1551,1553) .leaf .leaf) (.node (310,2338,2340) .leaf .leaf)) (.node (154,1171,1172) (.node (160,1933,1934) .leaf .leaf) (.node (271,2732,2733) .leaf .leaf)))))

private def witTree_s29 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (70,83,84) (.node (37,149,150) (.node (82,0,0) (.node (79,626,627) (.node (142,1321,1322) .leaf .leaf) (.node (163,2083,2084) .leaf .leaf)) (.node (160,952,953) (.node (217,0,0) .leaf .leaf) (.node (67,2488,2491) .leaf .leaf))) (.node (76,458,460) (.node (133,784,785) (.node (208,1508,1510) .leaf .leaf) (.node (280,2277,2278) .leaf .leaf)) (.node (115,1134,1135) (.node (235,1891,1892) .leaf .leaf) (.node (391,2688,2689) .leaf .leaf)))) (.node (58,221,222) (.node (88,387,388) (.node (133,0,0) (.node (445,1406,1408) .leaf .leaf) (.node (253,2178,2180) .leaf .leaf)) (.node (160,1047,1049) (.node (247,1792,1795) .leaf .leaf) (.node (286,2591,2592) .leaf .leaf))) (.node (112,541,542) (.node (100,860,863) (.node (226,1603,1604) .leaf .leaf) (.node (700,2385,2388) .leaf .leaf)) (.node (139,1223,1226) (.node (130,1981,1983) .leaf .leaf) .leaf))))

private def witTree_s30 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (13,65,66) (.node (250,131,132) (.node (142,291,292) (.node (247,606,607) (.node (154,1296,1299) .leaf .leaf) (.node (175,2054,2056) .leaf .leaf)) (.node (13,925,927) (.node (112,1676,1677) .leaf .leaf) (.node (55,2460,2462) .leaf .leaf))) (.node (118,438,440) (.node (145,764,766) (.node (505,1479,1481) .leaf .leaf) (.node (232,2252,2255) .leaf .leaf)) (.node (250,1117,1118) (.node (181,1864,1865) .leaf .leaf) (.node (40,2663,2666) .leaf .leaf)))) (.node (55,203,204) (.node (67,374,375) (.node (142,687,690) (.node (190,1387,1388) .leaf .leaf) (.node (223,2155,2156) .leaf .leaf)) (.node (76,1029,1032) (.node (217,1772,1773) .leaf .leaf) (.node (196,2565,2568) .leaf .leaf))) (.node (109,0,0) (.node (160,839,840) (.node (175,1578,1580) .leaf .leaf) (.node (262,2365,2366) .leaf .leaf)) (.node (7,1197,1198) (.node (37,1957,1959) .leaf .leaf) .leaf))))

private def witTree_s31 : BinTree (ℕ × ℕ × ℕ) :=
  (.node (52,96,97) (.node (97,165,167) (.node (148,331,332) (.node (127,0,0) (.node (202,1349,1350) .leaf .leaf) (.node (211,2104,2105) .leaf .leaf)) (.node (151,980,981) (.node (37,1724,1726) .leaf .leaf) (.node (280,2518,2520) .leaf .leaf))) (.node (70,480,481) (.node (142,800,801) (.node (1165,1534,1537) .leaf .leaf) (.node (445,2311,2313) .leaf .leaf)) (.node (145,1151,1152) (.node (190,1910,1912) .leaf .leaf) (.node (280,0,0) .leaf .leaf)))) (.node (112,239,241) (.node (112,409,410) (.node (145,727,728) (.node (160,1428,1429) .leaf .leaf) (.node (235,2207,2209) .leaf .leaf)) (.node (163,1071,1072) (.node (457,1817,1819) .leaf .leaf) (.node (277,2612,2613) .leaf .leaf))) (.node (115,562,563) (.node (145,882,884) (.node (208,1628,1629) .leaf .leaf) (.node (310,2413,2415) .leaf .leaf)) (.node (184,1249,1250) (.node (97,2009,2012) .leaf .leaf) .leaf))))

private def witTree : BinTree (ℕ × ℕ × ℕ) :=
(.node (2,0,0)
  (.node (2,0,0)
    (.node (4,0,0)
      (.node (133,3,6)
        (.node (16,0,0)
          witTree_s0
          witTree_s1)
        (.node (7,16,17)
          witTree_s2
          witTree_s3))
      (.node (7,0,0)
        (.node (10,0,0)
          witTree_s4
          witTree_s5)
        (.node (28,0,0)
          witTree_s6
          witTree_s7)))
    (.node (7,0,0)
      (.node (10,0,0)
        (.node (10,0,0)
          witTree_s8
          witTree_s9)
        (.node (100,20,22)
          witTree_s10
          witTree_s11))
      (.node (16,0,0)
        (.node (25,0,0)
          witTree_s12
          witTree_s13)
        (.node (940,26,29)
          witTree_s14
          witTree_s15))))
  (.node (4,0,0)
    (.node (412,0,2)
      (.node (10,0,0)
        (.node (7,0,0)
          witTree_s16
          witTree_s17)
        (.node (7,18,19)
          witTree_s18
          witTree_s19))
      (.node (25,10,11)
        (.node (7,12,13)
          witTree_s20
          witTree_s21)
        (.node (25,0,0)
          witTree_s22
          witTree_s23)))
    (.node (7,0,0)
      (.node (316,8,9)
        (.node (16,0,0)
          witTree_s24
          witTree_s25)
        (.node (55,23,25)
          witTree_s26
          witTree_s27))
      (.node (10,0,0)
        (.node (7,14,15)
          witTree_s28
          witTree_s29)
        (.node (37,30,31)
          witTree_s30
          witTree_s31)))))

private def certTree_s0 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1394453,2,[(2,2,0),(89,1,0),(3917,1,0)]) (.node (5448323,2,[(2,1,0),(11,1,0),(247651,1,254)]) (.node (49547593,5,[(2,3,0),(3,3,0),(19,1,0),(12073,1,0)]) (.node (1903859,2,[(2,1,0),(11,1,0),(86539,1,1022)]) (.node (25590113,3,[(2,5,0),(19,1,0),(42089,1,0)]) .leaf .leaf) .leaf) (.node (146381,2,[(2,2,0),(5,1,0),(13,1,0),(563,1,0)]) (.node (5983181,2,[(2,2,0),(5,1,0),(7,1,0),(42737,1,0)]) .leaf .leaf) .leaf)) (.node (105843041,3,[(2,5,0),(5,1,0),(29,1,0),(22811,1,0)]) (.node (9872341,2,[(2,2,0),(3,1,0),(5,1,0),(37,1,0),(4447,1,0)]) (.node (11014807,3,[(2,1,0),(3,1,0),(11,1,0),(157,1,0),(1063,1,0)]) .leaf .leaf) .leaf) (.node (797273,3,[(2,3,0),(7,1,0),(23,1,0),(619,1,0)]) .leaf .leaf))) (.node (55145507,2,[(2,1,0),(13,1,0),(2120981,1,382)]) (.node (239847193,5,[(2,3,0),(3,2,0),(13,1,0),(151,1,0),(1697,1,0)]) (.node (101083061,3,[(2,2,0),(5,1,0),(13,1,0),(388781,1,1150)]) (.node (75864329,3,[(2,3,0),(9483041,1,2174)]) .leaf .leaf) .leaf) (.node (5042171,6,[(2,1,0),(5,1,0),(7,1,0),(72031,1,0)]) (.node (98030407,5,[(2,1,0),(3,1,0),(16338401,1,2686)]) .leaf .leaf) .leaf)) (.node (5096532407,7,[(2,1,0),(7,1,0),(281,1,0),(587,1,0),(2207,1,0)]) (.node (90833,3,[(2,4,0),(7,1,0),(811,1,0)]) (.node (135862579,10,[(2,1,0),(3,2,0),(19,1,0),(397259,1,2430)]) .leaf .leaf) .leaf) (.node (96491539,2,[(2,1,0),(3,2,0),(11,1,0),(13,1,0),(19,1,0),(1973,1,0)]) .leaf .leaf))))

private def certTree_s1 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (15382099,2,[(2,1,0),(3,2,0),(101,1,0),(8461,1,0)]) (.node (81203,2,[(2,1,0),(11,1,0),(3691,1,0)]) (.node (1022429,2,[(2,2,0),(11,1,0),(19,1,0),(1223,1,0)]) (.node (148439,7,[(2,1,0),(74219,1,0)]) (.node (549509,2,[(2,2,0),(17,1,0),(8081,1,0)]) .leaf .leaf) .leaf) (.node (216973,6,[(2,2,0),(3,3,0),(7,2,0),(41,1,0)]) (.node (65934689,3,[(2,5,0),(251,1,0),(8209,1,0)]) .leaf .leaf) .leaf)) (.node (9973123,2,[(2,1,0),(3,1,0),(23,1,0),(72269,1,0)]) (.node (4700417,3,[(2,8,0),(7,1,0),(43,1,0),(61,1,0)]) (.node (7930121,3,[(2,3,0),(5,1,0),(11,1,0),(67,1,0),(269,1,0)]) .leaf .leaf) .leaf) (.node (2548735247,5,[(2,1,0),(31,1,0),(41108633,1,1854)]) .leaf .leaf))) (.node (63600673,5,[(2,5,0),(3,1,0),(17,1,0),(38971,1,0)]) (.node (262083761,3,[(2,4,0),(5,1,0),(587,1,0),(5581,1,0)]) (.node (528709,2,[(2,2,0),(3,1,0),(44059,1,0)]) (.node (43904141,2,[(2,2,0),(5,1,0),(7,1,0),(53,1,0),(61,1,0),(97,1,0)]) .leaf .leaf) .leaf) (.node (11323451,2,[(2,1,0),(5,2,0),(53,1,0),(4273,1,0)]) .leaf .leaf)) (.node (32604239,13,[(2,1,0),(103,1,0),(163,1,0),(971,1,0)]) (.node (189640603,2,[(2,1,0),(3,6,0),(130069,1,1470)]) (.node (2582164367,5,[(2,1,0),(1291082183,1,2494)]) .leaf .leaf) .leaf) (.node (1477403101,2,[(2,2,0),(3,2,0),(5,2,0),(1641559,1,1982)]) .leaf .leaf))))

private def certTree_s2 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (11296331,7,[(2,1,0),(5,1,0),(17,1,0),(66449,1,0)]) (.node (14956556567,5,[(2,1,0),(7,1,0),(1068325469,1,286)]) (.node (214481,3,[(2,4,0),(5,1,0),(7,1,0),(383,1,0)]) (.node (90469,2,[(2,2,0),(3,2,0),(7,1,0),(359,1,0)]) (.node (15430608827,2,[(2,1,0),(7159,1,0),(1077707,1,2078)]) .leaf .leaf) .leaf) (.node (175229,2,[(2,2,0),(71,1,0),(617,1,0)]) (.node (57684311,11,[(2,1,0),(5,1,0),(751,1,0),(7681,1,0)]) .leaf .leaf) .leaf)) (.node (241833793,10,[(2,6,0),(3,1,0),(1259551,1,798)]) (.node (84221,2,[(2,2,0),(5,1,0),(4211,1,0)]) (.node (148334663,5,[(2,1,0),(7,2,0),(1513619,1,2334)]) .leaf .leaf) .leaf) (.node (8421821,2,[(2,2,0),(5,1,0),(11,1,0),(38281,1,0)]) .leaf .leaf))) (.node (20983031,11,[(2,1,0),(5,1,0),(19,1,0),(110437,1,414)]) (.node (424027,2,[(2,1,0),(3,2,0),(23557,1,0)]) (.node (27857447,5,[(2,1,0),(13928723,1,1182)]) (.node (50013419,2,[(2,1,0),(7,2,0),(13,1,0),(37,1,0),(1061,1,0)]) .leaf .leaf) .leaf) (.node (74580733,2,[(2,2,0),(3,2,0),(2071687,1,1694)]) (.node (73283213,2,[(2,2,0),(113,1,0),(197,1,0),(823,1,0)]) .leaf .leaf) .leaf)) (.node (553096339,10,[(2,1,0),(3,1,0),(92182723,1,926)]) (.node (4558429,2,[(2,2,0),(3,2,0),(7,1,0),(18089,1,0)]) (.node (172373,2,[(2,2,0),(43093,1,0)]) .leaf .leaf) .leaf) (.node (2066157341,2,[(2,2,0),(5,1,0),(13,1,0),(103,1,0),(77153,1,0)]) .leaf .leaf))))

private def certTree_s3 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1297397,2,[(2,2,0),(19,1,0),(43,1,0),(397,1,0)]) (.node (16752707,2,[(2,1,0),(457,1,0),(18329,1,0)]) (.node (2151290173,11,[(2,2,0),(3,1,0),(41,1,0),(43,1,0),(61,1,0),(1667,1,0)]) (.node (121151,7,[(2,1,0),(5,2,0),(2423,1,0)]) (.node (34164257,3,[(2,5,0),(7,1,0),(152519,1,2142)]) .leaf .leaf) .leaf) (.node (12075827,2,[(2,1,0),(7,1,0),(862559,1,1630)]) (.node (152720419,11,[(2,1,0),(3,1,0),(17,1,0),(263,1,0),(5693,1,0)]) .leaf .leaf) .leaf)) (.node (146627983,3,[(2,1,0),(3,4,0),(905111,1,862)]) (.node (30891569,3,[(2,4,0),(19,1,0),(307,1,0),(331,1,0)]) (.node (1458781811,2,[(2,1,0),(5,1,0),(19,1,0),(7677799,1,2398)]) .leaf .leaf) .leaf) (.node (1270067171,6,[(2,1,0),(5,1,0),(71,1,0),(1788827,1,1886)]) .leaf .leaf))) (.node (3805663,10,[(2,1,0),(3,1,0),(7,1,0),(19,2,0),(251,1,0)]) (.node (357737,3,[(2,3,0),(97,1,0),(461,1,0)]) (.node (164002367,5,[(2,1,0),(11,1,0),(17,1,0),(29,1,0),(15121,1,0)]) (.node (753677,2,[(2,2,0),(7,1,0),(11,1,0),(2447,1,0)]) .leaf .leaf) .leaf) (.node (1760054293,2,[(2,2,0),(3,3,0),(16296799,1,1758)]) .leaf .leaf)) (.node (22829461,2,[(2,2,0),(3,1,0),(5,1,0),(59,1,0),(6449,1,0)]) (.node (212809981,2,[(2,2,0),(3,1,0),(5,1,0),(3546833,1,1502)]) (.node (193871,13,[(2,1,0),(5,1,0),(19387,1,0)]) .leaf .leaf) .leaf) (.node (1455422809,51,[(2,3,0),(3,1,0),(7,1,0),(719,1,0),(12049,1,0)]) .leaf .leaf))))

private def certTree_s4 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1265233,5,[(2,4,0),(3,1,0),(43,1,0),(613,1,0)]) (.node (131449,14,[(2,3,0),(3,1,0),(5477,1,0)]) (.node (123113,3,[(2,3,0),(11,1,0),(1399,1,0)]) (.node (736525333,2,[(2,2,0),(3,3,0),(6819679,1,1038)]) (.node (204404477,2,[(2,2,0),(223,1,0),(229153,1,2062)]) .leaf .leaf) .leaf) (.node (24720977,3,[(2,4,0),(7,1,0),(19,1,0),(11617,1,0)]) (.node (359851,2,[(2,1,0),(3,1,0),(5,2,0),(2399,1,0)]) .leaf .leaf) .leaf)) (.node (5299339,2,[(2,1,0),(3,1,0),(11,1,0),(23,1,0),(3491,1,0)]) (.node (3775441,11,[(2,4,0),(3,1,0),(5,1,0),(15731,1,0)]) (.node (1232290993,5,[(2,4,0),(3,1,0),(59,1,0),(435131,1,2318)]) .leaf .leaf) .leaf) (.node (1605509,2,[(2,2,0),(59,1,0),(6803,1,0)]) .leaf .leaf))) (.node (157771,2,[(2,1,0),(3,2,0),(5,1,0),(1753,1,0)]) (.node (103811,2,[(2,1,0),(5,1,0),(7,1,0),(1483,1,0)]) (.node (86027,2,[(2,1,0),(43013,1,0)]) (.node (17903778467,2,[(2,1,0),(7,2,0),(5953,1,0),(30689,1,0)]) .leaf .leaf) .leaf) (.node (433056359,7,[(2,1,0),(7,1,0),(30932597,1,1678)]) (.node (322669679,13,[(2,1,0),(43,1,0),(89,1,0),(42157,1,0)]) .leaf .leaf) .leaf)) (.node (5036741,2,[(2,2,0),(5,1,0),(71,1,0),(3547,1,0)]) (.node (14349151,3,[(2,1,0),(3,5,0),(5,2,0),(1181,1,0)]) (.node (200843,2,[(2,1,0),(137,1,0),(733,1,0)]) .leaf .leaf) .leaf) (.node (16350757,2,[(2,2,0),(3,1,0),(277,1,0),(4919,1,0)]) .leaf .leaf))))

private def certTree_s5 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (2418077,2,[(2,2,0),(317,1,0),(1907,1,0)]) (.node (206447,5,[(2,1,0),(109,1,0),(947,1,0)]) (.node (25000139,2,[(2,1,0),(12500069,1,590)]) (.node (58308643,2,[(2,1,0),(3,2,0),(7,1,0),(41,1,0),(11287,1,0)]) (.node (17392171,2,[(2,1,0),(3,1,0),(5,1,0),(29,1,0),(19991,1,0)]) .leaf .leaf) .leaf) (.node (250643,2,[(2,1,0),(7,1,0),(17903,1,0)]) (.node (21824161,13,[(2,5,0),(3,1,0),(5,1,0),(19,1,0),(2393,1,0)]) .leaf .leaf) .leaf)) (.node (49084157,2,[(2,2,0),(11,1,0),(43,1,0),(25943,1,0)]) (.node (167411906267,2,[(2,1,0),(11,1,0),(29,1,0),(41,1,0),(79,1,0),(81013,1,1358)]) (.node (9337164049,7,[(2,4,0),(3,2,0),(17,1,0),(239,1,0),(15959,1,0)]) .leaf .leaf) .leaf) (.node (120779,2,[(2,1,0),(7,1,0),(8627,1,0)]) .leaf .leaf))) (.node (4060337,3,[(2,4,0),(7,2,0),(5179,1,0)]) (.node (250114409,3,[(2,3,0),(1409,1,0),(22189,1,0)]) (.node (4556767,5,[(2,1,0),(3,1,0),(397,1,0),(1913,1,0)]) (.node (107392003,2,[(2,1,0),(3,1,0),(17898667,1,2254)]) .leaf .leaf) .leaf) (.node (469627,3,[(2,1,0),(3,1,0),(29,1,0),(2699,1,0)]) .leaf .leaf)) (.node (17510569,7,[(2,3,0),(3,1,0),(729607,1,974)]) (.node (1335907,2,[(2,1,0),(3,3,0),(11,1,0),(13,1,0),(173,1,0)]) (.node (16049343043,2,[(2,1,0),(3,2,0),(891630169,1,2510)]) .leaf .leaf) .leaf) (.node (1441872919,3,[(2,1,0),(3,2,0),(17,1,0),(4712003,1,1998)]) .leaf .leaf))))

private def certTree_s6 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (253567,5,[(2,1,0),(3,2,0),(14087,1,0)]) (.node (1690727,5,[(2,1,0),(845363,1,302)]) (.node (286151231,7,[(2,1,0),(5,1,0),(28615123,1,558)]) (.node (2334947,2,[(2,1,0),(1167473,1,1070)]) (.node (6854173,2,[(2,2,0),(3,1,0),(13,1,0),(53,1,0),(829,1,0)]) .leaf .leaf) .leaf) (.node (34689703,3,[(2,1,0),(3,1,0),(269,1,0),(21493,1,0)]) (.node (1579903693,5,[(2,2,0),(3,1,0),(661,1,0),(199181,1,2606)]) .leaf .leaf) .leaf)) (.node (1014199,3,[(2,1,0),(3,1,0),(43,1,0),(3931,1,0)]) (.node (196739,2,[(2,1,0),(98369,1,1326)]) (.node (96589,6,[(2,2,0),(3,2,0),(2683,1,0)]) .leaf .leaf) .leaf) (.node (812179,3,[(2,1,0),(3,2,0),(45121,1,0)]) .leaf .leaf))) (.node (36421751,7,[(2,1,0),(5,3,0),(145687,1,430)]) (.node (7546151,7,[(2,1,0),(5,2,0),(37,1,0),(4079,1,0)]) (.node (43415081,3,[(2,3,0),(5,1,0),(71,1,0),(15287,1,0)]) (.node (1138391,7,[(2,1,0),(5,1,0),(11,1,0),(79,1,0),(131,1,0)]) .leaf .leaf) .leaf) (.node (5655107,2,[(2,1,0),(2827553,1,1710)]) (.node (14034193603,2,[(2,1,0),(3,1,0),(11,1,0),(13,1,0),(487,1,0),(33587,1,0)]) .leaf .leaf) .leaf)) (.node (142570432859,2,[(2,1,0),(7,1,0),(193,1,0),(52764779,1,942)]) (.node (238548179,6,[(2,1,0),(11,1,0),(10843099,1,1454)]) (.node (126211,2,[(2,1,0),(3,1,0),(5,1,0),(7,1,0),(601,1,0)]) .leaf .leaf) .leaf) (.node (648259,10,[(2,1,0),(3,1,0),(13,1,0),(8311,1,0)]) .leaf .leaf))))

private def certTree_s7 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (56776337,3,[(2,4,0),(67,1,0),(52963,1,0)]) (.node (9846443,2,[(2,1,0),(4923221,1,366)]) (.node (148921,13,[(2,3,0),(3,1,0),(5,1,0),(17,1,0),(73,1,0)]) (.node (290498053,5,[(2,2,0),(3,1,0),(13,1,0),(761,1,0),(2447,1,0)]) (.node (457889,3,[(2,5,0),(41,1,0),(349,1,0)]) .leaf .leaf) .leaf) (.node (132411287,5,[(2,1,0),(7,1,0),(1051,1,0),(8999,1,0)]) (.node (9784667,2,[(2,1,0),(1249,1,0),(3917,1,0)]) .leaf .leaf) .leaf)) (.node (1380781,2,[(2,2,0),(3,3,0),(5,1,0),(2557,1,0)]) (.node (4230719,11,[(2,1,0),(151,1,0),(14009,1,0)]) (.node (726356713,5,[(2,3,0),(3,1,0),(30264863,1,2414)]) .leaf .leaf) .leaf) (.node (76038649,13,[(2,3,0),(3,1,0),(7,1,0),(452611,1,1902)]) .leaf .leaf))) (.node (287681,3,[(2,6,0),(5,1,0),(29,1,0),(31,1,0)]) (.node (838964403467,2,[(2,1,0),(7,1,0),(41,1,0),(1461610459,1,750)]) (.node (2654011,3,[(2,1,0),(3,2,0),(5,1,0),(37,1,0),(797,1,0)]) (.node (399880301,2,[(2,2,0),(5,2,0),(23,1,0),(173861,1,2286)]) .leaf .leaf) .leaf) (.node (347143,3,[(2,1,0),(3,1,0),(47,1,0),(1231,1,0)]) .leaf .leaf)) (.node (14218893431,7,[(2,1,0),(5,1,0),(7,1,0),(29,1,0),(67,1,0),(104543,1,1006)]) (.node (97515851,6,[(2,1,0),(5,2,0),(1950317,1,1518)]) (.node (1304726831,7,[(2,1,0),(5,1,0),(11,1,0),(353,1,0),(33601,1,0)]) .leaf .leaf) .leaf) (.node (607421,2,[(2,2,0),(5,1,0),(11,2,0),(251,1,0)]) .leaf .leaf))))

private def certTree_s8 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (162247840637,3,[(2,2,0),(7,1,0),(53,1,0),(109331429,1,134)]) (.node (26337527,5,[(2,1,0),(13168763,1,262)]) (.node (19035857,3,[(2,4,0),(7,1,0),(349,1,0),(487,1,0)]) (.node (323507,2,[(2,1,0),(161753,1,1030)]) (.node (160757,2,[(2,2,0),(40189,1,0)]) .leaf .leaf) .leaf) (.node (83156387,2,[(2,1,0),(41578193,1,1542)]) (.node (199768973,3,[(2,2,0),(13,1,0),(17,1,0),(225983,1,2566)]) .leaf .leaf) .leaf)) (.node (9160595861,2,[(2,2,0),(5,1,0),(13,1,0),(17,1,0),(113,1,0),(18341,1,0)]) (.node (263047,3,[(2,1,0),(3,1,0),(7,1,0),(6263,1,0)]) (.node (17510170721,3,[(2,5,0),(5,1,0),(7,1,0),(127,1,0),(257,1,0),(479,1,0)]) .leaf .leaf) .leaf) (.node (234323,2,[(2,1,0),(11,1,0),(10651,1,0)]) .leaf .leaf))) (.node (24068897,3,[(2,5,0),(19,1,0),(31,1,0),(1277,1,0)]) (.node (5121289,7,[(2,3,0),(3,2,0),(71129,1,0)]) (.node (309313,5,[(2,6,0),(3,3,0),(179,1,0)]) (.node (5374356467,2,[(2,1,0),(2687178233,1,2182)]) .leaf .leaf) .leaf) (.node (269255531,2,[(2,1,0),(5,1,0),(26925553,1,1670)]) (.node (6006250009,13,[(2,3,0),(3,3,0),(11,1,0),(17,2,0),(8747,1,0)]) .leaf .leaf) .leaf)) (.node (461983,6,[(2,1,0),(3,1,0),(37,1,0),(2081,1,0)]) (.node (3312601,7,[(2,3,0),(3,1,0),(5,2,0),(5521,1,0)]) (.node (142540007,5,[(2,1,0),(7,1,0),(137,1,0),(74317,1,0)]) .leaf .leaf) .leaf) (.node (4800707,2,[(2,1,0),(2400353,1,1926)]) .leaf .leaf))))

private def certTree_s9 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (710459,2,[(2,1,0),(7,1,0),(31,1,0),(1637,1,0)]) (.node (151289,3,[(2,3,0),(18911,1,0)]) (.node (251197,2,[(2,2,0),(3,1,0),(11,2,0),(173,1,0)]) (.node (142159,6,[(2,1,0),(3,1,0),(19,1,0),(29,1,0),(43,1,0)]) (.node (2346627469,2,[(2,2,0),(3,1,0),(37,1,0),(47,1,0),(139,1,0),(809,1,0)]) .leaf .leaf) .leaf) (.node (434989,2,[(2,2,0),(3,2,0),(43,1,0),(281,1,0)]) (.node (427919,7,[(2,1,0),(19,1,0),(11261,1,0)]) .leaf .leaf) .leaf)) (.node (16104329,3,[(2,3,0),(97,1,0),(20753,1,0)]) (.node (8462477,2,[(2,2,0),(11,1,0),(89,1,0),(2161,1,0)]) (.node (157051261,6,[(2,2,0),(3,2,0),(5,1,0),(491,1,0),(1777,1,0)]) .leaf .leaf) .leaf) (.node (595201,7,[(2,8,0),(3,1,0),(5,2,0),(31,1,0)]) .leaf .leaf))) (.node (17757919,7,[(2,1,0),(3,2,0),(29,1,0),(34019,1,0)]) (.node (203686132543,3,[(2,1,0),(3,1,0),(33947688757,1,710)]) (.node (175297739,2,[(2,1,0),(7,1,0),(11,1,0),(863,1,0),(1319,1,0)]) (.node (179317,13,[(2,2,0),(3,2,0),(17,1,0),(293,1,0)]) .leaf .leaf) .leaf) (.node (294191279,7,[(2,1,0),(103,1,0),(1428113,1,1734)]) .leaf .leaf)) (.node (89563,2,[(2,1,0),(3,1,0),(11,1,0),(23,1,0),(59,1,0)]) (.node (46305015101,2,[(2,2,0),(5,2,0),(463050151,1,1478)]) (.node (136979,2,[(2,1,0),(68489,1,0)]) .leaf .leaf) .leaf) (.node (12960691,2,[(2,1,0),(3,1,0),(5,1,0),(432023,1,1990)]) .leaf .leaf))))

private def certTree_s10 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (34456999,3,[(2,1,0),(3,1,0),(5742833,1,166)]) (.node (22278439,3,[(2,1,0),(3,2,0),(7,2,0),(13,1,0),(29,1,0),(67,1,0)]) (.node (428759,7,[(2,1,0),(11,1,0),(19489,1,0)]) (.node (746723,2,[(2,1,0),(373361,1,1062)]) (.node (276739,2,[(2,1,0),(3,1,0),(7,1,0),(11,1,0),(599,1,0)]) .leaf .leaf) .leaf) (.node (16740737411,6,[(2,1,0),(5,1,0),(53,1,0),(73,1,0),(127,1,0),(3407,1,0)]) (.node (845355947,2,[(2,1,0),(37,1,0),(317,1,0),(36037,1,0)]) .leaf .leaf) .leaf)) (.node (2107393,5,[(2,11,0),(3,1,0),(7,3,0)]) (.node (779024171,2,[(2,1,0),(5,1,0),(77902417,1,1318)]) (.node (92927,5,[(2,1,0),(97,1,0),(479,1,0)]) .leaf .leaf) .leaf) (.node (1050851,2,[(2,1,0),(5,2,0),(21017,1,0)]) .leaf .leaf))) (.node (1322593,5,[(2,5,0),(3,1,0),(23,1,0),(599,1,0)]) (.node (2468239,3,[(2,1,0),(3,1,0),(101,1,0),(4073,1,0)]) (.node (82633,5,[(2,3,0),(3,1,0),(11,1,0),(313,1,0)]) (.node (231613,5,[(2,2,0),(3,1,0),(19301,1,0)]) .leaf .leaf) .leaf) (.node (602033,3,[(2,4,0),(191,1,0),(197,1,0)]) (.node (1038029,2,[(2,2,0),(259507,1,2726)]) .leaf .leaf) .leaf)) (.node (1012931,10,[(2,1,0),(5,1,0),(101293,1,934)]) (.node (410103139,2,[(2,1,0),(3,1,0),(17,2,0),(236507,1,1446)]) (.node (119983,6,[(2,1,0),(3,1,0),(19997,1,0)]) .leaf .leaf) .leaf) (.node (2822584423,5,[(2,1,0),(3,1,0),(7,1,0),(137,1,0),(490543,1,1958)]) .leaf .leaf))))

private def certTree_s11 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (2310481,11,[(2,4,0),(3,2,0),(5,1,0),(3209,1,0)]) (.node (131777,3,[(2,6,0),(29,1,0),(71,1,0)]) (.node (117505667,2,[(2,1,0),(17,2,0),(23,1,0),(8839,1,0)]) (.node (377171,6,[(2,1,0),(5,1,0),(37717,1,0)]) (.node (1124395189,2,[(2,2,0),(3,1,0),(7,1,0),(61,1,0),(219437,1,2150)]) .leaf .leaf) .leaf) (.node (421423,3,[(2,1,0),(3,1,0),(70237,1,0)]) (.node (5632352441,3,[(2,3,0),(5,1,0),(11,1,0),(13,1,0),(439,1,0),(2243,1,0)]) .leaf .leaf) .leaf)) (.node (195888109,6,[(2,2,0),(3,1,0),(13,1,0),(1255693,1,870)]) (.node (2640821,3,[(2,2,0),(5,1,0),(7,1,0),(13,1,0),(1451,1,0)]) (.node (1763851,2,[(2,1,0),(3,1,0),(5,2,0),(11,1,0),(1069,1,0)]) .leaf .leaf) .leaf) (.node (277989193,15,[(2,3,0),(3,3,0),(13,1,0),(98999,1,1894)]) .leaf .leaf))) (.node (39175153,5,[(2,4,0),(3,1,0),(79,1,0),(10331,1,0)]) (.node (35940139,2,[(2,1,0),(3,1,0),(13,1,0),(460771,1,742)]) (.node (911851,10,[(2,1,0),(3,1,0),(5,2,0),(6079,1,0)]) (.node (324360317,2,[(2,2,0),(7,1,0),(31,1,0),(73,1,0),(5119,1,0)]) .leaf .leaf) .leaf) (.node (458131483,2,[(2,1,0),(3,2,0),(601,1,0),(42349,1,0)]) .leaf .leaf)) (.node (455779871,7,[(2,1,0),(5,1,0),(7,2,0),(13,1,0),(71551,1,0)]) (.node (563417,3,[(2,3,0),(7,1,0),(10061,1,0)]) (.node (39829003,5,[(2,1,0),(3,1,0),(6638167,1,2534)]) .leaf .leaf) .leaf) (.node (489869971,10,[(2,1,0),(3,1,0),(5,1,0),(19,1,0),(673,1,0),(1277,1,0)]) .leaf .leaf))))

private def certTree_s12 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (202387,3,[(2,1,0),(3,1,0),(89,1,0),(379,1,0)]) (.node (121039,3,[(2,1,0),(3,1,0),(20173,1,0)]) (.node (20611691,2,[(2,1,0),(5,1,0),(11,1,0),(187379,1,534)]) (.node (3759881,3,[(2,3,0),(5,1,0),(93997,1,1046)]) (.node (2106167773,2,[(2,2,0),(3,1,0),(337,1,0),(520813,1,2070)]) .leaf .leaf) .leaf) (.node (5832803,2,[(2,1,0),(17,1,0),(171553,1,817)]) (.node (2740832559433,7,[(2,3,0),(3,3,0),(11,1,0),(1153549057,1,2582)]) .leaf .leaf) .leaf)) (.node (786410069,2,[(2,2,0),(1291,1,0),(152287,1,790)]) (.node (3424433,3,[(2,4,0),(11,1,0),(19457,1,0)]) (.node (326119,3,[(2,1,0),(3,1,0),(13,1,0),(37,1,0),(113,1,0)]) .leaf .leaf) .leaf) (.node (1923989,3,[(2,2,0),(11,1,0),(73,1,0),(599,1,0)]) .leaf .leaf))) (.node (48146297,3,[(2,3,0),(11,1,0),(101,1,0),(5417,1,0)]) (.node (52417699,2,[(2,1,0),(3,1,0),(17,1,0),(513899,1,662)]) (.node (475597,6,[(2,2,0),(3,2,0),(11,1,0),(1201,1,0)]) (.node (11495543,5,[(2,1,0),(29,1,0),(47,1,0),(4217,1,0)]) .leaf .leaf) .leaf) (.node (418909,2,[(2,2,0),(3,1,0),(7,1,0),(4987,1,0)]) (.node (632271347,2,[(2,1,0),(7,1,0),(107,1,0),(422077,1,2710)]) .leaf .leaf) .leaf)) (.node (11795681,3,[(2,5,0),(5,1,0),(13,1,0),(53,1,0),(107,1,0)]) (.node (6086281,13,[(2,3,0),(3,1,0),(5,1,0),(67,1,0),(757,1,0)]) (.node (1566101651,2,[(2,1,0),(5,2,0),(31322033,1,2454)]) .leaf .leaf) .leaf) (.node (53173513,5,[(2,3,0),(3,2,0),(7,1,0),(105503,1,1942)]) .leaf .leaf))))

private def certTree_s13 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1117307,2,[(2,1,0),(89,1,0),(6277,1,0)]) (.node (15547307,2,[(2,1,0),(29,1,0),(31,1,0),(8647,1,0)]) (.node (208773613,2,[(2,2,0),(3,4,0),(644363,1,598)]) (.node (114725657,3,[(2,3,0),(17,1,0),(23,1,0),(36677,1,0)]) (.node (7610563,2,[(2,1,0),(3,2,0),(23,1,0),(31,1,0),(593,1,0)]) .leaf .leaf) .leaf) (.node (131617,7,[(2,5,0),(3,2,0),(457,1,0)]) (.node (159946909,2,[(2,2,0),(3,1,0),(11,1,0),(1211719,1,2646)]) .leaf .leaf) .leaf)) (.node (450033821,2,[(2,2,0),(5,1,0),(31,1,0),(725861,1,854)]) (.node (192987889,7,[(2,4,0),(3,1,0),(283,1,0),(14207,1,0)]) (.node (267299,2,[(2,1,0),(133649,1,2390)]) .leaf .leaf) .leaf) (.node (22495283,2,[(2,1,0),(919,1,0),(12239,1,0)]) .leaf .leaf))) (.node (7260914831,7,[(2,1,0),(5,1,0),(13,1,0),(179,1,0),(312029,1,470)]) (.node (8444981,2,[(2,2,0),(5,1,0),(422249,1,726)]) (.node (103115486051,2,[(2,1,0),(5,2,0),(2062309721,1,1238)]) (.node (919937,3,[(2,7,0),(7187,1,0)]) .leaf .leaf) .leaf) (.node (363398141,2,[(2,2,0),(5,1,0),(7,1,0),(479,1,0),(5419,1,0)]) .leaf .leaf)) (.node (206353333,6,[(2,2,0),(3,4,0),(23,1,0),(27691,1,0)]) (.node (29789951,21,[(2,1,0),(5,2,0),(17,1,0),(101,1,0),(347,1,0)]) (.node (150979,2,[(2,1,0),(3,1,0),(25163,1,0)]) .leaf .leaf) .leaf) (.node (1848943,3,[(2,1,0),(3,2,0),(59,1,0),(1741,1,0)]) .leaf .leaf))))

private def certTree_s14 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (405829,6,[(2,2,0),(3,2,0),(11273,1,0)]) (.node (370216243,3,[(2,1,0),(3,2,0),(11,1,0),(17,1,0),(109987,1,310)]) (.node (9910009,11,[(2,3,0),(3,2,0),(137639,1,566)]) (.node (987089,3,[(2,4,0),(17,1,0),(19,1,0),(191,1,0)]) (.node (246391,3,[(2,1,0),(3,1,0),(5,1,0),(43,1,0),(191,1,0)]) .leaf .leaf) .leaf) (.node (283181749,2,[(2,2,0),(3,1,0),(241,1,0),(97919,1,1590)]) (.node (455523883,2,[(2,1,0),(3,1,0),(11,1,0),(157,1,0),(43961,1,0)]) .leaf .leaf) .leaf)) (.node (134503,6,[(2,1,0),(3,1,0),(29,1,0),(773,1,0)]) (.node (54029283883,2,[(2,1,0),(3,1,0),(7,1,0),(43,1,0),(167,1,0),(359,1,0),(499,1,0)]) (.node (9229709,2,[(2,2,0),(17,1,0),(135731,1,2358)]) .leaf .leaf) .leaf) (.node (242736589,2,[(2,2,0),(3,6,0),(83243,1,1846)]) .leaf .leaf))) (.node (629537,3,[(2,5,0),(103,1,0),(191,1,0)]) (.node (49985059,2,[(2,1,0),(3,1,0),(751,1,0),(11093,1,0)]) (.node (405947,2,[(2,1,0),(202973,1,1206)]) (.node (286839779,2,[(2,1,0),(47,1,0),(3051487,1,2230)]) .leaf .leaf) .leaf) (.node (5345567,5,[(2,1,0),(2672783,1,1718)]) .leaf .leaf)) (.node (380991433,5,[(2,3,0),(3,1,0),(15874643,1,950)]) (.node (889828999,6,[(2,1,0),(3,1,0),(148304833,1,1462)]) (.node (3252527,5,[(2,1,0),(1626263,1,2486)]) .leaf .leaf) .leaf) (.node (604766641,7,[(2,4,0),(3,1,0),(5,1,0),(71,1,0),(35491,1,0)]) .leaf .leaf))))

private def certTree_s15 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1320353,5,[(2,5,0),(11,3,0),(31,1,0)]) (.node (11971669,2,[(2,2,0),(3,1,0),(419,1,0),(2381,1,0)]) (.node (3833897,3,[(2,3,0),(11,1,0),(19,1,0),(2293,1,0)]) (.node (216384227,2,[(2,1,0),(1423,1,0),(76031,1,0)]) (.node (145193,3,[(2,3,0),(18149,1,0)]) .leaf .leaf) .leaf) (.node (103619,2,[(2,1,0),(103,1,0),(503,1,0)]) (.node (14592673,5,[(2,5,0),(3,2,0),(23,1,0),(2203,1,0)]) .leaf .leaf) .leaf)) (.node (6115873,5,[(2,5,0),(3,1,0),(7,1,0),(19,1,0),(479,1,0)]) (.node (5721853,2,[(2,2,0),(3,1,0),(101,1,0),(4721,1,0)]) (.node (15602771,2,[(2,1,0),(5,1,0),(17,1,0),(91781,1,2422)]) .leaf .leaf) .leaf) (.node (450103,5,[(2,1,0),(3,1,0),(75017,1,0)]) .leaf .leaf))) (.node (136142231,7,[(2,1,0),(5,1,0),(7,1,0),(509,1,0),(3821,1,0)]) (.node (46717337,3,[(2,3,0),(5839667,1,758)]) (.node (556912901,2,[(2,2,0),(5,2,0),(37,1,0),(150517,1,1270)]) (.node (126257,3,[(2,4,0),(13,1,0),(607,1,0)]) .leaf .leaf) .leaf) (.node (70476227,2,[(2,1,0),(43,1,0),(819491,1,1782)]) .leaf .leaf)) (.node (31582802729,3,[(2,3,0),(23,1,0),(31,1,0),(89,1,0),(62213,1,0)]) (.node (368653,7,[(2,2,0),(3,1,0),(31,1,0),(991,1,0)]) (.node (289884913,10,[(2,4,0),(3,1,0),(263,1,0),(22963,1,0)]) .leaf .leaf) .leaf) (.node (499181,3,[(2,2,0),(5,1,0),(11,1,0),(2269,1,0)]) .leaf .leaf))))

private def certTree_s16 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (3565403771,2,[(2,1,0),(5,1,0),(19,1,0),(1187,1,0),(15809,1,0)]) (.node (1646171,2,[(2,1,0),(5,1,0),(164617,1,258)]) (.node (6927521,6,[(2,5,0),(5,1,0),(29,1,0),(1493,1,0)]) (.node (24870319,3,[(2,1,0),(3,1,0),(11,1,0),(376823,1,1026)]) (.node (14349191,19,[(2,1,0),(5,1,0),(17,1,0),(84407,1,716)]) .leaf .leaf) .leaf) (.node (129719,7,[(2,1,0),(79,1,0),(821,1,0)]) (.node (153636317,2,[(2,2,0),(29,1,0),(1324451,1,2562)]) .leaf .leaf) .leaf)) (.node (118244051,6,[(2,1,0),(5,2,0),(2364881,1,770)]) (.node (823173731,2,[(2,1,0),(5,1,0),(82317373,1,1282)]) (.node (4122924137,3,[(2,3,0),(515365517,1,2306)]) .leaf .leaf) .leaf) (.node (135536413,2,[(2,2,0),(3,1,0),(11,1,0),(1026791,1,1794)]) .leaf .leaf))) (.node (628937,3,[(2,3,0),(7,1,0),(11,1,0),(1021,1,0)]) (.node (178569821,3,[(2,2,0),(5,1,0),(11,1,0),(13,1,0),(29,1,0),(2153,1,0)]) (.node (69222553,5,[(2,3,0),(3,1,0),(7,1,0),(412039,1,1154)]) (.node (398441,3,[(2,3,0),(5,1,0),(7,1,0),(1423,1,0)]) .leaf .leaf) .leaf) (.node (8691269,2,[(2,2,0),(2172817,1,1666)]) (.node (23408159,11,[(2,1,0),(23,1,0),(83,1,0),(6131,1,0)]) .leaf .leaf) .leaf)) (.node (167987623,5,[(2,1,0),(3,1,0),(11,1,0),(37,1,0),(68791,1,0)]) (.node (214787,6,[(2,1,0),(11,1,0),(13,1,0),(751,1,0)]) (.node (769285903,3,[(2,1,0),(3,1,0),(7,1,0),(11,1,0),(1665121,1,2434)]) .leaf .leaf) .leaf) (.node (2577592951,3,[(2,1,0),(3,1,0),(5,2,0),(1297,1,0),(13249,1,0)]) .leaf .leaf))))

private def certTree_s17 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (3456053,2,[(2,2,0),(864013,1,194)]) (.node (1882459,2,[(2,1,0),(3,2,0),(23,1,0),(4547,1,0)]) (.node (7623227,2,[(2,1,0),(13,1,0),(293201,1,578)]) (.node (90031,3,[(2,1,0),(3,1,0),(5,1,0),(3001,1,0)]) (.node (3952393,5,[(2,3,0),(3,1,0),(164683,1,2114)]) .leaf .leaf) .leaf) (.node (53217251,2,[(2,1,0),(5,3,0),(212869,1,1602)]) (.node (1781837,2,[(2,2,0),(7,2,0),(9091,1,0)]) .leaf .leaf) .leaf)) (.node (354079543,3,[(2,1,0),(3,1,0),(179,1,0),(329683,1,834)]) (.node (36231600193,5,[(2,6,0),(3,1,0),(188706251,1,1346)]) (.node (152572139,2,[(2,1,0),(8053,1,0),(9473,1,0)]) .leaf .leaf) .leaf) (.node (309232487,5,[(2,1,0),(19,1,0),(8137697,1,1858)]) .leaf .leaf))) (.node (795763,3,[(2,1,0),(3,2,0),(11,1,0),(4019,1,0)]) (.node (1110127,3,[(2,1,0),(3,1,0),(185021,1,706)]) (.node (990990433,5,[(2,5,0),(3,2,0),(59,1,0),(58321,1,0)]) (.node (6359136929,3,[(2,5,0),(193,1,0),(1029653,1,2242)]) .leaf .leaf) .leaf) (.node (134191,3,[(2,1,0),(3,3,0),(5,1,0),(7,1,0),(71,1,0)]) .leaf .leaf)) (.node (99991,6,[(2,1,0),(3,2,0),(5,1,0),(11,1,0),(101,1,0)]) (.node (1547871671,11,[(2,1,0),(5,1,0),(19,1,0),(373,1,0),(21841,1,0)]) (.node (6704989847,5,[(2,1,0),(3352494923,1,2498)]) .leaf .leaf) .leaf) (.node (213335501,3,[(2,2,0),(5,3,0),(7,1,0),(60953,1,0)]) .leaf .leaf))))

private def certTree_s18 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (22600607,5,[(2,1,0),(7,1,0),(1614329,1,162)]) (.node (204061367,5,[(2,1,0),(199,1,0),(512717,1,290)]) (.node (10688023,5,[(2,1,0),(3,2,0),(101,1,0),(5879,1,0)]) (.node (107021,7,[(2,2,0),(5,1,0),(5351,1,0)]) (.node (997422887,5,[(2,1,0),(643,1,0),(775601,1,2082)]) .leaf .leaf) .leaf) (.node (294551,11,[(2,1,0),(5,2,0),(43,1,0),(137,1,0)]) (.node (442499,2,[(2,1,0),(7,1,0),(31607,1,0)]) .leaf .leaf) .leaf)) (.node (28713547,2,[(2,1,0),(3,2,0),(1595197,1,802)]) (.node (230736239,13,[(2,1,0),(29,1,0),(89,1,0),(44699,1,0)]) (.node (865159,6,[(2,1,0),(3,1,0),(7,1,0),(20599,1,0)]) .leaf .leaf) .leaf) (.node (8421823,3,[(2,1,0),(3,2,0),(467879,1,1826)]) .leaf .leaf))) (.node (35010947,2,[(2,1,0),(29,1,0),(73,1,0),(8269,1,0)]) (.node (58034021,3,[(2,2,0),(5,1,0),(11,2,0),(23981,1,0)]) (.node (20187043,3,[(2,1,0),(3,1,0),(3364507,1,1186)]) (.node (6807139,2,[(2,1,0),(3,1,0),(13,1,0),(197,1,0),(443,1,0)]) .leaf .leaf) .leaf) (.node (2052996139,10,[(2,1,0),(3,3,0),(239,1,0),(159073,1,1698)]) (.node (22519613,2,[(2,2,0),(641,1,0),(8783,1,0)]) .leaf .leaf) .leaf)) (.node (3129521,6,[(2,4,0),(5,1,0),(39119,1,0)]) (.node (12815723,2,[(2,1,0),(17,1,0),(376933,1,1442)]) (.node (232928879,7,[(2,1,0),(7,1,0),(13,1,0),(863,1,0),(1483,1,0)]) .leaf .leaf) .leaf) (.node (354259,2,[(2,1,0),(3,2,0),(19681,1,0)]) .leaf .leaf))))

private def certTree_s19 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1801153817,3,[(2,3,0),(7,1,0),(11,1,0),(31,1,0),(94321,1,226)]) (.node (2927599,3,[(2,1,0),(3,1,0),(487933,1,354)]) (.node (27762463,3,[(2,1,0),(3,2,0),(7,1,0),(13,1,0),(17,1,0),(997,1,0)]) (.node (750131,2,[(2,1,0),(5,1,0),(75013,1,0)]) (.node (39250459,2,[(2,1,0),(3,2,0),(13,1,0),(59,1,0),(2843,1,0)]) .leaf .leaf) .leaf) (.node (1841657,3,[(2,3,0),(23,1,0),(10009,1,0)]) (.node (1017610213,2,[(2,2,0),(3,1,0),(83,1,0),(1021697,1,2658)]) .leaf .leaf) .leaf)) (.node (134837,2,[(2,2,0),(13,1,0),(2593,1,0)]) (.node (297581,2,[(2,2,0),(5,1,0),(14879,1,0)]) (.node (89583483229,2,[(2,2,0),(3,1,0),(2861,1,0),(2609329,1,2402)]) .leaf .leaf) .leaf) (.node (11262971,2,[(2,1,0),(5,1,0),(109,1,0),(10333,1,0)]) .leaf .leaf))) (.node (18798604049,3,[(2,4,0),(7,1,0),(991,1,0),(169369,1,482)]) (.node (9891149,2,[(2,2,0),(977,1,0),(2531,1,0)]) (.node (78783581,2,[(2,2,0),(5,1,0),(577,1,0),(6827,1,0)]) (.node (28153903,5,[(2,1,0),(3,1,0),(7,1,0),(227,1,0),(2953,1,0)]) .leaf .leaf) .leaf) (.node (818818367,5,[(2,1,0),(7523,1,0),(54421,1,0)]) .leaf .leaf)) (.node (33097189,6,[(2,2,0),(3,1,0),(2758099,1,994)]) (.node (254307049,7,[(2,3,0),(3,1,0),(61,1,0),(173707,1,1506)]) (.node (4486186513,11,[(2,4,0),(3,3,0),(10384691,1,2530)]) .leaf .leaf) .leaf) (.node (477553,5,[(2,4,0),(3,1,0),(9949,1,0)]) .leaf .leaf))))

private def certTree_s20 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (111509,2,[(2,2,0),(61,1,0),(457,1,0)]) (.node (18232937,3,[(2,3,0),(2279117,1,274)]) (.node (8809123,2,[(2,1,0),(3,1,0),(7,2,0),(19,2,0),(83,1,0)]) (.node (53509369,29,[(2,3,0),(3,1,0),(11,1,0),(157,1,0),(1291,1,0)]) (.node (12379693,5,[(2,2,0),(3,1,0),(13,1,0),(79357,1,0)]) .leaf .leaf) .leaf) (.node (1940893,2,[(2,2,0),(3,1,0),(161741,1,1554)]) (.node (1263056479,3,[(2,1,0),(3,1,0),(210509413,1,2578)]) .leaf .leaf) .leaf)) (.node (69389069,3,[(2,2,0),(7,1,0),(23,1,0),(107747,1,786)]) (.node (110145181,2,[(2,2,0),(3,1,0),(5,1,0),(1835753,1,1298)]) (.node (613163,2,[(2,1,0),(11,1,0),(47,1,0),(593,1,0)]) .leaf .leaf) .leaf) (.node (42142342301,3,[(2,2,0),(5,2,0),(421423423,1,1810)]) .leaf .leaf))) (.node (54302201,3,[(2,3,0),(5,2,0),(61,1,0),(4451,1,0)]) (.node (43970263,7,[(2,1,0),(3,1,0),(7,1,0),(17,1,0),(61583,1,0)]) (.node (61230779,2,[(2,1,0),(7,1,0),(1381,1,0),(3167,1,0)]) (.node (44422489,7,[(2,3,0),(3,2,0),(11,2,0),(5099,1,0)]) .leaf .leaf) .leaf) (.node (773451859,2,[(2,1,0),(3,1,0),(137,1,0),(359,1,0),(2621,1,0)]) (.node (95903111,13,[(2,1,0),(5,1,0),(9590311,1,2706)]) .leaf .leaf) .leaf)) (.node (331531337,3,[(2,3,0),(1777,1,0),(23321,1,0)]) (.node (1009841551,6,[(2,1,0),(3,1,0),(5,2,0),(373,1,0),(18049,1,0)]) (.node (27899021389,2,[(2,2,0),(3,1,0),(7,1,0),(857,1,0),(387551,1,2450)]) .leaf .leaf) .leaf) (.node (226051489,23,[(2,5,0),(3,2,0),(13,1,0),(173,1,0),(349,1,0)]) .leaf .leaf))))

private def certTree_s21 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (10956133,2,[(2,2,0),(3,2,0),(11,1,0),(73,1,0),(379,1,0)]) (.node (1779649,19,[(2,6,0),(3,1,0),(13,1,0),(23,1,0),(31,1,0)]) (.node (261727859,2,[(2,1,0),(7,1,0),(941,1,0),(19867,1,0)]) (.node (650189,3,[(2,2,0),(7,1,0),(11,1,0),(2111,1,0)]) (.node (2724004949,2,[(2,2,0),(7,1,0),(97285891,1,2130)]) .leaf .leaf) .leaf) (.node (18602189,2,[(2,2,0),(11,1,0),(619,1,0),(683,1,0)]) (.node (11424779,2,[(2,1,0),(5712389,1,2642)]) .leaf .leaf) .leaf)) (.node (175086011,6,[(2,1,0),(5,1,0),(11,1,0),(83,1,0),(127,1,0),(151,1,0)]) (.node (14440201,7,[(2,3,0),(3,1,0),(5,2,0),(41,1,0),(587,1,0)]) (.node (760036763,2,[(2,1,0),(41,1,0),(9268741,1,2386)]) .leaf .leaf) .leaf) (.node (432390613,2,[(2,2,0),(3,1,0),(36032551,1,1874)]) .leaf .leaf))) (.node (1690099,2,[(2,1,0),(3,1,0),(281683,1,466)]) (.node (543131,2,[(2,1,0),(5,1,0),(7,1,0),(7759,1,0)]) (.node (117701,2,[(2,2,0),(5,2,0),(11,1,0),(107,1,0)]) (.node (2382529,11,[(2,6,0),(3,1,0),(12409,1,0)]) .leaf .leaf) .leaf) (.node (394319,7,[(2,1,0),(197159,1,1746)]) .leaf .leaf)) (.node (3853163,2,[(2,1,0),(19,1,0),(101399,1,978)]) (.node (746411,26,[(2,1,0),(5,1,0),(7,1,0),(10663,1,0)]) (.node (34515881,3,[(2,3,0),(5,1,0),(7,1,0),(131,1,0),(941,1,0)]) .leaf .leaf) .leaf) (.node (1521078131,6,[(2,1,0),(5,1,0),(11,1,0),(13,1,0),(29,1,0),(43,1,0),(853,1,0)]) .leaf .leaf))))

private def certTree_s22 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (168246971,2,[(2,1,0),(5,1,0),(163,1,0),(233,1,0),(443,1,0)]) (.node (591754453,6,[(2,2,0),(3,1,0),(67,1,0),(736013,1,306)]) (.node (246133,2,[(2,2,0),(3,3,0),(43,1,0),(53,1,0)]) (.node (787363609,11,[(2,3,0),(3,1,0),(857,1,0),(38281,1,0)]) (.node (21158803,3,[(2,1,0),(3,2,0),(7,1,0),(31,1,0),(5417,1,0)]) .leaf .leaf) .leaf) (.node (348569057,3,[(2,5,0),(11,2,0),(90023,1,1586)]) (.node (3347664013,5,[(2,2,0),(3,3,0),(7,1,0),(11,1,0),(59,1,0),(6823,1,0)]) .leaf .leaf) .leaf)) (.node (30824867,2,[(2,1,0),(41,1,0),(313,1,0),(1201,1,0)]) (.node (39438569,6,[(2,3,0),(13,1,0),(43,1,0),(8819,1,0)]) (.node (838739831,13,[(2,1,0),(5,1,0),(107,1,0),(783869,1,2354)]) .leaf .leaf) .leaf) (.node (7472046853,5,[(2,2,0),(3,5,0),(29,1,0),(265079,1,1842)]) .leaf .leaf))) (.node (52200677,2,[(2,2,0),(11,1,0),(17,1,0),(19,1,0),(3673,1,0)]) (.node (1528321,13,[(2,9,0),(3,1,0),(5,1,0),(199,1,0)]) (.node (14720983,3,[(2,1,0),(3,1,0),(2453497,1,1202)]) (.node (46731161,3,[(2,3,0),(5,1,0),(7,1,0),(47,1,0),(53,1,0),(67,1,0)]) .leaf .leaf) .leaf) (.node (457099,10,[(2,1,0),(3,1,0),(29,1,0),(37,1,0),(71,1,0)]) .leaf .leaf)) (.node (142570432861,2,[(2,2,0),(3,1,0),(5,1,0),(2376173881,1,946)]) (.node (692163739,7,[(2,1,0),(3,3,0),(7,1,0),(17,1,0),(107713,1,1458)]) (.node (34010597,2,[(2,2,0),(31,1,0),(157,1,0),(1747,1,0)]) .leaf .leaf) .leaf) (.node (82664719,3,[(2,1,0),(3,1,0),(13777453,1,1970)]) .leaf .leaf))))

private def certTree_s23 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (102983,5,[(2,1,0),(11,1,0),(31,1,0),(151,1,0)]) (.node (163307,2,[(2,1,0),(11,1,0),(13,1,0),(571,1,0)]) (.node (88360081,11,[(2,4,0),(3,1,0),(5,1,0),(347,1,0),(1061,1,0)]) (.node (81484557589,6,[(2,2,0),(3,2,0),(7,1,0),(323351419,1,1138)]) (.node (16949929,7,[(2,3,0),(3,1,0),(67,1,0),(83,1,0),(127,1,0)]) .leaf .leaf) .leaf) (.node (82428431,7,[(2,1,0),(5,1,0),(7,1,0),(1177549,1,1650)]) (.node (429816137,3,[(2,3,0),(53727017,1,2674)]) .leaf .leaf) .leaf)) (.node (423497,3,[(2,3,0),(52937,1,0)]) (.node (212612288507,2,[(2,1,0),(241,1,0),(1039,1,0),(424547,1,1394)]) (.node (17506129,29,[(2,4,0),(3,1,0),(23,1,0),(101,1,0),(157,1,0)]) .leaf .leaf) .leaf) (.node (830880781,2,[(2,2,0),(3,1,0),(5,1,0),(17,2,0),(47917,1,0)]) .leaf .leaf))) (.node (44209273,5,[(2,3,0),(3,1,0),(311,1,0),(5923,1,0)]) (.node (2226197,2,[(2,2,0),(7,1,0),(43,3,0)]) (.node (268921,19,[(2,3,0),(3,4,0),(5,1,0),(83,1,0)]) (.node (399880303,5,[(2,1,0),(3,1,0),(66646717,1,2290)]) .leaf .leaf) .leaf) (.node (3822253,11,[(2,2,0),(3,1,0),(7,1,0),(45503,1,0)]) .leaf .leaf)) (.node (15319571,2,[(2,1,0),(5,1,0),(7,1,0),(89,1,0),(2459,1,0)]) (.node (71741083,3,[(2,1,0),(3,1,0),(7,1,0),(47,1,0),(36343,1,0)]) (.node (534923,2,[(2,1,0),(17,1,0),(15733,1,0)]) .leaf .leaf) .leaf) (.node (8898521,3,[(2,3,0),(5,1,0),(269,1,0),(827,1,0)]) .leaf .leaf))))

private def certTree_s24 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (33421181,2,[(2,2,0),(5,1,0),(13,1,0),(191,1,0),(673,1,0)]) (.node (2247923,2,[(2,1,0),(1123961,1,266)]) (.node (15152713,23,[(2,3,0),(3,1,0),(17,1,0),(37139,1,0)]) (.node (201767,5,[(2,1,0),(79,1,0),(1277,1,0)]) (.node (3215343643,3,[(2,1,0),(3,1,0),(7,2,0),(10936543,1,2058)]) .leaf .leaf) .leaf) (.node (1656652843,2,[(2,1,0),(3,2,0),(13,1,0),(7079713,1,1546)]) (.node (98443,2,[(2,1,0),(3,3,0),(1823,1,0)]) .leaf .leaf) .leaf)) (.node (149255177,3,[(2,3,0),(7,2,0),(380753,1,778)]) (.node (709151,14,[(2,1,0),(5,2,0),(13,1,0),(1091,1,0)]) (.node (8567591,7,[(2,1,0),(5,1,0),(856759,1,2314)]) .leaf .leaf) .leaf) (.node (74046229,2,[(2,2,0),(3,1,0),(31,1,0),(199049,1,1802)]) .leaf .leaf))) (.node (4611768377,3,[(2,3,0),(576471047,1,394)]) (.node (4933573,2,[(2,2,0),(3,1,0),(7,1,0),(58733,1,0)]) (.node (796481341,2,[(2,2,0),(3,1,0),(5,1,0),(13274689,1,1162)]) (.node (217157,2,[(2,2,0),(233,2,0)]) .leaf .leaf) .leaf) (.node (28286197,2,[(2,2,0),(3,1,0),(2357183,1,1674)]) (.node (549737,3,[(2,3,0),(11,1,0),(6247,1,0)]) .leaf .leaf) .leaf)) (.node (170485351,3,[(2,1,0),(3,1,0),(5,2,0),(7,1,0),(17,1,0),(9551,1,0)]) (.node (88925069,2,[(2,2,0),(61,1,0),(364447,1,1418)]) (.node (3591485143,3,[(2,1,0),(3,1,0),(7,1,0),(37,1,0),(2311123,1,2442)]) .leaf .leaf) .leaf) (.node (42766991,7,[(2,1,0),(5,1,0),(7,1,0),(610957,1,1930)]) .leaf .leaf))))

private def certTree_s25 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1449671,11,[(2,1,0),(5,1,0),(144967,1,202)]) (.node (227316077,2,[(2,2,0),(13,1,0),(19,1,0),(230077,1,330)]) (.node (87403871,7,[(2,1,0),(5,1,0),(8740387,1,586)]) (.node (93871867,11,[(2,1,0),(3,1,0),(11,1,0),(587,1,0),(2423,1,0)]) (.node (12502403,2,[(2,1,0),(11,1,0),(739,1,0),(769,1,0)]) .leaf .leaf) .leaf) (.node (675877,5,[(2,2,0),(3,1,0),(151,1,0),(373,1,0)]) (.node (5766883609,13,[(2,3,0),(3,1,0),(12289,1,0),(19553,1,0)]) .leaf .leaf) .leaf)) (.node (148596197,2,[(2,2,0),(7,1,0),(5307007,1,842)]) (.node (316033,5,[(2,7,0),(3,1,0),(823,1,0)]) (.node (73530869,2,[(2,2,0),(1531,1,0),(12007,1,0)]) .leaf .leaf) .leaf) (.node (45346997,2,[(2,2,0),(19,1,0),(596671,1,1866)]) .leaf .leaf))) (.node (280921,29,[(2,3,0),(3,1,0),(5,1,0),(2341,1,0)]) (.node (290659,2,[(2,1,0),(3,1,0),(193,1,0),(251,1,0)]) (.node (933001,7,[(2,3,0),(3,1,0),(5,3,0),(311,1,0)]) (.node (905889913,5,[(2,3,0),(3,1,0),(1187,1,0),(31799,1,0)]) .leaf .leaf) .leaf) (.node (144456551,7,[(2,1,0),(5,2,0),(7,1,0),(271,1,0),(1523,1,0)]) .leaf .leaf)) (.node (345327973,6,[(2,2,0),(3,1,0),(11,1,0),(31,1,0),(84391,1,970)]) (.node (275792687,5,[(2,1,0),(13,1,0),(73,1,0),(145307,1,1482)]) (.node (1214671,3,[(2,1,0),(3,1,0),(5,1,0),(19,1,0),(2131,1,0)]) .leaf .leaf) .leaf) (.node (555421,2,[(2,2,0),(3,1,0),(5,1,0),(9257,1,0)]) .leaf .leaf))))

private def certTree_s26 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (319469,2,[(2,2,0),(79867,1,0)]) (.node (753499,2,[(2,1,0),(3,2,0),(41,1,0),(1021,1,0)]) (.node (48539171,2,[(2,1,0),(5,1,0),(4853917,1,554)]) (.node (1817269,6,[(2,2,0),(3,1,0),(199,1,0),(761,1,0)]) (.node (82037,2,[(2,2,0),(20509,1,0)]) .leaf .leaf) .leaf) (.node (154991,11,[(2,1,0),(5,1,0),(11,1,0),(1409,1,0)]) (.node (1645733,2,[(2,2,0),(11,1,0),(113,1,0),(331,1,0)]) .leaf .leaf) .leaf)) (.node (9504919,6,[(2,1,0),(3,3,0),(176017,1,810)]) (.node (84317,2,[(2,2,0),(107,1,0),(197,1,0)]) (.node (225503,5,[(2,1,0),(137,1,0),(823,1,0)]) .leaf .leaf) .leaf) (.node (196813031,7,[(2,1,0),(5,1,0),(19681303,1,1834)]) .leaf .leaf))) (.node (1948907,2,[(2,1,0),(19,1,0),(51287,1,0)]) (.node (132595301,3,[(2,2,0),(5,2,0),(19,2,0),(3673,1,0)]) (.node (1138987,5,[(2,1,0),(3,2,0),(63277,1,0)]) (.node (10674091,2,[(2,1,0),(3,2,0),(5,1,0),(7,1,0),(16943,1,0)]) .leaf .leaf) .leaf) (.node (996728323,2,[(2,1,0),(3,1,0),(23,1,0),(103,1,0),(70123,1,0)]) (.node (687523,2,[(2,1,0),(3,1,0),(11,2,0),(947,1,0)]) .leaf .leaf) .leaf)) (.node (366990859,2,[(2,1,0),(3,3,0),(13,1,0),(139,1,0),(3761,1,0)]) (.node (3211457,3,[(2,6,0),(19,2,0),(139,1,0)]) (.node (157738421,2,[(2,2,0),(5,1,0),(7,1,0),(1126703,1,2474)]) .leaf .leaf) .leaf) (.node (61484658073,7,[(2,3,0),(3,1,0),(2561860753,1,1962)]) .leaf .leaf))))

private def certTree_s27 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (25507997,2,[(2,2,0),(6376999,1,234)]) (.node (105846116177,3,[(2,4,0),(17,1,0),(389140133,1,362)]) (.node (267848687411,2,[(2,1,0),(5,1,0),(26784868741,1,618)]) (.node (99460871,11,[(2,1,0),(5,1,0),(727,1,0),(13681,1,0)]) (.node (110839007,5,[(2,1,0),(53,1,0),(1045651,1,2154)]) .leaf .leaf) .leaf) (.node (18619427,7,[(2,1,0),(7,1,0),(47,1,0),(28297,1,0)]) (.node (346529,3,[(2,5,0),(7,2,0),(13,1,0),(17,1,0)]) .leaf .leaf) .leaf)) (.node (25962577,5,[(2,4,0),(3,1,0),(61,1,0),(8867,1,0)]) (.node (687431,19,[(2,1,0),(5,1,0),(68743,1,0)]) (.node (81222720613,5,[(2,2,0),(3,1,0),(11,1,0),(151,1,0),(4074991,1,2410)]) .leaf .leaf) .leaf) (.node (1011221,2,[(2,2,0),(5,1,0),(7,1,0),(31,1,0),(233,1,0)]) .leaf .leaf))) (.node (135257053,2,[(2,2,0),(3,1,0),(7,2,0),(37,1,0),(6217,1,0)]) (.node (113124589,6,[(2,2,0),(3,1,0),(307,1,0),(30707,1,0)]) (.node (45131689,13,[(2,3,0),(3,3,0),(7,1,0),(19,1,0),(1571,1,0)]) (.node (50268341,2,[(2,2,0),(5,1,0),(23,1,0),(109279,1,2282)]) .leaf .leaf) .leaf) (.node (24671323,2,[(2,1,0),(3,2,0),(13,1,0),(59,1,0),(1787,1,0)]) .leaf .leaf)) (.node (19044671,7,[(2,1,0),(5,1,0),(1904467,1,1002)]) (.node (90117227,2,[(2,1,0),(311,1,0),(144883,1,1514)]) (.node (1056250201,11,[(2,3,0),(3,1,0),(5,2,0),(41,1,0),(42937,1,0)]) .leaf .leaf) .leaf) (.node (7166561,6,[(2,5,0),(5,1,0),(47,1,0),(953,1,0)]) .leaf .leaf))))

private def certTree_s28 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1276969,26,[(2,3,0),(3,1,0),(7,1,0),(11,1,0),(691,1,0)]) (.node (900671,7,[(2,1,0),(5,1,0),(90067,1,282)]) (.node (3196111,3,[(2,1,0),(3,1,0),(5,1,0),(106537,1,538)]) (.node (14938381,2,[(2,2,0),(3,2,0),(5,1,0),(37,1,0),(2243,1,0)]) (.node (16083227954117,2,[(2,2,0),(743,1,0),(5411584103,1,2074)]) .leaf .leaf) .leaf) (.node (2731087,3,[(2,1,0),(3,2,0),(71,1,0),(2137,1,0)]) (.node (6917177,3,[(2,3,0),(7,1,0),(149,1,0),(829,1,0)]) .leaf .leaf) .leaf)) (.node (411968411,7,[(2,1,0),(5,1,0),(7,1,0),(23,1,0),(41,1,0),(79,2,0)]) (.node (153817,5,[(2,3,0),(3,1,0),(13,1,0),(17,1,0),(29,1,0)]) (.node (208189,2,[(2,2,0),(3,2,0),(5783,1,0)]) .leaf .leaf) .leaf) (.node (25258745359,6,[(2,1,0),(3,2,0),(7,1,0),(11,1,0),(47,1,0),(387749,1,1818)]) .leaf .leaf))) (.node (74788037,2,[(2,2,0),(79,1,0),(311,1,0),(761,1,0)]) (.node (1178262847,3,[(2,1,0),(3,2,0),(19,2,0),(179,1,0),(1013,1,0)]) (.node (115741,6,[(2,2,0),(3,2,0),(5,1,0),(643,1,0)]) (.node (269947,3,[(2,1,0),(3,3,0),(4999,1,0)]) .leaf .leaf) .leaf) (.node (629819,2,[(2,1,0),(7,1,0),(44987,1,0)]) (.node (6190385051,2,[(2,1,0),(5,2,0),(3181,1,0),(38921,1,0)]) .leaf .leaf) .leaf)) (.node (514793,3,[(2,3,0),(229,1,0),(281,1,0)]) (.node (6758659,2,[(2,1,0),(3,2,0),(375481,1,1434)]) (.node (41241467,2,[(2,1,0),(7,1,0),(47,1,0),(233,1,0),(269,1,0)]) .leaf .leaf) .leaf) (.node (127331,6,[(2,1,0),(5,1,0),(7,1,0),(17,1,0),(107,1,0)]) .leaf .leaf))))

private def certTree_s29 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (18156137,3,[(2,3,0),(17,2,0),(7853,1,0)]) (.node (10745389,6,[(2,2,0),(3,2,0),(298483,1,346)]) (.node (83003,2,[(2,1,0),(47,1,0),(883,1,0)]) (.node (175774693,2,[(2,2,0),(3,1,0),(307,1,0),(47713,1,0)]) (.node (2159959,3,[(2,1,0),(3,1,0),(19,1,0),(18947,1,0)]) .leaf .leaf) .leaf) (.node (125777,3,[(2,4,0),(7,1,0),(1123,1,0)]) (.node (459337,10,[(2,3,0),(3,1,0),(19139,1,0)]) .leaf .leaf) .leaf)) (.node (26946613,2,[(2,2,0),(3,2,0),(7,1,0),(11,1,0),(9721,1,0)]) (.node (5784221,2,[(2,2,0),(5,1,0),(13,1,0),(22247,1,0)]) (.node (34795679803,2,[(2,1,0),(3,1,0),(13,1,0),(103,1,0),(281,1,0),(15413,1,0)]) .leaf .leaf) .leaf) (.node (2024550107,2,[(2,1,0),(61,1,0),(89,1,0),(137,1,0),(1361,1,0)]) .leaf .leaf))) (.node (103083439,3,[(2,1,0),(3,1,0),(311,1,0),(55243,1,0)]) (.node (4008133,2,[(2,2,0),(3,2,0),(111337,1,730)]) (.node (212501,2,[(2,2,0),(5,5,0),(17,1,0)]) (.node (424483903,5,[(2,1,0),(3,4,0),(19,1,0),(137909,1,2266)]) .leaf .leaf) .leaf) (.node (145219,2,[(2,1,0),(3,1,0),(24203,1,0)]) .leaf .leaf)) (.node (609848711,19,[(2,1,0),(5,1,0),(2803,1,0),(21757,1,0)]) (.node (201907,2,[(2,1,0),(3,3,0),(3739,1,0)]) (.node (70191167,5,[(2,1,0),(643,1,0),(54581,1,0)]) .leaf .leaf) .leaf) (.node (577979,2,[(2,1,0),(288989,1,2010)]) .leaf .leaf))))

private def certTree_s30 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (31783758827,2,[(2,1,0),(43,1,0),(113,1,0),(3270607,1,186)]) (.node (24569339,2,[(2,1,0),(12284669,1,314)]) (.node (51094049,3,[(2,5,0),(193,1,0),(8273,1,0)]) (.node (50040348311,13,[(2,1,0),(5,1,0),(12011,1,0),(416621,1,1082)]) (.node (118373,2,[(2,2,0),(101,1,0),(293,1,0)]) .leaf .leaf) .leaf) (.node (469719077,2,[(2,2,0),(5653,1,0),(20773,1,0)]) (.node (2461053043,3,[(2,1,0),(3,2,0),(7,1,0),(17,1,0),(29,1,0),(39619,1,0)]) .leaf .leaf) .leaf)) (.node (147151,3,[(2,1,0),(3,3,0),(5,2,0),(109,1,0)]) (.node (141623,5,[(2,1,0),(13,2,0),(419,1,0)]) (.node (4389857567,5,[(2,1,0),(33751,1,0),(65033,1,0)]) .leaf .leaf) .leaf) (.node (1350467,2,[(2,1,0),(13,1,0),(51941,1,0)]) .leaf .leaf))) (.node (136951,3,[(2,1,0),(3,1,0),(5,2,0),(11,1,0),(83,1,0)]) (.node (10134811,3,[(2,1,0),(3,2,0),(5,1,0),(7,1,0),(16087,1,0)]) (.node (861070391,11,[(2,1,0),(5,1,0),(86107039,1,1210)]) (.node (4015756909,6,[(2,2,0),(3,2,0),(111548803,1,2234)]) .leaf .leaf) .leaf) (.node (268308617,3,[(2,3,0),(23,1,0),(337,1,0),(4327,1,0)]) .leaf .leaf)) (.node (1906807151,13,[(2,1,0),(5,2,0),(38136143,1,954)]) (.node (3845381,2,[(2,2,0),(5,1,0),(7,1,0),(11,2,0),(227,1,0)]) (.node (4416931669,7,[(2,2,0),(3,1,0),(368077639,1,2490)]) .leaf .leaf) .leaf) (.node (150571,7,[(2,1,0),(3,2,0),(5,1,0),(7,1,0),(239,1,0)]) .leaf .leaf))))

private def certTree_s31 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (248182339,3,[(2,1,0),(3,1,0),(67,1,0),(617369,1,250)]) (.node (743131,10,[(2,1,0),(3,2,0),(5,1,0),(23,1,0),(359,1,0)]) (.node (405917,2,[(2,2,0),(7,2,0),(19,1,0),(109,1,0)]) (.node (10857193,5,[(2,3,0),(3,1,0),(31,1,0),(14593,1,0)]) (.node (339079113829,2,[(2,2,0),(3,2,0),(7,1,0),(13,1,0),(103504003,1,2170)]) .leaf .leaf) .leaf) (.node (151201,17,[(2,5,0),(3,3,0),(5,2,0),(7,1,0)]) (.node (74356393,7,[(2,3,0),(3,1,0),(11,1,0),(281653,1,2682)]) .leaf .leaf) .leaf)) (.node (3810463,3,[(2,1,0),(3,1,0),(313,1,0),(2029,1,0)]) (.node (981568979,2,[(2,1,0),(13,1,0),(1723,1,0),(21911,1,0)]) (.node (94349,2,[(2,2,0),(103,1,0),(229,1,0)]) .leaf .leaf) .leaf) (.node (450101,2,[(2,2,0),(5,2,0),(7,1,0),(643,1,0)]) .leaf .leaf))) (.node (263827,7,[(2,1,0),(3,2,0),(14657,1,0)]) (.node (543313,5,[(2,4,0),(3,2,0),(7,3,0),(11,1,0)]) (.node (9759551,7,[(2,1,0),(5,2,0),(47,1,0),(4153,1,0)]) (.node (125664377,3,[(2,3,0),(15708047,1,2298)]) .leaf .leaf) .leaf) (.node (3955597,2,[(2,2,0),(3,1,0),(37,1,0),(59,1,0),(151,1,0)]) .leaf .leaf)) (.node (85427,2,[(2,1,0),(11,2,0),(353,1,0)]) (.node (25235543,5,[(2,1,0),(12617771,1,1530)]) (.node (14615593,5,[(2,3,0),(3,1,0),(37,1,0),(109,1,0),(151,1,0)]) .leaf .leaf) .leaf) (.node (31259531,2,[(2,1,0),(5,1,0),(23,1,0),(135911,1,2042)]) .leaf .leaf))))

private def certTree_s32 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (7437083,2,[(2,1,0),(1879,1,0),(1979,1,0)]) (.node (10896649,17,[(2,3,0),(3,1,0),(7,1,0),(37,1,0),(1753,1,0)]) (.node (92311,7,[(2,1,0),(3,1,0),(5,1,0),(17,1,0),(181,1,0)]) (.node (24870317,2,[(2,2,0),(19,1,0),(229,1,0),(1429,1,0)]) (.node (46485377,3,[(2,7,0),(7,1,0),(29,1,0),(1789,1,0)]) .leaf .leaf) .leaf) (.node (1730845460623,3,[(2,1,0),(3,1,0),(41,1,0),(8011,1,0),(878287,1,1536)]) (.node (5983183,6,[(2,1,0),(3,2,0),(332399,1,2560)]) .leaf .leaf) .leaf)) (.node (105843043,2,[(2,1,0),(3,2,0),(5880169,1,768)]) (.node (6859781,3,[(2,2,0),(5,1,0),(342989,1,1280)]) (.node (1182031,11,[(2,1,0),(3,1,0),(5,1,0),(31,2,0),(41,1,0)]) .leaf .leaf) .leaf) (.node (102679,3,[(2,1,0),(3,1,0),(109,1,0),(157,1,0)]) .leaf .leaf))) (.node (960497,3,[(2,4,0),(173,1,0),(347,1,0)]) (.node (44249201,6,[(2,4,0),(5,2,0),(110623,1,640)]) (.node (69222551,13,[(2,1,0),(5,2,0),(389,1,0),(3559,1,0)]) (.node (75864331,3,[(2,1,0),(3,3,0),(5,1,0),(280979,1,2176)]) .leaf .leaf) .leaf) (.node (232786951127,5,[(2,1,0),(199,1,0),(584891837,1,1664)]) (.node (5685763609,13,[(2,3,0),(3,2,0),(7,2,0),(83,1,0),(19417,1,0)]) .leaf .leaf) .leaf)) (.node (8399381,2,[(2,2,0),(5,1,0),(11,1,0),(73,1,0),(523,1,0)]) (.node (18042113,6,[(2,8,0),(11,1,0),(43,1,0),(149,1,0)]) (.node (769285901,2,[(2,2,0),(5,2,0),(29,1,0),(265271,1,2432)]) .leaf .leaf) .leaf) (.node (460660549,2,[(2,2,0),(3,1,0),(19,2,0),(43,1,0),(2473,1,0)]) .leaf .leaf))))

private def certTree_s33 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (131113,5,[(2,3,0),(3,3,0),(607,1,0)]) (.node (235307,2,[(2,1,0),(29,1,0),(4057,1,0)]) (.node (20448583,6,[(2,1,0),(3,1,0),(7,2,0),(11,1,0),(6323,1,0)]) (.node (187033183,3,[(2,1,0),(3,1,0),(7,1,0),(4453171,1,1088)]) (.node (3952391,7,[(2,1,0),(5,1,0),(13,1,0),(30403,1,0)]) .leaf .leaf) .leaf) (.node (551545369,13,[(2,3,0),(3,1,0),(11,1,0),(73,1,0),(28619,1,0)]) (.node (94575917,2,[(2,2,0),(31,1,0),(821,1,0),(929,1,0)]) .leaf .leaf) .leaf)) (.node (354079541,2,[(2,2,0),(5,1,0),(17703977,1,832)]) (.node (36231600191,13,[(2,1,0),(5,1,0),(113,1,0),(233,1,0),(241,1,0),(571,1,0)]) (.node (116273327,7,[(2,1,0),(13,1,0),(23,1,0),(127,1,0),(1531,1,0)]) .leaf .leaf) .leaf) (.node (2548735249,13,[(2,4,0),(3,1,0),(23,1,0),(2308637,1,1856)]) .leaf .leaf))) (.node (24423439,3,[(2,1,0),(3,1,0),(13,1,0),(521,1,0),(601,1,0)]) (.node (262083763,2,[(2,1,0),(3,5,0),(539267,1,704)]) (.node (99099043,3,[(2,1,0),(3,1,0),(7,1,0),(23,1,0),(102587,1,1216)]) (.node (76309643147,2,[(2,1,0),(11,1,0),(17,1,0),(2719,1,0),(75041,1,0)]) .leaf .leaf) .leaf) (.node (621113,3,[(2,3,0),(17,1,0),(4567,1,0)]) .leaf .leaf)) (.node (32604241,7,[(2,4,0),(3,1,0),(5,1,0),(135851,1,960)]) (.node (974009,3,[(2,3,0),(7,1,0),(17393,1,0)]) (.node (239463923,2,[(2,1,0),(3023,1,0),(39607,1,0)]) .leaf .leaf) .leaf) (.node (228935621,2,[(2,2,0),(5,1,0),(31,1,0),(53,1,0),(6967,1,0)]) .leaf .leaf))))

private def certTree_s34 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (201791,7,[(2,1,0),(5,1,0),(17,1,0),(1187,1,0)]) (.node (14956556569,23,[(2,3,0),(3,1,0),(2083,1,0),(299179,1,288)]) (.node (186419,2,[(2,1,0),(83,1,0),(1123,1,0)]) (.node (3309356023,29,[(2,1,0),(3,1,0),(7,2,0),(1787,1,0),(6299,1,0)]) (.node (15430608829,2,[(2,2,0),(3,2,0),(23,1,0),(18636001,1,2080)]) .leaf .leaf) .leaf) (.node (1759299163,3,[(2,1,0),(3,1,0),(17,1,0),(37,2,0),(43,1,0),(293,1,0)]) (.node (178810631,17,[(2,1,0),(5,1,0),(3323,1,0),(5381,1,0)]) .leaf .leaf) .leaf)) (.node (225769,7,[(2,3,0),(3,1,0),(23,1,0),(409,1,0)]) (.node (97022657,3,[(2,6,0),(1515979,1,1312)]) (.node (87208027,2,[(2,1,0),(3,1,0),(1733,1,0),(8387,1,0)]) .leaf .leaf) .leaf) (.node (233939,2,[(2,1,0),(116969,1,1824)]) .leaf .leaf))) (.node (189430141,2,[(2,2,0),(3,1,0),(5,1,0),(1303,1,0),(2423,1,0)]) (.node (627302321,3,[(2,4,0),(5,1,0),(151,1,0),(51929,1,0)]) (.node (186917,2,[(2,2,0),(83,1,0),(563,1,0)]) (.node (50013421,10,[(2,2,0),(3,1,0),(5,1,0),(833557,1,2208)]) .leaf .leaf) .leaf) (.node (2052996137,3,[(2,3,0),(256624517,1,1696)]) (.node (33779419,2,[(2,1,0),(3,1,0),(641,1,0),(8783,1,0)]) .leaf .leaf) .leaf)) (.node (47389631,7,[(2,1,0),(5,1,0),(47,1,0),(100829,1,928)]) (.node (87223,3,[(2,1,0),(3,1,0),(14537,1,0)]) (.node (1288967,5,[(2,1,0),(7,1,0),(23,1,0),(4003,1,0)]) .leaf .leaf) .leaf) (.node (2066157343,3,[(2,1,0),(3,3,0),(38262173,1,1952)]) .leaf .leaf))))

private def certTree_s35 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1297399,3,[(2,1,0),(3,1,0),(216233,1,224)]) (.node (2927597,2,[(2,2,0),(7,1,0),(19,1,0),(5503,1,0)]) (.node (130690789,2,[(2,2,0),(3,1,0),(677,1,0),(16087,1,0)]) (.node (3090804317,2,[(2,2,0),(772701079,1,1120)]) (.node (34164259,2,[(2,1,0),(3,1,0),(5694043,1,2144)]) .leaf .leaf) .leaf) (.node (712462997,2,[(2,2,0),(7,1,0),(17,1,0),(23,1,0),(59,1,0),(1103,1,0)]) (.node (1017610211,2,[(2,1,0),(5,1,0),(101761021,1,2656)]) .leaf .leaf) .leaf)) (.node (6210221,2,[(2,2,0),(5,1,0),(310511,1,864)]) (.node (91127,5,[(2,1,0),(7,1,0),(23,1,0),(283,1,0)]) (.node (1458781813,5,[(2,2,0),(3,4,0),(4502413,1,2400)]) .leaf .leaf) .leaf) (.node (564227,2,[(2,1,0),(13,1,0),(21701,1,0)]) .leaf .leaf))) (.node (38056633,10,[(2,3,0),(3,1,0),(409,1,0),(3877,1,0)]) (.node (20160251,2,[(2,1,0),(5,3,0),(11,1,0),(7331,1,0)]) (.node (616409,3,[(2,3,0),(13,1,0),(5927,1,0)]) (.node (281539,2,[(2,1,0),(3,2,0),(15641,1,0)]) .leaf .leaf) .leaf) (.node (1441049,3,[(2,3,0),(7,1,0),(25733,1,0)]) .leaf .leaf)) (.node (33097187,2,[(2,1,0),(43,1,0),(384851,1,992)]) (.node (254307047,5,[(2,1,0),(7,1,0),(17,1,0),(1068517,1,1504)]) (.node (4486186511,17,[(2,1,0),(5,1,0),(13,1,0),(89,1,0),(387743,1,2528)]) .leaf .leaf) .leaf) (.node (99788388059,2,[(2,1,0),(3011,1,0),(16570639,1,2016)]) .leaf .leaf))))

private def certTree_s36 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (12652333,22,[(2,2,0),(3,1,0),(7,1,0),(11,1,0),(13693,1,0)]) (.node (196586711833,5,[(2,3,0),(3,1,0),(7,1,0),(1170158999,1,272)]) (.node (3360984943,3,[(2,1,0),(3,1,0),(7,1,0),(80023451,1,528)]) (.node (402243223,5,[(2,1,0),(3,1,0),(17,1,0),(103,1,0),(38287,1,0)]) (.node (204404479,13,[(2,1,0),(3,1,0),(34067413,1,2064)]) .leaf .leaf) .leaf) (.node (24720979,2,[(2,1,0),(3,1,0),(4120163,1,1552)]) (.node (92121859,2,[(2,1,0),(3,2,0),(1091,1,0),(4691,1,0)]) .leaf .leaf) .leaf)) (.node (5438359,3,[(2,1,0),(3,2,0),(431,1,0),(701,1,0)]) (.node (229469,2,[(2,2,0),(57367,1,0)]) (.node (7879513,5,[(2,3,0),(3,1,0),(569,1,0),(577,1,0)]) .leaf .leaf) .leaf) (.node (1433413,2,[(2,2,0),(3,2,0),(29,1,0),(1373,1,0)]) .leaf .leaf))) (.node (67831721,3,[(2,3,0),(5,1,0),(11,1,0),(31,1,0),(4973,1,0)]) (.node (2198513,3,[(2,4,0),(313,1,0),(439,1,0)]) (.node (811452251,2,[(2,1,0),(5,3,0),(7,3,0),(9463,1,0)]) (.node (17903778469,19,[(2,2,0),(3,1,0),(953,1,0),(1565563,1,2192)]) .leaf .leaf) .leaf) (.node (167269,6,[(2,2,0),(3,1,0),(53,1,0),(263,1,0)]) (.node (322669681,7,[(2,4,0),(3,1,0),(5,1,0),(1344457,1,2704)]) .leaf .leaf) .leaf)) (.node (5494481,3,[(2,4,0),(5,1,0),(173,1,0),(397,1,0)]) (.node (1162279,12,[(2,1,0),(3,2,0),(13,1,0),(4967,1,0)]) (.node (27899021387,2,[(2,1,0),(347,1,0),(1571,1,0),(25589,1,0)]) .leaf .leaf) .leaf) (.node (163507573,2,[(2,2,0),(3,4,0),(61,1,0),(8273,1,0)]) .leaf .leaf))))

private def certTree_s37 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1095613,2,[(2,2,0),(3,1,0),(7,1,0),(13043,1,0)]) (.node (32205739,2,[(2,1,0),(3,1,0),(5367623,1,336)]) (.node (10903337,5,[(2,3,0),(157,1,0),(8681,1,0)]) (.node (3512053,11,[(2,2,0),(3,3,0),(31,1,0),(1049,1,0)]) (.node (1217451973,6,[(2,2,0),(3,1,0),(11,1,0),(127,1,0),(72623,1,0)]) .leaf .leaf) .leaf) (.node (304781927,5,[(2,1,0),(19,1,0),(8020577,1,1616)]) (.node (872966443,2,[(2,1,0),(3,1,0),(71,1,0),(587,1,0),(3491,1,0)]) .leaf .leaf) .leaf)) (.node (8180693,2,[(2,2,0),(13,1,0),(157321,1,848)]) (.node (167411906269,6,[(2,2,0),(3,1,0),(13950992189,1,1360)]) (.node (177848602541,2,[(2,2,0),(5,1,0),(7,1,0),(47,1,0),(227,1,0),(119069,1,2384)]) .leaf .leaf) .leaf) (.node (432390611,2,[(2,1,0),(5,1,0),(179,1,0),(241559,1,1872)]) .leaf .leaf))) (.node (1690097,3,[(2,4,0),(73,1,0),(1447,1,0)]) (.node (95374847,5,[(2,1,0),(7,1,0),(263,1,0),(25903,1,0)]) (.node (4735151,11,[(2,1,0),(5,2,0),(7,1,0),(83,1,0),(163,1,0)]) (.node (300198653,2,[(2,2,0),(13,1,0),(43,1,0),(134257,1,2256)]) .leaf .leaf) .leaf) (.node (56355253,2,[(2,2,0),(3,1,0),(4696271,1,1744)]) .leaf .leaf)) (.node (2801691043,2,[(2,1,0),(3,1,0),(23,1,0),(1723,1,0),(11783,1,0)]) (.node (42749027,2,[(2,1,0),(21374513,1,1488)]) (.node (1350509,2,[(2,2,0),(337627,1,2512)]) .leaf .leaf) .leaf) (.node (2369197,2,[(2,2,0),(3,3,0),(21937,1,0)]) .leaf .leaf))))

private def certTree_s38 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (91099,2,[(2,1,0),(3,3,0),(7,1,0),(241,1,0)]) (.node (184003,2,[(2,1,0),(3,1,0),(7,1,0),(13,1,0),(337,1,0)]) (.node (286151233,5,[(2,6,0),(3,1,0),(1490371,1,560)]) (.node (12699413,2,[(2,2,0),(11,1,0),(349,1,0),(827,1,0)]) (.node (138910063,3,[(2,1,0),(3,1,0),(37,1,0),(521,1,0),(1201,1,0)]) .leaf .leaf) .leaf) (.node (118222507849,7,[(2,3,0),(3,1,0),(4925937827,1,1584)]) (.node (13476523,3,[(2,1,0),(3,1,0),(53,1,0),(42379,1,0)]) .leaf .leaf) .leaf)) (.node (171553,5,[(2,5,0),(3,1,0),(1787,1,0)]) (.node (786959,17,[(2,1,0),(393479,1,1328)]) (.node (195967,5,[(2,1,0),(3,3,0),(19,1,0),(191,1,0)]) .leaf .leaf) .leaf) (.node (7472046851,2,[(2,1,0),(5,2,0),(149440937,1,1840)]) .leaf .leaf))) (.node (7711841,3,[(2,5,0),(5,1,0),(157,1,0),(307,1,0)]) (.node (314423,5,[(2,1,0),(157211,1,688)]) (.node (102229,2,[(2,2,0),(3,1,0),(7,1,0),(1217,1,0)]) (.node (1405421,2,[(2,2,0),(5,1,0),(70271,1,0)]) .leaf .leaf) .leaf) (.node (5655109,2,[(2,2,0),(3,1,0),(471259,1,1712)]) .leaf .leaf)) (.node (733387,3,[(2,1,0),(3,1,0),(122231,1,944)]) (.node (692163737,3,[(2,3,0),(11,1,0),(37,1,0),(47,1,0),(4523,1,0)]) (.node (206986061,3,[(2,2,0),(5,1,0),(10349303,1,2480)]) .leaf .leaf) .leaf) (.node (82664717,2,[(2,2,0),(20666179,1,1968)]) .leaf .leaf))))

private def certTree_s39 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (56776339,2,[(2,1,0),(3,2,0),(3154241,1,240)]) (.node (118157323,3,[(2,1,0),(3,1,0),(19692887,1,368)]) (.node (24720889,13,[(2,3,0),(3,1,0),(31,1,0),(149,1,0),(223,1,0)]) (.node (81484557587,2,[(2,1,0),(4583,1,0),(8889871,1,1136)]) (.node (902041333,2,[(2,2,0),(3,1,0),(6163,1,0),(12197,1,0)]) .leaf .leaf) .leaf) (.node (98129,3,[(2,4,0),(6133,1,0)]) (.node (9784669,2,[(2,2,0),(3,1,0),(815389,1,2672)]) .leaf .leaf) .leaf)) (.node (153710593,5,[(2,12,0),(3,1,0),(7,1,0),(1787,1,0)]) (.node (566916349,2,[(2,2,0),(3,1,0),(41,1,0),(577,1,0),(1997,1,0)]) (.node (299473,5,[(2,4,0),(3,1,0),(17,1,0),(367,1,0)]) .leaf .leaf) .leaf) (.node (2140603,2,[(2,1,0),(3,1,0),(197,1,0),(1811,1,0)]) .leaf .leaf))) (.node (102414439,3,[(2,1,0),(3,2,0),(7,1,0),(109,1,0),(7457,1,0)]) (.node (43888073,3,[(2,3,0),(5486009,1,752)]) (.node (477329,3,[(2,4,0),(29833,1,0)]) (.node (5553893,2,[(2,2,0),(1388473,1,2288)]) .leaf .leaf) .leaf) (.node (487429,2,[(2,2,0),(3,1,0),(151,1,0),(269,1,0)]) .leaf .leaf)) (.node (379236761,3,[(2,3,0),(5,1,0),(7,1,0),(173,1,0),(7829,1,0)]) (.node (97515853,5,[(2,2,0),(3,1,0),(7,1,0),(1160903,1,1520)]) (.node (1304726833,5,[(2,4,0),(3,3,0),(3020201,1,2544)]) .leaf .leaf) .leaf) (.node (18473051,10,[(2,1,0),(5,2,0),(17,1,0),(103,1,0),(211,1,0)]) .leaf .leaf))))

private def certTree_s40 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (162247840639,11,[(2,1,0),(3,1,0),(13,1,0),(37,1,0),(373,1,0),(150721,1,136)]) (.node (2077080851,2,[(2,1,0),(5,2,0),(13,1,0),(557,1,0),(5737,1,0)]) (.node (19035859,2,[(2,1,0),(3,1,0),(23,1,0),(137941,1,520)]) (.node (223981361,3,[(2,4,0),(5,1,0),(23,1,0),(41,1,0),(2969,1,0)]) (.node (3215343641,6,[(2,3,0),(5,1,0),(83,1,0),(347,1,0),(2791,1,0)]) .leaf .leaf) .leaf) (.node (1656652841,3,[(2,3,0),(5,1,0),(29,1,0),(257,1,0),(5557,1,0)]) (.node (814531811,2,[(2,1,0),(5,1,0),(73,1,0),(419,1,0),(2663,1,0)]) .leaf .leaf) .leaf)) (.node (9160595863,3,[(2,1,0),(3,1,0),(11,1,0),(1499,1,0),(92593,1,776)]) (.node (285553,5,[(2,4,0),(3,3,0),(661,1,0)]) (.node (17510170723,2,[(2,1,0),(3,1,0),(11,1,0),(2389,1,0),(111053,1,2312)]) .leaf .leaf) .leaf) (.node (74046227,2,[(2,1,0),(79,1,0),(468647,1,1800)]) .leaf .leaf))) (.node (1121539,23,[(2,1,0),(3,1,0),(11,1,0),(16993,1,0)]) (.node (1191457879,3,[(2,1,0),(3,1,0),(13,1,0),(15275101,1,648)]) (.node (796481339,2,[(2,1,0),(1831,1,0),(217499,1,1160)]) (.node (34451003,2,[(2,1,0),(17225501,1,2184)]) .leaf .leaf) .leaf) (.node (1178591,7,[(2,1,0),(5,1,0),(7,1,0),(113,1,0),(149,1,0)]) (.node (17552317,5,[(2,2,0),(3,1,0),(1462693,1,2696)]) .leaf .leaf) .leaf)) (.node (578402719,6,[(2,1,0),(3,1,0),(43,1,0),(503,1,0),(4457,1,0)]) (.node (2927713,5,[(2,5,0),(3,1,0),(30497,1,0)]) (.node (3591485141,3,[(2,2,0),(5,1,0),(97,1,0),(137,1,0),(13513,1,0)]) .leaf .leaf) .leaf) (.node (513203891,2,[(2,1,0),(5,1,0),(2789,1,0),(18401,1,0)]) .leaf .leaf))))

private def certTree_s41 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1420921,7,[(2,3,0),(3,2,0),(5,1,0),(3947,1,0)]) (.node (302581,6,[(2,2,0),(3,2,0),(5,1,0),(41,2,0)]) (.node (28307389933,14,[(2,2,0),(3,2,0),(19,1,0),(23,1,0),(467,1,0),(3853,1,0)]) (.node (119299,2,[(2,1,0),(3,1,0),(59,1,0),(337,1,0)]) (.node (123833,3,[(2,3,0),(23,1,0),(673,1,0)]) .leaf .leaf) .leaf) (.node (85909,2,[(2,2,0),(3,1,0),(7159,1,0)]) (.node (262131073,15,[(2,7,0),(3,1,0),(7,1,0),(113,1,0),(863,1,0)]) .leaf .leaf) .leaf)) (.node (884501,2,[(2,2,0),(5,3,0),(29,1,0),(61,1,0)]) (.node (8462479,6,[(2,1,0),(3,1,0),(1410413,1,1352)]) (.node (877117,2,[(2,2,0),(3,1,0),(19,1,0),(3847,1,0)]) .leaf .leaf) .leaf) (.node (345216583,3,[(2,1,0),(3,2,0),(89,1,0),(113,1,0),(1907,1,0)]) .leaf .leaf))) (.node (5477959,3,[(2,1,0),(3,2,0),(304331,1,456)]) (.node (304048993,5,[(2,5,0),(3,1,0),(13,1,0),(29,1,0),(31,1,0),(271,1,0)]) (.node (2921629,2,[(2,2,0),(3,1,0),(243469,1,1224)]) (.node (1793173,2,[(2,2,0),(3,1,0),(23,1,0),(73,1,0),(89,1,0)]) .leaf .leaf) .leaf) (.node (137054039,11,[(2,1,0),(11,2,0),(31,1,0),(18269,1,0)]) .leaf .leaf)) (.node (345327971,2,[(2,1,0),(5,1,0),(13,1,0),(17,1,0),(156257,1,968)]) (.node (46305015103,5,[(2,1,0),(3,2,0),(19,1,0),(577,1,0),(234653,1,1480)]) (.node (6848953,5,[(2,3,0),(3,1,0),(11,1,0),(25943,1,0)]) .leaf .leaf) .leaf) (.node (1289621,2,[(2,2,0),(5,1,0),(17,1,0),(3793,1,0)]) .leaf .leaf))))

private def certTree_s42 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (94309,6,[(2,2,0),(3,1,0),(29,1,0),(271,1,0)]) (.node (351733,5,[(2,2,0),(3,1,0),(29311,1,0)]) (.node (6002629,2,[(2,2,0),(3,1,0),(43,1,0),(11633,1,0)]) (.node (1493449,7,[(2,3,0),(3,1,0),(11,1,0),(5657,1,0)]) (.node (23984047,6,[(2,1,0),(3,3,0),(503,1,0),(883,1,0)]) .leaf .leaf) .leaf) (.node (16740737413,15,[(2,2,0),(3,1,0),(7,1,0),(857,1,0),(232549,1,1576)]) (.node (70446329,3,[(2,3,0),(53,1,0),(166147,1,2600)]) .leaf .leaf) .leaf)) (.node (46362649,13,[(2,3,0),(3,1,0),(29,2,0),(2297,1,0)]) (.node (209815367,5,[(2,1,0),(19,2,0),(71,1,0),(4093,1,0)]) (.node (4832207,5,[(2,1,0),(2416103,1,2344)]) .leaf .leaf) .leaf) (.node (172643,2,[(2,1,0),(37,1,0),(2333,1,0)]) .leaf .leaf))) (.node (1416223,3,[(2,1,0),(3,2,0),(19,1,0),(41,1,0),(101,1,0)]) (.node (232457,3,[(2,3,0),(7,2,0),(593,1,0)]) (.node (105701,3,[(2,2,0),(5,2,0),(7,1,0),(151,1,0)]) (.node (1044739,2,[(2,1,0),(3,4,0),(6449,1,0)]) .leaf .leaf) .leaf) (.node (361508778343,3,[(2,1,0),(3,2,0),(139,1,0),(144487921,1,1704)]) (.node (37369063,3,[(2,1,0),(3,2,0),(2076059,1,2728)]) .leaf .leaf) .leaf)) (.node (328189663,3,[(2,1,0),(3,2,0),(18232759,1,936)]) (.node (52374347,2,[(2,1,0),(263,1,0),(99571,1,1448)]) (.node (563351,17,[(2,1,0),(5,2,0),(19,1,0),(593,1,0)]) .leaf .leaf) .leaf) (.node (61484658071,7,[(2,1,0),(5,1,0),(11,2,0),(73,1,0),(696079,1,1960)]) .leaf .leaf))))

private def certTree_s43 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (2142671747,2,[(2,1,0),(1071335873,1,232)]) (.node (5722649,3,[(2,3,0),(19,1,0),(37649,1,0)]) (.node (63773497,13,[(2,3,0),(3,2,0),(37,2,0),(647,1,0)]) (.node (824838437,3,[(2,2,0),(17,1,0),(157,1,0),(77261,1,0)]) (.node (1600240153,5,[(2,3,0),(3,1,0),(7,1,0),(1013,1,0),(9403,1,0)]) .leaf .leaf) .leaf) (.node (56580677,2,[(2,2,0),(2833,1,0),(4993,1,0)]) (.node (2219209,7,[(2,3,0),(3,1,0),(92467,1,2664)]) .leaf .leaf) .leaf)) (.node (214519,3,[(2,1,0),(3,1,0),(35753,1,0)]) (.node (53509397,2,[(2,2,0),(19,1,0),(101,1,0),(6971,1,0)]) (.node (81222720611,2,[(2,1,0),(5,1,0),(61,1,0),(133152001,1,2408)]) .leaf .leaf) .leaf) (.node (3087283,3,[(2,1,0),(3,1,0),(11,1,0),(29,1,0),(1613,1,0)]) .leaf .leaf))) (.node (2705141,2,[(2,2,0),(5,1,0),(135257,1,488)]) (.node (15132253,2,[(2,2,0),(3,1,0),(23,1,0),(109,1,0),(503,1,0)]) (.node (99409,11,[(2,4,0),(3,1,0),(19,1,0),(109,1,0)]) (.node (324360319,6,[(2,1,0),(3,1,0),(53,1,0),(1020001,1,2280)]) .leaf .leaf) .leaf) (.node (616783,3,[(2,1,0),(3,1,0),(102797,1,1768)]) .leaf .leaf)) (.node (317411,2,[(2,1,0),(5,1,0),(31741,1,0)]) (.node (4507339,3,[(2,1,0),(3,1,0),(11,1,0),(31,1,0),(2203,1,0)]) (.node (6362953,5,[(2,3,0),(3,1,0),(265123,1,2536)]) .leaf .leaf) .leaf) (.node (428843,2,[(2,1,0),(17,1,0),(12613,1,0)]) .leaf .leaf))))

private def certTree_s44 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (184172173,2,[(2,2,0),(3,1,0),(613,1,0),(25037,1,0)]) (.node (360696223,5,[(2,1,0),(3,2,0),(31,1,0),(373,1,0),(1733,1,0)]) (.node (38353331,2,[(2,1,0),(5,1,0),(113,1,0),(33941,1,0)]) (.node (3759883,3,[(2,1,0),(3,1,0),(7,1,0),(89521,1,1048)]) (.node (2705792051,2,[(2,1,0),(5,2,0),(13,1,0),(4162757,1,2072)]) .leaf .leaf) .leaf) (.node (150991,3,[(2,1,0),(3,1,0),(5,1,0),(7,1,0),(719,1,0)]) (.node (96786497,3,[(2,6,0),(1512289,1,2584)]) .leaf .leaf) .leaf)) (.node (3924497,3,[(2,4,0),(61,1,0),(4021,1,0)]) (.node (6848869,2,[(2,2,0),(3,1,0),(13,1,0),(43,1,0),(1021,1,0)]) (.node (565273,5,[(2,3,0),(3,3,0),(2617,1,0)]) .leaf .leaf) .leaf) (.node (25258745357,2,[(2,2,0),(13,1,0),(13789,1,0),(35227,1,0)]) .leaf .leaf))) (.node (12482201,3,[(2,3,0),(5,2,0),(139,1,0),(449,1,0)]) (.node (3258163,2,[(2,1,0),(3,2,0),(31,1,0),(5839,1,0)]) (.node (1152149,2,[(2,2,0),(113,1,0),(2549,1,0)]) (.node (30217247,5,[(2,1,0),(29,1,0),(41,1,0),(97,1,0),(131,1,0)]) .leaf .leaf) .leaf) (.node (1591854581,3,[(2,2,0),(5,1,0),(19,1,0),(4189091,1,1688)]) (.node (98505887,5,[(2,1,0),(1607,1,0),(30649,1,0)]) .leaf .leaf) .leaf)) (.node (533573,2,[(2,2,0),(13,1,0),(31,1,0),(331,1,0)]) (.node (471280813,6,[(2,2,0),(3,1,0),(3187,1,0),(12323,1,0)]) (.node (130508471,7,[(2,1,0),(5,1,0),(13050847,1,2456)]) .leaf .leaf) .leaf) (.node (17372449,7,[(2,5,0),(3,3,0),(20107,1,0)]) .leaf .leaf))))

private def certTree_s45 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (175631,7,[(2,1,0),(5,1,0),(7,1,0),(13,1,0),(193,1,0)]) (.node (10745387,2,[(2,1,0),(211,1,0),(25463,1,0)]) (.node (147865651,2,[(2,1,0),(3,1,0),(5,2,0),(67,1,0),(14713,1,0)]) (.node (114725659,2,[(2,1,0),(3,1,0),(19120943,1,1112)]) (.node (2754299,2,[(2,1,0),(41,1,0),(33589,1,0)]) .leaf .leaf) .leaf) (.node (192654641,3,[(2,4,0),(5,1,0),(1321,1,0),(1823,1,0)]) (.node (536321881,22,[(2,3,0),(3,2,0),(5,1,0),(1489783,1,2648)]) .leaf .leaf) .leaf)) (.node (2694661,10,[(2,2,0),(3,1,0),(5,1,0),(97,1,0),(463,1,0)]) (.node (156325229,2,[(2,2,0),(39081307,1,1368)]) (.node (108533,2,[(2,2,0),(43,1,0),(631,1,0)]) .leaf .leaf) .leaf) (.node (1643491,10,[(2,1,0),(3,4,0),(5,1,0),(2029,1,0)]) .leaf .leaf))) (.node (7260914833,5,[(2,4,0),(3,1,0),(409,1,0),(369851,1,472)]) (.node (4008131,2,[(2,1,0),(5,1,0),(7,1,0),(57259,1,0)]) (.node (103115486053,2,[(2,2,0),(3,5,0),(106085891,1,1240)]) (.node (424483901,10,[(2,2,0),(5,2,0),(311,1,0),(13649,1,0)]) .leaf .leaf) .leaf) (.node (3187703,5,[(2,1,0),(7,1,0),(227693,1,1752)]) .leaf .leaf)) (.node (87818214383,5,[(2,1,0),(23,1,0),(3329,1,0),(573473,1,984)]) (.node (98089391,11,[(2,1,0),(5,1,0),(7,1,0),(509,1,0),(2753,1,0)]) (.node (188101517,2,[(2,2,0),(173,1,0),(229,1,0),(1187,1,0)]) .leaf .leaf) .leaf) (.node (2174356997,2,[(2,2,0),(7,1,0),(77655607,1,2008)]) .leaf .leaf))))

private def certTree_s46 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (12496249,7,[(2,3,0),(3,3,0),(57853,1,0)]) (.node (2358656591,7,[(2,1,0),(5,1,0),(149,1,0),(1582991,1,312)]) (.node (331027,3,[(2,1,0),(3,1,0),(55171,1,0)]) (.node (61199521,14,[(2,5,0),(3,1,0),(5,1,0),(59,1,0),(2161,1,0)]) (.node (203518969,14,[(2,3,0),(3,1,0),(17,1,0),(31,1,0),(16091,1,0)]) .leaf .leaf) .leaf) (.node (576757,6,[(2,2,0),(3,2,0),(37,1,0),(433,1,0)]) (.node (30763163,2,[(2,1,0),(97,1,0),(158573,1,2616)]) .leaf .leaf) .leaf)) (.node (255616217,3,[(2,3,0),(17,1,0),(73,1,0),(25747,1,0)]) (.node (68940017,3,[(2,4,0),(23,1,0),(187337,1,1336)]) (.node (1065696341,2,[(2,2,0),(5,1,0),(17,1,0),(73,1,0),(42937,1,0)]) .leaf .leaf) .leaf) (.node (244047071,7,[(2,1,0),(5,1,0),(17,1,0),(1435571,1,1848)]) .leaf .leaf))) (.node (8272609,13,[(2,5,0),(3,1,0),(17,1,0),(37,1,0),(137,1,0)]) (.node (58629749,2,[(2,2,0),(14657437,1,696)]) (.node (14351173,2,[(2,2,0),(3,1,0),(11,1,0),(23,1,0),(29,1,0),(163,1,0)]) (.node (18591467,2,[(2,1,0),(379,1,0),(24527,1,0)]) .leaf .leaf) .leaf) (.node (290089199,7,[(2,1,0),(7,1,0),(107,1,0),(197,1,0),(983,1,0)]) .leaf .leaf)) (.node (466651,2,[(2,1,0),(3,2,0),(5,2,0),(17,1,0),(61,1,0)]) (.node (663269,2,[(2,2,0),(165817,1,1464)]) (.node (61346273,3,[(2,5,0),(13,1,0),(31,1,0),(67,1,0),(71,1,0)]) .leaf .leaf) .leaf) (.node (610386611,2,[(2,1,0),(5,1,0),(307,1,0),(198823,1,1976)]) .leaf .leaf))))

private def certTree_s47 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (2640709,10,[(2,2,0),(3,3,0),(7,2,0),(499,1,0)]) (.node (614743,3,[(2,1,0),(3,1,0),(29,1,0),(3533,1,0)]) (.node (32913269,2,[(2,2,0),(59,1,0),(89,1,0),(1567,1,0)]) (.node (1085719,3,[(2,1,0),(3,1,0),(59,1,0),(3067,1,0)]) (.node (339079113827,2,[(2,1,0),(13901,1,0),(12196213,1,2168)]) .leaf .leaf) .leaf) (.node (207241,13,[(2,3,0),(3,1,0),(5,1,0),(11,1,0),(157,1,0)]) (.node (74356391,7,[(2,1,0),(5,1,0),(7435639,1,2680)]) .leaf .leaf) .leaf)) (.node (190523,2,[(2,1,0),(95261,1,888)]) (.node (22905977,3,[(2,3,0),(23,1,0),(124489,1,1400)]) (.node (530249,3,[(2,3,0),(79,1,0),(839,1,0)]) .leaf .leaf) .leaf) (.node (540121,17,[(2,3,0),(3,1,0),(5,1,0),(7,1,0),(643,1,0)]) .leaf .leaf))) (.node (1364327,5,[(2,1,0),(53,1,0),(61,1,0),(211,1,0)]) (.node (46717339,2,[(2,1,0),(3,1,0),(61,1,0),(127643,1,760)]) (.node (8952239,7,[(2,1,0),(61,1,0),(73379,1,0)]) (.node (7854023,5,[(2,1,0),(11,1,0),(79,1,0),(4519,1,0)]) .leaf .leaf) .leaf) (.node (268013,2,[(2,2,0),(67003,1,0)]) .leaf .leaf)) (.node (2128742831,13,[(2,1,0),(5,1,0),(37,1,0),(2099,1,0),(2741,1,0)]) (.node (151413257,3,[(2,3,0),(139,1,0),(136163,1,1528)]) (.node (37589443,2,[(2,1,0),(3,1,0),(11,1,0),(239,1,0),(2383,1,0)]) .leaf .leaf) .leaf) (.node (185695339,2,[(2,1,0),(3,1,0),(30949223,1,2040)]) .leaf .leaf))))

private def certTree_s48 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (87887,5,[(2,1,0),(43943,1,0)]) (.node (90197,2,[(2,2,0),(22549,1,0)]) (.node (223841,3,[(2,5,0),(5,1,0),(1399,1,0)]) (.node (448380701,3,[(2,2,0),(5,2,0),(4483807,1,1028)]) (.node (1650937,5,[(2,3,0),(3,1,0),(7,1,0),(31,1,0),(317,1,0)]) .leaf .leaf) .leaf) (.node (656897029,2,[(2,2,0),(3,1,0),(54741419,1,1540)]) (.node (1198613837,2,[(2,2,0),(7,1,0),(1123,1,0),(38119,1,0)]) .leaf .leaf) .leaf)) (.node (104471,11,[(2,1,0),(5,1,0),(31,1,0),(337,1,0)]) (.node (67683689,3,[(2,3,0),(569,1,0),(14869,1,0)]) (.node (8483383,3,[(2,1,0),(3,2,0),(471299,1,2308)]) .leaf .leaf) .leaf) (.node (1149221,2,[(2,2,0),(5,1,0),(37,1,0),(1553,1,0)]) .leaf .leaf))) (.node (1882469,2,[(2,2,0),(7,1,0),(67231,1,0)]) (.node (178569823,3,[(2,1,0),(3,1,0),(97,1,0),(306821,1,644)]) (.node (284269,2,[(2,2,0),(3,1,0),(23689,1,0)]) (.node (335897279,7,[(2,1,0),(3529,1,0),(47591,1,0)]) .leaf .leaf) .leaf) (.node (232786951129,13,[(2,3,0),(3,2,0),(31,1,0),(104295229,1,1668)]) (.node (1522111,29,[(2,1,0),(3,1,0),(5,1,0),(113,1,0),(449,1,0)]) .leaf .leaf) .leaf)) (.node (28494377,3,[(2,3,0),(19,1,0),(187463,1,900)]) (.node (36084229,2,[(2,2,0),(3,1,0),(3007019,1,1412)]) (.node (95801,3,[(2,3,0),(5,2,0),(479,1,0)]) .leaf .leaf) .leaf) (.node (624331,10,[(2,1,0),(3,2,0),(5,1,0),(7,1,0),(991,1,0)]) .leaf .leaf))))

private def certTree_s49 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (10425229,2,[(2,2,0),(3,1,0),(11,1,0),(78979,1,0)]) (.node (161627,2,[(2,1,0),(211,1,0),(383,1,0)]) (.node (179131481,6,[(2,3,0),(5,1,0),(11,1,0),(443,1,0),(919,1,0)]) (.node (37813031,7,[(2,1,0),(5,1,0),(3781303,1,1092)]) (.node (1173313733,2,[(2,2,0),(2309,1,0),(127037,1,2116)]) .leaf .leaf) .leaf) (.node (204318677,2,[(2,2,0),(887,1,0),(57587,1,0)]) (.node (602260909,2,[(2,2,0),(3,1,0),(59,1,0),(71,1,0),(11981,1,0)]) .leaf .leaf) .leaf)) (.node (291316691,7,[(2,1,0),(5,1,0),(7,1,0),(4161667,1,836)]) (.node (28697651,2,[(2,1,0),(5,2,0),(573953,1,1348)]) (.node (862919,13,[(2,1,0),(7,1,0),(61637,1,0)]) .leaf .leaf) .leaf) (.node (1179167051,2,[(2,1,0),(5,2,0),(4057,1,0),(5813,1,0)]) .leaf .leaf))) (.node (109663,11,[(2,1,0),(3,1,0),(7,2,0),(373,1,0)]) (.node (203686132541,2,[(2,2,0),(5,1,0),(11,1,0),(139,1,0),(6660763,1,708)]) (.node (8684981,2,[(2,2,0),(5,1,0),(434249,1,1220)]) (.node (24552287,5,[(2,1,0),(11,1,0),(191,1,0),(5843,1,0)]) .leaf .leaf) .leaf) (.node (86955823,6,[(2,1,0),(3,3,0),(1610293,1,1732)]) .leaf .leaf)) (.node (248377699,2,[(2,1,0),(3,3,0),(4599587,1,964)]) (.node (1547871673,7,[(2,3,0),(3,1,0),(64494653,1,1476)]) (.node (1275683,2,[(2,1,0),(637841,1,2500)]) .leaf .leaf) .leaf) (.node (213335503,3,[(2,1,0),(3,1,0),(35555917,1,1988)]) .leaf .leaf))))

private def certTree_s50 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (34456997,2,[(2,2,0),(7,2,0),(31,1,0),(53,1,0),(107,1,0)]) (.node (5569609,7,[(2,3,0),(3,1,0),(11,1,0),(17,2,0),(73,1,0)]) (.node (1547657,5,[(2,3,0),(11,1,0),(43,1,0),(409,1,0)]) (.node (421234663,3,[(2,1,0),(3,1,0),(70205777,1,1060)]) (.node (2320252661,3,[(2,2,0),(5,1,0),(11,1,0),(31,1,0),(521,1,0),(653,1,0)]) .leaf .leaf) .leaf) (.node (1108357361,3,[(2,4,0),(5,1,0),(11,1,0),(79,1,0),(107,1,0),(149,1,0)]) (.node (80479097,3,[(2,3,0),(401,1,0),(25087,1,0)]) .leaf .leaf) .leaf)) (.node (348043,5,[(2,1,0),(3,1,0),(19,1,0),(43,1,0),(71,1,0)]) (.node (540989,3,[(2,2,0),(7,1,0),(139,2,0)]) (.node (756250307,5,[(2,1,0),(7,1,0),(61,1,0),(67,1,0),(13217,1,0)]) .leaf .leaf) .leaf) (.node (240715481,3,[(2,3,0),(5,1,0),(6017887,1,1828)]) .leaf .leaf))) (.node (35010949,6,[(2,2,0),(3,1,0),(7,1,0),(416797,1,420)]) (.node (9366967,3,[(2,1,0),(3,2,0),(7,1,0),(17,1,0),(4373,1,0)]) (.node (928603981,2,[(2,2,0),(3,3,0),(5,1,0),(131,1,0),(13127,1,0)]) (.node (721943353,14,[(2,3,0),(3,2,0),(13,1,0),(17,1,0),(59,1,0),(769,1,0)]) .leaf .leaf) .leaf) (.node (37115891,7,[(2,1,0),(5,1,0),(7,1,0),(530227,1,1700)]) (.node (37369061,2,[(2,2,0),(5,1,0),(17,1,0),(131,1,0),(839,1,0)]) .leaf .leaf) .leaf)) (.node (328189661,2,[(2,2,0),(5,1,0),(19,1,0),(157,1,0),(5501,1,0)]) (.node (118253,3,[(2,2,0),(17,1,0),(37,1,0),(47,1,0)]) (.node (232928881,7,[(2,4,0),(3,1,0),(5,1,0),(970537,1,2468)]) .leaf .leaf) .leaf) (.node (2822584421,2,[(2,2,0),(5,1,0),(73,1,0),(1933277,1,1956)]) .leaf .leaf))))

private def certTree_s51 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1155239,7,[(2,1,0),(7,1,0),(19,1,0),(43,1,0),(101,1,0)]) (.node (49885993,5,[(2,3,0),(3,2,0),(13,1,0),(223,1,0),(239,1,0)]) (.node (639833,3,[(2,3,0),(79979,1,0)]) (.node (556691,2,[(2,1,0),(5,1,0),(179,1,0),(311,1,0)]) (.node (1124395187,2,[(2,1,0),(19,1,0),(139,1,0),(212873,1,2148)]) .leaf .leaf) .leaf) (.node (1083659,2,[(2,1,0),(67,1,0),(8087,1,0)]) (.node (76091021,2,[(2,2,0),(5,1,0),(3804551,1,2660)]) .leaf .leaf) .leaf)) (.node (195888107,2,[(2,1,0),(53,1,0),(223,1,0),(8287,1,0)]) (.node (1016270711,21,[(2,1,0),(5,1,0),(7,1,0),(13,1,0),(17,1,0),(179,1,0),(367,1,0)]) (.node (358333932919,3,[(2,1,0),(3,1,0),(13,1,0),(433,1,0),(1103,1,0),(9619,1,0)]) .leaf .leaf) .leaf) (.node (277989191,7,[(2,1,0),(5,1,0),(19,1,0),(257,1,0),(5693,1,0)]) .leaf .leaf))) (.node (18798604051,2,[(2,1,0),(3,1,0),(5,2,0),(593,1,0),(211339,1,484)]) (.node (35940137,3,[(2,3,0),(1033,1,0),(4349,1,0)]) (.node (78783583,3,[(2,1,0),(3,1,0),(37,1,0),(354881,1,1252)]) (.node (178837409,3,[(2,5,0),(41,1,0),(136309,1,2276)]) .leaf .leaf) .leaf) (.node (497969,3,[(2,4,0),(31123,1,0)]) .leaf .leaf)) (.node (209927,5,[(2,1,0),(43,1,0),(2441,1,0)]) (.node (108187,5,[(2,1,0),(3,1,0),(13,1,0),(19,1,0),(73,1,0)]) (.node (122929,19,[(2,4,0),(3,1,0),(13,1,0),(197,1,0)]) .leaf .leaf) .leaf) (.node (2546312599,6,[(2,1,0),(3,4,0),(17,1,0),(107,1,0),(8641,1,0)]) .leaf .leaf))))

private def certTree_s52 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (3724937,3,[(2,3,0),(281,1,0),(1657,1,0)]) (.node (5230427,2,[(2,1,0),(1103,1,0),(2371,1,0)]) (.node (533011,14,[(2,1,0),(3,1,0),(5,1,0),(109,1,0),(163,1,0)]) (.node (42276151,3,[(2,1,0),(3,2,0),(5,2,0),(7,1,0),(13421,1,0)]) (.node (2106167771,2,[(2,1,0),(5,1,0),(7,1,0),(1627,1,0),(18493,1,0)]) .leaf .leaf) .leaf) (.node (2830469,2,[(2,2,0),(19,1,0),(37243,1,0)]) (.node (136547,2,[(2,1,0),(67,1,0),(1019,1,0)]) .leaf .leaf) .leaf)) (.node (69389071,3,[(2,1,0),(3,1,0),(5,1,0),(17,1,0),(136057,1,788)]) (.node (74978441,3,[(2,3,0),(5,1,0),(1874461,1,1300)]) (.node (307651889,3,[(2,4,0),(3041,1,0),(6323,1,0)]) .leaf .leaf) .leaf) (.node (44174363,2,[(2,1,0),(59,1,0),(374359,1,1812)]) .leaf .leaf))) (.node (27262513,5,[(2,4,0),(3,2,0),(83,1,0),(2281,1,0)]) (.node (52417697,3,[(2,5,0),(1638053,1,660)]) (.node (49224289,23,[(2,5,0),(3,1,0),(19,1,0),(26987,1,0)]) (.node (783787,2,[(2,1,0),(3,1,0),(130631,1,2196)]) .leaf .leaf) .leaf) (.node (91303,3,[(2,1,0),(3,1,0),(15217,1,0)]) (.node (95903113,5,[(2,3,0),(3,1,0),(37,1,0),(107999,1,2708)]) .leaf .leaf) .leaf)) (.node (331531339,2,[(2,1,0),(3,1,0),(23,1,0),(2402401,1,916)]) (.node (165354043,2,[(2,1,0),(3,1,0),(7,1,0),(61,1,0),(233,1,0),(277,1,0)]) (.node (9610261,2,[(2,2,0),(3,1,0),(5,1,0),(11,1,0),(14561,1,0)]) .leaf .leaf) .leaf) (.node (53173511,17,[(2,1,0),(5,1,0),(13,1,0),(409027,1,1940)]) .leaf .leaf))))

private def certTree_s53 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (345133,2,[(2,2,0),(3,2,0),(9587,1,0)]) (.node (37185719,7,[(2,1,0),(18592859,1,340)]) (.node (208773611,6,[(2,1,0),(5,1,0),(29,1,0),(37,1,0),(19457,1,0)]) (.node (207197,2,[(2,2,0),(11,1,0),(17,1,0),(277,1,0)]) (.node (31550921,7,[(2,3,0),(5,1,0),(331,1,0),(2383,1,0)]) .leaf .leaf) .leaf) (.node (5527913,3,[(2,3,0),(13,1,0),(23,1,0),(2311,1,0)]) (.node (201953,3,[(2,5,0),(6311,1,0)]) .leaf .leaf) .leaf)) (.node (175086013,2,[(2,2,0),(3,1,0),(14590501,1,852)]) (.node (1060373,2,[(2,2,0),(265093,1,1364)]) (.node (107454197,2,[(2,2,0),(19,1,0),(947,1,0),(1493,1,0)]) .leaf .leaf) .leaf) (.node (192047,5,[(2,1,0),(131,1,0),(733,1,0)]) .leaf .leaf))) (.node (13206043,2,[(2,1,0),(3,2,0),(17,1,0),(103,1,0),(419,1,0)]) (.node (30415339,2,[(2,1,0),(3,6,0),(23,1,0),(907,1,0)]) (.node (285542629,2,[(2,2,0),(3,1,0),(7,1,0),(587,1,0),(5791,1,0)]) (.node (194574881,3,[(2,5,0),(5,1,0),(193,1,0),(6301,1,0)]) .leaf .leaf) .leaf) (.node (29070073,10,[(2,3,0),(3,2,0),(163,1,0),(2477,1,0)]) .leaf .leaf)) (.node (7706329,26,[(2,3,0),(3,1,0),(7,2,0),(6553,1,0)]) (.node (8956939,2,[(2,1,0),(3,1,0),(1492823,1,1492)]) (.node (171469,2,[(2,2,0),(3,2,0),(11,1,0),(433,1,0)]) .leaf .leaf) .leaf) (.node (65254337,3,[(2,6,0),(7,1,0),(113,1,0),(1289,1,0)]) .leaf .leaf))))

private def certTree_s54 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (168246973,6,[(2,2,0),(3,2,0),(4673527,1,180)]) (.node (370216241,3,[(2,4,0),(5,1,0),(43,1,0),(107621,1,308)]) (.node (9910007,5,[(2,1,0),(37,1,0),(133919,1,564)]) (.node (5973311,11,[(2,1,0),(5,1,0),(7,1,0),(85333,1,1076)]) (.node (174847997,2,[(2,2,0),(823,1,0),(53113,1,0)]) .leaf .leaf) .leaf) (.node (283181747,2,[(2,1,0),(43,2,0),(73,1,0),(1049,1,0)]) (.node (2951803,2,[(2,1,0),(3,4,0),(7,1,0),(19,1,0),(137,1,0)]) .leaf .leaf) .leaf)) (.node (30824869,2,[(2,2,0),(3,1,0),(2568739,1,820)]) (.node (497141,3,[(2,2,0),(5,1,0),(7,1,0),(53,1,0),(67,1,0)]) (.node (838739833,5,[(2,3,0),(3,1,0),(7,1,0),(4992499,1,2356)]) .leaf .leaf) .leaf) (.node (242736587,2,[(2,1,0),(121368293,1,1844)]) .leaf .leaf))) (.node (52200679,3,[(2,1,0),(3,1,0),(8700113,1,436)]) (.node (24453139,2,[(2,1,0),(3,1,0),(41,1,0),(107,1,0),(929,1,0)]) (.node (147209833,5,[(2,3,0),(3,3,0),(7,1,0),(11,1,0),(53,1,0),(167,1,0)]) (.node (46731163,2,[(2,1,0),(3,1,0),(7788527,1,2228)]) .leaf .leaf) .leaf) (.node (190913,3,[(2,6,0),(19,1,0),(157,1,0)]) .leaf .leaf)) (.node (1133903,7,[(2,1,0),(7,1,0),(11,1,0),(37,1,0),(199,1,0)]) (.node (889828997,2,[(2,2,0),(7,1,0),(31779607,1,1460)]) (.node (1292402689,11,[(2,15,0),(3,1,0),(13147,1,0)]) .leaf .leaf) .leaf) (.node (1500859,2,[(2,1,0),(3,2,0),(199,1,0),(419,1,0)]) .leaf .leaf))))

private def certTree_s55 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1235803,2,[(2,1,0),(3,1,0),(205967,1,244)]) (.node (855119,11,[(2,1,0),(11,1,0),(47,1,0),(827,1,0)]) (.node (229916591,7,[(2,1,0),(5,1,0),(22991659,1,628)]) (.node (5262617,3,[(2,3,0),(657827,1,1140)]) (.node (96255947,2,[(2,1,0),(41,1,0),(1173853,1,2164)]) .leaf .leaf) .leaf) (.node (10837469,2,[(2,2,0),(947,1,0),(2861,1,0)]) (.node (429816139,7,[(2,1,0),(3,1,0),(19,1,0),(3770317,1,2676)]) .leaf .leaf) .leaf)) (.node (611587,2,[(2,1,0),(3,2,0),(61,1,0),(557,1,0)]) (.node (212612288509,2,[(2,2,0),(3,4,0),(5051,1,0),(129917,1,1396)]) (.node (16321873,5,[(2,4,0),(3,1,0),(7,1,0),(31,1,0),(1567,1,0)]) .leaf .leaf) .leaf) (.node (534765799,6,[(2,1,0),(3,2,0),(7,1,0),(547,1,0),(7759,1,0)]) .leaf .leaf))) (.node (19625027,5,[(2,1,0),(23,1,0),(426631,1,500)]) (.node (417119,17,[(2,1,0),(13,1,0),(61,1,0),(263,1,0)]) (.node (180177073,7,[(2,4,0),(3,1,0),(307,1,0),(12227,1,0)]) (.node (1969609,14,[(2,3,0),(3,1,0),(82067,1,2292)]) .leaf .leaf) .leaf) (.node (21669259,2,[(2,1,0),(3,1,0),(13,1,0),(353,1,0),(787,1,0)]) .leaf .leaf)) (.node (1276631,13,[(2,1,0),(5,1,0),(127663,1,1012)]) (.node (3523339,3,[(2,1,0),(3,4,0),(7,1,0),(13,1,0),(239,1,0)]) (.node (4141213,2,[(2,2,0),(3,1,0),(433,1,0),(797,1,0)]) .leaf .leaf) .leaf) (.node (8898523,2,[(2,1,0),(3,1,0),(1483087,1,2036)]) .leaf .leaf))))

private def certTree_s56 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (6220061,3,[(2,2,0),(5,1,0),(7,2,0),(11,1,0),(577,1,0)]) (.node (108611443,5,[(2,1,0),(3,4,0),(761,1,0),(881,1,0)]) (.node (7306489,23,[(2,3,0),(3,2,0),(7,2,0),(19,1,0),(109,1,0)]) (.node (736525331,10,[(2,1,0),(5,1,0),(37,1,0),(101,1,0),(19709,1,0)]) (.node (13410493,5,[(2,2,0),(3,1,0),(191,1,0),(5851,1,0)]) .leaf .leaf) .leaf) (.node (135606257,3,[(2,4,0),(8475391,1,1548)]) (.node (2362637,2,[(2,2,0),(590659,1,2572)]) .leaf .leaf) .leaf)) (.node (149255179,3,[(2,1,0),(3,1,0),(24875863,1,780)]) (.node (1887719,7,[(2,1,0),(7,1,0),(134837,1,867)]) (.node (1232290991,7,[(2,1,0),(5,1,0),(7,1,0),(43,1,0),(113,1,0),(3623,1,0)]) .leaf .leaf) .leaf) (.node (23447071,6,[(2,1,0),(3,5,0),(5,1,0),(9649,1,0)]) .leaf .leaf))) (.node (1538267,2,[(2,1,0),(233,1,0),(3301,1,0)]) (.node (1763717,2,[(2,2,0),(17,1,0),(37,1,0),(701,1,0)]) (.node (13667013221,3,[(2,2,0),(5,1,0),(7,1,0),(193,1,0),(505811,1,1164)]) (.node (43664249,3,[(2,3,0),(59,1,0),(79,1,0),(1171,1,0)]) .leaf .leaf) .leaf) (.node (1131447883,2,[(2,1,0),(3,1,0),(8377,1,0),(22511,1,0)]) (.node (937707101,2,[(2,2,0),(5,2,0),(11,1,0),(269,1,0),(3169,1,0)]) .leaf .leaf) .leaf)) (.node (379470463,3,[(2,1,0),(3,1,0),(7,1,0),(197,1,0),(45863,1,0)]) (.node (88925071,3,[(2,1,0),(3,1,0),(5,1,0),(13,1,0),(228013,1,1420)]) (.node (1841713,7,[(2,4,0),(3,1,0),(17,1,0),(37,1,0),(61,1,0)]) .leaf .leaf) .leaf) (.node (781146761,3,[(2,3,0),(5,1,0),(41,1,0),(331,1,0),(1439,1,0)]) .leaf .leaf))))

private def certTree_s57 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (270461,2,[(2,2,0),(5,1,0),(13523,1,0)]) (.node (4025717,2,[(2,2,0),(239,1,0),(4211,1,0)]) (.node (87403873,5,[(2,5,0),(3,1,0),(910457,1,588)]) (.node (408154877719,6,[(2,1,0),(3,1,0),(7,2,0),(17,1,0),(31,1,0),(89,1,0),(29599,1,0)]) (.node (648509,2,[(2,2,0),(7,1,0),(19,1,0),(23,1,0),(53,1,0)]) .leaf .leaf) .leaf) (.node (2234149,14,[(2,2,0),(3,1,0),(7,1,0),(26597,1,0)]) (.node (16712027,2,[(2,1,0),(8356013,1,2636)]) .leaf .leaf) .leaf)) (.node (94673009,3,[(2,4,0),(31,1,0),(163,1,0),(1171,1,0)]) (.node (24661333,2,[(2,2,0),(3,2,0),(317,1,0),(2161,1,0)]) (.node (22997941,18,[(2,2,0),(3,1,0),(5,1,0),(7,1,0),(17,1,0),(3221,1,0)]) .leaf .leaf) .leaf) (.node (7557833,3,[(2,3,0),(944729,1,1868)]) .leaf .leaf))) (.node (83356937,5,[(2,3,0),(13,1,0),(41,1,0),(113,1,0),(173,1,0)]) (.node (1181699,2,[(2,1,0),(7,1,0),(84407,1,716)]) (.node (154878169,7,[(2,3,0),(3,1,0),(241,1,0),(26777,1,0)]) (.node (2983111,3,[(2,1,0),(3,1,0),(5,1,0),(13,1,0),(7649,1,0)]) .leaf .leaf) .leaf) (.node (144456553,7,[(2,3,0),(3,2,0),(2006341,1,1740)]) .leaf .leaf)) (.node (237006229,2,[(2,2,0),(3,1,0),(19,1,0),(61,1,0),(17041,1,0)]) (.node (458531,2,[(2,1,0),(5,1,0),(45853,1,0)]) (.node (16049343041,3,[(2,6,0),(5,1,0),(151,1,0),(332147,1,2508)]) .leaf .leaf) .leaf) (.node (2356001,3,[(2,5,0),(5,3,0),(19,1,0),(31,1,0)]) .leaf .leaf))))

private def certTree_s58 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (4932881,3,[(2,4,0),(5,1,0),(197,1,0),(313,1,0)]) (.node (593214913,5,[(2,6,0),(3,2,0),(383,1,0),(2689,1,0)]) (.node (48539173,5,[(2,2,0),(3,1,0),(11,1,0),(367721,1,556)]) (.node (2699623,5,[(2,1,0),(3,3,0),(49993,1,0)]) (.node (685417,5,[(2,3,0),(3,1,0),(28559,1,0)]) .leaf .leaf) .leaf) (.node (358313,3,[(2,3,0),(44789,1,0)]) (.node (1579903691,2,[(2,1,0),(5,1,0),(157990369,1,2604)]) .leaf .leaf) .leaf)) (.node (38019679,3,[(2,1,0),(3,1,0),(241,1,0),(26293,1,0)]) (.node (9443507,2,[(2,1,0),(4721753,1,1324)]) (.node (302287,3,[(2,1,0),(3,1,0),(83,1,0),(607,1,0)]) .leaf .leaf) .leaf) (.node (12695201,6,[(2,5,0),(5,2,0),(7,1,0),(2267,1,0)]) .leaf .leaf))) (.node (437061011,2,[(2,1,0),(5,1,0),(1627,1,0),(26863,1,0)]) (.node (54567869,2,[(2,2,0),(23,1,0),(449,1,0),(1321,1,0)]) (.node (1029896471,7,[(2,1,0),(5,1,0),(4129,1,0),(24943,1,0)]) (.node (348793187,5,[(2,1,0),(7,1,0),(881,1,0),(28279,1,0)]) .leaf .leaf) .leaf) (.node (8896074139,10,[(2,1,0),(3,2,0),(7,1,0),(41,1,0),(751,1,0),(2293,1,0)]) (.node (35474209,23,[(2,5,0),(3,1,0),(7,1,0),(11,1,0),(4799,1,0)]) .leaf .leaf) .leaf)) (.node (2019403,2,[(2,1,0),(3,2,0),(7,1,0),(11,1,0),(31,1,0),(47,1,0)]) (.node (3211459,2,[(2,1,0),(3,1,0),(535243,1,1452)]) (.node (379721,3,[(2,3,0),(5,1,0),(11,1,0),(863,1,0)]) .leaf .leaf) .leaf) (.node (120012283,2,[(2,1,0),(3,2,0),(13,1,0),(17,1,0),(30169,1,0)]) .leaf .leaf))))

private def certTree_s59 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (7711817,3,[(2,3,0),(7,2,0),(103,1,0),(191,1,0)]) (.node (2835775751,7,[(2,1,0),(5,3,0),(311,1,0),(36473,1,0)]) (.node (2480080439,7,[(2,1,0),(11,1,0),(397,1,0),(283957,1,620)]) (.node (252607,3,[(2,1,0),(3,1,0),(42101,1,0)]) (.node (1228292369,3,[(2,4,0),(23,1,0),(163,1,0),(20477,1,0)]) .leaf .leaf) .leaf) (.node (1551619,3,[(2,1,0),(3,2,0),(86201,1,1644)]) (.node (103958711,17,[(2,1,0),(5,1,0),(10395871,1,2668)]) .leaf .leaf) .leaf)) (.node (98627,2,[(2,1,0),(11,1,0),(4483,1,0)]) (.node (129527381,2,[(2,2,0),(5,1,0),(37,1,0),(113,1,0),(1549,1,0)]) (.node (726356711,11,[(2,1,0),(5,1,0),(72635671,1,2412)]) .leaf .leaf) .leaf) (.node (76038647,5,[(2,1,0),(19,1,0),(1307,1,0),(1531,1,0)]) .leaf .leaf))) (.node (21470417,5,[(2,4,0),(11,1,0),(43,1,0),(2837,1,0)]) (.node (133310293,6,[(2,2,0),(3,1,0),(31,1,0),(223,1,0),(1607,1,0)]) (.node (7678631,11,[(2,1,0),(5,1,0),(767863,1,1260)]) (.node (50268343,11,[(2,1,0),(3,1,0),(8378057,1,2284)]) .leaf .leaf) .leaf) (.node (3168619,2,[(2,1,0),(3,1,0),(23,1,0),(22961,1,0)]) .leaf .leaf)) (.node (19044673,5,[(2,6,0),(3,1,0),(99191,1,1004)]) (.node (90117229,2,[(2,2,0),(3,1,0),(19,1,0),(395251,1,1516)]) (.node (43970417,3,[(2,4,0),(7,1,0),(392593,1,2540)]) .leaf .leaf) .leaf) (.node (1457207,5,[(2,1,0),(17,1,0),(42859,1,0)]) .leaf .leaf))))

private def certTree_s60 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (162307727,5,[(2,1,0),(7,1,0),(11593409,1,156)]) (.node (38154481,33,[(2,4,0),(3,1,0),(5,1,0),(7,1,0),(13,1,0),(1747,1,0)]) (.node (208961,3,[(2,6,0),(5,1,0),(653,1,0)]) (.node (133606771,7,[(2,1,0),(3,1,0),(5,1,0),(11,1,0),(23,1,0),(29,1,0),(607,1,0)]) (.node (16083227954119,3,[(2,1,0),(3,1,0),(13,1,0),(311,1,0),(663007171,1,2076)]) .leaf .leaf) .leaf) (.node (1117009,7,[(2,4,0),(3,2,0),(7757,1,0)]) (.node (413512457,3,[(2,3,0),(7,1,0),(197,1,0),(37483,1,0)]) .leaf .leaf) .leaf)) (.node (241833791,11,[(2,1,0),(5,1,0),(11,1,0),(31,1,0),(70919,1,0)]) (.node (2660351,7,[(2,1,0),(5,2,0),(7,1,0),(11,1,0),(691,1,0)]) (.node (3560031911,7,[(2,1,0),(5,1,0),(356003191,1,2332)]) .leaf .leaf) .leaf) (.node (1546691687,5,[(2,1,0),(37,1,0),(53,1,0),(394363,1,1820)]) .leaf .leaf))) (.node (74788039,3,[(2,1,0),(3,2,0),(13,1,0),(319607,1,412)]) (.node (42417462499,3,[(2,1,0),(3,1,0),(7069577083,1,668)]) (.node (6964361,6,[(2,3,0),(5,1,0),(13,1,0),(59,1,0),(227,1,0)]) (.node (589744213,2,[(2,2,0),(3,1,0),(17,1,0),(1019,1,0),(2837,1,0)]) .leaf .leaf) .leaf) (.node (74580731,11,[(2,1,0),(5,1,0),(7,1,0),(31,1,0),(34369,1,0)]) (.node (6190385053,2,[(2,2,0),(3,1,0),(515865421,1,2716)]) .leaf .leaf) .leaf)) (.node (553096337,3,[(2,4,0),(13,1,0),(373,1,0),(7129,1,0)]) (.node (473106133,6,[(2,2,0),(3,2,0),(59,1,0),(353,1,0),(631,1,0)]) (.node (149603,2,[(2,1,0),(131,1,0),(571,1,0)]) .leaf .leaf) .leaf) (.node (1527979,2,[(2,1,0),(3,1,0),(254663,1,1948)]) .leaf .leaf))))

private def certTree_s61 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1399547,2,[(2,1,0),(83,1,0),(8431,1,0)]) (.node (333099161,7,[(2,3,0),(5,1,0),(37,1,0),(225067,1,348)]) (.node (69722581,7,[(2,2,0),(3,1,0),(5,1,0),(1162043,1,604)]) (.node (1095676451,2,[(2,1,0),(5,2,0),(11,1,0),(1992139,1,1116)]) (.node (112317871,3,[(2,1,0),(3,1,0),(5,1,0),(7,1,0),(29,1,0),(18443,1,0)]) .leaf .leaf) .leaf) (.node (1006219,2,[(2,1,0),(3,2,0),(55901,1,0)]) (.node (4772513,3,[(2,5,0),(17,1,0),(31,1,0),(283,1,0)]) .leaf .leaf) .leaf)) (.node (90511,3,[(2,1,0),(3,1,0),(5,1,0),(7,1,0),(431,1,0)]) (.node (32672831,11,[(2,1,0),(5,1,0),(487,1,0),(6709,1,0)]) (.node (2292463,3,[(2,1,0),(3,5,0),(53,1,0),(89,1,0)]) .leaf .leaf) .leaf) (.node (2024550109,2,[(2,2,0),(3,2,0),(7,1,0),(31,1,0),(259159,1,1884)]) .leaf .leaf))) (.node (737353,20,[(2,3,0),(3,2,0),(7,2,0),(11,1,0),(19,1,0)]) (.node (152111,7,[(2,1,0),(5,1,0),(7,1,0),(41,1,0),(53,1,0)]) (.node (378467,2,[(2,1,0),(11,1,0),(17203,1,0)]) (.node (15652271,13,[(2,1,0),(5,1,0),(79,1,0),(19813,1,0)]) .leaf .leaf) .leaf) (.node (1760054291,2,[(2,1,0),(5,1,0),(176005429,1,1756)]) .leaf .leaf)) (.node (11414729,3,[(2,3,0),(13,1,0),(41,1,0),(2677,1,0)]) (.node (221677,2,[(2,2,0),(3,1,0),(7,2,0),(13,1,0),(29,1,0)]) (.node (10004831,13,[(2,1,0),(5,1,0),(11,1,0),(19,1,0),(4787,1,0)]) .leaf .leaf) .leaf) (.node (16923521,3,[(2,7,0),(5,1,0),(31,1,0),(853,1,0)]) .leaf .leaf))))

private def certTree_s62 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (31783758829,6,[(2,2,0),(3,1,0),(19,1,0),(139402451,1,188)]) (.node (2358656593,7,[(2,4,0),(3,1,0),(49138679,1,316)]) (.node (4080509,2,[(2,2,0),(37,1,0),(79,1,0),(349,1,0)]) (.node (50040348313,5,[(2,3,0),(3,1,0),(5471,1,0),(381103,1,1084)]) (.node (643469,2,[(2,2,0),(7,4,0),(67,1,0)]) .leaf .leaf) .leaf) (.node (835607,5,[(2,1,0),(29,1,0),(14407,1,0)]) (.node (8641651,2,[(2,1,0),(3,1,0),(5,2,0),(53,1,0),(1087,1,0)]) .leaf .leaf) .leaf)) (.node (1471513,5,[(2,3,0),(3,1,0),(7,1,0),(19,1,0),(461,1,0)]) (.node (71944487,5,[(2,1,0),(35972243,1,1340)]) (.node (1885391,7,[(2,1,0),(5,1,0),(13,1,0),(14503,1,0)]) .leaf .leaf) .leaf) (.node (84239,11,[(2,1,0),(7,1,0),(11,1,0),(547,1,0)]) .leaf .leaf))) (.node (908581,6,[(2,2,0),(3,1,0),(5,1,0),(19,1,0),(797,1,0)]) (.node (8534177,3,[(2,5,0),(7,1,0),(31,1,0),(1229,1,0)]) (.node (264353,3,[(2,5,0),(11,1,0),(751,1,0)]) (.node (3798857,3,[(2,3,0),(474857,1,2236)]) .leaf .leaf) .leaf) (.node (9668779,2,[(2,1,0),(3,1,0),(7,2,0),(32887,1,0)]) .leaf .leaf)) (.node (39725149,2,[(2,2,0),(3,1,0),(3310429,1,956)]) (.node (189640601,3,[(2,3,0),(5,2,0),(887,1,0),(1069,1,0)]) (.node (49657007,5,[(2,1,0),(7,1,0),(3546929,1,2492)]) .leaf .leaf) .leaf) (.node (1477403099,2,[(2,1,0),(223,1,0),(3312563,1,1980)]) .leaf .leaf))))

private def certTree_s63 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (32263704073,5,[(2,3,0),(3,2,0),(19,1,0),(397,1,0),(59407,1,0)]) (.node (1416199,3,[(2,1,0),(3,1,0),(7,2,0),(4817,1,0)]) (.node (3247339,3,[(2,1,0),(3,1,0),(373,1,0),(1451,1,0)]) (.node (335805739,3,[(2,1,0),(3,1,0),(4177,1,0),(13399,1,0)]) (.node (1868660119,6,[(2,1,0),(3,4,0),(13,1,0),(179,1,0),(4957,1,0)]) .leaf .leaf) .leaf) (.node (6538457,3,[(2,3,0),(29,1,0),(28183,1,0)]) (.node (19175929,13,[(2,3,0),(3,1,0),(23,1,0),(34739,1,0)]) .leaf .leaf) .leaf)) (.node (3337129,14,[(2,3,0),(3,2,0),(46349,1,0)]) (.node (577901,2,[(2,2,0),(5,2,0),(5779,1,0)]) (.node (135862577,3,[(2,4,0),(8491411,1,2428)]) .leaf .leaf) .leaf) (.node (6030721,17,[(2,7,0),(3,3,0),(5,1,0),(349,1,0)]) .leaf .leaf))) (.node (8970121,7,[(2,3,0),(3,2,0),(5,1,0),(24917,1,0)]) (.node (403547,2,[(2,1,0),(11,1,0),(13,1,0),(17,1,0),(83,1,0)]) (.node (705167,5,[(2,1,0),(7,1,0),(11,1,0),(19,1,0),(241,1,0)]) (.node (12016153,10,[(2,3,0),(3,2,0),(157,1,0),(1063,1,0)]) .leaf .leaf) .leaf) (.node (9672329,3,[(2,3,0),(23,1,0),(52567,1,0)]) .leaf .leaf)) (.node (34269461,2,[(2,2,0),(5,1,0),(401,1,0),(4273,1,0)]) (.node (5090721943,5,[(2,1,0),(3,1,0),(13877,1,0),(61141,1,0)]) (.node (206727179,2,[(2,1,0),(7,2,0),(2109461,1,2556)]) .leaf .leaf) .leaf) (.node (410171,2,[(2,1,0),(5,1,0),(41017,1,0)]) .leaf .leaf))))

private def certTree_s64 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (44622497,3,[(2,5,0),(1394453,1,127)]) (.node (10896647,5,[(2,1,0),(5448323,1,255)]) (.node (3877061,2,[(2,2,0),(5,1,0),(11,1,0),(17623,1,0)]) (.node (34269463,3,[(2,1,0),(3,2,0),(1903859,1,1023)]) (.node (921244069,2,[(2,2,0),(3,2,0),(25590113,1,2047)]) .leaf .leaf) .leaf) (.node (878287,6,[(2,1,0),(3,1,0),(146381,1,1535)]) (.node (332399,7,[(2,1,0),(11,1,0),(29,1,0),(521,1,0)]) .leaf .leaf) .leaf)) (.node (5880169,17,[(2,3,0),(3,3,0),(7,1,0),(3889,1,0)]) (.node (342989,2,[(2,2,0),(19,1,0),(4513,1,0)]) (.node (264355369,7,[(2,3,0),(3,1,0),(11014807,1,2303)]) .leaf .leaf) .leaf) (.node (135536411,2,[(2,1,0),(5,1,0),(17,1,0),(797273,1,1791)]) .leaf .leaf))) (.node (55145509,6,[(2,2,0),(3,1,0),(11,2,0),(163,1,0),(233,1,0)]) (.node (110623,3,[(2,1,0),(3,1,0),(103,1,0),(179,1,0)]) (.node (101083063,3,[(2,1,0),(3,1,0),(1171,1,0),(14387,1,0)]) (.node (280979,2,[(2,1,0),(37,1,0),(3797,1,0)]) .leaf .leaf) .leaf) (.node (584891837,3,[(2,2,0),(29,1,0),(5042171,1,1663)]) (.node (5685763607,5,[(2,1,0),(29,1,0),(98030407,1,2687)]) .leaf .leaf) .leaf)) (.node (5096532409,7,[(2,3,0),(3,1,0),(11,1,0),(17,1,0),(107,1,0),(10613,1,0)]) (.node (25739710543,5,[(2,1,0),(3,2,0),(7,1,0),(13,1,0),(173,1,0),(90833,1,1407)]) (.node (265271,13,[(2,1,0),(5,1,0),(41,1,0),(647,1,0)]) .leaf .leaf) .leaf) (.node (460660547,2,[(2,1,0),(113,1,0),(1259,1,0),(1619,1,0)]) .leaf .leaf))))

private def certTree_s65 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (131111,13,[(2,1,0),(5,1,0),(7,1,0),(1873,1,0)]) (.node (104264653,2,[(2,2,0),(3,1,0),(107,1,0),(81203,1,319)]) (.node (20448581,2,[(2,2,0),(5,1,0),(1022429,1,575)]) (.node (4453171,7,[(2,1,0),(3,1,0),(5,1,0),(148439,1,1087)]) (.node (2927783953,5,[(2,4,0),(3,2,0),(37,1,0),(549509,1,2111)]) .leaf .leaf) .leaf) (.node (551545367,5,[(2,1,0),(31,1,0),(41,1,0),(216973,1,1599)]) (.node (65934691,10,[(2,1,0),(3,1,0),(5,1,0),(29,1,0),(75787,1,0)]) .leaf .leaf) .leaf)) (.node (17703977,3,[(2,3,0),(31,1,0),(71387,1,0)]) (.node (4700419,3,[(2,1,0),(3,1,0),(23,1,0),(34061,1,0)]) (.node (7930123,2,[(2,1,0),(3,1,0),(47,1,0),(61,1,0),(461,1,0)]) .leaf .leaf) .leaf) (.node (2308637,2,[(2,2,0),(11,1,0),(71,1,0),(739,1,0)]) .leaf .leaf))) (.node (24423437,2,[(2,2,0),(19,1,0),(97,1,0),(3313,1,0)]) (.node (539267,2,[(2,1,0),(7,1,0),(13,1,0),(2963,1,0)]) (.node (102587,2,[(2,1,0),(11,1,0),(4663,1,0)]) (.node (43904143,3,[(2,1,0),(3,2,0),(59,1,0),(41341,1,0)]) .leaf .leaf) .leaf) (.node (11323453,5,[(2,2,0),(3,1,0),(7,1,0),(23,1,0),(5861,1,0)]) .leaf .leaf)) (.node (135851,2,[(2,1,0),(5,2,0),(11,1,0),(13,1,0),(19,1,0)]) (.node (3202541591,7,[(2,1,0),(5,1,0),(8849,1,0),(36191,1,0)]) (.node (2582164369,39,[(2,4,0),(3,2,0),(7,3,0),(23,1,0),(2273,1,0)]) .leaf .leaf) .leaf) (.node (2747227451,2,[(2,1,0),(5,2,0),(11,1,0),(1201,1,0),(4159,1,0)]) .leaf .leaf))))

private def certTree_s66 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (11296333,2,[(2,2,0),(3,2,0),(179,1,0),(1753,1,0)]) (.node (299179,2,[(2,1,0),(3,2,0),(11,1,0),(1511,1,0)]) (.node (214483,2,[(2,1,0),(3,1,0),(35747,1,0)]) (.node (3309356021,2,[(2,2,0),(5,1,0),(31,1,0),(59,1,0),(90469,1,1055)]) (.node (18636001,7,[(2,5,0),(3,1,0),(5,3,0),(1553,1,0)]) .leaf .leaf) .leaf) (.node (1759299161,3,[(2,3,0),(5,1,0),(251,1,0),(175229,1,1567)]) (.node (57684313,5,[(2,3,0),(3,8,0),(7,1,0),(157,1,0)]) .leaf .leaf) .leaf)) (.node (225767,5,[(2,1,0),(157,1,0),(719,1,0)]) (.node (1515979,3,[(2,1,0),(3,2,0),(84221,1,1311)]) (.node (3560031913,5,[(2,3,0),(3,1,0),(148334663,1,2335)]) .leaf .leaf) .leaf) (.node (116969,3,[(2,3,0),(14621,1,0)]) .leaf .leaf))) (.node (13638970151,7,[(2,1,0),(5,2,0),(13,1,0),(20983031,1,415)]) (.node (2544163,2,[(2,1,0),(3,1,0),(424027,1,671)]) (.node (27857449,19,[(2,3,0),(3,2,0),(37,1,0),(10457,1,0)]) (.node (833557,2,[(2,2,0),(3,1,0),(69463,1,0)]) .leaf .leaf) .leaf) (.node (256624517,2,[(2,2,0),(43,1,0),(53,1,0),(28151,1,0)]) (.node (439699279,3,[(2,1,0),(3,1,0),(73283213,1,2719)]) .leaf .leaf) .leaf)) (.node (100829,2,[(2,2,0),(7,1,0),(13,1,0),(277,1,0)]) (.node (87221,10,[(2,2,0),(5,1,0),(7,2,0),(89,1,0)]) (.node (232014059,2,[(2,1,0),(673,1,0),(172373,1,2463)]) .leaf .leaf) .leaf) (.node (38262173,2,[(2,2,0),(13,1,0),(17,1,0),(43283,1,0)]) .leaf .leaf))))

private def certTree_s67 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (216233,3,[(2,3,0),(151,1,0),(179,1,0)]) (.node (16752709,2,[(2,2,0),(3,2,0),(7,2,0),(9497,1,0)]) (.node (130690787,2,[(2,1,0),(857,1,0),(76249,1,0)]) (.node (772701079,3,[(2,1,0),(3,1,0),(1063,1,0),(121151,1,1119)]) (.node (5694043,17,[(2,1,0),(3,1,0),(89,1,0),(10663,1,0)]) .leaf .leaf) .leaf) (.node (12075829,2,[(2,2,0),(3,1,0),(23,1,0),(43753,1,0)]) (.node (101761021,2,[(2,2,0),(3,2,0),(5,1,0),(113,1,0),(5003,1,0)]) .leaf .leaf) .leaf)) (.node (310511,11,[(2,1,0),(5,1,0),(31051,1,0)]) (.node (30891571,3,[(2,1,0),(3,1,0),(5,1,0),(197,1,0),(5227,1,0)]) (.node (4502413,5,[(2,2,0),(3,3,0),(47,1,0),(887,1,0)]) .leaf .leaf) .leaf) (.node (1270067173,2,[(2,2,0),(3,1,0),(11,1,0),(97,1,0),(281,1,0),(353,1,0)]) .leaf .leaf))) (.node (38056631,7,[(2,1,0),(5,1,0),(3805663,1,479)]) (.node (357739,2,[(2,1,0),(3,1,0),(109,1,0),(547,1,0)]) (.node (984014203,3,[(2,1,0),(3,1,0),(164002367,1,1247)]) (.node (753679,3,[(2,1,0),(3,3,0),(17,1,0),(821,1,0)]) .leaf .leaf) .leaf) (.node (25938881,3,[(2,6,0),(5,1,0),(11,1,0),(7369,1,0)]) .leaf .leaf)) (.node (384851,2,[(2,1,0),(5,2,0),(43,1,0),(179,1,0)]) (.node (1068517,2,[(2,2,0),(3,2,0),(67,1,0),(443,1,0)]) (.node (387743,5,[(2,1,0),(193871,1,2527)]) .leaf .leaf) .leaf) (.node (16570639,6,[(2,1,0),(3,2,0),(7,1,0),(347,1,0),(379,1,0)]) .leaf .leaf))))

private def certTree_s68 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (12652331,2,[(2,1,0),(5,1,0),(1265233,1,143)]) (.node (1170158999,7,[(2,1,0),(4451,1,0),(131449,1,271)]) (.node (80023451,2,[(2,1,0),(5,2,0),(13,1,0),(123113,1,527)]) (.node (402243221,2,[(2,2,0),(5,1,0),(2459,1,0),(8179,1,0)]) (.node (34067413,2,[(2,2,0),(3,3,0),(151,1,0),(2089,1,0)]) .leaf .leaf) .leaf) (.node (4120163,2,[(2,1,0),(337,1,0),(6113,1,0)]) (.node (92121857,3,[(2,8,0),(359851,1,2575)]) .leaf .leaf) .leaf)) (.node (5438357,3,[(2,2,0),(7,1,0),(11,1,0),(17657,1,0)]) (.node (110145179,2,[(2,1,0),(11,1,0),(13,1,0),(353,1,0),(1091,1,0)]) (.node (7879511,17,[(2,1,0),(5,1,0),(53,1,0),(14867,1,0)]) .leaf .leaf) .leaf) (.node (1605511,15,[(2,1,0),(3,2,0),(5,1,0),(17839,1,0)]) .leaf .leaf))) (.node (12306139,2,[(2,1,0),(3,1,0),(13,1,0),(157771,1,399)]) (.node (103813,6,[(2,2,0),(3,1,0),(41,1,0),(211,1,0)]) (.node (86029,2,[(2,2,0),(3,1,0),(67,1,0),(107,1,0)]) (.node (1565563,2,[(2,1,0),(3,1,0),(19,1,0),(31,1,0),(443,1,0)]) .leaf .leaf) .leaf) (.node (433056361,17,[(2,3,0),(3,1,0),(5,1,0),(11,1,0),(19,1,0),(31,1,0),(557,1,0)]) (.node (1344457,5,[(2,3,0),(3,2,0),(71,1,0),(263,1,0)]) .leaf .leaf) .leaf)) (.node (513747583,3,[(2,1,0),(3,1,0),(17,1,0),(5036741,1,911)]) (.node (1162277,2,[(2,2,0),(223,1,0),(1303,1,0)]) (.node (37356799,3,[(2,1,0),(3,1,0),(31,1,0),(200843,1,2447)]) .leaf .leaf) .leaf) (.node (163507571,2,[(2,1,0),(5,1,0),(16350757,1,1935)]) .leaf .leaf))))

private def certTree_s69 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (2418079,3,[(2,1,0),(3,1,0),(13,1,0),(29,1,0),(1069,1,0)]) (.node (5367623,5,[(2,1,0),(13,1,0),(206447,1,335)]) (.node (25000141,2,[(2,2,0),(3,1,0),(5,1,0),(11,1,0),(37879,1,0)]) (.node (3512051,2,[(2,1,0),(5,2,0),(70241,1,0)]) (.node (1217451971,2,[(2,1,0),(5,1,0),(7,1,0),(17392171,1,2127)]) .leaf .leaf) .leaf) (.node (8020577,3,[(2,5,0),(250643,1,1615)]) (.node (872966441,11,[(2,3,0),(5,1,0),(21824161,1,2639)]) .leaf .leaf) .leaf)) (.node (157321,7,[(2,3,0),(3,2,0),(5,1,0),(19,1,0),(23,1,0)]) (.node (13950992189,2,[(2,2,0),(7,1,0),(67,1,0),(1097,1,0),(6779,1,0)]) (.node (119069,3,[(2,2,0),(17,2,0),(103,1,0)]) .leaf .leaf) .leaf) (.node (241559,13,[(2,1,0),(120779,1,1871)]) .leaf .leaf))) (.node (4060339,2,[(2,1,0),(3,1,0),(19,1,0),(35617,1,0)]) (.node (250114411,2,[(2,1,0),(3,2,0),(5,1,0),(7,1,0),(13,1,0),(30539,1,0)]) (.node (136703011,2,[(2,1,0),(3,1,0),(5,1,0),(4556767,1,1231)]) (.node (134257,5,[(2,4,0),(3,1,0),(2797,1,0)]) .leaf .leaf) .leaf) (.node (4696271,23,[(2,1,0),(5,1,0),(469627,1,1743)]) .leaf .leaf)) (.node (2801691041,3,[(2,5,0),(5,1,0),(17510569,1,975)]) (.node (21374513,3,[(2,4,0),(1335907,1,1487)]) (.node (337627,2,[(2,1,0),(3,2,0),(18757,1,0)]) .leaf .leaf) .leaf) (.node (867126101,2,[(2,2,0),(5,2,0),(29,1,0),(103,1,0),(2903,1,0)]) .leaf .leaf))))

private def certTree_s70 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (189668117,2,[(2,2,0),(11,1,0),(17,1,0),(253567,1,175)]) (.node (591754451,2,[(2,1,0),(5,2,0),(7,1,0),(1690727,1,303)]) (.node (1490371,2,[(2,1,0),(3,1,0),(5,1,0),(7,1,0),(47,1,0),(151,1,0)]) (.node (2334949,2,[(2,2,0),(3,1,0),(7,2,0),(11,1,0),(19,2,0)]) (.node (138910061,2,[(2,2,0),(5,1,0),(17,1,0),(127,1,0),(3217,1,0)]) .leaf .leaf) .leaf) (.node (4925937827,2,[(2,1,0),(71,1,0),(34689703,1,1583)]) (.node (13476521,3,[(2,3,0),(5,1,0),(103,1,0),(3271,1,0)]) .leaf .leaf) .leaf)) (.node (176013377,3,[(2,6,0),(7,1,0),(11,2,0),(17,1,0),(191,1,0)]) (.node (393479,7,[(2,1,0),(196739,1,1327)]) (.node (349013919889,7,[(2,4,0),(3,2,0),(23,1,0),(1091,1,0),(96589,1,2351)]) .leaf .leaf) .leaf) (.node (149440937,3,[(2,3,0),(23,1,0),(812179,1,1839)]) .leaf .leaf))) (.node (437061013,2,[(2,2,0),(3,1,0),(36421751,1,431)]) (.node (157211,2,[(2,1,0),(5,1,0),(79,1,0),(199,1,0)]) (.node (43415083,2,[(2,1,0),(3,3,0),(79,1,0),(10177,1,0)]) (.node (227678201,21,[(2,3,0),(5,2,0),(1138391,1,2223)]) .leaf .leaf) .leaf) (.node (471259,3,[(2,1,0),(3,4,0),(2909,1,0)]) .leaf .leaf)) (.node (122231,7,[(2,1,0),(5,1,0),(17,1,0),(719,1,0)]) (.node (238548181,22,[(2,2,0),(3,1,0),(5,1,0),(13,1,0),(23,1,0),(13297,1,0)]) (.node (10349303,5,[(2,1,0),(41,1,0),(126211,1,2479)]) .leaf .leaf) .leaf) (.node (20666179,7,[(2,1,0),(3,5,0),(13,1,0),(3271,1,0)]) .leaf .leaf))))

private def certTree_s71 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (3154241,7,[(2,6,0),(5,1,0),(9857,1,0)]) (.node (19692887,5,[(2,1,0),(9846443,1,367)]) (.node (24720887,5,[(2,1,0),(83,1,0),(148921,1,623)]) (.node (8889871,6,[(2,1,0),(3,1,0),(5,1,0),(11,2,0),(31,1,0),(79,1,0)]) (.node (902041331,2,[(2,1,0),(5,1,0),(197,1,0),(457889,1,2159)]) .leaf .leaf) .leaf) (.node (132411289,7,[(2,3,0),(3,1,0),(157,1,0),(35141,1,0)]) (.node (815389,2,[(2,2,0),(3,1,0),(7,1,0),(17,1,0),(571,1,0)]) .leaf .leaf) .leaf)) (.node (153710591,11,[(2,1,0),(5,1,0),(11,1,0),(347,1,0),(4027,1,0)]) (.node (566916347,2,[(2,1,0),(67,1,0),(4230719,1,1391)]) (.node (299471,7,[(2,1,0),(5,1,0),(29947,1,0)]) .leaf .leaf) .leaf) (.node (2140601,3,[(2,3,0),(5,2,0),(7,1,0),(11,1,0),(139,1,0)]) .leaf .leaf))) (.node (102414437,2,[(2,2,0),(89,1,0),(287681,1,495)]) (.node (5486009,3,[(2,3,0),(11,1,0),(31,1,0),(2011,1,0)]) (.node (119791440497,3,[(2,4,0),(7,1,0),(13,1,0),(31,1,0),(2654011,1,1263)]) (.node (1388473,10,[(2,3,0),(3,1,0),(57853,1,0)]) .leaf .leaf) .leaf) (.node (487427,2,[(2,1,0),(19,1,0),(101,1,0),(127,1,0)]) .leaf .leaf)) (.node (14218893433,5,[(2,3,0),(3,2,0),(17,1,0),(431,1,0),(26953,1,0)]) (.node (1160903,5,[(2,1,0),(23,1,0),(25237,1,0)]) (.node (3020201,3,[(2,3,0),(5,2,0),(15101,1,0)]) .leaf .leaf) .leaf) (.node (1760306059,2,[(2,1,0),(3,2,0),(7,1,0),(23,1,0),(607421,1,2031)]) .leaf .leaf))))

private def certTree_s72 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (150721,31,[(2,6,0),(3,1,0),(5,1,0),(157,1,0)]) (.node (26337529,23,[(2,3,0),(3,3,0),(7,1,0),(17419,1,0)]) (.node (137941,2,[(2,2,0),(3,1,0),(5,1,0),(11,2,0),(19,1,0)]) (.node (448380703,5,[(2,1,0),(3,2,0),(7,1,0),(11,1,0),(323507,1,1031)]) (.node (709902913,5,[(2,6,0),(3,1,0),(23,1,0),(160757,1,2055)]) .leaf .leaf) .leaf) (.node (83156389,11,[(2,2,0),(3,1,0),(7,1,0),(19,1,0),(52103,1,0)]) (.node (1198613839,3,[(2,1,0),(3,1,0),(199768973,1,2567)]) .leaf .leaf) .leaf)) (.node (92593,5,[(2,4,0),(3,2,0),(643,1,0)]) (.node (1154776331,2,[(2,1,0),(5,1,0),(439,1,0),(263047,1,1287)]) (.node (111053,2,[(2,2,0),(27763,1,0)]) .leaf .leaf) .leaf) (.node (468647,5,[(2,1,0),(234323,1,1799)]) .leaf .leaf))) (.node (24068899,7,[(2,1,0),(3,2,0),(7,2,0),(29,1,0),(941,1,0)]) (.node (15275101,11,[(2,2,0),(3,1,0),(5,2,0),(59,1,0),(863,1,0)]) (.node (217499,2,[(2,1,0),(17,1,0),(6397,1,0)]) (.node (17225501,2,[(2,2,0),(5,3,0),(47,1,0),(733,1,0)]) .leaf .leaf) .leaf) (.node (269255533,2,[(2,2,0),(3,1,0),(7,1,0),(13,3,0),(1459,1,0)]) (.node (1462693,2,[(2,2,0),(3,1,0),(7,1,0),(11,1,0),(1583,1,0)]) .leaf .leaf) .leaf)) (.node (578402717,2,[(2,2,0),(313,1,0),(461983,1,903)]) (.node (2927711,13,[(2,1,0),(5,1,0),(19,2,0),(811,1,0)]) (.node (142540009,7,[(2,3,0),(3,1,0),(13,2,0),(113,1,0),(311,1,0)]) .leaf .leaf) .leaf) (.node (4800709,22,[(2,2,0),(3,5,0),(11,1,0),(449,1,0)]) .leaf .leaf))))

private def certTree_s73 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1420919,11,[(2,1,0),(710459,1,199)]) (.node (302579,2,[(2,1,0),(151289,1,327)]) (.node (28307389931,2,[(2,1,0),(5,1,0),(59,1,0),(191,1,0),(251197,1,583)]) (.node (651372539,2,[(2,1,0),(29,1,0),(79,1,0),(142159,1,1095)]) (.node (28976921,3,[(2,3,0),(5,1,0),(7,1,0),(37,1,0),(2797,1,0)]) .leaf .leaf) .leaf) (.node (562875767,5,[(2,1,0),(647,1,0),(434989,1,1607)]) (.node (5135029,2,[(2,2,0),(3,1,0),(427919,1,2631)]) .leaf .leaf) .leaf)) (.node (16104331,2,[(2,1,0),(3,2,0),(5,1,0),(11,1,0),(16267,1,0)]) (.node (1410413,2,[(2,2,0),(503,1,0),(701,1,0)]) (.node (5262701,2,[(2,2,0),(5,2,0),(52627,1,0)]) .leaf .leaf) .leaf) (.node (345216581,2,[(2,2,0),(5,1,0),(29,1,0),(595201,1,1863)]) .leaf .leaf))) (.node (304331,2,[(2,1,0),(5,1,0),(13,1,0),(2341,1,0)]) (.node (304048991,7,[(2,1,0),(5,1,0),(7,1,0),(257,1,0),(16901,1,0)]) (.node (243469,2,[(2,2,0),(3,2,0),(6763,1,0)]) (.node (1793171,2,[(2,1,0),(5,1,0),(179317,1,2247)]) .leaf .leaf) .leaf) (.node (294191281,7,[(2,4,0),(3,2,0),(5,1,0),(89,1,0),(4591,1,0)]) .leaf .leaf)) (.node (156257,3,[(2,5,0),(19,1,0),(257,1,0)]) (.node (234653,2,[(2,2,0),(11,1,0),(5333,1,0)]) (.node (6848951,7,[(2,1,0),(5,2,0),(136979,1,2503)]) .leaf .leaf) .leaf) (.node (518427641,3,[(2,3,0),(5,1,0),(12960691,1,1991)]) .leaf .leaf))))

private def certTree_s74 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (94307,2,[(2,1,0),(61,1,0),(773,1,0)]) (.node (351731,2,[(2,1,0),(5,1,0),(17,1,0),(2069,1,0)]) (.node (6002627,2,[(2,1,0),(7,1,0),(428759,1,551)]) (.node (1493447,5,[(2,1,0),(746723,1,1063)]) (.node (143904281,6,[(2,3,0),(5,1,0),(13,1,0),(276739,1,2087)]) .leaf .leaf) .leaf) (.node (232549,2,[(2,2,0),(3,1,0),(19379,1,0)]) (.node (166147,3,[(2,1,0),(3,1,0),(27691,1,0)]) .leaf .leaf) .leaf)) (.node (46362647,7,[(2,1,0),(11,1,0),(2107393,1,807)]) (.node (779024173,2,[(2,2,0),(3,1,0),(31,1,0),(73,1,0),(28687,1,0)]) (.node (2416103,5,[(2,1,0),(13,1,0),(92927,1,2343)]) .leaf .leaf) .leaf) (.node (1050853,2,[(2,2,0),(3,1,0),(11,1,0),(19,1,0),(419,1,0)]) .leaf .leaf))) (.node (8497337,3,[(2,3,0),(347,1,0),(3061,1,0)]) (.node (3746786803,3,[(2,1,0),(3,1,0),(11,1,0),(23,1,0),(2468239,1,679)]) (.node (495799,3,[(2,1,0),(3,1,0),(82633,1,1191)]) (.node (1044737,5,[(2,8,0),(7,1,0),(11,1,0),(53,1,0)]) .leaf .leaf) .leaf) (.node (144487921,11,[(2,4,0),(3,1,0),(5,1,0),(602033,1,1703)]) (.node (2076059,2,[(2,1,0),(1038029,1,2727)]) .leaf .leaf) .leaf)) (.node (18232759,6,[(2,1,0),(3,2,0),(1012931,1,935)]) (.node (99571,2,[(2,1,0),(3,1,0),(5,1,0),(3319,1,0)]) (.node (2839291577,3,[(2,3,0),(11,1,0),(1993,1,0),(16189,1,0)]) .leaf .leaf) .leaf) (.node (696079,6,[(2,1,0),(3,2,0),(38671,1,0)]) .leaf .leaf))))

private def certTree_s75 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1071335873,3,[(2,6,0),(3701,1,0),(4523,1,0)]) (.node (20557213,2,[(2,2,0),(3,1,0),(13,1,0),(131777,1,359)]) (.node (117505669,10,[(2,2,0),(3,1,0),(7,1,0),(457,1,0),(3061,1,0)]) (.node (377173,6,[(2,2,0),(3,2,0),(10477,1,0)]) (.node (1600240151,11,[(2,1,0),(5,2,0),(31,1,0),(593,1,0),(1741,1,0)]) .leaf .leaf) .leaf) (.node (15171229,2,[(2,2,0),(3,2,0),(421423,1,1639)]) (.node (92467,2,[(2,1,0),(3,2,0),(11,1,0),(467,1,0)]) .leaf .leaf) .leaf)) (.node (214517,2,[(2,2,0),(53629,1,0)]) (.node (2640823,3,[(2,1,0),(3,1,0),(233,1,0),(1889,1,0)]) (.node (133152001,13,[(2,8,0),(3,1,0),(5,3,0),(19,1,0),(73,1,0)]) .leaf .leaf) .leaf) (.node (3087281,11,[(2,4,0),(5,1,0),(7,1,0),(37,1,0),(149,1,0)]) .leaf .leaf))) (.node (135257,5,[(2,3,0),(11,1,0),(29,1,0),(53,1,0)]) (.node (15132251,2,[(2,1,0),(5,3,0),(7,1,0),(8647,1,0)]) (.node (147719863,3,[(2,1,0),(3,4,0),(911851,1,1255)]) (.node (1020001,7,[(2,5,0),(3,1,0),(5,4,0),(17,1,0)]) .leaf .leaf) .leaf) (.node (102797,2,[(2,2,0),(31,1,0),(829,1,0)]) .leaf .leaf)) (.node (455779873,5,[(2,5,0),(3,4,0),(101,1,0),(1741,1,0)]) (.node (4507337,3,[(2,3,0),(563417,1,1511)]) (.node (265123,2,[(2,1,0),(3,2,0),(11,1,0),(13,1,0),(103,1,0)]) .leaf .leaf) .leaf) (.node (2573057,3,[(2,8,0),(19,1,0),(23,2,0)]) .leaf .leaf))))

private def certTree_s76 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (184172171,10,[(2,1,0),(5,1,0),(7,1,0),(13,1,0),(202387,1,151)]) (.node (360696221,2,[(2,2,0),(5,1,0),(149,1,0),(121039,1,279)]) (.node (20611693,2,[(2,2,0),(3,3,0),(29,1,0),(6581,1,0)]) (.node (89521,14,[(2,4,0),(3,1,0),(5,1,0),(373,1,0)]) (.node (4162757,2,[(2,2,0),(13,1,0),(17,2,0),(277,1,0)]) .leaf .leaf) .leaf) (.node (851589239,7,[(2,1,0),(73,1,0),(5832803,1,1559)]) (.node (1512289,17,[(2,5,0),(3,2,0),(59,1,0),(89,1,0)]) .leaf .leaf) .leaf)) (.node (786410071,6,[(2,1,0),(3,1,0),(5,1,0),(383,1,0),(68443,1,0)]) (.node (6848867,2,[(2,1,0),(3424433,1,1303)]) (.node (16958189,2,[(2,2,0),(13,1,0),(326119,1,2327)]) .leaf .leaf) .leaf) (.node (1923991,3,[(2,1,0),(3,1,0),(5,1,0),(59,1,0),(1087,1,0)]) .leaf .leaf))) (.node (30043289329,19,[(2,4,0),(3,1,0),(13,1,0),(48146297,1,407)]) (.node (3258161,3,[(2,4,0),(5,1,0),(139,1,0),(293,1,0)]) (.node (196897159,3,[(2,1,0),(3,2,0),(23,1,0),(475597,1,1175)]) (.node (68973259,2,[(2,1,0),(3,1,0),(11495543,1,2199)]) .leaf .leaf) .leaf) (.node (4189091,2,[(2,1,0),(5,1,0),(418909,1,1687)]) (.node (632271349,7,[(2,2,0),(3,2,0),(1987,1,0),(8839,1,0)]) .leaf .leaf) .leaf)) (.node (495418603,2,[(2,1,0),(3,1,0),(7,1,0),(11795681,1,919)]) (.node (471280811,7,[(2,1,0),(5,1,0),(7,1,0),(11,1,0),(13,1,0),(23,2,0),(89,1,0)]) (.node (13050847,3,[(2,1,0),(3,2,0),(499,1,0),(1453,1,0)]) .leaf .leaf) .leaf) (.node (17372447,5,[(2,1,0),(7,1,0),(13,1,0),(53,1,0),(1801,1,0)]) .leaf .leaf))))

private def certTree_s77 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1117309,2,[(2,2,0),(3,1,0),(17,1,0),(5477,1,0)]) (.node (15547309,2,[(2,2,0),(3,1,0),(7,2,0),(137,1,0),(193,1,0)]) (.node (147865649,3,[(2,4,0),(7,1,0),(43,1,0),(30703,1,0)]) (.node (19120943,5,[(2,1,0),(1093,1,0),(8747,1,0)]) (.node (578402789,2,[(2,2,0),(19,1,0),(7610563,1,2135)]) .leaf .leaf) .leaf) (.node (11055829,6,[(2,2,0),(3,1,0),(7,1,0),(131617,1,1623)]) (.node (1489783,6,[(2,1,0),(3,1,0),(7,1,0),(79,1,0),(449,1,0)]) .leaf .leaf) .leaf)) (.node (450033823,3,[(2,1,0),(3,2,0),(7,1,0),(431,1,0),(8287,1,0)]) (.node (39081307,2,[(2,1,0),(3,1,0),(11,2,0),(53831,1,0)]) (.node (107454199,13,[(2,1,0),(3,1,0),(67,1,0),(267299,1,2391)]) .leaf .leaf) .leaf) (.node (719849057,3,[(2,5,0),(22495283,1,1879)]) .leaf .leaf))) (.node (369851,2,[(2,1,0),(5,2,0),(13,1,0),(569,1,0)]) (.node (8444983,3,[(2,1,0),(3,1,0),(7,1,0),(13,1,0),(15467,1,0)]) (.node (106085891,2,[(2,1,0),(5,1,0),(23,1,0),(379,1,0),(1217,1,0)]) (.node (919939,2,[(2,1,0),(3,1,0),(17,1,0),(29,1,0),(311,1,0)]) .leaf .leaf) .leaf) (.node (227693,2,[(2,2,0),(56923,1,0)]) .leaf .leaf)) (.node (573473,3,[(2,5,0),(17921,1,0)]) (.node (29789953,13,[(2,8,0),(3,1,0),(79,1,0),(491,1,0)]) (.node (48011323,2,[(2,1,0),(3,1,0),(53,1,0),(150979,1,2519)]) .leaf .leaf) .leaf) (.node (77655607,6,[(2,1,0),(3,1,0),(7,1,0),(1848943,1,2007)]) .leaf .leaf))))

private def certTree_s78 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (12496247,5,[(2,1,0),(7,1,0),(373,1,0),(2393,1,0)]) (.node (1582991,13,[(2,1,0),(5,1,0),(311,1,0),(509,1,0)]) (.node (15146471411,7,[(2,1,0),(5,1,0),(7,1,0),(61,1,0),(113,1,0),(31391,1,0)]) (.node (61199519,17,[(2,1,0),(31,1,0),(987089,1,1079)]) (.node (203518967,5,[(2,1,0),(7,1,0),(59,1,0),(246391,1,2103)]) .leaf .leaf) .leaf) (.node (55368671,7,[(2,1,0),(5,1,0),(7,1,0),(223,1,0),(3547,1,0)]) (.node (158573,2,[(2,2,0),(29,1,0),(1367,1,0)]) .leaf .leaf) .leaf)) (.node (7263163,2,[(2,1,0),(3,3,0),(134503,1,823)]) (.node (187337,3,[(2,3,0),(23417,1,0)]) (.node (9229711,3,[(2,1,0),(3,1,0),(5,1,0),(7,1,0),(43951,1,0)]) .leaf .leaf) .leaf) (.node (1435571,2,[(2,1,0),(5,1,0),(89,1,0),(1613,1,0)]) .leaf .leaf))) (.node (15108889,7,[(2,3,0),(3,1,0),(629537,1,439)]) (.node (14657437,2,[(2,2,0),(3,4,0),(19,1,0),(2381,1,0)]) (.node (405949,2,[(2,2,0),(3,1,0),(33829,1,0)]) (.node (4015756907,5,[(2,1,0),(7,1,0),(286839779,1,2231)]) .leaf .leaf) .leaf) (.node (5345569,7,[(2,5,0),(3,3,0),(23,1,0),(269,1,0)]) .leaf .leaf)) (.node (466649,3,[(2,3,0),(7,1,0),(13,1,0),(641,1,0)]) (.node (165817,15,[(2,3,0),(3,2,0),(7,2,0),(47,1,0)]) (.node (4416931667,2,[(2,1,0),(7,1,0),(97,1,0),(3252527,1,2487)]) .leaf .leaf) .leaf) (.node (198823,3,[(2,1,0),(3,1,0),(13,1,0),(2549,1,0)]) .leaf .leaf))))

private def certTree_s79 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (2640707,2,[(2,1,0),(1320353,1,247)]) (.node (614741,2,[(2,2,0),(5,1,0),(7,1,0),(4391,1,0)]) (.node (3833899,2,[(2,1,0),(3,1,0),(139,1,0),(4597,1,0)]) (.node (216384229,2,[(2,2,0),(3,2,0),(17,1,0),(131,1,0),(2699,1,0)]) (.node (12196213,2,[(2,2,0),(3,1,0),(7,1,0),(145193,1,2167)]) .leaf .leaf) .leaf) (.node (207239,7,[(2,1,0),(103619,1,1655)]) (.node (7435639,3,[(2,1,0),(3,4,0),(7,1,0),(79,1,0),(83,1,0)]) .leaf .leaf) .leaf)) (.node (95261,2,[(2,2,0),(5,1,0),(11,1,0),(433,1,0)]) (.node (124489,11,[(2,3,0),(3,2,0),(7,1,0),(13,1,0),(19,1,0)]) (.node (15602773,2,[(2,2,0),(3,1,0),(947,1,0),(1373,1,0)]) .leaf .leaf) .leaf) (.node (280864273,10,[(2,4,0),(3,1,0),(13,1,0),(450103,1,1911)]) .leaf .leaf))) (.node (136142233,5,[(2,3,0),(3,1,0),(89,1,0),(63737,1,0)]) (.node (127643,2,[(2,1,0),(19,1,0),(3359,1,0)]) (.node (556912903,3,[(2,1,0),(3,1,0),(7,1,0),(13,1,0),(83,1,0),(12289,1,0)]) (.node (19696093,5,[(2,2,0),(3,1,0),(13,1,0),(126257,1,2295)]) .leaf .leaf) .leaf) (.node (70476229,6,[(2,2,0),(3,2,0),(61,1,0),(67,1,0),(479,1,0)]) .leaf .leaf)) (.node (3474108300191,7,[(2,1,0),(5,1,0),(11,1,0),(31582802729,1,1015)]) (.node (136163,2,[(2,1,0),(13,1,0),(5237,1,0)]) (.node (37589441,6,[(2,6,0),(5,1,0),(7,1,0),(97,1,0),(173,1,0)]) .leaf .leaf) .leaf) (.node (30949223,5,[(2,1,0),(31,1,0),(499181,1,2039)]) .leaf .leaf))))

private def certTree_s80 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (3565403773,2,[(2,2,0),(3,1,0),(7,1,0),(3803,1,0),(11161,1,0)]) (.node (1646173,5,[(2,2,0),(3,2,0),(11,1,0),(4157,1,0)]) (.node (6927523,2,[(2,1,0),(3,1,0),(7,2,0),(23563,1,0)]) (.node (4483807,3,[(2,1,0),(3,1,0),(29,1,0),(73,1,0),(353,1,0)]) (.node (14349193,10,[(2,3,0),(3,1,0),(11,1,0),(13,1,0),(37,1,0),(113,1,0)]) .leaf .leaf) .leaf) (.node (54741419,2,[(2,1,0),(211,1,0),(129719,1,1539)]) (.node (153636319,3,[(2,1,0),(3,3,0),(11,1,0),(19,1,0),(13613,1,0)]) .leaf .leaf) .leaf)) (.node (118244053,6,[(2,2,0),(3,2,0),(1021,1,0),(3217,1,0)]) (.node (823173733,2,[(2,2,0),(3,3,0),(227,1,0),(33577,1,0)]) (.node (471299,2,[(2,1,0),(71,1,0),(3319,1,0)]) .leaf .leaf) .leaf) (.node (241336409,3,[(2,3,0),(1847,1,0),(16333,1,0)]) .leaf .leaf))) (.node (628939,3,[(2,1,0),(3,3,0),(19,1,0),(613,1,0)]) (.node (306821,2,[(2,2,0),(5,1,0),(23,2,0),(29,1,0)]) (.node (284267,2,[(2,1,0),(89,1,0),(1597,1,0)]) (.node (7171939,10,[(2,1,0),(3,2,0),(398441,1,2179)]) .leaf .leaf) .leaf) (.node (104295229,2,[(2,2,0),(3,1,0),(8691269,1,1667)]) (.node (280897909,7,[(2,2,0),(3,1,0),(23408159,1,2691)]) .leaf .leaf) .leaf)) (.node (187463,5,[(2,1,0),(11,1,0),(8521,1,0)]) (.node (3007019,2,[(2,1,0),(7,1,0),(214787,1,1411)]) (.node (2095167869,2,[(2,2,0),(89,3,0),(743,1,0)]) .leaf .leaf) .leaf) (.node (624329,3,[(2,3,0),(78041,1,0)]) .leaf .leaf))))

private def certTree_s81 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (54294592631,11,[(2,1,0),(5,1,0),(1571,1,0),(3456053,1,195)]) (.node (44609051,2,[(2,1,0),(5,2,0),(37,1,0),(24113,1,0)]) (.node (7623229,6,[(2,2,0),(3,1,0),(137,1,0),(4637,1,0)]) (.node (3781303,5,[(2,1,0),(3,1,0),(7,1,0),(90031,1,1091)]) (.node (127037,2,[(2,2,0),(7,1,0),(13,1,0),(349,1,0)]) .leaf .leaf) .leaf) (.node (53217253,2,[(2,2,0),(3,2,0),(11,2,0),(19,1,0),(643,1,0)]) (.node (602260907,2,[(2,1,0),(13,2,0),(1781837,1,2627)]) .leaf .leaf) .leaf)) (.node (4161667,2,[(2,1,0),(3,1,0),(23,1,0),(53,1,0),(569,1,0)]) (.node (573953,3,[(2,9,0),(19,1,0),(59,1,0)]) (.node (152572141,17,[(2,2,0),(3,3,0),(5,1,0),(7,1,0),(181,1,0),(223,1,0)]) .leaf .leaf) .leaf) (.node (309232489,14,[(2,3,0),(3,1,0),(937,1,0),(13751,1,0)]) .leaf .leaf))) (.node (109661,3,[(2,2,0),(5,1,0),(5483,1,0)]) (.node (6660763,13,[(2,1,0),(3,1,0),(1110127,1,707)]) (.node (434249,3,[(2,3,0),(17,1,0),(31,1,0),(103,1,0)]) (.node (76309643149,10,[(2,2,0),(3,1,0),(6359136929,1,2243)]) .leaf .leaf) .leaf) (.node (1610293,2,[(2,2,0),(3,1,0),(134191,1,1731)]) .leaf .leaf)) (.node (4599587,2,[(2,1,0),(23,1,0),(99991,1,963)]) (.node (64494653,2,[(2,2,0),(79,1,0),(83,1,0),(2459,1,0)]) (.node (637841,21,[(2,4,0),(5,1,0),(7,1,0),(17,1,0),(67,1,0)]) .leaf .leaf) .leaf) (.node (35555917,5,[(2,2,0),(3,1,0),(11,1,0),(19,1,0),(14177,1,0)]) .leaf .leaf))))

private def certTree_s82 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (22600609,13,[(2,5,0),(3,1,0),(47,1,0),(5009,1,0)]) (.node (204061369,11,[(2,3,0),(3,1,0),(7,1,0),(19,1,0),(63929,1,0)]) (.node (64128139,2,[(2,1,0),(3,1,0),(10688023,1,547)]) (.node (70205777,3,[(2,4,0),(41,1,0),(107021,1,1059)]) (.node (997422889,13,[(2,3,0),(3,1,0),(7,1,0),(11,1,0),(373,1,0),(1447,1,0)]) .leaf .leaf) .leaf) (.node (3534613,5,[(2,2,0),(3,1,0),(294551,1,1571)]) (.node (442501,6,[(2,2,0),(3,1,0),(5,4,0),(59,1,0)]) .leaf .leaf) .leaf)) (.node (114854189,2,[(2,2,0),(28713547,1,803)]) (.node (230736241,11,[(2,4,0),(3,2,0),(5,1,0),(7,1,0),(17,1,0),(2693,1,0)]) (.node (872080273,5,[(2,4,0),(3,2,0),(7,1,0),(865159,1,2339)]) .leaf .leaf) .leaf) (.node (6017887,5,[(2,1,0),(3,2,0),(7,2,0),(6823,1,0)]) .leaf .leaf))) (.node (416797,2,[(2,2,0),(3,1,0),(47,1,0),(739,1,0)]) (.node (58034023,5,[(2,1,0),(3,1,0),(17,1,0),(137,1,0),(4153,1,0)]) (.node (928603979,2,[(2,1,0),(23,1,0),(20187043,1,1187)]) (.node (721943351,19,[(2,1,0),(5,2,0),(773,1,0),(18679,1,0)]) .leaf .leaf) .leaf) (.node (530227,5,[(2,1,0),(3,5,0),(1091,1,0)]) (.node (135117679,3,[(2,1,0),(3,1,0),(22519613,1,2723)]) .leaf .leaf) .leaf)) (.node (3129523,2,[(2,1,0),(3,1,0),(11,1,0),(47417,1,0)]) (.node (410103137,3,[(2,5,0),(12815723,1,1443)]) (.node (970537,5,[(2,3,0),(3,1,0),(7,1,0),(53,1,0),(109,1,0)]) .leaf .leaf) .leaf) (.node (1933277,2,[(2,2,0),(107,1,0),(4517,1,0)]) .leaf .leaf))))

private def certTree_s83 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1801153819,2,[(2,1,0),(3,2,0),(1601,1,0),(62501,1,0)]) (.node (49885991,11,[(2,1,0),(5,1,0),(7,1,0),(11,1,0),(17,1,0),(37,1,0),(103,1,0)]) (.node (34550981,2,[(2,2,0),(5,1,0),(389,1,0),(4441,1,0)]) (.node (750133,7,[(2,2,0),(3,2,0),(67,1,0),(311,1,0)]) (.node (212873,3,[(2,3,0),(11,1,0),(41,1,0),(59,1,0)]) .leaf .leaf) .leaf) (.node (1841659,3,[(2,1,0),(3,1,0),(7,1,0),(13,1,0),(3373,1,0)]) (.node (3804551,7,[(2,1,0),(5,2,0),(76091,1,0)]) .leaf .leaf) .leaf)) (.node (134839,3,[(2,1,0),(3,3,0),(11,1,0),(227,1,0)]) (.node (755260579,2,[(2,1,0),(3,3,0),(47,1,0),(297581,1,1379)]) (.node (358333932917,2,[(2,2,0),(89583483229,1,2403)]) .leaf .leaf) .leaf) (.node (11262973,2,[(2,2,0),(3,1,0),(7,1,0),(19,1,0),(7057,1,0)]) .leaf .leaf))) (.node (211339,2,[(2,1,0),(3,2,0),(59,1,0),(199,1,0)]) (.node (9891151,3,[(2,1,0),(3,1,0),(5,2,0),(23,1,0),(47,1,0),(61,1,0)]) (.node (354881,3,[(2,6,0),(5,1,0),(1109,1,0)]) (.node (136309,2,[(2,2,0),(3,1,0),(37,1,0),(307,1,0)]) .leaf .leaf) .leaf) (.node (818818369,7,[(2,6,0),(3,1,0),(167,1,0),(25537,1,0)]) .leaf .leaf)) (.node (157769,3,[(2,3,0),(13,1,0),(37,1,0),(41,1,0)]) (.node (5842097,3,[(2,4,0),(13,1,0),(28087,1,0)]) (.node (39829001,3,[(2,3,0),(5,3,0),(39829,1,0)]) .leaf .leaf) .leaf) (.node (2546312597,2,[(2,2,0),(31,1,0),(43,1,0),(477553,1,2019)]) .leaf .leaf))))

private def certTree_s84 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1155456259,2,[(2,1,0),(3,1,0),(11,1,0),(157,1,0),(111509,1,147)]) (.node (18232939,2,[(2,1,0),(3,4,0),(29,1,0),(3881,1,0)]) (.node (533009,3,[(2,4,0),(7,1,0),(4759,1,0)]) (.node (42276149,2,[(2,2,0),(229,1,0),(46153,1,0)]) (.node (1485563161,14,[(2,3,0),(3,1,0),(5,1,0),(12379693,1,2067)]) .leaf .leaf) .leaf) (.node (135862511,7,[(2,1,0),(5,1,0),(7,1,0),(1940893,1,1555)]) (.node (2740832559431,7,[(2,1,0),(5,1,0),(7,1,0),(31,1,0),(1263056479,1,2579)]) .leaf .leaf) .leaf)) (.node (136057,5,[(2,3,0),(3,1,0),(5669,1,0)]) (.node (1874461,6,[(2,2,0),(3,1,0),(5,1,0),(7,1,0),(4463,1,0)]) (.node (3678979,2,[(2,1,0),(3,1,0),(613163,1,2323)]) .leaf .leaf) .leaf) (.node (374359,3,[(2,1,0),(3,1,0),(43,1,0),(1451,1,0)]) .leaf .leaf))) (.node (54302203,2,[(2,1,0),(3,2,0),(47,1,0),(64187,1,0)]) (.node (1638053,2,[(2,2,0),(13,1,0),(17,2,0),(109,1,0)]) (.node (61230781,2,[(2,2,0),(3,2,0),(5,1,0),(13,1,0),(137,1,0),(191,1,0)]) (.node (130631,7,[(2,1,0),(5,1,0),(13063,1,0)]) .leaf .leaf) .leaf) (.node (547817,3,[(2,3,0),(68477,1,0)]) (.node (107999,13,[(2,1,0),(11,1,0),(4909,1,0)]) .leaf .leaf) .leaf)) (.node (2402401,19,[(2,5,0),(3,1,0),(5,2,0),(7,1,0),(11,1,0),(13,1,0)]) (.node (165354041,3,[(2,3,0),(5,1,0),(433,1,0),(9547,1,0)]) (.node (9610259,2,[(2,1,0),(7,1,0),(257,1,0),(2671,1,0)]) .leaf .leaf) .leaf) (.node (409027,13,[(2,1,0),(3,1,0),(68171,1,0)]) .leaf .leaf))))

private def certTree_s85 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (2070797,2,[(2,2,0),(7,1,0),(13,1,0),(5689,1,0)]) (.node (18592859,2,[(2,1,0),(2083,1,0),(4463,1,0)]) (.node (261727861,6,[(2,2,0),(3,1,0),(5,1,0),(1087,1,0),(4013,1,0)]) (.node (11703403,2,[(2,1,0),(3,2,0),(650189,1,1107)]) (.node (2724004951,3,[(2,1,0),(3,1,0),(5,2,0),(103,1,0),(157,1,0),(1123,1,0)]) .leaf .leaf) .leaf) (.node (18602191,6,[(2,1,0),(3,3,0),(5,1,0),(68897,1,0)]) (.node (159946907,2,[(2,1,0),(7,1,0),(11424779,1,2643)]) .leaf .leaf) .leaf)) (.node (14590501,6,[(2,2,0),(3,1,0),(5,3,0),(71,1,0),(137,1,0)]) (.node (265093,2,[(2,2,0),(3,1,0),(22091,1,0)]) (.node (177848602543,3,[(2,1,0),(3,2,0),(13,1,0),(760036763,1,2387)]) .leaf .leaf) .leaf) (.node (2458969787,2,[(2,1,0),(7,1,0),(13,1,0),(31,1,0),(59,1,0),(83,1,0),(89,1,0)]) .leaf .leaf))) (.node (13206041,6,[(2,3,0),(5,1,0),(37,1,0),(8923,1,0)]) (.node (30415337,3,[(2,3,0),(7,1,0),(543131,1,723)]) (.node (285542627,2,[(2,1,0),(1213,1,0),(117701,1,1235)]) (.node (600397309,2,[(2,2,0),(3,2,0),(7,1,0),(2382529,1,2259)]) .leaf .leaf) .leaf) (.node (1046522627,2,[(2,1,0),(1327,1,0),(394319,1,1747)]) .leaf .leaf)) (.node (7706327,5,[(2,1,0),(3853163,1,979)]) (.node (1492823,5,[(2,1,0),(746411,1,1491)]) (.node (34515883,2,[(2,1,0),(3,4,0),(17,1,0),(83,1,0),(151,1,0)]) .leaf .leaf) .leaf) (.node (1521078133,2,[(2,2,0),(3,1,0),(7,1,0),(2099,1,0),(8627,1,0)]) .leaf .leaf))))

private def certTree_s86 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (4673527,3,[(2,1,0),(3,1,0),(11,1,0),(13,2,0),(419,1,0)]) (.node (107621,2,[(2,2,0),(5,1,0),(5381,1,0)]) (.node (133919,7,[(2,1,0),(66959,1,0)]) (.node (85333,5,[(2,2,0),(3,1,0),(13,1,0),(547,1,0)]) (.node (1142575363,5,[(2,1,0),(3,3,0),(21158803,1,2099)]) .leaf .leaf) .leaf) (.node (348569059,2,[(2,1,0),(3,1,0),(1307,1,0),(44449,1,0)]) (.node (2951801,3,[(2,3,0),(5,2,0),(14759,1,0)]) .leaf .leaf) .leaf)) (.node (2568739,2,[(2,1,0),(3,1,0),(47,1,0),(9109,1,0)]) (.node (39438571,3,[(2,1,0),(3,1,0),(5,1,0),(89,1,0),(14771,1,0)]) (.node (4992499,2,[(2,1,0),(3,2,0),(7,1,0),(39623,1,0)]) .leaf .leaf) .leaf) (.node (121368293,2,[(2,2,0),(449,1,0),(67577,1,0)]) .leaf .leaf))) (.node (8700113,3,[(2,4,0),(79,1,0),(6883,1,0)]) (.node (24453137,3,[(2,4,0),(1528321,1,691)]) (.node (147209831,13,[(2,1,0),(5,1,0),(14720983,1,1203)]) (.node (7788527,5,[(2,1,0),(293,1,0),(13291,1,0)]) .leaf .leaf) .leaf) (.node (5485189,11,[(2,2,0),(3,1,0),(457099,1,1715)]) .leaf .leaf)) (.node (380991431,7,[(2,1,0),(5,1,0),(2531,1,0),(15053,1,0)]) (.node (31779607,3,[(2,1,0),(3,1,0),(23,1,0),(421,1,0),(547,1,0)]) (.node (1292402687,5,[(2,1,0),(19,1,0),(34010597,1,2483)]) .leaf .leaf) .leaf) (.node (1500857,3,[(2,3,0),(7,1,0),(26801,1,0)]) .leaf .leaf))))

private def certTree_s87 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (205967,5,[(2,1,0),(102983,1,243)]) (.node (163309,2,[(2,2,0),(3,1,0),(31,1,0),(439,1,0)]) (.node (22991659,2,[(2,1,0),(3,1,0),(113,1,0),(33911,1,0)]) (.node (657827,2,[(2,1,0),(13,1,0),(25301,1,0)]) (.node (1173853,5,[(2,2,0),(3,4,0),(3623,1,0)]) .leaf .leaf) .leaf) (.node (82428433,7,[(2,4,0),(3,1,0),(421,1,0),(4079,1,0)]) (.node (3770317,2,[(2,2,0),(3,2,0),(11,1,0),(9521,1,0)]) .leaf .leaf) .leaf)) (.node (2540983,3,[(2,1,0),(3,1,0),(423497,1,883)]) (.node (129917,2,[(2,2,0),(32479,1,0)]) (.node (16321871,11,[(2,1,0),(5,1,0),(17,1,0),(67,1,0),(1433,1,0)]) .leaf .leaf) .leaf) (.node (534765797,2,[(2,2,0),(6271,1,0),(21319,1,0)]) .leaf .leaf))) (.node (426631,3,[(2,1,0),(3,1,0),(5,1,0),(14221,1,0)]) (.node (2226199,23,[(2,1,0),(3,1,0),(13,1,0),(28541,1,0)]) (.node (180177071,7,[(2,1,0),(5,1,0),(67,1,0),(268921,1,1267)]) (.node (82067,2,[(2,1,0),(37,1,0),(1109,1,0)]) .leaf .leaf) .leaf) (.node (21669257,3,[(2,3,0),(7,1,0),(47,1,0),(8233,1,0)]) .leaf .leaf)) (.node (127663,3,[(2,1,0),(3,1,0),(21277,1,0)]) (.node (3523337,3,[(2,3,0),(31,1,0),(14207,1,0)]) (.node (12838153,7,[(2,3,0),(3,1,0),(534923,1,2547)]) .leaf .leaf) .leaf) (.node (1483087,5,[(2,1,0),(3,1,0),(11,1,0),(23,1,0),(977,1,0)]) .leaf .leaf))))

private def certTree_s88 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (43514377663,3,[(2,1,0),(3,1,0),(7,1,0),(31,1,0),(33421181,1,139)]) (.node (2077080853,14,[(2,2,0),(3,1,0),(7,1,0),(11,1,0),(2247923,1,267)]) (.node (90916279,3,[(2,1,0),(3,1,0),(15152713,1,523)]) (.node (201769,37,[(2,3,0),(3,1,0),(7,1,0),(1201,1,0)]) (.node (13410491,2,[(2,1,0),(5,1,0),(461,1,0),(2909,1,0)]) .leaf .leaf) .leaf) (.node (8475391,6,[(2,1,0),(3,2,0),(5,1,0),(7,1,0),(11,1,0),(1223,1,0)]) (.node (590659,2,[(2,1,0),(3,1,0),(98443,1,2571)]) .leaf .leaf) .leaf)) (.node (24875863,10,[(2,1,0),(3,1,0),(11,1,0),(17,1,0),(22171,1,0)]) (.node (709153,5,[(2,5,0),(3,1,0),(83,1,0),(89,1,0)]) (.node (8567593,5,[(2,3,0),(3,1,0),(11,1,0),(17,1,0),(23,1,0),(83,1,0)]) .leaf .leaf) .leaf) (.node (2391601241,3,[(2,3,0),(5,1,0),(7,1,0),(1373,1,0),(6221,1,0)]) .leaf .leaf))) (.node (4611768379,2,[(2,1,0),(3,1,0),(7,2,0),(239,1,0),(65633,1,0)]) (.node (4765831519,3,[(2,1,0),(3,1,0),(7,1,0),(23,1,0),(4933573,1,651)]) (.node (505811,2,[(2,1,0),(5,1,0),(50581,1,0)]) (.node (37463925641,3,[(2,3,0),(5,1,0),(19,1,0),(227,1,0),(217157,1,2187)]) .leaf .leaf) .leaf) (.node (1131447881,6,[(2,3,0),(5,1,0),(28286197,1,1675)]) (.node (491464879,3,[(2,1,0),(3,1,0),(149,1,0),(549737,1,2699)]) .leaf .leaf) .leaf)) (.node (379470461,2,[(2,2,0),(5,1,0),(53,1,0),(271,1,0),(1321,1,0)]) (.node (228013,2,[(2,2,0),(3,1,0),(19001,1,0)]) (.node (1841711,7,[(2,1,0),(5,1,0),(13,1,0),(31,1,0),(457,1,0)]) .leaf .leaf) .leaf) (.node (513203893,5,[(2,2,0),(3,1,0),(42766991,1,1931)]) .leaf .leaf))))

private def certTree_s89 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1449673,10,[(2,3,0),(3,1,0),(7,1,0),(8629,1,0)]) (.node (227316079,3,[(2,1,0),(3,3,0),(11,1,0),(17,1,0),(22511,1,0)]) (.node (910457,3,[(2,3,0),(73,1,0),(1559,1,0)]) (.node (408154877717,2,[(2,2,0),(1087,1,0),(93871867,1,1099)]) (.node (1525293167,5,[(2,1,0),(61,1,0),(12502403,1,2123)]) .leaf .leaf) .leaf) (.node (160858727,5,[(2,1,0),(7,1,0),(17,1,0),(675877,1,1611)]) (.node (8356013,2,[(2,2,0),(7,1,0),(167,1,0),(1787,1,0)]) .leaf .leaf) .leaf)) (.node (148596199,3,[(2,1,0),(3,1,0),(1787,1,0),(13859,1,0)]) (.node (24661331,2,[(2,1,0),(5,1,0),(907,1,0),(2719,1,0)]) (.node (73530871,3,[(2,1,0),(3,1,0),(5,1,0),(7,2,0),(50021,1,0)]) .leaf .leaf) .leaf) (.node (944729,3,[(2,3,0),(269,1,0),(439,1,0)]) .leaf .leaf))) (.node (21911839,3,[(2,1,0),(3,1,0),(13,1,0),(280921,1,459)]) (.node (84407,5,[(2,1,0),(7,1,0),(6029,1,0)]) (.node (154878167,5,[(2,1,0),(83,1,0),(933001,1,1227)]) (.node (107392001,3,[(2,10,0),(5,3,0),(839,1,0)]) .leaf .leaf) .leaf) (.node (2006341,2,[(2,2,0),(3,1,0),(5,1,0),(7,1,0),(17,1,0),(281,1,0)]) .leaf .leaf)) (.node (237006227,2,[(2,1,0),(9187,1,0),(12899,1,0)]) (.node (275792689,11,[(2,4,0),(3,4,0),(241,1,0),(883,1,0)]) (.node (332147,2,[(2,1,0),(17,1,0),(9769,1,0)]) .leaf .leaf) .leaf) (.node (1441872917,2,[(2,2,0),(11,1,0),(59,1,0),(555421,1,1995)]) .leaf .leaf))))

private def certTree_s90 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (5750443,2,[(2,1,0),(3,2,0),(319469,1,171)]) (.node (593214911,7,[(2,1,0),(5,1,0),(59,1,0),(263,1,0),(3823,1,0)]) (.node (367721,3,[(2,3,0),(5,1,0),(29,1,0),(317,1,0)]) (.node (2699621,2,[(2,2,0),(5,1,0),(7,1,0),(11,1,0),(1753,1,0)]) (.node (82039,15,[(2,1,0),(3,1,0),(11,2,0),(113,1,0)]) .leaf .leaf) .leaf) (.node (150651253,2,[(2,2,0),(3,5,0),(154991,1,1579)]) (.node (157990369,14,[(2,5,0),(3,1,0),(1645733,1,2603)]) .leaf .leaf) .leaf)) (.node (38019677,2,[(2,2,0),(9504919,1,811)]) (.node (4721753,3,[(2,3,0),(7,1,0),(84317,1,1323)]) (.node (67650901,6,[(2,2,0),(3,1,0),(5,2,0),(225503,1,2347)]) .leaf .leaf) .leaf) (.node (196813033,10,[(2,3,0),(3,1,0),(13,1,0),(353,1,0),(1787,1,0)]) .leaf .leaf))) (.node (1948909,2,[(2,2,0),(3,1,0),(13,2,0),(31,2,0)]) (.node (132595303,3,[(2,1,0),(3,1,0),(7,1,0),(59,1,0),(73,1,0),(733,1,0)]) (.node (1025088301,10,[(2,2,0),(3,2,0),(5,2,0),(1138987,1,1195)]) (.node (1473024559,13,[(2,1,0),(3,1,0),(23,1,0),(10674091,1,2219)]) .leaf .leaf) .leaf) (.node (8896074137,3,[(2,3,0),(23,1,0),(4817,1,0),(10037,1,0)]) (.node (35474207,5,[(2,1,0),(17,1,0),(409,1,0),(2551,1,0)]) .leaf .leaf) .leaf)) (.node (2019401,3,[(2,3,0),(5,2,0),(23,1,0),(439,1,0)]) (.node (535243,2,[(2,1,0),(3,1,0),(37,1,0),(2411,1,0)]) (.node (2839291579,13,[(2,1,0),(3,2,0),(157738421,1,2475)]) .leaf .leaf) .leaf) (.node (120012281,3,[(2,3,0),(5,1,0),(97,1,0),(30931,1,0)]) .leaf .leaf))))

private def certTree_s91 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (2142671749,2,[(2,2,0),(3,1,0),(7,1,0),(25507997,1,235)]) (.node (105846116179,2,[(2,1,0),(3,1,0),(11,1,0),(97,1,0),(1049,1,0),(15761,1,0)]) (.node (283957,5,[(2,2,0),(3,1,0),(23663,1,0)]) (.node (99460873,5,[(2,3,0),(3,5,0),(7,1,0),(7309,1,0)]) (.node (110839009,11,[(2,5,0),(3,1,0),(7,1,0),(19,1,0),(8681,1,0)]) .leaf .leaf) .leaf) (.node (86201,3,[(2,3,0),(5,2,0),(431,1,0)]) (.node (10395871,3,[(2,1,0),(3,1,0),(5,1,0),(346529,1,2667)]) .leaf .leaf) .leaf)) (.node (155775463,3,[(2,1,0),(3,1,0),(25962577,1,875)]) (.node (687433,10,[(2,3,0),(3,1,0),(28643,1,0)]) (.node (72635671,3,[(2,1,0),(3,3,0),(5,1,0),(19,1,0),(14159,1,0)]) .leaf .leaf) .leaf) (.node (103144543,3,[(2,1,0),(3,1,0),(17,1,0),(1011221,1,1899)]) .leaf .leaf))) (.node (128822501,3,[(2,2,0),(5,4,0),(227,2,0)]) (.node (133310291,2,[(2,1,0),(5,1,0),(227,1,0),(58727,1,0)]) (.node (767863,3,[(2,1,0),(3,2,0),(29,1,0),(1471,1,0)]) (.node (8378057,3,[(2,3,0),(167,1,0),(6271,1,0)]) .leaf .leaf) .leaf) (.node (3168617,3,[(2,3,0),(11,1,0),(36007,1,0)]) .leaf .leaf)) (.node (99191,11,[(2,1,0),(5,1,0),(7,1,0),(13,1,0),(109,1,0)]) (.node (395251,2,[(2,1,0),(3,1,0),(5,3,0),(17,1,0),(31,1,0)]) (.node (392593,5,[(2,4,0),(3,1,0),(8179,1,0)]) .leaf .leaf) .leaf) (.node (7166563,2,[(2,1,0),(3,1,0),(13,1,0),(139,1,0),(661,1,0)]) .leaf .leaf))))

private def certTree_s92 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (11593409,3,[(2,6,0),(79,1,0),(2293,1,0)]) (.node (900673,5,[(2,6,0),(3,1,0),(4691,1,0)]) (.node (38353333,2,[(2,2,0),(3,1,0),(3196111,1,539)]) (.node (2404921877,2,[(2,2,0),(7,1,0),(1223,1,0),(70229,1,0)]) (.node (663007171,17,[(2,1,0),(3,1,0),(5,1,0),(7,1,0),(61,1,0),(73,1,0),(709,1,0)]) .leaf .leaf) .leaf) (.node (1092434801,7,[(2,4,0),(5,2,0),(2731087,1,1563)]) (.node (6917179,10,[(2,1,0),(3,1,0),(19,1,0),(47,1,0),(1291,1,0)]) .leaf .leaf) .leaf)) (.node (411968413,2,[(2,2,0),(3,2,0),(17,1,0),(19,1,0),(71,1,0),(499,1,0)]) (.node (8306119,3,[(2,1,0),(3,3,0),(153817,1,1307)]) (.node (356003191,6,[(2,1,0),(3,2,0),(5,1,0),(19,1,0),(208189,1,2331)]) .leaf .leaf) .leaf) (.node (394363,2,[(2,1,0),(3,3,0),(67,1,0),(109,1,0)]) .leaf .leaf))) (.node (319607,5,[(2,1,0),(7,1,0),(37,1,0),(617,1,0)]) (.node (7069577083,2,[(2,1,0),(3,1,0),(1178262847,1,667)]) (.node (50694559,3,[(2,1,0),(3,1,0),(73,1,0),(115741,1,1179)]) (.node (3538465277,2,[(2,2,0),(29,1,0),(113,1,0),(269947,1,2203)]) .leaf .leaf) .leaf) (.node (232410768829,6,[(2,2,0),(3,1,0),(7,1,0),(23,1,0),(191,1,0),(629819,1,1691)]) (.node (515865421,2,[(2,2,0),(3,2,0),(5,1,0),(7,1,0),(31,1,0),(47,1,0),(281,1,0)]) .leaf .leaf) .leaf)) (.node (497290039,3,[(2,1,0),(3,1,0),(7,1,0),(23,1,0),(514793,1,923)]) (.node (473106131,6,[(2,1,0),(5,1,0),(7,1,0),(6758659,1,1435)]) (.node (4536561371,2,[(2,1,0),(5,1,0),(11,1,0),(41241467,1,2459)]) .leaf .leaf) .leaf) (.node (254663,5,[(2,1,0),(127331,1,1947)]) .leaf .leaf))))

private def certTree_s93 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (18156139,3,[(2,1,0),(3,1,0),(7,1,0),(11,1,0),(13,1,0),(3023,1,0)]) (.node (225067,2,[(2,1,0),(3,1,0),(37511,1,0)]) (.node (1162043,5,[(2,1,0),(7,1,0),(83003,1,603)]) (.node (1992139,2,[(2,1,0),(3,1,0),(61,1,0),(5443,1,0)]) (.node (112317869,2,[(2,2,0),(13,1,0),(2159959,1,2139)]) .leaf .leaf) .leaf) (.node (1006217,3,[(2,3,0),(125777,1,1627)]) (.node (5363218813,2,[(2,2,0),(3,1,0),(7,1,0),(139,1,0),(459337,1,2651)]) .leaf .leaf) .leaf)) (.node (146627981,2,[(2,2,0),(5,1,0),(59,1,0),(313,1,0),(397,1,0)]) (.node (5784223,3,[(2,1,0),(3,1,0),(79,1,0),(12203,1,0)]) (.node (2292461,2,[(2,2,0),(5,1,0),(83,1,0),(1381,1,0)]) .leaf .leaf) .leaf) (.node (259159,6,[(2,1,0),(3,1,0),(47,1,0),(919,1,0)]) .leaf .leaf))) (.node (2495202551,7,[(2,1,0),(5,2,0),(19,1,0),(107,1,0),(24547,1,0)]) (.node (1825331,2,[(2,1,0),(5,1,0),(13,1,0),(19,1,0),(739,1,0)]) (.node (163200769,11,[(2,8,0),(3,1,0),(212501,1,1243)]) (.node (187827251,2,[(2,1,0),(5,3,0),(13,1,0),(57793,1,0)]) .leaf .leaf) .leaf) (.node (176005429,2,[(2,2,0),(3,1,0),(101,1,0),(145219,1,1755)]) .leaf .leaf)) (.node (175636428769,22,[(2,5,0),(3,2,0),(609848711,1,987)]) (.node (212809979,2,[(2,1,0),(17,1,0),(31,1,0),(201907,1,1499)]) (.node (70191169,7,[(2,6,0),(3,1,0),(19,1,0),(71,1,0),(271,1,0)]) .leaf .leaf) .leaf) (.node (2174356999,11,[(2,1,0),(3,2,0),(11,1,0),(19,1,0),(577979,1,2011)]) .leaf .leaf))))

private def certTree_s94 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (139402451,2,[(2,1,0),(5,2,0),(11,1,0),(113,1,0),(2243,1,0)]) (.node (49138679,7,[(2,1,0),(24569339,1,315)]) (.node (51094051,2,[(2,1,0),(3,1,0),(5,2,0),(7,1,0),(48661,1,0)]) (.node (381103,3,[(2,1,0),(3,1,0),(19,1,0),(3343,1,0)]) (.node (379977331,2,[(2,1,0),(3,1,0),(5,1,0),(107,1,0),(118373,1,2107)]) .leaf .leaf) .leaf) (.node (469719079,7,[(2,1,0),(3,1,0),(17,1,0),(83,1,0),(113,1,0),(491,1,0)]) (.node (2955444641,3,[(2,5,0),(5,1,0),(613,1,0),(30133,1,0)]) .leaf .leaf) .leaf)) (.node (1471511,26,[(2,1,0),(5,1,0),(147151,1,827)]) (.node (35972243,2,[(2,1,0),(127,1,0),(141623,1,1339)]) (.node (4389857569,7,[(2,5,0),(3,2,0),(193,1,0),(78977,1,0)]) .leaf .leaf) .leaf) (.node (1350469,6,[(2,2,0),(3,2,0),(7,1,0),(23,1,0),(233,1,0)]) .leaf .leaf))) (.node (6485725459,3,[(2,1,0),(3,3,0),(877,1,0),(136951,1,443)]) (.node (90888985049,3,[(2,3,0),(19,1,0),(59,1,0),(10134811,1,699)]) (.node (861070393,10,[(2,3,0),(3,3,0),(7,1,0),(13,1,0),(71,1,0),(617,1,0)]) (.node (474857,3,[(2,3,0),(59357,1,0)]) .leaf .leaf) .leaf) (.node (2146468937,3,[(2,3,0),(268308617,1,1723)]) .leaf .leaf)) (.node (3310429,2,[(2,2,0),(3,1,0),(11,1,0),(31,1,0),(809,1,0)]) (.node (646024009,37,[(2,3,0),(3,1,0),(7,1,0),(3845381,1,1467)]) (.node (3546929,3,[(2,4,0),(7,1,0),(11,1,0),(2879,1,0)]) .leaf .leaf) .leaf) (.node (3312563,2,[(2,1,0),(11,1,0),(150571,1,1979)]) .leaf .leaf))))

private def certTree_s95 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (32263704071,7,[(2,1,0),(5,1,0),(13,1,0),(248182339,1,251)]) (.node (1416197,2,[(2,2,0),(487,1,0),(727,1,0)]) (.node (3247337,3,[(2,3,0),(405917,1,635)]) (.node (335805737,3,[(2,3,0),(7,1,0),(1453,1,0),(4127,1,0)]) (.node (1868660117,2,[(2,2,0),(23,1,0),(41,2,0),(43,1,0),(281,1,0)]) .leaf .leaf) .leaf) (.node (603291991,3,[(2,1,0),(3,1,0),(5,1,0),(7,1,0),(19,1,0),(151201,1,1659)]) (.node (19175927,5,[(2,1,0),(7,1,0),(11,1,0),(239,1,0),(521,1,0)]) .leaf .leaf) .leaf)) (.node (25468968527,5,[(2,1,0),(29,1,0),(113,1,0),(661,1,0),(5879,1,0)]) (.node (981568981,2,[(2,2,0),(3,2,0),(5,1,0),(7,2,0),(109,1,0),(1021,1,0)]) (.node (8491411,3,[(2,1,0),(3,2,0),(5,1,0),(94349,1,2427)]) .leaf .leaf) .leaf) (.node (5401213,2,[(2,2,0),(3,1,0),(450101,1,1915)]) .leaf .leaf))) (.node (8970119,7,[(2,1,0),(17,1,0),(263827,1,507)]) (.node (2421281,3,[(2,5,0),(5,1,0),(37,1,0),(409,1,0)]) (.node (9759553,7,[(2,6,0),(3,1,0),(11,1,0),(4621,1,0)]) (.node (125664379,2,[(2,1,0),(3,1,0),(7,1,0),(53,1,0),(56453,1,0)]) .leaf .leaf) .leaf) (.node (1542682831,3,[(2,1,0),(3,1,0),(5,1,0),(13,1,0),(3955597,1,1787)]) .leaf .leaf)) (.node (85429,6,[(2,2,0),(3,3,0),(7,1,0),(113,1,0)]) (.node (151413259,2,[(2,1,0),(3,1,0),(25235543,1,1531)]) (.node (2109461,2,[(2,2,0),(5,1,0),(29,1,0),(3637,1,0)]) .leaf .leaf) .leaf) (.node (31259533,6,[(2,2,0),(3,1,0),(17,1,0),(31,1,0),(4943,1,0)]) .leaf .leaf))))

private def certTree_s96 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (44622499,2,[(2,1,0),(3,1,0),(7437083,1,129)]) (.node (164617,5,[(2,3,0),(3,1,0),(19,3,0)]) (.node (3877063,10,[(2,1,0),(3,1,0),(7,1,0),(92311,1,513)]) (.node (376823,5,[(2,1,0),(17,1,0),(11083,1,0)]) (.node (46485379,2,[(2,1,0),(3,2,0),(17,1,0),(73,1,0),(2081,1,0)]) .leaf .leaf) .leaf) (.node (656897027,2,[(2,1,0),(83,1,0),(1303,1,0),(3037,1,0)]) (.node (1324451,2,[(2,1,0),(5,2,0),(26489,1,0)]) .leaf .leaf) .leaf)) (.node (2364881,3,[(2,4,0),(5,1,0),(7,1,0),(41,1,0),(103,1,0)]) (.node (82317373,2,[(2,2,0),(3,1,0),(6859781,1,1281)]) (.node (515365517,3,[(2,2,0),(109,1,0),(1182031,1,2305)]) .leaf .leaf) .leaf) (.node (1026791,23,[(2,1,0),(5,1,0),(102679,1,1793)]) .leaf .leaf))) (.node (960499,2,[(2,1,0),(3,4,0),(7,2,0),(11,2,0)]) (.node (44249203,2,[(2,1,0),(3,2,0),(1051,1,0),(2339,1,0)]) (.node (412039,15,[(2,1,0),(3,2,0),(11,1,0),(2081,1,0)]) (.node (7171937,3,[(2,5,0),(79,1,0),(2837,1,0)]) .leaf .leaf) .leaf) (.node (2172817,7,[(2,4,0),(3,2,0),(79,1,0),(191,1,0)]) (.node (280897907,2,[(2,1,0),(8783,1,0),(15991,1,0)]) .leaf .leaf) .leaf)) (.node (167987621,2,[(2,2,0),(5,1,0),(8399381,1,897)]) (.node (36084227,2,[(2,1,0),(18042113,1,1409)]) (.node (1665121,11,[(2,5,0),(3,1,0),(5,1,0),(3469,1,0)]) .leaf .leaf) .leaf) (.node (2577592949,2,[(2,2,0),(7,1,0),(523,1,0),(176017,1,810)]) .leaf .leaf))))

private def certTree_s97 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (864013,5,[(2,2,0),(3,1,0),(89,1,0),(809,1,0)]) (.node (1882457,3,[(2,3,0),(235307,1,321)]) (.node (293201,3,[(2,4,0),(5,2,0),(733,1,0)]) (.node (9528883811,2,[(2,1,0),(5,1,0),(61,1,0),(577,1,0),(27073,1,0)]) (.node (164683,3,[(2,1,0),(3,2,0),(7,1,0),(1307,1,0)]) .leaf .leaf) .leaf) (.node (212869,2,[(2,2,0),(3,6,0),(73,1,0)]) (.node (94575919,3,[(2,1,0),(3,1,0),(227,1,0),(69439,1,0)]) .leaf .leaf) .leaf)) (.node (329683,2,[(2,1,0),(3,1,0),(23,1,0),(2389,1,0)]) (.node (188706251,13,[(2,1,0),(5,5,0),(109,1,0),(277,1,0)]) (.node (116273329,22,[(2,4,0),(3,1,0),(1213,1,0),(1997,1,0)]) .leaf .leaf) .leaf) (.node (8137697,6,[(2,5,0),(7,1,0),(17,1,0),(2137,1,0)]) .leaf .leaf))) (.node (795761,3,[(2,4,0),(5,1,0),(7,3,0),(29,1,0)]) (.node (185021,2,[(2,2,0),(5,1,0),(11,1,0),(29,2,0)]) (.node (990990431,7,[(2,1,0),(5,1,0),(99099043,1,1217)]) (.node (1029653,2,[(2,2,0),(13,1,0),(19801,1,0)]) .leaf .leaf) .leaf) (.node (86955821,2,[(2,2,0),(5,1,0),(7,1,0),(621113,1,1729)]) .leaf .leaf)) (.node (248377697,3,[(2,5,0),(7,1,0),(443,1,0),(2503,1,0)]) (.node (3202541593,7,[(2,3,0),(3,1,0),(137,1,0),(974009,1,1473)]) (.node (3352494923,2,[(2,1,0),(7,1,0),(239463923,1,2497)]) .leaf .leaf) .leaf) (.node (2747227453,2,[(2,2,0),(3,1,0),(228935621,1,1985)]) .leaf .leaf))))

private def certTree_s98 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1614329,3,[(2,3,0),(201791,1,161)]) (.node (512717,2,[(2,2,0),(23,1,0),(5573,1,0)]) (.node (64128137,3,[(2,3,0),(43,1,0),(186419,1,545)]) (.node (421234661,2,[(2,2,0),(5,1,0),(7,1,0),(11,1,0),(523,2,0)]) (.node (775601,6,[(2,4,0),(5,2,0),(7,1,0),(277,1,0)]) .leaf .leaf) .leaf) (.node (3534611,2,[(2,1,0),(5,1,0),(37,1,0),(41,1,0),(233,1,0)]) (.node (178810633,19,[(2,3,0),(3,3,0),(7,1,0),(11,1,0),(13,1,0),(827,1,0)]) .leaf .leaf) .leaf)) (.node (1595197,2,[(2,2,0),(3,2,0),(73,1,0),(607,1,0)]) (.node (97022659,2,[(2,1,0),(3,1,0),(37,1,0),(167,1,0),(2617,1,0)]) (.node (872080271,23,[(2,1,0),(5,1,0),(87208027,1,2337)]) .leaf .leaf) .leaf) (.node (467879,11,[(2,1,0),(233939,1,1825)]) .leaf .leaf))) (.node (13638970153,5,[(2,3,0),(3,2,0),(189430141,1,417)]) (.node (627302323,3,[(2,1,0),(3,2,0),(23,1,0),(1181,1,0),(1283,1,0)]) (.node (3364507,3,[(2,1,0),(3,2,0),(186917,1,1185)]) (.node (6807137,3,[(2,5,0),(7,1,0),(30389,1,0)]) .leaf .leaf) .leaf) (.node (159073,7,[(2,5,0),(3,1,0),(1657,1,0)]) (.node (135117677,2,[(2,2,0),(33779419,1,2721)]) .leaf .leaf) .leaf)) (.node (47389633,5,[(2,6,0),(3,1,0),(53,1,0),(4657,1,0)]) (.node (376933,5,[(2,2,0),(3,1,0),(101,1,0),(311,1,0)]) (.node (232014061,7,[(2,2,0),(3,2,0),(5,1,0),(1288967,1,2465)]) .leaf .leaf) .leaf) (.node (354257,5,[(2,4,0),(7,1,0),(3163,1,0)]) .leaf .leaf))))

private def certTree_s99 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (94321,7,[(2,4,0),(3,2,0),(5,1,0),(131,1,0)]) (.node (487933,11,[(2,2,0),(3,1,0),(73,1,0),(557,1,0)]) (.node (27762461,2,[(2,2,0),(5,1,0),(11,1,0),(53,1,0),(2381,1,0)]) (.node (3090804319,3,[(2,1,0),(3,4,0),(7,1,0),(47,1,0),(57991,1,0)]) (.node (39250457,3,[(2,3,0),(7,1,0),(29,1,0),(24169,1,0)]) .leaf .leaf) .leaf) (.node (712462999,15,[(2,1,0),(3,1,0),(13,1,0),(151,1,0),(241,1,0),(251,1,0)]) (.node (1021697,3,[(2,8,0),(13,1,0),(307,1,0)]) .leaf .leaf) .leaf)) (.node (6210223,6,[(2,1,0),(3,1,0),(53,1,0),(59,1,0),(331,1,0)]) (.node (755260577,5,[(2,5,0),(7,1,0),(37,1,0),(91127,1,1377)]) (.node (2609329,11,[(2,4,0),(3,1,0),(54361,1,0)]) .leaf .leaf) .leaf) (.node (564229,2,[(2,2,0),(3,2,0),(7,1,0),(2239,1,0)]) .leaf .leaf))) (.node (169369,11,[(2,3,0),(3,1,0),(7057,1,0)]) (.node (20160253,5,[(2,2,0),(3,5,0),(7,1,0),(2963,1,0)]) (.node (616411,3,[(2,1,0),(3,4,0),(5,1,0),(761,1,0)]) (.node (28153901,2,[(2,2,0),(5,2,0),(281539,1,2273)]) .leaf .leaf) .leaf) (.node (25938883,2,[(2,1,0),(3,2,0),(1441049,1,1761)]) .leaf .leaf)) (.node (2758099,2,[(2,1,0),(3,1,0),(7,1,0),(97,1,0),(677,1,0)]) (.node (173707,2,[(2,1,0),(3,1,0),(13,1,0),(17,1,0),(131,1,0)]) (.node (10384691,6,[(2,1,0),(5,1,0),(31,1,0),(139,1,0),(241,1,0)]) .leaf .leaf) .leaf) (.node (99788388061,2,[(2,2,0),(3,1,0),(5,1,0),(17,2,0),(31,1,0),(73,1,0),(2543,1,0)]) .leaf .leaf))))

private def certTree_s100 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1155456257,3,[(2,8,0),(211,1,0),(21391,1,0)]) (.node (2279117,14,[(2,2,0),(7,1,0),(23,1,0),(3539,1,0)]) (.node (8809121,3,[(2,5,0),(5,1,0),(55057,1,0)]) (.node (53509367,5,[(2,1,0),(857,1,0),(31219,1,0)]) (.node (1485563159,11,[(2,1,0),(9941,1,0),(74719,1,0)]) .leaf .leaf) .leaf) (.node (161741,2,[(2,2,0),(5,1,0),(8087,1,0)]) (.node (210509413,5,[(2,2,0),(3,1,0),(2213,1,0),(7927,1,0)]) .leaf .leaf) .leaf)) (.node (107747,2,[(2,1,0),(17,1,0),(3169,1,0)]) (.node (1835753,3,[(2,3,0),(229469,1,1297)]) (.node (3678977,3,[(2,8,0),(7,1,0),(2053,1,0)]) .leaf .leaf) .leaf) (.node (421423423,3,[(2,1,0),(3,1,0),(7,2,0),(1433413,1,1809)]) .leaf .leaf))) (.node (67831723,3,[(2,1,0),(3,3,0),(7,1,0),(139,1,0),(1291,1,0)]) (.node (43970261,2,[(2,2,0),(5,1,0),(2198513,1,657)]) (.node (811452253,2,[(2,2,0),(3,1,0),(13,1,0),(59,1,0),(131,1,0),(673,1,0)]) (.node (44422487,5,[(2,1,0),(1213,1,0),(18311,1,0)]) .leaf .leaf) .leaf) (.node (773451857,3,[(2,4,0),(17,2,0),(167269,1,1681)]) (.node (9590311,3,[(2,1,0),(3,2,0),(5,1,0),(23,1,0),(41,1,0),(113,1,0)]) .leaf .leaf) .leaf)) (.node (5494483,2,[(2,1,0),(3,2,0),(7,1,0),(43607,1,0)]) (.node (1009841549,2,[(2,2,0),(17,1,0),(2539,1,0),(5849,1,0)]) (.node (387551,13,[(2,1,0),(5,2,0),(23,1,0),(337,1,0)]) .leaf .leaf) .leaf) (.node (226051487,5,[(2,1,0),(6883,1,0),(16421,1,0)]) .leaf .leaf))))

private def certTree_s101 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (10956131,2,[(2,1,0),(5,1,0),(1095613,1,209)]) (.node (1779647,5,[(2,1,0),(11,1,0),(41,1,0),(1973,1,0)]) (.node (10903339,2,[(2,1,0),(3,2,0),(43,1,0),(14087,1,0)]) (.node (11703401,3,[(2,3,0),(5,2,0),(163,1,0),(359,1,0)]) (.node (97285891,2,[(2,1,0),(3,1,0),(5,1,0),(13,1,0),(19,2,0),(691,1,0)]) .leaf .leaf) .leaf) (.node (304781929,19,[(2,3,0),(3,1,0),(11,1,0),(67,1,0),(17231,1,0)]) (.node (5712389,2,[(2,2,0),(11,1,0),(19,1,0),(6833,1,0)]) .leaf .leaf) .leaf)) (.node (49084159,6,[(2,1,0),(3,1,0),(8180693,1,849)]) (.node (14440199,7,[(2,1,0),(2039,1,0),(3541,1,0)]) (.node (9268741,6,[(2,2,0),(3,2,0),(5,1,0),(13,1,0),(17,1,0),(233,1,0)]) .leaf .leaf) .leaf) (.node (36032551,3,[(2,1,0),(3,1,0),(5,2,0),(19,1,0),(47,1,0),(269,1,0)]) .leaf .leaf))) (.node (281683,2,[(2,1,0),(3,2,0),(15649,1,0)]) (.node (95374849,7,[(2,9,0),(3,1,0),(31,1,0),(2003,1,0)]) (.node (4735153,5,[(2,4,0),(3,3,0),(97,1,0),(113,1,0)]) (.node (600397307,2,[(2,1,0),(300198653,1,2257)]) .leaf .leaf) .leaf) (.node (197159,7,[(2,1,0),(13,1,0),(7583,1,0)]) .leaf .leaf)) (.node (101399,7,[(2,1,0),(11,2,0),(419,1,0)]) (.node (1880957189,2,[(2,2,0),(11,1,0),(42749027,1,1489)]) (.node (1350511,3,[(2,1,0),(3,1,0),(5,1,0),(7,1,0),(59,1,0),(109,1,0)]) .leaf .leaf) .leaf) (.node (867126103,3,[(2,1,0),(3,1,0),(61,1,0),(2369197,1,2001)]) .leaf .leaf))))

private def certTree_s102 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (189668119,7,[(2,1,0),(3,1,0),(347,1,0),(91099,1,177)]) (.node (736013,2,[(2,2,0),(184003,1,305)]) (.node (246131,2,[(2,1,0),(5,1,0),(151,1,0),(163,1,0)]) (.node (787363607,5,[(2,1,0),(31,1,0),(12699413,1,1073)]) (.node (1142575361,6,[(2,8,0),(5,1,0),(43,1,0),(20759,1,0)]) .leaf .leaf) .leaf) (.node (90023,5,[(2,1,0),(19,1,0),(23,1,0),(103,1,0)]) (.node (3347664011,2,[(2,1,0),(5,1,0),(29,1,0),(257,1,0),(44917,1,0)]) .leaf .leaf) .leaf)) (.node (176013379,2,[(2,1,0),(3,3,0),(19,1,0),(171553,1,817)]) (.node (9443509,2,[(2,2,0),(3,1,0),(786959,1,1329)]) (.node (783869,2,[(2,2,0),(195967,1,2353)]) .leaf .leaf) .leaf) (.node (265079,11,[(2,1,0),(11,1,0),(12049,1,0)]) .leaf .leaf))) (.node (7711843,2,[(2,1,0),(3,1,0),(521,1,0),(2467,1,0)]) (.node (7546153,5,[(2,3,0),(3,1,0),(314423,1,689)]) (.node (2453497,10,[(2,3,0),(3,1,0),(102229,1,1201)]) (.node (227678203,2,[(2,1,0),(3,4,0),(1405421,1,2225)]) .leaf .leaf) .leaf) (.node (5485187,5,[(2,1,0),(7,1,0),(17,1,0),(19,1,0),(1213,1,0)]) .leaf .leaf)) (.node (2376173881,17,[(2,3,0),(3,4,0),(5,1,0),(733387,1,945)]) (.node (107713,10,[(2,6,0),(3,2,0),(11,1,0),(17,1,0)]) (.node (206986063,5,[(2,1,0),(3,1,0),(23,2,0),(65213,1,0)]) .leaf .leaf) .leaf) (.node (13777453,2,[(2,2,0),(3,4,0),(13,1,0),(3271,1,0)]) .leaf .leaf))))

private def certTree_s103 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (7414817,3,[(2,5,0),(139,1,0),(1667,1,0)]) (.node (2835775753,5,[(2,3,0),(3,1,0),(118157323,1,369)]) (.node (88360079,11,[(2,1,0),(79,2,0),(7079,1,0)]) (.node (323351419,3,[(2,1,0),(3,1,0),(13,2,0),(89,1,0),(3583,1,0)]) (.node (16949927,5,[(2,1,0),(7,1,0),(181,1,0),(6689,1,0)]) .leaf .leaf) .leaf) (.node (1177549,2,[(2,2,0),(3,1,0),(98129,1,1649)]) (.node (53727017,3,[(2,3,0),(7,1,0),(47,1,0),(137,1,0),(149,1,0)]) .leaf .leaf) .leaf)) (.node (2540981,2,[(2,2,0),(5,1,0),(13,1,0),(29,1,0),(337,1,0)]) (.node (424547,2,[(2,1,0),(79,1,0),(2687,1,0)]) (.node (17506127,5,[(2,1,0),(11,1,0),(59,1,0),(13487,1,0)]) .leaf .leaf) .leaf) (.node (830880779,2,[(2,1,0),(7,1,0),(13,1,0),(167,1,0),(27337,1,0)]) .leaf .leaf))) (.node (44209271,7,[(2,1,0),(5,1,0),(7,3,0),(12889,1,0)]) (.node (838964403469,6,[(2,2,0),(3,4,0),(59,1,0),(43888073,1,753)]) (.node (119791440499,2,[(2,1,0),(3,1,0),(151,1,0),(277,1,0),(477329,1,1265)]) (.node (66646717,2,[(2,2,0),(3,1,0),(5553893,1,2289)]) .leaf .leaf) .leaf) (.node (3822251,2,[(2,1,0),(5,3,0),(15289,1,0)]) .leaf .leaf)) (.node (379236763,3,[(2,1,0),(3,3,0),(2551,1,0),(2753,1,0)]) (.node (71741081,3,[(2,3,0),(5,1,0),(227,1,0),(7901,1,0)]) (.node (12838151,7,[(2,1,0),(5,2,0),(13,1,0),(19751,1,0)]) .leaf .leaf) .leaf) (.node (18473053,6,[(2,2,0),(3,1,0),(13,2,0),(9109,1,0)]) .leaf .leaf))))

private def certTree_s104 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (43514377661,7,[(2,2,0),(5,1,0),(13,1,0),(8317,1,0),(20123,1,0)]) (.node (1123961,3,[(2,3,0),(5,1,0),(28099,1,0)]) (.node (90916277,2,[(2,2,0),(11,1,0),(29,1,0),(43,1,0),(1657,1,0)]) (.node (223981363,2,[(2,1,0),(3,5,0),(11,1,0),(41897,1,0)]) (.node (10936543,3,[(2,1,0),(3,1,0),(17,1,0),(179,1,0),(599,1,0)]) .leaf .leaf) .leaf) (.node (7079713,5,[(2,5,0),(3,1,0),(29,1,0),(2543,1,0)]) (.node (814531813,2,[(2,2,0),(3,1,0),(17,1,0),(167,1,0),(23909,1,0)]) .leaf .leaf) .leaf)) (.node (380753,3,[(2,4,0),(53,1,0),(449,1,0)]) (.node (1154776333,2,[(2,2,0),(3,1,0),(337,1,0),(285553,1,1289)]) (.node (856759,6,[(2,1,0),(3,1,0),(7,1,0),(20399,1,0)]) .leaf .leaf) .leaf) (.node (199049,3,[(2,3,0),(139,1,0),(179,1,0)]) .leaf .leaf))) (.node (576471047,10,[(2,1,0),(257,1,0),(1121539,1,393)]) (.node (4765831517,2,[(2,2,0),(1191457879,1,649)]) (.node (13274689,11,[(2,6,0),(3,1,0),(7,2,0),(17,1,0),(83,1,0)]) (.node (5374356469,2,[(2,2,0),(3,1,0),(13,1,0),(34451003,1,2185)]) .leaf .leaf) .leaf) (.node (2357183,5,[(2,1,0),(1178591,1,1673)]) (.node (491464877,2,[(2,2,0),(7,1,0),(17552317,1,2697)]) .leaf .leaf) .leaf)) (.node (170485349,2,[(2,2,0),(11,1,0),(181,1,0),(21407,1,0)]) (.node (364447,3,[(2,1,0),(3,3,0),(17,1,0),(397,1,0)]) (.node (2311123,2,[(2,1,0),(3,1,0),(11,1,0),(19,2,0),(97,1,0)]) .leaf .leaf) .leaf) (.node (610957,5,[(2,2,0),(3,3,0),(5657,1,0)]) .leaf .leaf))))

private def certTree_s105 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (144967,3,[(2,1,0),(3,1,0),(37,1,0),(653,1,0)]) (.node (230077,2,[(2,2,0),(3,2,0),(7,1,0),(11,1,0),(83,1,0)]) (.node (8740387,2,[(2,1,0),(3,4,0),(163,1,0),(331,1,0)]) (.node (651372541,10,[(2,2,0),(3,1,0),(5,1,0),(7,1,0),(13,1,0),(119299,1,1097)]) (.node (28976923,2,[(2,1,0),(3,2,0),(13,1,0),(123833,1,2121)]) .leaf .leaf) .leaf) (.node (562875769,31,[(2,3,0),(3,2,0),(7,1,0),(13,1,0),(85909,1,1609)]) (.node (5766883607,5,[(2,1,0),(11,1,0),(262131073,1,2633)]) .leaf .leaf) .leaf)) (.node (5307007,3,[(2,1,0),(3,1,0),(884501,1,841)]) (.node (316031,14,[(2,1,0),(5,1,0),(11,1,0),(13,2,0),(17,1,0)]) (.node (5262703,3,[(2,1,0),(3,1,0),(877117,1,2377)]) .leaf .leaf) .leaf) (.node (596671,6,[(2,1,0),(3,1,0),(5,1,0),(19889,1,0)]) .leaf .leaf))) (.node (21911837,2,[(2,2,0),(5477959,1,457)]) (.node (290657,3,[(2,5,0),(31,1,0),(293,1,0)]) (.node (175297741,7,[(2,2,0),(3,1,0),(5,1,0),(2921629,1,1225)]) (.node (905889911,11,[(2,1,0),(5,1,0),(8663,1,0),(10457,1,0)]) .leaf .leaf) .leaf) (.node (137054041,13,[(2,3,0),(3,1,0),(5,1,0),(727,1,0),(1571,1,0)]) .leaf .leaf)) (.node (84391,3,[(2,1,0),(3,1,0),(5,1,0),(29,1,0),(97,1,0)]) (.node (145307,2,[(2,1,0),(7,1,0),(97,1,0),(107,1,0)]) (.node (1214669,2,[(2,2,0),(7,1,0),(13,1,0),(47,1,0),(71,1,0)]) .leaf .leaf) .leaf) (.node (518427643,2,[(2,1,0),(3,1,0),(67,1,0),(1289621,1,1993)]) .leaf .leaf))))

private def certTree_s106 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (5750441,3,[(2,3,0),(5,1,0),(233,1,0),(617,1,0)]) (.node (753497,3,[(2,3,0),(97,1,0),(971,1,0)]) (.node (4853917,15,[(2,2,0),(3,2,0),(73,1,0),(1847,1,0)]) (.node (1817267,2,[(2,1,0),(11,1,0),(17,1,0),(43,1,0),(113,1,0)]) (.node (143904283,2,[(2,1,0),(3,1,0),(23984047,1,2089)]) .leaf .leaf) .leaf) (.node (150651251,2,[(2,1,0),(5,4,0),(191,1,0),(631,1,0)]) (.node (845355949,6,[(2,2,0),(3,1,0),(70446329,1,2601)]) .leaf .leaf) .leaf)) (.node (176017,5,[(2,4,0),(3,1,0),(19,1,0),(193,1,0)]) (.node (209815369,31,[(2,3,0),(3,1,0),(7,1,0),(41,1,0),(83,1,0),(367,1,0)]) (.node (67650899,2,[(2,1,0),(7,1,0),(4832207,1,2345)]) .leaf .leaf) .leaf) (.node (19681303,3,[(2,1,0),(3,1,0),(19,1,0),(172643,1,1833)]) .leaf .leaf))) (.node (8497339,2,[(2,1,0),(3,1,0),(1416223,1,425)]) (.node (232459,2,[(2,1,0),(3,1,0),(17,1,0),(43,1,0),(53,1,0)]) (.node (1025088299,2,[(2,1,0),(13,1,0),(373,1,0),(105701,1,1193)]) (.node (1473024557,2,[(2,2,0),(47,1,0),(601,1,0),(13037,1,0)]) .leaf .leaf) .leaf) (.node (996728321,3,[(2,9,0),(5,1,0),(7,1,0),(55621,1,0)]) (.node (687521,3,[(2,5,0),(5,1,0),(4297,1,0)]) .leaf .leaf) .leaf)) (.node (366990857,3,[(2,3,0),(59,1,0),(73,1,0),(10651,1,0)]) (.node (52374349,7,[(2,2,0),(3,2,0),(13,1,0),(17,1,0),(29,1,0),(227,1,0)]) (.node (1126703,5,[(2,1,0),(563351,1,2473)]) .leaf .leaf) .leaf) (.node (2561860753,10,[(2,4,0),(3,1,0),(11,1,0),(827,1,0),(5867,1,0)]) .leaf .leaf))))

private def certTree_s107 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (6376999,6,[(2,1,0),(3,1,0),(239,1,0),(4447,1,0)]) (.node (389140133,2,[(2,2,0),(17,1,0),(5722649,1,361)]) (.node (26784868741,14,[(2,2,0),(3,1,0),(5,1,0),(7,1,0),(63773497,1,617)]) (.node (824838439,15,[(2,1,0),(3,1,0),(47,1,0),(317,1,0),(9227,1,0)]) (.node (1045651,3,[(2,1,0),(3,1,0),(5,2,0),(6971,1,0)]) .leaf .leaf) .leaf) (.node (56580679,3,[(2,1,0),(3,2,0),(7,1,0),(11,1,0),(40823,1,0)]) (.node (5632352443,2,[(2,1,0),(3,3,0),(47,1,0),(2219209,1,2665)]) .leaf .leaf) .leaf)) (.node (155775461,2,[(2,2,0),(5,1,0),(757,1,0),(10289,1,0)]) (.node (53509399,3,[(2,1,0),(3,1,0),(641,1,0),(13913,1,0)]) (.node (4074991,6,[(2,1,0),(3,1,0),(5,1,0),(41,1,0),(3313,1,0)]) .leaf .leaf) .leaf) (.node (103144541,2,[(2,2,0),(5,1,0),(19,1,0),(71,1,0),(3823,1,0)]) .leaf .leaf))) (.node (135257051,6,[(2,1,0),(5,2,0),(2705141,1,489)]) (.node (113124587,2,[(2,1,0),(797,1,0),(70969,1,0)]) (.node (45131687,5,[(2,1,0),(227,1,0),(99409,1,1257)]) (.node (109279,11,[(2,1,0),(3,2,0),(13,1,0),(467,1,0)]) .leaf .leaf) .leaf) (.node (24671321,6,[(2,3,0),(5,1,0),(616783,1,1769)]) .leaf .leaf)) (.node (1904467,2,[(2,1,0),(3,1,0),(317411,1,1001)]) (.node (144883,2,[(2,1,0),(3,3,0),(2683,1,0)]) (.node (1056250199,7,[(2,1,0),(83,1,0),(6362953,1,2537)]) .leaf .leaf) .leaf) (.node (2573059,10,[(2,1,0),(3,1,0),(428843,1,2025)]) .leaf .leaf))))

private def certTree_s108 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1276967,5,[(2,1,0),(311,1,0),(2053,1,0)]) (.node (90067,2,[(2,1,0),(3,1,0),(17,1,0),(883,1,0)]) (.node (106537,5,[(2,3,0),(3,1,0),(23,1,0),(193,1,0)]) (.node (14938379,2,[(2,1,0),(7,1,0),(13,1,0),(211,1,0),(389,1,0)]) (.node (5411584103,5,[(2,1,0),(2705792051,1,2073)]) .leaf .leaf) .leaf) (.node (851589241,7,[(2,3,0),(3,1,0),(5,1,0),(47,1,0),(150991,1,1561)]) (.node (96786499,2,[(2,1,0),(3,1,0),(853,1,0),(18911,1,0)]) .leaf .leaf) .leaf)) (.node (3924499,2,[(2,1,0),(3,1,0),(131,1,0),(4993,1,0)]) (.node (8306117,3,[(2,2,0),(7,1,0),(13,1,0),(19,1,0),(1201,1,0)]) (.node (16958191,3,[(2,1,0),(3,1,0),(5,1,0),(565273,1,2329)]) .leaf .leaf) .leaf) (.node (387749,2,[(2,2,0),(31,1,0),(53,1,0),(59,1,0)]) .leaf .leaf))) (.node (12482203,3,[(2,1,0),(3,1,0),(19,1,0),(223,1,0),(491,1,0)]) (.node (42417462497,5,[(2,5,0),(41,1,0),(1663,1,0),(19441,1,0)]) (.node (50694557,2,[(2,2,0),(11,1,0),(1152149,1,1177)]) (.node (30217249,7,[(2,5,0),(3,2,0),(239,1,0),(439,1,0)]) .leaf .leaf) .leaf) (.node (232410768827,2,[(2,1,0),(73,1,0),(1591854581,1,1689)]) (.node (98505889,7,[(2,5,0),(3,1,0),(13,1,0),(17,1,0),(4643,1,0)]) .leaf .leaf) .leaf)) (.node (497290037,2,[(2,2,0),(233,1,0),(533573,1,921)]) (.node (375481,11,[(2,3,0),(3,2,0),(5,1,0),(7,1,0),(149,1,0)]) (.node (1566101653,5,[(2,2,0),(3,1,0),(130508471,1,2457)]) .leaf .leaf) .leaf) (.node (18335747,2,[(2,1,0),(11,1,0),(13,1,0),(61,1,0),(1051,1,0)]) .leaf .leaf))))

private def certTree_s109 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (175633,5,[(2,4,0),(3,1,0),(3659,1,0)]) (.node (298483,5,[(2,1,0),(3,1,0),(49747,1,0)]) (.node (69722579,6,[(2,1,0),(37,1,0),(839,1,0),(1123,1,0)]) (.node (175774691,2,[(2,1,0),(5,1,0),(7,1,0),(13,1,0),(419,1,0),(461,1,0)]) (.node (578402791,12,[(2,1,0),(3,1,0),(5,1,0),(7,1,0),(2754299,1,2137)]) .leaf .leaf) .leaf) (.node (192654643,14,[(2,1,0),(3,1,0),(17,1,0),(19,1,0),(99409,1,1257)]) (.node (5363218811,2,[(2,1,0),(5,1,0),(536321881,1,2649)]) .leaf .leaf) .leaf)) (.node (26946611,6,[(2,1,0),(5,1,0),(2694661,1,857)]) (.node (156325231,3,[(2,1,0),(3,2,0),(5,1,0),(223,1,0),(7789,1,0)]) (.node (34795679801,3,[(2,3,0),(5,2,0),(7,1,0),(229,1,0),(108533,1,2393)]) .leaf .leaf) .leaf) (.node (719849059,3,[(2,1,0),(3,1,0),(73,1,0),(1643491,1,1881)]) .leaf .leaf))) (.node (103083437,2,[(2,2,0),(19,1,0),(859,1,0),(1579,1,0)]) (.node (111337,5,[(2,3,0),(3,1,0),(4639,1,0)]) (.node (163200767,5,[(2,1,0),(19,1,0),(223,1,0),(19259,1,0)]) (.node (137909,2,[(2,2,0),(23,1,0),(1499,1,0)]) .leaf .leaf) .leaf) (.node (363398143,6,[(2,1,0),(3,1,0),(19,1,0),(3187703,1,1753)]) .leaf .leaf)) (.node (175636428767,5,[(2,1,0),(87818214383,1,985)]) (.node (98089393,7,[(2,4,0),(3,1,0),(89,1,0),(22961,1,0)]) (.node (188101519,6,[(2,1,0),(3,1,0),(11,2,0),(109,1,0),(2377,1,0)]) .leaf .leaf) .leaf) (.node (288989,3,[(2,2,0),(7,1,0),(10321,1,0)]) .leaf .leaf))))

private def certTree_s110 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (3270607,3,[(2,1,0),(3,1,0),(59,1,0),(9239,1,0)]) (.node (12284669,2,[(2,2,0),(11,1,0),(23,1,0),(61,1,0),(199,1,0)]) (.node (15146471413,2,[(2,2,0),(3,2,0),(31,1,0),(41,1,0),(331027,1,569)]) (.node (416621,2,[(2,2,0),(5,1,0),(37,1,0),(563,1,0)]) (.node (379977329,3,[(2,4,0),(47,1,0),(439,1,0),(1151,1,0)]) .leaf .leaf) .leaf) (.node (55368673,5,[(2,5,0),(3,1,0),(576757,1,1593)]) (.node (2461053041,3,[(2,4,0),(5,1,0),(30763163,1,2617)]) .leaf .leaf) .leaf)) (.node (255616219,2,[(2,1,0),(3,2,0),(11,1,0),(13,2,0),(7639,1,0)]) (.node (68940019,2,[(2,1,0),(3,3,0),(7,1,0),(19,1,0),(29,1,0),(331,1,0)]) (.node (1065696343,3,[(2,1,0),(3,1,0),(191,1,0),(199,1,0),(4673,1,0)]) .leaf .leaf) .leaf) (.node (244047073,5,[(2,5,0),(3,1,0),(883,1,0),(2879,1,0)]) .leaf .leaf))) (.node (6485725457,3,[(2,4,0),(7,2,0),(8272609,1,441)]) (.node (58629751,3,[(2,1,0),(3,1,0),(5,3,0),(78173,1,0)]) (.node (86107039,6,[(2,1,0),(3,1,0),(14351173,1,1209)]) (.node (111548803,2,[(2,1,0),(3,1,0),(18591467,1,2233)]) .leaf .leaf) .leaf) (.node (290089201,11,[(2,4,0),(3,1,0),(5,2,0),(103,1,0),(2347,1,0)]) .leaf .leaf)) (.node (38136143,5,[(2,1,0),(11,1,0),(137,1,0),(12653,1,0)]) (.node (646024007,5,[(2,1,0),(487,1,0),(663269,1,1465)]) (.node (368077639,13,[(2,1,0),(3,1,0),(61346273,1,2489)]) .leaf .leaf) .leaf) (.node (610386613,2,[(2,2,0),(3,1,0),(11,1,0),(977,1,0),(4733,1,0)]) .leaf .leaf))))

private def certTree_s111 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (617369,3,[(2,3,0),(77171,1,0)]) (.node (743129,3,[(2,3,0),(19,1,0),(4889,1,0)]) (.node (32913271,3,[(2,1,0),(3,3,0),(5,1,0),(13,1,0),(9377,1,0)]) (.node (10857191,7,[(2,1,0),(5,1,0),(1085719,1,1145)]) (.node (103504003,5,[(2,1,0),(3,1,0),(7,1,0),(23,1,0),(109,1,0),(983,1,0)]) .leaf .leaf) .leaf) (.node (603291989,2,[(2,2,0),(13,1,0),(17,1,0),(29,1,0),(101,1,0),(233,1,0)]) (.node (281653,2,[(2,2,0),(3,1,0),(7,2,0),(479,1,0)]) .leaf .leaf) .leaf)) (.node (3810461,2,[(2,2,0),(5,1,0),(190523,1,889)]) (.node (22905979,3,[(2,1,0),(3,1,0),(197,1,0),(19379,1,0)]) (.node (530251,7,[(2,1,0),(3,1,0),(5,3,0),(7,1,0),(101,1,0)]) .leaf .leaf) .leaf) (.node (5401211,2,[(2,1,0),(5,1,0),(540121,1,1913)]) .leaf .leaf))) (.node (1364329,13,[(2,3,0),(3,2,0),(7,1,0),(2707,1,0)]) (.node (543311,13,[(2,1,0),(5,1,0),(54331,1,0)]) (.node (8952241,23,[(2,4,0),(3,1,0),(5,1,0),(11,1,0),(3391,1,0)]) (.node (15708047,5,[(2,1,0),(7854023,1,2297)]) .leaf .leaf) .leaf) (.node (1542682829,2,[(2,2,0),(1439,1,0),(268013,1,1785)]) .leaf .leaf)) (.node (3474108300193,10,[(2,5,0),(3,1,0),(17,1,0),(2128742831,1,1017)]) (.node (12617771,2,[(2,1,0),(5,1,0),(11,1,0),(251,1,0),(457,1,0)]) (.node (14615591,7,[(2,1,0),(5,1,0),(11,2,0),(47,1,0),(257,1,0)]) .leaf .leaf) .leaf) (.node (135911,23,[(2,1,0),(5,1,0),(13591,1,0)]) .leaf .leaf))))

private def certTree_s112 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (109331429,2,[(2,2,0),(311,1,0),(87887,1,133)]) (.node (13168763,2,[(2,1,0),(73,1,0),(90197,1,261)]) (.node (223843,3,[(2,1,0),(3,1,0),(37307,1,0)]) (.node (161753,3,[(2,3,0),(20219,1,0)]) (.node (709902911,11,[(2,1,0),(5,1,0),(43,1,0),(1650937,1,2053)]) .leaf .leaf) .leaf) (.node (41578193,3,[(2,4,0),(17,1,0),(31,1,0),(4931,1,0)]) (.node (225983,5,[(2,1,0),(103,1,0),(1097,1,0)]) .leaf .leaf) .leaf)) (.node (104473,5,[(2,3,0),(3,2,0),(1451,1,0)]) (.node (67683691,2,[(2,1,0),(3,2,0),(5,1,0),(97,1,0),(7753,1,0)]) (.node (4122924139,10,[(2,1,0),(3,5,0),(8483383,1,2309)]) .leaf .leaf) .leaf) (.node (241336411,2,[(2,1,0),(3,1,0),(5,1,0),(7,1,0),(1149221,1,1797)]) .leaf .leaf))) (.node (1882471,12,[(2,1,0),(3,1,0),(5,1,0),(131,1,0),(479,1,0)]) (.node (5121287,5,[(2,1,0),(1213,1,0),(2111,1,0)]) (.node (309311,7,[(2,1,0),(5,1,0),(30931,1,0)]) (.node (2687178233,3,[(2,3,0),(335897279,1,2181)]) .leaf .leaf) .leaf) (.node (26925553,10,[(2,4,0),(3,2,0),(17,2,0),(647,1,0)]) (.node (6006250007,5,[(2,1,0),(1973,1,0),(1522111,1,2693)]) .leaf .leaf) .leaf)) (.node (28494379,3,[(2,1,0),(3,2,0),(11,1,0),(23,1,0),(6257,1,0)]) (.node (3312599,11,[(2,1,0),(23,2,0),(31,1,0),(101,1,0)]) (.node (2095167871,6,[(2,1,0),(3,7,0),(5,1,0),(95801,1,2437)]) .leaf .leaf) .leaf) (.node (2400353,3,[(2,5,0),(75011,1,0)]) .leaf .leaf))))

private def certTree_s113 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (54294592633,10,[(2,3,0),(3,1,0),(7,1,0),(31,1,0),(10425229,1,197)]) (.node (44609053,2,[(2,2,0),(3,1,0),(23,1,0),(161627,1,325)]) (.node (179131483,5,[(2,1,0),(3,2,0),(17,1,0),(107,1,0),(5471,1,0)]) (.node (9528883813,2,[(2,2,0),(3,2,0),(7,1,0),(37813031,1,1093)]) (.node (2346627467,2,[(2,1,0),(1173313733,1,2117)]) .leaf .leaf) .leaf) (.node (204318679,11,[(2,1,0),(3,1,0),(73,1,0),(193,1,0),(2417,1,0)]) (.node (5135027,2,[(2,1,0),(13,1,0),(23,1,0),(31,1,0),(277,1,0)]) .leaf .leaf) .leaf)) (.node (291316693,5,[(2,2,0),(3,1,0),(17,1,0),(71,1,0),(20113,1,0)]) (.node (28697653,2,[(2,2,0),(3,4,0),(23,1,0),(3851,1,0)]) (.node (157051259,6,[(2,1,0),(7,1,0),(13,1,0),(862919,1,2373)]) .leaf .leaf) .leaf) (.node (1179167053,5,[(2,2,0),(3,1,0),(7,1,0),(41,1,0),(89,1,0),(3847,1,0)]) .leaf .leaf))) (.node (17757917,2,[(2,2,0),(11,1,0),(31,1,0),(47,1,0),(277,1,0)]) (.node (33947688757,2,[(2,2,0),(3,1,0),(17,1,0),(251,1,0),(409,1,0),(1621,1,0)]) (.node (8684983,3,[(2,1,0),(3,4,0),(53611,1,0)]) (.node (24552289,7,[(2,5,0),(3,3,0),(157,1,0),(181,1,0)]) .leaf .leaf) .leaf) (.node (1428113,3,[(2,4,0),(7,1,0),(41,1,0),(311,1,0)]) .leaf .leaf)) (.node (89561,3,[(2,3,0),(5,1,0),(2239,1,0)]) (.node (463050151,6,[(2,1,0),(3,1,0),(5,2,0),(1597,1,0),(1933,1,0)]) (.node (6704989849,7,[(2,3,0),(3,2,0),(73,1,0),(1275683,1,2501)]) .leaf .leaf) .leaf) (.node (432023,5,[(2,1,0),(19,1,0),(11369,1,0)]) .leaf .leaf))))

private def certTree_s114 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (5742833,3,[(2,4,0),(151,1,0),(2377,1,0)]) (.node (22278437,2,[(2,2,0),(5569609,1,293)]) (.node (1547659,2,[(2,1,0),(3,2,0),(7,1,0),(71,1,0),(173,1,0)]) (.node (373361,3,[(2,4,0),(5,1,0),(13,1,0),(359,1,0)]) (.node (2320252663,3,[(2,1,0),(3,1,0),(7,1,0),(13,1,0),(127,1,0),(33461,1,0)]) .leaf .leaf) .leaf) (.node (1108357363,3,[(2,1,0),(3,2,0),(7,2,0),(19,2,0),(59,2,0)]) (.node (80479099,3,[(2,1,0),(3,2,0),(7,1,0),(19,1,0),(33617,1,0)]) .leaf .leaf) .leaf)) (.node (114854191,3,[(2,1,0),(3,1,0),(5,1,0),(11,1,0),(348043,1,805)]) (.node (77902417,13,[(2,4,0),(3,2,0),(540989,1,1317)]) (.node (756250309,17,[(2,2,0),(3,2,0),(11,1,0),(103,1,0),(18541,1,0)]) .leaf .leaf) .leaf) (.node (240715483,2,[(2,1,0),(3,1,0),(7,1,0),(47,1,0),(197,1,0),(619,1,0)]) .leaf .leaf))) (.node (1322591,14,[(2,1,0),(5,1,0),(19,1,0),(6961,1,0)]) (.node (3746786801,3,[(2,4,0),(5,2,0),(9366967,1,677)]) (.node (495797,2,[(2,2,0),(7,1,0),(17707,1,0)]) (.node (231611,6,[(2,1,0),(5,1,0),(19,1,0),(23,1,0),(53,1,0)]) .leaf .leaf) .leaf) (.node (361508778341,2,[(2,2,0),(5,1,0),(487,1,0),(37115891,1,1701)]) (.node (259507,3,[(2,1,0),(3,2,0),(13,1,0),(1109,1,0)]) .leaf .leaf) .leaf)) (.node (101293,2,[(2,2,0),(3,1,0),(23,1,0),(367,1,0)]) (.node (236507,2,[(2,1,0),(118253,1,1445)]) (.node (119981,2,[(2,2,0),(5,1,0),(7,1,0),(857,1,0)]) .leaf .leaf) .leaf) (.node (490543,3,[(2,1,0),(3,1,0),(13,1,0),(19,1,0),(331,1,0)]) .leaf .leaf))))

private def certTree_s115 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (2310479,13,[(2,1,0),(1155239,1,229)]) (.node (20557211,2,[(2,1,0),(5,1,0),(97,1,0),(21193,1,0)]) (.node (34550983,3,[(2,1,0),(3,3,0),(639833,1,613)]) (.node (556693,2,[(2,2,0),(3,1,0),(23,1,0),(2017,1,0)]) (.node (219437,2,[(2,2,0),(7,1,0),(17,1,0),(461,1,0)]) .leaf .leaf) .leaf) (.node (15171227,6,[(2,1,0),(7,1,0),(1083659,1,1637)]) (.node (76091023,3,[(2,1,0),(3,3,0),(7,2,0),(149,1,0),(193,1,0)]) .leaf .leaf) .leaf)) (.node (1255693,2,[(2,2,0),(3,1,0),(269,1,0),(389,1,0)]) (.node (1016270713,7,[(2,3,0),(3,5,0),(37,1,0),(71,1,0),(199,1,0)]) (.node (1763849,3,[(2,3,0),(97,1,0),(2273,1,0)]) .leaf .leaf) .leaf) (.node (98999,19,[(2,1,0),(49499,1,0)]) .leaf .leaf))) (.node (39175151,7,[(2,1,0),(5,2,0),(7,1,0),(19,1,0),(43,1,0),(137,1,0)]) (.node (460771,2,[(2,1,0),(3,1,0),(5,1,0),(15359,1,0)]) (.node (147719861,3,[(2,2,0),(5,1,0),(1933,1,0),(3821,1,0)]) (.node (178837411,2,[(2,1,0),(3,1,0),(5,1,0),(227,1,0),(26261,1,0)]) .leaf .leaf) .leaf) (.node (458131481,6,[(2,3,0),(5,1,0),(23,1,0),(497969,1,1765)]) .leaf .leaf)) (.node (209929,7,[(2,3,0),(3,1,0),(8747,1,0)]) (.node (5842099,2,[(2,1,0),(3,3,0),(108187,1,1509)]) (.node (6638167,3,[(2,1,0),(3,3,0),(122929,1,2533)]) .leaf .leaf) .leaf) (.node (489869969,3,[(2,4,0),(7,1,0),(41,1,0),(107,1,0),(997,1,0)]) .leaf .leaf))))

private def certTree_s116 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (3724939,2,[(2,1,0),(3,2,0),(7,1,0),(17,1,0),(37,1,0),(47,1,0)]) (.node (5230429,2,[(2,2,0),(3,1,0),(7,1,0),(71,1,0),(877,1,0)]) (.node (187379,2,[(2,1,0),(19,1,0),(4931,1,0)]) (.node (93997,11,[(2,2,0),(3,2,0),(7,1,0),(373,1,0)]) (.node (520813,5,[(2,2,0),(3,2,0),(17,1,0),(23,1,0),(37,1,0)]) .leaf .leaf) .leaf) (.node (135862513,7,[(2,4,0),(3,1,0),(2830469,1,1557)]) (.node (1153549057,10,[(2,8,0),(3,1,0),(11,1,0),(136547,1,2581)]) .leaf .leaf) .leaf)) (.node (152287,6,[(2,1,0),(3,1,0),(17,1,0),(1493,1,0)]) (.node (74978443,3,[(2,1,0),(3,2,0),(7,1,0),(11,1,0),(47,1,0),(1151,1,0)]) (.node (307651891,7,[(2,1,0),(3,1,0),(5,1,0),(7,2,0),(13,1,0),(17,1,0),(947,1,0)]) .leaf .leaf) .leaf) (.node (42142342303,5,[(2,1,0),(3,2,0),(53,1,0),(44174363,1,1813)]) .leaf .leaf))) (.node (30043289327,5,[(2,1,0),(19,1,0),(29,1,0),(27262513,1,405)]) (.node (513899,2,[(2,1,0),(7,1,0),(11,1,0),(47,1,0),(71,1,0)]) (.node (196897157,2,[(2,2,0),(49224289,1,1173)]) (.node (68973257,3,[(2,3,0),(11,1,0),(783787,1,2197)]) .leaf .leaf) .leaf) (.node (547819,2,[(2,1,0),(3,1,0),(91303,1,1685)]) (.node (422077,2,[(2,2,0),(3,1,0),(17,1,0),(2069,1,0)]) .leaf .leaf) .leaf)) (.node (495418601,6,[(2,3,0),(5,2,0),(29,1,0),(229,1,0),(373,1,0)]) (.node (6086279,11,[(2,1,0),(11,1,0),(37,1,0),(7477,1,0)]) (.node (31322033,3,[(2,4,0),(7,1,0),(19,1,0),(41,1,0),(359,1,0)]) .leaf .leaf) .leaf) (.node (105503,10,[(2,1,0),(17,1,0),(29,1,0),(107,1,0)]) .leaf .leaf))))

private def certTree_s117 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (2070799,3,[(2,1,0),(3,1,0),(345133,1,213)]) (.node (37185721,14,[(2,3,0),(3,1,0),(5,1,0),(11,2,0),(13,1,0),(197,1,0)]) (.node (644363,2,[(2,1,0),(199,1,0),(1619,1,0)]) (.node (207199,3,[(2,1,0),(3,4,0),(1279,1,0)]) (.node (31550923,2,[(2,1,0),(3,2,0),(13,1,0),(109,1,0),(1237,1,0)]) .leaf .leaf) .leaf) (.node (11055827,2,[(2,1,0),(5527913,1,1621)]) (.node (1211719,3,[(2,1,0),(3,1,0),(201953,1,2645)]) .leaf .leaf) .leaf)) (.node (725861,2,[(2,2,0),(5,1,0),(36293,1,0)]) (.node (192987887,5,[(2,1,0),(7,1,0),(13,1,0),(1060373,1,1365)]) (.node (133649,3,[(2,4,0),(8353,1,0)]) .leaf .leaf) .leaf) (.node (2458969789,2,[(2,2,0),(3,1,0),(11,1,0),(97,1,0),(192047,1,1877)]) .leaf .leaf))) (.node (312029,2,[(2,2,0),(78007,1,0)]) (.node (422249,3,[(2,3,0),(47,1,0),(1123,1,0)]) (.node (2062309721,3,[(2,3,0),(5,1,0),(23,1,0),(31,1,0),(167,1,0),(433,1,0)]) (.node (194574883,2,[(2,1,0),(3,1,0),(1657,1,0),(19571,1,0)]) .leaf .leaf) .leaf) (.node (1046522629,10,[(2,2,0),(3,2,0),(29070073,1,1749)]) .leaf .leaf)) (.node (206353331,2,[(2,1,0),(5,1,0),(691,1,0),(29863,1,0)]) (.node (1880957191,3,[(2,1,0),(3,1,0),(5,1,0),(7,1,0),(8956939,1,1493)]) (.node (48011321,3,[(2,3,0),(5,1,0),(7,1,0),(171469,1,2517)]) .leaf .leaf) .leaf) (.node (65254339,2,[(2,1,0),(3,2,0),(541,1,0),(6701,1,0)]) .leaf .leaf))))

private def certTree_s118 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (405827,2,[(2,1,0),(29,1,0),(6997,1,0)]) (.node (109987,3,[(2,1,0),(3,1,0),(23,1,0),(797,1,0)]) (.node (137639,13,[(2,1,0),(68819,1,0)]) (.node (5973313,5,[(2,6,0),(3,1,0),(53,1,0),(587,1,0)]) (.node (174847999,3,[(2,1,0),(3,1,0),(13,1,0),(31,1,0),(167,1,0),(433,1,0)]) .leaf .leaf) .leaf) (.node (97919,23,[(2,1,0),(173,1,0),(283,1,0)]) (.node (455523881,6,[(2,3,0),(5,1,0),(7,1,0),(29,1,0),(56099,1,0)]) .leaf .leaf) .leaf)) (.node (7263161,3,[(2,3,0),(5,1,0),(107,1,0),(1697,1,0)]) (.node (54029283881,6,[(2,3,0),(5,1,0),(11,1,0),(13,1,0),(19,1,0),(497141,1,1333)]) (.node (135731,6,[(2,1,0),(5,1,0),(7,2,0),(277,1,0)]) .leaf .leaf) .leaf) (.node (83243,2,[(2,1,0),(41621,1,0)]) .leaf .leaf))) (.node (15108887,5,[(2,1,0),(13,1,0),(17,1,0),(34183,1,0)]) (.node (49985057,5,[(2,5,0),(11,1,0),(211,1,0),(673,1,0)]) (.node (202973,2,[(2,2,0),(7,1,0),(11,1,0),(659,1,0)]) (.node (3051487,5,[(2,1,0),(3,3,0),(56509,1,0)]) .leaf .leaf) .leaf) (.node (2672783,5,[(2,1,0),(7,1,0),(190913,1,1717)]) .leaf .leaf)) (.node (15874643,2,[(2,1,0),(7,1,0),(1133903,1,949)]) (.node (148304833,5,[(2,6,0),(3,1,0),(13,1,0),(59417,1,0)]) (.node (1626263,7,[(2,1,0),(11,1,0),(29,1,0),(2549,1,0)]) .leaf .leaf) .leaf) (.node (604766639,7,[(2,1,0),(7,1,0),(29,1,0),(59,1,0),(25247,1,0)]) .leaf .leaf))))

private def certTree_s119 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (7414819,2,[(2,1,0),(3,1,0),(1235803,1,245)]) (.node (11971667,2,[(2,1,0),(7,1,0),(855119,1,373)]) (.node (229916593,10,[(2,4,0),(3,2,0),(439,1,0),(3637,1,0)]) (.node (5262619,2,[(2,1,0),(3,1,0),(163,1,0),(5381,1,0)]) (.node (96255949,2,[(2,2,0),(3,1,0),(271,1,0),(29599,1,0)]) .leaf .leaf) .leaf) (.node (10837471,3,[(2,1,0),(3,1,0),(5,1,0),(7,1,0),(51607,1,0)]) (.node (14592671,11,[(2,1,0),(5,1,0),(199,1,0),(7333,1,0)]) .leaf .leaf) .leaf)) (.node (6115871,11,[(2,1,0),(5,1,0),(611587,1,885)]) (.node (5721851,2,[(2,1,0),(5,2,0),(19,2,0),(317,1,0)]) (.node (91781,2,[(2,2,0),(5,1,0),(13,1,0),(353,1,0)]) .leaf .leaf) .leaf) (.node (280864271,7,[(2,1,0),(5,1,0),(19,1,0),(23,1,0),(64271,1,0)]) .leaf .leaf))) (.node (19625029,2,[(2,2,0),(3,1,0),(43,1,0),(73,1,0),(521,1,0)]) (.node (5839667,2,[(2,1,0),(7,1,0),(417119,1,757)]) (.node (150517,2,[(2,2,0),(3,2,0),(37,1,0),(113,1,0)]) (.node (19696091,2,[(2,1,0),(5,1,0),(1969609,1,2293)]) .leaf .leaf) .leaf) (.node (819491,21,[(2,1,0),(5,1,0),(7,1,0),(23,1,0),(509,1,0)]) .leaf .leaf)) (.node (15319573,2,[(2,2,0),(3,1,0),(1276631,1,1013)]) (.node (368651,2,[(2,1,0),(5,2,0),(73,1,0),(101,1,0)]) (.node (289884911,19,[(2,1,0),(5,1,0),(7,1,0),(4141213,1,2549)]) .leaf .leaf) .leaf) (.node (185695337,3,[(2,3,0),(127,1,0),(193,1,0),(947,1,0)]) .leaf .leaf))))

private def certTree_s120 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (6220063,3,[(2,1,0),(3,2,0),(17,1,0),(20327,1,0)]) (.node (196586711831,17,[(2,1,0),(5,1,0),(181,1,0),(108611443,1,269)]) (.node (3360984941,3,[(2,2,0),(5,1,0),(23,1,0),(7306489,1,525)]) (.node (6819679,3,[(2,1,0),(3,2,0),(61,1,0),(6211,1,0)]) (.node (229153,15,[(2,5,0),(3,1,0),(7,1,0),(11,1,0),(31,1,0)]) .leaf .leaf) .leaf) (.node (135606259,10,[(2,1,0),(3,3,0),(37,1,0),(67,1,0),(1013,1,0)]) (.node (2362639,3,[(2,1,0),(3,1,0),(449,1,0),(877,1,0)]) .leaf .leaf) .leaf)) (.node (5299337,5,[(2,3,0),(7,1,0),(173,1,0),(547,1,0)]) (.node (3775439,13,[(2,1,0),(1887719,1,1293)]) (.node (435131,2,[(2,1,0),(5,1,0),(53,1,0),(821,1,0)]) .leaf .leaf) .leaf) (.node (2391601243,3,[(2,1,0),(3,1,0),(17,1,0),(23447071,1,1805)]) .leaf .leaf))) (.node (12306137,3,[(2,3,0),(1538267,1,397)]) (.node (1763719,11,[(2,1,0),(3,1,0),(11,1,0),(26723,1,0)]) (.node (13667013223,3,[(2,1,0),(3,1,0),(29,1,0),(53,1,0),(397,1,0),(3733,1,0)]) (.node (37463925643,2,[(2,1,0),(3,1,0),(11,1,0),(13,1,0),(43664249,1,2189)]) .leaf .leaf) .leaf) (.node (30932597,2,[(2,2,0),(293,1,0),(26393,1,0)]) (.node (937707103,3,[(2,1,0),(3,2,0),(23,1,0),(233,1,0),(9721,1,0)]) .leaf .leaf) .leaf)) (.node (513747581,2,[(2,2,0),(5,1,0),(631,1,0),(40709,1,0)]) (.node (14349149,3,[(2,2,0),(11,2,0),(23,1,0),(1289,1,0)]) (.node (37356797,2,[(2,2,0),(127,1,0),(151,1,0),(487,1,0)]) .leaf .leaf) .leaf) (.node (781146763,3,[(2,1,0),(3,1,0),(11,1,0),(521,1,0),(22717,1,0)]) .leaf .leaf))))

private def certTree_s121 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (270463,3,[(2,1,0),(3,1,0),(45077,1,0)]) (.node (32205737,3,[(2,3,0),(4025717,1,333)]) (.node (12500069,10,[(2,2,0),(7,1,0),(31,1,0),(14401,1,0)]) (.node (58308641,6,[(2,5,0),(5,1,0),(13,1,0),(17,2,0),(97,1,0)]) (.node (1525293169,23,[(2,4,0),(3,1,0),(7,2,0),(648509,1,2125)]) .leaf .leaf) .leaf) (.node (160858729,13,[(2,3,0),(3,2,0),(2234149,1,1613)]) (.node (16712029,2,[(2,2,0),(3,3,0),(271,1,0),(571,1,0)]) .leaf .leaf) .leaf)) (.node (94673011,12,[(2,1,0),(3,1,0),(5,1,0),(19,1,0),(37,1,0),(67,2,0)]) (.node (81013,6,[(2,2,0),(3,1,0),(43,1,0),(157,1,0)]) (.node (9337164047,5,[(2,1,0),(7,1,0),(29,1,0),(22997941,1,2381)]) .leaf .leaf) .leaf) (.node (45346999,11,[(2,1,0),(3,1,0),(7557833,1,1869)]) .leaf .leaf))) (.node (83356939,7,[(2,1,0),(3,4,0),(7,2,0),(10501,1,0)]) (.node (1181701,2,[(2,2,0),(3,2,0),(5,2,0),(13,1,0),(101,1,0)]) (.node (136703009,3,[(2,5,0),(13,1,0),(373,1,0),(881,1,0)]) (.node (17898667,2,[(2,1,0),(3,1,0),(2983111,1,2253)]) .leaf .leaf) .leaf) (.node (56355251,6,[(2,1,0),(5,3,0),(7,1,0),(32203,1,0)]) .leaf .leaf)) (.node (729607,3,[(2,1,0),(3,1,0),(17,1,0),(23,1,0),(311,1,0)]) (.node (458533,5,[(2,2,0),(3,2,0),(47,1,0),(271,1,0)]) (.node (891630169,29,[(2,3,0),(3,1,0),(11,1,0),(13,1,0),(61,1,0),(4259,1,0)]) .leaf .leaf) .leaf) (.node (4712003,2,[(2,1,0),(2356001,1,1997)]) .leaf .leaf))))

private def certTree_s122 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (4932883,3,[(2,1,0),(3,2,0),(179,1,0),(1531,1,0)]) (.node (845363,2,[(2,1,0),(7,1,0),(60383,1,0)]) (.node (28615123,2,[(2,1,0),(3,2,0),(761,1,0),(2089,1,0)]) (.node (1167473,3,[(2,4,0),(131,1,0),(557,1,0)]) (.node (6854171,2,[(2,1,0),(5,1,0),(685417,1,2093)]) .leaf .leaf) .leaf) (.node (118222507847,5,[(2,1,0),(199,1,0),(829,1,0),(358313,1,1581)]) (.node (199181,3,[(2,2,0),(5,1,0),(23,1,0),(433,1,0)]) .leaf .leaf) .leaf)) (.node (1014197,2,[(2,2,0),(31,1,0),(8179,1,0)]) (.node (98369,3,[(2,6,0),(29,1,0),(53,1,0)]) (.node (349013919887,5,[(2,1,0),(157,1,0),(3677,1,0),(302287,1,2349)]) .leaf .leaf) .leaf) (.node (12695203,2,[(2,1,0),(3,2,0),(13,1,0),(227,1,0),(239,1,0)]) .leaf .leaf))) (.node (145687,3,[(2,1,0),(3,1,0),(24281,1,0)]) (.node (54567871,3,[(2,1,0),(3,1,0),(5,1,0),(7,3,0),(5303,1,0)]) (.node (1029896473,5,[(2,3,0),(3,1,0),(11,1,0),(281,1,0),(13883,1,0)]) (.node (348793189,2,[(2,2,0),(3,1,0),(2437,1,0),(11927,1,0)]) .leaf .leaf) .leaf) (.node (2827553,3,[(2,5,0),(7,1,0),(13,1,0),(971,1,0)]) (.node (14034193601,3,[(2,6,0),(5,2,0),(7,1,0),(17,1,0),(73709,1,0)]) .leaf .leaf) .leaf)) (.node (52764779,2,[(2,1,0),(11,1,0),(67,1,0),(35797,1,0)]) (.node (10843099,3,[(2,1,0),(3,1,0),(7,1,0),(431,1,0),(599,1,0)]) (.node (379723,2,[(2,1,0),(3,1,0),(7,1,0),(9041,1,0)]) .leaf .leaf) .leaf) (.node (648257,5,[(2,6,0),(7,1,0),(1447,1,0)]) .leaf .leaf))))

private def certTree_s123 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (7711819,2,[(2,1,0),(3,1,0),(53,1,0),(24251,1,0)]) (.node (4923221,2,[(2,2,0),(5,1,0),(37,1,0),(6653,1,0)]) (.node (267848687413,2,[(2,2,0),(3,3,0),(2480080439,1,621)]) (.node (290498051,2,[(2,1,0),(5,2,0),(23,1,0),(252607,1,1133)]) (.node (1228292371,2,[(2,1,0),(3,3,0),(5,1,0),(1319,1,0),(3449,1,0)]) .leaf .leaf) .leaf) (.node (18619429,6,[(2,2,0),(3,1,0),(1551619,1,1645)]) (.node (103958713,10,[(2,3,0),(3,2,0),(11,1,0),(13,1,0),(23,1,0),(439,1,0)]) .leaf .leaf) .leaf)) (.node (1380779,2,[(2,1,0),(7,1,0),(98627,1,877)]) (.node (129527383,5,[(2,1,0),(3,1,0),(2749,1,0),(7853,1,0)]) (.node (30264863,5,[(2,1,0),(17,1,0),(43,1,0),(127,1,0),(163,1,0)]) .leaf .leaf) .leaf) (.node (452611,2,[(2,1,0),(3,2,0),(5,1,0),(47,1,0),(107,1,0)]) .leaf .leaf))) (.node (128822503,5,[(2,1,0),(3,1,0),(21470417,1,493)]) (.node (1461610459,7,[(2,1,0),(3,2,0),(7,1,0),(11,1,0),(739,1,0),(1427,1,0)]) (.node (7678633,10,[(2,3,0),(3,1,0),(13,1,0),(24611,1,0)]) (.node (173861,2,[(2,2,0),(5,1,0),(8693,1,0)]) .leaf .leaf) .leaf) (.node (347141,2,[(2,2,0),(5,1,0),(17,1,0),(1021,1,0)]) .leaf .leaf)) (.node (104543,5,[(2,1,0),(167,1,0),(313,1,0)]) (.node (1950317,2,[(2,2,0),(151,1,0),(3229,1,0)]) (.node (43970419,2,[(2,1,0),(3,3,0),(193,1,0),(4219,1,0)]) .leaf .leaf) .leaf) (.node (1760306057,3,[(2,3,0),(151,1,0),(1457207,1,2029)]) .leaf .leaf))))

private def certTree_s124 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (162307729,7,[(2,4,0),(3,2,0),(11,1,0),(19,1,0),(5393,1,0)]) (.node (1068325469,2,[(2,2,0),(7,1,0),(38154481,1,285)]) (.node (208963,2,[(2,1,0),(3,2,0),(13,1,0),(19,1,0),(47,1,0)]) (.node (2404921879,3,[(2,1,0),(3,2,0),(133606771,1,1053)]) (.node (1077707,2,[(2,1,0),(7,3,0),(1571,1,0)]) .leaf .leaf) .leaf) (.node (1092434803,2,[(2,1,0),(3,1,0),(163,1,0),(1117009,1,1565)]) (.node (413512459,2,[(2,1,0),(3,1,0),(2383,1,0),(28921,1,0)]) .leaf .leaf) .leaf)) (.node (1259551,3,[(2,1,0),(3,4,0),(5,2,0),(311,1,0)]) (.node (2660353,7,[(2,11,0),(3,1,0),(433,1,0)]) (.node (1513619,2,[(2,1,0),(163,1,0),(4643,1,0)]) .leaf .leaf) .leaf) (.node (1546691689,19,[(2,3,0),(3,2,0),(17,1,0),(109,1,0),(11593,1,0)]) .leaf .leaf))) (.node (110437,2,[(2,2,0),(3,1,0),(9203,1,0)]) (.node (2544161,6,[(2,5,0),(5,1,0),(15901,1,0)]) (.node (13928723,2,[(2,1,0),(6964361,1,1181)]) (.node (3538465279,3,[(2,1,0),(3,1,0),(589744213,1,2205)]) .leaf .leaf) .leaf) (.node (2071687,3,[(2,1,0),(3,1,0),(449,1,0),(769,1,0)]) (.node (439699277,2,[(2,2,0),(29,1,0),(857,1,0),(4423,1,0)]) .leaf .leaf) .leaf)) (.node (92182723,3,[(2,1,0),(3,1,0),(233,2,0),(283,1,0)]) (.node (4558427,2,[(2,1,0),(31,1,0),(73523,1,0)]) (.node (4536561373,2,[(2,2,0),(3,1,0),(7,1,0),(19,2,0),(149603,1,2461)]) .leaf .leaf) .leaf) (.node (18335749,2,[(2,2,0),(3,1,0),(1527979,1,1949)]) .leaf .leaf))))

private def certTree_s125 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1399549,11,[(2,2,0),(3,1,0),(223,1,0),(523,1,0)]) (.node (333099163,11,[(2,1,0),(3,3,0),(11,1,0),(29,1,0),(61,1,0),(317,1,0)]) (.node (2151290171,6,[(2,1,0),(5,1,0),(3499,1,0),(61483,1,0)]) (.node (1095676453,2,[(2,2,0),(3,2,0),(13,1,0),(17,2,0),(8101,1,0)]) (.node (152519,11,[(2,1,0),(76259,1,0)]) .leaf .leaf) .leaf) (.node (862559,11,[(2,1,0),(41,1,0),(67,1,0),(157,1,0)]) (.node (152720417,3,[(2,5,0),(4772513,1,2653)]) .leaf .leaf) .leaf)) (.node (905111,14,[(2,1,0),(5,1,0),(90511,1,861)]) (.node (32672833,5,[(2,6,0),(3,1,0),(379,1,0),(449,1,0)]) (.node (7677799,3,[(2,1,0),(3,1,0),(67,1,0),(71,1,0),(269,1,0)]) .leaf .leaf) .leaf) (.node (1788827,2,[(2,1,0),(13,1,0),(107,1,0),(643,1,0)]) .leaf .leaf))) (.node (2495202553,5,[(2,3,0),(3,2,0),(47,1,0),(737353,1,477)]) (.node (1825333,5,[(2,2,0),(3,1,0),(152111,1,733)]) (.node (984014201,3,[(2,3,0),(5,2,0),(13,1,0),(378467,1,1245)]) (.node (187827253,2,[(2,2,0),(3,1,0),(15652271,1,2269)]) .leaf .leaf) .leaf) (.node (16296799,3,[(2,1,0),(3,1,0),(7,1,0),(37,1,0),(10487,1,0)]) .leaf .leaf)) (.node (22829459,2,[(2,1,0),(11414729,1,989)]) (.node (3546833,3,[(2,4,0),(221677,1,1501)]) (.node (10004833,5,[(2,5,0),(3,2,0),(34739,1,0)]) .leaf .leaf) .leaf) (.node (1455422807,5,[(2,1,0),(43,1,0),(16923521,1,2013)]) .leaf .leaf))))

private def certTree_s126 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (15382097,3,[(2,4,0),(19,1,0),(50599,1,0)]) (.node (104264651,2,[(2,1,0),(5,2,0),(7,2,0),(42557,1,0)]) (.node (4080511,12,[(2,1,0),(3,3,0),(5,1,0),(7,1,0),(17,1,0),(127,1,0)]) (.node (187033181,3,[(2,2,0),(5,1,0),(29,1,0),(67,1,0),(4813,1,0)]) (.node (2927783951,11,[(2,1,0),(5,2,0),(7,1,0),(13,1,0),(643469,1,2109)]) .leaf .leaf) .leaf) (.node (835609,13,[(2,3,0),(3,1,0),(37,1,0),(941,1,0)]) (.node (2955444643,2,[(2,1,0),(3,2,0),(19,1,0),(8641651,1,2621)]) .leaf .leaf) .leaf)) (.node (9973121,3,[(2,7,0),(5,1,0),(15583,1,0)]) (.node (71944489,13,[(2,3,0),(3,2,0),(7,1,0),(11,1,0),(19,1,0),(683,1,0)]) (.node (1885393,5,[(2,4,0),(3,2,0),(13093,1,0)]) .leaf .leaf) .leaf) (.node (41108633,3,[(2,3,0),(61,1,0),(84239,1,1853)]) .leaf .leaf))) (.node (63600671,21,[(2,1,0),(5,1,0),(7,1,0),(908581,1,445)]) (.node (90888985051,2,[(2,1,0),(3,1,0),(5,2,0),(71,1,0),(8534177,1,701)]) (.node (528707,2,[(2,1,0),(264353,1,1213)]) (.node (3798859,3,[(2,1,0),(3,1,0),(7,1,0),(151,1,0),(599,1,0)]) .leaf .leaf) .leaf) (.node (2146468939,2,[(2,1,0),(3,1,0),(37,1,0),(9668779,1,1725)]) .leaf .leaf)) (.node (1906807153,5,[(2,4,0),(3,1,0),(39725149,1,957)]) (.node (130069,2,[(2,2,0),(3,2,0),(3613,1,0)]) (.node (1291082183,5,[(2,1,0),(13,1,0),(49657007,1,2493)]) .leaf .leaf) .leaf) (.node (1641559,6,[(2,1,0),(3,1,0),(41,1,0),(6673,1,0)]) .leaf .leaf))))

private def certTree_s127 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (247651,3,[(2,1,0),(3,1,0),(5,2,0),(13,1,0),(127,1,0)]) (.node (2120981,2,[(2,2,0),(5,1,0),(173,1,0),(613,1,0)]) (.node (239847191,17,[(2,1,0),(5,1,0),(11,1,0),(431,1,0),(5059,1,0)]) (.node (388781,2,[(2,2,0),(5,1,0),(7,1,0),(2777,1,0)]) (.node (9483041,3,[(2,5,0),(5,1,0),(7,1,0),(8467,1,0)]) .leaf .leaf) .leaf) (.node (6538459,10,[(2,1,0),(3,1,0),(31,1,0),(35153,1,0)]) (.node (16338401,3,[(2,5,0),(5,2,0),(13,1,0),(1571,1,0)]) .leaf .leaf) .leaf)) (.node (25468968529,17,[(2,4,0),(3,2,0),(53,1,0),(3337129,1,893)]) (.node (25739710541,2,[(2,2,0),(5,1,0),(17,1,0),(131,1,0),(577901,1,1405)]) (.node (397259,2,[(2,1,0),(307,1,0),(647,1,0)]) .leaf .leaf) .leaf) (.node (96491537,3,[(2,4,0),(6030721,1,1917)]) .leaf .leaf))) (.node (49547591,7,[(2,1,0),(5,1,0),(1721,1,0),(2879,1,0)]) (.node (2421283,2,[(2,1,0),(3,1,0),(403547,1,765)]) (.node (9872339,2,[(2,1,0),(7,1,0),(705167,1,1277)]) (.node (264355367,5,[(2,1,0),(11,1,0),(12016153,1,2301)]) .leaf .leaf) .leaf) (.node (9672331,2,[(2,1,0),(3,1,0),(5,1,0),(19,1,0),(71,1,0),(239,1,0)]) .leaf .leaf)) (.node (86539,3,[(2,1,0),(3,1,0),(14423,1,0)]) (.node (1730845460621,2,[(2,2,0),(5,1,0),(17,1,0),(5090721943,1,1533)]) (.node (206727181,6,[(2,2,0),(3,1,0),(5,1,0),(11,1,0),(103,1,0),(3041,1,0)]) .leaf .leaf) .leaf) (.node (921244067,2,[(2,1,0),(1123,1,0),(410171,1,2045)]) .leaf .leaf))))

private def certTree : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
(.node (28803181637,3,[(2,2,0),(73,1,0),(5077,1,0),(19429,1,0)])
  (.node (62344549,6,[(2,2,0),(3,2,0),(7,1,0),(19,1,0),(29,1,0),(449,1,0)])
    (.node (310394057,3,[(2,3,0),(7,1,0),(547,1,0),(10133,1,0)])
      (.node (2485969819,2,[(2,1,0),(3,1,0),(15193,1,0),(27271,1,0)])
        (.node (145933,2,[(2,2,0),(3,1,0),(12161,1,0)])
          (.node (313639,3,[(2,1,0),(3,1,0),(13,1,0),(4021,1,0)])
            (.node (8092033624189,10,[(2,2,0),(3,3,0),(229,1,0),(327188809,1,62)])
              certTree_s0
              certTree_s1)
            (.node (1868749,2,[(2,2,0),(3,1,0),(7,1,0),(22247,1,0)])
              certTree_s2
              certTree_s3))
          (.node (236641,13,[(2,5,0),(3,1,0),(5,1,0),(17,1,0),(29,1,0)])
            (.node (498469,2,[(2,2,0),(3,1,0),(41539,1,0)])
              certTree_s4
              certTree_s5)
            (.node (574621,7,[(2,2,0),(3,1,0),(5,1,0),(61,1,0),(157,1,0)])
              certTree_s6
              certTree_s7)))
        (.node (5885531,2,[(2,1,0),(5,1,0),(7,1,0),(83,1,0),(1013,1,0)])
          (.node (501707,2,[(2,1,0),(250853,1,38)])
            (.node (2067853,2,[(2,2,0),(3,1,0),(172321,1,70)])
              certTree_s8
              certTree_s9)
            (.node (144409,13,[(2,3,0),(3,1,0),(11,1,0),(547,1,0)])
              certTree_s10
              certTree_s11))
          (.node (898912603,2,[(2,1,0),(3,2,0),(7,1,0),(67,1,0),(233,1,0),(457,1,0)])
            (.node (82813,2,[(2,2,0),(3,1,0),(67,1,0),(103,1,0)])
              certTree_s12
              certTree_s13)
            (.node (499801,23,[(2,3,0),(3,1,0),(5,2,0),(7,2,0),(17,1,0)])
              certTree_s14
              certTree_s15))))
      (.node (198943,3,[(2,1,0),(3,1,0),(71,1,0),(467,1,0)])
        (.node (222793,10,[(2,3,0),(3,1,0),(9283,1,0)])
          (.node (361219,2,[(2,1,0),(3,1,0),(11,1,0),(13,1,0),(421,1,0)])
            (.node (135467,2,[(2,1,0),(67733,1,0)])
              certTree_s16
              certTree_s17)
            (.node (1758329077,2,[(2,2,0),(3,1,0),(7,1,0),(20932489,1,98)])
              certTree_s18
              certTree_s19))
          (.node (20746519,3,[(2,1,0),(3,1,0),(13,1,0),(19,1,0),(13999,1,0)])
            (.node (10106111,7,[(2,1,0),(5,1,0),(7,1,0),(59,1,0),(2447,1,0)])
              certTree_s20
              certTree_s21)
            (.node (133279,3,[(2,1,0),(3,1,0),(97,1,0),(229,1,0)])
              certTree_s22
              certTree_s23)))
        (.node (113683,2,[(2,1,0),(3,1,0),(18947,1,0)])
          (.node (298201,11,[(2,3,0),(3,1,0),(5,2,0),(7,1,0),(71,1,0)])
            (.node (1288247,5,[(2,1,0),(644123,1,74)])
              certTree_s24
              certTree_s25)
            (.node (781513,7,[(2,3,0),(3,1,0),(32563,1,0)])
              certTree_s26
              certTree_s27))
          (.node (8989126033,7,[(2,4,0),(3,1,0),(187273459,1,58)])
            (.node (315883,3,[(2,1,0),(3,2,0),(7,1,0),(23,1,0),(109,1,0)])
              certTree_s28
              certTree_s29)
            (.node (6133279,3,[(2,1,0),(3,1,0),(487,1,0),(2099,1,0)])
              certTree_s30
              certTree_s31)))))
    (.node (234083,2,[(2,1,0),(117041,1,4)])
      (.node (9943879279,3,[(2,1,0),(3,1,0),(37,1,0),(569,1,0),(78721,1,0)])
        (.node (169753,5,[(2,3,0),(3,1,0),(11,1,0),(643,1,0)])
          (.node (444493039,3,[(2,1,0),(3,1,0),(11,1,0),(1091,1,0),(6173,1,0)])
            (.node (1582577,3,[(2,4,0),(98911,1,64)])
              certTree_s32
              certTree_s33)
            (.node (388183,3,[(2,1,0),(3,1,0),(31,1,0),(2087,1,0)])
              certTree_s34
              certTree_s35))
          (.node (508771,2,[(2,1,0),(3,2,0),(5,1,0),(5653,1,0)])
            (.node (59475041,3,[(2,5,0),(5,1,0),(371719,1,80)])
              certTree_s36
              certTree_s37)
            (.node (512713,5,[(2,3,0),(3,2,0),(7121,1,0)])
              certTree_s38
              certTree_s39)))
        (.node (5885533,2,[(2,2,0),(3,2,0),(163487,1,24)])
          (.node (1238681,3,[(2,3,0),(5,1,0),(173,1,0),(179,1,0)])
            (.node (3087109,2,[(2,2,0),(3,2,0),(29,1,0),(2957,1,0)])
              certTree_s40
              certTree_s41)
            (.node (577639,6,[(2,1,0),(3,3,0),(19,1,0),(563,1,0)])
              certTree_s42
              certTree_s43))
          (.node (1156009,11,[(2,3,0),(3,1,0),(7,2,0),(983,1,0)])
            (.node (828133,2,[(2,2,0),(3,1,0),(69011,1,0)])
              certTree_s44
              certTree_s45)
            (.node (897553,5,[(2,4,0),(3,2,0),(23,1,0),(271,1,0)])
              certTree_s46
              certTree_s47))))
      (.node (88813,5,[(2,2,0),(3,2,0),(2467,1,0)])
        (.node (2117711,7,[(2,1,0),(5,1,0),(7,1,0),(30253,1,0)])
          (.node (12040967,10,[(2,1,0),(7,2,0),(122867,1,36)])
            (.node (2067851,2,[(2,1,0),(5,2,0),(41357,1,0)])
              certTree_s48
              certTree_s49)
            (.node (1465274231,7,[(2,1,0),(5,1,0),(7,1,0),(20932489,1,98)])
              certTree_s50
              certTree_s51))
          (.node (114797,2,[(2,2,0),(11,1,0),(2609,1,0)])
            (.node (108287,5,[(2,1,0),(29,1,0),(1867,1,0)])
              certTree_s52
              certTree_s53)
            (.node (104383,5,[(2,1,0),(3,3,0),(1933,1,0)])
              certTree_s54
              certTree_s55)))
        (.node (779584810423,3,[(2,1,0),(3,1,0),(11,1,0),(11811891067,1,28)])
          (.node (9211289,3,[(2,3,0),(43,1,0),(26777,1,0)])
            (.node (249233,3,[(2,4,0),(37,1,0),(421,1,0)])
              certTree_s56
              certTree_s57)
            (.node (150589,2,[(2,2,0),(3,2,0),(47,1,0),(89,1,0)])
              certTree_s58
              certTree_s59))
          (.node (8092033624187,2,[(2,1,0),(71,1,0),(56986152283,1,60)])
            (.node (570079,3,[(2,1,0),(3,6,0),(17,1,0),(23,1,0)])
              certTree_s60
              certTree_s61)
            (.node (1069217,3,[(2,5,0),(33413,1,0)])
              certTree_s62
              certTree_s63))))))
  (.node (28803181639,13,[(2,1,0),(3,1,0),(7,1,0),(11,1,0),(62344549,1,1)])
    (.node (117041,3,[(2,4,0),(5,1,0),(7,1,0),(11,1,0),(19,1,0)])
      (.node (9943879277,2,[(2,2,0),(2485969819,1,7)])
        (.node (169751,17,[(2,1,0),(5,3,0),(7,1,0),(97,1,0)])
          (.node (444493037,2,[(2,2,0),(13,1,0),(277,1,0),(30859,1,0)])
            (.node (98911,12,[(2,1,0),(3,2,0),(5,1,0),(7,1,0),(157,1,0)])
              certTree_s64
              certTree_s65)
            (.node (388181,2,[(2,2,0),(5,1,0),(13,1,0),(1493,1,0)])
              certTree_s66
              certTree_s67))
          (.node (38728666061,2,[(2,2,0),(5,1,0),(7,2,0),(167,1,0),(236641,1,47)])
            (.node (371719,15,[(2,1,0),(3,2,0),(107,1,0),(193,1,0)])
              certTree_s68
              certTree_s69)
            (.node (512711,11,[(2,1,0),(5,1,0),(11,1,0),(59,1,0),(79,1,0)])
              certTree_s70
              certTree_s71)))
        (.node (163487,5,[(2,1,0),(43,1,0),(1901,1,0)])
          (.node (12040969,7,[(2,3,0),(3,1,0),(501707,1,39)])
            (.node (3087107,2,[(2,1,0),(11,1,0),(23,1,0),(6101,1,0)])
              certTree_s72
              certTree_s73)
            (.node (577637,2,[(2,2,0),(144409,1,103)])
              certTree_s74
              certTree_s75))
          (.node (8989126031,13,[(2,1,0),(5,1,0),(898912603,1,55)])
            (.node (828131,2,[(2,1,0),(5,1,0),(82813,1,87)])
              certTree_s76
              certTree_s77)
            (.node (5997613,2,[(2,2,0),(3,1,0),(499801,1,119)])
              certTree_s78
              certTree_s79))))
      (.node (88811,2,[(2,1,0),(5,1,0),(83,1,0),(107,1,0)])
        (.node (88943861,3,[(2,2,0),(5,1,0),(317,1,0),(14029,1,0)])
          (.node (122867,2,[(2,1,0),(23,1,0),(2671,1,0)])
            (.node (135469,2,[(2,2,0),(3,2,0),(53,1,0),(71,1,0)])
              certTree_s80
              certTree_s81)
            (.node (17583290771,2,[(2,1,0),(5,1,0),(1758329077,1,99)])
              certTree_s82
              certTree_s83))
          (.node (7053816461,2,[(2,2,0),(5,1,0),(17,1,0),(20746519,1,51)])
            (.node (10106113,5,[(2,8,0),(3,1,0),(13159,1,0)])
              certTree_s84
              certTree_s85)
            (.node (104381,2,[(2,2,0),(5,1,0),(17,1,0),(307,1,0)])
              certTree_s86
              certTree_s87)))
        (.node (11811891067,2,[(2,1,0),(3,1,0),(17317,1,0),(113683,1,27)])
          (.node (32205709,10,[(2,2,0),(3,3,0),(298201,1,43)])
            (.node (1288249,17,[(2,3,0),(3,1,0),(13,1,0),(4129,1,0)])
              certTree_s88
              certTree_s89)
            (.node (150587,2,[(2,1,0),(17,1,0),(43,1,0),(103,1,0)])
              certTree_s90
              certTree_s91))
          (.node (56986152283,2,[(2,1,0),(3,2,0),(97,1,0),(2999,1,0),(10883,1,0)])
            (.node (570077,2,[(2,2,0),(13,1,0),(19,1,0),(577,1,0)])
              certTree_s92
              certTree_s93)
            (.node (73599349,6,[(2,2,0),(3,1,0),(6133279,1,123)])
              certTree_s94
              certTree_s95)))))
    (.node (310394059,10,[(2,1,0),(3,1,0),(13,1,0),(17,1,0),(234083,1,5)])
      (.node (198941,3,[(2,2,0),(5,1,0),(7,3,0),(29,1,0)])
        (.node (222791,7,[(2,1,0),(5,1,0),(22279,1,0)])
          (.node (361217,5,[(2,8,0),(17,1,0),(83,1,0)])
            (.node (1582579,2,[(2,1,0),(3,4,0),(9769,1,0)])
              certTree_s96
              certTree_s97)
            (.node (20932489,11,[(2,3,0),(3,2,0),(307,1,0),(947,1,0)])
              certTree_s98
              certTree_s99))
          (.node (38728666063,3,[(2,1,0),(3,2,0),(4229,1,0),(508771,1,49)])
            (.node (59475043,2,[(2,1,0),(3,2,0),(11,1,0),(139,1,0),(2161,1,0)])
              certTree_s100
              certTree_s101)
            (.node (133277,2,[(2,2,0),(11,1,0),(13,1,0),(233,1,0)])
              certTree_s102
              certTree_s103)))
        (.node (779584810421,3,[(2,2,0),(5,1,0),(13,1,0),(47,1,0),(4003,1,0),(15937,1,0)])
          (.node (32205707,5,[(2,1,0),(13,1,0),(1238681,1,41)])
            (.node (644123,2,[(2,1,0),(443,1,0),(727,1,0)])
              certTree_s104
              certTree_s105)
            (.node (781511,11,[(2,1,0),(5,1,0),(31,1,0),(2521,1,0)])
              certTree_s106
              certTree_s107))
          (.node (187273459,3,[(2,1,0),(3,4,0),(1156009,1,57)])
            (.node (315881,3,[(2,3,0),(5,1,0),(53,1,0),(149,1,0)])
              certTree_s108
              certTree_s109)
            (.node (73599347,2,[(2,1,0),(41,1,0),(897553,1,121)])
              certTree_s110
              certTree_s111))))
      (.node (145931,2,[(2,1,0),(5,1,0),(14593,1,0)])
        (.node (88943863,3,[(2,1,0),(3,1,0),(7,1,0),(2117711,1,21)])
          (.node (250853,2,[(2,2,0),(7,1,0),(17,2,0),(31,1,0)])
            (.node (172321,13,[(2,5,0),(3,1,0),(5,1,0),(359,1,0)])
              certTree_s112
              certTree_s113)
            (.node (17583290773,2,[(2,2,0),(3,1,0),(1465274231,1,101)])
              certTree_s114
              certTree_s115))
          (.node (7053816463,12,[(2,1,0),(3,1,0),(7,2,0),(11,1,0),(19,1,0),(114797,1,53)])
            (.node (108289,7,[(2,8,0),(3,2,0),(47,1,0)])
              certTree_s116
              certTree_s117)
            (.node (5997611,2,[(2,1,0),(5,1,0),(461,1,0),(1301,1,0)])
              certTree_s118
              certTree_s119)))
        (.node (313637,2,[(2,2,0),(89,1,0),(881,1,0)])
          (.node (9211291,3,[(2,1,0),(3,1,0),(5,1,0),(11,1,0),(103,1,0),(271,1,0)])
            (.node (498467,2,[(2,1,0),(249233,1,77)])
              certTree_s120
              certTree_s121)
            (.node (574619,6,[(2,1,0),(11,1,0),(26119,1,0)])
              certTree_s122
              certTree_s123))
          (.node (327188809,7,[(2,3,0),(3,5,0),(47,1,0),(3581,1,0)])
            (.node (1868747,2,[(2,1,0),(11,1,0),(173,1,0),(491,1,0)])
              certTree_s124
              certTree_s125)
            (.node (1069219,3,[(2,1,0),(3,2,0),(191,1,0),(311,1,0)])
              certTree_s126
              certTree_s127)))))))

private def scanTwinCheck : ℕ → ℕ → ℕ → Option ℕ
  | _, 0, idx => some idx
  | cur, len + 1, idx =>
    if isTwinBool cur then
      if twinTree.get? idx == some cur then scanTwinCheck (cur + 1) len (idx + 1)
      else none
    else scanTwinCheck (cur + 1) len idx

open Classical in
private lemma scanTwinCheck_spec (cur len idx endIdx : ℕ)
    (hidx : idx = Nat.count IsLesserTwin cur)
    (hscan : scanTwinCheck cur len idx = some endIdx) :
    endIdx = Nat.count IsLesserTwin (cur + len) ∧
      ∀ k : ℕ, idx ≤ k → k < endIdx →
        ∃ m : ℕ, IsLesserTwin m ∧ Nat.count IsLesserTwin m = k ∧ twinTree.get? k = some m := by
  induction len generalizing cur idx with
  | zero =>
    simp only [scanTwinCheck, Option.some.injEq] at hscan
    subst hscan
    refine ⟨by simpa using hidx, fun k hk1 hk2 => by omega⟩
  | succ len ih =>
    rw [scanTwinCheck] at hscan
    have hcount_succ : Nat.count IsLesserTwin (cur + 1) =
        if isTwinBool cur then Nat.count IsLesserTwin cur + 1 else Nat.count IsLesserTwin cur := by
      rw [Nat.count_succ]
      by_cases ht : isTwinBool cur = true
      · simp [ht, (isTwinBool_iff cur).mp ht]
      · have hnt : ¬ IsLesserTwin cur := fun h => ht ((isTwinBool_iff cur).mpr h)
        simp [ht, hnt]
    by_cases ht : isTwinBool cur = true
    · by_cases hget : (twinTree.get? idx == some cur) = true
      · simp only [ht, ↓reduceIte, hget] at hscan
        have hget_eq : twinTree.get? idx = some cur := beq_iff_eq.mp hget
        have hnext_idx : idx + 1 = Nat.count IsLesserTwin (cur + 1) := by
          rw [hcount_succ, ht, if_pos rfl, hidx]
        obtain ⟨hend, hmem⟩ := ih (cur + 1) (idx + 1) hnext_idx hscan
        refine ⟨by rw [show cur + (len + 1) = cur + 1 + len by omega]; exact hend, fun k hk1 hk2 => ?_⟩
        rcases eq_or_lt_of_le hk1 with rfl | hlt
        · exact ⟨cur, (isTwinBool_iff cur).mp ht, hidx.symm, hget_eq⟩
        · exact hmem k hlt hk2
      · simp only [ht, ↓reduceIte, hget, Bool.false_eq_true] at hscan
        contradiction
    · simp only [ht, ↓reduceIte, Bool.false_eq_true] at hscan
      have hnext_idx : idx = Nat.count IsLesserTwin (cur + 1) := by
        rw [hcount_succ, if_neg ht, hidx]
      obtain ⟨hend, hmem⟩ := ih (cur + 1) idx hnext_idx hscan
      exact ⟨by rw [show cur + (len + 1) = cur + 1 + len by omega]; exact hend, hmem⟩

private lemma scan_0 : scanTwinCheck 0 4000 0 = some 103 := by decide +kernel
private lemma scan_1 : scanTwinCheck 4000 4000 103 = some 175 := by decide +kernel
private lemma scan_2 : scanTwinCheck 8000 4000 175 = some 235 := by decide +kernel
private lemma scan_3 : scanTwinCheck 12000 4000 235 = some 284 := by decide +kernel
private lemma scan_4 : scanTwinCheck 16000 4000 284 = some 342 := by decide +kernel
private lemma scan_5 : scanTwinCheck 20000 4000 342 = some 402 := by decide +kernel
private lemma scan_6 : scanTwinCheck 24000 4000 402 = some 446 := by decide +kernel
private lemma scan_7 : scanTwinCheck 28000 4000 446 = some 491 := by decide +kernel
private lemma scan_8 : scanTwinCheck 32000 4000 491 = some 550 := by decide +kernel
private lemma scan_9 : scanTwinCheck 36000 4000 550 = some 591 := by decide +kernel
private lemma scan_10 : scanTwinCheck 40000 4000 591 = some 634 := by decide +kernel
private lemma scan_11 : scanTwinCheck 44000 4000 634 = some 675 := by decide +kernel
private lemma scan_12 : scanTwinCheck 48000 4000 675 = some 728 := by decide +kernel
private lemma scan_13 : scanTwinCheck 52000 4000 728 = some 766 := by decide +kernel
private lemma scan_14 : scanTwinCheck 56000 4000 766 = some 811 := by decide +kernel
private lemma scan_15 : scanTwinCheck 60000 4000 811 = some 845 := by decide +kernel
private lemma scan_16 : scanTwinCheck 64000 4000 845 = some 884 := by decide +kernel
private lemma scan_17 : scanTwinCheck 68000 4000 884 = some 931 := by decide +kernel
private lemma scan_18 : scanTwinCheck 72000 4000 931 = some 967 := by decide +kernel
private lemma scan_19 : scanTwinCheck 76000 3560 967 = some 1000 := by decide +kernel

open Classical in
private lemma twinTree_spec : ∀ k : ℕ, k < 1000 →
    ∃ m : ℕ, twinTree.get? k = some m ∧ lesserTwin (k + 1) = m := by
  have h0 := scanTwinCheck_spec 0 4000 0 103 (by rw [Nat.count_zero]) scan_0
  have h1 := scanTwinCheck_spec 4000 4000 103 175 h0.1 scan_1
  have h2 := scanTwinCheck_spec 8000 4000 175 235 h1.1 scan_2
  have h3 := scanTwinCheck_spec 12000 4000 235 284 h2.1 scan_3
  have h4 := scanTwinCheck_spec 16000 4000 284 342 h3.1 scan_4
  have h5 := scanTwinCheck_spec 20000 4000 342 402 h4.1 scan_5
  have h6 := scanTwinCheck_spec 24000 4000 402 446 h5.1 scan_6
  have h7 := scanTwinCheck_spec 28000 4000 446 491 h6.1 scan_7
  have h8 := scanTwinCheck_spec 32000 4000 491 550 h7.1 scan_8
  have h9 := scanTwinCheck_spec 36000 4000 550 591 h8.1 scan_9
  have h10 := scanTwinCheck_spec 40000 4000 591 634 h9.1 scan_10
  have h11 := scanTwinCheck_spec 44000 4000 634 675 h10.1 scan_11
  have h12 := scanTwinCheck_spec 48000 4000 675 728 h11.1 scan_12
  have h13 := scanTwinCheck_spec 52000 4000 728 766 h12.1 scan_13
  have h14 := scanTwinCheck_spec 56000 4000 766 811 h13.1 scan_14
  have h15 := scanTwinCheck_spec 60000 4000 811 845 h14.1 scan_15
  have h16 := scanTwinCheck_spec 64000 4000 845 884 h15.1 scan_16
  have h17 := scanTwinCheck_spec 68000 4000 884 931 h16.1 scan_17
  have h18 := scanTwinCheck_spec 72000 4000 931 967 h17.1 scan_18
  have h19 := scanTwinCheck_spec 76000 3560 967 1000 h18.1 scan_19
  intro k hk
  have hk_mem : ∃ m : ℕ, IsLesserTwin m ∧ Nat.count IsLesserTwin m = k ∧ twinTree.get? k = some m := by
    by_cases hc0 : k < 103
    · exact h0.2 k (by omega) hc0
    by_cases hc1 : k < 175
    · exact h1.2 k (by omega) hc1
    by_cases hc2 : k < 235
    · exact h2.2 k (by omega) hc2
    by_cases hc3 : k < 284
    · exact h3.2 k (by omega) hc3
    by_cases hc4 : k < 342
    · exact h4.2 k (by omega) hc4
    by_cases hc5 : k < 402
    · exact h5.2 k (by omega) hc5
    by_cases hc6 : k < 446
    · exact h6.2 k (by omega) hc6
    by_cases hc7 : k < 491
    · exact h7.2 k (by omega) hc7
    by_cases hc8 : k < 550
    · exact h8.2 k (by omega) hc8
    by_cases hc9 : k < 591
    · exact h9.2 k (by omega) hc9
    by_cases hc10 : k < 634
    · exact h10.2 k (by omega) hc10
    by_cases hc11 : k < 675
    · exact h11.2 k (by omega) hc11
    by_cases hc12 : k < 728
    · exact h12.2 k (by omega) hc12
    by_cases hc13 : k < 766
    · exact h13.2 k (by omega) hc13
    by_cases hc14 : k < 811
    · exact h14.2 k (by omega) hc14
    by_cases hc15 : k < 845
    · exact h15.2 k (by omega) hc15
    by_cases hc16 : k < 884
    · exact h16.2 k (by omega) hc16
    by_cases hc17 : k < 931
    · exact h17.2 k (by omega) hc17
    by_cases hc18 : k < 967
    · exact h18.2 k (by omega) hc18
    exact h19.2 k (by omega) hk
  obtain ⟨m, hm_twin, hm_cnt, hm_get⟩ := hk_mem
  refine ⟨m, hm_get, ?_⟩
  change Nat.nth IsLesserTwin ((k + 1) - 1) = m
  rw [Nat.add_sub_cancel, ← hm_cnt, Nat.nth_count hm_twin]

private def checkPrattAt (idx : ℕ) : Bool :=
  match certTree.get? idx with
  | none => false
  | some (p, a, facs) =>
    if 1 < p then
      (powMod a (p - 1) p == 1) &&
      (prodFacs facs == p - 1) &&
      facs.all (fun (q, _e, qIdx) =>
        (if q ≤ 80000 then isPrimeSmall q
         else if qIdx < idx then
           match certTree.get? qIdx with
           | some (qp, _, _) => qp == q
           | none => false
         else false) &&
        (powMod a ((p - 1) / q) p != 1))
    else false

private def checkPrattRange : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, len + 1 => checkPrattAt lo && checkPrattRange (lo + 1) len

private lemma checkPrattRange_mem (lo len idx : ℕ) (hlo : lo ≤ idx) (hhi : idx < lo + len)
    (hchk : checkPrattRange lo len = true) : checkPrattAt idx = true := by
  induction len generalizing lo with
  | zero => omega
  | succ len ih =>
    simp only [checkPrattRange, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact hchk.1
    · exact ih (lo + 1) hlt (by omega) hchk.2

private lemma pratt_blk_0 : checkPrattRange 0 100 = true := by decide +kernel
private lemma pratt_blk_1 : checkPrattRange 100 100 = true := by decide +kernel
private lemma pratt_blk_2 : checkPrattRange 200 100 = true := by decide +kernel
private lemma pratt_blk_3 : checkPrattRange 300 100 = true := by decide +kernel
private lemma pratt_blk_4 : checkPrattRange 400 100 = true := by decide +kernel
private lemma pratt_blk_5 : checkPrattRange 500 100 = true := by decide +kernel
private lemma pratt_blk_6 : checkPrattRange 600 100 = true := by decide +kernel
private lemma pratt_blk_7 : checkPrattRange 700 100 = true := by decide +kernel
private lemma pratt_blk_8 : checkPrattRange 800 100 = true := by decide +kernel
private lemma pratt_blk_9 : checkPrattRange 900 100 = true := by decide +kernel
private lemma pratt_blk_10 : checkPrattRange 1000 100 = true := by decide +kernel
private lemma pratt_blk_11 : checkPrattRange 1100 100 = true := by decide +kernel
private lemma pratt_blk_12 : checkPrattRange 1200 100 = true := by decide +kernel
private lemma pratt_blk_13 : checkPrattRange 1300 100 = true := by decide +kernel
private lemma pratt_blk_14 : checkPrattRange 1400 100 = true := by decide +kernel
private lemma pratt_blk_15 : checkPrattRange 1500 100 = true := by decide +kernel
private lemma pratt_blk_16 : checkPrattRange 1600 100 = true := by decide +kernel
private lemma pratt_blk_17 : checkPrattRange 1700 100 = true := by decide +kernel
private lemma pratt_blk_18 : checkPrattRange 1800 100 = true := by decide +kernel
private lemma pratt_blk_19 : checkPrattRange 1900 100 = true := by decide +kernel
private lemma pratt_blk_20 : checkPrattRange 2000 100 = true := by decide +kernel
private lemma pratt_blk_21 : checkPrattRange 2100 100 = true := by decide +kernel
private lemma pratt_blk_22 : checkPrattRange 2200 100 = true := by decide +kernel
private lemma pratt_blk_23 : checkPrattRange 2300 100 = true := by decide +kernel
private lemma pratt_blk_24 : checkPrattRange 2400 100 = true := by decide +kernel
private lemma pratt_blk_25 : checkPrattRange 2500 100 = true := by decide +kernel
private lemma pratt_blk_26 : checkPrattRange 2600 100 = true := by decide +kernel
private lemma pratt_blk_27 : checkPrattRange 2700 36 = true := by decide +kernel

private lemma certTree_prime : ∀ idx : ℕ, idx < 2736 →
    ∃ node, certTree.get? idx = some node ∧ node.1.Prime := by
  have hall : ∀ idx : ℕ, idx < 2736 → checkPrattAt idx = true := by
    intro idx hidx
    by_cases hcb0 : idx < 100
    · exact checkPrattRange_mem 0 100 idx (by omega) hcb0 pratt_blk_0
    by_cases hcb1 : idx < 200
    · exact checkPrattRange_mem 100 100 idx (by omega) hcb1 pratt_blk_1
    by_cases hcb2 : idx < 300
    · exact checkPrattRange_mem 200 100 idx (by omega) hcb2 pratt_blk_2
    by_cases hcb3 : idx < 400
    · exact checkPrattRange_mem 300 100 idx (by omega) hcb3 pratt_blk_3
    by_cases hcb4 : idx < 500
    · exact checkPrattRange_mem 400 100 idx (by omega) hcb4 pratt_blk_4
    by_cases hcb5 : idx < 600
    · exact checkPrattRange_mem 500 100 idx (by omega) hcb5 pratt_blk_5
    by_cases hcb6 : idx < 700
    · exact checkPrattRange_mem 600 100 idx (by omega) hcb6 pratt_blk_6
    by_cases hcb7 : idx < 800
    · exact checkPrattRange_mem 700 100 idx (by omega) hcb7 pratt_blk_7
    by_cases hcb8 : idx < 900
    · exact checkPrattRange_mem 800 100 idx (by omega) hcb8 pratt_blk_8
    by_cases hcb9 : idx < 1000
    · exact checkPrattRange_mem 900 100 idx (by omega) hcb9 pratt_blk_9
    by_cases hcb10 : idx < 1100
    · exact checkPrattRange_mem 1000 100 idx (by omega) hcb10 pratt_blk_10
    by_cases hcb11 : idx < 1200
    · exact checkPrattRange_mem 1100 100 idx (by omega) hcb11 pratt_blk_11
    by_cases hcb12 : idx < 1300
    · exact checkPrattRange_mem 1200 100 idx (by omega) hcb12 pratt_blk_12
    by_cases hcb13 : idx < 1400
    · exact checkPrattRange_mem 1300 100 idx (by omega) hcb13 pratt_blk_13
    by_cases hcb14 : idx < 1500
    · exact checkPrattRange_mem 1400 100 idx (by omega) hcb14 pratt_blk_14
    by_cases hcb15 : idx < 1600
    · exact checkPrattRange_mem 1500 100 idx (by omega) hcb15 pratt_blk_15
    by_cases hcb16 : idx < 1700
    · exact checkPrattRange_mem 1600 100 idx (by omega) hcb16 pratt_blk_16
    by_cases hcb17 : idx < 1800
    · exact checkPrattRange_mem 1700 100 idx (by omega) hcb17 pratt_blk_17
    by_cases hcb18 : idx < 1900
    · exact checkPrattRange_mem 1800 100 idx (by omega) hcb18 pratt_blk_18
    by_cases hcb19 : idx < 2000
    · exact checkPrattRange_mem 1900 100 idx (by omega) hcb19 pratt_blk_19
    by_cases hcb20 : idx < 2100
    · exact checkPrattRange_mem 2000 100 idx (by omega) hcb20 pratt_blk_20
    by_cases hcb21 : idx < 2200
    · exact checkPrattRange_mem 2100 100 idx (by omega) hcb21 pratt_blk_21
    by_cases hcb22 : idx < 2300
    · exact checkPrattRange_mem 2200 100 idx (by omega) hcb22 pratt_blk_22
    by_cases hcb23 : idx < 2400
    · exact checkPrattRange_mem 2300 100 idx (by omega) hcb23 pratt_blk_23
    by_cases hcb24 : idx < 2500
    · exact checkPrattRange_mem 2400 100 idx (by omega) hcb24 pratt_blk_24
    by_cases hcb25 : idx < 2600
    · exact checkPrattRange_mem 2500 100 idx (by omega) hcb25 pratt_blk_25
    by_cases hcb26 : idx < 2700
    · exact checkPrattRange_mem 2600 100 idx (by omega) hcb26 pratt_blk_26
    exact checkPrattRange_mem 2700 36 idx (by omega) hidx pratt_blk_27
  intro idx
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    intro hidx
    have hchk := hall idx hidx
    unfold checkPrattAt at hchk
    cases hget : certTree.get? idx with
    | none => simp [hget] at hchk
    | some node =>
      rcases node with ⟨p, a, facs⟩
      simp only [hget] at hchk
      by_cases hp1 : 1 < p
      · simp only [hp1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
        rcases hchk with ⟨⟨hpow1, hprod⟩, hfacs⟩
        have hfac_prime : ∀ x ∈ facs, x.1.Prime := by
          intro x hx
          rcases x with ⟨q, e, qIdx⟩
          have hxchk := hfacs (q, e, qIdx) hx
          have hqchk := hxchk.1
          dsimp only at hqchk
          by_cases hsmall : q ≤ 80000
          · simp only [hsmall, ↓reduceIte] at hqchk
            exact (isPrimeSmall_iff q).mp hqchk
          · simp only [hsmall, ↓reduceIte] at hqchk
            by_cases hlt_idx : qIdx < idx
            · simp only [hlt_idx, ↓reduceIte] at hqchk
              cases hqg : certTree.get? qIdx with
              | none => simp [hqg] at hqchk
              | some qnode =>
                rcases qnode with ⟨qp, qa, qfacs⟩
                simp only [hqg] at hqchk
                have hqp_eq : qp = q := beq_iff_eq.mp hqchk
                obtain ⟨qnode', hqg', hqp'⟩ := ih qIdx hlt_idx (by omega)
                rw [hqg] at hqg'
                injection hqg' with heq
                subst heq
                exact hqp_eq ▸ hqp'
            · simp only [hlt_idx, ↓reduceIte] at hqchk
              simp at hqchk
        refine ⟨(p, a, facs), rfl, prime_of_pratt (a := a) hp1 ?_ ?_⟩
        · rwa [← powMod_eq a (p - 1) p hp1]
        · intro q hq hqdvd
          rw [← hprod] at hqdvd
          obtain ⟨⟨q', e', qIdx'⟩, hxmem, hqeq⟩ := mem_prodFacs_of_dvd hq facs hfac_prime hqdvd
          dsimp only at hqeq
          subst hqeq
          have hxchk := hfacs (q', e', qIdx') hxmem
          have hne1 : powMod a ((p - 1) / q') p ≠ 1 := by
            simpa [bne_iff_ne] using hxchk.2
          rwa [← powMod_eq a ((p - 1) / q') p hp1]
      · simp only [hp1, ↓reduceIte] at hchk
        simp at hchk

private lemma cert_ok_prime (idx q : ℕ)
    (hok : (if q ≤ 80000 then isPrimeSmall q else if idx < 2736 then
      match certTree.get? idx with | some (p1, _, _) => p1 == q | none => false else false) = true) :
    q.Prime := by
  by_cases hsmall : q ≤ 80000
  · simp only [hsmall, ↓reduceIte] at hok
    exact (isPrimeSmall_iff q).mp hok
  · simp only [hsmall, ↓reduceIte] at hok
    by_cases hlt : idx < 2736
    · simp only [hlt, ↓reduceIte] at hok
      cases hget : certTree.get? idx with
      | none => simp [hget] at hok
      | some nd =>
        rcases nd with ⟨p1, a1, facs1⟩
        simp only [hget] at hok
        have hp1_eq : p1 = q := beq_iff_eq.mp hok
        obtain ⟨nd', hget', hp'⟩ := certTree_prime idx hlt
        rw [hget] at hget'
        injection hget' with heq
        subst heq
        exact hp1_eq ▸ hp'
    · simp only [hlt, ↓reduceIte] at hok
      simp at hok

private def checkWitAt (k : ℕ) : Bool :=
  match twinTree.get? k, witTree.get? k with
  | some p, some (B, idx1, idx2) =>
    if 0 < B then
      let q := ((p : ℤ) - (B : ℤ) ^ 2).natAbs ^ 2 + B
      let ok1 := if q ≤ 80000 then isPrimeSmall q else if idx1 < 2736 then
                 match certTree.get? idx1 with | some (p1, _, _) => p1 == q | none => false else false
      let ok2 := if q + 2 ≤ 80000 then isPrimeSmall (q + 2) else if idx2 < 2736 then
                 match certTree.get? idx2 with | some (p2, _, _) => p2 == q + 2 | none => false else false
      ok1 && ok2
    else false
  | _, _ => false

private def checkWitRange : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, len + 1 => checkWitAt lo && checkWitRange (lo + 1) len

private lemma checkWitRange_mem (lo len k : ℕ) (hlo : lo ≤ k) (hhi : k < lo + len)
    (hchk : checkWitRange lo len = true) : checkWitAt k = true := by
  induction len generalizing lo with
  | zero => omega
  | succ len ih =>
    simp only [checkWitRange, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact hchk.1
    · exact ih (lo + 1) hlt (by omega) hchk.2

private lemma wit_blk_0 : checkWitRange 0 100 = true := by decide +kernel
private lemma wit_blk_1 : checkWitRange 100 100 = true := by decide +kernel
private lemma wit_blk_2 : checkWitRange 200 100 = true := by decide +kernel
private lemma wit_blk_3 : checkWitRange 300 100 = true := by decide +kernel
private lemma wit_blk_4 : checkWitRange 400 100 = true := by decide +kernel
private lemma wit_blk_5 : checkWitRange 500 100 = true := by decide +kernel
private lemma wit_blk_6 : checkWitRange 600 100 = true := by decide +kernel
private lemma wit_blk_7 : checkWitRange 700 100 = true := by decide +kernel
private lemma wit_blk_8 : checkWitRange 800 100 = true := by decide +kernel
private lemma wit_blk_9 : checkWitRange 900 100 = true := by decide +kernel

private lemma int_sq_add_toNat (z : ℤ) (B : ℕ) :
    (z ^ 2 + (B : ℤ)).toNat = z.natAbs ^ 2 + B := by
  have hsq : z ^ 2 = ((z.natAbs ^ 2 : ℕ) : ℤ) := by
    rw [Int.natCast_pow, Int.natAbs_sq]
  rw [hsq, ← Int.natCast_add, Int.toNat_natCast]

end OMA.P_oeis_a099742_R1

open OMA.S_oeis_a099742 OMA.P_oeis_a099742_R1

theorem OMA.solution : OMA.R_oeis_a099742_R1.H1 := by
  intro n hn1 hn1000
  let k := n - 1
  have hk : k < 1000 := by omega
  have hkn : k + 1 = n := by omega
  obtain ⟨p, hp_get, hp_nth⟩ := twinTree_spec k hk
  have hchk : checkWitAt k = true := by
    by_cases hwb0 : k < 100
    · exact checkWitRange_mem 0 100 k (by omega) hwb0 wit_blk_0
    by_cases hwb1 : k < 200
    · exact checkWitRange_mem 100 100 k (by omega) hwb1 wit_blk_1
    by_cases hwb2 : k < 300
    · exact checkWitRange_mem 200 100 k (by omega) hwb2 wit_blk_2
    by_cases hwb3 : k < 400
    · exact checkWitRange_mem 300 100 k (by omega) hwb3 wit_blk_3
    by_cases hwb4 : k < 500
    · exact checkWitRange_mem 400 100 k (by omega) hwb4 wit_blk_4
    by_cases hwb5 : k < 600
    · exact checkWitRange_mem 500 100 k (by omega) hwb5 wit_blk_5
    by_cases hwb6 : k < 700
    · exact checkWitRange_mem 600 100 k (by omega) hwb6 wit_blk_6
    by_cases hwb7 : k < 800
    · exact checkWitRange_mem 700 100 k (by omega) hwb7 wit_blk_7
    by_cases hwb8 : k < 900
    · exact checkWitRange_mem 800 100 k (by omega) hwb8 wit_blk_8
    exact checkWitRange_mem 900 100 k (by omega) hk wit_blk_9
  unfold checkWitAt at hchk
  rw [hp_get] at hchk
  cases hwg : witTree.get? k with
  | none => simp [hwg] at hchk
  | some w =>
    rcases w with ⟨B, idx1, idx2⟩
    simp only [hwg] at hchk
    by_cases hB : 0 < B
    · simp only [hB, ↓reduceIte, Bool.and_eq_true] at hchk
      let q := ((p : ℤ) - (B : ℤ) ^ 2).natAbs ^ 2 + B
      have hq_eq : ((((lesserTwin n : ℤ) - (B : ℤ) ^ 2) ^ 2 + (B : ℤ)).toNat) = q := by
        rw [← hkn, hp_nth]
        exact int_sq_add_toNat _ _
      refine ⟨B, hB, ?_⟩
      rw [hq_eq]
      exact ⟨cert_ok_prime idx1 q hchk.1, cert_ok_prime idx2 (q + 2) hchk.2⟩
    · simp only [hB, ↓reduceIte] at hchk
      simp at hchk
