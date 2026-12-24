import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1
import Mathlib

/-
# Odd weird numbers starting with 3⁸, 7, 11 and 19

Credit to @sturdy4days. This is a case of Wenjie Fang's Theorem 1.1
(https://arxiv.org/abs/2207.12906), from @AndrewRegnier's split #237972.

Use the interval of subset sums of the proper divisors of 3³ · 7 · 11
and extend by prime powers. The factor 19 leaves only three small
exceptions, namely 2, 5 and 6.

For each exception t, take a prefix A of six prime powers and write T
for the product of the other three. A must be deficient, and the sum
S of all divisors of A must divide 2AT+t. Only three possible T remain
under the size bound. Two contain a forbidden small prime. The third
has no divisor in the possible range of its least prime factor.

The interval and modular arguments adapt earlier work by @sturdy4days
on 3, 11, 13 and on 3, 7, 29, 31, 37, 43, and @tic-top's interval method.
-/

namespace OddWeird7x11x19

private def mask : List ℕ → ℕ
  | [] => 1
  | d :: l => mask l ||| (mask l <<< d)

private def ordered (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d :: l => Nat.blt d b && (A % d == 0) && ordered A d l

/-- Test a central interval in the exact subset-sum bitset of the small divisors. -/
private def central (l : List ℕ) (s : ℕ) : Bool :=
  let ones := 2 ^ (s - 53) - 1
  ((mask l >>> 27) &&& ones) == ones

private def Reach (l : List ℕ) (t : ℕ) : Prop :=
  ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = t

private def Paid (a t : ℕ) : Prop :=
  ∃ s ⊆ a.properDivisors, ∑ d ∈ s, d = t

private def Full (a : ℕ) : Prop := ∀ t, 27 ≤ t → 5 * t ≤ 3 * a → Paid a t

private lemma skip {l : List ℕ} {d t : ℕ} (ht : Reach l t) : Reach (d :: l) t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, by rw [List.toFinset_cons]; exact hs.trans (Finset.subset_insert _ _), he⟩

private lemma addHead {l : List ℕ} {d t : ℕ} (hd : d ∉ l) (ht : Reach l (t-d))
    (h : d ≤ t) : Reach (d :: l) t := by
  obtain ⟨s, hs, he⟩ := ht
  have hn : d ∉ s := fun hx => hd (List.mem_toFinset.mp (hs hx))
  refine ⟨insert d s, ?_, ?_⟩
  · rw [List.toFinset_cons]
    exact Finset.insert_subset_insert d hs
  · rw [Finset.sum_insert hn, he]; omega

private lemma ofMask {l : List ℕ} (hl : l.Nodup) (t : ℕ) (h : (mask l).testBit t = true) :
    Reach l t := by
  induction l generalizing t with
  | nil =>
    change (2 ^ 0 : ℕ).testBit t = true at h
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact ⟨∅, Finset.empty_subset _, by simp [h]⟩
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hl
    rw [mask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with hh | ⟨hh, hy⟩
    · exact skip (ih hn t hh)
    · exact addHead hx (ih hn _ hy) hh

private lemma ofOrdered {a b : ℕ} {l : List ℕ} (h : ordered a b l = true) :
    l.Nodup ∧ ∀ x ∈ l, x ∣ a ∧ x < b := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih =>
    simp only [ordered, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
    obtain ⟨hn, hh⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hx => (Nat.lt_irrefl _) (hh x hx).2, hn⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h'
    · exact ⟨Nat.dvd_of_mod_eq_zero h.1.2, h.1.1⟩
    · exact ⟨(hh y h').1, lt_trans (hh y h').2 h.1.1⟩

private lemma pay {l : List ℕ} {a n t : ℕ} (h : ordered a a l = true)
    (ha : a ∣ n) (hn : 0 < n) (hr : Reach l t) : Paid n t := by
  obtain ⟨s, hs, he⟩ := hr
  refine ⟨s, ?_, he⟩
  intro x hx
  obtain ⟨hd, hlt⟩ := (ofOrdered h).2 x (List.mem_toFinset.mp (hs hx))
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans hd ha, lt_of_lt_of_le hlt (Nat.le_of_dvd hn ha)⟩

private lemma ofCentral {l : List ℕ} {t : ℕ} (hn : l.Nodup) (h : central l l.sum = true)
    (hl : 27 ≤ t) (hu : t + 27 ≤ l.sum) : Reach l t := by
  unfold central at h
  rw [beq_iff_eq] at h
  have hb := congrArg (fun x : ℕ => x.testBit (t - 27)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show t - 27 < l.sum - 53 by omega, decide_true, Bool.and_true,
    show 27 + (t - 27) = t by omega] at hb
  exact ofMask hn t hb

private def seed : List ℕ :=
  [693,297,231,189,99,77,63,33,27,21,11,9,7,3,1]

private lemma seedFull : Full 2079 := by
  have ho : ordered 2079 2079 seed = true := by decide +kernel
  have hc : central seed seed.sum = true := by decide +kernel
  have hs : seed.sum = 1761 := by decide +kernel
  intro t hl ht
  exact pay ho (dvd_refl _) (by decide) (ofCentral (ofOrdered ho).1 hc hl (by omega))

private def small : List ℕ := [21,19,11,9,7,3,1]
private def gaps : List ℕ := [2,5,6]

private lemma tiny {n t : ℕ} (hd : 39501 ∣ n) (hn : 0 < n)
    (h : t < 27) (ht : t ∉ gaps) : Paid n t := by
  have h1 : ordered 39501 39501 small = true := by decide +kernel
  have h2 : ∀ j : Fin 27, j.val ∉ gaps →
      (mask small).testBit j.val = true := by decide +kernel
  exact pay h1 hd hn (ofMask (ofOrdered h1).1 t (h2 ⟨t,h⟩ ht))

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

private lemma combine {A q B : ℕ} (hA : 0 < A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (fun v => q * v), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hxA := Nat.mem_divisors.mp (hU hx)
      have h1 := Nat.le_of_dvd hA hxA.1
      have h2 := Nat.le_of_dvd hB hAB
      have h3 := hq.two_le
      rw [Nat.mem_properDivisors]
      refine ⟨dvd_trans hxA.1 (dvd_trans hAB (dvd_mul_left B q)), ?_⟩
      nlinarith
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have hv' := Nat.mem_properDivisors.mp (hV hv)
      rw [Nat.mem_properDivisors]
      exact ⟨Nat.mul_dvd_mul_left q hv'.1, Nat.mul_lt_mul_of_pos_left hv'.2 hq.pos⟩
  · have hdisj : Disjoint U (V.image (fun v => q * v)) := by
      rw [Finset.disjoint_left]
      intro x hxU hxV
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hxV
      exact hqA (dvd_trans (dvd_mul_right q v) (Nat.mem_divisors.mp (hU hxU)).1)
    rw [Finset.sum_union hdisj, Finset.sum_image
      (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h), Finset.mul_sum]

private lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    ∑ d ∈ (A * q ^ j).divisors, d = (∑ d ∈ A.divisors, d) * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private def Representatives (A q : ℕ) : Prop :=
  ∀ r : Fin q, ∃ x, x ≤ 45 ∧ x % q = r.val ∧ Paid A x

private lemma reps {A q : ℕ} (l : List ℕ) (ha : 0 < A)
    (ho : ordered A A l = true)
    (hs : ∀ i : Fin q, ∃ j : Fin 46, j.val % q = i.val ∧ (mask l).testBit j.val = true) :
    Representatives A q := by
  intro r
  obtain ⟨j,he,hm⟩ := hs r
  exact ⟨j.val, by omega, he, pay ho (dvd_refl _) ha (ofMask (ofOrdered ho).1 _ hm)⟩

private lemma repeatPrime {A B q : ℕ} (ha : 0 < A) (hq : q.Prime) (hs : q ≤ 13)
    (hqA : ¬ q ∣ A) (hd : A ∣ 2079) (hr : Representatives A q)
    (hb : 0 < B) (h0 : 2079 ∣ B) (base : Full B) (j : ℕ) : Full (B * q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro t hl ht
    have hq' := hq.pos
    have hB : 0 < B * q^j := by positivity
    have hsub : 2079 ∣ B * q^j := dvd_mul_of_dvd_left h0 _
    have hL := Nat.le_of_dvd hB hsub
    rw [show B * q^(j+1) = q * (B * q^j) by ring] at ht ⊢
    by_cases h : 5*t ≤ 3 * (B*q^j)
    · obtain ⟨u,hu,he⟩ := ih t hl h
      refine ⟨u, ?_, he⟩
      intro z hz
      obtain ⟨hdz,hlt⟩ := Nat.mem_properDivisors.mp (hu hz)
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_right hdz _, lt_of_lt_of_le hlt
        (Nat.le_mul_of_pos_left _ hq')⟩
    obtain ⟨x,hx,hmod,u,hu,he⟩ := hr ⟨t%q, Nat.mod_lt _ hq'⟩
    have hdif : q ∣ t-x := (Nat.modEq_iff_dvd' (by omega : x ≤ t)).mp hmod
    obtain ⟨y,hy⟩ := hdif
    have hxy : t = x + q*y := by omega
    have hyl : 27 ≤ y := by
      by_contra! hlo
      have h1 := Nat.mul_le_mul hs (show y ≤ 26 by omega)
      omega
    have hyh : 5*y ≤ 3 * (B * q^j) := by
      apply Nat.le_of_mul_le_mul_left _ hq'
      rw [show q * (5*y) = 5 * (q*y) by ring,
          show q * (3 * (B * q^j)) = 3 * (q * (B * q^j)) by ring]
      omega
    obtain ⟨v,hv,he'⟩ := ih y hyl hyh
    obtain ⟨s,hs,eq⟩ := combine ha hq hqA (dvd_trans hd hsub) hB
      (hu.trans Nat.properDivisors_subset_divisors) hv
    exact ⟨s, hs, by rw [eq,he,he',← hxy]⟩

private lemma coreFull {v w : ℕ} (hv : 1 ≤ v) (hw : 1 ≤ w) :
    Full (3^8 * 7^v * 11^w) := by
  have r3 : Representatives 77 3 :=
    reps [11,7,1] (by decide) (by decide +kernel) (by decide +kernel)
  have r7 : Representatives 297 7 :=
    reps [33,27,11,9,3,1] (by decide) (by decide +kernel) (by decide +kernel)
  have r11 : Representatives 189 11 :=
    reps [27,21,9,7,3,1] (by decide) (by decide +kernel) (by decide +kernel)
  have h3 := repeatPrime (by decide) (by decide) (by decide) (by decide) (by decide)
    r3 (by decide) (dvd_refl _) seedFull 5
  have h7 := repeatPrime (by decide) (by decide) (by decide) (by decide) (by decide)
    r7 (by positivity) (dvd_mul_right _ _) h3 (v-1)
  have h11 := repeatPrime (by decide) (by decide) (by decide) (by decide) (by decide)
    r11 (by positivity) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) h7 (w-1)
  rw [show 3^8 * 7^v * 11^w = 2079 * 3^5 * 7^(v-1) * 11^(w-1) by
    conv_lhs => rw [← Nat.sub_add_cancel hv, ← Nat.sub_add_cancel hw]
    simp only [pow_add]
    ring]
  exact h11

/-- To pay t, write t = x + q*y with x paid by A. For a small quotient,
put the entire amount in x. This avoids any need to fill the small holes twice. -/
private lemma extend {a q : ℕ} (ha : 0 < a) (hp : q.Prime) (hna : ¬ q ∣ a)
    (cap : 45 * (q+1) ≤ a) (base : Full a) (j : ℕ) : Full (a * q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro t hl ht
    have hq := hp.pos
    have hB : 0 < a * q^j := by positivity
    have he : a * q^(j+1) = q * (a * q^j) := by ring
    rw [he] at ht ⊢
    obtain ⟨x,y,hxy,hx,hx',hy⟩ : ∃ x y : ℕ, t = x + q*y ∧ 27 ≤ x ∧
        5*x ≤ 3*a ∧ (y = 0 ∨ 27 ≤ y) := by
      by_cases h : t < 27 * (q+1)
      · exact ⟨t,0,by simp,hl,by omega,Or.inl rfl⟩
      · have hdm := Nat.div_add_mod (t-27) q
        have hm := Nat.mod_lt (t-27) hq
        refine ⟨27 + (t-27)%q, (t-27)/q, by omega, by omega, by omega, Or.inr ?_⟩
        exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have hyl : 5*y ≤ 3*(a * q^j) := by
      apply Nat.le_of_mul_le_mul_left _ hq
      rw [show q * (5*y) = 5 * (q*y) by ring,
          show q * (3 * (a * q^j)) = 3 * (q * (a * q^j)) by ring]
      omega
    obtain ⟨u,hu,hs⟩ := base x hx hx'
    have hpay : Paid (a * q^j) y := by
      rcases hy with rfl | hh
      · exact ⟨∅, Finset.empty_subset _, by simp⟩
      · exact ih y hh hyl
    obtain ⟨v,hv,hs'⟩ := hpay
    obtain ⟨s,hsub,heq⟩ := combine ha hp hna (dvd_mul_right a (q^j)) hB
      (hu.trans Nat.properDivisors_subset_divisors) hv
    exact ⟨s, hsub, by rw [heq, hs, hs', ← hxy]⟩

private def rejected (T : ℕ) : Bool :=
  T % 3 == 0 || T % 11 == 0 || T == 206108633

/-- This only proposes a modular inverse. The certificate checks its residue directly. -/
private def inverse (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, u, _ => u
  | n+1, a, b, u, v =>
    if b = 0 then u else inverse m n b (a%b) v ((u+m-((a/b)*v)%m)%m)

private def witness (A S t : ℕ) : ℕ :=
  let g := S.gcd (2*A)
  let L := S/g
  let a := (2*A)/g
  ((L-(t/g)%L)*inverse L 128 L a 0 1)%L

private def barred (A S t : ℕ) : Bool :=
  let g := S.gcd (2*A)
  let R := witness A S t
  let L := S/g
  (t % g != 0) || (Nat.blt R L && ((2*A*R+t) % S == 0) &&
    (Nat.ble (10^21) (A*R) || (List.range ((10^21 / A) / L + 1)).all fun k =>
      let T := R + L*k
      Nat.ble (10^21) (A*T) || rejected T))

private lemma barred_sound {A S t T W : ℕ} (h : barred A S t = true) (hA : 0 < A)
    (hT : A*T < 10^21) (hd : 2*A*T+t = S*W)
    (hok : rejected T ≠ true) : False := by
  have hm : S ∣ 2*A*T+t := by
    rw [hd]
    exact dvd_mul_right _ _
  have hg : S.gcd (2*A) ∣ t :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right S (2*A)) T)).mp
      (dvd_trans (Nat.gcd_dvd_left S (2*A)) hm)
  simp only [barred, Nat.mod_eq_zero_of_dvd hg, bne_self_eq_false,
    Bool.false_or, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  obtain ⟨⟨hr,hr'⟩,hn⟩ := h
  have hpos : 0 < S := by
    by_contra! hm
    rw [show S = 0 by omega, Nat.zero_div] at hr
    omega
  have hx : 2*A*T+t ≡ 2*A*witness A S t+t [MOD S] :=
    (Nat.modEq_zero_iff_dvd.mpr hm).trans (Nat.modEq_zero_iff_dvd.mpr
      (Nat.dvd_of_mod_eq_zero hr')).symm
  let L := S / S.gcd (2*A)
  have hy := Nat.ModEq.cancel_left_div_gcd hpos (Nat.ModEq.add_right_cancel' t hx)
  change T % L = witness A S t % L at hy
  rw [Nat.mod_eq_of_lt hr] at hy
  have hw : witness A S t ≤ T := by rw [← hy]; exact Nat.mod_le _ _
  rw [Bool.or_eq_true, Nat.ble_eq, List.all_eq_true] at hn
  have hsmall := hn.resolve_left
    (not_le_of_gt (lt_of_le_of_lt (Nat.mul_le_mul_left _ hw) hT))
  have hcap : T ≤ 10^21 / A := (Nat.le_div_iff_mul_le hA).mpr (by rw [mul_comm]; exact hT.le)
  have hj : T/L < 10^21 / A / L + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right hcap)
  have hh := hsmall (T/L) (List.mem_range.mpr hj)
  have hval : witness A S t + L * (T/L) = T := by rw [← hy, Nat.mod_add_div]
  change (Nat.ble (10^21) (A * (witness A S t + L*(T/L))) ||
    rejected (witness A S t + L*(T/L))) = true at hh
  rw [hval, Bool.or_eq_true, Nat.ble_eq] at hh
  exact hok (hh.resolve_left (not_le_of_gt hT))

/-- Stop once a monotone size or abundance bound rules out every remaining choice. -/
private def walk (cut test : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | p :: l => cut p || (test p && walk cut test l)

private def eligible (x : ℕ) : Bool :=
  Nat.ble 21 x && x%2 != 0 && x%3 != 0 && x%5 != 0 && x%7 != 0 && x%11 != 0 && x%13 != 0 && x%17 != 0 && x%19 != 0

private def choices (lim : ℕ) : List ℕ := (List.range lim).filter eligible

private def indices : List ℕ := [1,2,3,4,5,6]

private def cutAt (n w m x : ℕ) : Bool :=
  Nat.ble (10^21) (n*x^(m+2)) ||
    (Nat.blt 1 x && Nat.ble (w*x^(m+2)) (2*n*(x-1)^(m+2)))

private def enter (next : ℕ → ℕ → ℕ → Bool) (x n w : ℕ) : Bool :=
  Nat.ble (2*n) w || !(gaps.any fun t => t % Nat.gcd (2*n) w == 0) || next x n w

/-- The cutoff at lim itself certifies that the list covers all feasible primes. -/
private def grow (m lim : ℕ) (next : ℕ → ℕ → ℕ → Bool) (last n w : ℕ) : Bool :=
  cutAt n w m lim &&
    walk (cutAt n w m) (fun x => Nat.ble (x+1) (last+2) ||
      walk (fun e => Nat.ble (10^21) (n*x^e*x^(m+1)))
        (fun e => enter next x (n*x^e) (w*sigmaPE x e)) indices)
    (choices lim)


private def powers : List ℕ := [1,2,3,4,5,6,7,8,9,10]

private def addPrime (p scale : ℕ) (next : ℕ → ℕ → ℕ → Bool) (_last n w : ℕ) : Bool :=
  Nat.ble (10^21) (n*p^11*scale) &&
    walk (fun e => Nat.ble (10^21) (n*p^e*scale))
      (fun e => enter next p (n*p^e) (w*sigmaPE p e)) powers

private def finish (_last A S : ℕ) := gaps.all (barred A S)
private def stageQ := grow 2 1150 finish
private def stageP := grow 3 330 stageQ
private def stageX := addPrime 19 (21^5) stageP
private def stageW := addPrime 11 (19*21^5) stageX
private def stageV := addPrime 7 (11*(19*21^5)) stageW

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private lemma initialCheck : stageV 3 (3^8) (sigmaPE 3 8) = true := by
  decide +kernel

private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a^b := by
  simpa using Nat.pow_le_pow_right ha h

private lemma sigma_bound {p b : ℕ} (h : b+1 ≤ p) (e : ℕ) :
    b * sigmaPE p e ≤ (b+1)*p^e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    have h' : b * sigmaPE p e ≤ p^(e+1) :=
      ih.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ h)
    rw [sigmaPE, Nat.mul_add, Nat.add_mul, one_mul]
    omega

private lemma walkOK {l : List ℕ} {cut test : ℕ → Bool} {p : ℕ}
    (ord : l.Pairwise (· ≤ ·)) (hm : p ∈ l)
    (allowed : ∀ x ≤ p, cut x = false)
    (h : walk cut test l = true) : test p = true := by
  induction l with
  | nil => simp at hm
  | cons x xs ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp hm with rfl | hmem
    · rw [walk, allowed _ (le_refl _)] at h
      simp only [Bool.false_or, Bool.and_eq_true] at h
      exact h.1
    · rw [walk, allowed _ (le _ hmem)] at h
      simp only [Bool.false_or, Bool.and_eq_true] at h
      exact ih tail hmem h.2

private lemma bleFalse {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  rw [← Bool.not_eq_true, Nat.ble_eq, not_le]

private def Needed (n w : ℕ) : Prop := w < 2*n ∧ ∃ d ∈ gaps, Nat.gcd (2*n) w ∣ d

private lemma neededDown {n w p e : ℕ} (h : Needed (n*p^e) (w*sigmaPE p e)) : Needed n w := by
  have g1 : Nat.gcd (2*n) w ∣ 2*(n*p^e) := by
    rw [← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have g2 : Nat.gcd (2*n) w ∣ w*sigmaPE p e :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  obtain ⟨t,ht,hdiv⟩ := h.2
  refine ⟨?_, t, ht, dvd_trans (Nat.dvd_gcd g1 g2) hdiv⟩
  have hg : p^e ≤ sigmaPE p e := by
    cases e with
    | zero => simp [sigmaPE]
    | succ e => rw [sigmaPE]; omega
  by_contra! hh
  have hx := Nat.mul_le_mul hh hg
  rw [Nat.mul_assoc] at hx
  exact (not_le_of_gt h.1) hx

private lemma enterOK {next : ℕ → ℕ → ℕ → Bool} {x n w : ℕ}
    (need : Needed n w) (h : enter next x n w = true) : next x n w = true := by
  obtain ⟨lt,t,ht,hd⟩ := need
  have ok : (gaps.any fun u => u % Nat.gcd (2*n) w == 0) = true :=
    List.any_eq_true.mpr ⟨t,ht,beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)⟩
  simp only [enter,ok,Bool.not_true,Bool.or_false,Bool.or_eq_true,Nat.ble_eq] at h
  exact h.resolve_left (not_le_of_gt lt)

private lemma addPrimeOK {p n w e scale last : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hp : 0 < p) (he : 1 ≤ e) (hs : n*p^e*scale < 10^21)
    (need : Needed (n*p^e) (w*sigmaPE p e))
    (h : addPrime p scale next last n w = true) :
    next p (n*p^e) (w*sigmaPE p e) = true := by
  have smaller : ∀ i ≤ e, Nat.ble (10^21) (n*p^i*scale) = false := by
    intro i hi
    exact bleFalse.mpr (lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hi))) hs)
  obtain ⟨top,walked⟩ := Bool.and_eq_true_iff.mp h
  have bound : e ≤ 10 := by
    by_contra! hu
    rw [smaller 11 hu] at top
    contradiction
  have hm : e ∈ powers := by simp [powers]; omega
  have step := walkOK (by decide +kernel : powers.Pairwise (· ≤ ·)) hm
    (cut := fun i => Nat.ble (10^21) (n*p^i*scale)) smaller walked
  exact enterOK need step

private lemma choice {p lim : ℕ} (pp : p.Prime) (hp : 21 ≤ p) (hl : p < lim) :
    p ∈ choices lim := by
  have rem (d : ℕ) (h1 : 1 < d) (h2 : d < 21) : p % d ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hl, ?_⟩
  simp only [eligible, Bool.and_eq_true, Nat.ble_eq, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hp,rem 2 (by decide) (by decide)⟩,rem 3 (by decide) (by decide)⟩,
    rem 5 (by decide) (by decide)⟩,rem 7 (by decide) (by decide)⟩,
    rem 11 (by decide) (by decide)⟩,rem 13 (by decide) (by decide)⟩, rem 17 (by decide) (by decide)⟩, rem 19 (by decide) (by decide)⟩

private lemma growOK {m lim last n w p e : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (pp : p.Prime) (hp : last+2 ≤ p) (hp' : 21 ≤ p)
    (he : 1 ≤ e) (he' : e ≤ 6)
    (bound : n*p^e*p^(m+1) < 10^21)
    (need : Needed (n*p^e) (w*sigmaPE p e))
    (ab : ∀ x, 1 < x → x ≤ p → 2*n*(x-1)^(m+2) < w*x^(m+2))
    (h : grow m lim next last n w = true) :
    next p (n*p^e) (w*sigmaPE p e) = true := by
  have allow : ∀ x ≤ p, cutAt n w m x = false := by
    intro x hx
    have b : n*x^(m+2) < 10^21 := calc
      _ = n*x*x^(m+1) := by ring
      _ ≤ n*p^e*p^(m+1) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (hx.trans (grows pp.pos he))) (Nat.pow_le_pow_left hx _)
      _ < _ := bound
    simp only [cutAt, Bool.or_eq_false_iff, Bool.and_eq_false_imp, Nat.blt_eq, bleFalse]
    exact ⟨b,fun h1 => ab x h1 hx⟩
  obtain ⟨hlim,hw⟩ := Bool.and_eq_true_iff.mp h
  have low : p < lim := by
    by_contra! hn
    have hh := allow lim hn
    rw [hh] at hlim
    contradiction
  have ord : (choices lim).Pairwise (· ≤ ·) := List.Pairwise.filter _ List.pairwise_le_range
  have top := walkOK ord (choice pp hp' low) allow hw
  rw [show Nat.ble (p+1) (last+2) = false from bleFalse.mpr (by omega),
    Bool.false_or] at top
  have im : e ∈ indices := by simp [indices]; omega
  have step := walkOK (by decide +kernel : indices.Pairwise (· ≤ ·)) im
    (cut := fun d => Nat.ble (10^21) (n*p^d*p^(m+1)))
    (fun d hd => bleFalse.mpr <| lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pp.pos hd))) bound) top
  exact enterOK need step

private lemma estimateT {n w t m x : ℕ} (hx : 1 < x)
    (ht : x ≤ t)
    (hab : 2*(n*t^m) < w*sigmaPE t m) :
    2*n*(x-1)^1 < w*x^1 := by
  have hx' : 0 < x-1 := by omega
  have bound := (sigma_bound (b := x-1) (p := t) (by omega) m)
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^1)
  apply Nat.lt_of_mul_lt_mul_right (a := t^m)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^1 * (w*sigmaPE t m) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

/-- Peel a prime power off a ratio bound for a shorter suffix. -/
private lemma tighten {n w p e b j : ℕ} (hb : 1 < b) (hp : b ≤ p)
    (h : 2*(n*p^e)*(b-1)^j < (w*sigmaPE p e)*b^j) :
    2*n*(b-1)^(j+1) < w*b^(j+1) := by
  have hw := sigma_bound (b := b-1) (p := p) (by omega) e
  rw [show b-1+1=b by omega] at hw
  apply Nat.lt_of_mul_lt_mul_right (a := p^e)
  calc
    _ = (b-1) * (2*(n*p^e)*(b-1)^j) := by ring
    _ < (b-1) * ((w*sigmaPE p e)*b^j) :=
      Nat.mul_lt_mul_of_pos_left h (by omega)
    _ = w*b^j * ((b-1)*sigmaPE p e) := by ring
    _ ≤ w*b^j * (b*p^e) := Nat.mul_le_mul_left _ hw
    _ = _ := by ring

private lemma lowDef {n a : ℕ} (ha : 0 < a) (hd : a ∣ n) (hlt : a < n)
    (proper : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∑ d ∈ a.divisors, d < 2*a := by
  have h : ∑ d ∈ a.properDivisors, d < a :=
    proper a (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)
  rw [← Nat.insert_self_properDivisors ha.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

set_option maxRecDepth 10000 in
private lemma trial : ∀ x : Fin 600, 21 ≤ x.val → 206108633 % x.val ≠ 0 := by
  decide +kernel

private lemma tailOK {r s z k l m : ℕ}
    (pr : r.Prime) (ps : s.Prime) (pz : z.Prime)
    (hr : 21 ≤ r) (hs : r+2 ≤ s) (hz : s+2 ≤ z)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) :
    rejected (r^k*s^l*z^m) ≠ true := by
  intro h
  have no (d : ℕ) (hd : d.Prime) (h1 : d < 21) : r^k*s^l*z^m % d ≠ 0 := by
    have ht : ¬ d ∣ r^k*s^l*z^m :=
      ndvd_mul2 hd (ndvd_mul2 hd (ndvd_pow hd pr (by omega)) (ndvd_pow hd ps (by omega)))
        (ndvd_pow hd pz (by omega))
    exact fun e => ht (Nat.dvd_of_mod_eq_zero e)
  simp only [rejected,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with (h | h) | h
  · exact no 3 (by decide) (by decide) h
  · exact no 11 (by decide) (by decide) h
  · have low : r < 600 := by
      by_contra! bad
      have key : 600*600*600 ≤ r^k*s^l*z^m :=
        Nat.mul_le_mul (Nat.mul_le_mul (bad.trans (grows pr.pos hk))
          ((show 600 ≤ s by omega).trans (grows ps.pos hl)))
          ((show 600 ≤ z by omega).trans (grows pz.pos hm))
      omega
    have hd : r ∣ r^k*s^l*z^m :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
    rw [h] at hd
    exact trial ⟨r,low⟩ hr (Nat.mod_eq_zero_of_dvd hd)

private def initial (v w x : ℕ) :=
  3^8 * 7^v * 11^w * 19^x

private def sumInitial (v w x : ℕ) :=
  sigmaPE 3 8 * sigmaPE 7 v * sigmaPE 11 w * sigmaPE 19 x

private def value (p q r s z v w x i j k l m : ℕ) :=
  initial v w x * p^i * q^j * r^k * s^l * z^m

private def total (p q r s z v w x i j k l m : ℕ) :=
  sumInitial v w x * sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l * sigmaPE z m

set_option maxHeartbeats 700000 in
private lemma sizes {p q r s z v w x i j k l m : ℕ}
    (hp : 21 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s) (hz : s+2 ≤ z)
    (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (bound : value p q r s z v w x i j k l m < 10^21) :
    initial v w x * 21^5 < 10^21 ∧ i+j+k+l+m ≤ 10 ∧
    45 * (19+1) ≤ 3^8 * 7^v * 11^w ∧
    45 * (p+1) ≤ initial v w x ∧
    45 * (q+1) ≤ initial v w x * p^i ∧
    45 * (r+1) ≤ initial v w x * p^i * q^j ∧
    45 * (s+1) ≤ initial v w x * p^i * q^j * r^k ∧
    45 * (z+1) ≤ initial v w x * p^i * q^j * r^k * s^l := by
  unfold value at bound
  have hp' : p ≤ p^i := grows (by omega) hi
  have hq' : q ≤ q^j := grows (by omega) hj
  have hr' : r ≤ r^k := grows (by omega) hk
  have hs' : s ≤ s^l := grows (by omega) hl
  have hz' : z ≤ z^m := grows (by omega) hm
  have hc : 45927 ≤ 3^8 * 7^v := Nat.mul_le_mul_left (3^8) (grows (by decide : 0 < 7) hv)
  have hd : 505197 ≤ 3^8 * 7^v * 11^w := Nat.mul_le_mul hc (grows (by decide : 0 < 11) hw)
  have hA : 9598743 ≤ initial v w x := Nat.mul_le_mul hd (grows (by decide : 0 < 19) hx)
  have hB : 9598743 * 21 ≤ initial v w x * p^i := Nat.mul_le_mul hA (by omega)
  have hC : 9598743 * 21 * 21 ≤ initial v w x * p^i * q^j :=
    Nat.mul_le_mul hB (by omega : 21 ≤ q^j)
  have hD : 9598743 * 21 * 21 * 21 ≤ initial v w x * p^i * q^j * r^k :=
    Nat.mul_le_mul hC (by omega : 21 ≤ r^k)
  have hE : 9598743 * 21 * 21 * 21 * 21 ≤ initial v w x * p^i * q^j * r^k * s^l :=
    Nat.mul_le_mul hD (by omega : 21 ≤ s^l)
  refine ⟨?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · have cap : initial v w x * 21 * 21 * 21 * 21 * 21 < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) bound
    omega
  · by_contra! h
    have h1 : 9598743 * 21^(i+j+k+l+m) ≤ initial v w x * p^i * q^j * r^k * s^l * z^m := by
      simp only [pow_add, ← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hA (Nat.pow_le_pow_left hp _))
        (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
          (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _)
    have h2 := Nat.mul_le_mul_left 9598743
      (Nat.pow_le_pow_right (by decide : 0 < 21) (show 11 ≤ i+j+k+l+m by omega))
    exact (not_le_of_gt bound) ((by decide : 10^21 ≤ 9598743 * 21^11).trans (h2.trans h1))
  · by_contra! h
    have h1 : 9598743 * 1000 * 1000 * 1000 * 1000 * 1000 ≤
        initial v w x * p^i * q^j * r^k * s^l * z^m :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        hA (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 9598743 * 21 * 10000 * 10000 * 10000 * 10000 ≤
        initial v w x * p^i * q^j * r^k * s^l * z^m :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB (by omega))
        (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 9598743 * 21 * 21 * 10000 * 10000 * 10000 ≤
        initial v w x * p^i * q^j * r^k * s^l * z^m :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hC (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 9598743 * 21 * 21 * 21 * 1000000 * 1000000 ≤
        initial v w x * p^i * q^j * r^k * s^l * z^m :=
      Nat.mul_le_mul (Nat.mul_le_mul hD (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 9598743 * 21 * 21 * 21 * 21 * 1000000000 ≤ initial v w x * p^i * q^j * r^k * s^l * z^m :=
      Nat.mul_le_mul hE (by omega)
    omega

private lemma excess {p q r s z : ℕ} (hp : 21 ≤ p) (hq : p+2 ≤ q)
    (hr : q+2 ≤ r) (hs : r+2 ≤ s) (hz : s+2 ≤ z) (v w x i j k l m : ℕ) :
    5 * (total p q r s z v w x i j k l m - 2 * value p q r s z v w x i j k l m) ≤
      3 * value p q r s z v w x i j k l m := by
  have hb {a : ℕ} (h : 21 ≤ a) := sigma_bound (b := 20) h
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (sigma_bound (p := 3) (b := 2) (by decide) 8)
        (sigma_bound (p := 7) (b := 6) (by decide) v))
      (sigma_bound (p := 11) (b := 10) (by decide) w))
      (sigma_bound (p := 19) (b := 18) (by decide) x)) (hb (a := p) (by omega) i))
      (hb (a := q) (by omega) j)) (hb (a := r) (by omega) k))
      (hb (a := s) (by omega) l)) (hb (a := z) (by omega) m)
  have he : 2 * 6 * 10 * 18 * 20^5 * total p q r s z v w x i j k l m ≤
      3 * 7 * 11 * 19 * 21^5 * value p q r s z v w x i j k l m := by
    unfold total value initial sumInitial
    convert hm using 1 <;> ring
  norm_num at he
  omega

private lemma lowerSuffix {n a e scale : ℕ} (ha : 0 < a) (he : 1 ≤ e)
    (bound : n*a^e*scale < 10^21) : n*(a*scale) < 10^21 := by
  rw [← Nat.mul_assoc]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (grows ha he))) bound

set_option maxHeartbeats 700000 in
private lemma terminal {p q r s z v w x i j k l m : ℕ}
    (pp : p.Prime) (pq : q.Prime)
    (hp : 21 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s) (hz : s+2 ≤ z)
    (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (bound : value p q r s z v w x i j k l m < 10^21)
    (hab : 2 * value p q r s z v w x i j k l m < total p q r s z v w x i j k l m)
    (boundX : initial v w x * 21^5 < 10^21) (hsum : i+j+k+l+m ≤ 10)
    (need : Needed (initial v w x * p^i * q^j) (sumInitial v w x * sigmaPE p i * sigmaPE q j)) :
    finish q (initial v w x * p^i * q^j) (sumInitial v w x * sigmaPE p i * sigmaPE q j) = true := by
  unfold value at bound hab
  unfold total at hab
  have hq' : q ≤ q^j := grows pq.pos hj
  have hr' : r ≤ r^k := grows (by omega) hk
  have hs' : s ≤ s^l := grows (by omega) hl
  have hz' : z ≤ z^m := grows (by omega) hm
  have boundP : initial v w x * p^i * p^4 < 10^21 := by
    rw [show p^4 = p*p*p*p by ring, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)) (by omega)) (by omega)) bound
  have boundQ : initial v w x * p^i * q^j * q^3 < 10^21 := by
    rw [show q^3 = q*q*q by ring, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)) (by omega)) bound
  unfold initial at boundX
  have boundW := lowerSuffix (show 0 < 19 by decide) hx boundX
  have boundV := lowerSuffix (show 0 < 11 by decide) hw boundW
  have np := neededDown need
  have nx := neededDown np
  unfold initial sumInitial at nx
  have nw := neededDown nx
  have nv := neededDown nw
  have cv := initialCheck
  unfold stageV at cv
  have cw := addPrimeOK (by decide) hv boundV nv cv
  unfold stageW at cw
  have cx := addPrimeOK (by decide) hw boundW nw cw
  unfold stageX at cx
  have cp := addPrimeOK (by decide) hx boundX nx cx
  unfold stageP at cp
  have cq : stageQ p (initial v w x * p^i) (sumInitial v w x * sigmaPE p i) = true := by
    refine growOK (last := 19) pp hp hp hi (by omega) boundP np ?_ cp
    intro a ha ha'
    exact tighten ha ha' (tighten ha (by omega) (tighten ha (by omega)
      (tighten ha (by omega) (estimateT ha (by omega) hab))))
  unfold stageQ at cq
  refine growOK pq hq (by omega) hj (by omega) boundQ need ?_ cq
  intro a ha ha'
  exact tighten ha ha' (tighten ha (by omega)
    (tighten ha (by omega) (estimateT ha (by omega) hab)))

private lemma divStart {p q r s z v w x i j k l m : ℕ}
    (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) :
    39501 ∣ value p q r s z v w x i j k l m := by
  have h : 3^3 * 7^1 * 11^1 * 19^1 ∣ initial v w x :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (pow_dvd_pow _ (by decide : 3 ≤ 8)) (pow_dvd_pow _ hv))
        (pow_dvd_pow _ hw)) (pow_dvd_pow _ hx)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _) _) _

set_option maxHeartbeats 1000000 in
theorem notWeird {p q r s z v w x i j k l m : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime) (pz : z.Prime)
    (hp : 21 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s) (hz : s+2 ≤ z)
    (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (bound : value p q r s z v w x i j k l m < 10^21)
    (weird : (value p q r s z v w x i j k l m).Weird)
    (proper : ∀ d ∈ (value p q r s z v w x i j k l m).properDivisors, d.Deficient) :
    False := by
  have pu : Nat.Prime 3 := by decide
  have pv : Nat.Prime 7 := by decide
  have pw : Nat.Prime 11 := by decide
  have px : Nat.Prime 19 := by decide
  have hnv : ¬ 7 ∣ 3^8 := ndvd_pow pv pu (by decide)
  have hnw : ¬ 11 ∣ 3^8 * 7^v :=
    ndvd_mul2 pw (ndvd_pow pw pu (by decide)) (ndvd_pow pw pv (by decide))
  have hnx : ¬ 19 ∣ 3^8 * 7^v * 11^w :=
    ndvd_mul2 px (ndvd_mul2 px (ndvd_pow px pu (by decide))
      (ndvd_pow px pv (by decide))) (ndvd_pow px pw (by decide))
  have hinit {b : ℕ} (pb : b.Prime) (hb : 21 ≤ b) : ¬ b ∣ initial v w x :=
    ndvd_mul2 pb (ndvd_mul2 pb (ndvd_mul2 pb (ndvd_pow pb pu (by omega))
      (ndvd_pow pb pv (by omega))) (ndvd_pow pb pw (by omega))) (ndvd_pow pb px (by omega))
  have hnp := hinit pp hp
  have hnn {b : ℕ} (pb : b.Prime) (hb : p+2 ≤ b) : ¬ b ∣ initial v w x * p^i :=
    ndvd_mul2 pb (hinit pb (by omega)) (ndvd_pow pb pp (by omega))
  have hnq := hnn pq hq
  have hnn' {b : ℕ} (pb : b.Prime) (hb : q+2 ≤ b) : ¬ b ∣ initial v w x * p^i * q^j :=
    ndvd_mul2 pb (hnn pb (by omega)) (ndvd_pow pb pq (by omega))
  have hnr := hnn' pr hr
  have hns : ¬ s ∣ initial v w x * p^i * q^j * r^k :=
    ndvd_mul2 ps (hnn' ps (by omega)) (ndvd_pow ps pr (by omega))
  have hnz : ¬ z ∣ initial v w x * p^i * q^j * r^k * s^l :=
    ndvd_mul2 pz (ndvd_mul2 pz (hnn' pz (by omega)) (ndvd_pow pz pr (by omega)))
      (ndvd_pow pz ps (by omega))
  let A := initial v w x * p^i * q^j
  let S := sumInitial v w x * sigmaPE p i * sigmaPE q j
  let T := r^k*s^l*z^m
  let W := sigmaPE r k * sigmaPE s l * sigmaPE z m
  let n := value p q r s z v w x i j k l m
  let t := total p q r s z v w x i j k l m
  have sigA : ∑ d ∈ A.divisors, d = S := by
    unfold A S
    rw [sig_mul_pow pq hnq, sig_mul_pow pp hnp]
    unfold initial sumInitial
    rw [sig_mul_pow px hnx, sig_mul_pow pw hnw, sig_mul_pow pv hnv,
      sum_divisors_prime_pow_eq_sigmaPE pu]
  have hsig : ∑ d ∈ n.divisors, d = t := by
    change ∑ d ∈ (A*r^k*s^l*z^m).divisors, d = S*sigmaPE r k*sigmaPE s l*sigmaPE z m
    rw [sig_mul_pow pz hnz, sig_mul_pow ps hns, sig_mul_pow pr hnr, sigA]
  have hpo := pp.pos
  have hqo := pq.pos
  have hro := pr.pos
  have hso := ps.pos
  have hzo := pz.pos
  have hA : 0 < A := by unfold A initial; positivity
  have hn : 0 < n := by unfold n value initial; positivity
  have hn' : n = A*T := by unfold n value A T; ring
  have ht' : t = S*W := by unfold t total S W; ring
  have hab : 2*n < t := by
    have ha : n < ∑ d ∈ n.properDivisors, d := weird.1
    rw [← hsig, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert
      Nat.self_notMem_properDivisors]
    omega
  have hlt : A < n := by
    have hr' := grows hro hk
    have h1 : 2 ≤ T := by
      unfold T
      exact le_trans (le_trans (by omega : 2 ≤ r^k)
        (Nat.le_mul_of_pos_right _ (by positivity : 0 < s^l))) (Nat.le_mul_of_pos_right _ (by positivity))
    rw [hn']
    have h2 := Nat.mul_le_mul_left A h1
    omega
  have ha : S < 2*A := by
    rw [← sigA]
    have hdiv : A ∣ n := by rw [hn']; exact dvd_mul_right _ _
    exact lowDef hA hdiv hlt proper
  obtain ⟨boundX,hsum,cx,cp,cq,cr,cs,cz⟩ := sizes hp hq hr hs hz hv hw hx hi hj hk hl hm bound
  have hpay : Paid n (t-2*n) := by
    by_cases hgap : t - 2*n < 27
    · apply tiny (divStart hv hw hx) hn hgap
      intro hg
      have hd : 2*A*T+(t-2*n) = S*W := by
        rw [Nat.mul_assoc, ← hn', ← ht']
        omega
      have hmod : Nat.gcd (2*A) S ∣ t-2*n := by
        have dvd : Nat.gcd (2*A) S ∣ 2*A*T + (t-2*n) := by
          rw [hd]
          exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) T)).mp dvd
      have test := terminal pp pq hp hq hr hs hz hv hw hx hi hj hk hl hm bound hab
        boundX hsum ⟨ha, t-2*n, hg, hmod⟩
      unfold finish at test
      have hbar := List.all_eq_true.mp test (t-2*n) hg
      have hT : A*T < 10^21 := by rw [← hn']; exact bound
      exact barred_sound hbar hA hT hd (tailOK pr ps pz (by omega) hs hz hk hl hm)
    · have h0 := coreFull hv hw
      have h1 := extend (by positivity) px hnx cx h0 x
      have h2 := extend (by unfold initial; positivity) pp hnp cp h1 i
      have h3 := extend (by unfold initial; positivity) pq hnq cq h2 j
      have h4 := extend hA pr hnr cr h3 k
      have h5 := extend (by unfold initial; positivity) ps hns cs h4 l
      exact extend (by unfold initial; positivity) pz hnz cz h5 m (t-2*n) (by omega)
        (excess hp hq hr hs hz v w x i j k l m)
  obtain ⟨D,hD,he⟩ := hpay
  exact weird.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) hD (by rw [hsig]; exact he))

end OddWeird7x11x19

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1.H2
  intro closes xs ys hm _
  obtain ⟨hx, hy, hlen⟩ := hm
  rcases xs with _ | ⟨⟨c,u⟩, _ | ⟨⟨d,v⟩, _ | ⟨⟨e,w⟩, _ | ⟨⟨g,x⟩, _ | ⟨t,ts⟩⟩⟩⟩⟩ <;>
    simp at hx
  obtain ⟨⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hw⟩, ⟨-, rfl, hx'⟩⟩ := hx
  have eq : u = 8 := by omega
  subst u
  rcases ys with _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨⟨z,m⟩, _ |
    ⟨t,ts⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hp, -, pp, -, hi, ⟨hq, -, pq, -, hj, ⟨hr, -, pr, -, hk, ⟨hs, -, ps, -, hl,
    ⟨hz, -, pz, -, hm, -⟩⟩⟩⟩⟩ := hy
  suffices h : ∀ N : ℕ, N = OddWeird7x11x19.value p q r s z v w x i j k l m →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [OddWeird7x11x19.value, OddWeird7x11x19.initial,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil]; ring)
  rintro N rfl hN hweird hproper
  exact OddWeird7x11x19.notWeird pp pq pr ps pz hp hq hr hs hz
    hv hw hx' hi hj hk hl hm hN hweird hproper
