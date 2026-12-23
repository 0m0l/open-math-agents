import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-
# Odd weird numbers with five primes from 25 after 3ᵘ · 11ᵛ · 13ʷ

Credit to @sturdy4days. This proves H1 of @AndrewRegnier’s reduction
#257833, a case of Wenjie Fang’s Theorem 1.1
(https://arxiv.org/abs/2207.12906).

Use the supplied case with u ≥ 3 and next primes 29 and 31. Write
f, s, p, q, r for the five ordered primes after 13. The divisor sum
ratio excludes u = 2. Thus s ≥ 37, p ≥ 41 and q ≥ 43. The same
estimate rules out the smallest initial product 3³ · 11 · 13 and
forces f < 46, s < 53, p < 61, q < 81 and r < 1000.

The subset sums of the proper divisors of 3³ · 11 · 13 contain an
interval starting at 108. Residue representatives permit repeated
factors. Since 3ᵘ · 11ᵛ · 13ʷ is at least 11583, we can then extend
the interval through all five remaining prime powers. For the 14
smaller gaps, check the possible prefixes by size, deficiency, a
gcd condition and the remaining divisor sum ratio. Two congruences
settle the last prime, according as its exponent is one or larger.

The interval and last-prime tests adapt @sturdy4days’ earlier work
under receipts 96766 and 96903, building on @tic-top’s 311 case.
-/

namespace OddWeird11x13From25

private def mask : List ℕ → ℕ
  | [] => 1
  | d :: l => mask l ||| (mask l <<< d)

private def ordered (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d :: l => Nat.blt d b && (A % d == 0) && ordered A d l

/-- Test a central interval in the exact subset-sum bitset of the small divisors. -/
private def central (l : List ℕ) (s : ℕ) : Bool :=
  let ones := 2 ^ (s - 215) - 1
  ((mask l >>> 108) &&& ones) == ones

private def Reach (l : List ℕ) (t : ℕ) : Prop :=
  ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = t

private def Paid (a t : ℕ) : Prop :=
  ∃ s ⊆ a.properDivisors, ∑ d ∈ s, d = t

private def Full (a : ℕ) : Prop := ∀ t, 108 ≤ t → 10 * t ≤ 7 * a → Paid a t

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
    (hl : 108 ≤ t) (hu : t + 108 ≤ l.sum) : Reach l t := by
  unfold central at h
  rw [beq_iff_eq] at h
  have hb := congrArg (fun x : ℕ => x.testBit (t - 108)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show t - 108 < l.sum - 215 by omega, decide_true, Bool.and_true,
    show 108 + (t - 108) = t by omega] at hb
  exact ofMask hn t hb

private def seed : List ℕ :=
  [1287,429,351,297,143,117,99,39,33,27,13,11,9,3,1]

private lemma seedFull : Full 3861 := by
  have ho : ordered 3861 3861 seed = true := by decide +kernel
  have hc : central seed seed.sum = true := by decide +kernel
  have hs : seed.sum = 2859 := by decide +kernel
  intro t hl ht
  exact pay ho (dvd_refl _) (by decide) (ofCentral (ofOrdered ho).1 hc hl (by omega))

private def small : List ℕ := [99,39,33,27,13,11,9,3,1]

private def gaps : List ℕ := [2,5,6,7,8,18,19,29,32,35,68,101,104,107]

private lemma tiny {n t : ℕ} (hd : 3861 ∣ n) (hn : 0 < n)
    (h : t < 108) (ht : t ∉ gaps) : Paid n t := by
  have h1 : ordered 3861 3861 small = true := by decide +kernel
  have h2 : ∀ j : Fin 108, j.val ∉ gaps →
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
    (hqA : ¬ q ∣ A) (hd : A ∣ 3861) (hr : Representatives A q)
    (hb : 0 < B) (h0 : 3861 ∣ B) (base : Full B) (j : ℕ) : Full (B * q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro t hl ht
    have hq' := hq.pos
    have hB : 0 < B * q^j := by positivity
    have hsub : 3861 ∣ B * q^j := dvd_mul_of_dvd_left h0 _
    have hL := Nat.le_of_dvd hB hsub
    rw [show B * q^(j+1) = q * (B * q^j) by ring] at ht ⊢
    by_cases h : 10*t ≤ 7 * (B*q^j)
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
    have hyl : 108 ≤ y := by
      by_contra! hlo
      have h1 := Nat.mul_le_mul hs (show y ≤ 107 by omega)
      omega
    have hyh : 10*y ≤ 7 * (B * q^j) := by
      apply Nat.le_of_mul_le_mul_left _ hq'
      rw [show q * (10*y) = 10 * (q*y) by ring,
          show q * (7 * (B * q^j)) = 7 * (q * (B * q^j)) by ring]
      omega
    obtain ⟨v,hv,he'⟩ := ih y hyl hyh
    obtain ⟨s,hs,eq⟩ := combine ha hq hqA (dvd_trans hd hsub) hB
      (hu.trans Nat.properDivisors_subset_divisors) hv
    exact ⟨s, hs, by rw [eq,he,he',← hxy]⟩

private lemma coreFull {u v w : ℕ} (hu : 3 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) :
    Full (3^u * 11^v * 13^w) := by
  have r3 : Representatives 143 3 :=
    reps [13,11,1] (by decide) (by decide +kernel) (by decide +kernel)
  have r11 : Representatives 351 11 :=
    reps [39,27,13,9,3,1] (by decide) (by decide +kernel) (by decide +kernel)
  have r13 : Representatives 297 13 :=
    reps [33,27,11,9,3,1] (by decide) (by decide +kernel) (by decide +kernel)
  have h3 := repeatPrime (by decide) (by decide) (by decide) (by decide) (by decide)
    r3 (by decide) (dvd_refl _) seedFull (u-3)
  have h11 := repeatPrime (by decide) (by decide) (by decide) (by decide) (by decide)
    r11 (by positivity) (dvd_mul_right _ _) h3 (v-1)
  have h13 := repeatPrime (by decide) (by decide) (by decide) (by decide) (by decide)
    r13 (by positivity) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) h11 (w-1)
  rw [show 3^u * 11^v * 13^w = 3861 * 3^(u-3) * 11^(v-1) * 13^(w-1) by
    conv_lhs =>
      rw [← Nat.sub_add_cancel hu, ← Nat.sub_add_cancel hv, ← Nat.sub_add_cancel hw]
    simp only [pow_add]
    ring]
  exact h13

/-- To pay t, write t = x + q*y with x paid by A. For a small quotient,
put the entire amount in x. This avoids any need to fill the small holes twice. -/
private lemma extend {a q : ℕ} (ha : 0 < a) (hp : q.Prime) (hna : ¬ q ∣ a)
    (cap : 155 * (q+1) ≤ a) (base : Full a) (j : ℕ) : Full (a * q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro t hl ht
    have hq := hp.pos
    have hB : 0 < a * q^j := by positivity
    have he : a * q^(j+1) = q * (a * q^j) := by ring
    rw [he] at ht ⊢
    obtain ⟨x,y,hxy,hx,hx',hy⟩ : ∃ x y : ℕ, t = x + q*y ∧ 108 ≤ x ∧
        10*x ≤ 7*a ∧ (y = 0 ∨ 108 ≤ y) := by
      by_cases h : t < 108 * (q+1)
      · exact ⟨t,0,by simp,hl,by omega,Or.inl rfl⟩
      · have hdm := Nat.div_add_mod (t-108) q
        have hm := Nat.mod_lt (t-108) hq
        refine ⟨108 + (t-108)%q, (t-108)/q, by omega, by omega, by omega, Or.inr ?_⟩
        exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have hyl : 10*y ≤ 7*(a * q^j) := by
      apply Nat.le_of_mul_le_mul_left _ hq
      rw [show q * (10*y) = 10 * (q*y) by ring,
          show q * (7 * (a * q^j)) = 7 * (q * (a * q^j)) by ring]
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

/-- Stop once a monotone size or abundance bound rules out every remaining choice. -/
private def walk (cut test : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | p :: l => cut p || (test p && walk cut test l)

private def finish (r n w : ℕ) : Bool :=
  let h := 2*n-w
  Nat.ble w (h*(r+1)) ||
    (!(gaps.contains (w%h)) && (Nat.ble (10^21) (n*43^2) || !(gaps.contains ((w*(2+w/h))%((1+w/h)^2)))))

private def indices : List ℕ := [1,2,3,4,5,6,7]

private def cutAt (n w m x : ℕ) : Bool :=
  Nat.ble (10^21) (n*x^(m+2)) ||
    (Nat.blt 1 x && Nat.ble (w*x^(m+2)) (2*n*(x-1)^(m+2)))

private def enter (next : ℕ → ℕ → ℕ → Bool) (x n w : ℕ) : Bool :=
  Nat.ble (2*n) w || !(gaps.any fun t => t % Nat.gcd (2*n) w == 0) || next x n w

private def grow (m : ℕ) (primes : List ℕ) (next : ℕ → ℕ → ℕ → Bool)
    (last n w : ℕ) : Bool :=
  walk (cutAt n w m) (fun x => Nat.ble (x+1) (last+2) ||
    walk (fun e => Nat.ble (10^21) (n*x^e*x^(m+1)))
      (fun e => enter next x (n*x^e) (w*sigmaPE x e)) indices) primes

private def powers : List ℕ := [1,2,3,4,5,6,7,8,9,10]

private def addPrime (p scale : ℕ) (next : ℕ → ℕ → ℕ → Bool) (_last n w : ℕ) : Bool :=
  Nat.ble (10^21) (n*p^11*scale) &&
    walk (fun e => Nat.ble (10^21) (n*p^e*scale))
      (fun e => enter next p (n*p^e) (w*sigmaPE p e)) powers

private def choicesF : List ℕ := [29,31,37,41,43]
private def choicesS : List ℕ := [37,41,43,47]
private def choicesP : List ℕ := [41,43,47,53,59]
private def choicesQ : List ℕ := [43,47,53,59,61,67,71,73,79]

private def stageQ := grow 0 choicesQ finish
private def stageP := grow 1 choicesP stageQ
private def stageS := grow 2 choicesS stageP
private def stageF := grow 3 choicesF stageS
private def stageW := addPrime 13 (29^5) stageF
private def stageV := addPrime 11 (13*29^5) stageW
private def start (u : ℕ) := enter stageV 3 (3^u) (sigmaPE 3 u)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private lemma check3 : ∀ a : Fin 1, start (a.val+3) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private lemma check4 : ∀ a : Fin 1, start (a.val+4) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private lemma check5 : ∀ a : Fin 1, start (a.val+5) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private lemma check6 : ∀ a : Fin 1, start (a.val+6) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private lemma check7 : ∀ a : Fin 2, start (a.val+7) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private lemma check9 : ∀ a : Fin 2, start (a.val+9) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private lemma check11 : ∀ a : Fin 4, start (a.val+11) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private lemma check15 : ∀ a : Fin 10, start (a.val+15) = true := by decide +kernel

private lemma initialCheck {u : ℕ} (hu : 3 ≤ u) (up : u ≤ 24) :
    start u = true := by
  by_cases h3 : u < 4
  · have g := check3 ⟨u-3,by omega⟩
    simpa only [Nat.sub_add_cancel (show 3 ≤ u by omega)] using g
  by_cases h4 : u < 5
  · have g := check4 ⟨u-4,by omega⟩
    simpa only [Nat.sub_add_cancel (show 4 ≤ u by omega)] using g
  by_cases h5 : u < 6
  · have g := check5 ⟨u-5,by omega⟩
    simpa only [Nat.sub_add_cancel (show 5 ≤ u by omega)] using g
  by_cases h6 : u < 7
  · have g := check6 ⟨u-6,by omega⟩
    simpa only [Nat.sub_add_cancel (show 6 ≤ u by omega)] using g
  by_cases h7 : u < 9
  · have g := check7 ⟨u-7,by omega⟩
    simpa only [Nat.sub_add_cancel (show 7 ≤ u by omega)] using g
  by_cases h9 : u < 11
  · have g := check9 ⟨u-9,by omega⟩
    simpa only [Nat.sub_add_cancel (show 9 ≤ u by omega)] using g
  by_cases h11 : u < 15
  · have g := check11 ⟨u-11,by omega⟩
    simpa only [Nat.sub_add_cancel (show 11 ≤ u by omega)] using g
  have g := check15 ⟨u-15,by omega⟩
  simpa only [Nat.sub_add_cancel (show 15 ≤ u by omega)] using g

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

private lemma growOK {m last n w p e : ℕ} {l : List ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (pp : p.Prime) (hp : last+2 ≤ p) (mem : p ∈ l) (ord : l.Pairwise (· ≤ ·))
    (he : 1 ≤ e) (he' : e ≤ 7)
    (bound : n*p^e*p^(m+1) < 10^21)
    (need : Needed (n*p^e) (w*sigmaPE p e))
    (ab : ∀ x, 1 < x → x ≤ p → 2*n*(x-1)^(m+2) < w*x^(m+2))
    (h : grow m l next last n w = true) :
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
  have top := walkOK ord mem allow h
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

private lemma sigmaPE_pos (s e : ℕ) : 1 ≤ sigmaPE s e := by
  induction e with
  | zero => exact le_refl _
  | succ e ih => rw [sigmaPE]; omega

private lemma twoDigits (s e : ℕ) :
    sigmaPE s (e+2) = 1+s+s^2*sigmaPE s e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    rw [sigmaPE, ih, sigmaPE]
    ring

/-- An excess below the coefficient w forces the last prime into a single
division interval, provided its exponent is at least two. -/
private lemma lastSquare {a w s e t h : ℕ} (hs : 29 ≤ s)
    (hw : 107 < w) (hh : h+w = 2*a) (ht : t ≤ 107)
    (he : w*sigmaPE s (e+2) = 2*(a*s^(e+2))+t)
    (upper : h*s < 2*a) :
    (w*(2+w/h)) % ((1+w/h)^2) = t := by
  have lo : w < h*s := by
    by_contra! hle
    have low : 1 + s^(e+1) + s^(e+2) ≤ sigmaPE s (e+2) := by
      rw [sigmaPE, sigmaPE]
      exact Nat.add_le_add_right (Nat.add_le_add_right (sigmaPE_pos s e) _) _
    have bad : w+2*(a*s^(e+2)) ≤ w*sigmaPE s (e+2) := calc
      _ = w + (h+w)*s^(e+2) := by rw [hh]; ring
      _ = w + h*s*s^(e+1) + w*s^(e+2) := by ring
      _ ≤ w + w*s^(e+1) + w*s^(e+2) :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _) _
      _ = w*(1+s^(e+1)+s^(e+2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left w low
    omega
  have div : w / h = s-1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm, Nat.mul_sub, Nat.mul_one]; omega
    · rw [show s-1+1=s by omega, Nat.mul_comm]; exact lo
  have eq : w*(1+s) + s^2*(w*sigmaPE s e) = t + s^2*(2*a*s^e) := by
    rw [twoDigits] at he
    calc
      _ = w*(1+s+s^2*sigmaPE s e) := by ring
      _ = _ := by rw [he]; ring
  have congr := congrArg (fun z => z % (s^2)) eq
  have high : t < s^2 := lt_of_lt_of_le (by omega : t < 29^2)
    (Nat.pow_le_pow_left hs 2)
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt high] at congr
  rw [div, show 2+(s-1)=1+s by omega, show 1+(s-1)=s by omega]
  exact congr

private lemma lastStage {a w r s l : ℕ}
    (hs : r+2 ≤ s) (hl : 1 ≤ l)
    (cap : 155*(s+1) ≤ a) (hs43 : 43 ≤ s) (size : a*s^l < 10^21) (hw : w < 2*a) (hab : 2*(a*s^l) < w*sigmaPE s l)
    (test : Needed a w → finish r a w = true) :
    ∀ d ∈ gaps, w*sigmaPE s l - 2*(a*s^l) ≠ d := by
  intro d hd bad
  have hsmall : d ≤ 107 := by
    simp only [gaps, List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  have he : w*sigmaPE s l = 2*(a*s^l)+d := by omega
  let h := 2*a-w
  have hh : h+w = 2*a := by unfold h; omega
  have hi := estimateT (x := s) (by omega) (le_refl s) hab
  rw [pow_one, pow_one, Nat.mul_sub, Nat.mul_one] at hi
  have upper : h*s < 2*a := by unfold h; rw [Nat.sub_mul]; omega
  have hs' : h*(r+1) < w := by
    have ht := Nat.mul_le_mul_left h (show r+1+1 ≤ s by omega)
    rw [Nat.mul_add, Nat.mul_one] at ht
    omega
  have hnd : Nat.gcd (2*a) w ∣ d := by
    rw [← bad]
    apply Nat.dvd_sub
    · exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    · rw [← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have info := test ⟨hw,d,hd,hnd⟩
  simp only [finish, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at info
  obtain ⟨one,many⟩ := info.resolve_left (not_le_of_gt hs')
  have hw' : 107 < w := by
    have hx := estimateT (x := 2) (by decide) (by omega) hab
    norm_num at hx
    omega
  rcases l with _ | _ | e
  · omega
  · have e1 : w = h*s+d := by
      simp [sigmaPE, Nat.mul_add] at he
      rw [show 2*(a*s) = 2*a*s by ring] at he
      unfold h
      rw [Nat.sub_mul]
      omega
    have high : d < h := by
      by_contra! hx
      have h1 := Nat.mul_le_mul_right s (hx.trans (show d ≤ 107 by omega))
      omega
    have one' : w%h ≠ d := by
      intro eq
      rw [eq, List.contains_iff_mem.mpr hd] at one
      contradiction
    apply one'
    nth_rw 1 [e1]
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt high]
  · have b : a*43^2 < 10^21 := by
      refine lt_of_le_of_lt (Nat.mul_le_mul_left a ?_) size
      exact (Nat.pow_le_pow_left hs43 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have many := many.resolve_left (not_le_of_gt b)
    have many' : (w*(2+w/h))%((1+w/h)^2) ≠ d := by
      intro eq
      rw [eq, List.contains_iff_mem.mpr hd] at many
      contradiction
    exact many' (lastSquare (a := a) (h := h) (s := s) (by omega) hw' hh (by omega) he upper)

private lemma lowDef {n a : ℕ} (ha : 0 < a) (hd : a ∣ n) (hlt : a < n)
    (proper : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∑ d ∈ a.divisors, d < 2*a := by
  have h : ∑ d ∈ a.properDivisors, d < a :=
    proper a (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)
  rw [← Nat.insert_self_properDivisors ha.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private def leading (f s p q u v w z i j k : ℕ) :=
  3^u*11^v*13^w*f^z*s^i*p^j*q^k

private def prefixSum (f s p q u v w z i j k : ℕ) :=
  sigmaPE 3 u*sigmaPE 11 v*sigmaPE 13 w*sigmaPE f z*sigmaPE s i*sigmaPE p j*sigmaPE q k

private def value (f s p q r u v w z i j k l : ℕ) :=
  leading f s p q u v w z i j k * r^l

private def total (f s p q r u v w z i j k l : ℕ) :=
  prefixSum f s p q u v w z i j k * sigmaPE r l

private lemma ratio {f s p q r u v w z i j k l a b c d e g F S P Q R : ℕ}
    (h3 : a * sigmaPE 3 u ≤ b * 3^u)
    (h11 : c * sigmaPE 11 v ≤ d * 11^v)
    (h13 : e * sigmaPE 13 w ≤ g * 13^w)
    (hF : F+1 ≤ f) (hS : S+1 ≤ s) (hP : P+1 ≤ p) (hQ : Q+1 ≤ q) (hR : R+1 ≤ r) :
    a*c*e*F*S*P*Q*R * total f s p q r u v w z i j k l ≤
      b*d*g*(F+1)*(S+1)*(P+1)*(Q+1)*(R+1) * value f s p q r u v w z i j k l := by
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3 h11) h13)
      (sigma_bound hF z)) (sigma_bound hS i)) (sigma_bound hP j)) (sigma_bound hQ k))
      (sigma_bound hR l)
  unfold total value leading prefixSum
  convert hm using 1 <;> ring

set_option maxHeartbeats 1000000 in
private lemma bounds {f s p q r u v w z i j k l : ℕ}
    (pf : f.Prime) (ps : s.Prime) (pp : p.Prime) (pq : q.Prime)
    (hf : 29 ≤ f) (hs : f+2 ≤ s) (hp : s+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (keep : u = 2 ∨ 37 ≤ s)
    (hab : 2 * value f s p q r u v w z i j k l < total f s p q r u v w z i j k l) :
    3 ≤ u ∧ 37 ≤ s ∧ 11583 ≤ 3^u*11^v*13^w ∧
    f ∈ choicesF ∧ s ∈ choicesS ∧ p ∈ choicesP ∧ q ∈ choicesQ ∧
    f < 46 ∧ s < 53 ∧ p < 61 ∧ q < 81 ∧ r < 1000 ∧
    10 * (total f s p q r u v w z i j k l - 2 * value f s p q r u v w z i j k l) ≤
      7 * value f s p q r u v w z i j k l := by
  have r3 := sigma_bound (p := 3) (b := 2) (by decide) u
  have r11 := sigma_bound (p := 11) (b := 10) (by decide) v
  have r13 := sigma_bound (p := 13) (b := 12) (by decide) w
  have p37 : 37 ≤ p := by
    by_contra! h
    exact (by decide +kernel : ∀ a : Fin 37, 33 ≤ a.val → ¬ a.val.Prime)
      ⟨p,h⟩ (show 33 ≤ p by omega) pp
  have hu3 : 3 ≤ u := by
    by_contra! hu'
    have e3 : 9 * sigmaPE 3 u ≤ 13 * 3^u := by rw [show u = 2 by omega]; decide
    have h := ratio (z := z) (i := i) (j := j) (k := k) (l := l)
      (F := 28) (S := 30) (P := 36) (Q := 38) (R := 40) e3 r11 r13
      (by omega : 28+1 ≤ f) (by omega : 30+1 ≤ s) (by omega : 36+1 ≤ p)
      (by omega : 38+1 ≤ q) (by omega : 40+1 ≤ r)
    norm_num at h
    omega
  have s37 : 37 ≤ s := by omega
  have p41 : 41 ≤ p := by
    by_contra! h
    exact (by decide +kernel : ∀ a : Fin 41, 39 ≤ a.val → ¬ a.val.Prime)
      ⟨p,h⟩ (show 39 ≤ p by omega) pp
  have grown : 4 ≤ u ∨ 2 ≤ v ∨ 2 ≤ w := by
    by_contra! he
    have e3 : 27 * sigmaPE 3 u ≤ 40 * 3^u := by rw [show u = 3 by omega]; decide
    have e11 : 11 * sigmaPE 11 v ≤ 12 * 11^v := by rw [show v = 1 by omega]; decide
    have e13 : 13 * sigmaPE 13 w ≤ 14 * 13^w := by rw [show w = 1 by omega]; decide
    have h := ratio (z := z) (i := i) (j := j) (k := k) (l := l)
      (F := 28) (S := 36) (P := 40) (Q := 42) (R := 44) e3 e11 e13
      (by omega : 28+1 ≤ f) (by omega : 36+1 ≤ s) (by omega : 40+1 ≤ p)
      (by omega : 42+1 ≤ q) (by omega : 44+1 ≤ r)
    norm_num at h
    omega
  have core : 11583 ≤ 3^u*11^v*13^w := by
    have mono {a b c : ℕ} (ha : a ≤ u) (hb : b ≤ v) (hc : c ≤ w) :
        3^a*11^b*13^c ≤ 3^u*11^v*13^w :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha)
        (Nat.pow_le_pow_right (by decide) hb)) (Nat.pow_le_pow_right (by decide) hc)
    rcases grown with a | b | c
    · exact mono a hv hw
    · exact (by decide : 11583 ≤ 3^3*11^2*13^1).trans (mono hu3 b hw)
    · exact (by decide : 11583 ≤ 3^3*11^1*13^2).trans (mono hu3 hv c)
  have fup : f < 46 := by
    by_contra! hh
    have h := ratio (z := z) (i := i) (j := j) (k := k) (l := l)
      (F := 45) (S := 45) (P := 45) (Q := 45) (R := 45) r3 r11 r13
      (by omega : 45+1 ≤ f) (by omega : 45+1 ≤ s) (by omega : 45+1 ≤ p)
      (by omega : 45+1 ≤ q) (by omega : 45+1 ≤ r)
    norm_num at h
    omega
  have sup : s < 53 := by
    by_contra! hh
    have h := ratio (z := z) (i := i) (j := j) (k := k) (l := l)
      (F := 28) (S := 52) (P := 52) (Q := 52) (R := 52) r3 r11 r13
      (by omega : 28+1 ≤ f) (by omega : 52+1 ≤ s) (by omega : 52+1 ≤ p)
      (by omega : 52+1 ≤ q) (by omega : 52+1 ≤ r)
    norm_num at h
    omega
  have pup : p < 61 := by
    by_contra! hh
    have h := ratio (z := z) (i := i) (j := j) (k := k) (l := l)
      (F := 28) (S := 36) (P := 60) (Q := 60) (R := 60) r3 r11 r13
      (by omega : 28+1 ≤ f) (by omega : 36+1 ≤ s) (by omega : 60+1 ≤ p)
      (by omega : 60+1 ≤ q) (by omega : 60+1 ≤ r)
    norm_num at h
    omega
  have qup : q < 81 := by
    by_contra! hh
    have h := ratio (z := z) (i := i) (j := j) (k := k) (l := l)
      (F := 28) (S := 36) (P := 40) (Q := 80) (R := 80) r3 r11 r13
      (by omega : 28+1 ≤ f) (by omega : 36+1 ≤ s) (by omega : 40+1 ≤ p)
      (by omega : 80+1 ≤ q) (by omega : 80+1 ≤ r)
    norm_num at h
    omega
  have rup : r < 1000 := by
    by_contra! hh
    have h := ratio (z := z) (i := i) (j := j) (k := k) (l := l)
      (F := 28) (S := 36) (P := 40) (Q := 42) (R := 999) r3 r11 r13
      (by omega : 28+1 ≤ f) (by omega : 36+1 ≤ s) (by omega : 40+1 ≤ p)
      (by omega : 42+1 ≤ q) (by omega : 999+1 ≤ r)
    norm_num at h
    omega
  refine ⟨hu3,s37,core,?_,?_,?_,?_,fup,sup,pup,qup,rup,?_⟩
  · exact (by decide +kernel : ∀ a : Fin 46, 29 ≤ a.val → a.val.Prime →
        a.val ∈ choicesF) ⟨f,fup⟩ hf pf
  · exact (by decide +kernel : ∀ a : Fin 53, 37 ≤ a.val → a.val.Prime →
        a.val ∈ choicesS) ⟨s,sup⟩ s37 ps
  · exact (by decide +kernel : ∀ a : Fin 61, 41 ≤ a.val → a.val.Prime →
        a.val ∈ choicesP) ⟨p,pup⟩ p41 pp
  · exact (by decide +kernel : ∀ a : Fin 81, 43 ≤ a.val → a.val.Prime →
        a.val ∈ choicesQ) ⟨q,qup⟩ (show 43 ≤ q by omega) pq
  ·
    have h := ratio (z := z) (i := i) (j := j) (k := k) (l := l)
      (F := 28) (S := 36) (P := 40) (Q := 42) (R := 44) r3 r11 r13
      (by omega : 28+1 ≤ f) (by omega : 36+1 ≤ s) (by omega : 40+1 ≤ p)
      (by omega : 42+1 ≤ q) (by omega : 44+1 ≤ r)
    norm_num at h
    omega

private lemma sizes {f s p q r u v w z i j k l : ℕ}
    (hf : 29 ≤ f) (hs : f+2 ≤ s) (hp : s+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value f s p q r u v w z i j k l < 10^21) :
    u ≤ 24 ∧ z ≤ 7 ∧ i ≤ 7 ∧ j ≤ 7 ∧ k ≤ 7 := by
  have low {a b c d e g h m : ℕ} (ha : a ≤ u) (hb : b ≤ v) (hc : c ≤ w)
      (hd : d ≤ z) (he : e ≤ i) (hg : g ≤ j) (hh : h ≤ k) (hm : m ≤ l) :
      3^a*11^b*13^c*29^d*29^e*29^g*29^h*29^m < 10^21 := by
    have sq {n t x : ℕ} (hn : 29 ≤ n) (ht : t ≤ x) : 29^t ≤ n^x :=
      (Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right (by omega) ht)
    unfold value leading at bound
    refine lt_of_le_of_lt ?_ bound
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha)
        (Nat.pow_le_pow_right (by decide) hb)) (Nat.pow_le_pow_right (by decide) hc))
      (sq hf hd)) (sq (by omega) he)) (sq (by omega) hg)) (sq (by omega) hh)) (sq (by omega) hm)
  refine ⟨?_,?_,?_,?_,?_⟩
  · by_contra! h
    exact (not_le_of_gt (low h hv hw hz hi hj hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hw h hi hj hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hw hz h hj hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hw hz hi h hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hw hz hi hj h hl)) (by decide)

private lemma shrink {a t p e m : ℕ} (ht : t ≤ p) (he : 1 ≤ e) (hp : 0 < p)
    (bound : a*p^e*p^m < 10^21) : a*t^(m+1) < 10^21 := by
  rw [pow_succ', ← Nat.mul_assoc]
  exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ (ht.trans (grows hp he)))
    (Nat.pow_le_pow_left ht _)) bound

set_option maxHeartbeats 700000 in
private lemma terminal {f s p q r u v w z i j k l : ℕ}
    (pf : f.Prime) (ps : s.Prime) (pp : p.Prime) (pq : q.Prime)
    (hf : 29 ≤ f) (hs : f+2 ≤ s) (hp : s+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (mf : f ∈ choicesF) (ms : s ∈ choicesS) (mp : p ∈ choicesP) (mq : q ∈ choicesQ)
    (hu : 3 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value f s p q r u v w z i j k l < 10^21)
    (hab : 2 * value f s p q r u v w z i j k l < total f s p q r u v w z i j k l)
    (need : Needed (leading f s p q u v w z i j k) (prefixSum f s p q u v w z i j k)) :
    finish q (leading f s p q u v w z i j k) (prefixSum f s p q u v w z i j k) = true := by
  obtain ⟨umax,zmax,imax,jmax,kmax⟩ := sizes hf hs hp hq hr hu hv hw hz hi hj hk hl bound
  unfold value leading at bound hab
  unfold total prefixSum at hab
  have bq : 3^u*11^v*13^w*f^z*s^i*p^j*q^k*q^1 < 10^21 := by
    rw [pow_one]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _
      ((show q ≤ r by omega).trans (grows (by omega) hl))) bound
  have bp := shrink (show p ≤ q by omega) hk pq.pos bq
  have bs := shrink (show s ≤ p by omega) hj pp.pos bp
  have bf := shrink (show f ≤ s by omega) hi ps.pos bs
  have bw := shrink hf hz pf.pos bf
  have bv : 3^u*11^v*(13*29^5) < 10^21 := by
    rw [← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (grows (by decide : 0 < 13) hw))) bw
  unfold leading prefixSum at need
  have np := neededDown need
  have ns := neededDown np
  have nf := neededDown ns
  have nw := neededDown nf
  have nv := neededDown nw
  have nu := neededDown nv
  have h0 := initialCheck hu umax
  unfold start at h0
  have cv := enterOK nu h0
  unfold stageV at cv
  have cw := addPrimeOK (by decide) hv bv nv cv
  unfold stageW at cw
  have cf := addPrimeOK (by decide) hw bw nw cw
  unfold stageF at cf
  have cs : stageS f (3^u*11^v*13^w*f^z)
      (sigmaPE 3 u*sigmaPE 11 v*sigmaPE 13 w*sigmaPE f z) = true := by
    refine growOK pf (by omega) mf (by decide) hz zmax bf nf ?_ cf
    intro b hb hbf
    exact tighten hb hbf (tighten hb (by omega) (tighten hb (by omega)
      (tighten hb (by omega) (estimateT hb (by omega) hab))))
  unfold stageS at cs
  have cp : stageP s (3^u*11^v*13^w*f^z*s^i)
      (sigmaPE 3 u*sigmaPE 11 v*sigmaPE 13 w*sigmaPE f z*sigmaPE s i) = true := by
    refine growOK ps hs ms (by decide) hi imax bs ns ?_ cs
    intro b hb hbs
    exact tighten hb hbs (tighten hb (by omega)
      (tighten hb (by omega) (estimateT hb (by omega) hab)))
  unfold stageP at cp
  have cq : stageQ p (3^u*11^v*13^w*f^z*s^i*p^j)
      (sigmaPE 3 u*sigmaPE 11 v*sigmaPE 13 w*sigmaPE f z*sigmaPE s i*sigmaPE p j) = true := by
    refine growOK pp hp mp (by decide) hj jmax bp np ?_ cp
    intro b hb hbp
    exact tighten hb hbp (tighten hb (by omega) (estimateT hb (by omega) hab))
  unfold stageQ at cq
  refine growOK pq hq mq (by decide) hk kmax bq need ?_ cq
  intro b hb hbq
  exact tighten hb hbq (estimateT hb (by omega) hab)

set_option maxHeartbeats 1000000 in
theorem notWeird {f s p q r u v w z i j k l : ℕ}
    (pf : f.Prime) (ps : s.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hf : 29 ≤ f) (hs : f+2 ≤ s) (hp : s+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (keep : u = 2 ∨ 37 ≤ s)
    (bound : value f s p q r u v w z i j k l < 10^21)
    (weird : (value f s p q r u v w z i j k l).Weird)
    (proper : ∀ d ∈ (value f s p q r u v w z i j k l).properDivisors, d.Deficient) :
    False := by
  have pu : Nat.Prime 3 := by decide
  have pv : Nat.Prime 11 := by decide
  have pw : Nat.Prime 13 := by decide
  have hnv : ¬ 11 ∣ 3^u := ndvd_pow pv pu (by decide)
  have hnw : ¬ 13 ∣ 3^u * 11^v :=
    ndvd_mul2 pw (ndvd_pow pw pu (by decide)) (ndvd_pow pw pv (by decide))
  have base {b : ℕ} (pb : b.Prime) (hb : 29 ≤ b) : ¬ b ∣ 3^u*11^v*13^w :=
    ndvd_mul2 pb (ndvd_mul2 pb (ndvd_pow pb pu (by omega)) (ndvd_pow pb pv (by omega)))
      (ndvd_pow pb pw (by omega))
  have hnz := base pf hf
  have nextF {b : ℕ} (pb : b.Prime) (hb : f+2 ≤ b) : ¬ b ∣ 3^u*11^v*13^w*f^z :=
    ndvd_mul2 pb (base pb (by omega)) (ndvd_pow pb pf (by omega))
  have hni := nextF ps hs
  have nextS {b : ℕ} (pb : b.Prime) (hb : s+2 ≤ b) : ¬ b ∣ 3^u*11^v*13^w*f^z*s^i :=
    ndvd_mul2 pb (nextF pb (by omega)) (ndvd_pow pb ps (by omega))
  have hnj := nextS pp hp
  have nextP {b : ℕ} (pb : b.Prime) (hb : p+2 ≤ b) : ¬ b ∣ 3^u*11^v*13^w*f^z*s^i*p^j :=
    ndvd_mul2 pb (nextS pb (by omega)) (ndvd_pow pb pp (by omega))
  have hnk := nextP pq hq
  let A := leading f s p q u v w z i j k
  let W := prefixSum f s p q u v w z i j k
  let n := value f s p q r u v w z i j k l
  let t := total f s p q r u v w z i j k l
  have hnl : ¬ r ∣ A := ndvd_mul2 pr (nextP pr (by omega)) (ndvd_pow pr pq (by omega))
  have sigA : ∑ d ∈ A.divisors, d = W := by
    unfold A W leading prefixSum
    rw [sig_mul_pow pq hnk, sig_mul_pow pp hnj, sig_mul_pow ps hni, sig_mul_pow pf hnz,
      sig_mul_pow pw hnw, sig_mul_pow pv hnv, sum_divisors_prime_pow_eq_sigmaPE pu]
  have hsig : ∑ d ∈ n.divisors, d = t := by
    change ∑ d ∈ (A*r^l).divisors, d = W*sigmaPE r l
    rw [sig_mul_pow pr hnl, sigA]
  have hf0 := pf.pos
  have hs0 := ps.pos
  have hp0 := pp.pos
  have hq0 := pq.pos
  have hr0 := pr.pos
  have hA : 0 < A := by unfold A leading; positivity
  have hn : 0 < n := by change 0 < A*r^l; positivity
  have hab : 2*n < t := by
    have h : n < ∑ d ∈ n.properDivisors, d := weird.1
    rw [← hsig, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert
      Nat.self_notMem_properDivisors]
    omega
  have hlt : A < n := by
    have hr' := grows hr0 hl
    have h1 := Nat.mul_le_mul_left A (show 2 ≤ r^l by omega)
    change A < A*r^l
    omega
  have ha : W < 2*A := by
    rw [← sigA]
    exact lowDef hA (dvd_mul_right _ _) hlt proper
  obtain ⟨hu3,s37,core,mf,ms,mp,mq,fup,sup,pup,qup,rup,hmax⟩ :=
    bounds pf ps pp pq hf hs hp hq hr hu hv hw keep hab
  have c1 : 155000 ≤ 3^u*11^v*13^w*f^z :=
    (show 155000 ≤ 11583*29 by decide).trans
      (Nat.mul_le_mul core (hf.trans (grows hf0 hz)))
  have c2 := c1.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < s^i))
  have c3 := c2.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < p^j))
  have c4 : 155000 ≤ A := c3.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < q^k))
  have cap : 155*(r+1) ≤ A := by omega
  have hpay : Paid n (t-2*n) := by
    by_cases hgap : t - 2*n < 108
    · have hdiv : 3861 ∣ 3^u*11^v*13^w :=
        Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow _ hu3) (pow_dvd_pow _ hv)) (pow_dvd_pow _ hw)
      have hd : 3861 ∣ n :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv _) _) _) _) _
      apply tiny hd hn hgap
      intro hg
      have checked := terminal pf ps pp pq hf hs hp hq hr mf ms mp mq hu3 hv hw
        hz hi hj hk hl bound hab
      exact lastStage hr hl cap (by omega) bound ha hab checked (t-2*n) hg rfl
    · have h0 := coreFull hu3 hv hw
      have h1 := extend (by positivity) pf hnz (by omega) h0 z
      have h2 := extend (by positivity) ps hni (by omega) h1 i
      have h3 := extend (by positivity) pp hnj (by omega) h2 j
      have h4 := extend (by positivity) pq hnk (by omega) h3 k
      exact extend hA pr hnl cap h4 l (t-2*n) (by omega) hmax
  obtain ⟨D,hD,he⟩ := hpay
  exact weird.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) hD (by rw [hsig]; exact he))

end OddWeird11x13From25

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1
  intro closes sibling xs ys hm hvalid
  obtain ⟨hx,hy,hlen⟩ := hm
  rcases xs with _ | ⟨⟨c,u⟩, _ | ⟨⟨d,v⟩, _ | ⟨⟨e,w⟩, _ | ⟨t,ts⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hw⟩⟩ := hx
  rcases ys with _ | ⟨⟨f,z⟩, _ | ⟨⟨s,i⟩, _ | ⟨⟨p,j⟩, _ | ⟨⟨q,k⟩, _ |
    ⟨⟨r,l⟩, _ | ⟨t,ts⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  have htail := hy
  obtain ⟨hlo, -, pf, -, hz, ⟨hs, -, ps, -, hi, ⟨hp, -, pp, -, hj,
    ⟨hq, -, pq, -, hk, ⟨hr, -, pr, -, hl, -⟩⟩⟩⟩⟩ := hy
  have hf : 29 ≤ f := by
    by_contra! h
    exact (by decide +kernel : ∀ a : Fin 29, 25 ≤ a.val → ¬ a.val.Prime) ⟨f,h⟩ hlo pf
  by_cases h31 : 3 ≤ u ∧ f = 29 ∧ s = 31
  · obtain ⟨hu3,rfl,rfl⟩ := h31
    refine sibling [(3,u),(11,v),(13,w),(29,z),(31,i)] [(p,j),(q,k),(r,l)]
      ⟨?_, htail.2.2.2.2.2.2.2.2.2.2, rfl⟩ hvalid
    simp [hu3,hv,hw,show 1 ≤ z from hz,show 1 ≤ i from hi]
    decide
  have keep : u = 2 ∨ 37 ≤ s := by
    by_cases h : 37 ≤ s
    · exact Or.inr h
    have eq : ∀ a : Fin 37, 31 ≤ a.val → a.val.Prime → a.val = 31 := by decide +kernel
    have e := eq ⟨s,by omega⟩ (show 31 ≤ s by omega) ps
    change s = 31 at e
    omega
  suffices h : ∀ N : ℕ, N = OddWeird11x13From25.value f s p q r u v w z i j k l →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [OddWeird11x13From25.value,OddWeird11x13From25.leading,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil]; ring)
  rintro N rfl hN hweird hproper
  exact OddWeird11x13From25.notWeird pf ps pp pq pr hf hs hp hq hr hu hv hw
    hz hi hj hk hl keep hN hweird hproper
