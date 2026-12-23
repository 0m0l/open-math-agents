import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-
# Odd weird numbers with prefix 3² · 5 · 29² · 41^u · 43^v · 47^w

Credit: @sturdy4days. Formalization of one case of Wenjie Fang's Theorem 1.1
(https://arxiv.org/abs/2207.12906). Any abundant n with this prime pattern
and four further prime factors, counted without multiplicity, below 10^21
is pseudoperfect. We do not need the condition on deficient proper divisors.

The size bound makes one of u,v,w equal to 1, forcing the excess σ(n)-2n
to be 6 modulo 12. Up to 127 the required residue class has explicit subset
sums. Starting at 128 the sums cover a full interval, which extends to
larger prime powers by writing the target in the new prime base.

The bitset and disjoint-union argument adapts the author's 353 case,
https://lefttosolve.com/r/96288, including divisor-sum facts and the
complement construction adapted there from @tic-top's 311 case.
-/

namespace OddWeird29x41

private def mask : List ℕ → ℕ
  | [] => 1
  | d :: l => mask l ||| (mask l <<< d)

private def ordered (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d :: l => Nat.blt d b && (A % d == 0) && ordered A d l

/-- Test a central interval in the exact subset-sum bitset of the small divisors. -/
private def central (l : List ℕ) (s : ℕ) : Bool :=
  let ones := 2 ^ (s - 255) - 1
  ((mask l >>> 128) &&& ones) == ones

private def spans : List ℕ → ℕ → Bool
  | [], _ => false
  | d :: l, s =>
    if d ≤ 400 then central (d :: l) s
    else Nat.ble (d + 255) (s - d) && spans l (s - d)

private def put (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if Nat.ble y x then x :: y :: ys else y :: put x ys

private def core (u : ℕ) := 37845 * 41^u

private def candidate (u : ℕ) : List ℕ :=
  let ds := [1,3,5,9,15,45,29,87,145,261,435,1305,841,2523,4205,7569,12615,37845]
  let all := (List.range (u+1)).flatMap fun i => ds.map fun d => d * 41^i
  (all.filter (fun x => Nat.blt x (core u))).foldr put []

private def checkCore (u : ℕ) : Bool :=
  let a := core u
  let l := candidate u
  ordered a a l && Nat.ble (a + 256) (2*l.sum) && spans l l.sum

private def Reach (l : List ℕ) (t : ℕ) : Prop :=
  ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = t

private def Paid (a t : ℕ) : Prop :=
  ∃ s ⊆ a.properDivisors, ∑ d ∈ s, d = t

private def Full (a : ℕ) : Prop := ∀ t, 128 ≤ t → 2 * t ≤ a → Paid a t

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
    (hl : 128 ≤ t) (hu : t + 128 ≤ l.sum) : Reach l t := by
  unfold central at h
  rw [beq_iff_eq] at h
  have hb := congrArg (fun x : ℕ => x.testBit (t - 128)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show t - 128 < l.sum - 255 by omega, decide_true, Bool.and_true,
    show 128 + (t - 128) = t by omega] at hb
  exact ofMask hn t hb

/-- A new divisor joins the two intervals obtained by skipping it or taking it. -/
private lemma ofSpans {l : List ℕ} (hn : l.Nodup) (h : spans l l.sum = true)
    (t : ℕ) (hl : 128 ≤ t) (hu : t + 128 ≤ l.sum) : Reach l t := by
  induction l generalizing t with
  | nil => simp at hu
  | cons x xs ih =>
    rw [spans] at h
    split at h
    · exact ofCentral hn h hl hu
    · rw [Bool.and_eq_true, Nat.ble_eq, List.sum_cons, Nat.add_sub_cancel_left] at h
      rw [List.sum_cons] at hu
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
      by_cases hz : t + 128 ≤ xs.sum
      · exact skip (ih hxs h.2 t hl hz)
      · exact addHead hx (ih hxs h.2 (t-x) (by omega) (by omega)) (by omega)

private lemma ofCheckCore {u : ℕ} (h : checkCore u = true) (ha : 0 < core u) :
    Full (core u) := by
  simp only [checkCore, Bool.and_eq_true, Nat.ble_eq] at h
  intro t hl hu
  exact pay h.1.1 (dvd_refl _) ha (ofSpans (ofOrdered h.1.1).1 h.2 t hl (by omega))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private lemma coreFull {u : ℕ} (hu : 1 ≤ u) (h : u ≤ 4) : Full (core u) := by
  have hpos : 0 < core u := by unfold core; positivity
  apply ofCheckCore _ hpos
  rcases (show u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 by omega) with h | h | h | h <;>
    rw [h] <;> decide +kernel

private def small : List ℕ := [3*41,87,45,41,29,15,9,5,3,1]

set_option maxRecDepth 10000 in
private lemma tiny {n t : ℕ} (hd : core 1 ∣ n) (hn : 0 < n)
    (h : t < 128) (hr : t % 12 = 6) : Paid n t := by
  have h1 : ordered (core 1) (core 1) small = true := by decide +kernel
  have h2 : ∀ j : Fin 11, (mask small).testBit (12 * j.val + 6) = true := by decide +kernel
  have h3 : (mask small).testBit (12 * (t/12) + 6) = true := h2 ⟨t/12, by omega⟩
  rw [show 12 * (t/12) + 6 = t by omega] at h3
  exact pay h1 hd hn (ofMask (ofOrdered h1).1 t h3)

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

/-- To pay t, write t = x + q*y with x paid by A. For a small quotient,
put the entire amount in x. This avoids any need to fill the small holes twice. -/
private lemma extend {a q : ℕ} (ha : 0 < a) (hp : q.Prime) (hna : ¬ q ∣ a)
    (cap : 256 * (q+1) ≤ a) (base : Full a) (j : ℕ) : Full (a * q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro t hl ht
    have hq := hp.pos
    have hB : 0 < a * q^j := by positivity
    have he : a * q^(j+1) = q * (a * q^j) := by ring
    rw [he] at ht ⊢
    obtain ⟨x,y,hxy,hx,hx',hy⟩ : ∃ x y : ℕ, t = x + q*y ∧ 128 ≤ x ∧
        2*x ≤ a ∧ (y = 0 ∨ 128 ≤ y) := by
      by_cases h : t < 128 * (q+1)
      · exact ⟨t,0,by simp,hl,by omega,Or.inl rfl⟩
      · have hdm := Nat.div_add_mod (t-128) q
        have hm := Nat.mod_lt (t-128) hq
        refine ⟨128 + (t-128)%q, (t-128)/q, by omega, by omega, by omega, Or.inr ?_⟩
        exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have hyl : 2*y ≤ a * q^j := by
      apply Nat.le_of_mul_le_mul_left _ hq
      rw [show q * (2*y) = 2 * (q*y) by ring]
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

private def value (p q r s u v w l i j k : ℕ) : ℕ :=
  37845 * 41^u * 43^v * 47^w * p^l * q^i * r^j * s^k

private def total (p q r s u v w l i j k : ℕ) : ℕ :=
  67938 * sigmaPE 41 u * sigmaPE 43 v * sigmaPE 47 w *
    sigmaPE p l * sigmaPE q i * sigmaPE r j * sigmaPE s k

private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a^b := by
  simpa using Nat.pow_le_pow_right ha h

/-- Size bounds for the initial interval and each extension. -/
private lemma sizes {p q r s u v w l i j k : ℕ}
    (hp : 49 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (hl : 1 ≤ l) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value p q r s u v w l i j k < 10^21) :
    u ≤ 4 ∧ (u = 1 ∨ v = 1 ∨ w = 1) ∧
    256 * (43+1) ≤ 37845 * 41^u ∧ 256 * (47+1) ≤ 37845 * 41^u * 43^v ∧
    256 * (p+1) ≤ 37845 * 41^u * 43^v * 47^w ∧
    256 * (q+1) ≤ 37845 * 41^u * 43^v * 47^w * p^l ∧
    256 * (r+1) ≤ 37845 * 41^u * 43^v * 47^w * p^l * q^i ∧
    256 * (s+1) ≤ 37845 * 41^u * 43^v * 47^w * p^l * q^i * r^j := by
  unfold value at bound
  have hp' : p ≤ p^l := grows (by omega) hl
  have hq' : q ≤ q^i := grows (by omega) hi
  have hr' : r ≤ r^j := grows (by omega) hj
  have hs' : s ≤ s^k := grows (by omega) hk
  have hd : 37845 * 41 ≤ 37845 * 41^u := Nat.mul_le_mul_left _ (grows (by decide) hu)
  have he : 37845 * 41 * 43 ≤ 37845 * 41^u * 43^v :=
    Nat.mul_le_mul hd (grows (by decide) hv)
  have ha : 2000000000 ≤ 37845 * 41^u * 43^v * 47^w := calc
    _ ≤ 37845 * 41 * 43 * 47 := by decide
    _ ≤ _ := Nat.mul_le_mul he (grows (by decide) hw)
  have hb : 2000000000 * 49 ≤ 37845 * 41^u * 43^v * 47^w * p^l :=
    Nat.mul_le_mul ha (by omega)
  have hc : 2000000000 * 49 * 49 ≤ 37845 * 41^u * 43^v * 47^w * p^l * q^i :=
    Nat.mul_le_mul hb (by omega)
  have hf : 2000000000 * 49 * 49 * 49 ≤ 37845 * 41^u * 43^v * 47^w * p^l * q^i * r^j :=
    Nat.mul_le_mul hc (by omega)
  have cap : 37845 * 41^u * 43^v * 47^w * 49 * 49 * 49 * 49 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)) (by omega)) (by omega)) bound
  refine ⟨?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    have h1 : 37845 * 41^5 * 43 * 47 ≤ 37845 * 41^u * 43^v * 47^w :=
      Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))
        (grows (by decide) hv)) (grows (by decide) hw)
    omega
  · by_contra! h
    have h1 : 37845 * 41^2 * 43^2 * 47^2 ≤ 37845 * 41^u * 43^v * 47^w :=
      Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.pow_le_pow_right (by decide) (by omega))) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  · by_contra! h
    have h1 : 2000000000 * 10000 * 10000 * 10000 * 10000 ≤
        37845 * 41^u * 43^v * 47^w * p^l * q^i * r^j * s^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        ha (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 2000000000 * 49 * 10000 * 10000 * 10000 ≤
        37845 * 41^u * 43^v * 47^w * p^l * q^i * r^j * s^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 2000000000 * 49 * 49 * 100000 * 100000 ≤
        37845 * 41^u * 43^v * 47^w * p^l * q^i * r^j * s^k :=
      Nat.mul_le_mul (Nat.mul_le_mul hc (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 2000000000 * 49 * 49 * 49 * 10000000 ≤
        37845 * 41^u * 43^v * 47^w * p^l * q^i * r^j * s^k := Nat.mul_le_mul hf (by omega)
    omega

private lemma sigma_bound {p : ℕ} (h : 37 ≤ p) (e : ℕ) :
    36 * sigmaPE p e ≤ 37*p^e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    have h' : 36 * sigmaPE p e ≤ p^(e+1) :=
      ih.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ h)
    rw [sigmaPE, Nat.mul_add]
    omega

private lemma excess {p q r s : ℕ} (hp : 49 ≤ p) (hq : p+2 ≤ q)
    (hr : q+2 ≤ r) (hs : r+2 ≤ s) (u v w l i j k : ℕ) :
    2 * (total p q r s u v w l i j k - 2 * value p q r s u v w l i j k) ≤
      value p q r s u v w l i j k := by
  have hx := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (37845 * 67938)
        (sigma_bound (p := 41) (by decide) u))
        (sigma_bound (p := 43) (by decide) v)) (sigma_bound (p := 47) (by decide) w))
    (sigma_bound (p := p) (by omega) l)) (sigma_bound (p := q) (by omega) i))
    (sigma_bound (p := r) (by omega) j)) (sigma_bound (p := s) (by omega) k)
  have he : 37845 * 36^7 * total p q r s u v w l i j k ≤
      67938 * 37^7 * value p q r s u v w l i j k := by
    unfold total value
    convert hx using 1 <;> ring
  norm_num at he
  omega

private lemma sig37845 : ∑ d ∈ (37845 : ℕ).divisors, d = 67938 := by
  rw [show (37845 : ℕ) = 45 * 29^2 by decide, sig_mul_pow (by decide : Nat.Prime 29) (by decide),
    show ∑ d ∈ (45 : ℕ).divisors, d = 78 by decide]
  decide

private lemma bigPrime {p : ℕ} (pp : p.Prime) (hp : 49 ≤ p) : ¬ p ∣ 37845 := by
  rw [show (37845 : ℕ) = 45 * 29^2 by decide]
  exact ndvd_mul2 pp (fun h => by have := Nat.le_of_dvd (by decide : 0 < 45) h; omega)
    (ndvd_pow pp (by decide) (by omega))

/-- Having exponent one in the initial triple contributes the missing factor of two. -/
private lemma totalDiv {p q r s u v w l i j k : ℕ} (h : u = 1 ∨ v = 1 ∨ w = 1) :
    12 ∣ total p q r s u v w l i j k := by
  have hd : 12 ∣ 67938 * sigmaPE 41 u * sigmaPE 43 v * sigmaPE 47 w := by
    rcases h with rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
    · rw [mul_right_comm 67938]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
    · rw [mul_right_comm (67938 * sigmaPE 41 u), mul_right_comm 67938]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _) _

private lemma divStart {p q r s u v w l i j k : ℕ} (hu : 1 ≤ u) :
    core 1 ∣ value p q r s u v w l i j k := by
  have hd : core 1 ∣ 37845 * 41^u := Nat.mul_dvd_mul_left 37845 (pow_dvd_pow 41 hu)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _) _) _) _

theorem notWeird {p q r s u v w l i j k : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (op : Odd p) (oq : Odd q) (orr : Odd r) (os : Odd s)
    (hp : 49 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (hl : 1 ≤ l) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value p q r s u v w l i j k < 10^21)
    (weird : (value p q r s u v w l i j k).Weird) : False := by
  have pb : Nat.Prime 41 := by decide
  have pv : Nat.Prime 43 := by decide
  have pw : Nat.Prime 47 := by decide
  have hnv : ¬ 43 ∣ 37845 * 41^u :=
    ndvd_mul2 pv (by decide) (ndvd_pow pv pb (by decide))
  have hnw : ¬ 47 ∣ 37845 * 41^u * 43^v :=
    ndvd_mul2 pw (ndvd_mul2 pw (by decide) (ndvd_pow pw pb (by decide)))
      (ndvd_pow pw pv (by decide))
  have hbase {a : ℕ} (pa : a.Prime) (ha : 49 ≤ a) : ¬ a ∣ 37845 * 41^u * 43^v * 47^w :=
    ndvd_mul2 pa (ndvd_mul2 pa (ndvd_mul2 pa (bigPrime pa ha)
      (ndvd_pow pa pb (by omega))) (ndvd_pow pa pv (by omega))) (ndvd_pow pa pw (by omega))
  have hnp := hbase pp hp
  have hnq : ¬ q ∣ 37845 * 41^u * 43^v * 47^w * p^l :=
    ndvd_mul2 pq (hbase pq (by omega)) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ 37845 * 41^u * 43^v * 47^w * p^l * q^i :=
    ndvd_mul2 pr (ndvd_mul2 pr (hbase pr (by omega))
      (ndvd_pow pr pp (by omega))) (ndvd_pow pr pq (by omega))
  have hns : ¬ s ∣ 37845 * 41^u * 43^v * 47^w * p^l * q^i * r^j :=
    ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (hbase ps (by omega))
      (ndvd_pow ps pp (by omega))) (ndvd_pow ps pq (by omega))) (ndvd_pow ps pr (by omega))
  let n := value p q r s u v w l i j k
  let z := total p q r s u v w l i j k
  have hsig : ∑ d ∈ n.divisors, d = z := by
    unfold n z value total
    rw [sig_mul_pow ps hns, sig_mul_pow pr hnr, sig_mul_pow pq hnq, sig_mul_pow pp hnp,
      sig_mul_pow pw hnw, sig_mul_pow pv hnv, sig_mul_pow pb (by decide), sig37845]
  have hpo := pp.pos
  have hqo := pq.pos
  have hro := pr.pos
  have hso := ps.pos
  have hn : 0 < n := by unfold n value; positivity
  have hab : 2*n < z := by
    have ha : n < ∑ d ∈ n.properDivisors, d := weird.1
    rw [← hsig, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert
      Nat.self_notMem_properDivisors]
    omega
  obtain ⟨umax, h1, cv, cw, cp, cq, cr, cs⟩ := sizes hp hq hr hs hu hv hw hl hi hj hk bound
  have hpay : Paid n (z-2*n) := by
    by_cases hgap : z - 2*n < 128
    · have hd : core 1 ∣ n := divStart hu
      have hd3 : 3 ∣ n := dvd_trans (by decide) hd
      have hs12 : 12 ∣ z := totalDiv h1
      have hodd : Odd n := by
        unfold n value
        exact (((((((show Odd (37845 : ℕ) by decide).mul (show Odd (41 : ℕ) by decide).pow).mul
          (show Odd (43 : ℕ) by decide).pow).mul (show Odd (47 : ℕ) by decide).pow).mul
          op.pow).mul oq.pow).mul orr.pow).mul os.pow
      rw [Nat.odd_iff] at hodd
      exact tiny hd hn hgap (by omega)
    · have ha := coreFull hu umax
      have hb := extend (by positivity) pv hnv cv ha v
      have hc := extend (by positivity) pw hnw cw hb w
      have he := extend (by positivity) pp hnp cp hc l
      have hf := extend (by positivity) pq hnq cq he i
      have hg := extend (by positivity) pr hnr cr hf j
      exact extend (by positivity) ps hns cs hg k (z-2*n) (by omega)
        (excess hp hq hr hs u v w l i j k)
  obtain ⟨t, ht, he⟩ := hpay
  exact weird.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) ht (by rw [hsig]; exact he))

end OddWeird29x41

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3
  intro closes xs ys hm _
  obtain ⟨hx, hy, hlen⟩ := hm
  rcases xs with _ | ⟨⟨a,b⟩, _ | ⟨⟨c,d⟩, _ | ⟨⟨e,f⟩, _ | ⟨⟨g,u⟩, _ |
    ⟨⟨x,v⟩, _ | ⟨⟨y,w⟩, _ | ⟨z,zs⟩⟩⟩⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, -, hb⟩, ⟨-, rfl, -, hd⟩, ⟨-, rfl, -, hf⟩, ⟨-, rfl, hu⟩,
    ⟨-, rfl, hv⟩, ⟨-, rfl, hw⟩⟩ := hx
  subst b d f
  rcases ys with _ | ⟨⟨p,l⟩, _ | ⟨⟨q,i⟩, _ | ⟨⟨r,j⟩, _ | ⟨⟨s,k⟩, _ | ⟨z,zs⟩⟩⟩⟩⟩ <;>
    simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hp, -, pp, op, hl, ⟨hq, -, pq, oq, hi, ⟨hr, -, pr, orr, hj, ⟨hs, -, ps, os, hk, -⟩⟩⟩⟩ := hy
  suffices h : ∀ N : ℕ, N = OddWeird29x41.value p q r s u v w l i j k →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [OddWeird29x41.value, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hweird _
  exact OddWeird29x41.notWeird pp pq pr ps op oq orr os hp hq hr hs hu hv hw hl hi hj hk hN hweird
