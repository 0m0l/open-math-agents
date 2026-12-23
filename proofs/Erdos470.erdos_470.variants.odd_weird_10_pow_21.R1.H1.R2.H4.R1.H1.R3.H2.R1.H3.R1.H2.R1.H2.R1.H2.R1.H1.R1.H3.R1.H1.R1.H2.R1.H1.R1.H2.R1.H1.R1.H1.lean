import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-
# Odd weird numbers with initial factors 3² · 5 · 29^u · g^v for g = 31 or 37

Credit: @sturdy4days. One implication in the formalization of Wenjie
Fang's Theorem 1.1 (https://arxiv.org/abs/2207.12906).

After using the hypotheses for the specified subcases, we treat six
remaining prime powers with bases at least 33. The size bound implies
u+v ≤ 6 and at least one of the six exponents equals one. Thus the
excess σ(n)-2n is 6 modulo 12. We cover all these small sums below
128. Larger gaps lie in an interval of attainable sums, extending from
45 · 29^u · g^v through each prime power. The first extension uses
abundance to bound the new prime, and the rest use the size bound.

The bitset and disjoint-union argument adapts the author's 353 case,
https://lefttosolve.com/r/96288, including divisor-sum facts and the
complement construction adapted there from @tic-top's 311 case.
-/

namespace OddWeird29First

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

private def core (g u v : ℕ) := 45 * 29^u * g^v

private def candidate (g u v : ℕ) : List ℕ :=
  let ds := (List.range (u+1)).flatMap fun i =>
    (List.range (v+1)).flatMap fun j => [1,3,5,9,15,45].map fun d => d * 29^i * g^j
  (ds.filter (fun x => Nat.blt x (core g u v))).foldr put []

private def checkCore (g u v : ℕ) : Bool :=
  let a := core g u v
  let l := candidate g u v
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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private lemma cores : ∀ i j : Fin 5, i.val+j.val ≤ 4 →
    checkCore 31 (i.val+1) (j.val+1) = true ∧ checkCore 37 (i.val+1) (j.val+1) = true := by
  decide +kernel

private lemma coreFull {g u v : ℕ} (hg : g = 31 ∨ g = 37) (hu : 1 ≤ u)
    (hv : 1 ≤ v) (hs : u+v ≤ 6) : Full (core g u v) := by
  have hpos : 0 < core g u v := by
    have hg' : 0 < g := by omega
    unfold core
    positivity
  have h : checkCore g u v = true := by
    have ht := cores ⟨u-1, by omega⟩ ⟨v-1, by omega⟩ (by simp; omega)
    simp only [Nat.sub_add_cancel hu, Nat.sub_add_cancel hv] at ht
    rcases hg with rfl | rfl
    · exact ht.1
    · exact ht.2
  simp only [checkCore, Bool.and_eq_true, Nat.ble_eq] at h
  intro t hl hh
  exact pay h.1.1 (dvd_refl _) hpos (ofSpans (ofOrdered h.1.1).1 h.2 t hl (by omega))

private def small (g : ℕ) : List ℕ := [3*g,87,45,g,29,15,9,5,3,1]

set_option maxRecDepth 10000 in
private lemma tiny {g n t : ℕ} (hg : g = 31 ∨ g = 37) (hd : core g 1 1 ∣ n) (hn : 0 < n)
    (h : t < 128) (hr : t % 12 = 6) : Paid n t := by
  have h1 : ordered (core g 1 1) (core g 1 1) (small g) = true := by
    rcases hg with rfl | rfl <;> decide +kernel
  have h2 : ∀ j : Fin 11, (mask (small g)).testBit (12 * j.val + 6) = true := by
    rcases hg with rfl | rfl <;> decide +kernel
  have h3 : (mask (small g)).testBit (12 * (t/12) + 6) = true := h2 ⟨t/12, by omega⟩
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

private def value (g p q r s t z u v w x y l i j : ℕ) : ℕ :=
  45 * 29^u * g^v * p^w * q^x * r^y * s^l * t^i * z^j

private def total (g p q r s t z u v w x y l i j : ℕ) : ℕ :=
  78 * sigmaPE 29 u * sigmaPE g v * sigmaPE p w * sigmaPE q x *
    sigmaPE r y * sigmaPE s l * sigmaPE t i * sigmaPE z j

private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a^b := by
  simpa using Nat.pow_le_pow_right ha h

set_option maxHeartbeats 600000 in
private lemma sizes {g p q r s t z u v w x y l i j : ℕ} (hg : 31 ≤ g)
    (hp : 33 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s) (ht : s+2 ≤ t) (hz : t+2 ≤ z)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hl : 1 ≤ l) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (bound : value g p q r s t z u v w x y l i j < 10^21) :
    u+v ≤ 6 ∧ (w = 1 ∨ x = 1 ∨ y = 1 ∨ l = 1 ∨ i = 1 ∨ j = 1) ∧
    (p < 155 → 256 * (p+1) ≤ 45 * 29^u * g^v) ∧
    256 * (q+1) ≤ 45 * 29^u * g^v * p^w ∧
    256 * (r+1) ≤ 45 * 29^u * g^v * p^w * q^x ∧
    256 * (s+1) ≤ 45 * 29^u * g^v * p^w * q^x * r^y ∧
    256 * (t+1) ≤ 45 * 29^u * g^v * p^w * q^x * r^y * s^l ∧
    256 * (z+1) ≤ 45 * 29^u * g^v * p^w * q^x * r^y * s^l * t^i := by
  unfold value at bound
  have hp' : p ≤ p^w := grows (by omega) hw
  have hq' : q ≤ q^x := grows (by omega) hx
  have hr' : r ≤ r^y := grows (by omega) hy
  have hs' : s ≤ s^l := grows (by omega) hl
  have ht' : t ≤ t^i := grows (by omega) hi
  have hz' : z ≤ z^j := grows (by omega) hj
  have hA : 40000 ≤ 45 * 29^u * g^v := calc
    _ ≤ 45 * 29 * g := by omega
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left 45 (grows (by decide) hu)) (grows (by omega) hv)
  have hB : 40000 * 33 ≤ 45 * 29^u * g^v * p^w := Nat.mul_le_mul hA (by omega)
  have hC : 40000 * 33 * 33 ≤ 45 * 29^u * g^v * p^w * q^x := Nat.mul_le_mul hB (by omega)
  have hD : 40000 * 33 * 33 * 33 ≤ 45 * 29^u * g^v * p^w * q^x * r^y :=
    Nat.mul_le_mul hC (by omega)
  have hE : 40000 * 33 * 33 * 33 * 33 ≤ 45 * 29^u * g^v * p^w * q^x * r^y * s^l :=
    Nat.mul_le_mul hD (by omega)
  have hF : 40000 * 33 * 33 * 33 * 33 * 33 ≤ 45 * 29^u * g^v * p^w * q^x * r^y * s^l * t^i :=
    Nat.mul_le_mul hE (by omega)
  refine ⟨?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    have h1 : 29^7 ≤ 29^u * g^v := calc
      _ ≤ 29^(u+v) := Nat.pow_le_pow_right (by decide) h
      _ = 29^u * 29^v := pow_add _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have he : 45 * 29^7 * 33 * 33 * 33 * 33 * 33 * 33 ≤
        45 * 29^u * g^v * p^w * q^x * r^y * s^l * t^i * z^j := by
      rw [mul_assoc 45 (29^u) (g^v)]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (by omega)) (by omega)) (by omega))
        (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have sq {a b : ℕ} (ha : 33 ≤ a) (hb : 2 ≤ b) : 33^2 ≤ a^b :=
      (Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right (by omega) hb)
    have he : 40000 * 33^2 * 33^2 * 33^2 * 33^2 * 33^2 * 33^2 ≤
        45 * 29^u * g^v * p^w * q^x * r^y * s^l * t^i * z^j :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hA (sq hp (by omega))) (sq (by omega) (by omega)))
        (sq (by omega) (by omega))) (sq (by omega) (by omega)))
        (sq (by omega) (by omega))) (sq (by omega) (by omega))
    omega
  · by_contra! h
    have he : 40000 * 33 * 2000 * 2000 * 2000 * 2000 * 2000 ≤
        45 * 29^u * g^v * p^w * q^x * r^y * s^l * t^i * z^j :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hB (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have he : 40000 * 33 * 33 * 10000 * 10000 * 10000 * 10000 ≤
        45 * 29^u * g^v * p^w * q^x * r^y * s^l * t^i * z^j :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hC
        (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have he : 40000 * 33 * 33 * 33 * 100000 * 100000 * 100000 ≤
        45 * 29^u * g^v * p^w * q^x * r^y * s^l * t^i * z^j :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hD (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have he : 40000 * 33 * 33 * 33 * 33 * 1000000 * 1000000 ≤
        45 * 29^u * g^v * p^w * q^x * r^y * s^l * t^i * z^j :=
      Nat.mul_le_mul (Nat.mul_le_mul hE (by omega)) (by omega)
    omega
  · by_contra! h
    have he : 40000 * 33 * 33 * 33 * 33 * 33 * 1000000000 ≤
        45 * 29^u * g^v * p^w * q^x * r^y * s^l * t^i * z^j := Nat.mul_le_mul hF (by omega)
    omega

private lemma sigma_bound {p b : ℕ} (h : b+1 ≤ p) (e : ℕ) :
    b * sigmaPE p e ≤ (b+1)*p^e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    have h' : b * sigmaPE p e ≤ p^(e+1) :=
      ih.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ h)
    rw [sigmaPE, Nat.mul_add, Nat.add_mul, one_mul]
    omega

private lemma ratio {b g p q r s t z : ℕ} (hg : 31 ≤ g) (hp : b+1 ≤ p) (hq : p+2 ≤ q)
    (hr : q+2 ≤ r) (hs : r+2 ≤ s) (ht : s+2 ≤ t) (hz : t+2 ≤ z) (u v w x y l i j : ℕ) :
    45*28*30*b^6 * total g p q r s t z u v w x y l i j ≤
      78*29*31*(b+1)^6 * value g p q r s t z u v w x y l i j := by
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (45 * 78) (sigma_bound (p := 29) (b := 28) (by decide) u))
      (sigma_bound (p := g) (b := 30) hg v)) (sigma_bound hp w))
      (sigma_bound (p := q) (b := b) (by omega) x))
      (sigma_bound (p := r) (b := b) (by omega) y))
      (sigma_bound (p := s) (b := b) (by omega) l))
      (sigma_bound (p := t) (b := b) (by omega) i))
      (sigma_bound (p := z) (b := b) (by omega) j)
  unfold total value
  convert hm using 1 <;> ring

private lemma limits {g p q r s t z u v w x y l i j : ℕ} (hg : 31 ≤ g)
    (hp : 33 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s) (ht : s+2 ≤ t) (hz : t+2 ≤ z)
    (hab : 2 * value g p q r s t z u v w x y l i j < total g p q r s t z u v w x y l i j) :
    p < 155 ∧ 2 * (total g p q r s t z u v w x y l i j - 2 * value g p q r s t z u v w x y l i j) ≤
      value g p q r s t z u v w x y l i j := by
  constructor
  · by_contra! h
    have hm := ratio (b := 154) hg h hq hr hs ht hz u v w x y l i j
    norm_num at hm
    omega
  · have hm := ratio (b := 32) hg hp hq hr hs ht hz u v w x y l i j
    norm_num at hm
    omega

private lemma totalDiv {g p q r s t z u v w x y l i j : ℕ}
    (op : Odd p) (oq : Odd q) (orr : Odd r) (os : Odd s) (ot : Odd t) (oz : Odd z)
    (h : w = 1 ∨ x = 1 ∨ y = 1 ∨ l = 1 ∨ i = 1 ∨ j = 1) :
    12 ∣ total g p q r s t z u v w x y l i j := by
  have hodd {a : ℕ} (ha : Odd a) : 2 ∣ sigmaPE a 1 := by
    rw [Nat.odd_iff] at ha
    change 2 ∣ 1 + a^1
    rw [pow_one]
    omega
  have h2 : 2 ∣ sigmaPE p w * sigmaPE q x * sigmaPE r y * sigmaPE s l *
      sigmaPE t i * sigmaPE z j := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hodd op) _) _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hodd oq) _) _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hodd orr) _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hodd os) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hodd ot) _) _
    · exact dvd_mul_of_dvd_right (hodd oz) _
  have h6 : 6 ∣ 78 * sigmaPE 29 u * sigmaPE g v :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  rw [show total g p q r s t z u v w x y l i j =
      (78 * sigmaPE 29 u * sigmaPE g v) *
      (sigmaPE p w * sigmaPE q x * sigmaPE r y * sigmaPE s l * sigmaPE t i * sigmaPE z j)
      by unfold total; ac_rfl]
  exact Nat.mul_dvd_mul h6 h2

private lemma divStart {g p q r s t z u v w x y l i j : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    core g 1 1 ∣ value g p q r s t z u v w x y l i j := by
  have hd : core g 1 1 ∣ 45 * 29^u * g^v :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 45 (pow_dvd_pow 29 hu)) (pow_dvd_pow g hv)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _) _) _) _

set_option maxHeartbeats 600000 in
theorem notWeird {g p q r s t z u v w x y l i j : ℕ}
    (hg : g = 31 ∨ g = 37) (pv : g.Prime) (og : Odd g) (hgp : g+2 ≤ p)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime) (pt : t.Prime) (pz : z.Prime)
    (op : Odd p) (oq : Odd q) (orr : Odd r) (os : Odd s) (ot : Odd t) (oz : Odd z)
    (hp : 33 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s) (ht : s+2 ≤ t) (hz : t+2 ≤ z)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hl : 1 ≤ l) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (bound : value g p q r s t z u v w x y l i j < 10^21)
    (weird : (value g p q r s t z u v w x y l i j).Weird) : False := by
  have pu : Nat.Prime 29 := by decide
  have hg31 : 31 ≤ g := by omega
  have hg0 := pv.pos
  have hgn : ¬ g ∣ 45 := by rcases hg with rfl | rfl <;> decide
  have hnv : ¬ g ∣ 45 * 29^u :=
    ndvd_mul2 pv hgn (ndvd_pow pv pu (by omega))
  have hbase {a : ℕ} (pa : a.Prime) (ha : p ≤ a) : ¬ a ∣ 45 * 29^u * g^v := by
    have hd : ¬ a ∣ 45 := by
      rw [show (45 : ℕ) = 9 * 5 by decide]
      exact ndvd_mul2 pa (fun h => by have := Nat.le_of_dvd (by decide : 0 < 9) h; omega)
        (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
    exact ndvd_mul2 pa (ndvd_mul2 pa hd (ndvd_pow pa pu (by omega))) (ndvd_pow pa pv (by omega))
  have hnp := hbase pp (le_refl _)
  have hnq : ¬ q ∣ 45 * 29^u * g^v * p^w :=
    ndvd_mul2 pq (hbase pq (by omega)) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ 45 * 29^u * g^v * p^w * q^x :=
    ndvd_mul2 pr (ndvd_mul2 pr (hbase pr (by omega))
      (ndvd_pow pr pp (by omega))) (ndvd_pow pr pq (by omega))
  have hnew {a : ℕ} (pa : a.Prime) (ha : r < a) : ¬ a ∣ 45 * 29^u * g^v * p^w * q^x * r^y :=
    ndvd_mul2 pa (ndvd_mul2 pa (ndvd_mul2 pa (hbase pa (by omega))
      (ndvd_pow pa pp (by omega))) (ndvd_pow pa pq (by omega))) (ndvd_pow pa pr (by omega))
  have hns := hnew ps (by omega)
  have hnt : ¬ t ∣ 45 * 29^u * g^v * p^w * q^x * r^y * s^l :=
    ndvd_mul2 pt (hnew pt (by omega)) (ndvd_pow pt ps (by omega))
  have hnz : ¬ z ∣ 45 * 29^u * g^v * p^w * q^x * r^y * s^l * t^i :=
    ndvd_mul2 pz (ndvd_mul2 pz (hnew pz (by omega))
      (ndvd_pow pz ps (by omega))) (ndvd_pow pz pt (by omega))
  let n := value g p q r s t z u v w x y l i j
  let m := total g p q r s t z u v w x y l i j
  have hsig : ∑ d ∈ n.divisors, d = m := by
    unfold n m value total
    rw [sig_mul_pow pz hnz, sig_mul_pow pt hnt, sig_mul_pow ps hns, sig_mul_pow pr hnr,
      sig_mul_pow pq hnq, sig_mul_pow pp hnp, sig_mul_pow pv hnv,
      sig_mul_pow pu (by decide), show ∑ d ∈ (45 : ℕ).divisors, d = 78 by decide]
  have hpo := pp.pos
  have hqo := pq.pos
  have hro := pr.pos
  have hso := ps.pos
  have hto := pt.pos
  have hzo := pz.pos
  have hn : 0 < n := by unfold n value; positivity
  have hab : 2*n < m := by
    have ha : n < ∑ d ∈ n.properDivisors, d := weird.1
    rw [← hsig, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert
      Nat.self_notMem_properDivisors]
    omega
  obtain ⟨uv, h1, cp, cq, cr, cs, ct, cz⟩ :=
    sizes hg31 hp hq hr hs ht hz hu hv hw hx hy hl hi hj bound
  obtain ⟨hmax, cap⟩ := limits hg31 hp hq hr hs ht hz hab
  have hpay : Paid n (m-2*n) := by
    by_cases hgap : m - 2*n < 128
    · have hd : core g 1 1 ∣ n := divStart hu hv
      have hd3 : 3 ∣ n := dvd_trans (show 3 ∣ core g 1 1 by rcases hg with rfl | rfl <;> decide) hd
      have hs12 : 12 ∣ m := totalDiv op oq orr os ot oz h1
      have hodd : Odd n := by
        unfold n value
        exact ((((((((show Odd (45 : ℕ) by decide).mul (show Odd (29 : ℕ) by decide).pow).mul
          og.pow).mul op.pow).mul oq.pow).mul orr.pow).mul
          os.pow).mul ot.pow).mul oz.pow
      rw [Nat.odd_iff] at hodd
      exact tiny hg hd hn hgap (by omega)
    · have h0 := coreFull hg hu hv uv
      have ha := extend (by positivity) pp hnp (cp hmax) h0 w
      have hb := extend (by positivity) pq hnq cq ha x
      have hc := extend (by positivity) pr hnr cr hb y
      have hd := extend (by positivity) ps hns cs hc l
      have he := extend (by positivity) pt hnt ct hd i
      exact extend (by positivity) pz hnz cz he j (m-2*n) (by omega) cap
  obtain ⟨f, hsub, heq⟩ := hpay
  exact weird.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab)
    hsub (by rw [hsig]; exact heq))

end OddWeird29First

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1
  intro closes h xs ys hm hpair
  obtain ⟨hx, hy, hlen⟩ := hm
  rcases ys with _ | ⟨⟨g,v⟩, tail⟩
  · simp at hlen
  simp only [List.foldr_cons] at hy
  obtain ⟨hg, hg', pg, og, hv, htail⟩ := hy
  by_cases h39 : 39 ≤ g
  · exact h.1 xs ((g,v) :: tail) ⟨hx, ⟨h39, hg', pg, og, hv, htail⟩, hlen⟩ hpair
  have casesG : g = 31 ∨ g = 37 := by
    rw [Nat.odd_iff] at og
    have h33 : g ≠ 33 := by rintro rfl; exact (by decide : ¬ Nat.Prime 33) pg
    have h35 : g ≠ 35 := by rintro rfl; exact (by decide : ¬ Nat.Prime 35) pg
    omega
  rcases xs with _ | ⟨⟨a,b⟩, _ | ⟨⟨c,d⟩, _ | ⟨⟨e,u⟩, _ | ⟨n,ns⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, -, hb⟩, ⟨-, rfl, -, hd⟩, ⟨-, rfl, hu⟩⟩ := hx
  subst b d
  rcases tail with _ | ⟨⟨p,w⟩, _ | ⟨⟨q,x⟩, _ | ⟨⟨r,y⟩, _ | ⟨⟨s,l⟩, _ |
    ⟨⟨t,i⟩, _ | ⟨⟨z,j⟩, _ | ⟨n,ns⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at htail
  obtain ⟨hp, hp', pp, op, hw, ⟨hq, hq', pq, oq, hx, ⟨hr, hr', pr, orr, hy,
    ⟨hs, hs', ps, os, hl, ⟨ht, ht', pt, ot, hi, ⟨hz, hz', pz, oz, hj, -⟩⟩⟩⟩⟩⟩ := htail
  by_cases h1 : u = 2 ∧ g = 37 ∧ 43 ≤ p
  · obtain ⟨rfl, rfl, h43⟩ := h1
    refine h.2.1 [(3,2),(5,1),(29,2),(37,v)] [(p,w),(q,x),(r,y),(s,l),(t,i),(z,j)]
      ⟨?_, ?_, rfl⟩ hpair
    · exact .cons (by decide) (.cons (by decide) (.cons (by decide)
        (.cons ⟨pg, rfl, hv, by simp⟩ .nil)))
    · exact ⟨h43, hp', pp, op, hw, hq, hq', pq, oq, hx, hr, hr', pr, orr, hy,
        hs, hs', ps, os, hl, ht, ht', pt, ot, hi, hz, hz', pz, oz, hj, trivial⟩
  by_cases h2 : u = 2 ∧ g = 37 ∧ p = 41 ∧ 45 ≤ q
  · obtain ⟨rfl, rfl, rfl, h45⟩ := h2
    refine h.2.2.1 [(3,2),(5,1),(29,2),(37,v),(41,w)] [(q,x),(r,y),(s,l),(t,i),(z,j)]
      ⟨?_, ?_, rfl⟩ hpair
    · exact .cons (by decide) (.cons (by decide) (.cons (by decide)
        (.cons ⟨pg, rfl, hv, by simp⟩ (.cons ⟨pp, rfl, hw, by simp⟩ .nil))))
    · exact ⟨h45, hq', pq, oq, hx, hr, hr', pr, orr, hy,
        hs, hs', ps, os, hl, ht, ht', pt, ot, hi, hz, hz', pz, oz, hj, trivial⟩
  by_cases h3 : u = 2 ∧ g = 37 ∧ p = 41 ∧ q = 43 ∧ 55 ≤ r
  · obtain ⟨rfl, rfl, rfl, rfl, h55⟩ := h3
    refine h.2.2.2 [(3,2),(5,1),(29,2),(37,v),(41,w),(43,x)] [(r,y),(s,l),(t,i),(z,j)]
      ⟨?_, ?_, rfl⟩ hpair
    · exact .cons (by decide) (.cons (by decide) (.cons (by decide)
        (.cons ⟨pg, rfl, hv, by simp⟩ (.cons ⟨pp, rfl, hw, by simp⟩
        (.cons ⟨pq, rfl, hx, by simp⟩ .nil)))))
    · exact ⟨h55, hr', pr, orr, hy, hs, hs', ps, os, hl, ht, ht', pt, ot, hi, hz, hz', pz, oz, hj, trivial⟩
  suffices h : ∀ N : ℕ, N = OddWeird29First.value g p q r s t z u v w x y l i j →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [OddWeird29First.value, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hweird _
  exact OddWeird29First.notWeird casesG pg og hp pp pq pr ps pt pz op oq orr os ot oz
    (by omega) hq hr hs ht hz hu hv hw hx hy hl hi hj hN hweird
