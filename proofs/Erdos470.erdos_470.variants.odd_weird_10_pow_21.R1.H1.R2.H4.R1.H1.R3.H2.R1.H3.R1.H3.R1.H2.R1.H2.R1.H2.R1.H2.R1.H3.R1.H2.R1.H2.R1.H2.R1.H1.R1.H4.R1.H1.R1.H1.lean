import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib

/-
# Odd weird numbers divisible by 3³ · 7² · 19 · 23 · 31

Credit to @sturdy4days. This proves the implication in @AndrewRegnier's
split #256071 for a case of Wenjie Fang's Theorem 1.1
(https://arxiv.org/abs/2207.12906).
Use the hypotheses for a sixth prime s of 67 or 73, and when 3 has
exponent exactly three and s ≥ 91.

For other s, let A consist of the first five prime powers and
B = A s^z. A small excess t requires gcd(2A,σ(A)) to divide t.
Then for n = BT, the relation 2BT + t = σ(B) σ(T) gives one
residue class for T. Every remaining T is below 600⁴, so test
the divisibilities of T and σ(T) forced by its least prime.

For larger excesses first establish an interval of subset sums in the
proper divisors of 3^u 7^v 19^w and extend it by successive prime powers.
The interval, divisor-sum and residue lemmas adapt @sturdy4days' earlier
cases with prime prefixes 3,7,19,23,31,41 and 3,7,11,19, building on
@tic-top's 311 case.
-/

namespace OddWeird49x19x23x31From61

private def mask : List ℕ → ℕ
  | [] => 1
  | d :: l => mask l ||| (mask l <<< d)

private def ordered (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d :: l => Nat.blt d b && (A % d == 0) && ordered A d l

/-- Test a central interval in the exact subset-sum bitset of the small divisors. -/
private def central (l : List ℕ) (s : ℕ) : Bool :=
  let ones := 2 ^ (s - 111) - 1
  ((mask l >>> 56) &&& ones) == ones

private def spans : List ℕ → ℕ → Bool
  | [], _ => false
  | d :: l, s =>
    if d ≤ 200 then central (d :: l) s
    else Nat.ble (d + 111) (s - d) && spans l (s - d)

private def put (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if Nat.ble y x then x :: y :: ys else y :: put x ys

private def core (u v w : ℕ) := 3^u * 7^v * 19^w

private def candidate (u v w : ℕ) : List ℕ :=
  let ds := (List.range (u+1)).flatMap fun i =>
    (List.range (v+1)).flatMap fun j =>
      (List.range (w+1)).map fun k => 3^i * 7^j * 19^k
  (ds.filter (fun x => Nat.blt x (core u v w))).foldr put []

private def checkCore (u v w : ℕ) : Bool :=
  let a := core u v w
  let l := candidate u v w
  ordered a a l && Nat.ble (a + 112) (2*l.sum) && spans l l.sum

private def Reach (l : List ℕ) (t : ℕ) : Prop :=
  ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = t

private def Paid (a t : ℕ) : Prop :=
  ∃ s ⊆ a.properDivisors, ∑ d ∈ s, d = t

private def Full (a : ℕ) : Prop := ∀ t, 56 ≤ t → 2 * t ≤ a → Paid a t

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
    (hl : 56 ≤ t) (hu : t + 56 ≤ l.sum) : Reach l t := by
  unfold central at h
  rw [beq_iff_eq] at h
  have hb := congrArg (fun x : ℕ => x.testBit (t - 56)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show t - 56 < l.sum - 111 by omega, decide_true, Bool.and_true,
    show 56 + (t - 56) = t by omega] at hb
  exact ofMask hn t hb

/-- A new divisor joins the two intervals obtained by skipping it or taking it. -/
private lemma ofSpans {l : List ℕ} (hn : l.Nodup) (h : spans l l.sum = true)
    (t : ℕ) (hl : 56 ≤ t) (hu : t + 56 ≤ l.sum) : Reach l t := by
  induction l generalizing t with
  | nil => simp at hu
  | cons x xs ih =>
    rw [spans] at h
    split at h
    · exact ofCentral hn h hl hu
    · rw [Bool.and_eq_true, Nat.ble_eq, List.sum_cons, Nat.add_sub_cancel_left] at h
      rw [List.sum_cons] at hu
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
      by_cases hz : t + 56 ≤ xs.sum
      · exact skip (ih hxs h.2 t hl hz)
      · exact addHead hx (ih hxs h.2 (t-x) (by omega) (by omega)) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private lemma cores : ∀ i : Fin 10, ∀ j : Fin 6, ∀ k : Fin 4,
    823374029205 * core (i.val+3) (j.val+2) (k.val+1) < 10^21 →
    checkCore (i.val+3) (j.val+2) (k.val+1) = true := by
  decide +kernel

private lemma coreFull {u v w : ℕ} (hu : 3 ≤ u) (hu' : u ≤ 12)
    (hv : 2 ≤ v) (hv' : v ≤ 7) (hw : 1 ≤ w) (hw' : w ≤ 4)
    (hcap : 823374029205 * core u v w < 10^21) : Full (core u v w) := by
  have hpos : 0 < core u v w := by unfold core; positivity
  have h : checkCore u v w = true := by
    have ht := cores ⟨u-3, by omega⟩ ⟨v-2, by omega⟩ ⟨w-1, by omega⟩
    simp only [Nat.sub_add_cancel hu, Nat.sub_add_cancel hv, Nat.sub_add_cancel hw] at ht
    exact ht hcap
  simp only [checkCore, Bool.and_eq_true, Nat.ble_eq] at h
  intro t hl hh
  exact pay h.1.1 (dvd_refl _) hpos (ofSpans (ofOrdered h.1.1).1 h.2 t hl (by omega))

private def small : List ℕ := [23,21,19,9,7,3,1]

private def gaps : List ℕ := [2,5,6,14,15,18]

private lemma tiny {n t : ℕ} (hd : 82593 ∣ n) (hn : 0 < n)
    (h : t < 56) (ht : t ∉ gaps) : Paid n t := by
  have h1 : ordered 82593 82593 small = true := by decide +kernel
  have h2 : ∀ j : Fin 56, j.val ∉ gaps →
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

/-- To pay t, write t = x + q*y with x paid by A. For a small quotient,
put the entire amount in x. This avoids any need to fill the small holes twice. -/
private lemma extend {a q : ℕ} (ha : 0 < a) (hp : q.Prime) (hna : ¬ q ∣ a)
    (cap : 112 * (q+1) ≤ a) (base : Full a) (j : ℕ) : Full (a * q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro t hl ht
    have hq := hp.pos
    have hB : 0 < a * q^j := by positivity
    have he : a * q^(j+1) = q * (a * q^j) := by ring
    rw [he] at ht ⊢
    obtain ⟨x,y,hxy,hx,hx',hy⟩ : ∃ x y : ℕ, t = x + q*y ∧ 56 ≤ x ∧
        2*x ≤ a ∧ (y = 0 ∨ 56 ≤ y) := by
      by_cases h : t < 56 * (q+1)
      · exact ⟨t,0,by simp,hl,by omega,Or.inl rfl⟩
      · have hdm := Nat.div_add_mod (t-56) q
        have hm := Nat.mod_lt (t-56) hq
        refine ⟨56 + (t-56)%q, (t-56)/q, by omega, by omega, by omega, Or.inr ?_⟩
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

private def initial (s u v w x y z : ℕ) : ℕ :=
  3^u * 7^v * 19^w * 23^x * 31^y * s^z

private def sumInitial (s u v w x y z : ℕ) : ℕ :=
  sigmaPE 3 u * sigmaPE 7 v * sigmaPE 19 w * sigmaPE 23 x * sigmaPE 31 y * sigmaPE s z

private def value (s a p q r u v w x y z i j k l : ℕ) : ℕ :=
  initial s u v w x y z * a^i * p^j * q^k * r^l

private def total (s a p q r u v w x y z i j k l : ℕ) : ℕ :=
  sumInitial s u v w x y z * sigmaPE a i * sigmaPE p j * sigmaPE q k * sigmaPE r l

private def possible (a p T W : ℕ) : Bool :=
  Nat.ble (a+2) p && (T % p == 0) && ((W % (p+1) == 0) ||
    ((T % (p^2) == 0) && (W % (p^2+p+1) == 0)) || (T % (p^3) == 0))

private def group (n : ℕ) : List ℕ :=
  (List.range 25).map fun m => 2*(25*n+m)+1

private def rejected (a T W : ℕ) : Bool :=
  Nat.blt T (600^4) && !((List.range 12).any fun n =>
    T.gcd (group n).prod != 1 && (group n).any fun p => possible a p T W)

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

private def barred (a A S t : ℕ) : Bool :=
  let g := S.gcd (2*A)
  let R := witness A S t
  let L := S/g
  (t % g != 0) || (Nat.blt R L && ((2*A*R+t) % S == 0) &&
    (Nat.ble (10^21) (A*R) || (List.range ((10^21 / A) / L + 1)).all fun k =>
      let T := R + L*k
      Nat.ble (10^21) (A*T) || rejected a T ((2*A*T+t)/S)))

private lemma barred_sound {a A S t T W : ℕ} (h : barred a A S t = true) (hA : 0 < A)
    (hT : A*T < 10^21) (hd : 2*A*T+t = S*W)
    (hok : rejected a T W ≠ true) : False := by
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
    rejected a (witness A S t + L*(T/L)) ((2*A*(witness A S t + L*(T/L))+t)/S)) = true at hh
  rw [hval, hd, Nat.mul_div_cancel_left _ hpos, Bool.or_eq_true, Nat.ble_eq] at hh
  exact hok (hh.resolve_left (not_le_of_gt hT))

private def smallFactors : List ℕ := [3,5,7,11,13,17,19]

private def choices (u : ℕ) : List ℕ :=
  ((List.range 251).map fun n => 61+2*n).filter fun s =>
    (s != 67) && (s != 73) && (u != 3 || Nat.blt s 91) &&
      !(smallFactors.any fun d => s % d == 0)

private lemma covered {u s : ℕ} (ps : s.Prime) (os : Odd s) (hs : 61 ≤ s) (hub : s < 563)
    (h67 : s ≠ 67) (h73 : s ≠ 73) (hrange : u ≠ 3 ∨ s < 91) : s ∈ choices u := by
  have odd := Nat.odd_iff.mp os
  simp only [choices, List.mem_filter, List.mem_map, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, bne_iff_ne]
  refine ⟨⟨(s-61)/2, by omega, by omega⟩, ⟨⟨⟨h67,h73⟩,hrange⟩,?_⟩⟩
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨m,hm,hd⟩ := List.any_eq_true.mp h
  have : ∀ m ∈ smallFactors, 1 < m ∧ m < 20 := by decide
  have hb := this m hm
  have hh := (Nat.dvd_prime ps).mp (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd))
  omega

private def base (u v w x y : ℕ) := 3^u * 7^v * 19^w * 23^x * 31^y

private def sumBase (u v w x y : ℕ) :=
  sigmaPE 3 u * sigmaPE 7 v * sigmaPE 19 w * sigmaPE 23 x * sigmaPE 31 y

private def inspect (u v w x y : ℕ) : Bool :=
  let A := base u v w x y
  let S := sumBase u v w x y
  Nat.ble (10^21) (1154802285 * A) || !(gaps.any fun t => t % S.gcd (2*A) == 0) ||
    (choices u).all fun s =>
      (List.range 3).all fun e =>
        let B := A*s^(e+1)
        Nat.ble (10^21) (B*(s+2)^4) ||
          gaps.all (barred s B (S*sigmaPE s (e+1)))

private def row (u v w x : ℕ) : Bool :=
  Nat.ble (10^21) (18931185 * initial 61 u v w x 1 1) ||
    (List.range 4).all fun m => inspect u v w x (m+1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma table : ∀ i : Fin 10, ∀ j : Fin 6, ∀ k : Fin 4, ∀ l : Fin 4,
    row (i.val+3) (j.val+2) (k.val+1) (l.val+1) = true := by
  decide +kernel

private lemma bounds {s u v w x y z : ℕ}
    (hlo : 61 ≤ s)
    (hu : 3 ≤ u) (hv : 2 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (h : 18931185 * initial s u v w x y z < 10^21) :
    u ≤ 12 ∧ v ≤ 7 ∧ w ≤ 4 ∧ x ≤ 4 ∧ y ≤ 4 ∧ z ≤ 3 ∧
    823374029205 * core u v w < 10^21 ∧ 1154802285 * base u v w x y < 10^21 ∧ inspect u v w x y = true := by
  have low {a b c d e f : ℕ} (ha : a ≤ u) (hb : b ≤ v) (hc : c ≤ w)
      (hd : d ≤ x) (he : e ≤ y) (hf : f ≤ z) :
      18931185 * initial 61 a b c d e f < 10^21 := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) h
    unfold initial
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb))
      (Nat.pow_le_pow_right (by decide) hc)) (Nat.pow_le_pow_right (by decide) hd))
      (Nat.pow_le_pow_right (by decide) he)) ((Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) hf))
  have hi : u ≤ 12 ∧ v ≤ 7 ∧ w ≤ 4 ∧ x ≤ 4 ∧ y ≤ 4 ∧ z ≤ 3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra! h
      exact (not_le_of_gt (low h hv hw hx hy hz)) (by decide)
    · by_contra! h
      exact (not_le_of_gt (low hu h hw hx hy hz)) (by decide)
    · by_contra! h
      exact (not_le_of_gt (low hu hv h hx hy hz)) (by decide)
    · by_contra! h
      exact (not_le_of_gt (low hu hv hw h hy hz)) (by decide)
    · by_contra! h
      exact (not_le_of_gt (low hu hv hw hx h hz)) (by decide)
    · by_contra! h
      exact (not_le_of_gt (low hu hv hw hx hy h)) (by decide)
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hi
  refine ⟨h1,h2,h3,h4,h5,h6,?_,?_,?_⟩
  · have hmin := low (le_refl _) (le_refl _) (le_refl _) hx hy hz
    unfold initial at hmin
    unfold core
    simp only [pow_one] at hmin
    omega
  · have hmin := low (le_refl _) (le_refl _) (le_refl _) (le_refl _) (le_refl _) hz
    unfold initial at hmin
    unfold base
    simp only [pow_one] at hmin
    omega
  · have ht : row u v w x = true := by
      have hrow := table ⟨u-3, by omega⟩ ⟨v-2, by omega⟩ ⟨w-1, by omega⟩ ⟨x-1, by omega⟩
      simpa only [Nat.sub_add_cancel hu, Nat.sub_add_cancel hv,
        Nat.sub_add_cancel hw, Nat.sub_add_cancel hx] using hrow
    simp only [row, Bool.or_eq_true, Nat.ble_eq, List.all_eq_true] at ht
    have hmin := low (le_refl _) (le_refl _) (le_refl _) (le_refl _) hy hz
    have hs := (ht.resolve_left (not_le_of_gt hmin)) (y-1) (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel hy] using hs

private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a^b := by
  simpa using Nat.pow_le_pow_right ha h

/- Earlier prime powers are large enough to apply the interval extension
at each subsequent prime, since otherwise the number exceeds the bound. -/
set_option maxHeartbeats 600000 in
private lemma sizes {s a p q r u v w x y z i j k l : ℕ}
    (hlo : 61 ≤ s) (ha : s+2 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 3 ≤ u) (hv : 2 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value s a p q r u v w x y z i j k l < 10^21) :
    18931185 * initial s u v w x y z < 10^21 ∧ s < 563 ∧
    112 * (23+1) ≤ 3^u * 7^v * 19^w ∧ 112 * (31+1) ≤ 3^u * 7^v * 19^w * 23^x ∧
    112 * (s+1) ≤ 3^u * 7^v * 19^w * 23^x * 31^y ∧
    112 * (a+1) ≤ initial s u v w x y z ∧
    112 * (p+1) ≤ initial s u v w x y z * a^i ∧
    112 * (q+1) ≤ initial s u v w x y z * a^i * p^j ∧
    112 * (r+1) ≤ initial s u v w x y z * a^i * p^j * q^k := by
  unfold value at bound
  have ha' : a ≤ a^i := grows (by omega) hi
  have hp' : p ≤ p^j := grows (by omega) hj
  have hq' : q ≤ q^k := grows (by omega) hk
  have hr' : r ≤ r^l := grows (by omega) hl
  have hd : 27 * 49 * 19 ≤ 3^u * 7^v * 19^w :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hu)
      (Nat.pow_le_pow_right (by decide : 0 < 7) hv)) (grows (by decide) hw)
  have he : 27 * 49 * 19 * 23 ≤ 3^u * 7^v * 19^w * 23^x :=
    Nat.mul_le_mul hd (grows (by decide) hx)
  have hf : 27 * 49 * 19 * 23 * 31 ≤ 3^u * 7^v * 19^w * 23^x * 31^y :=
    Nat.mul_le_mul he (grows (by decide) hy)
  have hA : 1093283541 ≤ initial s u v w x y z :=
    Nat.mul_le_mul hf (hlo.trans (grows (by omega) hz))
  have hB : 1093283541 * 63 ≤ initial s u v w x y z * a^i := Nat.mul_le_mul hA (by omega)
  have hC : 1093283541 * 63 * 65 ≤ initial s u v w x y z * a^i * p^j :=
    Nat.mul_le_mul hB (by omega)
  have hD : 1093283541 * 63 * 65 * 67 ≤ initial s u v w x y z * a^i * p^j * q^k :=
    Nat.mul_le_mul hC (by omega)
  have hub : s < 563 := by
    by_contra! he
    have h1 : 17922681 * 563 * 563 * 563 * 563 * 563 ≤
        initial s u v w x y z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hf (he.trans (grows (by omega) hz))) (by omega))
        (by omega)) (by omega)) (by omega)
    omega
  refine ⟨?_, hub, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · have hc : initial s u v w x y z * 63 * 65 * 67 * 69 < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)) (by omega)) (by omega)) bound
    omega
  · by_contra! h
    have h1 : 1093283541 * 900000 * 900000 * 900000 * 900000 ≤
        initial s u v w x y z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        hA (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1093283541 * 63 * 1000000 * 1000000 * 1000000 ≤
        initial s u v w x y z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1093283541 * 63 * 65 * 1000000 * 1000000 ≤
        initial s u v w x y z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul (Nat.mul_le_mul hC (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1093283541 * 63 * 65 * 67 * 1000000000 ≤
        initial s u v w x y z * a^i * p^j * q^k * r^l :=
      Nat.mul_le_mul hD (by omega)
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

private lemma excess {s a p q r : ℕ} (hlo : 61 ≤ s)
    (ha : 63 ≤ a) (hp : a+2 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r) (u v w x y z i j k l : ℕ) :
    2 * (total s a p q r u v w x y z i j k l - 2 * value s a p q r u v w x y z i j k l) ≤
      value s a p q r u v w x y z i j k l := by
  have hb {m : ℕ} (h : 29 ≤ m) := sigma_bound (b := 28) h
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (sigma_bound (p := 3) (b := 2) (by decide) u)
        (sigma_bound (p := 7) (b := 6) (by decide) v))
      (sigma_bound (p := 19) (b := 18) (by decide) w))
      (sigma_bound (p := 23) (b := 22) (by decide) x)) (hb (m := 31) (by decide) y))
      (hb (m := s) (by omega) z)) (hb (m := a) (by omega) i))
      (hb (m := p) (by omega) j)) (hb (m := q) (by omega) k)) (hb (m := r) (by omega) l)
  have he : 2 * 6 * 18 * 22 * 28^6 * total s a p q r u v w x y z i j k l ≤
      3 * 7 * 19 * 23 * 29^6 * value s a p q r u v w x y z i j k l := by
    unfold total value initial sumInitial
    convert hm using 1 <;> ring
  norm_num at he
  omega

private lemma tail_sound {s a p q r i j k l : ℕ} (oa : Odd a) (pa : a.Prime)
    (ha : s+2 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    rejected s (a^i * p^j * q^k * r^l)
      (sigmaPE a i * sigmaPE p j * sigmaPE q k * sigmaPE r l) ≠ true := by
  let T := a^i * p^j * q^k * r^l
  let W := sigmaPE a i * sigmaPE p j * sigmaPE q k * sigmaPE r l
  intro h
  change rejected s T W = true at h
  simp only [rejected, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨hb, hno⟩ := h
  have h0 : a ≤ a^i := grows (by omega) hi
  have h1 : p ≤ p^j := grows (by omega) hj
  have h2 : q ≤ q^k := grows (by omega) hk
  have h3 : r ≤ r^l := grows (by omega) hl
  have hpow : a^4 ≤ T := by
    rw [show a^4 = a*a*a*a by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 (by omega)) (by omega)) (by omega)
  have halt : a < 600 := by
    by_contra! he
    exact (not_le_of_gt hb) ((Nat.pow_le_pow_left he 4).trans hpow)
  have hn : a^i ∣ T := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have hw : sigmaPE a i ∣ W :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have hd : a ∣ T := dvd_trans (dvd_pow_self _ (by omega)) hn
  have hx : possible s a T W = true := by
    simp only [possible, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, beq_iff_eq,
      ← Nat.dvd_iff_mod_eq_zero]
    refine ⟨⟨ha,hd⟩,?_⟩
    rcases (show i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with h | h | h
    · left
      left
      rwa [h, show sigmaPE a 1 = a+1 by simp [sigmaPE, add_comm]] at hw
    · left
      right
      rw [h] at hn hw
      rw [show sigmaPE a 2 = a^2+a+1 by simp [sigmaPE]; ring] at hw
      exact ⟨hn,hw⟩
    · exact Or.inr (dvd_trans (pow_dvd_pow a h) hn)
  let n := a / 2 / 25
  have hmem : a ∈ group n := by
    have odd := Nat.odd_iff.mp oa
    simp only [group, List.mem_map, List.mem_range]
    refine ⟨a / 2 % 25, by omega, ?_⟩
    unfold n
    omega
  have hg : T.gcd (group n).prod ≠ 1 := by
    intro h
    have hd' := Nat.dvd_gcd hd (List.dvd_prod hmem)
    rw [h] at hd'
    exact pa.not_dvd_one hd'
  have hex : (List.range 12).any (fun n =>
      T.gcd (group n).prod != 1 && (group n).any fun m => possible s m T W) = true := by
    refine List.any_eq_true.mpr ⟨n, List.mem_range.mpr (by unfold n; omega), ?_⟩
    simp only [Bool.and_eq_true, bne_iff_ne]
    exact ⟨hg, List.any_eq_true.mpr ⟨a,hmem,hx⟩⟩
  simp only [hex, Bool.not_true, Bool.false_eq_true] at hno

private lemma divStart {s a p q r u v w x y z i j k l : ℕ}
    (hu : 3 ≤ u) (hv : 2 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) :
    82593 ∣ value s a p q r u v w x y z i j k l := by
  have h : 3^3 * 7^1 * 19^1 ∣ 3^u * 7^v * 19^w :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow _ hu)
      (pow_dvd_pow _ (by omega))) (pow_dvd_pow _ hw)
  have hd : 82593 ∣ initial s u v w x y z :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul h (pow_dvd_pow _ hx)) _) _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _) _

private lemma exclude {s a p q r u v w x y z i j k l t : ℕ} (hlo : 61 ≤ s)
    (pa : a.Prime) (ha : s+2 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (oa : Odd a) (hz' : z ≤ 3) (hchoice : s ∈ choices u)
    (hc : 1154802285 * base u v w x y < 10^21) (hs : inspect u v w x y = true)
    (bound : value s a p q r u v w x y z i j k l < 10^21)
    (ht : 2 * value s a p q r u v w x y z i j k l + t = total s a p q r u v w x y z i j k l) :
    t ∉ gaps := by
  intro hg
  let A := base u v w x y
  let S := sumBase u v w x y
  let T := a^i * p^j * q^k * r^l
  let W := sigmaPE a i * sigmaPE p j * sigmaPE q k * sigmaPE r l
  have htop : A*s^z*T < 10^21 := by
    simpa only [value, initial, T, A, base, mul_assoc] using bound
  have hsig : 2*(A*s^z)*T+t = (S*sigmaPE s z)*W := by
    simpa only [value, initial, total, sumInitial, A, base, S, sumBase, T, W, mul_assoc] using ht
  have hd : S.gcd (2*A) ∣ t := by
    have hx : S.gcd (2*A) ∣ 2*A*(s^z*T)+t := by
      rw [show 2*A*(s^z*T) = 2*(A*s^z)*T by ring, hsig]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)).mp hx
  have hex : (gaps.any fun t => t % S.gcd (2*A) == 0) = true :=
    List.any_eq_true.mpr ⟨t, hg, beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)⟩
  simp only [inspect, ← show A = base u v w x y from rfl,
    ← show S = sumBase u v w x y from rfl, hex, Bool.not_true, Bool.or_false,
    Bool.or_eq_true, Nat.ble_eq, List.all_eq_true] at hs
  have hb := hs.resolve_left (not_le_of_gt hc) s hchoice (z-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hz] at hb
  have hpow : (s+2)^4 ≤ T := by
    have h1 : a ≤ a^i := grows (by omega) hi
    have h2 : p ≤ p^j := grows (by omega) hj
    have h3 : q ≤ q^k := grows (by omega) hk
    have h4 : r ≤ r^l := grows (by omega) hl
    rw [show (s+2)^4 = (s+2)*(s+2)*(s+2)*(s+2) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
  have hB := lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) htop
  exact barred_sound (hb.resolve_left (not_le_of_gt hB) t hg)
    (by unfold A base; have hs0 : 0 < s := (by omega); positivity) htop hsig
    (tail_sound oa pa ha hp hq hr hi hj hk hl)

set_option maxHeartbeats 900000 in
theorem notWeird {s a p q r u v w x y z i j k l : ℕ}
    (pz : s.Prime) (os : Odd s) (hlo : 61 ≤ s)
    (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (oa : Odd a) (h67 : s ≠ 67) (h73 : s ≠ 73) (hrange : u ≠ 3 ∨ s < 91)
    (ha : s+2 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 3 ≤ u) (hv : 2 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value s a p q r u v w x y z i j k l < 10^21)
    (weird : (value s a p q r u v w x y z i j k l).Weird) : False := by
  have pu : Nat.Prime 3 := by decide
  have pv : Nat.Prime 7 := by decide
  have pw : Nat.Prime 19 := by decide
  have px : Nat.Prime 23 := by decide
  have py : Nat.Prime 31 := by decide
  have hspos := pz.pos
  have hnv : ¬ 7 ∣ 3^u := ndvd_pow pv pu (by decide)
  have hnw : ¬ 19 ∣ 3^u * 7^v :=
    ndvd_mul2 pw (ndvd_pow pw pu (by decide)) (ndvd_pow pw pv (by decide))
  have hnx : ¬ 23 ∣ 3^u * 7^v * 19^w :=
    ndvd_mul2 px (ndvd_mul2 px (ndvd_pow px pu (by decide))
      (ndvd_pow px pv (by decide))) (ndvd_pow px pw (by decide))
  have hbase {b : ℕ} (pb : b.Prime) (hb : 31 ≤ b) :
      ¬ b ∣ 3^u * 7^v * 19^w * 23^x :=
    ndvd_mul2 pb (ndvd_mul2 pb (ndvd_mul2 pb (ndvd_pow pb pu (by omega))
      (ndvd_pow pb pv (by omega))) (ndvd_pow pb pw (by omega))) (ndvd_pow pb px (by omega))
  have hny := hbase py (by decide)
  have hnz : ¬ s ∣ 3^u * 7^v * 19^w * 23^x * 31^y :=
    ndvd_mul2 pz (hbase pz (by omega)) (ndvd_pow pz py (by omega))
  have hinit {b : ℕ} (pb : b.Prime) (hb : s+2 ≤ b) : ¬ b ∣ initial s u v w x y z :=
    ndvd_mul2 pb (ndvd_mul2 pb (hbase pb (by omega)) (ndvd_pow pb py (by omega)))
      (ndvd_pow pb pz (by omega))
  have hna := hinit pa (by omega)
  have hnew {b : ℕ} (pb : b.Prime) (hb : a < b) :
      ¬ b ∣ initial s u v w x y z * a^i :=
    ndvd_mul2 pb (hinit pb (by omega)) (ndvd_pow pb pa (by omega))
  have hnp := hnew pp (by omega)
  have hnq : ¬ q ∣ initial s u v w x y z * a^i * p^j :=
    ndvd_mul2 pq (hnew pq (by omega)) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ initial s u v w x y z * a^i * p^j * q^k :=
    ndvd_mul2 pr (ndvd_mul2 pr (hnew pr (by omega))
      (ndvd_pow pr pp (by omega))) (ndvd_pow pr pq (by omega))
  let n := value s a p q r u v w x y z i j k l
  let t := total s a p q r u v w x y z i j k l
  have hsig : ∑ d ∈ n.divisors, d = t := by
    unfold n t value total
    rw [sig_mul_pow pr hnr, sig_mul_pow pq hnq, sig_mul_pow pp hnp, sig_mul_pow pa hna]
    unfold initial sumInitial
    rw [sig_mul_pow pz hnz, sig_mul_pow py hny, sig_mul_pow px hnx, sig_mul_pow pw hnw,
      sig_mul_pow pv hnv, sum_divisors_prime_pow_eq_sigmaPE pu]
  have hao := pa.pos
  have hpo := pp.pos
  have hqo := pq.pos
  have hro := pr.pos
  have hn : 0 < n := by unfold n value initial; positivity
  have hab : 2*n < t := by
    have ha : n < ∑ d ∈ n.properDivisors, d := weird.1
    rw [← hsig, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert
      Nat.self_notMem_properDivisors]
    omega
  obtain ⟨cap, hub, cx, cy, cz, ca, cp, cq, cr⟩ :=
    sizes hlo ha hp hq hr hu hv hw hx hy hz hi hj hk hl bound
  obtain ⟨umax, vmax, wmax, _, _, zmax, hcap, hc, ht⟩ := bounds hlo hu hv hw hx hy hz cap
  have hchoice := covered pz os hlo hub h67 h73 hrange
  have hpay : Paid n (t-2*n) := by
    by_cases hgap : t - 2*n < 56
    · exact tiny (divStart hu hv hw hx) hn hgap (exclude hlo pa ha hp hq hr hz hi hj hk hl oa zmax hchoice hc ht bound
        (Nat.add_sub_of_le hab.le))
    · have h0 := coreFull hu umax hv vmax hw wmax hcap
      have hb := extend (by positivity) px hnx cx h0 x
      have hc := extend (by positivity) py hny cy hb y
      have hd := extend (by positivity) pz hnz cz hc z
      have he := extend (by unfold initial; positivity) pa hna ca hd i
      have hf := extend (by unfold initial; positivity) pp hnp cp he j
      have hg := extend (by unfold initial; positivity) pq hnq cq hf k
      exact extend (by unfold initial; positivity) pr hnr cr hg l (t-2*n) (by omega)
        (excess hlo (by omega) hp hq hr u v w x y z i j k l)
  obtain ⟨s, hs, he⟩ := hpay
  exact weird.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) hs (by rw [hsig]; exact he))

end OddWeird49x19x23x31From61

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1
  intro closes sibling xs ys hm hvalid
  obtain ⟨hx, hy, hlen⟩ := hm
  rcases xs with _ | ⟨⟨c,u⟩, _ | ⟨⟨d,v⟩, _ | ⟨⟨e,w⟩, _ | ⟨⟨g,x⟩, _ |
    ⟨⟨f,y⟩, _ | ⟨t,ts⟩⟩⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hw⟩, ⟨-, rfl, hx'⟩, ⟨-, rfl, hy'⟩⟩ := hx
  rcases ys with _ | ⟨⟨s,z⟩, _ | ⟨⟨a,i⟩, _ | ⟨⟨p,j⟩, _ | ⟨⟨q,k⟩, _ | ⟨⟨r,l⟩, _ | ⟨t,ts⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  have htail := hy
  obtain ⟨hs, -, pz, os, hz, ⟨ha, -, pa, oa, hi, ⟨hp, -, pp, -, hj,
    ⟨hq, -, pq, -, hk, ⟨hr, -, pr, -, hl, -⟩⟩⟩⟩⟩ := hy
  by_cases h67 : s = 67
  · subst s
    refine sibling.1 [(3,u),(7,v),(19,w),(23,x),(31,y),(67,z)] [(a,i),(p,j),(q,k),(r,l)]
      ⟨?_, htail.2.2.2.2.2, rfl⟩ hvalid
    simp
    exact ⟨⟨by decide, hu⟩, ⟨by decide, hv⟩, ⟨by decide, hw⟩,
      ⟨by decide, hx'⟩, ⟨by decide, hy'⟩, pz, hz⟩
  by_cases h73 : s = 73
  · subst s
    refine sibling.2.1 [(3,u),(7,v),(19,w),(23,x),(31,y),(73,z)] [(a,i),(p,j),(q,k),(r,l)]
      ⟨?_, htail.2.2.2.2.2, rfl⟩ hvalid
    simp
    exact ⟨⟨by decide, hu⟩, ⟨by decide, hv⟩, ⟨by decide, hw⟩,
      ⟨by decide, hx'⟩, ⟨by decide, hy'⟩, pz, hz⟩
  by_cases hlim : u ≠ 3 ∨ s < 91
  · suffices h : ∀ N : ℕ, N = OddWeird49x19x23x31From61.value s a p q r u v w x y z i j k l →
        N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact h _ (by simp only [OddWeird49x19x23x31From61.value, OddWeird49x19x23x31From61.initial,
        List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil]; ring)
    rintro N rfl hN hweird _
    exact OddWeird49x19x23x31From61.notWeird pz os hs pa pp pq pr oa h67 h73 hlim ha hp hq hr
      hu hv hw hx' hy' hz hi hj hk hl hN hweird
  · refine sibling.2.2 _ _ ⟨?_, ⟨by omega, htail.2⟩, rfl⟩ hvalid
    simp
    exact ⟨⟨by decide, hu, by omega⟩, ⟨by decide, hv⟩, ⟨by decide, hw⟩,
      ⟨by decide, hx'⟩, by decide, hy'⟩
