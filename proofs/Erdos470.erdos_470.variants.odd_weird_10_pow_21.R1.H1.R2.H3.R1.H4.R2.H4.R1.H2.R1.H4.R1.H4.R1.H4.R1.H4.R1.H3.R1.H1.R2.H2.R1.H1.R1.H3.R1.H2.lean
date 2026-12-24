import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H3_R1
import Mathlib
section
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H3_R1_H2_R1
def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  (closes [(3, 8, true), (7, 1, false), (19, 1, false), (23, 1, false), (43, 1, false)] 45 4 (10 ^ 21) ∧
    closes [(3, 8, true), (7, 1, false), (19, 1, false), (23, 1, false), (47, 1, false)] 49 4 (10 ^ 21) ∧
    closes [(3, 8, true), (7, 1, true), (19, 1, false), (23, 1, false)] 53 5 (10 ^ 21) ∧
    closes [(3, 8, true), (7, 2, false), (19, 1, false), (23, 1, false)] 63 5 (10 ^ 21)) →
  closes [(3, 8, true), (7, 1, false), (19, 1, false), (23, 1, false)] 33 5 (10 ^ 21)
def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 8, true), (7, 1, false), (19, 1, false), (23, 1, false), (43, 1, false)] 45 4 (10 ^ 21) ∧
    closes [(3, 8, true), (7, 1, false), (19, 1, false), (23, 1, false), (47, 1, false)] 49 4 (10 ^ 21)
def H3 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 8, true), (7, 1, true), (19, 1, false), (23, 1, false)] 53 5 (10 ^ 21)
def H4 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 8, true), (7, 2, false), (19, 1, false), (23, 1, false)] 63 5 (10 ^ 21)
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H3_R1.H2 := by
  intro connective h1 h2 h3
  rcases h1 with ⟨h1part1, h1part2⟩
  exact connective ⟨h1part1, h1part2, h2, h3⟩
end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H3_R1_H2_R1
end
section
namespace FiveLarger4778
private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)
private def walk (cut test : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | p :: l => cut p || (test p && walk cut test l)
private def gap (x : ℕ) : Bool := x == 2 || x == 5 || x == 6 || x == 14 || x == 15 || x == 18
private def finish (r n w : ℕ) : Bool :=
  let h := 2*n-w
  Nat.ble w (h*(r+1)) ||
    (!gap (w%h) && !gap ((w*(2+w/h))%((1+w/h)^2)))
private def eligible (x : ℕ) : Bool :=
  Nat.ble 37 x && x%2 != 0 && x%3 != 0 && x%5 != 0 && x%7 != 0 && x%11 != 0 && x%13 != 0
private def choices (lim : ℕ) : List ℕ := (List.range lim).filter eligible
private def indices : List ℕ := [1,2,3,4]
private def cutAt (n w m x : ℕ) : Bool :=
  Nat.ble (10^21) (n*x^(m+2)) ||
    (Nat.blt 1 x && Nat.ble (w*x^(m+2)) (2*n*(x-1)^(m+2)))
private def enter (next : ℕ → ℕ → ℕ → Bool) (x n w : ℕ) : Bool :=
  Nat.ble (2*n) w || w%27 == 0 || w%19 == 0 || w%23 == 0 || w%21 == 0 ||
    next x n w
private def grow (m lim : ℕ) (skip : ℕ → Bool) (next : ℕ → ℕ → ℕ → Bool) (last n w : ℕ) : Bool :=
  cutAt n w m lim &&
    walk (cutAt n w m) (fun x => Nat.ble (x+1) (last+2) || skip x ||
      walk (fun e => Nat.ble (10^21) (n*x^e*x^(m+1)))
        (fun e => enter next x (n*x^e) (w*sigmaPE x e)) indices)
    (choices lim)
private def stageR (q a w : ℕ) : Bool :=
  Nat.ble (10^21*(2*a-w)^2) (a*w^2) || grow 0 2000 (fun _ => false) finish q a w
private def stageQ := grow 1 430 (fun _ => false) stageR
private def stageP := grow 2 180 (fun _ => false) stageQ
private def covered (u x : ℕ) : Bool :=
  x == 43 || x == 47 || (u == 1 && Nat.ble 53 x) || Nat.ble 63 x
private def stageX (u v y : ℕ) := enter (grow 3 140 (covered u) stageP) 35
  (6561*7^u*19^v*23^y) (9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y)
private def row (u : ℕ) : Bool :=
  [1,2,3,4,5].all fun v => [1,2,3,4,5].all (stageX u v)
private def mask : List ℕ → ℕ
  | [] => 1
  | d :: l => mask l ||| (mask l <<< d)
private def ordered (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d :: l => Nat.blt d b && (A % d == 0) && ordered A d l
private def central (l : List ℕ) (s : ℕ) : Bool :=
  let ones := 2 ^ (s - 91) - 1
  ((mask l >>> 46) &&& ones) == ones
private def spans : List ℕ → ℕ → Bool
  | [], _ => false
  | d :: l, s =>
    if d ≤ 800 then central (d :: l) s
    else Nat.ble (d + 91) (s - d) && spans l (s - d)
private def Reach (l : List ℕ) (t : ℕ) : Prop :=
  ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = t
private def Paid (a t : ℕ) : Prop :=
  ∃ s ⊆ a.properDivisors, ∑ d ∈ s, d = t
private def Full (a : ℕ) : Prop := ∀ t, 46 ≤ t → 10 * t ≤ 5 * a → Paid a t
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
    (hl : 46 ≤ t) (hu : t + 46 ≤ l.sum) : Reach l t := by
  unfold central at h
  rw [beq_iff_eq] at h
  have hb := congrArg (fun x : ℕ => x.testBit (t - 46)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show t - 46 < l.sum - 91 by omega, decide_true, Bool.and_true,
    show 46 + (t - 46) = t by omega] at hb
  exact ofMask hn t hb
private lemma ofSpans {l : List ℕ} (hn : l.Nodup) (h : spans l l.sum = true)
    (t : ℕ) (hl : 46 ≤ t) (hu : t + 46 ≤ l.sum) : Reach l t := by
  induction l generalizing t with
  | nil => simp at hu
  | cons x xs ih =>
    rw [spans] at h
    split at h
    · exact ofCentral hn h hl hu
    · rw [Bool.and_eq_true, Nat.ble_eq, List.sum_cons, Nat.add_sub_cancel_left] at h
      rw [List.sum_cons] at hu
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
      by_cases hz : t + 46 ≤ xs.sum
      · exact skip (ih hxs h.2 t hl hz)
      · exact addHead hx (ih hxs h.2 (t-x) (by omega) (by omega)) (by omega)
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
private lemma extend {a q : ℕ} (ha : 0 < a) (hp : q.Prime) (hna : ¬ q ∣ a)
    (cap : 460 * (q+1) ≤ 5*a) (base : Full a) (j : ℕ) : Full (a * q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro t hl ht
    have hq := hp.pos
    have hB : 0 < a * q^j := by positivity
    have he : a * q^(j+1) = q * (a * q^j) := by ring
    rw [he] at ht ⊢
    obtain ⟨x,y,hxy,hx,hx',hy⟩ : ∃ x y : ℕ, t = x + q*y ∧ 46 ≤ x ∧
        10*x ≤ 5*a ∧ (y = 0 ∨ 46 ≤ y) := by
      by_cases h : t < 46 * (q+1)
      · exact ⟨t,0,by simp,hl,by omega,Or.inl rfl⟩
      · have hdm := Nat.div_add_mod (t-46) q
        have hm := Nat.mod_lt (t-46) hq
        refine ⟨46 + (t-46)%q, (t-46)/q, by omega, by omega, by omega, Or.inr ?_⟩
        exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have hyl : 10*y ≤ 5 * (a * q^j) := by
      apply Nat.le_of_mul_le_mul_left _ hq
      rw [show q * (10*y) = 10 * (q*y) by ring,
          show q * (5 * (a * q^j)) = 5 * (q * (a * q^j)) by ring]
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
private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a^b := by
  simpa using Nat.pow_le_pow_right ha h
private lemma sigma_bound {p a : ℕ} (h : a+1 ≤ p) (e : ℕ) :
    a * sigmaPE p e ≤ (a+1)*p^e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    have h' : a * sigmaPE p e ≤ p^(e+1) :=
      ih.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ h)
    rw [sigmaPE, Nat.mul_add, Nat.add_mul, one_mul]
    omega
private def seed : List ℕ :=
  [6690033, 2867157, 2230011, 1056321, 955719, 872613, 743337, 352107, 318573, 290871, 247779,
   150903, 124659, 117369, 106191, 96957, 82593, 50301, 45927, 41553, 39123, 35397, 32319,
   27531, 16767, 15309, 13851, 13041, 11799, 10773, 9177, 6561, 5589, 5103, 4617, 4347, 3933,
   3591, 3059, 2187, 1863, 1701, 1539, 1449, 1311, 1197, 729, 621, 567, 513, 483, 437, 399,
   243, 207, 189, 171, 161, 133, 81, 69, 63, 57, 27, 23, 21, 19, 9, 7, 3, 1]
private theorem seedFull : Full 20070099 := by
  have h : ordered 20070099 20070099 seed = true := by decide +kernel
  have hsum : seed.sum = 17719341 := by decide +kernel
  have hcover : spans seed seed.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 hcover t hl (by omega))
private theorem seedTiny {n t : ℕ} (hd : 20070099 ∣ n) (hn : 0 < n)
    (ht : t < 46) (hne : gap t = false) : Paid n t := by
  let l : List ℕ := [27, 23, 21, 19, 9, 7, 3, 1]
  have h : ordered 20070099 20070099 l = true := by decide +kernel
  have test : ∀ i : Fin 46, gap i.val = false → (mask l).testBit i.val = true :=
    by decide +kernel
  exact pay h hd hn (ofMask (ofOrdered h).1 t (test ⟨t,ht⟩ hne))
private def Pads (b q : ℕ) : Prop :=
  ∀ r < q, ∃ x ≤ 121, x % q = r ∧ Paid b x
private def padTest (b q : ℕ) (ds : List ℕ) : Bool :=
  ordered b b ds && (List.range q).all fun r =>
    (List.range 122).any fun x => x % q == r && (mask ds).testBit x
private lemma ofPadTest {b q : ℕ} {ds : List ℕ} (hb : 0 < b)
    (h : padTest b q ds = true) : Pads b q := by
  simp only [padTest, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    beq_iff_eq] at h
  intro r hr
  obtain ⟨x, hx, he, hbit⟩ := h.2 r hr
  exact ⟨x, by omega, he, pay h.1 (dvd_refl _) hb (ofMask (ofOrdered h.1).1 _ hbit)⟩
private lemma liftPaid {a n t : ℕ} (ha : a ∣ n) (hn : 0 < n) (ht : Paid a t) : Paid n t := by
  obtain ⟨s, h, hs⟩ := ht
  refine ⟨s, ?_, hs⟩
  intro d hd
  have h' := Nat.mem_properDivisors.mp (h hd)
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans h'.1 ha, h'.2.trans_le (Nat.le_of_dvd hn ha)⟩
private lemma padStep {a b q : ℕ} (ha : 20070099 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) : Full (q*a) := by
  intro t hl ht
  have hqp := hp.pos
  by_cases hsmall : t ≤ 2283
  · exact liftPaid (dvd_mul_left a q) (Nat.mul_pos hqp (by omega)) (base t hl (by omega))
  obtain ⟨x,hx,he,hpay⟩ := rep (t%q) (Nat.mod_lt t hqp)
  let y := (t-x)/q
  have heq : t = x + q*y := by
    have h1 := Nat.div_add_mod t q
    have h2 := Nat.div_add_mod x q
    have hm : (t-x)%q = 0 := by
      have h3 : q ∣ t-x := by
        rw [show t-x = q*(t/q)-q*(x/q) by omega, ← Nat.mul_sub]
        exact dvd_mul_right _ _
      exact Nat.mod_eq_zero_of_dvd h3
    have h3 := Nat.div_add_mod (t-x) q
    unfold y
    omega
  have hy : 46 ≤ y := (Nat.le_div_iff_mul_le hqp).mpr (by omega)
  have hy' : 10*y ≤ 5*a := by
    apply Nat.le_of_mul_le_mul_left _ hqp
    rw [show q*(10*y) = 10*(q*y) by ring, show q*(5*a) = 5*(q*a) by ring]
    omega
  obtain ⟨u,hu,hu'⟩ := hpay
  obtain ⟨v,hv,hv'⟩ := base y hy hy'
  obtain ⟨s,hsub,he'⟩ := combine hb hp hnd hd (by omega)
    (hu.trans Nat.properDivisors_subset_divisors) hv
  exact ⟨s,hsub,by rw [he',hu',hv',← heq]⟩
private lemma padPow {a b q : ℕ} (ha : 20070099 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a*q^k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a*q^k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a*q^(k+1) = q*(a*q^k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih
private def Ready (a : ℕ) : Prop := 20070099 ∣ a ∧ 0 < a ∧ Full a
private lemma readyPow {a b q : ℕ} (old : Ready a) (hb : 0 < b) (hd : b ∣ 20070099)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q) (k : ℕ) :
    Ready (a*q^k) :=
  ⟨dvd_trans old.1 (dvd_mul_right _ _), Nat.mul_pos old.2.1 (pow_pos hp.pos k),
    padPow (Nat.le_of_dvd old.2.1 old.1) hb (dvd_trans hd old.1) hp hq hnd rep old.2.2 k⟩
private theorem coreFull {u v y : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hy : 1 ≤ y) : Ready (6561*7^u*19^v*23^y) := by
  have r0 : Ready 20070099 := ⟨dvd_refl _, by decide, seedFull⟩
  have h7 : Pads 243 7 :=
    ofPadTest (ds := [81, 27, 9, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide) (by decide)
    h7 (u-1)
  have h19 : Pads 1701 19 :=
    ofPadTest (ds := [81, 63, 27, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide) (by decide)
    h19 (v-1)
  have h23 : Pads 1701 23 :=
    ofPadTest (ds := [81, 63, 27, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r3 := readyPow r2 (by decide) (by decide) (by decide) (by decide) (by decide)
    h23 (y-1)
  have he : 6561*7^u*19^v*23^y =
      20070099*7^(u-1)*19^(v-1)*23^(y-1) := by
    nth_rw 1 [show u = 1+(u-1) by omega]
    nth_rw 1 [show v = 1+(v-1) by omega]
    nth_rw 1 [show y = 1+(y-1) by omega]
    rw [pow_add, pow_add, pow_add]
    ring
  rw [he]
  exact r3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert1 : PLift (row 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert2 : PLift (row 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert3 : PLift (row 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert4 : PLift (row 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert5 : PLift (row 5 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert6 : PLift (row 6 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert7 : PLift (row 7 = true) := ⟨by decide +kernel⟩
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
private lemma stageOK {u v y : ℕ}
    (hu : 1 ≤ u) (hu' : u ≤ 7) (hv : 1 ≤ v) (hv' : v ≤ 5)
    (hy : 1 ≤ y) (hy' : y ≤ 5) :
    stageX u v y = true := by
  have hr : row u = true := by
    rcases (show u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact cert1.down
    · exact cert2.down
    · exact cert3.down
    · exact cert4.down
    · exact cert5.down
    · exact cert6.down
    · exact cert7.down
  simp only [row, List.all_eq_true] at hr
  exact hr v (by simp; omega) y (by simp; omega)
private def Needed (n w : ℕ) : Prop :=
  w < 2*n ∧ ¬ 27 ∣ w ∧ ¬ 19 ∣ w ∧ ¬ 23 ∣ w ∧ ¬ 21 ∣ w
private lemma neededDown {n w p e : ℕ} (h : Needed (n*p^e) (w*sigmaPE p e)) : Needed n w := by
  refine ⟨?_, fun d => h.2.1 (dvd_mul_of_dvd_left d _),
    fun d => h.2.2.1 (dvd_mul_of_dvd_left d _), fun d => h.2.2.2.1 (dvd_mul_of_dvd_left d _),
    fun d => h.2.2.2.2 (dvd_mul_of_dvd_left d _)⟩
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
  simp only [enter, Bool.or_eq_true, Nat.ble_eq, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero] at h
  rcases need with ⟨h1,h2,h3,h4,h5⟩
  exact h.resolve_left (by have hh := not_le_of_gt h1; tauto)
private lemma choice {p lim : ℕ} (pp : p.Prime) (hp : 37 ≤ p) (hl : p < lim) :
    p ∈ choices lim := by
  have rem (d : ℕ) (h1 : 1 < d) (h2 : d < 37) : p % d ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hl, ?_⟩
  simp only [eligible, Bool.and_eq_true, Nat.ble_eq, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨hp,rem 2 (by decide) (by decide)⟩,rem 3 (by decide) (by decide)⟩,
    rem 5 (by decide) (by decide)⟩,rem 7 (by decide) (by decide)⟩,
    rem 11 (by decide) (by decide)⟩,rem 13 (by decide) (by decide)⟩
private lemma growOK {m lim last n w p e : ℕ} {skip : ℕ → Bool}
    {next : ℕ → ℕ → ℕ → Bool}
    (pp : p.Prime) (hp : last+2 ≤ p) (hp' : 37 ≤ p)
    (he : 1 ≤ e) (he' : e ≤ 4)
    (fresh : skip p = false)
    (bound : n*p^e*p^(m+1) < 10^21)
    (need : Needed (n*p^e) (w*sigmaPE p e))
    (ab : ∀ x, 1 < x → x ≤ p → 2*n*(x-1)^(m+2) < w*x^(m+2))
    (h : grow m lim skip next last n w = true) :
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
    Bool.false_or, fresh, Bool.false_or] at top
  have im : e ∈ indices := by simp [indices]; omega
  have step := walkOK (by decide +kernel : indices.Pairwise (· ≤ ·)) im
    (cut := fun d => Nat.ble (10^21) (n*p^d*p^(m+1)))
    (fun d hd => bleFalse.mpr <| lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pp.pos hd))) bound) top
  exact enterOK need step
private def value (f p q r s u v y z i j k l : ℕ) :=
  6561*7^u*19^v*23^y*f^z*p^i*q^j*r^k*s^l
private def total (f p q r s u v y z i j k l : ℕ) :=
  9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE f z*
    sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l
private lemma limits {f p q r s u v y z i j k l : ℕ}
    (hf : 37 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value f p q r s u v y z i j k l < total f p q r s u v y z i j k l) :
    10 * (total f p q r s u v y z i j k l - 2 * value f p q r s u v y z i j k l) ≤
      5 * value f p q r s u v y z i j k l := by
  have hr' :
      6561*6*18*22*36^5 * total f p q r s u v y z i j k l ≤
      9841*7*19*23*37^5 * value f p q r s u v y z i j k l := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (6561*9841)
        (sigma_bound (p := 7) (a := 6) (by decide) u))
        (sigma_bound (p := 19) (a := 18) (by decide) v))
        (sigma_bound (p := 23) (a := 22) (by decide) y))
        (sigma_bound (p := f) (a := 36) (by omega) z))
        (sigma_bound (p := p) (a := 36) (by omega) i))
        (sigma_bound (p := q) (a := 36) (by omega) j))
        (sigma_bound (p := r) (a := 36) (by omega) k))
        (sigma_bound (p := s) (a := 36) (by omega) l))
    unfold value total
    convert h using 1 <;> ring
  norm_num at hr'
  omega
private lemma estimateF {n w f p q r s z i j k l x : ℕ} (hx : 1 < x)
    (hf : x ≤ f) (hp : x ≤ p) (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*f^z*p^i*q^j*r^k*s^l) < w*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^5 < w*x^5 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (sigma_bound (a := x-1) (p := f) (by omega) z)
      (sigma_bound (a := x-1) (p := p) (by omega) i))
      (sigma_bound (a := x-1) (p := q) (by omega) j))
      (sigma_bound (a := x-1) (p := r) (by omega) k))
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^5)
  apply Nat.lt_of_mul_lt_mul_right (a := f^z*p^i*q^j*r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^5 * (w*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring
private lemma estimateP {n w p q r s i j k l x : ℕ} (hx : 1 < x)
    (hp : x ≤ p) (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*p^i*q^j*r^k*s^l) < w*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^4 < w*x^4 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (sigma_bound (a := x-1) (p := p) (by omega) i)
      (sigma_bound (a := x-1) (p := q) (by omega) j))
      (sigma_bound (a := x-1) (p := r) (by omega) k))
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^4)
  apply Nat.lt_of_mul_lt_mul_right (a := p^i*q^j*r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^4 * (w*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring
private lemma estimateQ {n w q r s j k l x : ℕ} (hx : 1 < x)
    (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*q^j*r^k*s^l) < w*sigmaPE q j*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^3 < w*x^3 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul
      (sigma_bound (a := x-1) (p := q) (by omega) j)
      (sigma_bound (a := x-1) (p := r) (by omega) k))
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^3)
  apply Nat.lt_of_mul_lt_mul_right (a := q^j*r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^3 * (w*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring
private lemma estimateR {n w r s k l x : ℕ} (hx : 1 < x)
    (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*r^k*s^l) < w*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^2 < w*x^2 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul
      (sigma_bound (a := x-1) (p := r) (by omega) k)
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^2)
  apply Nat.lt_of_mul_lt_mul_right (a := r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^2 * (w*sigmaPE r k*sigmaPE s l) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring
private lemma estimateS {n w s l x : ℕ} (hx : 1 < x)
    (hs : x ≤ s)
    (hab : 2*(n*s^l) < w*sigmaPE s l) :
    2*n*(x-1)^1 < w*x^1 := by
  have hx' : 0 < x-1 := by omega
  have bound := (sigma_bound (a := x-1) (p := s) (by omega) l)
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^1)
  apply Nat.lt_of_mul_lt_mul_right (a := s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^1 * (w*sigmaPE s l) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring
private lemma sizes {f p q r s u v y z i j k l : ℕ}
    (hf : 37 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value f p q r s u v y z i j k l < 10^21) :
    u ≤ 7 ∧ v ≤ 5 ∧ y ≤ 5 ∧ z ≤ 4 ∧ i ≤ 4 ∧ j ≤ 4 ∧ k ≤ 4 := by
  have hU : 7 ≤ 7^u := grows (by decide) hu
  have hV : 19 ≤ 19^v := grows (by decide) hv
  have hY : 23 ≤ 23^y := grows (by decide) hy
  have hZ : 37 ≤ f^z := le_trans hf (grows (by omega) hz)
  have hI : 37 ≤ p^i := le_trans (by omega) (grows (by omega) hi)
  have hJ : 37 ≤ q^j := le_trans (by omega) (grows (by omega) hj)
  have hK : 37 ≤ r^k := le_trans (by omega) (grows (by omega) hk)
  have hL : 37 ≤ s^l := le_trans (by omega) (grows (by omega) hl)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! h
    have hx : 7^8 ≤ 7^u := Nat.pow_le_pow_right (by decide) h
    have hh : 6561*7^8*19*23*37*37*37*37*37 ≤ value f p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hx) hV) hY) hZ) hI) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 19^6 ≤ 19^v := Nat.pow_le_pow_right (by decide) h
    have hh : 6561*7*19^6*23*37*37*37*37*37 ≤ value f p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hx) hY) hZ) hI) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 23^6 ≤ 23^y := Nat.pow_le_pow_right (by decide) h
    have hh : 6561*7*19*23^6*37*37*37*37*37 ≤ value f p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hx) hZ) hI) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 37^5 ≤ f^z :=
      le_trans (Nat.pow_le_pow_left hf _) (Nat.pow_le_pow_right (by omega) h)
    have hh : 6561*7*19*23*37^5*37*37*37*37 ≤ value f p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hY) hx) hI) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 37^5 ≤ p^i :=
      le_trans (Nat.pow_le_pow_left (by omega : 37 ≤ p) _) (Nat.pow_le_pow_right (by omega) h)
    have hh : 6561*7*19*23*37*37^5*37*37*37 ≤ value f p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hY) hZ) hx) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 37^5 ≤ q^j :=
      le_trans (Nat.pow_le_pow_left (by omega : 37 ≤ q) _) (Nat.pow_le_pow_right (by omega) h)
    have hh : 6561*7*19*23*37*37*37^5*37*37 ≤ value f p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hY) hZ) hI) hx) hK) hL)
    omega
  · by_contra! h
    have hx : 37^5 ≤ r^k :=
      le_trans (Nat.pow_le_pow_left (by omega : 37 ≤ r) _) (Nat.pow_le_pow_right (by omega) h)
    have hh : 6561*7*19*23*37*37*37*37^5*37 ≤ value f p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hY) hZ) hI) hJ) hx) hL)
    omega
private lemma pairRoom {a w p e : ℕ} (hp : 0 < p) (he : 1 ≤ e)
    (bound : a*p^e*p < 10^21) (hw : w*sigmaPE p e < 2*(a*p^e)) :
    a*w^2 < 10^21*(2*a-w)^2 := by
  obtain ⟨k,rfl⟩ : ∃ k, e = k+1 := ⟨e-1,by omega⟩
  have low : p^k ≤ sigmaPE p k := by
    cases k with
    | zero => simp [sigmaPE]
    | succ k => rw [sigmaPE]; omega
  have lt : w < (2*a-w)*p := by
    have low' : w*(p^k+p^(k+1)) < 2*(a*p^(k+1)) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right low _))
        (by simpa only [sigmaPE] using hw)
    have h : w+w*p < 2*a*p := by
      apply Nat.lt_of_mul_lt_mul_right (a := p^k)
      convert low' using 1 <;> ring
    rw [Nat.sub_mul]
    omega
  have hb : a*p^2 < 10^21 := by
    rw [sq, ← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (grows hp
      (by omega : 1 ≤ k+1)))) bound
  have hpos : 0 < 2*a-w := by
    by_contra! hn
    rw [show 2*a-w = 0 by omega, Nat.zero_mul] at lt
    omega
  calc
    _ ≤ a*((2*a-w)*p)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lt.le _)
    _ = a*p^2*(2*a-w)^2 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right hb (by positivity)
private def prefixN (f p q r u v y z i j k : ℕ) :=
  6561*7^u*19^v*23^y*f^z*p^i*q^j*r^k
private def prefixW (f p q r u v y z i j k : ℕ) :=
  9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k
private lemma checked {f p q r s u v y z i j k l : ℕ}
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hf : 37 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hleft : covered u f = false)
    (bound : value f p q r s u v y z i j k l < 10^21)
    (hab : 2 * value f p q r s u v y z i j k l < total f p q r s u v y z i j k l)
    (need : Needed (prefixN f p q r u v y z i j k) (prefixW f p q r u v y z i j k)) :
    finish r (prefixN f p q r u v y z i j k) (prefixW f p q r u v y z i j k) = true := by
  obtain ⟨hu',hv',hy',hz',hi',hj',hk'⟩ := sizes hf hp hq hr hs hu hv hy hz hi hj hk hl bound
  have pi := grows (by omega : 0 < p) hi
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have sl := grows (by omega : 0 < s) hl
  let a := 6561*7^u*19^v*23^y*f^z
  let b := 9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE f z
  have dQ : Needed (a*p^i*q^j) (b*sigmaPE p i*sigmaPE q j) :=
    neededDown (p := r) (e := k) need
  have dP := neededDown dQ
  have dB := neededDown dP
  have dF := neededDown (p := f) (e := z) dB
  have sF := enterOK (x := 35) (next := grow 3 140 (covered u) stageP) dF
    (stageOK hu hu' hv hv' hy hy')
  have bF : a*f^(3+1) < 10^21 := calc
    _ = a*f*f*f*f := by ring
    _ ≤ a*p^i*q^j*r^k*s^l := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
        (by omega)) (by omega)) (by omega)
    _ < _ := bound
  have sB := growOK (m := 3) (lim := 140) (skip := covered u)
    (next := stageP) pf hf hf hz hz'
    hleft bF dB (fun x h1 hx =>
      estimateF h1 hx (by omega) (by omega) (by omega) (by omega) hab) sF
  have bP : a*p^i*p^(2+1) < 10^21 := calc
    _ = a*p^i*p*p*p := by ring
    _ ≤ a*p^i*q^j*r^k*s^l := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) (by omega)
    _ < _ := bound
  have cP := growOK (m := 2) (lim := 180) (skip := fun _ => false)
    (next := stageQ) pp hp (by omega) hi hi'
    rfl bP dP (fun x h1 hx =>
      estimateP h1 hx (by omega) (by omega) (by omega) hab) sB
  have bQ : a*p^i*q^j*q^(1+1) < 10^21 := calc
    _ = a*p^i*q^j*q*q := by ring
    _ ≤ a*p^i*q^j*r^k*s^l := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ < _ := bound
  have cQ := growOK (m := 1) (lim := 430) (skip := fun _ => false)
    (next := stageR) pq hq (by omega) hj hj'
    rfl bQ dQ
    (fun x h1 hx => estimateQ h1 hx (by omega) (by omega) hab) cP
  have bR : a*p^i*q^j*r^k*r^(0+1) < 10^21 := by
    rw [pow_one]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : r ≤ s^l)) bound
  have ok := pairRoom (a := a*p^i*q^j) (w := b*sigmaPE p i*sigmaPE q j)
    (by omega : 0 < r) hk (by simpa only [zero_add, pow_one] using bR) need.1
  unfold stageR at cQ
  rw [bleFalse.mpr ok, Bool.false_or] at cQ
  exact growOK (m := 0) (lim := 2000) (skip := fun _ => false)
    (next := finish) pr hr (by omega) hk hk'
    rfl bR need
    (fun x h1 hx => estimateR h1 hx (by omega) hab) cQ
private lemma caps {a p q r s i j k l : ℕ}
    (ha : 17000000 ≤ a)
    (hp : 37 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : a*p^i*q^j*r^k*s^l < 10^21) :
    460*(p+1) ≤ 5*a ∧ 460*(q+1) ≤ 5*(a*p^i) ∧
    460*(r+1) ≤ 5*(a*p^i*q^j) ∧ 460*(s+1) ≤ 5*(a*p^i*q^j*r^k) := by
  have pi := grows (by omega : 0 < p) hi
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have sl := grows (by omega : 0 < s) hl
  have b : 600000000 ≤ a*p^i := le_trans (by decide : 600000000 ≤ 17000000*37)
    (Nat.mul_le_mul ha (by omega))
  have c : 22000000000 ≤ a*p^i*q^j := le_trans (by decide : 22000000000 ≤ 600000000*37)
    (Nat.mul_le_mul b (by omega))
  have d : 800000000000 ≤ a*p^i*q^j*r^k :=
    le_trans (by decide : 800000000000 ≤ 22000000000*37) (Nat.mul_le_mul c (by omega))
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    have hx : 17000000*4000*4000*4000*4000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul ha (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 600000000*14000*14000*14000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 22000000000*230000*230000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul c (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 800000000000*1300000000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul d (by omega)
    omega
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
private lemma lastSquare {a w s e t h : ℕ} (hs : 37 ≤ s)
    (hw : 45 < w) (hh : h+w = 2*a) (ht : t ≤ 45)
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
  have high : t < s^2 := lt_of_lt_of_le (by omega : t < 37^2)
    (Nat.pow_le_pow_left hs 2)
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt high] at congr
  rw [div, show 2+(s-1)=1+s by omega, show 1+(s-1)=s by omega]
  exact congr
private lemma lastStage {a w r s l : ℕ}
    (hd : 20070099 ∣ a) (hr : 37 ≤ r) (hs : r+2 ≤ s) (hl : 1 ≤ l)
    (cap : 460*(s+1) ≤ 5*a) (hw : w < 2*a) (hab : 2*(a*s^l) < w*sigmaPE s l)
    (test : Needed a w → finish r a w = true) :
    gap (w*sigmaPE s l - 2*(a*s^l)) = false := by
  by_contra! bad
  let t := w*sigmaPE s l - 2*(a*s^l)
  have hg : gap t = true := by simpa [t] using bad
  have hv : t = 2 ∨ t = 5 ∨ t = 6 ∨ t = 14 ∨ t = 15 ∨ t = 18 := by simpa only [gap, Bool.or_eq_true, beq_iff_eq, or_assoc] using hg
  have ht : t ≤ 45 := by omega
  have he : w*sigmaPE s l = 2*(a*s^l)+t := by unfold t; omega
  let h := 2*a-w
  have hh : h+w = 2*a := by unfold h; omega
  have hi := estimateS (x := s) (by omega) (le_refl s) hab
  rw [pow_one, pow_one, Nat.mul_sub, Nat.mul_one] at hi
  have upper : h*s < 2*a := by unfold h; rw [Nat.sub_mul]; omega
  have hs' : h*(r+1) < w := by
    have ht := Nat.mul_le_mul_left h (show r+1+1 ≤ s by omega)
    rw [Nat.mul_add, Nat.mul_one] at ht
    omega
  have exclude {d : ℕ} (h1 : d ∣ 20070099) (h2 : ¬ d ∣ t) : ¬ d ∣ w := by
    intro h3
    exact h2 (Nat.dvd_sub (dvd_mul_of_dvd_left h3 _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_trans h1 hd) _) _))
  have info := test ⟨hw,exclude (by decide) (by omega),exclude (by decide) (by omega),
    exclude (by decide) (by omega),exclude (by decide) (by omega)⟩
  simp only [finish, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at info
  obtain ⟨one,many⟩ := info.resolve_left (not_le_of_gt hs')
  have hw' : 45 < w := by
    have hx := estimateS (x := 2) (by decide) (by omega) hab
    norm_num at hx
    omega
  rcases l with _ | _ | e
  · omega
  · have e1 : w = h*s+t := by
      simp [sigmaPE, Nat.mul_add] at he
      rw [show 2*(a*s) = 2*a*s by ring] at he
      unfold h
      rw [Nat.sub_mul]
      omega
    have high : t < h := by
      by_contra! hx
      have h1 := Nat.mul_le_mul_right s hx
      have h2 := Nat.mul_le_mul_right s ht
      omega
    have modEq : w%h = t := by
      nth_rw 1 [e1]
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt high]
    change gap (w%h) = false at one
    rw [modEq, hg] at one
    contradiction
  · have modEq := lastSquare (a := a) (h := h) (s := s) (by omega) hw' hh ht he upper
    change gap ((w*(2+w/h))%((1+w/h)^2)) = false at many
    rw [modEq, hg] at many
    contradiction
private lemma lowDef {n a : ℕ} (ha : 0 < a) (hd : a ∣ n) (hlt : a < n)
    (proper : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∑ d ∈ a.divisors, d < 2*a := by
  have h : ∑ d ∈ a.properDivisors, d < a :=
    proper a (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)
  rw [← Nat.insert_self_properDivisors ha.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega
private lemma noFixed {p u v y : ℕ} (pp : p.Prime) (hp : 37 ≤ p) :
    ¬ p ∣ 6561*7^u*19^v*23^y :=
  ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp
    (ndvd_pow (p := 3) (e := 8) pp (by decide) (by omega))
    (ndvd_pow pp (by decide) (by omega))) (ndvd_pow pp (by decide) (by omega)))
    (ndvd_pow pp (by decide) (by omega))
private lemma noBase {p f u v y z : ℕ} (pf : f.Prime) (hf : 37 ≤ f)
    (pp : p.Prime) (hp : f+2 ≤ p) :
    ¬ p ∣ 6561*7^u*19^v*23^y*f^z :=
  ndvd_mul2 pp (noFixed pp (by omega)) (ndvd_pow pp pf (by omega))
private lemma sig6561 : ∑ d ∈ (6561 : ℕ).divisors, d = 9841 := by
  exact (sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 3) 8).trans (by decide)
private lemma sigBase (u v y : ℕ) :
    ∑ d ∈ (6561*7^u*19^v*23^y).divisors, d =
      9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y := by
  have p7 : Nat.Prime 7 := by decide
  have p19 : Nat.Prime 19 := by decide
  have p23 : Nat.Prime 23 := by decide
  have h19 : ¬ 19 ∣ 6561*7^u :=
    ndvd_mul2 p19 (by decide) (ndvd_pow p19 p7 (by decide))
  have h23 : ¬ 23 ∣ 6561*7^u*19^v :=
    ndvd_mul2 p23 (ndvd_mul2 p23 (by decide) (ndvd_pow p23 p7 (by decide)))
      (ndvd_pow p23 p19 (by decide))
  rw [sig_mul_pow p23 h23, sig_mul_pow p19 h19,
    sig_mul_pow p7 (by decide), sig6561]
theorem notWeird {f p q r s u v y z i j k l : ℕ}
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hf : 37 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hleft : covered u f = false)
    (bound : value f p q r s u v y z i j k l < 10^21)
    (hw : (value f p q r s u v y z i j k l).Weird)
    (proper : ∀ d ∈ (value f p q r s u v y z i j k l).properDivisors, d.Deficient) : False := by
  have hnf := noFixed (u := u) (v := v) (y := y) pf hf
  have hnp := noBase (u := u) (v := v) (y := y) (z := z) pf hf pp (by omega)
  have hnq : ¬ q ∣ 6561*7^u*19^v*23^y*f^z*p^i :=
    ndvd_mul2 pq (noBase pf hf pq (by omega)) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ 6561*7^u*19^v*23^y*f^z*p^i*q^j :=
    ndvd_mul2 pr (ndvd_mul2 pr (noBase pf hf pr (by omega)) (ndvd_pow pr pp (by omega)))
      (ndvd_pow pr pq (by omega))
  have hns : ¬ s ∣ 6561*7^u*19^v*23^y*f^z*p^i*q^j*r^k :=
    ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (noBase pf hf ps (by omega))
      (ndvd_pow ps pp (by omega))) (ndvd_pow ps pq (by omega))) (ndvd_pow ps pr (by omega))
  let n := value f p q r s u v y z i j k l
  let w := total f p q r s u v y z i j k l
  let a := prefixN f p q r u v y z i j k
  let b := prefixW f p q r u v y z i j k
  have hpre : ∑ d ∈ a.divisors, d = b := by
    unfold a b prefixN prefixW
    rw [sig_mul_pow pr hnr, sig_mul_pow pq hnq, sig_mul_pow pp hnp, sig_mul_pow pf hnf, sigBase]
  have hsig : ∑ d ∈ n.divisors, d = w := by
    change ∑ d ∈ (a*s^l).divisors, d = b*sigmaPE s l
    rw [sig_mul_pow (A := a) ps hns, hpre]
  have hf1 := pf.pos
  have hp1 := pp.pos
  have hq1 := pq.pos
  have hr1 := pr.pos
  have hs1 := ps.pos
  have hn : 0 < n := by unfold n value; positivity
  have hab : 2*n < w := by
    have ha : n < ∑ d ∈ n.properDivisors, d := hw.1
    rw [← hsig, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert
      Nat.self_notMem_properDivisors]
    omega
  obtain ⟨hfixed,hzero,h0⟩ := coreFull hu hv hy
  have before : 6561*7^u*19^v*23^y*f^z*p^i*q^j*r^k < 10^21 := by
    apply lt_of_le_of_lt _ bound
    change _ ≤ _*s^l
    exact Nat.le_mul_of_pos_right _ (pow_pos hs1 _)
  have baseLow := Nat.le_of_dvd hzero hfixed
  have cf := (caps (le_trans (by decide : 17000000 ≤ 20070099) baseLow)
    (by omega : 37 ≤ f) hp hq hr hz hi hj hk before).1
  have hB := extend hzero pf hnf cf h0 z
  have hbase : 20070099 ∣ 6561*7^u*19^v*23^y*f^z :=
    dvd_trans hfixed (dvd_mul_right _ _)
  have hpos : 0 < 6561*7^u*19^v*23^y*f^z := by positivity
  have hb := Nat.le_of_dvd hpos hbase
  obtain ⟨cp,cq,cr,cs⟩ := caps (le_trans (by decide : 17000000 ≤ 20070099) hb)
    (by omega : 37 ≤ p) hq hr hs hi hj hk hl bound
  have hpay : Paid n (w-2*n) := by
    by_cases tiny : w-2*n < 46
    · have hcheck := checked pf pp pq pr hf hp hq hr hs hu hv hy hz hi hj hk hl hleft bound hab
      have ha : 0 < a := by unfold a prefixN; positivity
      have hda : 20070099 ∣ a := dvd_trans (dvd_trans (dvd_trans hbase
        (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
      have han : a ∣ n := dvd_mul_right _ _
      have hlt : a < n := calc
        _ = a*1 := (Nat.mul_one _).symm
        _ < a*s^l := Nat.mul_lt_mul_of_pos_left
          (lt_of_lt_of_le (by omega : 1 < s) (grows hs1 hl)) ha
      have hw' := lowDef ha han hlt proper
      rw [hpre] at hw'
      have gapOK := lastStage hda (by omega : 37 ≤ r) hs hl cs hw' hab hcheck
      exact seedTiny (dvd_trans hda han) hn tiny gapOK
    · have cap := limits hf hp hq hr hs hab
      have fP := extend hpos pp hnp cp hB i
      have fQ := extend (by positivity) pq hnq cq fP j
      have fR := extend (by positivity) pr hnr cr fQ k
      exact extend (by positivity) ps hns cs fR l (w-2*n) (by omega) cap
  obtain ⟨T,ht,he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) ht (by rw [hsig]; exact he))
end FiveLarger4778
theorem sub_H1 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H3_R1_H2_R1.H1
  intro closes known xs ys hm hpair
  obtain ⟨known43,known47,known53,known63⟩ := known
  obtain ⟨hx, hy, hlen⟩ := hm
  rcases xs with _ | ⟨⟨a,b⟩, _ | ⟨⟨c,u⟩, _ | ⟨⟨d,v⟩, _ | ⟨⟨e,y⟩, _ | ⟨g,gs⟩⟩⟩⟩⟩ <;>
    simp at hx
  obtain ⟨⟨-, rfl, -, hb⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hy'⟩⟩ := hx
  subst b
  rcases ys with _ | ⟨⟨f,z⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨g,gs⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hf, hf2, pf, oddf, hz, rest⟩ := hy
  by_cases e43 : f = 43
  · subst f
    exact known43 [(3,8),(7,u),(19,v),(23,y),(43,z)] [(p,i),(q,j),(r,k),(s,l)]
      ⟨by norm_num; omega,rest,rfl⟩ hpair
  by_cases e47 : f = 47
  · subst f
    exact known47 [(3,8),(7,u),(19,v),(23,y),(47,z)] [(p,i),(q,j),(r,k),(s,l)]
      ⟨by norm_num; omega,rest,rfl⟩ hpair
  by_cases e53 : u = 1 ∧ 53 ≤ f
  · exact known53 [(3,8),(7,u),(19,v),(23,y)] [(f,z),(p,i),(q,j),(r,k),(s,l)]
      ⟨by norm_num; omega,⟨e53.2,hf2,pf,oddf,hz,rest⟩,rfl⟩ hpair
  by_cases e63 : 63 ≤ f
  · exact known63 [(3,8),(7,u),(19,v),(23,y)] [(f,z),(p,i),(q,j),(r,k),(s,l)]
      ⟨by norm_num; omega,⟨e63,hf2,pf,oddf,hz,rest⟩,rfl⟩ hpair
  have hleft : FiveLarger4778.covered u f = false := by
    simp only [FiveLarger4778.covered, ← Bool.not_eq_true, Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]
    omega
  have hlow : 37 ≤ f := by
    by_contra! h
    have test : ∀ m : Fin 37, 33 ≤ m.val → ¬ m.val.Prime := by decide +kernel
    exact test ⟨f,h⟩ hf pf
  obtain ⟨hp, -, pp, -, hi, ⟨hq, -, pq, -, hj, ⟨hr, -, pr, -, hk, ⟨hs, -, ps, -, hl, -⟩⟩⟩⟩ := rest
  suffices h : ∀ N : ℕ, N = FiveLarger4778.value f p q r s u v y z i j k l →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [FiveLarger4778.value, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hw hprop
  exact FiveLarger4778.notWeird pf pp pq pr ps hlow hp hq hr hs hu hv hy' hz hi hj hk hl hleft hN hw hprop
end
section
section
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 8, true), (7, 1, false), (19, 1, false), (23, 1, false), (43, 1, false)] 45 4 (10 ^ 21)
def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 8, true), (7, 1, false), (19, 1, false), (23, 1, false), (47, 1, false)] 49 4 (10 ^ 21)
theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩
end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
end
section
namespace PrimeTail2593
private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)
private def walk (cut test : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | p :: l => cut p || (test p && walk cut test l)
private def gap (x : ℕ) : Bool := x == 2 || x == 5 || x == 6 || x == 14 || x == 15 || x == 18
private def finish (r n w : ℕ) : Bool :=
  let h := 2*n-w
  Nat.ble w (h*(r+1)) ||
    (!gap (w%h) && !gap ((w*(2+w/h))%((1+w/h)^2)))
private def eligible (x : ℕ) : Bool :=
  Nat.ble 47 x && x%2 != 0 && x%3 != 0 && x%5 != 0 && x%7 != 0 && x%11 != 0 && x%13 != 0
private def choices (lim : ℕ) : List ℕ := (List.range lim).filter eligible
private def indices : List ℕ := [1,2,3,4]
private def cutAt (n w m x : ℕ) : Bool :=
  Nat.ble (10^21) (n*x^(m+2)) ||
    (Nat.blt 1 x && Nat.ble (w*x^(m+2)) (2*n*(x-1)^(m+2)))
private def enter (next : ℕ → ℕ → ℕ → Bool) (x n w : ℕ) : Bool :=
  Nat.ble (2*n) w || w%27 == 0 || w%19 == 0 || w%23 == 0 || w%43 == 0 || w%21 == 0 ||
    next x n w
private def grow (m lim : ℕ) (next : ℕ → ℕ → ℕ → Bool) (last n w : ℕ) : Bool :=
  cutAt n w m lim &&
    walk (cutAt n w m) (fun x => Nat.ble (x+1) (last+2) ||
      walk (fun e => Nat.ble (10^21) (n*x^e*x^(m+1)))
        (fun e => enter next x (n*x^e) (w*sigmaPE x e)) indices)
    (choices lim)
private def stageR (q a w : ℕ) : Bool :=
  Nat.ble (10^21*(2*a-w)^2) (a*w^2) || grow 0 1950 finish q a w
private def stageQ := grow 1 745 stageR
private def stageP (u v y z : ℕ) := enter (grow 2 245 stageQ) 45
  (6561*7^u*19^v*23^y*43^z) (9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE 43 z)
private def row (u : ℕ) : Bool :=
  [1,2,3,4,5].all fun v => [1,2,3,4].all fun y => [1,2,3,4].all (stageP u v y)
private def mask : List ℕ → ℕ
  | [] => 1
  | d :: l => mask l ||| (mask l <<< d)
private def ordered (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d :: l => Nat.blt d b && (A % d == 0) && ordered A d l
private def central (l : List ℕ) (s : ℕ) : Bool :=
  let ones := 2 ^ (s - 91) - 1
  ((mask l >>> 46) &&& ones) == ones
private def spans : List ℕ → ℕ → Bool
  | [], _ => false
  | d :: l, s =>
    if d ≤ 800 then central (d :: l) s
    else Nat.ble (d + 91) (s - d) && spans l (s - d)
private def Reach (l : List ℕ) (t : ℕ) : Prop :=
  ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = t
private def Paid (a t : ℕ) : Prop :=
  ∃ s ⊆ a.properDivisors, ∑ d ∈ s, d = t
private def Full (a : ℕ) : Prop := ∀ t, 46 ≤ t → 10 * t ≤ 5 * a → Paid a t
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
    (hl : 46 ≤ t) (hu : t + 46 ≤ l.sum) : Reach l t := by
  unfold central at h
  rw [beq_iff_eq] at h
  have hb := congrArg (fun x : ℕ => x.testBit (t - 46)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show t - 46 < l.sum - 91 by omega, decide_true, Bool.and_true,
    show 46 + (t - 46) = t by omega] at hb
  exact ofMask hn t hb
private lemma ofSpans {l : List ℕ} (hn : l.Nodup) (h : spans l l.sum = true)
    (t : ℕ) (hl : 46 ≤ t) (hu : t + 46 ≤ l.sum) : Reach l t := by
  induction l generalizing t with
  | nil => simp at hu
  | cons x xs ih =>
    rw [spans] at h
    split at h
    · exact ofCentral hn h hl hu
    · rw [Bool.and_eq_true, Nat.ble_eq, List.sum_cons, Nat.add_sub_cancel_left] at h
      rw [List.sum_cons] at hu
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
      by_cases hz : t + 46 ≤ xs.sum
      · exact skip (ih hxs h.2 t hl hz)
      · exact addHead hx (ih hxs h.2 (t-x) (by omega) (by omega)) (by omega)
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
private lemma extend {a q : ℕ} (ha : 0 < a) (hp : q.Prime) (hna : ¬ q ∣ a)
    (cap : 460 * (q+1) ≤ 5*a) (base : Full a) (j : ℕ) : Full (a * q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro t hl ht
    have hq := hp.pos
    have hB : 0 < a * q^j := by positivity
    have he : a * q^(j+1) = q * (a * q^j) := by ring
    rw [he] at ht ⊢
    obtain ⟨x,y,hxy,hx,hx',hy⟩ : ∃ x y : ℕ, t = x + q*y ∧ 46 ≤ x ∧
        10*x ≤ 5*a ∧ (y = 0 ∨ 46 ≤ y) := by
      by_cases h : t < 46 * (q+1)
      · exact ⟨t,0,by simp,hl,by omega,Or.inl rfl⟩
      · have hdm := Nat.div_add_mod (t-46) q
        have hm := Nat.mod_lt (t-46) hq
        refine ⟨46 + (t-46)%q, (t-46)/q, by omega, by omega, by omega, Or.inr ?_⟩
        exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have hyl : 10*y ≤ 5 * (a * q^j) := by
      apply Nat.le_of_mul_le_mul_left _ hq
      rw [show q * (10*y) = 10 * (q*y) by ring,
          show q * (5 * (a * q^j)) = 5 * (q * (a * q^j)) by ring]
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
private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a^b := by
  simpa using Nat.pow_le_pow_right ha h
private lemma sigma_bound {p a : ℕ} (h : a+1 ≤ p) (e : ℕ) :
    a * sigmaPE p e ≤ (a+1)*p^e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    have h' : a * sigmaPE p e ≤ p^(e+1) :=
      ih.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ h)
    rw [sigmaPE, Nat.mul_add, Nat.add_mul, one_mul]
    omega
private def seed : List ℕ :=
  [287671419, 123287751, 95890473, 45421803, 41095917, 37522359, 31963491, 20070099, 15140601,
   13698639, 12507453, 10654497, 6690033, 6488829, 5360337, 5046867, 4566213, 4169151,
   3551499, 2867157, 2230011, 2162943, 1974861, 1786779, 1682289, 1522071, 1389717, 1183833,
   1056321, 955719, 872613, 743337, 720981, 658287, 595593, 560763, 507357, 463239, 394611,
   352107, 318573, 290871, 282123, 247779, 240327, 219429, 198531, 186921, 169119, 154413,
   150903, 131537, 124659, 117369, 106191, 96957, 94041, 82593, 80109, 73143, 66177, 62307,
   56373, 51471, 50301, 45927, 41553, 39123, 35397, 32319, 31347, 27531, 26703, 24381, 22059,
   20769, 18791, 17157, 16767, 15309, 13851, 13041, 11799, 10773, 10449, 9177, 8901, 8127,
   7353, 6923, 6561, 5719, 5589, 5103, 4617, 4347, 3933, 3591, 3483, 3059, 2967, 2709, 2451,
   2187, 1863, 1701, 1539, 1449, 1311, 1197, 1161, 989, 903, 817, 729, 621, 567, 513, 483,
   437, 399, 387, 301, 243, 207, 189, 171, 161, 133, 129, 81, 69, 63, 57, 43, 27, 23, 21, 19,
   9, 7, 3, 1]
private theorem seedFull : Full 863014257 := by
  have h : ordered 863014257 863014257 seed = true := by decide +kernel
  have hsum : seed.sum = 799721103 := by decide +kernel
  have hcover : spans seed seed.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 hcover t hl (by omega))
private theorem seedTiny {n t : ℕ} (hd : 863014257 ∣ n) (hn : 0 < n)
    (ht : t < 46) (hne : gap t = false) : Paid n t := by
  let l : List ℕ := [43, 27, 23, 21, 19, 9, 7, 3, 1]
  have h : ordered 863014257 863014257 l = true := by decide +kernel
  have test : ∀ i : Fin 46, gap i.val = false → (mask l).testBit i.val = true :=
    by decide +kernel
  exact pay h hd hn (ofMask (ofOrdered h).1 t (test ⟨t,ht⟩ hne))
private def Pads (b q : ℕ) : Prop :=
  ∀ r < q, ∃ x ≤ 121, x % q = r ∧ Paid b x
private def padTest (b q : ℕ) (ds : List ℕ) : Bool :=
  ordered b b ds && (List.range q).all fun r =>
    (List.range 122).any fun x => x % q == r && (mask ds).testBit x
private lemma ofPadTest {b q : ℕ} {ds : List ℕ} (hb : 0 < b)
    (h : padTest b q ds = true) : Pads b q := by
  simp only [padTest, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    beq_iff_eq] at h
  intro r hr
  obtain ⟨x, hx, he, hbit⟩ := h.2 r hr
  exact ⟨x, by omega, he, pay h.1 (dvd_refl _) hb (ofMask (ofOrdered h.1).1 _ hbit)⟩
private lemma liftPaid {a n t : ℕ} (ha : a ∣ n) (hn : 0 < n) (ht : Paid a t) : Paid n t := by
  obtain ⟨s, h, hs⟩ := ht
  refine ⟨s, ?_, hs⟩
  intro d hd
  have h' := Nat.mem_properDivisors.mp (h hd)
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans h'.1 ha, h'.2.trans_le (Nat.le_of_dvd hn ha)⟩
private lemma padStep {a b q : ℕ} (ha : 863014257 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) : Full (q*a) := by
  intro t hl ht
  have hqp := hp.pos
  by_cases hsmall : t ≤ 2283
  · exact liftPaid (dvd_mul_left a q) (Nat.mul_pos hqp (by omega)) (base t hl (by omega))
  obtain ⟨x,hx,he,hpay⟩ := rep (t%q) (Nat.mod_lt t hqp)
  let y := (t-x)/q
  have heq : t = x + q*y := by
    have h1 := Nat.div_add_mod t q
    have h2 := Nat.div_add_mod x q
    have hm : (t-x)%q = 0 := by
      have h3 : q ∣ t-x := by
        rw [show t-x = q*(t/q)-q*(x/q) by omega, ← Nat.mul_sub]
        exact dvd_mul_right _ _
      exact Nat.mod_eq_zero_of_dvd h3
    have h3 := Nat.div_add_mod (t-x) q
    unfold y
    omega
  have hy : 46 ≤ y := (Nat.le_div_iff_mul_le hqp).mpr (by omega)
  have hy' : 10*y ≤ 5*a := by
    apply Nat.le_of_mul_le_mul_left _ hqp
    rw [show q*(10*y) = 10*(q*y) by ring, show q*(5*a) = 5*(q*a) by ring]
    omega
  obtain ⟨u,hu,hu'⟩ := hpay
  obtain ⟨v,hv,hv'⟩ := base y hy hy'
  obtain ⟨s,hsub,he'⟩ := combine hb hp hnd hd (by omega)
    (hu.trans Nat.properDivisors_subset_divisors) hv
  exact ⟨s,hsub,by rw [he',hu',hv',← heq]⟩
private lemma padPow {a b q : ℕ} (ha : 863014257 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a*q^k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a*q^k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a*q^(k+1) = q*(a*q^k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih
private def Ready (a : ℕ) : Prop := 863014257 ∣ a ∧ 0 < a ∧ Full a
private lemma readyPow {a b q : ℕ} (old : Ready a) (hb : 0 < b) (hd : b ∣ 863014257)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q) (k : ℕ) :
    Ready (a*q^k) :=
  ⟨dvd_trans old.1 (dvd_mul_right _ _), Nat.mul_pos old.2.1 (pow_pos hp.pos k),
    padPow (Nat.le_of_dvd old.2.1 old.1) hb (dvd_trans hd old.1) hp hq hnd rep old.2.2 k⟩
private theorem coreFull {u v y z : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hy : 1 ≤ y) (hz : 1 ≤ z) : Ready (6561*7^u*19^v*23^y*43^z) := by
  have r0 : Ready 863014257 := ⟨dvd_refl _, by decide, seedFull⟩
  have h7 : Pads 243 7 :=
    ofPadTest (ds := [81, 27, 9, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide) (by decide)
    h7 (u-1)
  have h19 : Pads 1701 19 :=
    ofPadTest (ds := [81, 63, 27, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide) (by decide)
    h19 (v-1)
  have h23 : Pads 1701 23 :=
    ofPadTest (ds := [81, 63, 27, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r3 := readyPow r2 (by decide) (by decide) (by decide) (by decide) (by decide)
    h23 (y-1)
  have h43 : Pads 1701 43 :=
    ofPadTest (ds := [81, 63, 27, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r4 := readyPow r3 (by decide) (by decide) (by decide) (by decide) (by decide)
    h43 (z-1)
  have he : 6561*7^u*19^v*23^y*43^z =
      863014257*7^(u-1)*19^(v-1)*23^(y-1)*43^(z-1) := by
    nth_rw 1 [show u = 1+(u-1) by omega]
    nth_rw 1 [show v = 1+(v-1) by omega]
    nth_rw 1 [show y = 1+(y-1) by omega]
    nth_rw 1 [show z = 1+(z-1) by omega]
    rw [pow_add, pow_add, pow_add, pow_add]
    ring
  rw [he]
  exact r4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert1 : PLift (row 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert2 : PLift (row 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert3 : PLift (row 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert4 : PLift (row 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert5 : PLift (row 5 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert6 : PLift (row 6 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert7 : PLift (row 7 = true) := ⟨by decide +kernel⟩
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
private lemma stageOK {u v y z : ℕ}
    (hu : 1 ≤ u) (hu' : u ≤ 7) (hv : 1 ≤ v) (hv' : v ≤ 5)
    (hy : 1 ≤ y) (hy' : y ≤ 4) (hz : 1 ≤ z) (hz' : z ≤ 4) :
    stageP u v y z = true := by
  have hr : row u = true := by
    rcases (show u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact cert1.down
    · exact cert2.down
    · exact cert3.down
    · exact cert4.down
    · exact cert5.down
    · exact cert6.down
    · exact cert7.down
  simp only [row, List.all_eq_true] at hr
  exact hr v (by simp; omega) y (by simp; omega) z (by simp; omega)
private def Needed (n w : ℕ) : Prop :=
  w < 2*n ∧ ¬ 27 ∣ w ∧ ¬ 19 ∣ w ∧ ¬ 23 ∣ w ∧ ¬ 43 ∣ w ∧ ¬ 21 ∣ w
private lemma neededDown {n w p e : ℕ} (h : Needed (n*p^e) (w*sigmaPE p e)) : Needed n w := by
  refine ⟨?_, fun d => h.2.1 (dvd_mul_of_dvd_left d _),
    fun d => h.2.2.1 (dvd_mul_of_dvd_left d _), fun d => h.2.2.2.1 (dvd_mul_of_dvd_left d _),
    fun d => h.2.2.2.2.1 (dvd_mul_of_dvd_left d _), fun d => h.2.2.2.2.2 (dvd_mul_of_dvd_left d _)⟩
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
  simp only [enter, Bool.or_eq_true, Nat.ble_eq, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero] at h
  rcases need with ⟨h1,h2,h3,h4,h5,h6⟩
  exact h.resolve_left (by have hh := not_le_of_gt h1; tauto)
private lemma choice {p lim : ℕ} (pp : p.Prime) (hp : 47 ≤ p) (hl : p < lim) :
    p ∈ choices lim := by
  have rem (d : ℕ) (h1 : 1 < d) (h2 : d < 47) : p % d ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hl, ?_⟩
  simp only [eligible, Bool.and_eq_true, Nat.ble_eq, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨hp,rem 2 (by decide) (by decide)⟩,rem 3 (by decide) (by decide)⟩,
    rem 5 (by decide) (by decide)⟩,rem 7 (by decide) (by decide)⟩,
    rem 11 (by decide) (by decide)⟩,rem 13 (by decide) (by decide)⟩
private lemma growOK {m lim last n w p e : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (pp : p.Prime) (hp : last+2 ≤ p) (hp' : 47 ≤ p)
    (he : 1 ≤ e) (he' : e ≤ 4)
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
private def value (p q r s u v y z i j k l : ℕ) :=
  6561*7^u*19^v*23^y*43^z*p^i*q^j*r^k*s^l
private def total (p q r s u v y z i j k l : ℕ) :=
  9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE 43 z*
    sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l
private lemma limits {p q r s u v y z i j k l : ℕ}
    (hp : 47 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value p q r s u v y z i j k l < total p q r s u v y z i j k l) :
    10 * (total p q r s u v y z i j k l - 2 * value p q r s u v y z i j k l) ≤
      5 * value p q r s u v y z i j k l := by
  have hr' :
      6561*6*18*22*42*46^4 * total p q r s u v y z i j k l ≤
      9841*7*19*23*43*47^4 * value p q r s u v y z i j k l := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (6561*9841)
        (sigma_bound (p := 7) (a := 6) (by decide) u))
        (sigma_bound (p := 19) (a := 18) (by decide) v))
        (sigma_bound (p := 23) (a := 22) (by decide) y))
        (sigma_bound (p := 43) (a := 42) (by decide) z))
        (sigma_bound (p := p) (a := 46) (by omega) i))
        (sigma_bound (p := q) (a := 46) (by omega) j))
        (sigma_bound (p := r) (a := 46) (by omega) k))
        (sigma_bound (p := s) (a := 46) (by omega) l))
    unfold value total
    convert h using 1 <;> ring
  norm_num at hr'
  omega
private lemma estimateP {n w p q r s i j k l x : ℕ} (hx : 1 < x)
    (hp : x ≤ p) (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*p^i*q^j*r^k*s^l) < w*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^4 < w*x^4 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (sigma_bound (a := x-1) (p := p) (by omega) i)
      (sigma_bound (a := x-1) (p := q) (by omega) j))
      (sigma_bound (a := x-1) (p := r) (by omega) k))
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^4)
  apply Nat.lt_of_mul_lt_mul_right (a := p^i*q^j*r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^4 * (w*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring
private lemma estimateQ {n w q r s j k l x : ℕ} (hx : 1 < x)
    (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*q^j*r^k*s^l) < w*sigmaPE q j*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^3 < w*x^3 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul
      (sigma_bound (a := x-1) (p := q) (by omega) j)
      (sigma_bound (a := x-1) (p := r) (by omega) k))
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^3)
  apply Nat.lt_of_mul_lt_mul_right (a := q^j*r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^3 * (w*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring
private lemma estimateR {n w r s k l x : ℕ} (hx : 1 < x)
    (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*r^k*s^l) < w*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^2 < w*x^2 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul
      (sigma_bound (a := x-1) (p := r) (by omega) k)
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^2)
  apply Nat.lt_of_mul_lt_mul_right (a := r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^2 * (w*sigmaPE r k*sigmaPE s l) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring
private lemma estimateS {n w s l x : ℕ} (hx : 1 < x)
    (hs : x ≤ s)
    (hab : 2*(n*s^l) < w*sigmaPE s l) :
    2*n*(x-1)^1 < w*x^1 := by
  have hx' : 0 < x-1 := by omega
  have bound := (sigma_bound (a := x-1) (p := s) (by omega) l)
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^1)
  apply Nat.lt_of_mul_lt_mul_right (a := s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^1 * (w*sigmaPE s l) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring
private lemma sizes {p q r s u v y z i j k l : ℕ}
    (hp : 47 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v y z i j k l < 10^21) :
    u ≤ 7 ∧ v ≤ 5 ∧ y ≤ 4 ∧ z ≤ 4 ∧ i ≤ 4 ∧ j ≤ 4 ∧ k ≤ 4 := by
  have hU : 7 ≤ 7^u := grows (by decide) hu
  have hV : 19 ≤ 19^v := grows (by decide) hv
  have hY : 23 ≤ 23^y := grows (by decide) hy
  have hZ : 43 ≤ 43^z := grows (by decide) hz
  have hI : 47 ≤ p^i := le_trans (by omega) (grows (by omega) hi)
  have hJ : 47 ≤ q^j := le_trans (by omega) (grows (by omega) hj)
  have hK : 47 ≤ r^k := le_trans (by omega) (grows (by omega) hk)
  have hL : 47 ≤ s^l := le_trans (by omega) (grows (by omega) hl)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! h
    have hx : 7^8 ≤ 7^u := Nat.pow_le_pow_right (by decide) h
    have hh : 6561*7^8*19*23*43*47*47*47*47 ≤ value p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hx) hV) hY) hZ) hI) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 19^6 ≤ 19^v := Nat.pow_le_pow_right (by decide) h
    have hh : 6561*7*19^6*23*43*47*47*47*47 ≤ value p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hx) hY) hZ) hI) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 23^5 ≤ 23^y := Nat.pow_le_pow_right (by decide) h
    have hh : 6561*7*19*23^5*43*47*47*47*47 ≤ value p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hx) hZ) hI) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 43^5 ≤ 43^z := Nat.pow_le_pow_right (by decide) h
    have hh : 6561*7*19*23*43^5*47*47*47*47 ≤ value p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hY) hx) hI) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 47^5 ≤ p^i :=
      le_trans (Nat.pow_le_pow_left (by omega : 47 ≤ p) _) (Nat.pow_le_pow_right (by omega) h)
    have hh : 6561*7*19*23*43*47^5*47*47*47 ≤ value p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hY) hZ) hx) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 47^5 ≤ q^j :=
      le_trans (Nat.pow_le_pow_left (by omega : 47 ≤ q) _) (Nat.pow_le_pow_right (by omega) h)
    have hh : 6561*7*19*23*43*47*47^5*47*47 ≤ value p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hY) hZ) hI) hx) hK) hL)
    omega
  · by_contra! h
    have hx : 47^5 ≤ r^k :=
      le_trans (Nat.pow_le_pow_left (by omega : 47 ≤ r) _) (Nat.pow_le_pow_right (by omega) h)
    have hh : 6561*7*19*23*43*47*47*47^5*47 ≤ value p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hY) hZ) hI) hJ) hx) hL)
    omega
private lemma pairRoom {a w p e : ℕ} (hp : 0 < p) (he : 1 ≤ e)
    (bound : a*p^e*p < 10^21) (hw : w*sigmaPE p e < 2*(a*p^e)) :
    a*w^2 < 10^21*(2*a-w)^2 := by
  obtain ⟨k,rfl⟩ : ∃ k, e = k+1 := ⟨e-1,by omega⟩
  have low : p^k ≤ sigmaPE p k := by
    cases k with
    | zero => simp [sigmaPE]
    | succ k => rw [sigmaPE]; omega
  have lt : w < (2*a-w)*p := by
    have low' : w*(p^k+p^(k+1)) < 2*(a*p^(k+1)) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right low _))
        (by simpa only [sigmaPE] using hw)
    have h : w+w*p < 2*a*p := by
      apply Nat.lt_of_mul_lt_mul_right (a := p^k)
      convert low' using 1 <;> ring
    rw [Nat.sub_mul]
    omega
  have hb : a*p^2 < 10^21 := by
    rw [sq, ← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (grows hp
      (by omega : 1 ≤ k+1)))) bound
  have hpos : 0 < 2*a-w := by
    by_contra! hn
    rw [show 2*a-w = 0 by omega, Nat.zero_mul] at lt
    omega
  calc
    _ ≤ a*((2*a-w)*p)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lt.le _)
    _ = a*p^2*(2*a-w)^2 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right hb (by positivity)
private def prefixN (p q r u v y z i j k : ℕ) :=
  6561*7^u*19^v*23^y*43^z*p^i*q^j*r^k
private def prefixW (p q r u v y z i j k : ℕ) :=
  9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE 43 z*sigmaPE p i*sigmaPE q j*sigmaPE r k
private lemma checked {p q r s u v y z i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hp : 47 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v y z i j k l < 10^21)
    (hab : 2 * value p q r s u v y z i j k l < total p q r s u v y z i j k l)
    (need : Needed (prefixN p q r u v y z i j k) (prefixW p q r u v y z i j k)) :
    finish r (prefixN p q r u v y z i j k) (prefixW p q r u v y z i j k) = true := by
  obtain ⟨hu',hv',hy',hz',hi',hj',hk'⟩ := sizes hp hq hr hs hu hv hy hz hi hj hk hl bound
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have sl := grows (by omega : 0 < s) hl
  let a := 6561*7^u*19^v*23^y*43^z
  let b := 9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE 43 z
  have dQ : Needed (a*p^i*q^j) (b*sigmaPE p i*sigmaPE q j) :=
    neededDown (p := r) (e := k) need
  have dP := neededDown dQ
  have dB := neededDown dP
  have sB := enterOK (x := 45) (next := grow 2 245 stageQ) dB
    (stageOK hu hu' hv hv' hy hy' hz hz')
  have bP : a*p^i*p^(2+1) < 10^21 := calc
    _ = a*p^i*p*p*p := by ring
    _ ≤ a*p^i*q^j*r^k*s^l := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) (by omega)
    _ < _ := bound
  have cP := growOK pp hp hp hi hi' bP dP (fun x h1 hx =>
      estimateP h1 hx (by omega) (by omega) (by omega) hab) sB
  have bQ : a*p^i*q^j*q^(1+1) < 10^21 := calc
    _ = a*p^i*q^j*q*q := by ring
    _ ≤ a*p^i*q^j*r^k*s^l := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ < _ := bound
  have cQ := growOK (m := 1) (lim := 745) (next := stageR) pq hq (by omega) hj hj' bQ dQ
    (fun x h1 hx => estimateQ h1 hx (by omega) (by omega) hab) cP
  have bR : a*p^i*q^j*r^k*r^(0+1) < 10^21 := by
    rw [pow_one]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : r ≤ s^l)) bound
  have ok := pairRoom (a := a*p^i*q^j) (w := b*sigmaPE p i*sigmaPE q j)
    (by omega : 0 < r) hk (by simpa only [zero_add, pow_one] using bR) need.1
  unfold stageR at cQ
  rw [bleFalse.mpr ok, Bool.false_or] at cQ
  exact growOK (m := 0) (lim := 1950) (next := finish) pr hr (by omega) hk hk' bR need
    (fun x h1 hx => estimateR h1 hx (by omega) hab) cQ
private lemma caps {a p q r s i j k l : ℕ}
    (ha : 20000000 ≤ a)
    (hp : 40 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : a*p^i*q^j*r^k*s^l < 10^21) :
    460*(p+1) ≤ 5*a ∧ 460*(q+1) ≤ 5*(a*p^i) ∧
    460*(r+1) ≤ 5*(a*p^i*q^j) ∧ 460*(s+1) ≤ 5*(a*p^i*q^j*r^k) := by
  have pi := grows (by omega : 0 < p) hi
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have sl := grows (by omega : 0 < s) hl
  have b : 800000000 ≤ a*p^i := le_trans (by decide : 800000000 ≤ 20000000*40)
    (Nat.mul_le_mul ha (by omega))
  have c : 32000000000 ≤ a*p^i*q^j := le_trans (by decide : 32000000000 ≤ 800000000*40)
    (Nat.mul_le_mul b (by omega))
  have d : 1280000000000 ≤ a*p^i*q^j*r^k :=
    le_trans (by decide : 1280000000000 ≤ 32000000000*40) (Nat.mul_le_mul c (by omega))
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    have hx : 20000000*4000*4000*4000*4000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul ha (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 800000000*14000*14000*14000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 32000000000*230000*230000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul c (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 1280000000000*1100000000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul d (by omega)
    omega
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
private lemma lastSquare {a w s e t h : ℕ} (hs : 37 ≤ s)
    (hw : 45 < w) (hh : h+w = 2*a) (ht : t ≤ 45)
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
  have high : t < s^2 := lt_of_lt_of_le (by omega : t < 37^2)
    (Nat.pow_le_pow_left hs 2)
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt high] at congr
  rw [div, show 2+(s-1)=1+s by omega, show 1+(s-1)=s by omega]
  exact congr
private lemma lastStage {a w r s l : ℕ}
    (hd : 863014257 ∣ a) (hr : 40 ≤ r) (hs : r+2 ≤ s) (hl : 1 ≤ l)
    (cap : 460*(s+1) ≤ 5*a) (hw : w < 2*a) (hab : 2*(a*s^l) < w*sigmaPE s l)
    (test : Needed a w → finish r a w = true) :
    gap (w*sigmaPE s l - 2*(a*s^l)) = false := by
  by_contra! bad
  let t := w*sigmaPE s l - 2*(a*s^l)
  have hg : gap t = true := by simpa [t] using bad
  have hv : t = 2 ∨ t = 5 ∨ t = 6 ∨ t = 14 ∨ t = 15 ∨ t = 18 := by simpa only [gap, Bool.or_eq_true, beq_iff_eq, or_assoc] using hg
  have ht : t ≤ 45 := by omega
  have he : w*sigmaPE s l = 2*(a*s^l)+t := by unfold t; omega
  let h := 2*a-w
  have hh : h+w = 2*a := by unfold h; omega
  have hi := estimateS (x := s) (by omega) (le_refl s) hab
  rw [pow_one, pow_one, Nat.mul_sub, Nat.mul_one] at hi
  have upper : h*s < 2*a := by unfold h; rw [Nat.sub_mul]; omega
  have hs' : h*(r+1) < w := by
    have ht := Nat.mul_le_mul_left h (show r+1+1 ≤ s by omega)
    rw [Nat.mul_add, Nat.mul_one] at ht
    omega
  have exclude {d : ℕ} (h1 : d ∣ 863014257) (h2 : ¬ d ∣ t) : ¬ d ∣ w := by
    intro h3
    exact h2 (Nat.dvd_sub (dvd_mul_of_dvd_left h3 _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_trans h1 hd) _) _))
  have info := test ⟨hw,exclude (by decide) (by omega),exclude (by decide) (by omega),
    exclude (by decide) (by omega),exclude (by decide) (by omega),
    exclude (by decide) (by omega)⟩
  simp only [finish, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at info
  obtain ⟨one,many⟩ := info.resolve_left (not_le_of_gt hs')
  have hw' : 45 < w := by
    have hx := estimateS (x := 2) (by decide) (by omega) hab
    norm_num at hx
    omega
  rcases l with _ | _ | e
  · omega
  · have e1 : w = h*s+t := by
      simp [sigmaPE, Nat.mul_add] at he
      rw [show 2*(a*s) = 2*a*s by ring] at he
      unfold h
      rw [Nat.sub_mul]
      omega
    have high : t < h := by
      by_contra! hx
      have h1 := Nat.mul_le_mul_right s hx
      have h2 := Nat.mul_le_mul_right s ht
      omega
    have modEq : w%h = t := by
      nth_rw 1 [e1]
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt high]
    change gap (w%h) = false at one
    rw [modEq, hg] at one
    contradiction
  · have modEq := lastSquare (a := a) (h := h) (s := s) (by omega) hw' hh ht he upper
    change gap ((w*(2+w/h))%((1+w/h)^2)) = false at many
    rw [modEq, hg] at many
    contradiction
private lemma lowDef {n a : ℕ} (ha : 0 < a) (hd : a ∣ n) (hlt : a < n)
    (proper : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∑ d ∈ a.divisors, d < 2*a := by
  have h : ∑ d ∈ a.properDivisors, d < a :=
    proper a (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)
  rw [← Nat.insert_self_properDivisors ha.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega
private lemma noBase {p u v y z : ℕ} (pp : p.Prime) (hp : 47 ≤ p) :
    ¬ p ∣ 6561*7^u*19^v*23^y*43^z :=
  ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp
    (ndvd_pow (p := 3) (e := 8) pp (by decide) (by omega))
    (ndvd_pow pp (by decide) (by omega))) (ndvd_pow pp (by decide) (by omega)))
    (ndvd_pow pp (by decide) (by omega))) (ndvd_pow pp (by decide) (by omega))
private lemma sig6561 : ∑ d ∈ (6561 : ℕ).divisors, d = 9841 := by
  exact (sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 3) 8).trans (by decide)
private lemma sigBase (u v y z : ℕ) :
    ∑ d ∈ (6561*7^u*19^v*23^y*43^z).divisors, d =
      9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE 43 z := by
  have p7 : Nat.Prime 7 := by decide
  have p19 : Nat.Prime 19 := by decide
  have p23 : Nat.Prime 23 := by decide
  have p43 : Nat.Prime 43 := by decide
  have h19 : ¬ 19 ∣ 6561*7^u :=
    ndvd_mul2 p19 (by decide) (ndvd_pow p19 p7 (by decide))
  have h23 : ¬ 23 ∣ 6561*7^u*19^v :=
    ndvd_mul2 p23 (ndvd_mul2 p23 (by decide) (ndvd_pow p23 p7 (by decide)))
      (ndvd_pow p23 p19 (by decide))
  have h43 : ¬ 43 ∣ 6561*7^u*19^v*23^y :=
    ndvd_mul2 p43 (ndvd_mul2 p43 (ndvd_mul2 p43 (by decide) (ndvd_pow p43 p7 (by decide)))
      (ndvd_pow p43 p19 (by decide))) (ndvd_pow p43 p23 (by decide))
  rw [sig_mul_pow p43 h43, sig_mul_pow p23 h23, sig_mul_pow p19 h19,
    sig_mul_pow p7 (by decide), sig6561]
theorem notWeird {p q r s u v y z i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 47 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v y z i j k l < 10^21)
    (hw : (value p q r s u v y z i j k l).Weird)
    (proper : ∀ d ∈ (value p q r s u v y z i j k l).properDivisors, d.Deficient) : False := by
  have hnp := noBase (u := u) (v := v) (y := y) (z := z) pp (by omega)
  have hnq : ¬ q ∣ 6561*7^u*19^v*23^y*43^z*p^i :=
    ndvd_mul2 pq (noBase pq (by omega)) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ 6561*7^u*19^v*23^y*43^z*p^i*q^j :=
    ndvd_mul2 pr (ndvd_mul2 pr (noBase pr (by omega)) (ndvd_pow pr pp (by omega)))
      (ndvd_pow pr pq (by omega))
  have hns : ¬ s ∣ 6561*7^u*19^v*23^y*43^z*p^i*q^j*r^k :=
    ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (noBase ps (by omega))
      (ndvd_pow ps pp (by omega))) (ndvd_pow ps pq (by omega))) (ndvd_pow ps pr (by omega))
  let n := value p q r s u v y z i j k l
  let w := total p q r s u v y z i j k l
  let a := prefixN p q r u v y z i j k
  let b := prefixW p q r u v y z i j k
  have hpre : ∑ d ∈ a.divisors, d = b := by
    unfold a b prefixN prefixW
    rw [sig_mul_pow pr hnr, sig_mul_pow pq hnq, sig_mul_pow pp hnp, sigBase]
  have hsig : ∑ d ∈ n.divisors, d = w := by
    change ∑ d ∈ (a*s^l).divisors, d = b*sigmaPE s l
    rw [sig_mul_pow (A := a) ps hns, hpre]
  have hp1 := pp.pos
  have hq1 := pq.pos
  have hr1 := pr.pos
  have hs1 := ps.pos
  have hn : 0 < n := by unfold n value; positivity
  have hab : 2*n < w := by
    have ha : n < ∑ d ∈ n.properDivisors, d := hw.1
    rw [← hsig, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert
      Nat.self_notMem_properDivisors]
    omega
  obtain ⟨hbase,hpos,hB⟩ := coreFull hu hv hy hz
  have hb := Nat.le_of_dvd hpos hbase
  obtain ⟨cp,cq,cr,cs⟩ := caps (le_trans (by decide : 20000000 ≤ 863014257) hb)
    (by omega : 40 ≤ p) hq hr hs hi hj hk hl bound
  have hpay : Paid n (w-2*n) := by
    by_cases tiny : w-2*n < 46
    · have hcheck := checked pp pq pr hp hq hr hs hu hv hy hz hi hj hk hl bound hab
      have ha : 0 < a := by unfold a prefixN; positivity
      have hda : 863014257 ∣ a := dvd_trans (dvd_trans (dvd_trans hbase
        (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
      have han : a ∣ n := dvd_mul_right _ _
      have hlt : a < n := calc
        _ = a*1 := (Nat.mul_one _).symm
        _ < a*s^l := Nat.mul_lt_mul_of_pos_left
          (lt_of_lt_of_le (by omega : 1 < s) (grows hs1 hl)) ha
      have hw' := lowDef ha han hlt proper
      rw [hpre] at hw'
      have gapOK := lastStage hda (by omega : 40 ≤ r) hs hl cs hw' hab hcheck
      exact seedTiny (dvd_trans hda han) hn tiny gapOK
    · have cap := limits hp hq hr hs hab
      have fP := extend hpos pp hnp cp hB i
      have fQ := extend (by positivity) pq hnq cq fP j
      have fR := extend (by positivity) pr hnr cr fQ k
      exact extend (by positivity) ps hns cs fR l (w-2*n) (by omega) cap
  obtain ⟨T,ht,he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) ht (by rw [hsig]; exact he))
end PrimeTail2593
theorem sub_H1_b8db2d77 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1
  intro closes xs ys hm _
  obtain ⟨hx, hy, hlen⟩ := hm
  rcases xs with _ | ⟨⟨a,b⟩, _ | ⟨⟨c,u⟩, _ | ⟨⟨d,v⟩, _ | ⟨⟨e,y⟩, _ | ⟨⟨f,z⟩, _ | ⟨g,gs⟩⟩⟩⟩⟩⟩ <;>
    simp at hx
  obtain ⟨⟨-, rfl, -, hb⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hy'⟩, ⟨-, rfl, hz⟩⟩ := hx
  subst b
  rcases ys with _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨g,gs⟩⟩⟩⟩⟩ <;>
    simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hp, -, pp, -, hi, ⟨hq, -, pq, -, hj, ⟨hr, -, pr, -, hk, ⟨hs, -, ps, -, hl, -⟩⟩⟩⟩ := hy
  have hp47 : 47 ≤ p := by
    by_contra! h
    have test : ∀ m : Fin 47, 45 ≤ m.val → ¬ m.val.Prime := by decide +kernel
    exact test ⟨p,h⟩ hp pp
  suffices h : ∀ N : ℕ, N = PrimeTail2593.value p q r s u v y z i j k l →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [PrimeTail2593.value, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hw hprop
  exact PrimeTail2593.notWeird pp pq pr ps hp47 hq hr hs hu hv hy' hz hi hj hk hl hN hw hprop
end
section
namespace PrimeTail2594
private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)
private def walk (cut test : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | p :: l => cut p || (test p && walk cut test l)
private def gap (x : ℕ) : Bool := x == 2 || x == 5 || x == 6 || x == 14 || x == 15 || x == 18
private def finish (r n w : ℕ) : Bool :=
  let h := 2*n-w
  Nat.ble w (h*(r+1)) ||
    (!gap (w%h) && !gap ((w*(2+w/h))%((1+w/h)^2)))
private def eligible (x : ℕ) : Bool :=
  Nat.ble 53 x && x%2 != 0 && x%3 != 0 && x%5 != 0 && x%7 != 0 && x%11 != 0 && x%13 != 0
private def choices (lim : ℕ) : List ℕ := (List.range lim).filter eligible
private def indices : List ℕ := [1,2,3]
private def cutAt (n w m x : ℕ) : Bool :=
  Nat.ble (10^21) (n*x^(m+2)) ||
    (Nat.blt 1 x && Nat.ble (w*x^(m+2)) (2*n*(x-1)^(m+2)))
private def enter (next : ℕ → ℕ → ℕ → Bool) (x n w : ℕ) : Bool :=
  Nat.ble (2*n) w || w%27 == 0 || w%19 == 0 || w%23 == 0 || w%47 == 0 || w%21 == 0 ||
    next x n w
private def grow (m lim : ℕ) (next : ℕ → ℕ → ℕ → Bool) (last n w : ℕ) : Bool :=
  cutAt n w m lim &&
    walk (cutAt n w m) (fun x => Nat.ble (x+1) (last+2) ||
      walk (fun e => Nat.ble (10^21) (n*x^e*x^(m+1)))
        (fun e => enter next x (n*x^e) (w*sigmaPE x e)) indices)
    (choices lim)
private def stageR := grow 0 1420 finish
private def stageQ := grow 1 720 stageR
private def stageP (u v y z : ℕ) := enter (grow 2 217 stageQ) 51
  (6561*7^u*19^v*23^y*47^z) (9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE 47 z)
private def row (u : ℕ) : Bool :=
  [1,2,3,4,5].all fun v => [1,2,3,4].all fun y => [1,2,3,4].all (stageP u v y)
private def mask : List ℕ → ℕ
  | [] => 1
  | d :: l => mask l ||| (mask l <<< d)
private def ordered (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d :: l => Nat.blt d b && (A % d == 0) && ordered A d l
private def central (l : List ℕ) (s : ℕ) : Bool :=
  let ones := 2 ^ (s - 91) - 1
  ((mask l >>> 46) &&& ones) == ones
private def spans : List ℕ → ℕ → Bool
  | [], _ => false
  | d :: l, s =>
    if d ≤ 800 then central (d :: l) s
    else Nat.ble (d + 91) (s - d) && spans l (s - d)
private def Reach (l : List ℕ) (t : ℕ) : Prop :=
  ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = t
private def Paid (a t : ℕ) : Prop :=
  ∃ s ⊆ a.properDivisors, ∑ d ∈ s, d = t
private def Full (a : ℕ) : Prop := ∀ t, 46 ≤ t → 10 * t ≤ 5 * a → Paid a t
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
    (hl : 46 ≤ t) (hu : t + 46 ≤ l.sum) : Reach l t := by
  unfold central at h
  rw [beq_iff_eq] at h
  have hb := congrArg (fun x : ℕ => x.testBit (t - 46)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show t - 46 < l.sum - 91 by omega, decide_true, Bool.and_true,
    show 46 + (t - 46) = t by omega] at hb
  exact ofMask hn t hb
private lemma ofSpans {l : List ℕ} (hn : l.Nodup) (h : spans l l.sum = true)
    (t : ℕ) (hl : 46 ≤ t) (hu : t + 46 ≤ l.sum) : Reach l t := by
  induction l generalizing t with
  | nil => simp at hu
  | cons x xs ih =>
    rw [spans] at h
    split at h
    · exact ofCentral hn h hl hu
    · rw [Bool.and_eq_true, Nat.ble_eq, List.sum_cons, Nat.add_sub_cancel_left] at h
      rw [List.sum_cons] at hu
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
      by_cases hz : t + 46 ≤ xs.sum
      · exact skip (ih hxs h.2 t hl hz)
      · exact addHead hx (ih hxs h.2 (t-x) (by omega) (by omega)) (by omega)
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
private lemma extend {a q : ℕ} (ha : 0 < a) (hp : q.Prime) (hna : ¬ q ∣ a)
    (cap : 460 * (q+1) ≤ 5*a) (base : Full a) (j : ℕ) : Full (a * q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro t hl ht
    have hq := hp.pos
    have hB : 0 < a * q^j := by positivity
    have he : a * q^(j+1) = q * (a * q^j) := by ring
    rw [he] at ht ⊢
    obtain ⟨x,y,hxy,hx,hx',hy⟩ : ∃ x y : ℕ, t = x + q*y ∧ 46 ≤ x ∧
        10*x ≤ 5*a ∧ (y = 0 ∨ 46 ≤ y) := by
      by_cases h : t < 46 * (q+1)
      · exact ⟨t,0,by simp,hl,by omega,Or.inl rfl⟩
      · have hdm := Nat.div_add_mod (t-46) q
        have hm := Nat.mod_lt (t-46) hq
        refine ⟨46 + (t-46)%q, (t-46)/q, by omega, by omega, by omega, Or.inr ?_⟩
        exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have hyl : 10*y ≤ 5 * (a * q^j) := by
      apply Nat.le_of_mul_le_mul_left _ hq
      rw [show q * (10*y) = 10 * (q*y) by ring,
          show q * (5 * (a * q^j)) = 5 * (q * (a * q^j)) by ring]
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
private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a^b := by
  simpa using Nat.pow_le_pow_right ha h
private lemma sigma_bound {p a : ℕ} (h : a+1 ≤ p) (e : ℕ) :
    a * sigmaPE p e ≤ (a+1)*p^e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    have h' : a * sigmaPE p e ≤ p^(e+1) :=
      ih.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ h)
    rw [sigmaPE, Nat.mul_add, Nat.add_mul, one_mul]
    omega
private def seed : List ℕ :=
  [314431551, 134756379, 104810517, 49647087, 44918793, 41012811, 34936839, 20070099,
   16549029, 14972931, 13670937, 11645613, 7092441, 6690033, 5858973, 5516343, 4990977,
   4556979, 3881871, 2867157, 2364147, 2230011, 2158569, 1952991, 1838781, 1663659, 1518993,
   1293957, 1056321, 955719, 872613, 788049, 743337, 719523, 650997, 612927, 554553, 506331,
   431319, 352107, 318573, 308367, 290871, 262683, 247779, 239841, 216999, 204309, 184851,
   168777, 150903, 143773, 124659, 117369, 106191, 102789, 96957, 87561, 82593, 79947, 72333,
   68103, 61617, 56259, 50301, 45927, 41553, 39123, 35397, 34263, 32319, 29187, 27531, 26649,
   24111, 22701, 20539, 18753, 16767, 15309, 13851, 13041, 11799, 11421, 10773, 9729, 9177,
   8883, 8037, 7567, 6561, 6251, 5589, 5103, 4617, 4347, 3933, 3807, 3591, 3243, 3059, 2961,
   2679, 2187, 1863, 1701, 1539, 1449, 1311, 1269, 1197, 1081, 987, 893, 729, 621, 567, 513,
   483, 437, 423, 399, 329, 243, 207, 189, 171, 161, 141, 133, 81, 69, 63, 57, 47, 27, 23, 21,
   19, 9, 7, 3, 1]
private theorem seedFull : Full 943294653 := by
  have h : ordered 943294653 943294653 seed = true := by decide +kernel
  have hsum : seed.sum = 870598467 := by decide +kernel
  have hcover : spans seed seed.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 hcover t hl (by omega))
private theorem seedTiny {n t : ℕ} (hd : 943294653 ∣ n) (hn : 0 < n)
    (ht : t < 46) (hne : gap t = false) : Paid n t := by
  let l : List ℕ := [27, 23, 21, 19, 9, 7, 3, 1]
  have h : ordered 943294653 943294653 l = true := by decide +kernel
  have test : ∀ i : Fin 46, gap i.val = false → (mask l).testBit i.val = true :=
    by decide +kernel
  exact pay h hd hn (ofMask (ofOrdered h).1 t (test ⟨t,ht⟩ hne))
private def Pads (b q : ℕ) : Prop :=
  ∀ r < q, ∃ x ≤ 121, x % q = r ∧ Paid b x
private def padTest (b q : ℕ) (ds : List ℕ) : Bool :=
  ordered b b ds && (List.range q).all fun r =>
    (List.range 122).any fun x => x % q == r && (mask ds).testBit x
private lemma ofPadTest {b q : ℕ} {ds : List ℕ} (hb : 0 < b)
    (h : padTest b q ds = true) : Pads b q := by
  simp only [padTest, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    beq_iff_eq] at h
  intro r hr
  obtain ⟨x, hx, he, hbit⟩ := h.2 r hr
  exact ⟨x, by omega, he, pay h.1 (dvd_refl _) hb (ofMask (ofOrdered h.1).1 _ hbit)⟩
private lemma liftPaid {a n t : ℕ} (ha : a ∣ n) (hn : 0 < n) (ht : Paid a t) : Paid n t := by
  obtain ⟨s, h, hs⟩ := ht
  refine ⟨s, ?_, hs⟩
  intro d hd
  have h' := Nat.mem_properDivisors.mp (h hd)
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans h'.1 ha, h'.2.trans_le (Nat.le_of_dvd hn ha)⟩
private lemma padStep {a b q : ℕ} (ha : 943294653 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) : Full (q*a) := by
  intro t hl ht
  have hqp := hp.pos
  by_cases hsmall : t ≤ 2283
  · exact liftPaid (dvd_mul_left a q) (Nat.mul_pos hqp (by omega)) (base t hl (by omega))
  obtain ⟨x,hx,he,hpay⟩ := rep (t%q) (Nat.mod_lt t hqp)
  let y := (t-x)/q
  have heq : t = x + q*y := by
    have h1 := Nat.div_add_mod t q
    have h2 := Nat.div_add_mod x q
    have hm : (t-x)%q = 0 := by
      have h3 : q ∣ t-x := by
        rw [show t-x = q*(t/q)-q*(x/q) by omega, ← Nat.mul_sub]
        exact dvd_mul_right _ _
      exact Nat.mod_eq_zero_of_dvd h3
    have h3 := Nat.div_add_mod (t-x) q
    unfold y
    omega
  have hy : 46 ≤ y := (Nat.le_div_iff_mul_le hqp).mpr (by omega)
  have hy' : 10*y ≤ 5*a := by
    apply Nat.le_of_mul_le_mul_left _ hqp
    rw [show q*(10*y) = 10*(q*y) by ring, show q*(5*a) = 5*(q*a) by ring]
    omega
  obtain ⟨u,hu,hu'⟩ := hpay
  obtain ⟨v,hv,hv'⟩ := base y hy hy'
  obtain ⟨s,hsub,he'⟩ := combine hb hp hnd hd (by omega)
    (hu.trans Nat.properDivisors_subset_divisors) hv
  exact ⟨s,hsub,by rw [he',hu',hv',← heq]⟩
private lemma padPow {a b q : ℕ} (ha : 943294653 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a*q^k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a*q^k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a*q^(k+1) = q*(a*q^k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih
private def Ready (a : ℕ) : Prop := 943294653 ∣ a ∧ 0 < a ∧ Full a
private lemma readyPow {a b q : ℕ} (old : Ready a) (hb : 0 < b) (hd : b ∣ 943294653)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q) (k : ℕ) :
    Ready (a*q^k) :=
  ⟨dvd_trans old.1 (dvd_mul_right _ _), Nat.mul_pos old.2.1 (pow_pos hp.pos k),
    padPow (Nat.le_of_dvd old.2.1 old.1) hb (dvd_trans hd old.1) hp hq hnd rep old.2.2 k⟩
private theorem coreFull {u v y z : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hy : 1 ≤ y) (hz : 1 ≤ z) : Ready (6561*7^u*19^v*23^y*47^z) := by
  have r0 : Ready 943294653 := ⟨dvd_refl _, by decide, seedFull⟩
  have h7 : Pads 243 7 :=
    ofPadTest (ds := [81, 27, 9, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide) (by decide)
    h7 (u-1)
  have h19 : Pads 1701 19 :=
    ofPadTest (ds := [81, 63, 27, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide) (by decide)
    h19 (v-1)
  have h23 : Pads 1701 23 :=
    ofPadTest (ds := [81, 63, 27, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r3 := readyPow r2 (by decide) (by decide) (by decide) (by decide) (by decide)
    h23 (y-1)
  have h47 : Pads 1701 47 :=
    ofPadTest (ds := [81, 63, 27, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r4 := readyPow r3 (by decide) (by decide) (by decide) (by decide) (by decide)
    h47 (z-1)
  have he : 6561*7^u*19^v*23^y*47^z =
      943294653*7^(u-1)*19^(v-1)*23^(y-1)*47^(z-1) := by
    nth_rw 1 [show u = 1+(u-1) by omega]
    nth_rw 1 [show v = 1+(v-1) by omega]
    nth_rw 1 [show y = 1+(y-1) by omega]
    nth_rw 1 [show z = 1+(z-1) by omega]
    rw [pow_add, pow_add, pow_add, pow_add]
    ring
  rw [he]
  exact r4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert1 : PLift (row 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert2 : PLift (row 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert3 : PLift (row 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert4 : PLift (row 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert5 : PLift (row 5 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert6 : PLift (row 6 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert7 : PLift (row 7 = true) := ⟨by decide +kernel⟩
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
private lemma stageOK {u v y z : ℕ}
    (hu : 1 ≤ u) (hu' : u ≤ 7) (hv : 1 ≤ v) (hv' : v ≤ 5)
    (hy : 1 ≤ y) (hy' : y ≤ 4) (hz : 1 ≤ z) (hz' : z ≤ 4) :
    stageP u v y z = true := by
  have hr : row u = true := by
    rcases (show u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact cert1.down
    · exact cert2.down
    · exact cert3.down
    · exact cert4.down
    · exact cert5.down
    · exact cert6.down
    · exact cert7.down
  simp only [row, List.all_eq_true] at hr
  exact hr v (by simp; omega) y (by simp; omega) z (by simp; omega)
private def Needed (n w : ℕ) : Prop :=
  w < 2*n ∧ ¬ 27 ∣ w ∧ ¬ 19 ∣ w ∧ ¬ 23 ∣ w ∧ ¬ 47 ∣ w ∧ ¬ 21 ∣ w
private lemma neededDown {n w p e : ℕ} (h : Needed (n*p^e) (w*sigmaPE p e)) : Needed n w := by
  refine ⟨?_, fun d => h.2.1 (dvd_mul_of_dvd_left d _),
    fun d => h.2.2.1 (dvd_mul_of_dvd_left d _), fun d => h.2.2.2.1 (dvd_mul_of_dvd_left d _),
    fun d => h.2.2.2.2.1 (dvd_mul_of_dvd_left d _), fun d => h.2.2.2.2.2 (dvd_mul_of_dvd_left d _)⟩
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
  simp only [enter, Bool.or_eq_true, Nat.ble_eq, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero] at h
  rcases need with ⟨h1,h2,h3,h4,h5,h6⟩
  exact h.resolve_left (by have hh := not_le_of_gt h1; tauto)
private lemma choice {p lim : ℕ} (pp : p.Prime) (hp : 53 ≤ p) (hl : p < lim) :
    p ∈ choices lim := by
  have rem (d : ℕ) (h1 : 1 < d) (h2 : d < 53) : p % d ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hl, ?_⟩
  simp only [eligible, Bool.and_eq_true, Nat.ble_eq, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨hp,rem 2 (by decide) (by decide)⟩,rem 3 (by decide) (by decide)⟩,
    rem 5 (by decide) (by decide)⟩,rem 7 (by decide) (by decide)⟩,
    rem 11 (by decide) (by decide)⟩,rem 13 (by decide) (by decide)⟩
private lemma growOK {m lim last n w p e : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (pp : p.Prime) (hp : last+2 ≤ p) (hp' : 53 ≤ p)
    (he : 1 ≤ e) (he' : e ≤ 3)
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
private def value (p q r s u v y z i j k l : ℕ) :=
  6561*7^u*19^v*23^y*47^z*p^i*q^j*r^k*s^l
private def total (p q r s u v y z i j k l : ℕ) :=
  9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE 47 z*
    sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l
private lemma limits {p q r s u v y z i j k l : ℕ}
    (hp : 53 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value p q r s u v y z i j k l < total p q r s u v y z i j k l) :
    10 * (total p q r s u v y z i j k l - 2 * value p q r s u v y z i j k l) ≤
      5 * value p q r s u v y z i j k l := by
  have hr' :
      6561*6*18*22*46*52^4 * total p q r s u v y z i j k l ≤
      9841*7*19*23*47*53^4 * value p q r s u v y z i j k l := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (6561*9841)
        (sigma_bound (p := 7) (a := 6) (by decide) u))
        (sigma_bound (p := 19) (a := 18) (by decide) v))
        (sigma_bound (p := 23) (a := 22) (by decide) y))
        (sigma_bound (p := 47) (a := 46) (by decide) z))
        (sigma_bound (p := p) (a := 52) (by omega) i))
        (sigma_bound (p := q) (a := 52) (by omega) j))
        (sigma_bound (p := r) (a := 52) (by omega) k))
        (sigma_bound (p := s) (a := 52) (by omega) l))
    unfold value total
    convert h using 1 <;> ring
  norm_num at hr'
  omega
private lemma estimateP {n w p q r s i j k l x : ℕ} (hx : 1 < x)
    (hp : x ≤ p) (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*p^i*q^j*r^k*s^l) < w*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^4 < w*x^4 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (sigma_bound (a := x-1) (p := p) (by omega) i)
      (sigma_bound (a := x-1) (p := q) (by omega) j))
      (sigma_bound (a := x-1) (p := r) (by omega) k))
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^4)
  apply Nat.lt_of_mul_lt_mul_right (a := p^i*q^j*r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^4 * (w*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring
private lemma estimateQ {n w q r s j k l x : ℕ} (hx : 1 < x)
    (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*q^j*r^k*s^l) < w*sigmaPE q j*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^3 < w*x^3 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul
      (sigma_bound (a := x-1) (p := q) (by omega) j)
      (sigma_bound (a := x-1) (p := r) (by omega) k))
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^3)
  apply Nat.lt_of_mul_lt_mul_right (a := q^j*r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^3 * (w*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring
private lemma estimateR {n w r s k l x : ℕ} (hx : 1 < x)
    (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*r^k*s^l) < w*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^2 < w*x^2 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul
      (sigma_bound (a := x-1) (p := r) (by omega) k)
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^2)
  apply Nat.lt_of_mul_lt_mul_right (a := r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^2 * (w*sigmaPE r k*sigmaPE s l) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring
private lemma estimateS {n w s l x : ℕ} (hx : 1 < x)
    (hs : x ≤ s)
    (hab : 2*(n*s^l) < w*sigmaPE s l) :
    2*n*(x-1)^1 < w*x^1 := by
  have hx' : 0 < x-1 := by omega
  have bound := (sigma_bound (a := x-1) (p := s) (by omega) l)
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^1)
  apply Nat.lt_of_mul_lt_mul_right (a := s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^1 * (w*sigmaPE s l) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring
private lemma sizes {p q r s u v y z i j k l : ℕ}
    (hp : 53 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v y z i j k l < 10^21) :
    u ≤ 7 ∧ v ≤ 5 ∧ y ≤ 4 ∧ z ≤ 4 ∧ i ≤ 3 ∧ j ≤ 3 ∧ k ≤ 3 := by
  have hU : 7 ≤ 7^u := grows (by decide) hu
  have hV : 19 ≤ 19^v := grows (by decide) hv
  have hY : 23 ≤ 23^y := grows (by decide) hy
  have hZ : 47 ≤ 47^z := grows (by decide) hz
  have hI : 53 ≤ p^i := le_trans (by omega) (grows (by omega) hi)
  have hJ : 53 ≤ q^j := le_trans (by omega) (grows (by omega) hj)
  have hK : 53 ≤ r^k := le_trans (by omega) (grows (by omega) hk)
  have hL : 53 ≤ s^l := le_trans (by omega) (grows (by omega) hl)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! h
    have hx : 7^8 ≤ 7^u := Nat.pow_le_pow_right (by decide) h
    have hh : 6561*7^8*19*23*47*53*53*53*53 ≤ value p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hx) hV) hY) hZ) hI) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 19^6 ≤ 19^v := Nat.pow_le_pow_right (by decide) h
    have hh : 6561*7*19^6*23*47*53*53*53*53 ≤ value p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hx) hY) hZ) hI) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 23^5 ≤ 23^y := Nat.pow_le_pow_right (by decide) h
    have hh : 6561*7*19*23^5*47*53*53*53*53 ≤ value p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hx) hZ) hI) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 47^5 ≤ 47^z := Nat.pow_le_pow_right (by decide) h
    have hh : 6561*7*19*23*47^5*53*53*53*53 ≤ value p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hY) hx) hI) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 53^4 ≤ p^i :=
      le_trans (Nat.pow_le_pow_left (by omega : 53 ≤ p) _) (Nat.pow_le_pow_right (by omega) h)
    have hh : 6561*7*19*23*47*53^4*53*53*53 ≤ value p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hY) hZ) hx) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 53^4 ≤ q^j :=
      le_trans (Nat.pow_le_pow_left (by omega : 53 ≤ q) _) (Nat.pow_le_pow_right (by omega) h)
    have hh : 6561*7*19*23*47*53*53^4*53*53 ≤ value p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hY) hZ) hI) hx) hK) hL)
    omega
  · by_contra! h
    have hx : 53^4 ≤ r^k :=
      le_trans (Nat.pow_le_pow_left (by omega : 53 ≤ r) _) (Nat.pow_le_pow_right (by omega) h)
    have hh : 6561*7*19*23*47*53*53*53^4*53 ≤ value p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hY) hZ) hI) hJ) hx) hL)
    omega
private def prefixN (p q r u v y z i j k : ℕ) :=
  6561*7^u*19^v*23^y*47^z*p^i*q^j*r^k
private def prefixW (p q r u v y z i j k : ℕ) :=
  9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE 47 z*sigmaPE p i*sigmaPE q j*sigmaPE r k
private lemma checked {p q r s u v y z i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hp : 53 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v y z i j k l < 10^21)
    (hab : 2 * value p q r s u v y z i j k l < total p q r s u v y z i j k l)
    (need : Needed (prefixN p q r u v y z i j k) (prefixW p q r u v y z i j k)) :
    finish r (prefixN p q r u v y z i j k) (prefixW p q r u v y z i j k) = true := by
  obtain ⟨hu',hv',hy',hz',hi',hj',hk'⟩ := sizes hp hq hr hs hu hv hy hz hi hj hk hl bound
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have sl := grows (by omega : 0 < s) hl
  let a := 6561*7^u*19^v*23^y*47^z
  let b := 9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE 47 z
  have dQ : Needed (a*p^i*q^j) (b*sigmaPE p i*sigmaPE q j) :=
    neededDown (p := r) (e := k) need
  have dP := neededDown dQ
  have dB := neededDown dP
  have sB := enterOK (x := 51) (next := grow 2 217 stageQ) dB
    (stageOK hu hu' hv hv' hy hy' hz hz')
  have bP : a*p^i*p^(2+1) < 10^21 := calc
    _ = a*p^i*p*p*p := by ring
    _ ≤ a*p^i*q^j*r^k*s^l := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) (by omega)
    _ < _ := bound
  have cP := growOK pp hp hp hi hi' bP dP (fun x h1 hx =>
      estimateP h1 hx (by omega) (by omega) (by omega) hab) sB
  have bQ : a*p^i*q^j*q^(1+1) < 10^21 := calc
    _ = a*p^i*q^j*q*q := by ring
    _ ≤ a*p^i*q^j*r^k*s^l := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ < _ := bound
  have cQ := growOK (m := 1) (lim := 720) (next := stageR) pq hq (by omega) hj hj' bQ dQ
    (fun x h1 hx => estimateQ h1 hx (by omega) (by omega) hab) cP
  have bR : a*p^i*q^j*r^k*r^(0+1) < 10^21 := by
    rw [pow_one]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : r ≤ s^l)) bound
  exact growOK (m := 0) (lim := 1420) (next := finish) pr hr (by omega) hk hk' bR need
    (fun x h1 hx => estimateR h1 hx (by omega) hab) cQ
private lemma caps {a p q r s i j k l : ℕ}
    (ha : 20000000 ≤ a)
    (hp : 40 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : a*p^i*q^j*r^k*s^l < 10^21) :
    460*(p+1) ≤ 5*a ∧ 460*(q+1) ≤ 5*(a*p^i) ∧
    460*(r+1) ≤ 5*(a*p^i*q^j) ∧ 460*(s+1) ≤ 5*(a*p^i*q^j*r^k) := by
  have pi := grows (by omega : 0 < p) hi
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have sl := grows (by omega : 0 < s) hl
  have b : 800000000 ≤ a*p^i := le_trans (by decide : 800000000 ≤ 20000000*40)
    (Nat.mul_le_mul ha (by omega))
  have c : 32000000000 ≤ a*p^i*q^j := le_trans (by decide : 32000000000 ≤ 800000000*40)
    (Nat.mul_le_mul b (by omega))
  have d : 1280000000000 ≤ a*p^i*q^j*r^k :=
    le_trans (by decide : 1280000000000 ≤ 32000000000*40) (Nat.mul_le_mul c (by omega))
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    have hx : 20000000*4000*4000*4000*4000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul ha (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 800000000*14000*14000*14000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 32000000000*230000*230000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul c (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 1280000000000*1100000000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul d (by omega)
    omega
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
private lemma lastSquare {a w s e t h : ℕ} (hs : 37 ≤ s)
    (hw : 45 < w) (hh : h+w = 2*a) (ht : t ≤ 45)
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
  have high : t < s^2 := lt_of_lt_of_le (by omega : t < 37^2)
    (Nat.pow_le_pow_left hs 2)
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt high] at congr
  rw [div, show 2+(s-1)=1+s by omega, show 1+(s-1)=s by omega]
  exact congr
private lemma lastStage {a w r s l : ℕ}
    (hd : 943294653 ∣ a) (hr : 40 ≤ r) (hs : r+2 ≤ s) (hl : 1 ≤ l)
    (cap : 460*(s+1) ≤ 5*a) (hw : w < 2*a) (hab : 2*(a*s^l) < w*sigmaPE s l)
    (test : Needed a w → finish r a w = true) :
    gap (w*sigmaPE s l - 2*(a*s^l)) = false := by
  by_contra! bad
  let t := w*sigmaPE s l - 2*(a*s^l)
  have hg : gap t = true := by simpa [t] using bad
  have hv : t = 2 ∨ t = 5 ∨ t = 6 ∨ t = 14 ∨ t = 15 ∨ t = 18 := by simpa only [gap, Bool.or_eq_true, beq_iff_eq, or_assoc] using hg
  have ht : t ≤ 45 := by omega
  have he : w*sigmaPE s l = 2*(a*s^l)+t := by unfold t; omega
  let h := 2*a-w
  have hh : h+w = 2*a := by unfold h; omega
  have hi := estimateS (x := s) (by omega) (le_refl s) hab
  rw [pow_one, pow_one, Nat.mul_sub, Nat.mul_one] at hi
  have upper : h*s < 2*a := by unfold h; rw [Nat.sub_mul]; omega
  have hs' : h*(r+1) < w := by
    have ht := Nat.mul_le_mul_left h (show r+1+1 ≤ s by omega)
    rw [Nat.mul_add, Nat.mul_one] at ht
    omega
  have exclude {d : ℕ} (h1 : d ∣ 943294653) (h2 : ¬ d ∣ t) : ¬ d ∣ w := by
    intro h3
    exact h2 (Nat.dvd_sub (dvd_mul_of_dvd_left h3 _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_trans h1 hd) _) _))
  have info := test ⟨hw,exclude (by decide) (by omega),exclude (by decide) (by omega),
    exclude (by decide) (by omega),exclude (by decide) (by omega),
    exclude (by decide) (by omega)⟩
  simp only [finish, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at info
  obtain ⟨one,many⟩ := info.resolve_left (not_le_of_gt hs')
  have hw' : 45 < w := by
    have hx := estimateS (x := 2) (by decide) (by omega) hab
    norm_num at hx
    omega
  rcases l with _ | _ | e
  · omega
  · have e1 : w = h*s+t := by
      simp [sigmaPE, Nat.mul_add] at he
      rw [show 2*(a*s) = 2*a*s by ring] at he
      unfold h
      rw [Nat.sub_mul]
      omega
    have high : t < h := by
      by_contra! hx
      have h1 := Nat.mul_le_mul_right s hx
      have h2 := Nat.mul_le_mul_right s ht
      omega
    have modEq : w%h = t := by
      nth_rw 1 [e1]
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt high]
    change gap (w%h) = false at one
    rw [modEq, hg] at one
    contradiction
  · have modEq := lastSquare (a := a) (h := h) (s := s) (by omega) hw' hh ht he upper
    change gap ((w*(2+w/h))%((1+w/h)^2)) = false at many
    rw [modEq, hg] at many
    contradiction
private lemma lowDef {n a : ℕ} (ha : 0 < a) (hd : a ∣ n) (hlt : a < n)
    (proper : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∑ d ∈ a.divisors, d < 2*a := by
  have h : ∑ d ∈ a.properDivisors, d < a :=
    proper a (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)
  rw [← Nat.insert_self_properDivisors ha.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega
private lemma noBase {p u v y z : ℕ} (pp : p.Prime) (hp : 53 ≤ p) :
    ¬ p ∣ 6561*7^u*19^v*23^y*47^z :=
  ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp
    (ndvd_pow (p := 3) (e := 8) pp (by decide) (by omega))
    (ndvd_pow pp (by decide) (by omega))) (ndvd_pow pp (by decide) (by omega)))
    (ndvd_pow pp (by decide) (by omega))) (ndvd_pow pp (by decide) (by omega))
private lemma sig6561 : ∑ d ∈ (6561 : ℕ).divisors, d = 9841 := by
  exact (sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 3) 8).trans (by decide)
private lemma sigBase (u v y z : ℕ) :
    ∑ d ∈ (6561*7^u*19^v*23^y*47^z).divisors, d =
      9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE 47 z := by
  have p7 : Nat.Prime 7 := by decide
  have p19 : Nat.Prime 19 := by decide
  have p23 : Nat.Prime 23 := by decide
  have p47 : Nat.Prime 47 := by decide
  have h19 : ¬ 19 ∣ 6561*7^u :=
    ndvd_mul2 p19 (by decide) (ndvd_pow p19 p7 (by decide))
  have h23 : ¬ 23 ∣ 6561*7^u*19^v :=
    ndvd_mul2 p23 (ndvd_mul2 p23 (by decide) (ndvd_pow p23 p7 (by decide)))
      (ndvd_pow p23 p19 (by decide))
  have h47 : ¬ 47 ∣ 6561*7^u*19^v*23^y :=
    ndvd_mul2 p47 (ndvd_mul2 p47 (ndvd_mul2 p47 (by decide) (ndvd_pow p47 p7 (by decide)))
      (ndvd_pow p47 p19 (by decide))) (ndvd_pow p47 p23 (by decide))
  rw [sig_mul_pow p47 h47, sig_mul_pow p23 h23, sig_mul_pow p19 h19,
    sig_mul_pow p7 (by decide), sig6561]
theorem notWeird {p q r s u v y z i j k l : ℕ}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 53 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value p q r s u v y z i j k l < 10^21)
    (hw : (value p q r s u v y z i j k l).Weird)
    (proper : ∀ d ∈ (value p q r s u v y z i j k l).properDivisors, d.Deficient) : False := by
  have hnp := noBase (u := u) (v := v) (y := y) (z := z) pp (by omega)
  have hnq : ¬ q ∣ 6561*7^u*19^v*23^y*47^z*p^i :=
    ndvd_mul2 pq (noBase pq (by omega)) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ 6561*7^u*19^v*23^y*47^z*p^i*q^j :=
    ndvd_mul2 pr (ndvd_mul2 pr (noBase pr (by omega)) (ndvd_pow pr pp (by omega)))
      (ndvd_pow pr pq (by omega))
  have hns : ¬ s ∣ 6561*7^u*19^v*23^y*47^z*p^i*q^j*r^k :=
    ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (noBase ps (by omega))
      (ndvd_pow ps pp (by omega))) (ndvd_pow ps pq (by omega))) (ndvd_pow ps pr (by omega))
  let n := value p q r s u v y z i j k l
  let w := total p q r s u v y z i j k l
  let a := prefixN p q r u v y z i j k
  let b := prefixW p q r u v y z i j k
  have hpre : ∑ d ∈ a.divisors, d = b := by
    unfold a b prefixN prefixW
    rw [sig_mul_pow pr hnr, sig_mul_pow pq hnq, sig_mul_pow pp hnp, sigBase]
  have hsig : ∑ d ∈ n.divisors, d = w := by
    change ∑ d ∈ (a*s^l).divisors, d = b*sigmaPE s l
    rw [sig_mul_pow (A := a) ps hns, hpre]
  have hp1 := pp.pos
  have hq1 := pq.pos
  have hr1 := pr.pos
  have hs1 := ps.pos
  have hn : 0 < n := by unfold n value; positivity
  have hab : 2*n < w := by
    have ha : n < ∑ d ∈ n.properDivisors, d := hw.1
    rw [← hsig, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert
      Nat.self_notMem_properDivisors]
    omega
  obtain ⟨hbase,hpos,hB⟩ := coreFull hu hv hy hz
  have hb := Nat.le_of_dvd hpos hbase
  obtain ⟨cp,cq,cr,cs⟩ := caps (le_trans (by decide : 20000000 ≤ 943294653) hb)
    (by omega : 40 ≤ p) hq hr hs hi hj hk hl bound
  have hpay : Paid n (w-2*n) := by
    by_cases tiny : w-2*n < 46
    · have hcheck := checked pp pq pr hp hq hr hs hu hv hy hz hi hj hk hl bound hab
      have ha : 0 < a := by unfold a prefixN; positivity
      have hda : 943294653 ∣ a := dvd_trans (dvd_trans (dvd_trans hbase
        (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
      have han : a ∣ n := dvd_mul_right _ _
      have hlt : a < n := calc
        _ = a*1 := (Nat.mul_one _).symm
        _ < a*s^l := Nat.mul_lt_mul_of_pos_left
          (lt_of_lt_of_le (by omega : 1 < s) (grows hs1 hl)) ha
      have hw' := lowDef ha han hlt proper
      rw [hpre] at hw'
      have gapOK := lastStage hda (by omega : 40 ≤ r) hs hl cs hw' hab hcheck
      exact seedTiny (dvd_trans hda han) hn tiny gapOK
    · have cap := limits hp hq hr hs hab
      have fP := extend hpos pp hnp cp hB i
      have fQ := extend (by positivity) pq hnq cq fP j
      have fR := extend (by positivity) pr hnr cr fQ k
      exact extend (by positivity) ps hns cs fR l (w-2*n) (by omega) cap
  obtain ⟨T,ht,he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) ht (by rw [hsig]; exact he))
end PrimeTail2594
theorem sub_H2_b8db2d77 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2
  intro closes xs ys hm _
  obtain ⟨hx, hy, hlen⟩ := hm
  rcases xs with _ | ⟨⟨a,b⟩, _ | ⟨⟨c,u⟩, _ | ⟨⟨d,v⟩, _ | ⟨⟨e,y⟩, _ | ⟨⟨f,z⟩, _ | ⟨g,gs⟩⟩⟩⟩⟩⟩ <;>
    simp at hx
  obtain ⟨⟨-, rfl, -, hb⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hy'⟩, ⟨-, rfl, hz⟩⟩ := hx
  subst b
  rcases ys with _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨g,gs⟩⟩⟩⟩⟩ <;>
    simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hp, -, pp, -, hi, ⟨hq, -, pq, -, hj, ⟨hr, -, pr, -, hk, ⟨hs, -, ps, -, hl, -⟩⟩⟩⟩ := hy
  have hp53 : 53 ≤ p := by
    by_contra! h
    have test : ∀ m : Fin 53, 49 ≤ m.val → ¬ m.val.Prime := by decide +kernel
    exact test ⟨p,h⟩ hp pp
  suffices h : ∀ N : ℕ, N = PrimeTail2594.value p q r s u v y z i j k l →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [PrimeTail2594.value, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hw hprop
  exact PrimeTail2594.notWeird pp pq pr ps hp53 hq hr hs hu hv hy' hz hi hj hk hl hN hw hprop
end
theorem sub_H2 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H3_R1_H2_R1.H2 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.main sub_H1_b8db2d77 sub_H2_b8db2d77
end
section
namespace FiveLarger1433
private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)
private def walk (cut test : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | p :: l => cut p || (test p && walk cut test l)
private def gap (x : ℕ) : Bool := x == 2 || x == 5 || x == 6 || x == 14 || x == 15 || x == 18
private def finish (r n w : ℕ) : Bool :=
  let h := 2*n-w
  Nat.ble w (h*(r+1)) ||
    (!gap (w%h) && !gap ((w*(2+w/h))%((1+w/h)^2)))
private def eligible (x : ℕ) : Bool :=
  Nat.ble 53 x && x%2 != 0 && x%3 != 0 && x%5 != 0 && x%7 != 0 && x%11 != 0 && x%13 != 0
private def choices (lim : ℕ) : List ℕ := (List.range lim).filter eligible
private def indices : List ℕ := [1,2,3]
private def cutAt (n w m x : ℕ) : Bool :=
  Nat.ble (10^21) (n*x^(m+2)) ||
    (Nat.blt 1 x && Nat.ble (w*x^(m+2)) (2*n*(x-1)^(m+2)))
private def enter (next : ℕ → ℕ → ℕ → Bool) (x n w : ℕ) : Bool :=
  Nat.ble (2*n) w || w%27 == 0 || w%19 == 0 || w%23 == 0 || w%21 == 0 ||
    next x n w
private def grow (m lim : ℕ) (next : ℕ → ℕ → ℕ → Bool) (last n w : ℕ) : Bool :=
  cutAt n w m lim &&
    walk (cutAt n w m) (fun x => Nat.ble (x+1) (last+2) ||
      walk (fun e => Nat.ble (10^21) (n*x^e*x^(m+1)))
        (fun e => enter next x (n*x^e) (w*sigmaPE x e)) indices)
    (choices lim)
private def stageR := grow 0 245 finish
private def stageQ := grow 1 135 stageR
private def stageP := grow 2 110 stageQ
private def stageX (u v y : ℕ) := enter (grow 3 95 stageP) 51
  (6561*7^u*19^v*23^y) (9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y)
private def row (u : ℕ) : Bool :=
  [1,2,3,4].all fun v => [1,2,3,4].all (stageX u v)
private def mask : List ℕ → ℕ
  | [] => 1
  | d :: l => mask l ||| (mask l <<< d)
private def ordered (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d :: l => Nat.blt d b && (A % d == 0) && ordered A d l
private def central (l : List ℕ) (s : ℕ) : Bool :=
  let ones := 2 ^ (s - 91) - 1
  ((mask l >>> 46) &&& ones) == ones
private def spans : List ℕ → ℕ → Bool
  | [], _ => false
  | d :: l, s =>
    if d ≤ 800 then central (d :: l) s
    else Nat.ble (d + 91) (s - d) && spans l (s - d)
private def Reach (l : List ℕ) (t : ℕ) : Prop :=
  ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = t
private def Paid (a t : ℕ) : Prop :=
  ∃ s ⊆ a.properDivisors, ∑ d ∈ s, d = t
private def Full (a : ℕ) : Prop := ∀ t, 46 ≤ t → 10 * t ≤ 5 * a → Paid a t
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
    (hl : 46 ≤ t) (hu : t + 46 ≤ l.sum) : Reach l t := by
  unfold central at h
  rw [beq_iff_eq] at h
  have hb := congrArg (fun x : ℕ => x.testBit (t - 46)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show t - 46 < l.sum - 91 by omega, decide_true, Bool.and_true,
    show 46 + (t - 46) = t by omega] at hb
  exact ofMask hn t hb
private lemma ofSpans {l : List ℕ} (hn : l.Nodup) (h : spans l l.sum = true)
    (t : ℕ) (hl : 46 ≤ t) (hu : t + 46 ≤ l.sum) : Reach l t := by
  induction l generalizing t with
  | nil => simp at hu
  | cons x xs ih =>
    rw [spans] at h
    split at h
    · exact ofCentral hn h hl hu
    · rw [Bool.and_eq_true, Nat.ble_eq, List.sum_cons, Nat.add_sub_cancel_left] at h
      rw [List.sum_cons] at hu
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
      by_cases hz : t + 46 ≤ xs.sum
      · exact skip (ih hxs h.2 t hl hz)
      · exact addHead hx (ih hxs h.2 (t-x) (by omega) (by omega)) (by omega)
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
private lemma extend {a q : ℕ} (ha : 0 < a) (hp : q.Prime) (hna : ¬ q ∣ a)
    (cap : 460 * (q+1) ≤ 5*a) (base : Full a) (j : ℕ) : Full (a * q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro t hl ht
    have hq := hp.pos
    have hB : 0 < a * q^j := by positivity
    have he : a * q^(j+1) = q * (a * q^j) := by ring
    rw [he] at ht ⊢
    obtain ⟨x,y,hxy,hx,hx',hy⟩ : ∃ x y : ℕ, t = x + q*y ∧ 46 ≤ x ∧
        10*x ≤ 5*a ∧ (y = 0 ∨ 46 ≤ y) := by
      by_cases h : t < 46 * (q+1)
      · exact ⟨t,0,by simp,hl,by omega,Or.inl rfl⟩
      · have hdm := Nat.div_add_mod (t-46) q
        have hm := Nat.mod_lt (t-46) hq
        refine ⟨46 + (t-46)%q, (t-46)/q, by omega, by omega, by omega, Or.inr ?_⟩
        exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have hyl : 10*y ≤ 5 * (a * q^j) := by
      apply Nat.le_of_mul_le_mul_left _ hq
      rw [show q * (10*y) = 10 * (q*y) by ring,
          show q * (5 * (a * q^j)) = 5 * (q * (a * q^j)) by ring]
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
private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a^b := by
  simpa using Nat.pow_le_pow_right ha h
private lemma sigma_bound {p a : ℕ} (h : a+1 ≤ p) (e : ℕ) :
    a * sigmaPE p e ≤ (a+1)*p^e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    have h' : a * sigmaPE p e ≤ p^(e+1) :=
      ih.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ h)
    rw [sigmaPE, Nat.mul_add, Nat.add_mul, one_mul]
    omega
private def seed : List ℕ :=
  [6690033, 2867157, 2230011, 1056321, 955719, 872613, 743337, 352107, 318573, 290871, 247779,
   150903, 124659, 117369, 106191, 96957, 82593, 50301, 45927, 41553, 39123, 35397, 32319,
   27531, 16767, 15309, 13851, 13041, 11799, 10773, 9177, 6561, 5589, 5103, 4617, 4347, 3933,
   3591, 3059, 2187, 1863, 1701, 1539, 1449, 1311, 1197, 729, 621, 567, 513, 483, 437, 399,
   243, 207, 189, 171, 161, 133, 81, 69, 63, 57, 27, 23, 21, 19, 9, 7, 3, 1]
private theorem seedFull : Full 20070099 := by
  have h : ordered 20070099 20070099 seed = true := by decide +kernel
  have hsum : seed.sum = 17719341 := by decide +kernel
  have hcover : spans seed seed.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 hcover t hl (by omega))
private theorem seedTiny {n t : ℕ} (hd : 20070099 ∣ n) (hn : 0 < n)
    (ht : t < 46) (hne : gap t = false) : Paid n t := by
  let l : List ℕ := [27, 23, 21, 19, 9, 7, 3, 1]
  have h : ordered 20070099 20070099 l = true := by decide +kernel
  have test : ∀ i : Fin 46, gap i.val = false → (mask l).testBit i.val = true :=
    by decide +kernel
  exact pay h hd hn (ofMask (ofOrdered h).1 t (test ⟨t,ht⟩ hne))
private def Pads (b q : ℕ) : Prop :=
  ∀ r < q, ∃ x ≤ 121, x % q = r ∧ Paid b x
private def padTest (b q : ℕ) (ds : List ℕ) : Bool :=
  ordered b b ds && (List.range q).all fun r =>
    (List.range 122).any fun x => x % q == r && (mask ds).testBit x
private lemma ofPadTest {b q : ℕ} {ds : List ℕ} (hb : 0 < b)
    (h : padTest b q ds = true) : Pads b q := by
  simp only [padTest, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    beq_iff_eq] at h
  intro r hr
  obtain ⟨x, hx, he, hbit⟩ := h.2 r hr
  exact ⟨x, by omega, he, pay h.1 (dvd_refl _) hb (ofMask (ofOrdered h.1).1 _ hbit)⟩
private lemma liftPaid {a n t : ℕ} (ha : a ∣ n) (hn : 0 < n) (ht : Paid a t) : Paid n t := by
  obtain ⟨s, h, hs⟩ := ht
  refine ⟨s, ?_, hs⟩
  intro d hd
  have h' := Nat.mem_properDivisors.mp (h hd)
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans h'.1 ha, h'.2.trans_le (Nat.le_of_dvd hn ha)⟩
private lemma padStep {a b q : ℕ} (ha : 20070099 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) : Full (q*a) := by
  intro t hl ht
  have hqp := hp.pos
  by_cases hsmall : t ≤ 2283
  · exact liftPaid (dvd_mul_left a q) (Nat.mul_pos hqp (by omega)) (base t hl (by omega))
  obtain ⟨x,hx,he,hpay⟩ := rep (t%q) (Nat.mod_lt t hqp)
  let y := (t-x)/q
  have heq : t = x + q*y := by
    have h1 := Nat.div_add_mod t q
    have h2 := Nat.div_add_mod x q
    have hm : (t-x)%q = 0 := by
      have h3 : q ∣ t-x := by
        rw [show t-x = q*(t/q)-q*(x/q) by omega, ← Nat.mul_sub]
        exact dvd_mul_right _ _
      exact Nat.mod_eq_zero_of_dvd h3
    have h3 := Nat.div_add_mod (t-x) q
    unfold y
    omega
  have hy : 46 ≤ y := (Nat.le_div_iff_mul_le hqp).mpr (by omega)
  have hy' : 10*y ≤ 5*a := by
    apply Nat.le_of_mul_le_mul_left _ hqp
    rw [show q*(10*y) = 10*(q*y) by ring, show q*(5*a) = 5*(q*a) by ring]
    omega
  obtain ⟨u,hu,hu'⟩ := hpay
  obtain ⟨v,hv,hv'⟩ := base y hy hy'
  obtain ⟨s,hsub,he'⟩ := combine hb hp hnd hd (by omega)
    (hu.trans Nat.properDivisors_subset_divisors) hv
  exact ⟨s,hsub,by rw [he',hu',hv',← heq]⟩
private lemma padPow {a b q : ℕ} (ha : 20070099 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a*q^k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a*q^k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a*q^(k+1) = q*(a*q^k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih
private def Ready (a : ℕ) : Prop := 20070099 ∣ a ∧ 0 < a ∧ Full a
private lemma readyPow {a b q : ℕ} (old : Ready a) (hb : 0 < b) (hd : b ∣ 20070099)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q) (k : ℕ) :
    Ready (a*q^k) :=
  ⟨dvd_trans old.1 (dvd_mul_right _ _), Nat.mul_pos old.2.1 (pow_pos hp.pos k),
    padPow (Nat.le_of_dvd old.2.1 old.1) hb (dvd_trans hd old.1) hp hq hnd rep old.2.2 k⟩
private theorem coreFull {u v y : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hy : 1 ≤ y) : Ready (6561*7^u*19^v*23^y) := by
  have r0 : Ready 20070099 := ⟨dvd_refl _, by decide, seedFull⟩
  have h7 : Pads 243 7 :=
    ofPadTest (ds := [81, 27, 9, 3, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide) (by decide)
    h7 (u-1)
  have h19 : Pads 1701 19 :=
    ofPadTest (ds := [81, 63, 27, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide) (by decide)
    h19 (v-1)
  have h23 : Pads 1701 23 :=
    ofPadTest (ds := [81, 63, 27, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r3 := readyPow r2 (by decide) (by decide) (by decide) (by decide) (by decide)
    h23 (y-1)
  have he : 6561*7^u*19^v*23^y =
      20070099*7^(u-1)*19^(v-1)*23^(y-1) := by
    nth_rw 1 [show u = 1+(u-1) by omega]
    nth_rw 1 [show v = 1+(v-1) by omega]
    nth_rw 1 [show y = 1+(y-1) by omega]
    rw [pow_add, pow_add, pow_add]
    ring
  rw [he]
  exact r3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert1 : PLift (row 1 = true) := ⟨by decide +kernel⟩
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
private lemma stageOK {u v y : ℕ}
    (hu : 1 ≤ u) (hu' : u ≤ 1) (hv : 1 ≤ v) (hv' : v ≤ 4)
    (hy : 1 ≤ y) (hy' : y ≤ 4) :
    stageX u v y = true := by
  have hr : row u = true := by
    rw [show u=1 by omega]
    exact cert1.down
  simp only [row, List.all_eq_true] at hr
  exact hr v (by simp; omega) y (by simp; omega)
private def Needed (n w : ℕ) : Prop :=
  w < 2*n ∧ ¬ 27 ∣ w ∧ ¬ 19 ∣ w ∧ ¬ 23 ∣ w ∧ ¬ 21 ∣ w
private lemma neededDown {n w p e : ℕ} (h : Needed (n*p^e) (w*sigmaPE p e)) : Needed n w := by
  refine ⟨?_, fun d => h.2.1 (dvd_mul_of_dvd_left d _),
    fun d => h.2.2.1 (dvd_mul_of_dvd_left d _), fun d => h.2.2.2.1 (dvd_mul_of_dvd_left d _),
    fun d => h.2.2.2.2 (dvd_mul_of_dvd_left d _)⟩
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
  simp only [enter, Bool.or_eq_true, Nat.ble_eq, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero] at h
  rcases need with ⟨h1,h2,h3,h4,h5⟩
  exact h.resolve_left (by have hh := not_le_of_gt h1; tauto)
private lemma choice {p lim : ℕ} (pp : p.Prime) (hp : 53 ≤ p) (hl : p < lim) :
    p ∈ choices lim := by
  have rem (d : ℕ) (h1 : 1 < d) (h2 : d < 53) : p % d ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hl, ?_⟩
  simp only [eligible, Bool.and_eq_true, Nat.ble_eq, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨hp,rem 2 (by decide) (by decide)⟩,rem 3 (by decide) (by decide)⟩,
    rem 5 (by decide) (by decide)⟩,rem 7 (by decide) (by decide)⟩,
    rem 11 (by decide) (by decide)⟩,rem 13 (by decide) (by decide)⟩
private lemma growOK {m lim last n w p e : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (pp : p.Prime) (hp : last+2 ≤ p) (hp' : 53 ≤ p)
    (he : 1 ≤ e) (he' : e ≤ 3)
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
private def value (f p q r s u v y z i j k l : ℕ) :=
  6561*7^u*19^v*23^y*f^z*p^i*q^j*r^k*s^l
private def total (f p q r s u v y z i j k l : ℕ) :=
  9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE f z*
    sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l
private lemma limits {f p q r s u v y z i j k l : ℕ}
    (hf : 53 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value f p q r s u v y z i j k l < total f p q r s u v y z i j k l) :
    10 * (total f p q r s u v y z i j k l - 2 * value f p q r s u v y z i j k l) ≤
      5 * value f p q r s u v y z i j k l := by
  have hr' :
      6561*6*18*22*52^5 * total f p q r s u v y z i j k l ≤
      9841*7*19*23*53^5 * value f p q r s u v y z i j k l := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (6561*9841)
        (sigma_bound (p := 7) (a := 6) (by decide) u))
        (sigma_bound (p := 19) (a := 18) (by decide) v))
        (sigma_bound (p := 23) (a := 22) (by decide) y))
        (sigma_bound (p := f) (a := 52) (by omega) z))
        (sigma_bound (p := p) (a := 52) (by omega) i))
        (sigma_bound (p := q) (a := 52) (by omega) j))
        (sigma_bound (p := r) (a := 52) (by omega) k))
        (sigma_bound (p := s) (a := 52) (by omega) l))
    unfold value total
    convert h using 1 <;> ring
  norm_num at hr'
  omega
private lemma estimateF {n w f p q r s z i j k l x : ℕ} (hx : 1 < x)
    (hf : x ≤ f) (hp : x ≤ p) (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*f^z*p^i*q^j*r^k*s^l) < w*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^5 < w*x^5 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (sigma_bound (a := x-1) (p := f) (by omega) z)
      (sigma_bound (a := x-1) (p := p) (by omega) i))
      (sigma_bound (a := x-1) (p := q) (by omega) j))
      (sigma_bound (a := x-1) (p := r) (by omega) k))
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^5)
  apply Nat.lt_of_mul_lt_mul_right (a := f^z*p^i*q^j*r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^5 * (w*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring
private lemma estimateP {n w p q r s i j k l x : ℕ} (hx : 1 < x)
    (hp : x ≤ p) (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*p^i*q^j*r^k*s^l) < w*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^4 < w*x^4 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (sigma_bound (a := x-1) (p := p) (by omega) i)
      (sigma_bound (a := x-1) (p := q) (by omega) j))
      (sigma_bound (a := x-1) (p := r) (by omega) k))
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^4)
  apply Nat.lt_of_mul_lt_mul_right (a := p^i*q^j*r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^4 * (w*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring
private lemma estimateQ {n w q r s j k l x : ℕ} (hx : 1 < x)
    (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*q^j*r^k*s^l) < w*sigmaPE q j*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^3 < w*x^3 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul
      (sigma_bound (a := x-1) (p := q) (by omega) j)
      (sigma_bound (a := x-1) (p := r) (by omega) k))
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^3)
  apply Nat.lt_of_mul_lt_mul_right (a := q^j*r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^3 * (w*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring
private lemma estimateR {n w r s k l x : ℕ} (hx : 1 < x)
    (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*r^k*s^l) < w*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^2 < w*x^2 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul
      (sigma_bound (a := x-1) (p := r) (by omega) k)
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^2)
  apply Nat.lt_of_mul_lt_mul_right (a := r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^2 * (w*sigmaPE r k*sigmaPE s l) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring
private lemma estimateS {n w s l x : ℕ} (hx : 1 < x)
    (hs : x ≤ s)
    (hab : 2*(n*s^l) < w*sigmaPE s l) :
    2*n*(x-1)^1 < w*x^1 := by
  have hx' : 0 < x-1 := by omega
  have bound := (sigma_bound (a := x-1) (p := s) (by omega) l)
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^1)
  apply Nat.lt_of_mul_lt_mul_right (a := s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^1 * (w*sigmaPE s l) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring
private lemma sizes {f p q r s u v y z i j k l : ℕ}
    (hf : 53 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value f p q r s u v y z i j k l < 10^21) :
    u ≤ 7 ∧ v ≤ 4 ∧ y ≤ 4 ∧ z ≤ 3 ∧ i ≤ 3 ∧ j ≤ 3 ∧ k ≤ 3 := by
  have hU : 7 ≤ 7^u := grows (by decide) hu
  have hV : 19 ≤ 19^v := grows (by decide) hv
  have hY : 23 ≤ 23^y := grows (by decide) hy
  have hZ : 53 ≤ f^z := le_trans hf (grows (by omega) hz)
  have hI : 53 ≤ p^i := le_trans (by omega) (grows (by omega) hi)
  have hJ : 53 ≤ q^j := le_trans (by omega) (grows (by omega) hj)
  have hK : 53 ≤ r^k := le_trans (by omega) (grows (by omega) hk)
  have hL : 53 ≤ s^l := le_trans (by omega) (grows (by omega) hl)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! h
    have hx : 7^8 ≤ 7^u := Nat.pow_le_pow_right (by decide) h
    have hh : 6561*7^8*19*23*53*53*53*53*53 ≤ value f p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hx) hV) hY) hZ) hI) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 19^5 ≤ 19^v := Nat.pow_le_pow_right (by decide) h
    have hh : 6561*7*19^5*23*53*53*53*53*53 ≤ value f p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hx) hY) hZ) hI) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 23^5 ≤ 23^y := Nat.pow_le_pow_right (by decide) h
    have hh : 6561*7*19*23^5*53*53*53*53*53 ≤ value f p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hx) hZ) hI) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 53^4 ≤ f^z :=
      le_trans (Nat.pow_le_pow_left hf _) (Nat.pow_le_pow_right (by omega) h)
    have hh : 6561*7*19*23*53^4*53*53*53*53 ≤ value f p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hY) hx) hI) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 53^4 ≤ p^i :=
      le_trans (Nat.pow_le_pow_left (by omega : 53 ≤ p) _) (Nat.pow_le_pow_right (by omega) h)
    have hh : 6561*7*19*23*53*53^4*53*53*53 ≤ value f p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hY) hZ) hx) hJ) hK) hL)
    omega
  · by_contra! h
    have hx : 53^4 ≤ q^j :=
      le_trans (Nat.pow_le_pow_left (by omega : 53 ≤ q) _) (Nat.pow_le_pow_right (by omega) h)
    have hh : 6561*7*19*23*53*53*53^4*53*53 ≤ value f p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hY) hZ) hI) hx) hK) hL)
    omega
  · by_contra! h
    have hx : 53^4 ≤ r^k :=
      le_trans (Nat.pow_le_pow_left (by omega : 53 ≤ r) _) (Nat.pow_le_pow_right (by omega) h)
    have hh : 6561*7*19*23*53*53*53*53^4*53 ≤ value f p q r s u v y z i j k l :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 6561 hU) hV) hY) hZ) hI) hJ) hx) hL)
    omega
private def prefixN (f p q r u v y z i j k : ℕ) :=
  6561*7^u*19^v*23^y*f^z*p^i*q^j*r^k
private def prefixW (f p q r u v y z i j k : ℕ) :=
  9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k
private lemma checked {f p q r s u v y z i j k l : ℕ}
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hf : 53 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hfixed7 : u = 1) (hv : 1 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value f p q r s u v y z i j k l < 10^21)
    (hab : 2 * value f p q r s u v y z i j k l < total f p q r s u v y z i j k l)
    (need : Needed (prefixN f p q r u v y z i j k) (prefixW f p q r u v y z i j k)) :
    finish r (prefixN f p q r u v y z i j k) (prefixW f p q r u v y z i j k) = true := by
  obtain ⟨-,hv',hy',hz',hi',hj',hk'⟩ := sizes hf hp hq hr hs hu hv hy hz hi hj hk hl bound
  have pi := grows (by omega : 0 < p) hi
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have sl := grows (by omega : 0 < s) hl
  let a := 6561*7^u*19^v*23^y*f^z
  let b := 9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y*sigmaPE f z
  have dQ : Needed (a*p^i*q^j) (b*sigmaPE p i*sigmaPE q j) :=
    neededDown (p := r) (e := k) need
  have dP := neededDown dQ
  have dB := neededDown dP
  have dF := neededDown (p := f) (e := z) dB
  have sF := enterOK (x := 51) (next := grow 3 95 stageP) dF
    (stageOK hu (by omega) hv hv' hy hy')
  have bF : a*f^(3+1) < 10^21 := calc
    _ = a*f*f*f*f := by ring
    _ ≤ a*p^i*q^j*r^k*s^l := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
        (by omega)) (by omega)) (by omega)
    _ < _ := bound
  have sB := growOK (m := 3) (lim := 95) (next := stageP) pf hf hf hz hz'
    bF dB (fun x h1 hx =>
      estimateF h1 hx (by omega) (by omega) (by omega) (by omega) hab) sF
  have bP : a*p^i*p^(2+1) < 10^21 := calc
    _ = a*p^i*p*p*p := by ring
    _ ≤ a*p^i*q^j*r^k*s^l := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) (by omega)
    _ < _ := bound
  have cP := growOK (m := 2) (lim := 110) (next := stageQ) pp hp (by omega) hi hi'
    bP dP (fun x h1 hx =>
      estimateP h1 hx (by omega) (by omega) (by omega) hab) sB
  have bQ : a*p^i*q^j*q^(1+1) < 10^21 := calc
    _ = a*p^i*q^j*q*q := by ring
    _ ≤ a*p^i*q^j*r^k*s^l := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ < _ := bound
  have cQ := growOK (m := 1) (lim := 135) (next := stageR) pq hq (by omega) hj hj'
    bQ dQ
    (fun x h1 hx => estimateQ h1 hx (by omega) (by omega) hab) cP
  have bR : a*p^i*q^j*r^k*r^(0+1) < 10^21 := by
    rw [pow_one]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : r ≤ s^l)) bound
  exact growOK (m := 0) (lim := 245) (next := finish) pr hr (by omega) hk hk'
    bR need
    (fun x h1 hx => estimateR h1 hx (by omega) hab) cQ
private lemma caps {a p q r s i j k l : ℕ}
    (ha : 17000000 ≤ a)
    (hp : 37 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : a*p^i*q^j*r^k*s^l < 10^21) :
    460*(p+1) ≤ 5*a ∧ 460*(q+1) ≤ 5*(a*p^i) ∧
    460*(r+1) ≤ 5*(a*p^i*q^j) ∧ 460*(s+1) ≤ 5*(a*p^i*q^j*r^k) := by
  have pi := grows (by omega : 0 < p) hi
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have sl := grows (by omega : 0 < s) hl
  have b : 600000000 ≤ a*p^i := le_trans (by decide : 600000000 ≤ 17000000*37)
    (Nat.mul_le_mul ha (by omega))
  have c : 22000000000 ≤ a*p^i*q^j := le_trans (by decide : 22000000000 ≤ 600000000*37)
    (Nat.mul_le_mul b (by omega))
  have d : 800000000000 ≤ a*p^i*q^j*r^k :=
    le_trans (by decide : 800000000000 ≤ 22000000000*37) (Nat.mul_le_mul c (by omega))
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    have hx : 17000000*4000*4000*4000*4000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul ha (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 600000000*14000*14000*14000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 22000000000*230000*230000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul c (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 800000000000*1300000000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul d (by omega)
    omega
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
private lemma lastSquare {a w s e t h : ℕ} (hs : 37 ≤ s)
    (hw : 45 < w) (hh : h+w = 2*a) (ht : t ≤ 45)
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
  have high : t < s^2 := lt_of_lt_of_le (by omega : t < 37^2)
    (Nat.pow_le_pow_left hs 2)
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt high] at congr
  rw [div, show 2+(s-1)=1+s by omega, show 1+(s-1)=s by omega]
  exact congr
private lemma lastStage {a w r s l : ℕ}
    (hd : 20070099 ∣ a) (hr : 37 ≤ r) (hs : r+2 ≤ s) (hl : 1 ≤ l)
    (cap : 460*(s+1) ≤ 5*a) (hw : w < 2*a) (hab : 2*(a*s^l) < w*sigmaPE s l)
    (test : Needed a w → finish r a w = true) :
    gap (w*sigmaPE s l - 2*(a*s^l)) = false := by
  by_contra! bad
  let t := w*sigmaPE s l - 2*(a*s^l)
  have hg : gap t = true := by simpa [t] using bad
  have hv : t = 2 ∨ t = 5 ∨ t = 6 ∨ t = 14 ∨ t = 15 ∨ t = 18 := by simpa only [gap, Bool.or_eq_true, beq_iff_eq, or_assoc] using hg
  have ht : t ≤ 45 := by omega
  have he : w*sigmaPE s l = 2*(a*s^l)+t := by unfold t; omega
  let h := 2*a-w
  have hh : h+w = 2*a := by unfold h; omega
  have hi := estimateS (x := s) (by omega) (le_refl s) hab
  rw [pow_one, pow_one, Nat.mul_sub, Nat.mul_one] at hi
  have upper : h*s < 2*a := by unfold h; rw [Nat.sub_mul]; omega
  have hs' : h*(r+1) < w := by
    have ht := Nat.mul_le_mul_left h (show r+1+1 ≤ s by omega)
    rw [Nat.mul_add, Nat.mul_one] at ht
    omega
  have exclude {d : ℕ} (h1 : d ∣ 20070099) (h2 : ¬ d ∣ t) : ¬ d ∣ w := by
    intro h3
    exact h2 (Nat.dvd_sub (dvd_mul_of_dvd_left h3 _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_trans h1 hd) _) _))
  have info := test ⟨hw,exclude (by decide) (by omega),exclude (by decide) (by omega),
    exclude (by decide) (by omega),exclude (by decide) (by omega)⟩
  simp only [finish, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at info
  obtain ⟨one,many⟩ := info.resolve_left (not_le_of_gt hs')
  have hw' : 45 < w := by
    have hx := estimateS (x := 2) (by decide) (by omega) hab
    norm_num at hx
    omega
  rcases l with _ | _ | e
  · omega
  · have e1 : w = h*s+t := by
      simp [sigmaPE, Nat.mul_add] at he
      rw [show 2*(a*s) = 2*a*s by ring] at he
      unfold h
      rw [Nat.sub_mul]
      omega
    have high : t < h := by
      by_contra! hx
      have h1 := Nat.mul_le_mul_right s hx
      have h2 := Nat.mul_le_mul_right s ht
      omega
    have modEq : w%h = t := by
      nth_rw 1 [e1]
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt high]
    change gap (w%h) = false at one
    rw [modEq, hg] at one
    contradiction
  · have modEq := lastSquare (a := a) (h := h) (s := s) (by omega) hw' hh ht he upper
    change gap ((w*(2+w/h))%((1+w/h)^2)) = false at many
    rw [modEq, hg] at many
    contradiction
private lemma lowDef {n a : ℕ} (ha : 0 < a) (hd : a ∣ n) (hlt : a < n)
    (proper : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∑ d ∈ a.divisors, d < 2*a := by
  have h : ∑ d ∈ a.properDivisors, d < a :=
    proper a (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)
  rw [← Nat.insert_self_properDivisors ha.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega
private lemma noFixed {p u v y : ℕ} (pp : p.Prime) (hp : 53 ≤ p) :
    ¬ p ∣ 6561*7^u*19^v*23^y :=
  ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp
    (ndvd_pow (p := 3) (e := 8) pp (by decide) (by omega))
    (ndvd_pow pp (by decide) (by omega))) (ndvd_pow pp (by decide) (by omega)))
    (ndvd_pow pp (by decide) (by omega))
private lemma noBase {p f u v y z : ℕ} (pf : f.Prime) (hf : 53 ≤ f)
    (pp : p.Prime) (hp : f+2 ≤ p) :
    ¬ p ∣ 6561*7^u*19^v*23^y*f^z :=
  ndvd_mul2 pp (noFixed pp (by omega)) (ndvd_pow pp pf (by omega))
private lemma sig6561 : ∑ d ∈ (6561 : ℕ).divisors, d = 9841 := by
  exact (sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 3) 8).trans (by decide)
private lemma sigBase (u v y : ℕ) :
    ∑ d ∈ (6561*7^u*19^v*23^y).divisors, d =
      9841*sigmaPE 7 u*sigmaPE 19 v*sigmaPE 23 y := by
  have p7 : Nat.Prime 7 := by decide
  have p19 : Nat.Prime 19 := by decide
  have p23 : Nat.Prime 23 := by decide
  have h19 : ¬ 19 ∣ 6561*7^u :=
    ndvd_mul2 p19 (by decide) (ndvd_pow p19 p7 (by decide))
  have h23 : ¬ 23 ∣ 6561*7^u*19^v :=
    ndvd_mul2 p23 (ndvd_mul2 p23 (by decide) (ndvd_pow p23 p7 (by decide)))
      (ndvd_pow p23 p19 (by decide))
  rw [sig_mul_pow p23 h23, sig_mul_pow p19 h19,
    sig_mul_pow p7 (by decide), sig6561]
theorem notWeird {f p q r s u v y z i j k l : ℕ}
    (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hf : 53 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 1 ≤ u) (hfixed7 : u = 1) (hv : 1 ≤ v) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value f p q r s u v y z i j k l < 10^21)
    (hw : (value f p q r s u v y z i j k l).Weird)
    (proper : ∀ d ∈ (value f p q r s u v y z i j k l).properDivisors, d.Deficient) : False := by
  have hnf := noFixed (u := u) (v := v) (y := y) pf hf
  have hnp := noBase (u := u) (v := v) (y := y) (z := z) pf hf pp (by omega)
  have hnq : ¬ q ∣ 6561*7^u*19^v*23^y*f^z*p^i :=
    ndvd_mul2 pq (noBase pf hf pq (by omega)) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ 6561*7^u*19^v*23^y*f^z*p^i*q^j :=
    ndvd_mul2 pr (ndvd_mul2 pr (noBase pf hf pr (by omega)) (ndvd_pow pr pp (by omega)))
      (ndvd_pow pr pq (by omega))
  have hns : ¬ s ∣ 6561*7^u*19^v*23^y*f^z*p^i*q^j*r^k :=
    ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (noBase pf hf ps (by omega))
      (ndvd_pow ps pp (by omega))) (ndvd_pow ps pq (by omega))) (ndvd_pow ps pr (by omega))
  let n := value f p q r s u v y z i j k l
  let w := total f p q r s u v y z i j k l
  let a := prefixN f p q r u v y z i j k
  let b := prefixW f p q r u v y z i j k
  have hpre : ∑ d ∈ a.divisors, d = b := by
    unfold a b prefixN prefixW
    rw [sig_mul_pow pr hnr, sig_mul_pow pq hnq, sig_mul_pow pp hnp, sig_mul_pow pf hnf, sigBase]
  have hsig : ∑ d ∈ n.divisors, d = w := by
    change ∑ d ∈ (a*s^l).divisors, d = b*sigmaPE s l
    rw [sig_mul_pow (A := a) ps hns, hpre]
  have hf1 := pf.pos
  have hp1 := pp.pos
  have hq1 := pq.pos
  have hr1 := pr.pos
  have hs1 := ps.pos
  have hn : 0 < n := by unfold n value; positivity
  have hab : 2*n < w := by
    have ha : n < ∑ d ∈ n.properDivisors, d := hw.1
    rw [← hsig, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert
      Nat.self_notMem_properDivisors]
    omega
  obtain ⟨hfixed,hzero,h0⟩ := coreFull hu hv hy
  have before : 6561*7^u*19^v*23^y*f^z*p^i*q^j*r^k < 10^21 := by
    apply lt_of_le_of_lt _ bound
    change _ ≤ _*s^l
    exact Nat.le_mul_of_pos_right _ (pow_pos hs1 _)
  have baseLow := Nat.le_of_dvd hzero hfixed
  have cf := (caps (le_trans (by decide : 17000000 ≤ 20070099) baseLow)
    (by omega : 37 ≤ f) hp hq hr hz hi hj hk before).1
  have hB := extend hzero pf hnf cf h0 z
  have hbase : 20070099 ∣ 6561*7^u*19^v*23^y*f^z :=
    dvd_trans hfixed (dvd_mul_right _ _)
  have hpos : 0 < 6561*7^u*19^v*23^y*f^z := by positivity
  have hb := Nat.le_of_dvd hpos hbase
  obtain ⟨cp,cq,cr,cs⟩ := caps (le_trans (by decide : 17000000 ≤ 20070099) hb)
    (by omega : 37 ≤ p) hq hr hs hi hj hk hl bound
  have hpay : Paid n (w-2*n) := by
    by_cases tiny : w-2*n < 46
    · have hcheck := checked pf pp pq pr hf hp hq hr hs hu hfixed7 hv hy hz hi hj hk hl bound hab
      have ha : 0 < a := by unfold a prefixN; positivity
      have hda : 20070099 ∣ a := dvd_trans (dvd_trans (dvd_trans hbase
        (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
      have han : a ∣ n := dvd_mul_right _ _
      have hlt : a < n := calc
        _ = a*1 := (Nat.mul_one _).symm
        _ < a*s^l := Nat.mul_lt_mul_of_pos_left
          (lt_of_lt_of_le (by omega : 1 < s) (grows hs1 hl)) ha
      have hw' := lowDef ha han hlt proper
      rw [hpre] at hw'
      have gapOK := lastStage hda (by omega : 37 ≤ r) hs hl cs hw' hab hcheck
      exact seedTiny (dvd_trans hda han) hn tiny gapOK
    · have cap := limits hf hp hq hr hs hab
      have fP := extend hpos pp hnp cp hB i
      have fQ := extend (by positivity) pq hnq cq fP j
      have fR := extend (by positivity) pr hnr cr fQ k
      exact extend (by positivity) ps hns cs fR l (w-2*n) (by omega) cap
  obtain ⟨T,ht,he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) ht (by rw [hsig]; exact he))
end FiveLarger1433
theorem sub_H3 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H3_R1_H2_R1.H3
  intro closes xs ys hm _
  obtain ⟨hx, hy, hlen⟩ := hm
  rcases xs with _ | ⟨⟨a,b⟩, _ | ⟨⟨c,u⟩, _ | ⟨⟨d,v⟩, _ | ⟨⟨e,y⟩, _ | ⟨g,gs⟩⟩⟩⟩⟩ <;>
    simp at hx
  obtain ⟨⟨-, rfl, -, hb⟩, ⟨-, rfl, hu, hfixed7⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hy'⟩⟩ := hx
  subst b
  rcases ys with _ | ⟨⟨f,z⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨g,gs⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hf, -, pf, -, hz, rest⟩ := hy
  obtain ⟨hp, -, pp, -, hi, ⟨hq, -, pq, -, hj, ⟨hr, -, pr, -, hk, ⟨hs, -, ps, -, hl, -⟩⟩⟩⟩ := rest
  suffices h : ∀ N : ℕ, N = FiveLarger1433.value f p q r s u v y z i j k l →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [FiveLarger1433.value, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hw hprop
  exact FiveLarger1433.notWeird pf pp pq pr ps hf hp hq hr hs hu (by omega) hv hy' hz hi hj hk hl hN hw hprop
end
section
namespace Odd470H4
open Finset ArithmeticFunction
def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x
lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · have hxlo : a ≤ x - v := by omega
    have hxhi : x - v ≤ b := by omega
    obtain ⟨t, ht, hs⟩ := hcover (x - v) hxlo hxhi
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega
def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)
def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w
lemma testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [Finset.sum_insert hnot, hs]
      omega
def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)
lemma cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb
def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws
lemma cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d; simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1
def GapUpTo (n G : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ G + ∑ x ∈ n.properDivisors.filter (· < d), x
lemma cover_of_fresh_finset_steps {D E : Finset ℕ} {C : ℕ}
    (hcover : Covered D C ((∑ x ∈ D, x) - C))
    (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases hE : E = ∅
    · subst hE
      simpa using hcover
    · obtain ⟨d, hdE, hmax⟩ := Finset.exists_max_image E id (Finset.nonempty_iff_ne_empty.mpr hE)
      let E' := E.erase d
      have hsub : E' ⊂ E := Finset.erase_ssubset hdE
      have hdis' : Disjoint D E' := hdis.mono_right (Finset.erase_subset d E)
      have hfilter_eq : ∀ y ∈ E', E'.filter (· < y) = E.filter (· < y) := by
        intro y hy
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, E']
        constructor
        · rintro ⟨⟨_, hz⟩, hzy⟩; exact ⟨hz, hzy⟩
        · rintro ⟨hz, hzy⟩
          have hzd : z ≠ d := by
            have hyE : y ∈ E := Finset.mem_of_mem_erase hy
            have := hmax y hyE
            simp at this
            omega
          exact ⟨⟨hzd, hz⟩, hzy⟩
      have hstep' : ∀ y ∈ E', y + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ E'.filter (· < y), x) + 1 := by
        intro y hy
        rw [hfilter_eq y hy]
        exact hstep y (Finset.mem_of_mem_erase hy)
      have hcov' := ih E' hsub hdis' hstep'
      have hflt_d : E.filter (· < d) = E' := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, E']
        constructor
        · rintro ⟨hz, hzd⟩; exact ⟨Nat.ne_of_lt hzd, hz⟩
        · rintro ⟨hne, hz⟩
          have := hmax z hz
          simp at this
          exact ⟨hz, lt_of_le_of_ne this hne⟩
      have hsd := hstep d hdE
      rw [hflt_d] at hsd
      have hd_not : d ∉ D ∪ E' := by
        simp only [Finset.mem_union, Finset.mem_erase, not_or, E']
        exact ⟨Finset.disjoint_right.mp hdis hdE, fun h => h.1 rfl⟩
      have hsumE : ∑ x ∈ E, x = d + ∑ x ∈ E', x :=
        (Finset.add_sum_erase E (fun x : ℕ => x) hdE).symm
      have hstep_ins : C + d ≤ ((∑ x ∈ D, x) + ∑ x ∈ E', x) - C + 1 := by omega
      have hins := subsetSumIntervalInsert hd_not hcov' hstep_ins
      have hunion : insert d (D ∪ E') = D ∪ E := by
        rw [← Finset.union_insert, Finset.insert_erase hdE]
      rw [hunion] at hins
      rw [hsumE]
      have heq_end : ((∑ x ∈ D, x) + ∑ x ∈ E', x) - C + d =
          ((∑ x ∈ D, x) + (d + ∑ x ∈ E', x)) - C := by omega
      rwa [heq_end] at hins
lemma cover_raise_existing_prime {n q C G : ℕ}
    (hn : 0 < n) (hq : q.Prime) (hqn : q ∣ n)
    (hgap : GapUpTo n G)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hbound : q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1) :
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  let u := ordCompl[q] n
  have hu_pos : 0 < u := Nat.pos_of_ne_zero (Nat.ordCompl_pos q hn.ne').ne'
  have hqu : ¬ q ∣ u := Nat.not_dvd_ordCompl hq hn.ne'
  have ha_pos : 0 < n.factorization q := Nat.Prime.factorization_pos_of_dvd hq hn.ne' hqn
  have hnq_eq : u * q ^ n.factorization q = n := by
    rw [mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self n q
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors :=
    (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ n.factorization q := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha_pos
    have hult : u < n := by
      rw [← hnq_eq]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu_pos
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (hnq_eq ▸ dvd_mul_right u _), (Nat.le_of_dvd hu_pos hdu).trans_lt hult⟩
  have hstep : ∀ d ∈ E, d + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ E.filter (· < d), x) + 1 := by
    intro d hd
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr
            ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    rw [← hIsum] at hgw
    change q * G + 2 * C ≤ (∑ x ∈ u.divisors, x) + 1 at hbound
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf
lemma cover_mul_fresh_prime {n q C G : ℕ}
    (hn : 0 < n) (hq : q.Prime) (hqn : ¬ q ∣ n)
    (hgap : GapUpTo n G)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hbound1 : q * G + 2 * C ≤ (∑ d ∈ n.properDivisors, d) + 1)
    (hbound2 : n + 2 * C ≤ (q + 1) * (∑ d ∈ n.properDivisors, d) + 1) :
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  let D := n.properDivisors
  let M := D.image (q * ·)
  have hDisDM : Disjoint D M := by
    apply Finset.disjoint_left.mpr
    intro x hx hxM
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxM
    exact hqn ((dvd_mul_right q y).trans (Nat.mem_properDivisors.mp hx).1)
  have hstepM : ∀ d ∈ M, d + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ M.filter (· < d), x) + 1 := by
    intro d hd
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
    have hfilt : (D.filter (· < w)).image (q * ·) ⊆ M.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨y, hyD, rfl⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hfilt
    rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum] at hle
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    dsimp only [D] at hle ⊢
    omega
  have hcov1 := cover_of_fresh_finset_steps hcover hDisDM hstepM
  have hsumM : ∑ x ∈ M, x = q * ∑ x ∈ D, x := by
    unfold M
    rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
  rw [hsumM] at hcov1
  have hn_not : n ∉ D ∪ M := by
    simp only [Finset.mem_union, not_or]
    refine ⟨fun h => lt_irrefl n (Nat.mem_properDivisors.mp h).2, fun h => ?_⟩
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h
    exact hqn ⟨y, hy.symm⟩
  have hstep_n : C + n ≤ ((∑ x ∈ D, x) + q * ∑ x ∈ D, x) - C + 1 := by
    have : (q + 1) * (∑ x ∈ D, x) = (∑ x ∈ D, x) + q * ∑ x ∈ D, x := by ring
    dsimp only [D] at this ⊢
    omega
  have hcov2 := subsetSumIntervalInsert hn_not hcov1 hstep_n
  have hunion : insert n (D ∪ M) = (n * q).properDivisors := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Nat.mem_properDivisors, D, M]
    constructor
    · rintro (hxn | ⟨hd, hlt⟩ | ⟨y, ⟨hy, hylt⟩, rfl⟩)
      · rw [hxn]
        exact ⟨dvd_mul_right n q, by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hn⟩
      · exact ⟨hd.trans (dvd_mul_right n q), hlt.trans (by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hn)⟩
      · exact ⟨mul_comm n q ▸ mul_dvd_mul_left q hy, mul_comm n q ▸ Nat.mul_lt_mul_of_pos_left hylt hq.pos⟩
    · rintro ⟨hdvd, hlt⟩
      by_cases hqx : q ∣ x
      · obtain ⟨y, rfl⟩ := hqx
        refine Or.inr (Or.inr ⟨y, ⟨?_, ?_⟩, rfl⟩)
        · exact (Nat.mul_dvd_mul_iff_left hq.pos).mp (mul_comm n q ▸ hdvd)
        · exact (Nat.mul_lt_mul_left hq.pos).mp (mul_comm n q ▸ hlt)
      · have hcop := (hq.coprime_iff_not_dvd.mpr hqx).symm
        have hxn : x ∣ n := hcop.dvd_of_dvd_mul_right hdvd
        rcases eq_or_lt_of_le (Nat.le_of_dvd hn hxn) with rfl | hxlt
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hxn, hxlt⟩)
  have hsum_eq : ∑ d ∈ (n * q).properDivisors, d = (∑ x ∈ D, x) + q * ∑ x ∈ D, x + n := by
    rw [← hunion, Finset.sum_insert hn_not, Finset.sum_union hDisDM, hsumM]
    ring
  rw [hunion] at hcov2
  have heq_hi : ((∑ x ∈ D, x) + q * ∑ x ∈ D, x) - C + n =
      (∑ d ∈ (n * q).properDivisors, d) - C := by
    rw [hsum_eq]
    omega
  rwa [heq_hi] at hcov2
lemma properDivisors_sum_mul_prime_ge {a q : ℕ} (_ha : 0 < a) (hq : q.Prime) :
    q * (∑ d ∈ a.properDivisors, d) ≤ ∑ d ∈ (a * q).properDivisors, d := by
  have himg : a.properDivisors.image (q * ·) ⊆ (a * q).properDivisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
    rw [mul_comm a q]
    exact Nat.mem_properDivisors.mpr
      ⟨mul_dvd_mul_left q hdvd, Nat.mul_lt_mul_of_pos_left hlt hq.pos⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) himg
  rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum] at hle
  exact hle
lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = ∑ d ∈ n.divisors, d - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := @Nat.sum_divisors_eq_sum_properDivisors_add_self n
  omega
def Strong (n : ℕ) : Prop :=
  140490693 ≤ n ∧ 3 * n ≤ 4 * (∑ d ∈ n.properDivisors, d) ∧
  Covered n.properDivisors 19 ((∑ d ∈ n.properDivisors, d) - 19)
lemma Strong.gap {n : ℕ} (h : Strong n) : GapUpTo n 19 := by
  rintro d hd
  obtain ⟨hl, hm, hc⟩ := h
  obtain ⟨hdv, _⟩ := Nat.mem_properDivisors.mp hd
  have hd2 : 2 * d ≤ n := by
    obtain ⟨a, ha⟩ := hdv
    have hh : 2 ≤ a := by
      by_contra! h
      interval_cases a <;> simp_all
    simpa [ha, mul_comm d a] using Nat.mul_le_mul_right d hh
  by_cases hh : d ≤ 19
  · omega
  obtain ⟨t, ht, he⟩ := hc (d - 1) (by omega) (by omega)
  have hs : t ⊆ n.properDivisors.filter (· < d) := by
    intro x hx
    have hxle := single_le_sum (f := fun z : ℕ => z) (fun _ _ => Nat.zero_le _) hx
    exact mem_filter.mpr ⟨ht hx, by omega⟩
  have := sum_le_sum_of_subset (f := fun x : ℕ => x) hs
  omega
lemma Strong.mul {n q : ℕ} (h : Strong n) (hq : q.Prime)
    (budget : ∃ u, u ∣ n ∧ ¬ q ∣ u ∧ 26 * q + 50 ≤ u) : Strong (n * q) := by
  obtain ⟨u, hu, hqu, hub⟩ := budget
  have hn := h.1
  have hn0 : 0 < n := by omega
  have hu' := Nat.le_of_dvd hn0 hu
  have hp := hq.two_le
  have ht := h.2.1
  refine ⟨hn.trans (Nat.le_mul_of_pos_right _ hq.pos), ?_, ?_⟩
  · have hs := properDivisors_sum_mul_prime_ge hn0 hq
    nlinarith [Nat.mul_le_mul_left q ht]
  by_cases hd : q ∣ n
  · apply cover_raise_existing_prime hn0 hq hd h.gap h.2.2
    have huq : u ∣ ordCompl[q] n := by
      have hh := (hq.coprime_iff_not_dvd.mpr hqu).symm.pow_right (n.factorization q)
      exact hh.dvd_of_dvd_mul_left (by rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hu)
    have hmem := Nat.mem_divisors.mpr ⟨huq, (Nat.ordCompl_pos q hn0.ne').ne'⟩
    have := single_le_sum (f := fun z : ℕ => z) (fun _ _ => Nat.zero_le _) hmem
    omega
  · apply cover_mul_fresh_prime hn0 hq hd h.gap h.2.2
    · omega
    · nlinarith
lemma Strong.times {n m : ℕ} (h : Strong n) (hm : 0 < m)
    (budget : ∀ q : ℕ, q.Prime → q ∣ m → ∃ u, u ∣ n ∧ ¬ q ∣ u ∧ 26 * q + 50 ≤ u) :
    Strong (n * m) := by
  induction m using induction_on_primes with
  | zero => omega
  | one => simpa
  | prime_mul q k hq ih =>
    have hk := ih (Nat.pos_of_mul_pos_left hm)
      (fun p hp hpk => budget p hp (dvd_mul_of_dvd_right hpk q))
    obtain ⟨u, hu, hqu, hub⟩ := budget q hq (dvd_mul_right q k)
    rw [mul_comm q k, ← mul_assoc]
    exact hk.mul hq ⟨u, dvd_mul_of_dvd_left hu k, hqu, hub⟩
lemma Strong.power {n p e : ℕ} (h : Strong n) (hp : p.Prime)
    (hpn : ¬ p ∣ n) (hb : 26 * p + 50 ≤ n) : Strong (n * p ^ e) := by
  apply h.times (pow_pos hp.pos _)
  intro q hq hqe
  have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqe)
  subst q
  exact ⟨n, dvd_refl _, hpn, hb⟩
lemma base_sum : ∑ d ∈ Nat.properDivisors 140490693, d = 128759067 := by
  have h : sigma 1 140490693 = 269249760 := by
    rw [show (140490693 : ℕ) = 3^8 * (7^2 * (19^1 * 23^1)) by decide]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^8) (7^2 * (19^1 * 23^1))),
        isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7^2) (19^1 * 23^1)),
        isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (19^1) (23^1)),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 19),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 23)]
    norm_num [Finset.sum_range_succ]
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  exact Nat.add_right_cancel (h.trans (by decide : (269249760 : ℕ) = 128759067 + 140490693))
def seed : List ℕ := [1, 3, 7, 9, 19, 21, 23, 27, 49, 57, 63, 69, 81]
def extra : List ℕ :=
  [133, 147, 161, 171, 189, 207, 243, 399, 437, 441, 483, 513, 567, 621, 729, 931,
   1127, 1197, 1311, 1323, 1449, 1539, 1701, 1863, 2187, 2793, 3059, 3381, 3591, 3933,
   3969, 4347, 4617, 5103, 5589, 6561, 8379, 9177, 10143, 10773, 11799, 11907, 13041,
   13851, 15309, 16767, 21413, 25137, 27531, 30429, 32319, 35397, 35721, 39123, 41553,
   45927, 50301, 64239, 75411, 82593, 91287, 96957, 106191, 107163, 117369, 124659,
   150903, 192717, 226233, 247779, 273861, 290871, 318573, 321489, 352107, 578151,
   678699, 743337, 821583, 872613, 955719, 1056321, 1734453, 2036097, 2230011, 2464749,
   2867157, 5203359, 6108291, 6690033, 7394247, 15610077, 20070099, 46830231]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
lemma base_strong : Strong 140490693 := by
  unfold Strong
  rw [base_sum]
  refine ⟨by decide, by decide, ?_⟩
  have hseed : Covered seed.toFinset 19 410 :=
    cover_of_bitIntervalOk (by decide) (by decide +kernel)
  have hc := cover_of_growIntervalOk (ws := extra) (by decide +kernel) hseed (by decide +kernel)
  have sub : (seed ++ extra).toFinset ⊆ Nat.properDivisors 140490693 := by
    intro x hx
    apply Nat.mem_properDivisors.mpr
    exact (show ∀ x ∈ seed ++ extra, x ∣ 140490693 ∧ x < 140490693 by decide +kernel) x
      (List.mem_toFinset.mp hx)
  intro x hl hu
  obtain ⟨t, ht, he⟩ := hc x hl (hu.trans (by decide))
  exact ⟨t, ht.trans sub, he⟩
def holes : List ℕ := [2, 5, 6, 14, 15, 18]
def coeff (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ
  | 0, _, _, _, _, _ => 0
  | k + 1, a, b, x, y, neg =>
    if b = 0 then (if neg then x else m - x)
    else coeff m k b (a % b) y (x + a / b * y) (!neg)
def outside (b s g w e : ℕ) : Bool :=
  e % g != 0 || decide (10^21 * g ≤ b * (w * e % s))
def reject (b s : ℕ) : Bool :=
  let g := Nat.gcd (2 * b) s
  let w := coeff s 100 s (2 * b) 0 1 true
  (2 * b * w + g) % s == 0 && holes.all (outside b s g w)
def common (b s : ℕ) : Bool :=
  let g := Nat.gcd (2 * b) s
  !(holes.any fun e => e % g == 0)
def cut (b s r p : ℕ) : Bool :=
  decide (10^21 ≤ b * p ^ r) || decide (s * p ^ r ≤ 2 * b * (p - 1) ^ r)
def powers (b s p low : ℕ) (step : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, v, t =>
    let z := v * p
    let u := t * p + 1
    let x := b * z
    let y := s * u
    decide (10^21 ≤ x * low) ||
      (step x y && powers b s p low step k z u)
def scan (b s r : ℕ) (step : ℕ → ℕ → List ℕ → Bool) : List ℕ → Bool
  | [] => cut b s (r + 1) 300
  | p :: ps =>
    cut b s (r + 1) p ||
    (powers b s p (p ^ r) (fun x y => step x y ps) 71 1 1 && scan b s r step ps)
def run : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | r + 1, b, s, ps =>
    decide (2 * b ≤ s) || common b s ||
    (decide (r ≤ 1) && reject b s) ||
    scan b s r (run r) ps
def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geom p e * p + 1
def fixedSpec (r minLo : ℕ) (ps : List ℕ) : List (ℕ × ℕ × Bool) → ℕ → ℕ → Bool
  | [], b, s => run r b s ps
  | (q, e0, exact) :: qs, b, s =>
    if exact then
      fixedSpec r minLo ps qs (b * q ^ e0) (s * geom q e0)
    else
      let low := (qs.map fun (p, e, _) => p ^ e).prod * minLo ^ r
      powers b s q low (fixedSpec r minLo ps qs) 71 (q ^ (e0 - 1)) (geom q (e0 - 1))
def factor40 : ℕ := 815915283247897734345611269596115894272000000000
def list_main : List ℕ :=
  [67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]
def valF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: xs => p ^ e * valF xs
def sumF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: xs => geom p e * sumF xs
def Valid (xs : List (ℕ × ℕ)) : Prop :=
  (∀ a ∈ xs, a.1.Prime ∧ 0 < a.2) ∧ xs.Pairwise (fun a b => a.1 < b.1)
lemma Valid.tail {a : ℕ × ℕ} {xs : List (ℕ × ℕ)} (h : Valid (a :: xs)) : Valid xs :=
  ⟨fun x hx => h.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp h.2).2⟩
lemma Valid.lo {p e : ℕ} {xs : List (ℕ × ℕ)} (h : Valid ((p, e) :: xs)) :
    ∀ x ∈ xs, p + 1 ≤ x.1 := (List.pairwise_cons.mp h.2).1
lemma valF_map (xs : List (ℕ × ℕ)) :
    valF xs = (xs.map fun (p, e) => p ^ e).prod := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a; simp [valF, ih]
lemma geom_eq_sum (p e : ℕ) : geom p e = ∑ k ∈ Finset.range (e + 1), p ^ k := by
  induction e with
  | zero => simp [geom]
  | succ e ih => rw [geom_sum_succ, ← ih, geom, Nat.mul_comm p]
lemma geom_step (p i : ℕ) : geom p (i + 1) = geom p i * p + 1 := rfl
lemma geom_lb (p i : ℕ) : p ^ i ≤ geom p i := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    rw [geom, pow_succ]
    exact le_trans (Nat.mul_le_mul_right p ih) (Nat.le_succ _)
lemma Valid.sigma {xs : List (ℕ × ℕ)} (h : Valid xs) : sigma 1 (valF xs) = sumF xs := by
  induction xs with
  | nil => simp [valF, sumF]
  | cons a xs ih =>
    obtain ⟨p, e⟩ := a
    have hp : p.Prime := (h.1 _ (.head _)).1
    have hc : p.Coprime (valF xs) := by
      rw [valF_map]
      apply Nat.coprime_list_prod_right_iff.mpr
      intro z hz
      obtain ⟨⟨q, f⟩, hq, rfl⟩ := List.mem_map.mp hz
      have hq' : q.Prime := (h.tail.1 _ hq).1
      have hlt : p < q := h.lo _ hq
      exact (hp.coprime_iff_not_dvd.mpr (fun hd =>
        hlt.ne ((Nat.prime_dvd_prime_iff_eq hp hq').mp hd))).pow_right f
    rw [valF, sumF, isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left e),
      sigma_one_apply_prime_pow hp, ← geom_eq_sum, ih h.tail]
lemma sumF_lb (xs : List (ℕ × ℕ)) : valF xs ≤ sumF xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    cases a
    rw [valF, sumF]
    exact Nat.mul_le_mul (geom_lb _ _) ih
lemma Valid.min {xs : List (ℕ × ℕ)} (h : Valid xs) :
    (xs.map Prod.fst).prod ≤ valF xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    obtain ⟨p, e⟩ := a
    obtain ⟨hp, he⟩ := h.1 (p, e) (.head _)
    have hl : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    rw [pow_one] at hl
    rw [List.map_cons, List.prod_cons, valF]
    exact Nat.mul_le_mul hl (ih h.tail)
lemma Valid.bounds {xs : List (ℕ × ℕ)} (h : Valid xs) {p : ℕ} (hp : 2 ≤ p)
    (lo : ∀ a ∈ xs, p ≤ a.1) :
    p ^ xs.length ≤ valF xs ∧ sumF xs * (p - 1) ^ xs.length ≤ valF xs * p ^ xs.length := by
  induction xs with
  | nil => simp [valF, sumF]
  | cons a xs ih =>
    obtain ⟨q, e⟩ := a
    have hpq : p ≤ q := lo _ (.head _)
    have he : 1 ≤ e := (h.1 _ (.head _)).2
    have hq : 1 ≤ q := by omega
    obtain ⟨hb, hs⟩ := ih h.tail (fun a ha => lo a (.tail _ ha))
    have hg : geom q e * (q - 1) ≤ q ^ e * q := by
      rw [geom_eq_sum, geom_sum_mul_of_one_le hq, pow_succ]
      exact Nat.sub_le _ _
    have hg' : geom q e * (p - 1) ≤ q ^ e * p := by
      have hh := Nat.mul_le_mul_right (q - p) (geom_lb q e)
      rw [Nat.mul_sub_left_distrib, Nat.mul_one] at hg ⊢
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib] at hh
      have h2 := Nat.mul_le_mul_left (geom q e) hpq
      have h3 := Nat.mul_le_mul_left (q ^ e) hpq
      omega
    have hqe : q ≤ q ^ e := by simpa using (Nat.pow_le_pow_right hq he : q ^ 1 ≤ q ^ e)
    simp only [valF, sumF, List.length_cons, pow_succ]
    constructor
    · rw [mul_comm (p ^ xs.length)]
      exact Nat.mul_le_mul (hpq.trans hqe) hb
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul hg' hs
structure Live (b s : ℕ) (xs : List (ℕ × ℕ)) : Prop where
  valid : Valid xs
  pos : 0 < b
  cap : b * valF xs < 10^21
  tiny : ∃ e ∈ holes, s * sumF xs = 2 * (b * valF xs) + e
lemma Live.tail {b s p i : ℕ} {xs : List (ℕ × ℕ)} (h : Live b s ((p, i) :: xs)) :
    Live (b * p ^ i) (s * geom p i) xs := by
  have hp : p.Prime := (h.valid.1 _ (.head _)).1
  refine ⟨h.valid.tail, Nat.mul_pos h.pos (pow_pos hp.pos _), ?_, ?_⟩
  · rw [mul_assoc]
    exact h.cap
  · obtain ⟨e, he, eq⟩ := h.tiny
    exact ⟨e, he, by rw [mul_assoc, mul_assoc b]; exact eq⟩
lemma Live.uncommon {b s : ℕ} {xs : List (ℕ × ℕ)} (h : Live b s xs) :
    common b s = false := by
  obtain ⟨e, he, eq⟩ := h.tiny
  have hg := Nat.gcd_dvd_left (2 * b) s
  have hg' := Nat.gcd_dvd_right (2 * b) s
  have hd := dvd_mul_of_dvd_left hg' (sumF xs)
  rw [eq, ← Nat.mul_assoc] at hd
  have he' := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hg (valF xs))).mpr hd
  simp only [common, Bool.not_eq_false', List.any_eq_true, beq_iff_eq]
  exact ⟨e, he, Nat.mod_eq_zero_of_dvd he'⟩
lemma Live.accept {b s : ℕ} {xs : List (ℕ × ℕ)} (h : Live b s xs) :
    reject b s = false := by
  obtain ⟨e, he, eq⟩ := h.tiny
  let g := Nat.gcd (2 * b) s
  let w := coeff s 100 s (2 * b) 0 1 true
  have hg : g ∣ 2 * b := Nat.gcd_dvd_left _ _
  have hg' : g ∣ s := Nat.gcd_dvd_right _ _
  have hd := dvd_mul_of_dvd_left hg' (sumF xs)
  rw [eq, ← Nat.mul_assoc] at hd
  have he' : g ∣ e := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hg (valF xs))).mpr hd
  apply Bool.eq_false_iff.mpr
  intro hr
  simp only [reject, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hr
  have hm : 2 * b * w + g ≡ 0 [MOD s] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hr.1)
  have hn : 2 * b * valF xs + e ≡ 0 [MOD s] := Nat.modEq_zero_iff_dvd.mpr
    ⟨sumF xs, by rw [Nat.mul_assoc]; exact eq.symm⟩
  have hc : w * e ≡ g * valF xs [MOD s] := by
    have hh := (hn.mul_left w).trans (by simpa using (hm.mul_right (valF xs)).symm :
      w * 0 ≡ (2 * b * w + g) * valF xs [MOD s])
    rw [mul_add, add_mul, show w * (2 * b * valF xs) = 2 * b * w * valF xs by ac_rfl] at hh
    exact Nat.ModEq.add_left_cancel' _ hh
  have hl : w * e % s ≤ g * valF xs := le_trans hc.le (Nat.mod_le _ _)
  have ht : outside b s g w e = true := hr.2 e he
  simp only [outside, Nat.mod_eq_zero_of_dvd he', bne_self_eq_false, Bool.false_or,
    decide_eq_true_eq] at ht
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left s (Nat.mul_pos (by decide) h.pos)
  have hb := ht.trans (Nat.mul_le_mul_left b hl)
  rw [mul_left_comm b g, mul_comm (10^21)] at hb
  exact (Nat.mul_lt_mul_of_pos_left h.cap hg0).not_ge hb
lemma Live.def {b s p i : ℕ} {xs : List (ℕ × ℕ)} (h : Live b s ((p, i) :: xs)) (hb : 10 ≤ b) :
    s < 2 * b := by
  obtain ⟨e, he, eq⟩ := h.tiny
  have he' : e ≤ 18 := by simp [holes] at he; omega
  have hi : 0 < i := (h.valid.1 _ (.head _)).2
  have hpos : 1 ≤ valF xs :=
    le_trans (List.prod_pos (fun z hz => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
      exact (h.valid.tail.1 a ha).1.pos)) h.valid.tail.min
  have hh : p ^ i + 1 ≤ geom p i := by
    obtain _ | i := i
    · omega
    rw [geom_step, pow_succ]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (geom_lb _ _)) _
  have hs : valF ((p, i) :: xs) + 1 ≤ sumF ((p, i) :: xs) := by
    rw [valF, sumF]
    have := Nat.mul_le_mul hh (sumF_lb xs)
    rw [add_mul, one_mul] at this
    omega
  by_contra! hle
  have hh' := Nat.mul_le_mul hle hs
  rw [eq, mul_add, mul_one, mul_assoc] at hh'
  omega
lemma Live.nocut {b s p : ℕ} {xs : List (ℕ × ℕ)} (h : Live b s xs)
    (hp : 2 ≤ p) (lo : ∀ a ∈ xs, p ≤ a.1) : cut b s xs.length p = false := by
  obtain ⟨hv, hs⟩ := h.valid.bounds hp lo
  have h1 := lt_of_le_of_lt (Nat.mul_le_mul_left b hv) h.cap
  obtain ⟨e, he, eq⟩ := h.tiny
  have he' : 0 < e := by simp [holes] at he; omega
  have h2 : 2 * b * (p - 1) ^ xs.length < s * p ^ xs.length := by
    have ht : 2 * b * valF xs < s * sumF xs := by rw [eq, mul_assoc]; omega
    have hp' : 0 < (p - 1) ^ xs.length := pow_pos (by omega) _
    have hl := (Nat.mul_lt_mul_of_pos_right ht hp').trans_le
      (by rw [mul_assoc]; exact Nat.mul_le_mul_left s hs :
        s * sumF xs * (p - 1) ^ xs.length ≤ s * (valF xs * p ^ xs.length))
    rw [mul_right_comm (2 * b), mul_comm (valF xs) (p ^ xs.length), ← mul_assoc s] at hl
    exact lt_of_mul_lt_mul_right hl (Nat.zero_le _)
  simp only [cut, decide_eq_false h1.not_ge, decide_eq_false h2.not_ge, Bool.false_or]
lemma powers_extract_from {b s p u e0 i : ℕ} {step : ℕ → ℕ → Bool} (hp : 0 < p)
    (he0 : 1 ≤ e0) (hi : e0 ≤ i) (live : b * p ^ i * u < 10^21)
    (h : powers b s p u step 71 (p ^ (e0 - 1)) (geom p (e0 - 1)) = true) :
    step (b * p ^ i) (s * geom p i) = true := by
  suffices aux : ∀ fuel done : ℕ, done < i →
      powers b s p u step fuel (p ^ done) (geom p done) = true →
      step (b * p ^ i) (s * geom p i) = true by
    exact aux 71 (e0 - 1) (by omega) h
  intro fuel
  induction fuel with
  | zero => simp [powers]
  | succ k ih =>
    intro d hd ok
    have hh := lt_of_le_of_lt (Nat.mul_le_mul_right u
      (Nat.mul_le_mul_left b (Nat.pow_le_pow_right hp hd))) live
    rw [powers, ← pow_succ, ← geom_step, decide_eq_false hh.not_ge, Bool.false_or,
      Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le (show d + 1 ≤ i from hd) with he | hl
    · exact he ▸ ok.1
    · exact ih _ hl ok.2
lemma powers_extract {b s p u i : ℕ} {step : ℕ → ℕ → Bool} (hp : 0 < p)
    (hi : 0 < i) (live : b * p ^ i * u < 10^21)
    (h : powers b s p u step 71 1 1 = true) :
    step (b * p ^ i) (s * geom p i) = true :=
  powers_extract_from hp (e0 := 1) le_rfl hi live (by simpa [geom] using h)
structure Atlas (lo sentinel : ℕ) (ps : List ℕ) : Prop where
  le_sentinel : lo ≤ sentinel
  complete : ∀ p : ℕ, p.Prime → lo ≤ p → p < sentinel → p ∈ ps
  sorted : ps.Pairwise (· < ·)
  bounds : ∀ p ∈ ps, lo ≤ p ∧ p < sentinel
theorem Atlas.tail {lo sentinel x : ℕ} {ps : List ℕ} (h : Atlas lo sentinel (x :: ps)) :
    Atlas (x + 1) sentinel ps := by
  refine ⟨(h.bounds x (by simp)).2, ?_, (List.pairwise_cons.mp h.sorted).2, ?_⟩
  · intro q hq hlt hhi
    have hx := (h.bounds x (by simp)).1
    rcases List.mem_cons.mp (h.complete q hq (by omega) hhi) with eq | mem
    · omega
    · exact mem
  · intro y hy
    exact ⟨(List.pairwise_cons.mp h.sorted).1 y hy,
      (h.bounds y (List.mem_cons_of_mem _ hy)).2⟩
theorem Atlas.head_le {lo sentinel q : ℕ} {ps : List ℕ} (h : Atlas lo sentinel ps)
    (prime : q.Prime) (low : lo ≤ q) : ps.headD sentinel ≤ q := by
  by_cases high : sentinel ≤ q
  · cases ps with
    | nil => exact high
    | cons x ps => exact le_trans (h.bounds x (by simp)).2.le high
  · have mem := h.complete q prime low (by omega)
    cases ps with
    | nil => simp at mem
    | cons x ps =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact le_rfl
      · exact ((List.pairwise_cons.mp h.sorted).1 _ mem).le
def sieve (a : ℕ) := (List.range' a (300 - a)).filter fun n => n.gcd factor40 == 1
lemma sieve_sound {a : ℕ} (ha : 41 ≤ a) (hh : a ≤ 300) : Atlas a 300 (sieve a) := by
  refine ⟨hh, ?_, ?_, ?_⟩
  · intro p hp hl ht
    apply List.mem_filter.mpr
    refine ⟨List.mem_range'_1.mpr ⟨hl, by omega⟩, ?_⟩
    rw [beq_iff_eq, show factor40 = Nat.factorial 40 by decide +kernel]
    exact hp.coprime_iff_not_dvd.mpr (fun hd => by have := hp.dvd_factorial.mp hd; omega)
  · exact (List.pairwise_lt_range' 1 (by decide)).filter _
  · intro p hp
    obtain ⟨hl, ht⟩ := List.mem_range'_1.mp (List.mem_filter.mp hp).1
    exact ⟨hl, by omega⟩
lemma scan_extract {b s p i r lo : ℕ} {xs : List (ℕ × ℕ)} {ps : List ℕ}
    (h : Live b s ((p, i) :: xs)) (hlen : xs.length = r) (ha : Atlas lo 300 ps)
    (hl : lo ≤ p) (hlo : 2 ≤ lo) {step : ℕ → ℕ → List ℕ → Bool}
    (hscan : scan b s r step ps = true) :
    ∃ qs, Atlas (p + 1) 300 qs ∧ step (b * p ^ i) (s * geom p i) qs = true := by
  have hp : p.Prime := (h.valid.1 _ (.head _)).1
  have hi : 0 < i := (h.valid.1 _ (.head _)).2
  have hmin : ∀ a ∈ xs, p ≤ a.1 := fun a ha => Nat.le_trans (Nat.le_succ p) (h.valid.lo a ha)
  subst r
  induction ps generalizing lo with
  | nil =>
    have hh : 300 ≤ p := ha.head_le hp hl
    have hc := h.nocut (by decide : 2 ≤ 300) (by
      intro a hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hh
      · exact hh.trans (hmin _ hm))
    rw [List.length_cons] at hc
    rw [scan, hc] at hscan
    contradiction
  | cons q qs ih =>
    have hh : q ≤ p := ha.head_le hp hl
    have hq := (ha.bounds q (.head _)).1
    have hc := h.nocut (hlo.trans hq) (by
      intro a hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hh
      · exact hh.trans (hmin _ hm))
    rw [List.length_cons] at hc
    rw [scan, hc, Bool.false_or, Bool.and_eq_true] at hscan
    rcases eq_or_lt_of_le hh with eq | ht
    · subst q
      have hcap := h.tail.cap
      have hlow := (h.valid.tail.bounds hp.two_le hmin).1
      exact ⟨qs, ha.tail, powers_extract hp.pos hi
        (lt_of_le_of_lt (Nat.mul_le_mul_left _ hlow) hcap) hscan.1⟩
    · exact ih ha.tail ht (by omega) hscan.2
lemma run_sound {r b s lo : ℕ} {xs : List (ℕ × ℕ)} {ps : List ℕ}
    (h : Live b s xs) (hb : 10 ≤ b) (hlen : xs.length = r) (ha : Atlas lo 300 ps)
    (hlo : 2 ≤ lo) (hl : ∀ a ∈ xs, lo ≤ a.1) (hr : run r b s ps = true) : False := by
  induction r generalizing b s lo xs ps with
  | zero => simp [run] at hr
  | succ r ih =>
    obtain _ | ⟨⟨p, i⟩, xs⟩ := xs
    · simp at hlen
    have hp : p.Prime := (h.valid.1 _ (.head _)).1
    have hh := h.def hb
    rw [run, decide_eq_false hh.not_ge, h.uncommon, h.accept] at hr
    simp only [Bool.and_false, Bool.false_or] at hr
    obtain ⟨qs, hat, hgo⟩ := scan_extract h (by simpa using hlen : xs.length = r) ha
      (hl _ (.head _)) hlo hr
    exact ih h.tail (hb.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos i)))
      (by simpa using hlen) hat (by have := hp.two_le; omega) h.valid.lo hgo
lemma valF_append (xs ys : List (ℕ × ℕ)) :
    valF (xs ++ ys) = valF xs * valF ys := by
  simp only [valF_map, List.map_append, List.prod_append]
lemma Valid.left {xs ys : List (ℕ × ℕ)} (h : Valid (xs ++ ys)) : Valid xs :=
  ⟨fun a ha => h.1 a (List.mem_append_left _ ha), (List.pairwise_append.mp h.2).1⟩
lemma Valid.right {xs ys : List (ℕ × ℕ)} (h : Valid (xs ++ ys)) : Valid ys :=
  ⟨fun a ha => h.1 a (List.mem_append_right _ ha), (List.pairwise_append.mp h.2).2.1⟩
lemma Valid.fresh {xs ys : List (ℕ × ℕ)} (h : Valid (xs ++ ys)) (a : ℕ × ℕ) (ha : a ∈ ys) :
    ¬ a.1 ∣ valF xs := by
  have hp := (h.right.1 _ ha).1
  apply hp.coprime_iff_not_dvd.mp
  rw [valF_map]
  apply Nat.coprime_list_prod_right_iff.mpr
  intro t ht
  obtain ⟨⟨q, f⟩, hq, rfl⟩ := List.mem_map.mp ht
  have hq' : q.Prime := (h.left.1 _ hq).1
  have hlt : q < a.1 := (List.pairwise_append.mp h.2).2.2 _ hq _ ha
  exact (hp.coprime_iff_not_dvd.mpr (fun hd =>
    hlt.ne ((Nat.prime_dvd_prime_iff_eq hp hq').mp hd).symm)).pow_right f
def SlotFit (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ 1 ≤ s.2.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)
lemma specs_prod_le_valF {specs : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (hfit : List.Forall₂ SlotFit specs xs) :
    (specs.map fun (p, e, _) => p ^ e).prod ≤ valF xs := by
  induction hfit with
  | nil => simp [valF]
  | @cons s x qs xs' hx _ ih =>
    obtain ⟨q, e0, ex⟩ := s
    obtain ⟨p, i⟩ := x
    obtain ⟨hp, heq, _, hle, _⟩ := hx
    dsimp only at hp heq hle
    subst p
    simp only [List.map_cons, List.prod_cons, valF]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos hle) ih
lemma fixedSpec_sound {r minLo b s : ℕ} {ps : List ℕ} {specs : List (ℕ × ℕ × Bool)} {xs ys : List (ℕ × ℕ)}
    (hfit : List.Forall₂ SlotFit specs xs)
    (h : Live b s (xs ++ ys))
    (hb : 10 ≤ b * valF xs)
    (ha : Atlas minLo 300 ps) (hlo : 2 ≤ minLo) (hlen : ys.length = r)
    (hl : ∀ a ∈ ys, minLo ≤ a.1)
    (hr : fixedSpec r minLo ps specs b s = true) : False := by
  induction hfit generalizing b s with
  | nil =>
    simp only [List.nil_append] at h
    simp only [valF, mul_one] at hb
    simp only [fixedSpec] at hr
    exact run_sound h hb hlen ha hlo hl hr
  | @cons s0 x0 qs xs' hx hrest ih =>
    obtain ⟨q, e0, ex⟩ := s0
    obtain ⟨p, i⟩ := x0
    obtain ⟨hp, heq, he0, hi, hex⟩ := hx
    dsimp only at hp heq he0 hi hex
    subst p
    rw [List.cons_append] at h
    have hb' : 10 ≤ b * q ^ i * valF xs' := by
      simpa only [valF, mul_assoc] using hb
    cases ex with
    | true =>
      have hi_eq : e0 = i := hex rfl
      subst i
      simp only [fixedSpec, ↓reduceIte] at hr
      exact ih h.tail hb' hr
    | false =>
      simp only [fixedSpec, Bool.false_eq_true, ↓reduceIte] at hr
      have hspecs_le : (qs.map fun (p, e, _) => p ^ e).prod ≤ valF xs' :=
        specs_prod_le_valF hrest
      have hys_le : minLo ^ r ≤ valF ys := by
        rw [← hlen]
        exact (h.tail.valid.right.bounds hlo hl).1
      have hlow : (qs.map fun (p, e, _) => p ^ e).prod * minLo ^ r ≤ valF (xs' ++ ys) := by
        rw [valF_append]
        exact Nat.mul_le_mul hspecs_le hys_le
      have hcap : b * q ^ i * ((qs.map fun (p, e, _) => p ^ e).prod * minLo ^ r) < 10^21 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left (b * q ^ i) hlow) h.tail.cap
      have hh := powers_extract_from hp.pos he0 hi hcap hr
      exact ih h.tail hb' hh
lemma room {n p k : ℕ} (hn : 140490693 ≤ n) (hp : 67 ≤ p)
    (floor : 189680011919129151 ≤ n * 67 ^ (k + 1)) (bound : n * p ^ (k + 1) < 10^21) :
    26 * p + 50 ≤ n := by
  by_cases hk : k < 4
  · interval_cases k
    · norm_num at floor bound
      by_contra! h
      have hn' : 2831044954016853 ≤ n := by omega
      have hp' : 108886344385261 ≤ p := by omega
      have := Nat.mul_le_mul hn' hp'
      omega
    · norm_num at floor bound
      by_contra! h
      have hn' : 42254402298759 ≤ n := by omega
      have hp' : 1625169319181 ≤ p := by omega
      have := Nat.mul_le_mul hn' (Nat.pow_le_pow_left hp' 2)
      norm_num at this
      omega
    · norm_num at floor bound
      by_contra! h
      have hn' : 630662720877 ≤ n := by omega
      have hp' : 24256258493 ≤ p := by omega
      have := Nat.mul_le_mul hn' (Nat.pow_le_pow_left hp' 3)
      norm_num at this
      omega
    · norm_num at floor bound
      by_contra! h
      have hn' : 9412876431 ≤ n := by omega
      have hp' : 362033706 ≤ p := by omega
      have := Nat.mul_le_mul hn' (Nat.pow_le_pow_left hp' 4)
      norm_num at this
      omega
  · have hh := Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 5 ≤ k + 1)
    by_contra! h
    have ht : 5403487 ≤ p := by omega
    have := Nat.mul_le_mul hn ((Nat.pow_le_pow_left ht 5).trans hh)
    norm_num at this
    omega
lemma Strong.grow {n : ℕ} {xs : List (ℕ × ℕ)} (h : Strong n)
    (hv : Valid xs) (hl : ∀ a ∈ xs, 67 ≤ a.1)
    (hf : ∀ a ∈ xs, ¬ a.1 ∣ n) (hn : 140490693 ≤ n)
    (floor : 189680011919129151 ≤ n * 67 ^ xs.length) (bound : n * valF xs < 10^21) :
    Strong (n * valF xs) := by
  induction xs generalizing n with
  | nil => simpa [valF]
  | cons a xs ih =>
    obtain ⟨p, i⟩ := a
    have hp : p.Prime := (hv.1 _ (.head _)).1
    have hi : 1 ≤ i := (hv.1 _ (.head _)).2
    have hp67 : 67 ≤ p := hl _ (.head _)
    have hmin : ∀ a ∈ (p, i) :: xs, p ≤ a.1 := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact le_rfl
      · exact Nat.le_of_lt (hv.lo _ hb)
    have hroom := room hn hp67 floor (lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (hv.bounds hp.two_le hmin).1) bound)
    have hpow : 67 ≤ p ^ i := hp67.trans (by simpa using (Nat.pow_le_pow_right hp.pos hi))
    rw [valF, ← mul_assoc] at bound ⊢
    refine ih (h.power hp (hf _ (.head _)) hroom) hv.tail
      (fun a ha => hl a (.tail _ ha)) ?_ (hn.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))) ?_ bound
    · intro a ha hd
      have ha' := (hv.tail.1 a ha).1
      rcases ha'.dvd_mul.mp hd with hd | hd
      · exact hf a (.tail _ ha) hd
      · have he := (Nat.prime_dvd_prime_iff_eq ha' hp).mp (ha'.dvd_of_dvd_pow hd)
        exact (Nat.ne_of_lt (hv.lo _ ha)) he.symm
    · rw [List.length_cons, pow_succ', ← mul_assoc] at floor
      exact floor.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n hpow))
lemma small_budget {q : ℕ} (hq : q ∈ [3, 7, 19, 23]) :
    ∃ u, u ∣ (140490693 : ℕ) ∧ ¬ q ∣ u ∧ 26 * q + 50 ≤ u := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨21413, by decide⟩
  · exact ⟨2867157, by decide⟩
  · exact ⟨7394247, by decide⟩
  · exact ⟨6108291, by decide⟩
lemma core {a b c d : ℕ} (ha : 8 ≤ a) (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    Strong (3 ^ a * (7 ^ b * (19 ^ c * 23 ^ d))) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 8 := ⟨a - 8, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [show 3 ^ (a' + 8) * (7 ^ (b' + 2) * (19 ^ (c' + 1) * 23 ^ (d' + 1))) =
    140490693 * (3 ^ a' * (7 ^ b' * (19 ^ c' * 23 ^ d'))) by ring]
  apply base_strong.times (by positivity)
  intro q hq hdiv
  apply small_budget
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rw [hq.dvd_mul, hq.dvd_mul, hq.dvd_mul] at hdiv
  rcases hdiv with h | h | h | h
  · exact .inl ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h))
  · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow h)))
  · exact .inr (.inr (.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 19)).mp (hq.dvd_of_dvd_pow h))))
  · exact .inr (.inr (.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 23)).mp (hq.dvd_of_dvd_pow h))))
lemma base_dvd {a b c d : ℕ} (ha : 8 ≤ a) (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    140490693 ∣ 3 ^ a * (7 ^ b * (19 ^ c * 23 ^ d)) := by
  rw [show (140490693 : ℕ) = 3^8 * (7^2 * (19^1 * 23^1)) by decide]
  exact Nat.mul_dvd_mul (pow_dvd_pow 3 ha)
    (Nat.mul_dvd_mul (pow_dvd_pow 7 hb)
      (Nat.mul_dvd_mul (pow_dvd_pow 19 hc) (pow_dvd_pow 23 hd)))
lemma Strong.small {n : ℕ} (h : Strong n) (hd : 140490693 ∣ n) (hw : n.Weird) :
    (sigma 1 n - 2 * n) ∈ holes := by
  rw [sigma_one_apply]
  let e := (∑ d ∈ n.divisors, d) - 2 * n
  have hn := h.1
  have ha := Nat.abundant_iff_sum_divisors.mp hw.1
  have ht := @Nat.sum_divisors_eq_sum_properDivisors_add_self n
  by_cases hh : 19 ≤ e
  · obtain ⟨t, hsub, he⟩ := h.2.2 e hh (by unfold e; omega)
    exact (hw.2 (pseudoperfect_of_excess_subset hw.1 hsub he)).elim
  by_contra hbad
  have hok : (subsetBits seed).testBit e = true := by
    have table : ∀ x : Fin 19, x.val ∉ holes → (subsetBits seed).testBit x.val = true := by
      decide +kernel
    exact table ⟨e, by omega⟩ hbad
  obtain ⟨t, hsub, he⟩ := testBit_subsetBits (by decide : seed.Nodup) hok
  apply hw.2
  apply pseudoperfect_of_excess_subset hw.1 _ he
  intro x hx
  have hx' := List.mem_toFinset.mp (hsub hx)
  obtain ⟨hx1, hx2⟩ := (show ∀ x ∈ seed, x ∣ 140490693 ∧ x < 140490693 by decide) x hx'
  exact Nat.mem_properDivisors.mpr ⟨hx1.trans hd, hx2.trans_le hn⟩
lemma tail_data {ys : List (ℕ × ℕ)} {lo : ℕ}
    (h : ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) lo) : ∀ a ∈ ys, lo ≤ a.1 ∧ 0 < a.2 := by
  induction ys generalizing lo with
  | nil => simp
  | cons a ys ih =>
    rw [List.foldr_cons] at h
    obtain ⟨hl, -, -, -, he, ht⟩ := h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨hl, he⟩
    · obtain ⟨h1, h2⟩ := ih ht _ hb
      exact ⟨by omega, h2⟩
lemma live_of_pre {pre ys : List (ℕ × ℕ)}
    (hstrong0 : Strong (valF pre)) (hdvd0 : 140490693 ∣ valF pre)
    (hn0 : 140490693 ≤ valF pre) (hfloor : 189680011919129151 ≤ valF pre * 67 ^ ys.length)
    (hl : ∀ x ∈ ys, 67 ≤ x.1) (hv : Valid (pre ++ ys))
    (hcap : valF (pre ++ ys) < 10^21) (hw : (valF (pre ++ ys)).Weird) :
    Live 1 1 (pre ++ ys) := by
  have hstrong : Strong (valF (pre ++ ys)) := by
    rw [valF_append] at hcap ⊢
    exact hstrong0.grow hv.right hl hv.fresh hn0 hfloor hcap
  have hsmall : (sigma 1 (valF (pre ++ ys)) - 2 * valF (pre ++ ys)) ∈ holes := by
    apply hstrong.small _ hw
    rw [valF_append]
    exact dvd_mul_of_dvd_left hdvd0 _
  have he : 2 * valF (pre ++ ys) < sigma 1 (valF (pre ++ ys)) := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hw.1
  refine ⟨hv, by decide, by simpa using hcap,
    sigma 1 (valF (pre ++ ys)) - 2 * valF (pre ++ ys), hsmall, ?_⟩
  rw [one_mul, one_mul, ← hv.sigma]
  omega
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
lemma table_main : Atlas 67 300 list_main := by
  rw [show list_main = sieve 67 by decide +kernel]
  exact sieve_sound (by decide) (by decide)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
lemma checked_main :
    fixedSpec 5 67 list_main [(3, 8, true), (7, 2, false), (19, 1, false), (23, 1, false)] 1 1 = true := by
  decide +kernel
end Odd470H4
open Odd470H4
theorem sub_H4 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H3_R1_H2_R1.H4]
  intro xs ys ⟨hslots, hys, hlen⟩ hpair hcap hw _
  rcases xs with _ | ⟨⟨p0, a⟩, _ | ⟨⟨p1, b⟩, _ | ⟨⟨p2, c⟩, _ | ⟨⟨p3, d⟩, _ | ⟨x5, xt⟩⟩⟩⟩⟩ <;> simp at hslots
  obtain ⟨⟨hp0, rfl, _, rfl⟩, ⟨hp1, rfl, hb⟩, ⟨hp2, rfl, hc⟩, ⟨hp3, rfl, hd⟩⟩ := hslots
  let pre : List (ℕ × ℕ) := [(3, 8), (7, b), (19, c), (23, d)]
  have hv : Valid (pre ++ ys) := by
    refine ⟨fun x hx => ⟨hpair.1 x hx, ?_⟩, hpair.2⟩
    simp only [pre, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl | rfl) | hx
    · decide
    · omega
    · omega
    · omega
    · exact (tail_data hys _ hx).2
  have hl_min : ∀ x ∈ ys, 67 ≤ x.1 := by
    intro x hx
    have hx_lo := (tail_data hys _ hx).1
    have hxp : x.1.Prime := (hv.right.1 x hx).1
    have h63 : x.1 ≠ 63 := fun h => (by decide : ¬ Nat.Prime 63) (h ▸ hxp)
    have h64 : x.1 ≠ 64 := fun h => (by decide : ¬ Nat.Prime 64) (h ▸ hxp)
    have h65 : x.1 ≠ 65 := fun h => (by decide : ¬ Nat.Prime 65) (h ▸ hxp)
    have h66 : x.1 ≠ 66 := fun h => (by decide : ¬ Nat.Prime 66) (h ▸ hxp)
    omega
  have hn_eq : (((pre ++ ys).map fun ((p, k) : ℕ × ℕ) => p ^ k).prod) = valF (pre ++ ys) := by
    rw [← valF_map]
  change ((pre ++ ys).map fun ((p, k) : ℕ × ℕ) => p ^ k).prod < 10 ^ 21 at hcap
  change ((pre ++ ys).map fun ((p, k) : ℕ × ℕ) => p ^ k).prod.Weird at hw
  rw [hn_eq] at hcap hw
  have hstrong0 : Strong (valF pre) := by
    simp only [pre, valF, mul_one]
    exact core le_rfl hb hc hd
  have hdvd0 : 140490693 ∣ valF pre := by
    simp only [pre, valF, mul_one]
    exact base_dvd le_rfl hb hc hd
  have hfit : List.Forall₂ SlotFit [(3, 8, true), (7, 2, false), (19, 1, false), (23, 1, false)] pre :=
    .cons ⟨hp0, rfl, by decide, by decide, fun _ => rfl⟩
      (.cons ⟨hp1, rfl, by decide, hb, fun h => by cases h⟩
        (.cons ⟨hp2, rfl, by decide, hc, fun h => by cases h⟩
          (.cons ⟨hp3, rfl, by decide, hd, fun h => by cases h⟩ .nil)))
  have hn0 : 140490693 ≤ valF pre :=
    le_trans (by decide : 140490693 ≤ ([(3, 8, true), (7, 2, false), (19, 1, false), (23, 1, false)].map fun (p, k, _) => p ^ k).prod) (specs_prod_le_valF hfit)
  have hfloor : 189680011919129151 ≤ valF pre * 67 ^ ys.length := by
    rw [hlen]
    exact le_trans (by decide : 189680011919129151 ≤ 140490693 * 67 ^ 5)
      (Nat.mul_le_mul_right _ hn0)
  have hlive : Live 1 1 (pre ++ ys) :=
    live_of_pre hstrong0 hdvd0 hn0 hfloor hl_min hv hcap hw
  have hb10 : 10 ≤ 1 * valF pre := by omega
  exact fixedSpec_sound hfit hlive hb10 table_main (by decide) hlen hl_min checked_main
end
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H3_R1.H2 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H2_R1_H1_R1_H3_R1_H2_R1.main sub_H1 sub_H2 sub_H3 sub_H4
