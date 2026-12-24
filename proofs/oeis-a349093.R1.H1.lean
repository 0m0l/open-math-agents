import OMAReductions.R_oeis_a349093_R1
import Mathlib

/-!
# A finite sieve for the bounded collision problem in OEIS A349093

The critical-prime criterion and the bound 10^24 are due to @perturbedmuffin
in the parent reduction. This sieve proves that only 91 unordered triples
(m,p,q), with m at most 323, need a consecutive-divisor check. Both
orientations matter. For each orientation the certificate checks a short modular
progression or fixes one prime exponent and recurses on the remaining factors.
Credit: @manolosake for the sieve and bounded verification.
-/

namespace OMA.A349093ThresholdSieve

open OMA.S_oeis_a349093

abbrev limit : ℕ := 10 ^ 24

def fiveTerms (n p : ℕ) : ℕ := ∑ j ∈ Finset.Ico 1 6, n / p ^ j

theorem fiveTerms_le (n : ℕ) {p : ℕ} (hp : p.Prime) :
    fiveTerms n p ≤ n.factorial.factorization p := by
  let b := max 6 (Nat.log p n + 1)
  have hb : Nat.log p n < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  rw [Nat.factorization_factorial hp hb]
  unfold fiveTerms
  apply Finset.sum_le_sum_of_subset
  intro i hi
  obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hi
  exact Finset.mem_Ico.mpr ⟨hl, lt_of_lt_of_le hr (le_max_left _ _)⟩

def smallPrimes : List ℕ := (List.range 81).filter Nat.Prime

def candidates : List (ℕ × ℕ × ℕ) :=
  smallPrimes.flatMap fun p => smallPrimes.flatMap fun q =>
    if p < q then
      ((List.range' 1 ((Nat.log p limit + 1) / q)).filterMap fun k =>
        let m := p * q * k
        if fiveTerms (m-1) p ≤ Nat.log p limit ∧ fiveTerms (m-1) q ≤ Nat.log q limit
        then some (m,p,q) else none)
    else []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem census : candidates.length = 91 ∧ candidates.Nodup ∧
    candidates.all (fun t => decide (t.1 ≤ 323)) = true := by decide

theorem appears {m p q : ℕ} (hm : 0 < m) (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hpq : p*q ∣ m)
    (ha : p ^ (m-1).factorial.factorization p ≤ limit)
    (hb : q ^ (m-1).factorial.factorization q ≤ limit) :
    (m,p,q) ∈ candidates := by
  have va := Nat.le_log_of_pow_le hp.one_lt ha
  have vb := Nat.le_log_of_pow_le hq.one_lt hb
  -- The first term of Legendre's sum bounds the number of multiples of p below m.
  have divle : (m - 1) / p ≤ (m - 1).factorial.factorization p := by
    have h := Nat.factorization_le_factorization_of_dvd_right (a := p)
      (Nat.factorial_dvd_factorial (Nat.mul_div_le (m-1) p))
      (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
    rw [Nat.factorization_factorial_mul hp] at h
    omega
  have hshort := (Nat.div_lt_iff_lt_mul hp.pos).mp (lt_of_le_of_lt (divle.trans va) (Nat.lt_succ_self _))
  change m - 1 < (Nat.log p limit + 1) * p at hshort
  have hmul : m ≤ p*(Nat.log p limit + 1) := by rw [Nat.mul_comm]; omega
  obtain ⟨k,hk⟩ := hpq
  have kpos : 0 < k := by
    cases k with
    | zero => simp at hk; omega
    | succ k => omega
  have qk : q*k ≤ Nat.log p limit + 1 := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    simpa only [← Nat.mul_assoc, ← hk] using hmul
  have qlim : q ≤ Nat.log p limit + 1 := (Nat.le_mul_of_pos_right _ kpos).trans qk
  have hlog := Nat.log_anti_left (n := limit) Nat.one_lt_two hp.two_le
  have l2 : Nat.log 2 limit = 79 := by decide
  have pqbound : p < 81 ∧ q < 81 := by omega
  unfold candidates
  apply List.mem_flatMap.mpr
  refine ⟨p, ?_, List.mem_flatMap.mpr ⟨q, ?_, ?_⟩⟩
  · simpa [smallPrimes, hp] using pqbound.1
  · simpa [smallPrimes, hq] using pqbound.2
  rw [if_pos hlt]
  apply List.mem_filterMap.mpr
  refine ⟨k, ?_, ?_⟩
  · have kle := (Nat.le_div_iff_mul_le hq.pos).mpr (by simpa [Nat.mul_comm] using qk)
    simp only [List.mem_range', one_mul]
    exact ⟨k-1, by omega, by omega⟩
  · simp [← hk, (fiveTerms_le (m-1) hp).trans va, (fiveTerms_le (m-1) hq).trans vb]

def Witness (n m p q : ℕ) : Prop :=
  p ^ (m - 1).factorial.factorization p ∣ n ∧
  q ^ (m - 1).factorial.factorization q ∣ n + 1

/-- It suffices to check consecutive divisors of P(m) at the 91 entries. -/
theorem sufficient
    (checked : ∀ t ∈ candidates, ∀ n : ℕ, 1 ≤ n → n+1 ≤ limit →
      (Witness n t.1 t.2.1 t.2.2 ∨ Witness n t.1 t.2.2 t.2.1) →
      ¬ n*(n+1) ∣ P t.1) : OMA.R_oeis_a349093_R1.H1 := by
  intro n m p q hn hnlim hm _ hp hq hpq hd1 hd2 hpn hqn
  change n+1 ≤ limit at hnlim
  have prodDvd : p*q ∣ m := (hp.coprime_iff_not_dvd.mpr fun hd =>
    hpq ((Nat.dvd_prime hq).mp hd |>.resolve_left hp.ne_one)).mul_dvd_of_dvd_of_dvd hd1 hd2
  have ha := (Nat.le_of_dvd (by omega : 0 < n) hpn).trans (by omega : n ≤ limit)
  have hb := (Nat.le_of_dvd (Nat.succ_pos n) hqn).trans hnlim
  rcases lt_or_gt_of_ne hpq with h | h
  · exact checked _ (appears (by omega) hp hq h prodDvd ha hb) n hn hnlim (Or.inl ⟨hpn,hqn⟩)
  · exact checked _ (appears (by omega) hq hp h (by simpa [Nat.mul_comm] using prodDvd) hb ha)
      n hn hnlim (Or.inr ⟨hpn,hqn⟩)

end OMA.A349093ThresholdSieve

namespace NonprimeCheck

def residue (a b : ℕ) : ℕ :=
  if c : a.Coprime b then (Nat.chineseRemainder c 0 (b-1)).val else 0

theorem reduced {a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (da : a ∣ n) (db : b ∣ n+1) : n % (a*b) = residue a b := by
  have cn : n.Coprime (n+1) := Nat.coprime_self_add_right.mpr (by simp)
  have c : a.Coprime b := (cn.of_dvd_left da).of_dvd_right db
  have hstep : n+1 ≡ (b-1)+1 [MOD b] := by
    rw [Nat.sub_add_cancel hb]
    exact (Nat.modEq_zero_iff_dvd.mpr db).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl b)).symm
  have hcrt := Nat.chineseRemainder_modEq_unique c (Nat.modEq_zero_iff_dvd.mpr da)
    (Nat.ModEq.add_right_cancel' 1 hstep)
  change n % (a*b) = _ % (a*b) at hcrt
  rw [Nat.mod_eq_of_lt (Nat.chineseRemainder_lt_mul c _ _ ha.ne' hb.ne')] at hcrt
  simpa only [residue, dif_pos c] using hcrt

def top (M L : ℕ) := min M.sqrt (L-1)

theorem top_bound {n M L : ℕ} (hM : 0 < M) (hL : n+1 ≤ L) (hdiv : n*(n+1) ∣ M) :
    n ≤ top M L := by
  apply le_min
  · apply Nat.le_sqrt.mpr
    exact (Nat.mul_le_mul_left n (Nat.le_succ n)).trans (Nat.le_of_dvd hM hdiv)
  · omega

def progressionCheck (a b M L : ℕ) : Bool :=
  let bound := top M L
  let r := residue a b
  let d := a*b
  if bound < r then true else (List.range ((bound-r)/d+1)).all (fun k =>
    let n := r+d*k
    decide (¬ n*(n+1) ∣ M))

theorem progressionSound {a b M L n : ℕ} (hM : 0 < M) (ha : 0 < a) (hb : 0 < b)
    (hL : n+1 ≤ L) (da : a ∣ n) (db : b ∣ n+1) (hc : progressionCheck a b M L = true) :
    ¬ n*(n+1) ∣ M := by
  intro hd
  have htop := top_bound hM hL hd
  have hred := reduced ha hb da db
  have heq := Nat.mod_add_div n (a*b)
  rw [hred] at heq
  have hr : residue a b ≤ top M L := by omega
  have hmul : a*b * (n/(a*b)) ≤ top M L - residue a b := by omega
  have hk := (Nat.le_div_iff_mul_le (Nat.mul_pos ha hb)).mpr
    (show n/(a*b)*(a*b) ≤ top M L - residue a b by rwa [Nat.mul_comm])
  simp only [progressionCheck, if_neg (not_lt_of_ge hr), List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at hc
  exact hc (n/(a*b)) (by omega) (by simpa only [heq] using hd)

abbrev Factors := List (ℕ × ℕ)

def factorProduct : Factors → ℕ
  | [] => 1
  | (p,e) :: tail => p^e * factorProduct tail

/-- All divisors of the factored integer below the inclusive bound. -/
def divisors (bound : ℕ) : Factors → List ℕ
  | [] => [1]
  | (p,e) :: tail =>
    (divisors bound tail).flatMap fun v =>
      (List.range (e+1)).filterMap fun j =>
        let x := p^j*v
        if x ≤ bound then some x else none

theorem divisor_mem {fs : Factors} (hs : ∀ f ∈ fs, Nat.Prime f.1)
    {d bound : ℕ} (hpos : 0 < d) (hbound : d ≤ bound) (hd : d ∣ factorProduct fs) :
    d ∈ divisors bound fs := by
  induction fs generalizing d with
  | nil =>
    have h : d = 1 := Nat.dvd_one.mp hd
    simp [divisors, h]
  | cons f fs ih =>
    obtain ⟨p,e⟩ := f
    obtain ⟨u,v,hu,hv,huv⟩ := Nat.dvd_mul.mp hd
    obtain ⟨j,hj,hu'⟩ := (Nat.dvd_prime_pow (hs (p,e) (by simp))).mp hu
    have huvpos : 0 < u*v := huv ▸ hpos
    have vp : 0 < v := Nat.pos_of_ne_zero (fun hz => by simp [hz] at huvpos)
    have up : 0 < u := Nat.pos_of_ne_zero (fun hz => by simp [hz] at huvpos)
    have vb : v ≤ bound := (Nat.le_mul_of_pos_left _ up).trans (huv ▸ hbound)
    apply List.mem_flatMap.mpr
    refine ⟨v, ih (fun g hg => hs g (by simp [hg])) vp vb hv, List.mem_filterMap.mpr ?_⟩
    refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
    simp only [← hu', huv, if_pos hbound]

end NonprimeCheck
namespace NonprimeCheck

open OMA.S_oeis_a349093

/-- Ten terms cover every factorial valuation at a multiplier at most 1040. -/
def critical (m p : ℕ) := p ^ (∑ j ∈ Finset.Ico 1 11, (m-1) / p^j)

theorem critical_eq {m p : ℕ} (hm : m ≤ 1040) (hp : p.Prime) :
    critical m p = p ^ (m-1).factorial.factorization p := by
  have hlog := (Nat.log_anti_left (n := m-1) Nat.one_lt_two hp.two_le).trans
    (Nat.log_mono_right (b:=2) (show m-1 ≤ 1040 by omega))
  have hten : Nat.log 2 1040 = 10 := by decide
  rw [critical, Nat.factorization_factorial hp (show Nat.log p (m-1) < 11 by omega)]

def npProduct : ℕ → ℕ
  | 0 => 1
  | m+1 => if (m+1).Prime then npProduct m else (m+1)*npProduct m

theorem product_eq (m : ℕ) : P m = npProduct m := by
  induction m with
  | zero => simp [P, npProduct]
  | succ m ih =>
    conv_lhs => unfold P
    have h := Finset.insert_Icc_right_eq_Icc_succ (show 1 ≤ Order.succ m by simp)
    change insert (m + 1) (Finset.Icc 1 m) = Finset.Icc 1 (m + 1) at h
    rw [← h, Finset.filter_insert]
    change (∏ k ∈ (Finset.Icc 1 m).filter (fun k => ¬ k.Prime), k) = npProduct m at ih
    by_cases hp : (m+1).Prime
    · simpa [hp, npProduct] using ih
    · simpa [hp, npProduct, Finset.mem_filter, Finset.mem_Icc] using
        congrArg (fun z : ℕ => (m+1)*z) ih

def Valid (m p q : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n+1 ≤ 10^24 →
    p ^ (m-1).factorial.factorization p ∣ n →
    q ^ (m-1).factorial.factorization q ∣ n+1 →
    ¬ n*(n+1) ∣ P m

def Check (a b M : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n+1 ≤ 10^24 → a ∣ n → b ∣ n+1 → ¬ n*(n+1) ∣ M

theorem transfer {m p q a b M : ℕ} (hm : m ≤ 1040) (hp : p.Prime) (hq : q.Prime)
    (ea : critical m p = a) (eb : critical m q = b) (eM : npProduct m = M)
    (hc : Check a b M) : Valid m p q := by
  rw [critical_eq hm hp] at ea
  rw [critical_eq hm hq] at eb
  intro n hn hL hd1 hd2
  rw [ea] at hd1
  rw [eb] at hd2
  rw [product_eq, eM]
  exact hc n hn hL hd1 hd2

theorem byProgression {a b M : ℕ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < M)
    (h : progressionCheck a b M (10^24) = true) : Check a b M := by
  intro n _ hL hd1 hd2
  exact progressionSound hm ha hb hL hd1 hd2 h

end NonprimeCheck

namespace NonprimeCheck

/-- A prime power together with a candidate inverse of its base modulo b.
The checker revalidates the residue at each node. -/
abbrev F := ℕ × ℕ × ℕ

def value : List F → ℕ
  | [] => 1
  | f :: fs => f.1 ^ f.2.1 * value fs

def divisorCount : List F → ℕ
  | [] => 1
  | f :: fs => (f.2.1 + 1) * divisorCount fs

def simpleFactors (fs : List F) : Factors := fs.map (fun f => (f.1,f.2.1))

theorem factorValue (fs : List F) : factorProduct (simpleFactors fs) = value fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => exact congrArg (f.1 ^ f.2.1 * ·) ih

def fails (a M h : ℕ) : Bool := let n := a*h; decide (¬ n*(n+1) ∣ M)

/-- Check just the admissible residues of h, or the small remaining divisor
list, and otherwise fix the exponent of the next prime factor. -/
def screen (b M K : ℕ) (a r : ℕ) : List F → Bool
  | [] => decide (¬ b ∣ a+1) || fails a M 1
  | f :: fs =>
    if r < b ∧ b ∣ a*r+1 then
      let bound := min (K/a) (value (f::fs))
      if bound < r then true
      else if (bound-r)/b < 40 then
        (List.range ((bound-r)/b+1)).all (fun k => fails a M (r+b*k))
      else if divisorCount (f::fs) ≤ 40 then
        (divisors bound (simpleFactors (f::fs))).all (fun h => decide (¬ b ∣ a*h+1) || fails a M h)
      else (List.range (f.2.1+1)).all fun j =>
        screen b M K (a*f.1^j) ((r * f.2.2^j) % b) fs
    else decide (¬ a.Coprime b)
termination_by structural fs => fs

theorem uniqueCoefficient {a b h r : ℕ}
    (hd : b ∣ a*h+1) (hr : b ∣ a*r+1) (hbnd : r < b) : h % b = r := by
  have cn : (a*h).Coprime (a*h+1) := Nat.coprime_self_add_right.mpr (by simp)
  have co : a.Coprime b := (cn.of_dvd_left (dvd_mul_right a h)).of_dvd_right hd
  have eq := (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hr).symm
  have eq' := Nat.ModEq.cancel_left_of_coprime co.symm (Nat.ModEq.add_right_cancel' 1 eq)
  change h%b = r%b at eq'
  simpa only [Nat.mod_eq_of_lt hbnd] using eq'

/-- A successful computation rules out every divisor of the given product.
The capacity K is any upper bound on n for a putative collision. -/
theorem screenSound {b M K : ℕ} (hb : 0 < b) {fs : List F}
    (hp : ∀ f ∈ fs, Nat.Prime f.1) {a r h : ℕ} (ha : 0 < a) (hh : 0 < h)
    (hd : h ∣ value fs) (hv : 0 < value fs) (hK : a*h ≤ K)
    (hmod : b ∣ a*h+1) (hc : screen b M K a r fs = true) : ¬ (a*h)*(a*h+1) ∣ M := by
  induction fs generalizing a r h with
  | nil =>
    have one : h = 1 := Nat.dvd_one.mp hd
    rw [screen] at hc
    subst h
    have hvalid : b ∣ a+1 := by simpa using hmod
    simpa only [hvalid, not_true_eq_false, decide_false, Bool.false_or, fails, mul_one, decide_eq_true_eq] using hc
  | cons f fs ih =>
    let cap := min (K/a) (value (f::fs))
    have hbound : h ≤ cap := le_min
      ((Nat.le_div_iff_mul_le ha).mpr (by simpa [Nat.mul_comm] using hK)) (Nat.le_of_dvd hv hd)
    rw [screen] at hc
    split at hc
    · rename_i valid
      have key := uniqueCoefficient hmod valid.2 valid.1
      have rep := Nat.mod_add_div h b
      rw [key] at rep
      change (if cap < r then true else _) = true at hc
      split at hc
      · omega
      · split at hc
        · have hk := (Nat.le_div_iff_mul_le hb).mpr (show h/b*b ≤ cap-r by rw [Nat.mul_comm]; omega)
          exact of_decide_eq_true (show fails a M h = true by
            simpa only [rep] using (List.all_eq_true.mp hc (h/b) (List.mem_range.mpr (Nat.lt_succ_of_le hk))))
        · split at hc
          · have pm : ∀ t ∈ simpleFactors (f::fs), Nat.Prime t.1 := by
              intro t ht
              obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
              exact hp v hv
            have mem := divisor_mem pm hh hbound (show h ∣ factorProduct (simpleFactors (f::fs)) by rwa [factorValue])
            have H := List.all_eq_true.mp hc h mem
            simp only [Bool.or_eq_true, decide_eq_true_eq] at H
            exact of_decide_eq_true (H.resolve_left (not_not_intro hmod))
          · obtain ⟨u,v,hu,hdv,eq⟩ := Nat.dvd_mul.mp hd
            obtain ⟨j,hj,hu⟩ := (Nat.dvd_prime_pow (hp f (by simp))).mp hu
            have vp : 0 < v := Nat.pos_of_ne_zero (fun hz => by subst v; simp at eq; omega)
            have fv : 0 < value fs := Nat.pos_of_ne_zero (fun hz => by simp [value, hz] at hv)
            have Apos : 0 < a*f.1^j := Nat.mul_pos ha (Nat.pow_pos (hp f (by simp)).pos)
            have same : (a*f.1^j)*v = a*h := by rw [Nat.mul_assoc, ←hu, eq]
            have sub := List.all_eq_true.mp hc j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
            simpa only [same] using (ih (fun z hz => hp z (by simp [hz])) Apos vp hdv fv
              (show (a*f.1^j)*v ≤ K by rwa [same]) (show b ∣ (a*f.1^j)*v+1 by rwa [same]) sub)
    · have cn : (a*h).Coprime (a*h+1) := Nat.coprime_self_add_right.mpr (by simp)
      exact False.elim ((of_decide_eq_true hc) ((cn.of_dvd_left (dvd_mul_right a h)).of_dvd_right hmod))

theorem byScreen {a b M K r : ℕ} (fs : List F) (hp : ∀ f ∈ fs, Nat.Prime f.1)
    (hP : M = a*value fs) (hK : top M (10^24) ≤ K) (ha : 0<a) (hb : 0<b) (hM : 0<M)
    (c : screen b M K a r fs = true) : Check a b M := by
  intro n hn hL da db hd
  have cap := (top_bound hM hL hd).trans hK
  obtain ⟨h,eq⟩ := da
  have hdiv := (dvd_mul_right n (n+1)).trans hd
  rw [eq,hP] at hdiv
  have hp0 : 0<h := Nat.pos_of_ne_zero (fun hz => by subst h; simp at eq; omega)
  have vpos : 0<value fs := Nat.pos_of_ne_zero (fun hz => by rw [hz,mul_zero] at hP; omega)
  exact (screenSound hb hp ha hp0 ((Nat.mul_dvd_mul_iff_left ha).mp hdiv) vpos
    (eq ▸ cap) (eq ▸ db) c) (eq ▸ hd)

end NonprimeCheck

namespace NonprimeCheck

/-- Check each possible exponent of one prime separately. This keeps the
kernel computations bounded while leaving their coverage explicit. -/
theorem bySplit {a b M K t e : ℕ} (fs : List F) (offset : ℕ → ℕ)
    (pt : t.Prime) (hp : ∀ f ∈ fs, Nat.Prime f.1)
    (hP : M = a*(t^e * value fs)) (hK : top M (10^24) ≤ K)
    (ha : 0<a) (hb : 0<b) (hM : 0<M)
    (h : ∀ j < e+1, screen b M K (a*t^j) (offset j) fs = true) : Check a b M := by
  intro n hn hL da db hd
  have cap := (top_bound hM hL hd).trans hK
  obtain ⟨c,eq⟩ := da
  have hdiv := (dvd_mul_right n (n+1)).trans hd
  rw [eq,hP] at hdiv
  obtain ⟨u,v,hu,hv,huv⟩ := Nat.dvd_mul.mp ((Nat.mul_dvd_mul_iff_left ha).mp hdiv)
  obtain ⟨j,hj,hu⟩ := (Nat.dvd_prime_pow pt).mp hu
  have same : a*t^j*v = n := by rw [Nat.mul_assoc, ←hu, huv, ←eq]
  have vp : 0<v := Nat.pos_of_ne_zero (fun hz => by subst v; simp at same; omega)
  have rempos : 0<value fs := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hP; omega)
  have neg := screenSound hb hp (Nat.mul_pos ha (Nat.pow_pos pt.pos)) vp hv rempos
    (show a*t^j*v ≤ K by rwa [same]) (show b ∣ a*t^j*v+1 by rwa [same]) (h j (Nat.lt_succ_of_le hj))
  exact neg (by rwa [same])

theorem inBlock {fn : ℕ → Bool} {first length j : ℕ}
    (result : (List.range' first length).all fn = true)
    (lo : first ≤ j) (hi : j < first+length) : fn j = true := by
  apply List.all_eq_true.mp result
  simp only [List.mem_range', one_mul]
  exact ⟨j-first, by omega, by omega⟩

/-- Append one checked range to the already certified exponents. -/
theorem extendBlock {fn : ℕ → Bool} {first length : ℕ}
    (previous : ∀ j < first, fn j = true)
    (current : (List.range' first length).all fn = true) :
    ∀ j < first+length, fn j = true := by
  intro j hj
  by_cases h : j < first
  · exact previous j h
  · exact inBlock current (by omega) hj

end NonprimeCheck
namespace NonprimeCheck

private theorem fastPrimes {fs : List F} (h : fs.all (fun f => decide (Nat.Prime f.1)) = true) :
    ∀ f ∈ fs, Nat.Prime f.1 := fun f hf => of_decide_eq_true (List.all_eq_true.mp h f hf)

private abbrev M6 : ℕ := 24
set_option maxRecDepth 12000 in
private theorem valueM6 : npProduct 6 = M6 := by decide

private abbrev M10 : ℕ := 17280
set_option maxRecDepth 12000 in
private theorem valueM10 : npProduct 10 = M10 := by decide

private abbrev M12 : ℕ := 207360
set_option maxRecDepth 12000 in
private theorem valueM12 : npProduct 12 = M12 := by decide

private abbrev M14 : ℕ := 2903040
set_option maxRecDepth 12000 in
private theorem valueM14 : npProduct 14 = M14 := by decide

private abbrev M15 : ℕ := 43545600
set_option maxRecDepth 12000 in
private theorem valueM15 : npProduct 15 = M15 := by decide

private abbrev M18 : ℕ := 12541132800
set_option maxRecDepth 12000 in
private theorem valueM18 : npProduct 18 = M18 := by decide

private abbrev M20 : ℕ := 250822656000
set_option maxRecDepth 12000 in
private theorem valueM20 : npProduct 20 = M20 := by decide

private abbrev M21 : ℕ := 5267275776000
set_option maxRecDepth 12000 in
private theorem valueM21 : npProduct 21 = M21 := by decide

private abbrev M22 : ℕ := 115880067072000
set_option maxRecDepth 12000 in
private theorem valueM22 : npProduct 22 = M22 := by decide

private abbrev M24 : ℕ := 2781121609728000
set_option maxRecDepth 12000 in
private theorem valueM24 : npProduct 24 = M24 := by decide

private abbrev M26 : ℕ := 1807729046323200000
set_option maxRecDepth 12000 in
private theorem valueM26 : npProduct 26 = M26 := by decide

private abbrev M28 : ℕ := 1366643159020339200000
set_option maxRecDepth 12000 in
private theorem valueM28 : npProduct 28 = M28 := by decide

private abbrev M30 : ℕ := 40999294770610176000000
set_option maxRecDepth 12000 in
private theorem valueM30 : npProduct 30 = M30 := by decide

private abbrev M33 : ℕ := 43295255277764345856000000
set_option maxRecDepth 12000 in
private theorem valueM33 : npProduct 33 = M33 := by decide

private abbrev M34 : ℕ := 1472038679443987759104000000
set_option maxRecDepth 12000 in
private theorem valueM34 : npProduct 34 = M34 := by decide

private abbrev M35 : ℕ := 51521353780539571568640000000
set_option maxRecDepth 12000 in
private theorem valueM35 : npProduct 35 = M35 := by decide

private abbrev M36 : ℕ := 1854768736099424576471040000000
set_option maxRecDepth 12000 in
private theorem valueM36 : npProduct 36 = M36 := by decide

private abbrev M38 : ℕ := 70481211971778133905899520000000
set_option maxRecDepth 12000 in
private theorem valueM38 : npProduct 38 = M38 := by decide

private abbrev M39 : ℕ := 2748767266899347222330081280000000
set_option maxRecDepth 12000 in
private theorem valueM39 : npProduct 39 = M39 := by decide

private abbrev M40 : ℕ := 109950690675973888893203251200000000
set_option maxRecDepth 12000 in
private theorem valueM40 : npProduct 40 = M40 := by decide

private abbrev M42 : ℕ := 4617929008390903333514536550400000000
set_option maxRecDepth 12000 in
private theorem valueM42 : npProduct 42 = M42 := by decide

private abbrev M44 : ℕ := 203188876369199746674639608217600000000
set_option maxRecDepth 12000 in
private theorem valueM44 : npProduct 44 = M44 := by decide

private abbrev M45 : ℕ := 9143499436613988600358782369792000000000
set_option maxRecDepth 12000 in
private theorem valueM45 : npProduct 45 = M45 := by decide

private abbrev M46 : ℕ := 420600974084243475616503989010432000000000
set_option maxRecDepth 12000 in
private theorem valueM46 : npProduct 46 = M46 := by decide

private abbrev M48 : ℕ := 20188846756043686829592191472500736000000000
set_option maxRecDepth 12000 in
private theorem valueM48 : npProduct 48 = M48 := by decide

private abbrev M50 : ℕ := 49462674552307032732500869107626803200000000000
set_option maxRecDepth 12000 in
private theorem valueM50 : npProduct 50 = M50 := by decide

private abbrev M51 : ℕ := 2522596402167658669357544324488966963200000000000
set_option maxRecDepth 12000 in
private theorem valueM51 : npProduct 51 = M51 := by decide

private abbrev M52 : ℕ := 131175012912718250806592304873426282086400000000000
set_option maxRecDepth 12000 in
private theorem valueM52 : npProduct 52 = M52 := by decide

private abbrev M54 : ℕ := 7083450697286785543555984463165019232665600000000000
set_option maxRecDepth 12000 in
private theorem valueM54 : npProduct 54 = M54 := by decide

private abbrev M55 : ℕ := 389589788350773204895579145474076057796608000000000000
set_option maxRecDepth 12000 in
private theorem valueM55 : npProduct 55 = M55 := by decide

private abbrev M56 : ℕ := 21817028147643299474152432146548259236610048000000000000
set_option maxRecDepth 12000 in
private theorem valueM56 : npProduct 56 = M56 := by decide

private abbrev M57 : ℕ := 1243570604415668070026688632353250776486772736000000000000
set_option maxRecDepth 12000 in
private theorem valueM57 : npProduct 57 = M57 := by decide

private abbrev M58 : ℕ := 72127095056108748061547940676488545036232818688000000000000
set_option maxRecDepth 12000 in
private theorem valueM58 : npProduct 58 = M58 := by decide

private abbrev M60 : ℕ := 4327625703366524883692876440589312702173969121280000000000000
set_option maxRecDepth 12000 in
private theorem valueM60 : npProduct 60 = M60 := by decide

private abbrev M62 : ℕ := 268312793608724542788958339316537387534786085519360000000000000
set_option maxRecDepth 12000 in
private theorem valueM62 : npProduct 62 = M62 := by decide

private abbrev M63 : ℕ := 16903705997349646195704375376941855414691523387719680000000000000
set_option maxRecDepth 12000 in
private theorem valueM63 : npProduct 63 = M63 := by decide

private abbrev M65 : ℕ := 70319416948974528174130201568078118525116737292913868800000000000000
set_option maxRecDepth 12000 in
private theorem valueM65 : npProduct 65 = M65 := by decide

private abbrev M66 : ℕ := 4641081518632318859492593303493155822657704661332315340800000000000000
set_option maxRecDepth 12000 in
private theorem valueM66 : npProduct 66 = M66 := by decide

private abbrev M68 : ℕ := 315593543266997682445496344637534595940723916970597443174400000000000000
set_option maxRecDepth 12000 in
private theorem valueM68 : npProduct 68 = M68 := by decide

private abbrev M69 : ℕ := 21775954485422840088739247779989887119909950270971223579033600000000000000
set_option maxRecDepth 12000 in
private theorem valueM69 : npProduct 69 = M69 := by decide

private abbrev M70 : ℕ := 1524316813979598806211747344599292098393696518967985650532352000000000000000
set_option maxRecDepth 12000 in
private theorem valueM70 : npProduct 70 = M70 := by decide

private abbrev M72 : ℕ := 109750810606531114047245808811149031084346149365694966838329344000000000000000
set_option maxRecDepth 12000 in
private theorem valueM72 : npProduct 72 = M72 := by decide

private abbrev M74 : ℕ := 8121559984883302439496189852025028300241615053061427546036371456000000000000000
set_option maxRecDepth 12000 in
private theorem valueM74 : npProduct 74 = M74 := by decide

private abbrev M75 : ℕ := 609116998866247682962214238901877122518121128979607065952727859200000000000000000
set_option maxRecDepth 12000 in
private theorem valueM75 : npProduct 75 = M75 := by decide

private abbrev M76 : ℕ := 46292891913834823905128282156542661311377205802450137012407317299200000000000000000
set_option maxRecDepth 12000 in
private theorem valueM76 : npProduct 76 = M76 := by decide

private abbrev M77 : ℕ := 3564552677365281440694877726053784920976044846788660549955363432038400000000000000000
set_option maxRecDepth 12000 in
private theorem valueM77 : npProduct 77 = M77 := by decide

private abbrev M78 : ℕ := 278035108834491952374200462632195223836131498049515522896518347698995200000000000000000
set_option maxRecDepth 12000 in
private theorem valueM78 : npProduct 78 = M78 := by decide

private abbrev M80 : ℕ := 22242808706759356189936037010575617906890519843961241831721467815919616000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM80 : npProduct 80 = M80 := by decide

private abbrev M82 : ℕ := 147736735430295643813555157824243254137566832803590568246293989233338089472000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM82 : npProduct 82 = M82 := by decide

private abbrev M84 : ℕ := 12409885776144834080338633257236433347555613955501607732688695095600399515648000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM84 : npProduct 84 = M84 := by decide

private abbrev M85 : ℕ := 1054840290972310896828783826865096834542227186217636657278539083126033958830080000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM85 : npProduct 85 = M85 := by decide

private abbrev M87 : ℕ := 7892315057054830130072960592604654516044943807280357469758029419948986079966658560000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM87 : npProduct 87 = M87 := by decide

private abbrev M90 : ℕ := 62507135251874254630177847893428863767075954953660431160483593005995969753335935795200000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM90 : npProduct 90 = M90 := by decide

private abbrev M91 : ℕ := 5688149307920557171346184158302026602803911900783099235604006963545633247553570157363200000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM91 : npProduct 91 = M91 := by decide

private abbrev M93 : ℕ := 48667805478568287158037951658432139613590270223100197059827883580096438066068346266399539200000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM93 : npProduct 93 = M93 := by decide

private abbrev M95 : ℕ := 434603502923614804321278908309799006749361113092284759744263000370261191929990332158947885056000000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM95 : npProduct 95 = M95 := by decide

private abbrev M99 : ℕ := 404786225795031439826404604968480316494300945845249286947728604440858312074057555450186788558077952000000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM99 : npProduct 99 = M99 := by decide

private abbrev M102 : ℕ := 4128819503109320686229326970678499228241869647621542726866831765296754783155387065591905243292395110400000000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM102 : npProduct 102 = M102 := by decide

private abbrev M105 : ℕ := 45086708973953781893624250519809211572401216552027246577385802877040562232056826756263605256752954605568000000000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM105 : npProduct 105 = M105 := by decide

private abbrev M110 : ℕ := 56776790876720518463003146194585343948893403979636871069970393846999639207584520797627632827723860675699671040000000000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM110 : npProduct 110 = M110 := by decide

private abbrev M115 : ℕ := 9253681231391796155325242537868124297201347085383225568769941084970342636782135897110559247529988400915110848941260800000000000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM115 : npProduct 115 = M115 := by decide

private abbrev M119 : ℕ := 1763548283804535281092681800187652301147021457670494411642451482570063998320889177770797690929192070189321617332187975332659200000000000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM119 : npProduct 119 = M119 := by decide

private abbrev M130 : ℕ := 1610883705884451987388839710215553769692729969037945774299544264166823485418649783741445360047697702734971661228634530278400316331118003486720000000000000000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM130 : npProduct 130 = M130 := by decide

private abbrev M133 : ℕ := 28280674340507439090598469952544261980725567336430176013602799101712753110009815603364814740997380869215162484529907813567595953509107669212856320000000000000000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM133 : npProduct 133 = M133 := by decide

private abbrev M140 : ℕ := 1344232397346947224040266888114037605244292412222609820873842826925797181303679001657229905131321776702977247300158102913539796630535293046653871064088576000000000000000000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM140 : npProduct 140 = M140 := by decide

private abbrev M143 : ℕ := 3848733611534322556721993979636154313304774842885516418195659594541288496460903318878891173957123419680022493698458471724489814563530602145354844321660950020096000000000000000000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM143 : npProduct 143 = M143 := by decide

private abbrev M145 : ℕ := 80361557808836654984355234294802902061803698719449582811925372334022103806103661298191247712224737002918869668423812889607347328086518972795009149436280636419604480000000000000000000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM145 : npProduct 145 = M145 := by decide

private abbrev M154 : ℕ := 137128350365154472988329233929249459205894562183366878651785481396040014520777398197109064331816486540297001700872548596562818576642205115275269512148916679634352738816835452928000000000000000000000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM154 : npProduct 154 = M154 := by decide

private abbrev M161 : ℕ := 2145772217922052843472583912377867123002785224570095907116586092963111265220215936368290190765423294028044205357073411075664413660934219757649122322751473780006797138727763209030235638988800000000000000000000000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM161 : npProduct 161 = M161 := by decide

private abbrev M182 : ℕ := 1226142947260565158221206045945150818069207384937482894587968425682228866832259256278716825054571339906392699910600146274756329168892846677390046349615155062327191370210106998776699951387781450149049784901034239705743360000000000000000000000000000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM182 : npProduct 182 = M182 := by decide

private abbrev M187 : ℕ := 265666195429059469241560819546790945067625380411380383186023911854262128186151177689064544530915512438774115611445741876433364583623661434143138662181668260904198078815014395763631450327285708232503497833064494439934078648477286400000000000000000000000000000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM187 : npProduct 187 = M187 := by decide

private abbrev M209 : ℕ := 64606030508843510981724832580661812171345879766103901168953925866473709361294533172768208588518759063979206890816971105952563131877729399500712603281685562391891645003365388031506660253535546540035520954110445324548995586425152547165944487032479463355183870729256960000000000000000000000000000000000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM209 : npProduct 209 = M209 := by decide

private abbrev M221 : ℕ := 3066825731690285725381729883294841796010845769913654909452188339149175669504686902864137191629200857932963816945908451626496541290193669389653595815320654425492537468074336713098919879621891147185079668033479629899490534417999116946691872714363827793789428333554248330878732133489683988480000000000000000000000000000000000000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM221 : npProduct 221 = M221 := by decide

private abbrev M247 : ℕ := 817872440865401526936380729445975594260775140730880760564924049563452207934297273336073191896718549522901379717244617659541390928521065259567729597237903653347780435562042018985304197612240686536949582384535098747530668801333214216308105750348989164137552489427624522308773117619486256421241412377582164001668430840595821489029120000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM247 : npProduct 247 = M247 := by decide

private abbrev M323 : ℕ := 36489158069959923310625034449538566310932924076087852038251426272274973070718193801587223781873550441206207432985266232034849060587966680347081567926192735531981888720109831716500483477585579311751434509263225884165737332637191694590068068464633130584048887616834284951173765537043866387760696022755984475872872843452705679163307624907381640729159061561516292939461370323905054437101291797547675845673824069489646909332867252662826354838375033285748597721660601139200000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 12000 in
private theorem valueM323 : npProduct 323 = M323 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_6_2_3 : PLift (Valid 6 2 3) := by
  refine ⟨?_⟩
  apply transfer (a := 8) (b := 3) (M := M6)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM6
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_6_3_2 : PLift (Valid 6 3 2) := by
  refine ⟨?_⟩
  apply transfer (a := 3) (b := 8) (M := M6)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM6
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_12_2_3 : PLift (Valid 12 2 3) := by
  refine ⟨?_⟩
  apply transfer (a := 256) (b := 81) (M := M12)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM12
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_12_3_2 : PLift (Valid 12 3 2) := by
  refine ⟨?_⟩
  apply transfer (a := 81) (b := 256) (M := M12)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM12
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_18_2_3 : PLift (Valid 18 2 3) := by
  refine ⟨?_⟩
  apply transfer (a := 32768) (b := 729) (M := M18)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM18
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_18_3_2 : PLift (Valid 18 3 2) := by
  refine ⟨?_⟩
  apply transfer (a := 729) (b := 32768) (M := M18)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM18
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_24_2_3 : PLift (Valid 24 2 3) := by
  refine ⟨?_⟩
  apply transfer (a := 524288) (b := 19683) (M := M24)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM24
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_24_3_2 : PLift (Valid 24 3 2) := by
  refine ⟨?_⟩
  apply transfer (a := 19683) (b := 524288) (M := M24)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM24
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_30_2_3 : PLift (Valid 30 2 3) := by
  refine ⟨?_⟩
  apply transfer (a := 33554432) (b := 1594323) (M := M30)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM30
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_30_3_2 : PLift (Valid 30 3 2) := by
  refine ⟨?_⟩
  apply transfer (a := 1594323) (b := 33554432) (M := M30)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM30
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_36_2_3 : PLift (Valid 36 2 3) := by
  refine ⟨?_⟩
  apply transfer (a := 4294967296) (b := 14348907) (M := M36)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM36
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_36_3_2 : PLift (Valid 36 3 2) := by
  refine ⟨?_⟩
  apply transfer (a := 14348907) (b := 4294967296) (M := M36)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM36
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_42_2_3 : PLift (Valid 42 2 3) := by
  refine ⟨?_⟩
  apply transfer (a := 274877906944) (b := 387420489) (M := M42)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM42
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_42_3_2 : PLift (Valid 42 3 2) := by
  refine ⟨?_⟩
  apply transfer (a := 387420489) (b := 274877906944) (M := M42)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM42
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_48_2_3 : PLift (Valid 48 2 3) := by
  refine ⟨?_⟩
  apply transfer (a := 4398046511104) (b := 10460353203) (M := M48)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM48
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_48_3_2 : PLift (Valid 48 3 2) := by
  refine ⟨?_⟩
  apply transfer (a := 10460353203) (b := 4398046511104) (M := M48)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM48
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_54_2_3 : PLift (Valid 54 2 3) := by
  refine ⟨?_⟩
  apply transfer (a := 562949953421312) (b := 94143178827) (M := M54)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM54
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_54_3_2 : PLift (Valid 54 3 2) := by
  refine ⟨?_⟩
  apply transfer (a := 94143178827) (b := 562949953421312) (M := M54)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM54
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_60_2_3 : PLift (Valid 60 2 3) := by
  refine ⟨?_⟩
  apply transfer (a := 18014398509481984) (b := 7625597484987) (M := M60)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM60
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_60_3_2 : PLift (Valid 60 3 2) := by
  refine ⟨?_⟩
  apply transfer (a := 7625597484987) (b := 18014398509481984) (M := M60)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM60
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_66_2_3 : PLift (Valid 66 2 3) := by
  refine ⟨?_⟩
  apply transfer (a := 9223372036854775808) (b := 205891132094649) (M := M66)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM66
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_66_3_2 : PLift (Valid 66 3 2) := by
  refine ⟨?_⟩
  apply transfer (a := 205891132094649) (b := 9223372036854775808) (M := M66)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM66
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_72_2_3 : PLift (Valid 72 2 3) := by
  refine ⟨?_⟩
  apply transfer (a := 147573952589676412928) (b := 1853020188851841) (M := M72)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM72
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_72_3_2 : PLift (Valid 72 3 2) := by
  refine ⟨?_⟩
  apply transfer (a := 1853020188851841) (b := 147573952589676412928) (M := M72)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM72
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_78_2_3 : PLift (Valid 78 2 3) := by
  refine ⟨?_⟩
  apply transfer (a := 9444732965739290427392) (b := 50031545098999707) (M := M78)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM78
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_78_3_2 : PLift (Valid 78 3 2) := by
  refine ⟨?_⟩
  apply transfer (a := 50031545098999707) (b := 9444732965739290427392) (M := M78)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM78
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_84_2_3 : PLift (Valid 84 2 3) := by
  refine ⟨?_⟩
  apply transfer (a := 604462909807314587353088) (b := 12157665459056928801) (M := M84)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM84
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_84_3_2 : PLift (Valid 84 3 2) := by
  refine ⟨?_⟩
  apply transfer (a := 12157665459056928801) (b := 604462909807314587353088) (M := M84)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM84
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_10_2_5 : PLift (Valid 10 2 5) := by
  refine ⟨?_⟩
  apply transfer (a := 128) (b := 5) (M := M10)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM10
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_10_5_2 : PLift (Valid 10 5 2) := by
  refine ⟨?_⟩
  apply transfer (a := 5) (b := 128) (M := M10)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM10
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_20_2_5 : PLift (Valid 20 2 5) := by
  refine ⟨?_⟩
  apply transfer (a := 65536) (b := 125) (M := M20)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM20
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_20_5_2 : PLift (Valid 20 5 2) := by
  refine ⟨?_⟩
  apply transfer (a := 125) (b := 65536) (M := M20)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM20
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_30_2_5 : PLift (Valid 30 2 5) := by
  refine ⟨?_⟩
  apply transfer (a := 33554432) (b := 15625) (M := M30)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM30
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_30_5_2 : PLift (Valid 30 5 2) := by
  refine ⟨?_⟩
  apply transfer (a := 15625) (b := 33554432) (M := M30)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM30
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_40_2_5 : PLift (Valid 40 2 5) := by
  refine ⟨?_⟩
  apply transfer (a := 34359738368) (b := 390625) (M := M40)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM40
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_40_5_2 : PLift (Valid 40 5 2) := by
  refine ⟨?_⟩
  apply transfer (a := 390625) (b := 34359738368) (M := M40)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM40
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_50_2_5 : PLift (Valid 50 2 5) := by
  refine ⟨?_⟩
  apply transfer (a := 70368744177664) (b := 9765625) (M := M50)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM50
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_50_5_2 : PLift (Valid 50 5 2) := by
  refine ⟨?_⟩
  apply transfer (a := 9765625) (b := 70368744177664) (M := M50)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM50
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_60_2_5 : PLift (Valid 60 2 5) := by
  refine ⟨?_⟩
  apply transfer (a := 18014398509481984) (b := 1220703125) (M := M60)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM60
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_60_5_2 : PLift (Valid 60 5 2) := by
  refine ⟨?_⟩
  apply transfer (a := 1220703125) (b := 18014398509481984) (M := M60)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM60
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_70_2_5 : PLift (Valid 70 2 5) := by
  refine ⟨?_⟩
  apply transfer (a := 73786976294838206464) (b := 30517578125) (M := M70)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM70
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_70_5_2 : PLift (Valid 70 5 2) := by
  refine ⟨?_⟩
  apply transfer (a := 30517578125) (b := 73786976294838206464) (M := M70)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM70
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_80_2_5 : PLift (Valid 80 2 5) := by
  refine ⟨?_⟩
  apply transfer (a := 18889465931478580854784) (b := 3814697265625) (M := M80)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM80
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_80_5_2 : PLift (Valid 80 5 2) := by
  refine ⟨?_⟩
  apply transfer (a := 3814697265625) (b := 18889465931478580854784) (M := M80)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM80
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_14_2_7 : PLift (Valid 14 2 7) := by
  refine ⟨?_⟩
  apply transfer (a := 1024) (b := 7) (M := M14)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM14
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_14_7_2 : PLift (Valid 14 7 2) := by
  refine ⟨?_⟩
  apply transfer (a := 7) (b := 1024) (M := M14)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM14
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_28_2_7 : PLift (Valid 28 2 7) := by
  refine ⟨?_⟩
  apply transfer (a := 8388608) (b := 343) (M := M28)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM28
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_28_7_2 : PLift (Valid 28 7 2) := by
  refine ⟨?_⟩
  apply transfer (a := 343) (b := 8388608) (M := M28)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM28
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_42_2_7 : PLift (Valid 42 2 7) := by
  refine ⟨?_⟩
  apply transfer (a := 274877906944) (b := 16807) (M := M42)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM42
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_42_7_2 : PLift (Valid 42 7 2) := by
  refine ⟨?_⟩
  apply transfer (a := 16807) (b := 274877906944) (M := M42)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM42
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_56_2_7 : PLift (Valid 56 2 7) := by
  refine ⟨?_⟩
  apply transfer (a := 1125899906842624) (b := 5764801) (M := M56)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM56
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_56_7_2 : PLift (Valid 56 7 2) := by
  refine ⟨?_⟩
  apply transfer (a := 5764801) (b := 1125899906842624) (M := M56)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM56
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_70_2_7 : PLift (Valid 70 2 7) := by
  refine ⟨?_⟩
  apply transfer (a := 73786976294838206464) (b := 282475249) (M := M70)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM70
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_70_7_2 : PLift (Valid 70 7 2) := by
  refine ⟨?_⟩
  apply transfer (a := 282475249) (b := 73786976294838206464) (M := M70)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM70
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_84_2_7 : PLift (Valid 84 2 7) := by
  refine ⟨?_⟩
  apply transfer (a := 604462909807314587353088) (b := 13841287201) (M := M84)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM84
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_84_7_2 : PLift (Valid 84 7 2) := by
  refine ⟨?_⟩
  apply transfer (a := 13841287201) (b := 604462909807314587353088) (M := M84)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM84
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_22_2_11 : PLift (Valid 22 2 11) := by
  refine ⟨?_⟩
  apply transfer (a := 262144) (b := 11) (M := M22)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM22
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_22_11_2 : PLift (Valid 22 11 2) := by
  refine ⟨?_⟩
  apply transfer (a := 11) (b := 262144) (M := M22)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM22
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_44_2_11 : PLift (Valid 44 2 11) := by
  refine ⟨?_⟩
  apply transfer (a := 549755813888) (b := 1331) (M := M44)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM44
  apply byScreen (K := 14254433568865503912) (r := 922) [(11,3,0), (3,18,444), (5,8,1065), (7,5,1141), (13,2,512), (19,1,1261), (17,1,783), (2,1,666)]
  · exact fastPrimes (by decide)
  · decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_44_11_2 : PLift (Valid 44 11 2) := by
  refine ⟨?_⟩
  apply transfer (a := 1331) (b := 549755813888) (M := M44)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM44
  apply byScreen (K := 14254433568865503912) (r := 168933229061) [(2,40,0), (3,18,183251937963), (5,8,329853488333), (7,5,471219269047), (13,2,338311270085), (19,1,202541615643), (17,1,485078659313)]
  · exact fastPrimes (by decide)
  · decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_66_2_11 : PLift (Valid 66 2 11) := by
  refine ⟨?_⟩
  apply transfer (a := 9223372036854775808) (b := 161051) (M := M66)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM66
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_66_11_2 : PLift (Valid 66 11 2) := by
  refine ⟨?_⟩
  apply transfer (a := 161051) (b := 9223372036854775808) (M := M66)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM66
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_26_2_13 : PLift (Valid 26 2 13) := by
  refine ⟨?_⟩
  apply transfer (a := 4194304) (b := 13) (M := M26)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM26
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_26_13_2 : PLift (Valid 26 13 2) := by
  refine ⟨?_⟩
  apply transfer (a := 13) (b := 4194304) (M := M26)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM26
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

private def row_52_2_13Factors : List F := [(13,3,0), (5,11,879), (7,7,314), (11,3,799), (17,2,517), (23,1,2006), (19,1,1272), (2,1,1099)]
private def row_52_2_13 (j : ℕ) : Bool :=
  screen 2197 M52 999999999999999999999999 (140737488355328*3^j) ((fun j : ℕ => (141*1465^j)%2197) j) row_52_2_13Factors
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_52_2_13Block0 : PLift (∀ j < 1, row_52_2_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 0) (length := 1) (by intro j hj; omega) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_52_2_13Block1 : PLift (∀ j < 3, row_52_2_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 1) (length := 2) row_52_2_13Block0.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_52_2_13Block3 : PLift (∀ j < 9, row_52_2_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 3) (length := 6) row_52_2_13Block1.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_52_2_13Block9 : PLift (∀ j < 21, row_52_2_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 9) (length := 12) row_52_2_13Block3.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_52_2_13Block21 : PLift (∀ j < 23, row_52_2_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 21) (length := 2) row_52_2_13Block9.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_52_2_13 : PLift (Valid 52 2 13) := by
  refine ⟨?_⟩
  apply transfer (a := 140737488355328) (b := 2197) (M := M52)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM52
  apply bySplit (t := 3) (e := 22) (K := 999999999999999999999999) row_52_2_13Factors (fun j : ℕ => (141*1465^j)%2197)
    (by decide) (fastPrimes (by decide)) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) row_52_2_13Block21.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_52_13_2 : PLift (Valid 52 13 2) := by
  refine ⟨?_⟩
  apply transfer (a := 2197) (b := 140737488355328) (M := M52)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM52
  apply byScreen (K := 999999999999999999999999) (r := 131705177996611) [(2,48,0), (3,22,46912496118443), (5,11,84442493013197), (7,7,100526777396663), (11,3,38382951369635), (17,2,124180136784113), (23,1,122380424656807), (19,1,37036181146139)]
  · exact fastPrimes (by decide)
  · decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_78_2_13 : PLift (Valid 78 2 13) := by
  refine ⟨?_⟩
  apply transfer (a := 9444732965739290427392) (b := 371293) (M := M78)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM78
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_78_13_2 : PLift (Valid 78 13 2) := by
  refine ⟨?_⟩
  apply transfer (a := 371293) (b := 9444732965739290427392) (M := M78)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM78
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_34_2_17 : PLift (Valid 34 2 17) := by
  refine ⟨?_⟩
  apply transfer (a := 2147483648) (b := 17) (M := M34)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM34
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_34_17_2 : PLift (Valid 34 17 2) := by
  refine ⟨?_⟩
  apply transfer (a := 17) (b := 2147483648) (M := M34)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM34
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_68_2_17 : PLift (Valid 68 2 17) := by
  refine ⟨?_⟩
  apply transfer (a := 18446744073709551616) (b := 4913) (M := M68)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM68
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_68_17_2 : PLift (Valid 68 17 2) := by
  refine ⟨?_⟩
  apply transfer (a := 4913) (b := 18446744073709551616) (M := M68)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM68
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_38_2_19 : PLift (Valid 38 2 19) := by
  refine ⟨?_⟩
  apply transfer (a := 17179869184) (b := 19) (M := M38)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM38
  apply byScreen (K := 8395308926524272) (r := 15) [(19,1,0), (3,16,13), (5,7,4), (7,4,11), (11,2,7), (17,1,9), (13,1,3)]
  · exact fastPrimes (by decide)
  · decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_38_19_2 : PLift (Valid 38 19 2) := by
  refine ⟨?_⟩
  apply transfer (a := 19) (b := 17179869184) (M := M38)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM38
  apply byScreen (K := 8395308926524272) (r := 3616814565) [(2,34,0), (3,16,11453246123), (5,7,3435973837), (7,4,7362801079), (11,2,3123612579), (17,1,4042322161), (13,1,11893755589)]
  · exact fastPrimes (by decide)
  · decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_76_2_19 : PLift (Valid 76 2 19) := by
  refine ⟨?_⟩
  apply transfer (a := 2361183241434822606848) (b := 6859) (M := M76)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM76
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_76_19_2 : PLift (Valid 76 19 2) := by
  refine ⟨?_⟩
  apply transfer (a := 6859) (b := 2361183241434822606848) (M := M76)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM76
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

private def row_46_2_23Factors : List F := [(23,1,0), (5,9,14), (7,5,10), (11,3,21), (13,2,16), (19,1,17), (17,1,19)]
private def row_46_2_23 (j : ℕ) : Bool :=
  screen 23 M46 648537565669286019051 (2199023255552*3^j) ((fun j : ℕ => (15*8^j)%23) j) row_46_2_23Factors
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_46_2_23Block0 : PLift (∀ j < 2, row_46_2_23 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 0) (length := 2) (by intro j hj; omega) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_46_2_23Block2 : PLift (∀ j < 5, row_46_2_23 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 2) (length := 3) row_46_2_23Block0.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_46_2_23Block5 : PLift (∀ j < 17, row_46_2_23 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 5) (length := 12) row_46_2_23Block2.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_46_2_23Block17 : PLift (∀ j < 21, row_46_2_23 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 17) (length := 4) row_46_2_23Block5.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_46_2_23 : PLift (Valid 46 2 23) := by
  refine ⟨?_⟩
  apply transfer (a := 2199023255552) (b := 23) (M := M46)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM46
  apply bySplit (t := 3) (e := 20) (K := 648537565669286019051) row_46_2_23Factors (fun j : ℕ => (15*8^j)%23)
    (by decide) (fastPrimes (by decide)) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) row_46_2_23Block17.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_46_23_2 : PLift (Valid 46 23 2) := by
  refine ⟨?_⟩
  apply transfer (a := 23) (b := 2199023255552) (M := M46)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM46
  apply byScreen (K := 648537565669286019051) (r := 764877654105) [(2,41,0), (3,20,733007751851), (5,9,879609302221), (7,5,1570730896823), (11,3,999556025251), (13,2,338311270085), (19,1,1851809057307), (17,1,1034834473201)]
  · exact fastPrimes (by decide)
  · decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide +kernel

private def row_58_2_29Factors : List F := [(29,1,0), (5,12,6), (7,8,25), (11,4,8), (13,3,9), (19,2,26), (17,2,12), (23,1,24)]
private def row_58_2_29 (j : ℕ) : Bool :=
  screen 29 M58 999999999999999999999999 (9007199254740992*3^j) ((fun j : ℕ => (21*10^j)%29) j) row_58_2_29Factors
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_58_2_29Block0 : PLift (∀ j < 1, row_58_2_29 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 0) (length := 1) (by intro j hj; omega) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_58_2_29Block1 : PLift (∀ j < 2, row_58_2_29 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 1) (length := 1) row_58_2_29Block0.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_58_2_29Block2 : PLift (∀ j < 3, row_58_2_29 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 2) (length := 1) row_58_2_29Block1.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_58_2_29Block3 : PLift (∀ j < 5, row_58_2_29 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 3) (length := 2) row_58_2_29Block2.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_58_2_29Block5 : PLift (∀ j < 17, row_58_2_29 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 5) (length := 12) row_58_2_29Block3.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_58_2_29Block17 : PLift (∀ j < 27, row_58_2_29 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 17) (length := 10) row_58_2_29Block5.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_58_2_29 : PLift (Valid 58 2 29) := by
  refine ⟨?_⟩
  apply transfer (a := 9007199254740992) (b := 29) (M := M58)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM58
  apply bySplit (t := 3) (e := 26) (K := 999999999999999999999999) row_58_2_29Factors (fun j : ℕ => (21*10^j)%29)
    (by decide) (fastPrimes (by decide)) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) row_58_2_29Block17.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_58_29_2 : PLift (Valid 58 29 2) := by
  refine ⟨?_⟩
  apply transfer (a := 29) (b := 9007199254740992) (M := M58)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM58
  apply byScreen (K := 999999999999999999999999) (r := 2484744621997515) [(2,53,0), (3,26,3002399751580331), (5,12,3602879701896397), (7,8,6433713753386423), (11,4,3275345183542179), (13,3,1385722962267845), (19,2,8059073017399835), (17,2,4768517252509937), (23,1,7440729819133863)]
  · exact fastPrimes (by decide)
  · decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide +kernel

private def row_62_2_31Factors : List F := [(31,1,0), (5,13,25), (7,8,9), (11,4,17), (13,3,12), (19,2,18), (17,2,11), (29,1,15), (23,1,27)]
private def row_62_2_31 (j : ℕ) : Bool :=
  screen 31 M62 999999999999999999999999 (72057594037927936*3^j) ((fun j : ℕ => (15*21^j)%31) j) row_62_2_31Factors
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_62_2_31Block0 : PLift (∀ j < 1, row_62_2_31 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 0) (length := 1) (by intro j hj; omega) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_62_2_31Block1 : PLift (∀ j < 2, row_62_2_31 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 1) (length := 1) row_62_2_31Block0.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_62_2_31Block2 : PLift (∀ j < 4, row_62_2_31 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 2) (length := 2) row_62_2_31Block1.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_62_2_31Block4 : PLift (∀ j < 16, row_62_2_31 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 4) (length := 12) row_62_2_31Block2.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_62_2_31Block16 : PLift (∀ j < 28, row_62_2_31 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 16) (length := 12) row_62_2_31Block4.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_62_2_31 : PLift (Valid 62 2 31) := by
  refine ⟨?_⟩
  apply transfer (a := 72057594037927936) (b := 31) (M := M62)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM62
  apply bySplit (t := 3) (e := 27) (K := 999999999999999999999999) row_62_2_31Factors (fun j : ℕ => (15*21^j)%31)
    (by decide) (fastPrimes (by decide)) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) row_62_2_31Block16.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_62_31_2 : PLift (Valid 62 31 2) := by
  refine ⟨?_⟩
  apply transfer (a := 31) (b := 72057594037927936) (M := M62)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM62
  apply byScreen (K := 999999999999999999999999) (r := 37191016277640225) [(2,56,0), (3,27,48038396025285291), (5,13,57646075230342349), (7,8,51469710027091383), (11,4,39304142202506147), (13,3,55428918490713797), (19,2,53095069291104795), (17,2,67818912035696881), (29,1,69572849415930421), (23,1,34462327583356839)]
  · exact fastPrimes (by decide)
  · decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_74_2_37 : PLift (Valid 74 2 37) := by
  refine ⟨?_⟩
  apply transfer (a := 1180591620717411303424) (b := 37) (M := M74)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM74
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_74_37_2 : PLift (Valid 74 37 2) := by
  refine ⟨?_⟩
  apply transfer (a := 37) (b := 1180591620717411303424) (M := M74)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM74
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_82_2_41 : PLift (Valid 82 2 41) := by
  refine ⟨?_⟩
  apply transfer (a := 302231454903657293676544) (b := 41) (M := M82)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM82
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_82_41_2 : PLift (Valid 82 41 2) := by
  refine ⟨?_⟩
  apply transfer (a := 41) (b := 302231454903657293676544) (M := M82)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM82
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_15_3_5 : PLift (Valid 15 3 5) := by
  refine ⟨?_⟩
  apply transfer (a := 243) (b := 25) (M := M15)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM15
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_15_5_3 : PLift (Valid 15 5 3) := by
  refine ⟨?_⟩
  apply transfer (a := 25) (b := 243) (M := M15)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM15
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_30_3_5 : PLift (Valid 30 3 5) := by
  refine ⟨?_⟩
  apply transfer (a := 1594323) (b := 15625) (M := M30)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM30
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_30_5_3 : PLift (Valid 30 5 3) := by
  refine ⟨?_⟩
  apply transfer (a := 15625) (b := 1594323) (M := M30)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM30
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_45_3_5 : PLift (Valid 45 3 5) := by
  refine ⟨?_⟩
  apply transfer (a := 1162261467) (b := 1953125) (M := M45)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM45
  apply byScreen (K := 95621647322214589634) (r := 163822) [(5,9,0), (2,40,976563), (7,5,279018), (11,3,1065341), (13,2,751202), (19,1,1850329), (17,1,804228), (3,1,651042)]
  · exact fastPrimes (by decide)
  · decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_45_5_3 : PLift (Valid 45 5 3) := by
  refine ⟨?_⟩
  apply transfer (a := 1953125) (b := 1162261467) (M := M45)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM45
  apply byScreen (K := 95621647322214589634) (r := 1064774620) [(3,20,0), (2,40,581130734), (7,5,332074705), (11,3,845281067), (13,2,357618913), (19,1,367029937), (17,1,341841608)]
  · exact fastPrimes (by decide)
  · decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_60_3_5 : PLift (Valid 60 3 5) := by
  refine ⟨?_⟩
  apply transfer (a := 7625597484987) (b := 1220703125) (M := M60)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM60
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_60_5_3 : PLift (Valid 60 5 3) := by
  refine ⟨?_⟩
  apply transfer (a := 1220703125) (b := 7625597484987) (M := M60)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM60
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_75_3_5 : PLift (Valid 75 3 5) := by
  refine ⟨?_⟩
  apply transfer (a := 16677181699666569) (b := 152587890625) (M := M75)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM75
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_75_5_3 : PLift (Valid 75 5 3) := by
  refine ⟨?_⟩
  apply transfer (a := 152587890625) (b := 16677181699666569) (M := M75)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM75
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_90_3_5 : PLift (Valid 90 3 5) := by
  refine ⟨?_⟩
  apply transfer (a := 109418989131512359209) (b := 95367431640625) (M := M90)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM90
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_90_5_3 : PLift (Valid 90 5 3) := by
  refine ⟨?_⟩
  apply transfer (a := 95367431640625) (b := 109418989131512359209) (M := M90)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM90
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_105_3_5 : PLift (Valid 105 3 5) := by
  refine ⟨?_⟩
  apply transfer (a := 239299329230617529590083) (b := 59604644775390625) (M := M105)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM105
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_105_5_3 : PLift (Valid 105 5 3) := by
  refine ⟨?_⟩
  apply transfer (a := 59604644775390625) (b := 239299329230617529590083) (M := M105)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM105
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_21_3_7 : PLift (Valid 21 3 7) := by
  refine ⟨?_⟩
  apply transfer (a := 6561) (b := 49) (M := M21)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM21
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_21_7_3 : PLift (Valid 21 7 3) := by
  refine ⟨?_⟩
  apply transfer (a := 49) (b := 6561) (M := M21)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM21
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_42_3_7 : PLift (Valid 42 3 7) := by
  refine ⟨?_⟩
  apply transfer (a := 387420489) (b := 16807) (M := M42)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM42
  apply byScreen (K := 2148936715771523908) (r := 14580) [(7,5,0), (2,38,8404), (5,8,6723), (13,2,9050), (11,2,1528), (19,1,10615), (17,1,2966)]
  · exact fastPrimes (by decide)
  · decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_42_7_3 : PLift (Valid 42 7 3) := by
  refine ⟨?_⟩
  apply transfer (a := 16807) (b := 387420489) (M := M42)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM42
  apply byScreen (K := 2148936715771523908) (r := 51334886) [(3,18,0), (2,38,193710245), (5,8,77484098), (13,2,357618913), (11,2,70440089), (19,1,367029937), (17,1,341841608)]
  · exact fastPrimes (by decide)
  · decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_63_3_7 : PLift (Valid 63 3 7) := by
  refine ⟨?_⟩
  apply transfer (a := 22876792454961) (b := 40353607) (M := M63)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM63
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_63_7_3 : PLift (Valid 63 7 3) := by
  refine ⟨?_⟩
  apply transfer (a := 40353607) (b := 22876792454961) (M := M63)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM63
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_84_3_7 : PLift (Valid 84 3 7) := by
  refine ⟨?_⟩
  apply transfer (a := 12157665459056928801) (b := 13841287201) (M := M84)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM84
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_84_7_3 : PLift (Valid 84 7 3) := by
  refine ⟨?_⟩
  apply transfer (a := 13841287201) (b := 12157665459056928801) (M := M84)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM84
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_105_3_7 : PLift (Valid 105 3 7) := by
  refine ⟨?_⟩
  apply transfer (a := 239299329230617529590083) (b := 33232930569601) (M := M105)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM105
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_105_7_3 : PLift (Valid 105 7 3) := by
  refine ⟨?_⟩
  apply transfer (a := 33232930569601) (b := 239299329230617529590083) (M := M105)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM105
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_33_3_11 : PLift (Valid 33 3 11) := by
  refine ⟨?_⟩
  apply transfer (a := 4782969) (b := 121) (M := M33)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM33
  apply byScreen (K := 6579913014452) (r := 118) [(11,2,0), (2,30,61), (5,6,97), (7,3,52), (13,1,28)]
  · exact fastPrimes (by decide)
  · decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_33_11_3 : PLift (Valid 33 11 3) := by
  refine ⟨?_⟩
  apply transfer (a := 121) (b := 4782969) (M := M33)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM33
  apply byScreen (K := 6579913014452) (r := 118586) [(3,14,0), (2,30,2391485), (5,6,956594), (7,3,2049844), (13,1,3679207)]
  · exact fastPrimes (by decide)
  · decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide +kernel

private def row_66_3_11Factors : List F := [(11,5,0), (5,14,128841), (7,9,69022), (13,4,136274), (19,2,67811), (17,2,47368), (31,1,25976), (29,1,11107), (23,1,63020)]
private def row_66_3_11 (j : ℕ) : Bool :=
  screen 161051 M66 999999999999999999999999 (205891132094649*2^j) ((fun j : ℕ => (60015*80526^j)%161051) j) row_66_3_11Factors
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_66_3_11Block0 : PLift (∀ j < 3, row_66_3_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 0) (length := 3) (by intro j hj; omega) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_66_3_11Block3 : PLift (∀ j < 15, row_66_3_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 3) (length := 12) row_66_3_11Block0.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_66_3_11Block15 : PLift (∀ j < 27, row_66_3_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 15) (length := 12) row_66_3_11Block3.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_66_3_11Block27 : PLift (∀ j < 39, row_66_3_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 27) (length := 12) row_66_3_11Block15.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_66_3_11Block39 : PLift (∀ j < 51, row_66_3_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 39) (length := 12) row_66_3_11Block27.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_66_3_11Block51 : PLift (∀ j < 63, row_66_3_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 51) (length := 12) row_66_3_11Block39.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_66_3_11Block63 : PLift (∀ j < 64, row_66_3_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 63) (length := 1) row_66_3_11Block51.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_66_3_11 : PLift (Valid 66 3 11) := by
  refine ⟨?_⟩
  apply transfer (a := 205891132094649) (b := 161051) (M := M66)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM66
  apply bySplit (t := 2) (e := 63) (K := 999999999999999999999999) row_66_3_11Factors (fun j : ℕ => (60015*80526^j)%161051)
    (by decide) (fastPrimes (by decide)) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) row_66_3_11Block63.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_66_11_3 : PLift (Valid 66 11 3) := by
  refine ⟨?_⟩
  apply transfer (a := 161051) (b := 205891132094649) (M := M66)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM66
  apply byScreen (K := 999999999999999999999999) (r := 129166639277713) [(3,30,0), (2,63,102945566047325), (5,14,41178226418930), (7,9,176478113223985), (13,4,190053352702753), (19,2,130036504480831), (17,2,96889944515129), (31,1,199249482672241), (29,1,113595107362565), (23,1,170083978686884)]
  · exact fastPrimes (by decide)
  · decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_99_3_11 : PLift (Valid 99 3 11) := by
  refine ⟨?_⟩
  apply transfer (a := 8862938119652501095929) (b := 214358881) (M := M99)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM99
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_99_11_3 : PLift (Valid 99 11 3) := by
  refine ⟨?_⟩
  apply transfer (a := 214358881) (b := 8862938119652501095929) (M := M99)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM99
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_39_3_13 : PLift (Valid 39 3 13) := by
  refine ⟨?_⟩
  apply transfer (a := 129140163) (b := 169) (M := M39)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM39
  apply byScreen (K := 52428687442080287) (r := 127) [(13,2,0), (2,34,85), (5,7,34), (7,4,145), (11,2,123), (19,1,89), (17,1,10)]
  · exact fastPrimes (by decide)
  · decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_39_13_3 : PLift (Valid 39 13 3) := by
  refine ⟨?_⟩
  apply transfer (a := 169) (b := 129140163) (M := M39)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM39
  apply byScreen (K := 52428687442080287) (r := 32094005) [(3,17,0), (2,34,64570082), (5,7,77484098), (7,4,73794379), (11,2,70440089), (19,1,108749611), (17,1,83561282)]
  · exact fastPrimes (by decide)
  · decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_78_3_13 : PLift (Valid 78 3 13) := by
  refine ⟨?_⟩
  apply transfer (a := 50031545098999707) (b := 371293) (M := M78)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM78
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_78_13_3 : PLift (Valid 78 13 3) := by
  refine ⟨?_⟩
  apply transfer (a := 371293) (b := 50031545098999707) (M := M78)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM78
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

private def row_51_3_17Factors : List F := [(17,2,0), (5,11,58), (7,7,124), (11,3,184), (13,2,89), (23,1,88), (19,1,213)]
private def row_51_3_17 (j : ℕ) : Bool :=
  screen 289 M51 999999999999999999999999 (31381059609*2^j) ((fun j : ℕ => (26*145^j)%289) j) row_51_3_17Factors
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_51_3_17Block0 : PLift (∀ j < 1, row_51_3_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 0) (length := 1) (by intro j hj; omega) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_51_3_17Block1 : PLift (∀ j < 2, row_51_3_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 1) (length := 1) row_51_3_17Block0.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_51_3_17Block2 : PLift (∀ j < 3, row_51_3_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 2) (length := 1) row_51_3_17Block1.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_51_3_17Block3 : PLift (∀ j < 4, row_51_3_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 3) (length := 1) row_51_3_17Block2.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_51_3_17Block4 : PLift (∀ j < 5, row_51_3_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 4) (length := 1) row_51_3_17Block3.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_51_3_17Block5 : PLift (∀ j < 6, row_51_3_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 5) (length := 1) row_51_3_17Block4.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_51_3_17Block6 : PLift (∀ j < 7, row_51_3_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 6) (length := 1) row_51_3_17Block5.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_51_3_17Block7 : PLift (∀ j < 8, row_51_3_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 7) (length := 1) row_51_3_17Block6.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_51_3_17Block8 : PLift (∀ j < 9, row_51_3_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 8) (length := 1) row_51_3_17Block7.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_51_3_17Block9 : PLift (∀ j < 10, row_51_3_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 9) (length := 1) row_51_3_17Block8.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_51_3_17Block10 : PLift (∀ j < 11, row_51_3_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 10) (length := 1) row_51_3_17Block9.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_51_3_17Block11 : PLift (∀ j < 12, row_51_3_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 11) (length := 1) row_51_3_17Block10.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_51_3_17Block12 : PLift (∀ j < 14, row_51_3_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 12) (length := 2) row_51_3_17Block11.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_51_3_17Block14 : PLift (∀ j < 16, row_51_3_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 14) (length := 2) row_51_3_17Block12.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_51_3_17Block16 : PLift (∀ j < 19, row_51_3_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 16) (length := 3) row_51_3_17Block14.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_51_3_17Block19 : PLift (∀ j < 24, row_51_3_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 19) (length := 5) row_51_3_17Block16.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_51_3_17Block24 : PLift (∀ j < 36, row_51_3_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 24) (length := 12) row_51_3_17Block19.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_51_3_17Block36 : PLift (∀ j < 47, row_51_3_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 36) (length := 11) row_51_3_17Block24.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_51_3_17 : PLift (Valid 51 3 17) := by
  refine ⟨?_⟩
  apply transfer (a := 31381059609) (b := 289) (M := M51)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM51
  apply bySplit (t := 2) (e := 46) (K := 999999999999999999999999) row_51_3_17Factors (fun j : ℕ => (26*145^j)%289)
    (by decide) (fastPrimes (by decide)) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) row_51_3_17Block36.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_51_17_3 : PLift (Valid 51 17 3) := by
  refine ⟨?_⟩
  apply transfer (a := 289) (b := 31381059609) (M := M51)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM51
  apply byScreen (K := 999999999999999999999999) (r := 28557850094) [(3,22,0), (2,46,15690529805), (5,11,6276211922), (7,7,22415042578), (11,3,17116941605), (13,2,9655710649), (23,1,30016665713), (19,1,24774520744)]
  · exact fastPrimes (by decide)
  · decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_102_3_17 : PLift (Valid 102 3 17) := by
  refine ⟨?_⟩
  apply transfer (a := 79766443076872509863361) (b := 1419857) (M := M102)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM102
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_102_17_3 : PLift (Valid 102 17 3) := by
  refine ⟨?_⟩
  apply transfer (a := 1419857) (b := 79766443076872509863361) (M := M102)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM102
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

private def row_57_3_19Factors : List F := [(19,2,0), (5,12,289), (7,8,258), (11,4,197), (13,3,250), (17,2,85), (23,1,157)]
private def row_57_3_19 (j : ℕ) : Bool :=
  screen 361 M57 999999999999999999999999 (2541865828329*2^j) ((fun j : ℕ => (269*181^j)%361) j) row_57_3_19Factors
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_57_3_19Block0 : PLift (∀ j < 1, row_57_3_19 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 0) (length := 1) (by intro j hj; omega) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_57_3_19Block1 : PLift (∀ j < 2, row_57_3_19 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 1) (length := 1) row_57_3_19Block0.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_57_3_19Block2 : PLift (∀ j < 3, row_57_3_19 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 2) (length := 1) row_57_3_19Block1.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_57_3_19Block3 : PLift (∀ j < 4, row_57_3_19 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 3) (length := 1) row_57_3_19Block2.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_57_3_19Block4 : PLift (∀ j < 5, row_57_3_19 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 4) (length := 1) row_57_3_19Block3.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_57_3_19Block5 : PLift (∀ j < 6, row_57_3_19 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 5) (length := 1) row_57_3_19Block4.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_57_3_19Block6 : PLift (∀ j < 7, row_57_3_19 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 6) (length := 1) row_57_3_19Block5.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_57_3_19Block7 : PLift (∀ j < 8, row_57_3_19 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 7) (length := 1) row_57_3_19Block6.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_57_3_19Block8 : PLift (∀ j < 9, row_57_3_19 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 8) (length := 1) row_57_3_19Block7.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_57_3_19Block9 : PLift (∀ j < 10, row_57_3_19 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 9) (length := 1) row_57_3_19Block8.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_57_3_19Block10 : PLift (∀ j < 12, row_57_3_19 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 10) (length := 2) row_57_3_19Block9.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_57_3_19Block12 : PLift (∀ j < 15, row_57_3_19 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 12) (length := 3) row_57_3_19Block10.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_57_3_19Block15 : PLift (∀ j < 22, row_57_3_19 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 15) (length := 7) row_57_3_19Block12.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_57_3_19Block22 : PLift (∀ j < 34, row_57_3_19 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 22) (length := 12) row_57_3_19Block15.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_57_3_19Block34 : PLift (∀ j < 46, row_57_3_19 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 34) (length := 12) row_57_3_19Block22.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_57_3_19Block46 : PLift (∀ j < 53, row_57_3_19 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 46) (length := 7) row_57_3_19Block34.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_57_3_19 : PLift (Valid 57 3 19) := by
  refine ⟨?_⟩
  apply transfer (a := 2541865828329) (b := 361) (M := M57)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM57
  apply bySplit (t := 2) (e := 52) (K := 999999999999999999999999) row_57_3_19Factors (fun j : ℕ => (269*181^j)%361)
    (by decide) (fastPrimes (by decide)) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) row_57_3_19Block46.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_57_19_3 : PLift (Valid 57 19 3) := by
  refine ⟨?_⟩
  apply transfer (a := 361) (b := 2541865828329) (M := M57)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM57
  apply byScreen (K := 999999999999999999999999) (r := 647788521347) [(3,26,0), (2,52,1270932914165), (5,12,508373165666), (7,8,1089371069284), (11,4,1617550981664), (13,3,1955281406407), (17,2,299043038627), (23,1,2320834017170)]
  · exact fastPrimes (by decide)
  · decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide +kernel

private def row_69_3_23Factors : List F := [(23,2,0), (5,14,106), (7,9,378), (11,5,481), (13,4,407), (17,3,249), (19,2,362), (31,1,256), (29,1,73)]
private def row_69_3_23 (j : ℕ) : Bool :=
  screen 529 M69 999999999999999999999999 (617673396283947*2^j) ((fun j : ℕ => (244*265^j)%529) j) row_69_3_23Factors
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_69_3_23Block0 : PLift (∀ j < 1, row_69_3_23 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 0) (length := 1) (by intro j hj; omega) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_69_3_23Block1 : PLift (∀ j < 2, row_69_3_23 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 1) (length := 1) row_69_3_23Block0.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_69_3_23Block2 : PLift (∀ j < 3, row_69_3_23 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 2) (length := 1) row_69_3_23Block1.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_69_3_23Block3 : PLift (∀ j < 4, row_69_3_23 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 3) (length := 1) row_69_3_23Block2.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_69_3_23Block4 : PLift (∀ j < 5, row_69_3_23 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 4) (length := 1) row_69_3_23Block3.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_69_3_23Block5 : PLift (∀ j < 6, row_69_3_23 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 5) (length := 1) row_69_3_23Block4.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_69_3_23Block6 : PLift (∀ j < 8, row_69_3_23 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 6) (length := 2) row_69_3_23Block5.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_69_3_23Block8 : PLift (∀ j < 12, row_69_3_23 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 8) (length := 4) row_69_3_23Block6.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_69_3_23Block12 : PLift (∀ j < 24, row_69_3_23 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 12) (length := 12) row_69_3_23Block8.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_69_3_23Block24 : PLift (∀ j < 36, row_69_3_23 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 24) (length := 12) row_69_3_23Block12.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_69_3_23Block36 : PLift (∀ j < 48, row_69_3_23 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 36) (length := 12) row_69_3_23Block24.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_69_3_23Block48 : PLift (∀ j < 60, row_69_3_23 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 48) (length := 12) row_69_3_23Block36.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_69_3_23Block60 : PLift (∀ j < 66, row_69_3_23 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 60) (length := 6) row_69_3_23Block48.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_69_3_23 : PLift (Valid 69 3 23) := by
  refine ⟨?_⟩
  apply transfer (a := 617673396283947) (b := 529) (M := M69)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM69
  apply bySplit (t := 2) (e := 65) (K := 999999999999999999999999) row_69_3_23Factors (fun j : ℕ => (244*265^j)%529)
    (by decide) (fastPrimes (by decide)) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) row_69_3_23Block60.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_69_23_3 : PLift (Valid 69 23 3) := by
  refine ⟨?_⟩
  apply transfer (a := 529) (b := 617673396283947) (M := M69)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM69
  apply byScreen (K := 999999999999999999999999) (r := 332773001778686) [(3,31,0), (2,65,308836698141974), (5,14,247069358513579), (7,9,176478113223985), (11,5,393064888544330), (13,4,190053352702753), (17,3,508672208704427), (19,2,130036504480831), (31,1,199249482672241), (29,1,319486239457214)]
  · exact fastPrimes (by decide)
  · decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_87_3_29 : PLift (Valid 87 3 29) := by
  refine ⟨?_⟩
  apply transfer (a := 36472996377170786403) (b := 841) (M := M87)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM87
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_87_29_3 : PLift (Valid 87 29 3) := by
  refine ⟨?_⟩
  apply transfer (a := 841) (b := 36472996377170786403) (M := M87)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM87
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_93_3_31 : PLift (Valid 93 3 31) := by
  refine ⟨?_⟩
  apply transfer (a := 984770902183611232881) (b := 961) (M := M93)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM93
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_93_31_3 : PLift (Valid 93 31 3) := by
  refine ⟨?_⟩
  apply transfer (a := 961) (b := 984770902183611232881) (M := M93)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM93
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_35_5_7 : PLift (Valid 35 5 7) := by
  refine ⟨?_⟩
  apply transfer (a := 78125) (b := 2401) (M := M35)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM35
  apply byScreen (K := 226983157482090) (r := 1194) [(7,4,0), (2,31,1201), (3,14,1601), (11,2,1528), (17,1,565), (13,1,1847)]
  · exact fastPrimes (by decide)
  · decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_35_7_5 : PLift (Valid 35 7 5) := by
  refine ⟨?_⟩
  apply transfer (a := 2401) (b := 78125) (M := M35)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM35
  apply byScreen (K := 226983157482090) (r := 39274) [(5,7,0), (2,31,39063), (3,14,26042), (11,2,49716), (17,1,22978), (13,1,48077)]
  · exact fastPrimes (by decide)
  · decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_70_5_7 : PLift (Valid 70 5 7) := by
  refine ⟨?_⟩
  apply transfer (a := 30517578125) (b := 282475249) (M := M70)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM70
  apply byScreen (K := 999999999999999999999999) (r := 49512093) [(7,10,0), (2,66,141237625), (3,31,188316833), (11,5,256795681), (13,4,65186596), (17,3,132929529), (23,2,85970728), (19,2,118936947), (31,1,236914725), (29,1,58443155)]
  · exact fastPrimes (by decide)
  · decide
  · decide +kernel
  · decide
  · decide
  · decide
  · decide +kernel

private def row_70_7_5Factors : List F := [(5,15,0), (3,31,10172526042), (11,5,27743252841), (13,4,18780048077), (17,3,21541819853), (23,2,7961107337), (19,2,12849506579), (31,1,29533140121), (29,1,24203596444)]
private def row_70_7_5 (j : ℕ) : Bool :=
  screen 30517578125 M70 999999999999999999999999 (282475249*2^j) ((fun j : ℕ => (25168475251*15258789063^j)%30517578125) j) row_70_7_5Factors
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_70_7_5Block0 : PLift (∀ j < 3, row_70_7_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 0) (length := 3) (by intro j hj; omega) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_70_7_5Block3 : PLift (∀ j < 10, row_70_7_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 3) (length := 7) row_70_7_5Block0.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_70_7_5Block10 : PLift (∀ j < 22, row_70_7_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 10) (length := 12) row_70_7_5Block3.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_70_7_5Block22 : PLift (∀ j < 34, row_70_7_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 22) (length := 12) row_70_7_5Block10.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_70_7_5Block34 : PLift (∀ j < 46, row_70_7_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 34) (length := 12) row_70_7_5Block22.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_70_7_5Block46 : PLift (∀ j < 58, row_70_7_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 46) (length := 12) row_70_7_5Block34.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_70_7_5Block58 : PLift (∀ j < 67, row_70_7_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 58) (length := 9) row_70_7_5Block46.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_70_7_5 : PLift (Valid 70 7 5) := by
  refine ⟨?_⟩
  apply transfer (a := 282475249) (b := 30517578125) (M := M70)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM70
  apply bySplit (t := 2) (e := 66) (K := 999999999999999999999999) row_70_7_5Factors (fun j : ℕ => (25168475251*15258789063^j)%30517578125)
    (by decide) (fastPrimes (by decide)) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) row_70_7_5Block58.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_105_5_7 : PLift (Valid 105 5 7) := by
  refine ⟨?_⟩
  apply transfer (a := 59604644775390625) (b := 33232930569601) (M := M105)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM105
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_105_7_5 : PLift (Valid 105 7 5) := by
  refine ⟨?_⟩
  apply transfer (a := 33232930569601) (b := 59604644775390625) (M := M105)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM105
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_140_5_7 : PLift (Valid 140 5 7) := by
  refine ⟨?_⟩
  apply transfer (a := 116415321826934814453125) (b := 558545864083284007) (M := M140)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM140
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_140_7_5 : PLift (Valid 140 7 5) := by
  refine ⟨?_⟩
  apply transfer (a := 558545864083284007) (b := 116415321826934814453125) (M := M140)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM140
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

private def row_55_5_11Factors : List F := [(11,4,0), (3,25,9761), (7,7,10458), (13,3,4505), (17,2,3445), (23,1,4456), (19,1,9247)]
private def row_55_5_11 (j : ℕ) : Bool :=
  screen 14641 M55 999999999999999999999999 (244140625*2^j) ((fun j : ℕ => (458*7321^j)%14641) j) row_55_5_11Factors
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_5_11Block0 : PLift (∀ j < 1, row_55_5_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 0) (length := 1) (by intro j hj; omega) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_5_11Block1 : PLift (∀ j < 2, row_55_5_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 1) (length := 1) row_55_5_11Block0.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_5_11Block2 : PLift (∀ j < 3, row_55_5_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 2) (length := 1) row_55_5_11Block1.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_5_11Block3 : PLift (∀ j < 4, row_55_5_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 3) (length := 1) row_55_5_11Block2.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_5_11Block4 : PLift (∀ j < 5, row_55_5_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 4) (length := 1) row_55_5_11Block3.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_5_11Block5 : PLift (∀ j < 6, row_55_5_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 5) (length := 1) row_55_5_11Block4.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_5_11Block6 : PLift (∀ j < 7, row_55_5_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 6) (length := 1) row_55_5_11Block5.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_5_11Block7 : PLift (∀ j < 8, row_55_5_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 7) (length := 1) row_55_5_11Block6.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_5_11Block8 : PLift (∀ j < 9, row_55_5_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 8) (length := 1) row_55_5_11Block7.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_5_11Block9 : PLift (∀ j < 10, row_55_5_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 9) (length := 1) row_55_5_11Block8.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_5_11Block10 : PLift (∀ j < 11, row_55_5_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 10) (length := 1) row_55_5_11Block9.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_5_11Block11 : PLift (∀ j < 12, row_55_5_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 11) (length := 1) row_55_5_11Block10.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_5_11Block12 : PLift (∀ j < 13, row_55_5_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 12) (length := 1) row_55_5_11Block11.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_5_11Block13 : PLift (∀ j < 14, row_55_5_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 13) (length := 1) row_55_5_11Block12.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_5_11Block14 : PLift (∀ j < 16, row_55_5_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 14) (length := 2) row_55_5_11Block13.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_5_11Block16 : PLift (∀ j < 18, row_55_5_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 16) (length := 2) row_55_5_11Block14.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_5_11Block18 : PLift (∀ j < 21, row_55_5_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 18) (length := 3) row_55_5_11Block16.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_5_11Block21 : PLift (∀ j < 26, row_55_5_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 21) (length := 5) row_55_5_11Block18.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_5_11Block26 : PLift (∀ j < 38, row_55_5_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 26) (length := 12) row_55_5_11Block21.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_5_11Block38 : PLift (∀ j < 50, row_55_5_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 38) (length := 12) row_55_5_11Block26.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_55_5_11 : PLift (Valid 55 5 11) := by
  refine ⟨?_⟩
  apply transfer (a := 244140625) (b := 14641) (M := M55)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM55
  apply bySplit (t := 2) (e := 49) (K := 999999999999999999999999) row_55_5_11Factors (fun j : ℕ => (458*7321^j)%14641)
    (by decide) (fastPrimes (by decide)) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) row_55_5_11Block38.down

private def row_55_11_5Factors : List F := [(5,12,0), (3,25,162760417), (7,7,209263393), (13,3,225360577), (17,2,57444853), (23,1,148607337), (19,1,154194079)]
private def row_55_11_5 (j : ℕ) : Bool :=
  screen 244140625 M55 999999999999999999999999 (14641*2^j) ((fun j : ℕ => (236503414*122070313^j)%244140625) j) row_55_11_5Factors
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_11_5Block0 : PLift (∀ j < 7, row_55_11_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 0) (length := 7) (by intro j hj; omega) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_11_5Block7 : PLift (∀ j < 17, row_55_11_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 7) (length := 10) row_55_11_5Block0.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_11_5Block17 : PLift (∀ j < 29, row_55_11_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 17) (length := 12) row_55_11_5Block7.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_11_5Block29 : PLift (∀ j < 41, row_55_11_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 29) (length := 12) row_55_11_5Block17.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_55_11_5Block41 : PLift (∀ j < 50, row_55_11_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 41) (length := 9) row_55_11_5Block29.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_55_11_5 : PLift (Valid 55 11 5) := by
  refine ⟨?_⟩
  apply transfer (a := 14641) (b := 244140625) (M := M55)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM55
  apply bySplit (t := 2) (e := 49) (K := 999999999999999999999999) row_55_11_5Factors (fun j : ℕ => (236503414*122070313^j)%244140625)
    (by decide) (fastPrimes (by decide)) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) row_55_11_5Block41.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_110_5_11 : PLift (Valid 110 5 11) := by
  refine ⟨?_⟩
  apply transfer (a := 298023223876953125) (b := 2357947691) (M := M110)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM110
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_110_11_5 : PLift (Valid 110 11 5) := by
  refine ⟨?_⟩
  apply transfer (a := 2357947691) (b := 298023223876953125) (M := M110)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM110
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

private def row_65_5_13Factors : List F := [(13,4,0), (3,29,19041), (7,9,24481), (11,4,5193), (19,2,21045), (17,2,26881), (31,1,2764), (29,1,21667), (23,1,17385)]
private def row_65_5_13 (j : ℕ) : Bool :=
  screen 28561 M65 999999999999999999999999 (6103515625*2^j) ((fun j : ℕ => (10323*14281^j)%28561) j) row_65_5_13Factors
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_5_13Block0 : PLift (∀ j < 1, row_65_5_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 0) (length := 1) (by intro j hj; omega) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_5_13Block1 : PLift (∀ j < 2, row_65_5_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 1) (length := 1) row_65_5_13Block0.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_5_13Block2 : PLift (∀ j < 3, row_65_5_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 2) (length := 1) row_65_5_13Block1.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_5_13Block3 : PLift (∀ j < 4, row_65_5_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 3) (length := 1) row_65_5_13Block2.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_5_13Block4 : PLift (∀ j < 5, row_65_5_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 4) (length := 1) row_65_5_13Block3.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_5_13Block5 : PLift (∀ j < 6, row_65_5_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 5) (length := 1) row_65_5_13Block4.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_5_13Block6 : PLift (∀ j < 7, row_65_5_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 6) (length := 1) row_65_5_13Block5.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_5_13Block7 : PLift (∀ j < 8, row_65_5_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 7) (length := 1) row_65_5_13Block6.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_5_13Block8 : PLift (∀ j < 9, row_65_5_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 8) (length := 1) row_65_5_13Block7.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_5_13Block9 : PLift (∀ j < 10, row_65_5_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 9) (length := 1) row_65_5_13Block8.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_5_13Block10 : PLift (∀ j < 11, row_65_5_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 10) (length := 1) row_65_5_13Block9.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_5_13Block11 : PLift (∀ j < 12, row_65_5_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 11) (length := 1) row_65_5_13Block10.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_5_13Block12 : PLift (∀ j < 13, row_65_5_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 12) (length := 1) row_65_5_13Block11.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_5_13Block13 : PLift (∀ j < 14, row_65_5_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 13) (length := 1) row_65_5_13Block12.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_5_13Block14 : PLift (∀ j < 15, row_65_5_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 14) (length := 1) row_65_5_13Block13.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_5_13Block15 : PLift (∀ j < 16, row_65_5_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 15) (length := 1) row_65_5_13Block14.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_5_13Block16 : PLift (∀ j < 17, row_65_5_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 16) (length := 1) row_65_5_13Block15.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_5_13Block17 : PLift (∀ j < 19, row_65_5_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 17) (length := 2) row_65_5_13Block16.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_5_13Block19 : PLift (∀ j < 23, row_65_5_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 19) (length := 4) row_65_5_13Block17.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_5_13Block23 : PLift (∀ j < 35, row_65_5_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 23) (length := 12) row_65_5_13Block19.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_5_13Block35 : PLift (∀ j < 47, row_65_5_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 35) (length := 12) row_65_5_13Block23.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_5_13Block47 : PLift (∀ j < 59, row_65_5_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 47) (length := 12) row_65_5_13Block35.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_5_13Block59 : PLift (∀ j < 63, row_65_5_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 59) (length := 4) row_65_5_13Block47.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_65_5_13 : PLift (Valid 65 5 13) := by
  refine ⟨?_⟩
  apply transfer (a := 6103515625) (b := 28561) (M := M65)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM65
  apply bySplit (t := 2) (e := 62) (K := 999999999999999999999999) row_65_5_13Factors (fun j : ℕ => (10323*14281^j)%28561)
    (by decide) (fastPrimes (by decide)) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) row_65_5_13Block59.down

private def row_65_13_5Factors : List F := [(5,14,0), (3,29,4069010417), (7,9,4359654018), (11,4,3329190341), (19,2,642475329), (17,2,3231272978), (31,1,5119077621), (29,1,5893049569), (23,1,1857591712)]
private def row_65_13_5 (j : ℕ) : Bool :=
  screen 6103515625 M65 999999999999999999999999 (28561*2^j) ((fun j : ℕ => (3897479709*3051757813^j)%6103515625) j) row_65_13_5Factors
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_13_5Block0 : PLift (∀ j < 2, row_65_13_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 0) (length := 2) (by intro j hj; omega) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_13_5Block2 : PLift (∀ j < 4, row_65_13_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 2) (length := 2) row_65_13_5Block0.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_13_5Block4 : PLift (∀ j < 6, row_65_13_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 4) (length := 2) row_65_13_5Block2.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_13_5Block6 : PLift (∀ j < 9, row_65_13_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 6) (length := 3) row_65_13_5Block4.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_13_5Block9 : PLift (∀ j < 13, row_65_13_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 9) (length := 4) row_65_13_5Block6.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_13_5Block13 : PLift (∀ j < 19, row_65_13_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 13) (length := 6) row_65_13_5Block9.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_13_5Block19 : PLift (∀ j < 31, row_65_13_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 19) (length := 12) row_65_13_5Block13.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_13_5Block31 : PLift (∀ j < 43, row_65_13_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 31) (length := 12) row_65_13_5Block19.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_13_5Block43 : PLift (∀ j < 55, row_65_13_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 43) (length := 12) row_65_13_5Block31.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_65_13_5Block55 : PLift (∀ j < 63, row_65_13_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 55) (length := 8) row_65_13_5Block43.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_65_13_5 : PLift (Valid 65 13 5) := by
  refine ⟨?_⟩
  apply transfer (a := 28561) (b := 6103515625) (M := M65)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM65
  apply bySplit (t := 2) (e := 62) (K := 999999999999999999999999) row_65_13_5Factors (fun j : ℕ => (3897479709*3051757813^j)%6103515625)
    (by decide) (fastPrimes (by decide)) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) row_65_13_5Block55.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_130_5_13 : PLift (Valid 130 5 13) := by
  refine ⟨?_⟩
  apply transfer (a := 4656612873077392578125) (b := 10604499373) (M := M130)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM130
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_130_13_5 : PLift (Valid 130 13 5) := by
  refine ⟨?_⟩
  apply transfer (a := 10604499373) (b := 4656612873077392578125) (M := M130)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM130
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

private def row_85_5_17Factors : List F := [(17,4,0), (3,40,55681), (7,12,59658), (11,6,45557), (13,5,64247), (19,3,57146), (23,2,72627), (41,1,20371), (37,1,6772), (31,1,59273), (29,1,80641)]
private def row_85_5_17 (j : ℕ) : Bool :=
  screen 83521 M85 999999999999999999999999 (19073486328125*2^j) ((fun j : ℕ => (74270*41761^j)%83521) j) row_85_5_17Factors
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_85_5_17Block0 : PLift (∀ j < 1, row_85_5_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 0) (length := 1) (by intro j hj; omega) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_85_5_17Block1 : PLift (∀ j < 2, row_85_5_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 1) (length := 1) row_85_5_17Block0.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_85_5_17Block2 : PLift (∀ j < 3, row_85_5_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 2) (length := 1) row_85_5_17Block1.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_85_5_17Block3 : PLift (∀ j < 4, row_85_5_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 3) (length := 1) row_85_5_17Block2.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_85_5_17Block4 : PLift (∀ j < 5, row_85_5_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 4) (length := 1) row_85_5_17Block3.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_85_5_17Block5 : PLift (∀ j < 6, row_85_5_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 5) (length := 1) row_85_5_17Block4.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_85_5_17Block6 : PLift (∀ j < 8, row_85_5_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 6) (length := 2) row_85_5_17Block5.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_85_5_17Block8 : PLift (∀ j < 20, row_85_5_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 8) (length := 12) row_85_5_17Block6.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_85_5_17Block20 : PLift (∀ j < 32, row_85_5_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 20) (length := 12) row_85_5_17Block8.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_85_5_17Block32 : PLift (∀ j < 44, row_85_5_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 32) (length := 12) row_85_5_17Block20.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_85_5_17Block44 : PLift (∀ j < 56, row_85_5_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 44) (length := 12) row_85_5_17Block32.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_85_5_17Block56 : PLift (∀ j < 68, row_85_5_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 56) (length := 12) row_85_5_17Block44.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_85_5_17Block68 : PLift (∀ j < 80, row_85_5_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 68) (length := 12) row_85_5_17Block56.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_85_5_17Block80 : PLift (∀ j < 81, row_85_5_17 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 80) (length := 1) row_85_5_17Block68.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_85_5_17 : PLift (Valid 85 5 17) := by
  refine ⟨?_⟩
  apply transfer (a := 19073486328125) (b := 83521) (M := M85)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM85
  apply bySplit (t := 2) (e := 80) (K := 999999999999999999999999) row_85_5_17Factors (fun j : ℕ => (74270*41761^j)%83521)
    (by decide) (fastPrimes (by decide)) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) row_85_5_17Block80.down

private def row_85_17_5Factors : List F := [(5,19,0), (3,40,6357828776042), (7,12,10899135044643), (11,6,10403719815341), (13,5,11737530048077), (19,3,15058015522204), (23,2,10780666185462), (41,1,16747451410061), (37,1,7732494457348), (31,1,3691642515121), (29,1,16442660627694)]
private def row_85_17_5 (j : ℕ) : Bool :=
  screen 19073486328125 M85 999999999999999999999999 (83521*2^j) ((fun j : ℕ => (2112628225494*9536743164063^j)%19073486328125) j) row_85_17_5Factors
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_85_17_5Block0 : PLift (∀ j < 2, row_85_17_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 0) (length := 2) (by intro j hj; omega) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_85_17_5Block2 : PLift (∀ j < 4, row_85_17_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 2) (length := 2) row_85_17_5Block0.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_85_17_5Block4 : PLift (∀ j < 8, row_85_17_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 4) (length := 4) row_85_17_5Block2.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_85_17_5Block8 : PLift (∀ j < 20, row_85_17_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 8) (length := 12) row_85_17_5Block4.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_85_17_5Block20 : PLift (∀ j < 32, row_85_17_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 20) (length := 12) row_85_17_5Block8.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_85_17_5Block32 : PLift (∀ j < 44, row_85_17_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 32) (length := 12) row_85_17_5Block20.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_85_17_5Block44 : PLift (∀ j < 56, row_85_17_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 44) (length := 12) row_85_17_5Block32.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_85_17_5Block56 : PLift (∀ j < 68, row_85_17_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 56) (length := 12) row_85_17_5Block44.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_85_17_5Block68 : PLift (∀ j < 80, row_85_17_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 68) (length := 12) row_85_17_5Block56.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_85_17_5Block80 : PLift (∀ j < 81, row_85_17_5 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 80) (length := 1) row_85_17_5Block68.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_85_17_5 : PLift (Valid 85 17 5) := by
  refine ⟨?_⟩
  apply transfer (a := 83521) (b := 19073486328125) (M := M85)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM85
  apply bySplit (t := 2) (e := 80) (K := 999999999999999999999999) row_85_17_5Factors (fun j : ℕ => (2112628225494*9536743164063^j)%19073486328125)
    (by decide) (fastPrimes (by decide)) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) row_85_17_5Block80.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_95_5_19 : PLift (Valid 95 5 19) := by
  refine ⟨?_⟩
  apply transfer (a := 476837158203125) (b := 130321) (M := M95)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM95
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_95_19_5 : PLift (Valid 95 19 5) := by
  refine ⟨?_⟩
  apply transfer (a := 130321) (b := 476837158203125) (M := M95)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM95
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_115_5_23 : PLift (Valid 115 5 23) := by
  refine ⟨?_⟩
  apply transfer (a := 1490116119384765625) (b := 279841) (M := M115)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM115
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_115_23_5 : PLift (Valid 115 23 5) := by
  refine ⟨?_⟩
  apply transfer (a := 279841) (b := 1490116119384765625) (M := M115)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM115
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_145_5_29 : PLift (Valid 145 5 29) := by
  refine ⟨?_⟩
  apply transfer (a := 582076609134674072265625) (b := 707281) (M := M145)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM145
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_145_29_5 : PLift (Valid 145 29 5) := by
  refine ⟨?_⟩
  apply transfer (a := 707281) (b := 582076609134674072265625) (M := M145)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM145
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

private def row_77_7_11Factors : List F := [(11,6,0), (3,34,1181041), (5,17,1417249), (13,4,136274), (19,3,1678321), (17,3,208419), (23,2,385122), (37,1,1723681), (31,1,1314384), (29,1,977413)]
private def row_77_7_11 (j : ℕ) : Bool :=
  screen 1771561 M77 999999999999999999999999 (1977326743*2^j) ((fun j : ℕ => (1386421*885781^j)%1771561) j) row_77_7_11Factors
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_7_11Block0 : PLift (∀ j < 1, row_77_7_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 0) (length := 1) (by intro j hj; omega) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_7_11Block1 : PLift (∀ j < 2, row_77_7_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 1) (length := 1) row_77_7_11Block0.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_7_11Block2 : PLift (∀ j < 3, row_77_7_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 2) (length := 1) row_77_7_11Block1.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_7_11Block3 : PLift (∀ j < 4, row_77_7_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 3) (length := 1) row_77_7_11Block2.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_7_11Block4 : PLift (∀ j < 5, row_77_7_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 4) (length := 1) row_77_7_11Block3.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_7_11Block5 : PLift (∀ j < 6, row_77_7_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 5) (length := 1) row_77_7_11Block4.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_7_11Block6 : PLift (∀ j < 7, row_77_7_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 6) (length := 1) row_77_7_11Block5.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_7_11Block7 : PLift (∀ j < 8, row_77_7_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 7) (length := 1) row_77_7_11Block6.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_7_11Block8 : PLift (∀ j < 9, row_77_7_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 8) (length := 1) row_77_7_11Block7.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_7_11Block9 : PLift (∀ j < 10, row_77_7_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 9) (length := 1) row_77_7_11Block8.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_7_11Block10 : PLift (∀ j < 11, row_77_7_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 10) (length := 1) row_77_7_11Block9.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_7_11Block11 : PLift (∀ j < 12, row_77_7_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 11) (length := 1) row_77_7_11Block10.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_7_11Block12 : PLift (∀ j < 13, row_77_7_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 12) (length := 1) row_77_7_11Block11.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_7_11Block13 : PLift (∀ j < 14, row_77_7_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 13) (length := 1) row_77_7_11Block12.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_7_11Block14 : PLift (∀ j < 16, row_77_7_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 14) (length := 2) row_77_7_11Block13.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_7_11Block16 : PLift (∀ j < 21, row_77_7_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 16) (length := 5) row_77_7_11Block14.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_7_11Block21 : PLift (∀ j < 33, row_77_7_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 21) (length := 12) row_77_7_11Block16.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_7_11Block33 : PLift (∀ j < 45, row_77_7_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 33) (length := 12) row_77_7_11Block21.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_7_11Block45 : PLift (∀ j < 57, row_77_7_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 45) (length := 12) row_77_7_11Block33.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_7_11Block57 : PLift (∀ j < 69, row_77_7_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 57) (length := 12) row_77_7_11Block45.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_7_11Block69 : PLift (∀ j < 73, row_77_7_11 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 69) (length := 4) row_77_7_11Block57.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_77_7_11 : PLift (Valid 77 7 11) := by
  refine ⟨?_⟩
  apply transfer (a := 1977326743) (b := 1771561) (M := M77)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM77
  apply bySplit (t := 2) (e := 72) (K := 999999999999999999999999) row_77_7_11Factors (fun j : ℕ => (1386421*885781^j)%1771561)
    (by decide) (fastPrimes (by decide)) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) row_77_7_11Block69.down

private def row_77_11_7Factors : List F := [(7,11,0), (3,34,1318217829), (5,17,1186396046), (13,4,912612343), (19,3,1248837943), (17,3,697880027), (23,2,85970728), (37,1,160323790), (31,1,1084340472), (29,1,340918404)]
private def row_77_11_7 (j : ℕ) : Bool :=
  screen 1977326743 M77 999999999999999999999999 (1771561*2^j) ((fun j : ℕ => (429873779*988663372^j)%1977326743) j) row_77_11_7Factors
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_11_7Block0 : PLift (∀ j < 1, row_77_11_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 0) (length := 1) (by intro j hj; omega) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_11_7Block1 : PLift (∀ j < 2, row_77_11_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 1) (length := 1) row_77_11_7Block0.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_11_7Block2 : PLift (∀ j < 3, row_77_11_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 2) (length := 1) row_77_11_7Block1.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_11_7Block3 : PLift (∀ j < 4, row_77_11_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 3) (length := 1) row_77_11_7Block2.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_11_7Block4 : PLift (∀ j < 5, row_77_11_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 4) (length := 1) row_77_11_7Block3.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_11_7Block5 : PLift (∀ j < 6, row_77_11_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 5) (length := 1) row_77_11_7Block4.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_11_7Block6 : PLift (∀ j < 7, row_77_11_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 6) (length := 1) row_77_11_7Block5.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_11_7Block7 : PLift (∀ j < 8, row_77_11_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 7) (length := 1) row_77_11_7Block6.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_11_7Block8 : PLift (∀ j < 9, row_77_11_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 8) (length := 1) row_77_11_7Block7.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_11_7Block9 : PLift (∀ j < 10, row_77_11_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 9) (length := 1) row_77_11_7Block8.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_11_7Block10 : PLift (∀ j < 11, row_77_11_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 10) (length := 1) row_77_11_7Block9.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_11_7Block11 : PLift (∀ j < 12, row_77_11_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 11) (length := 1) row_77_11_7Block10.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_11_7Block12 : PLift (∀ j < 14, row_77_11_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 12) (length := 2) row_77_11_7Block11.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_11_7Block14 : PLift (∀ j < 17, row_77_11_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 14) (length := 3) row_77_11_7Block12.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_11_7Block17 : PLift (∀ j < 29, row_77_11_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 17) (length := 12) row_77_11_7Block14.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_11_7Block29 : PLift (∀ j < 41, row_77_11_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 29) (length := 12) row_77_11_7Block17.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_11_7Block41 : PLift (∀ j < 53, row_77_11_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 41) (length := 12) row_77_11_7Block29.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_11_7Block53 : PLift (∀ j < 65, row_77_11_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 53) (length := 12) row_77_11_7Block41.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_77_11_7Block65 : PLift (∀ j < 73, row_77_11_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 65) (length := 8) row_77_11_7Block53.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_77_11_7 : PLift (Valid 77 11 7) := by
  refine ⟨?_⟩
  apply transfer (a := 1771561) (b := 1977326743) (M := M77)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM77
  apply bySplit (t := 2) (e := 72) (K := 999999999999999999999999) row_77_11_7Factors (fun j : ℕ => (429873779*988663372^j)%1977326743)
    (by decide) (fastPrimes (by decide)) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) row_77_11_7Block65.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_154_7_11 : PLift (Valid 154 7 11) := by
  refine ⟨?_⟩
  apply transfer (a := 191581231380566414401) (b := 379749833583241) (M := M154)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM154
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_154_11_7 : PLift (Valid 154 11 7) := by
  refine ⟨?_⟩
  apply transfer (a := 379749833583241) (b := 191581231380566414401) (M := M154)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM154
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

private def row_91_7_13Factors : List F := [(13,6,0), (3,43,3217873), (5,20,965362), (11,7,2632805), (17,4,283930), (19,3,3048511), (29,2,2163742), (23,2,3987364), (43,1,898011), (41,1,2354541), (37,1,1304543), (31,1,4515402)]
private def row_91_7_13 (j : ℕ) : Bool :=
  screen 4826809 M91 999999999999999999999999 (96889010407*2^j) ((fun j : ℕ => (1031327*2413405^j)%4826809) j) row_91_7_13Factors
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_7_13Block0 : PLift (∀ j < 1, row_91_7_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 0) (length := 1) (by intro j hj; omega) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_7_13Block1 : PLift (∀ j < 2, row_91_7_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 1) (length := 1) row_91_7_13Block0.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_7_13Block2 : PLift (∀ j < 3, row_91_7_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 2) (length := 1) row_91_7_13Block1.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_7_13Block3 : PLift (∀ j < 4, row_91_7_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 3) (length := 1) row_91_7_13Block2.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_7_13Block4 : PLift (∀ j < 5, row_91_7_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 4) (length := 1) row_91_7_13Block3.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_7_13Block5 : PLift (∀ j < 6, row_91_7_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 5) (length := 1) row_91_7_13Block4.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_7_13Block6 : PLift (∀ j < 7, row_91_7_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 6) (length := 1) row_91_7_13Block5.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_7_13Block7 : PLift (∀ j < 8, row_91_7_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 7) (length := 1) row_91_7_13Block6.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_7_13Block8 : PLift (∀ j < 10, row_91_7_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 8) (length := 2) row_91_7_13Block7.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_7_13Block10 : PLift (∀ j < 22, row_91_7_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 10) (length := 12) row_91_7_13Block8.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_7_13Block22 : PLift (∀ j < 34, row_91_7_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 22) (length := 12) row_91_7_13Block10.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_7_13Block34 : PLift (∀ j < 46, row_91_7_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 34) (length := 12) row_91_7_13Block22.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_7_13Block46 : PLift (∀ j < 58, row_91_7_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 46) (length := 12) row_91_7_13Block34.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_7_13Block58 : PLift (∀ j < 70, row_91_7_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 58) (length := 12) row_91_7_13Block46.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_7_13Block70 : PLift (∀ j < 82, row_91_7_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 70) (length := 12) row_91_7_13Block58.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_7_13Block82 : PLift (∀ j < 86, row_91_7_13 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 82) (length := 4) row_91_7_13Block70.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_91_7_13 : PLift (Valid 91 7 13) := by
  refine ⟨?_⟩
  apply transfer (a := 96889010407) (b := 4826809) (M := M91)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM91
  apply bySplit (t := 2) (e := 85) (K := 999999999999999999999999) row_91_7_13Factors (fun j : ℕ => (1031327*2413405^j)%4826809)
    (by decide) (fastPrimes (by decide)) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) row_91_7_13Block82.down

private def row_91_13_7Factors : List F := [(7,13,0), (3,43,64592673605), (5,20,38755604163), (11,7,44040459276), (17,4,79790949747), (19,3,40795372803), (29,2,73502007895), (23,2,33700525359), (43,1,13519396801), (41,1,40173492120), (37,1,73321413281), (31,1,40630875332)]
private def row_91_13_7 (j : ℕ) : Bool :=
  screen 96889010407 M91 999999999999999999999999 (4826809*2^j) ((fun j : ℕ => (76187082397*48444505204^j)%96889010407) j) row_91_13_7Factors
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_13_7Block0 : PLift (∀ j < 1, row_91_13_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 0) (length := 1) (by intro j hj; omega) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_13_7Block1 : PLift (∀ j < 2, row_91_13_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 1) (length := 1) row_91_13_7Block0.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_13_7Block2 : PLift (∀ j < 3, row_91_13_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 2) (length := 1) row_91_13_7Block1.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_13_7Block3 : PLift (∀ j < 4, row_91_13_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 3) (length := 1) row_91_13_7Block2.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_13_7Block4 : PLift (∀ j < 5, row_91_13_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 4) (length := 1) row_91_13_7Block3.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_13_7Block5 : PLift (∀ j < 6, row_91_13_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 5) (length := 1) row_91_13_7Block4.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_13_7Block6 : PLift (∀ j < 7, row_91_13_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 6) (length := 1) row_91_13_7Block5.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_13_7Block7 : PLift (∀ j < 9, row_91_13_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 7) (length := 2) row_91_13_7Block6.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_13_7Block9 : PLift (∀ j < 13, row_91_13_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 9) (length := 4) row_91_13_7Block7.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_13_7Block13 : PLift (∀ j < 25, row_91_13_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 13) (length := 12) row_91_13_7Block9.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_13_7Block25 : PLift (∀ j < 37, row_91_13_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 25) (length := 12) row_91_13_7Block13.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_13_7Block37 : PLift (∀ j < 49, row_91_13_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 37) (length := 12) row_91_13_7Block25.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_13_7Block49 : PLift (∀ j < 61, row_91_13_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 49) (length := 12) row_91_13_7Block37.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_13_7Block61 : PLift (∀ j < 73, row_91_13_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 61) (length := 12) row_91_13_7Block49.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_13_7Block73 : PLift (∀ j < 85, row_91_13_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 73) (length := 12) row_91_13_7Block61.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def row_91_13_7Block85 : PLift (∀ j < 86, row_91_13_7 j = true) := by
  refine ⟨?_⟩
  exact extendBlock (first := 85) (length := 1) row_91_13_7Block73.down (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_91_13_7 : PLift (Valid 91 13 7) := by
  refine ⟨?_⟩
  apply transfer (a := 4826809) (b := 96889010407) (M := M91)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM91
  apply bySplit (t := 2) (e := 85) (K := 999999999999999999999999) row_91_13_7Factors (fun j : ℕ => (76187082397*48444505204^j)%96889010407)
    (by decide) (fastPrimes (by decide)) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) row_91_13_7Block85.down

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_182_7_13 : PLift (Valid 182 7 13) := by
  refine ⟨?_⟩
  apply transfer (a := 459986536544739960976801) (b := 3937376385699289) (M := M182)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM182
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_182_13_7 : PLift (Valid 182 13 7) := by
  refine ⟨?_⟩
  apply transfer (a := 3937376385699289) (b := 459986536544739960976801) (M := M182)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM182
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_119_7_17 : PLift (Valid 119 7 17) := by
  refine ⟨?_⟩
  apply transfer (a := 1628413597910449) (b := 24137569) (M := M119)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM119
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_119_17_7 : PLift (Valid 119 17 7) := by
  refine ⟨?_⟩
  apply transfer (a := 24137569) (b := 1628413597910449) (M := M119)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM119
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_133_7_19 : PLift (Valid 133 7 19) := by
  refine ⟨?_⟩
  apply transfer (a := 79792266297612001) (b := 47045881) (M := M133)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM133
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_133_19_7 : PLift (Valid 133 19 7) := by
  refine ⟨?_⟩
  apply transfer (a := 47045881) (b := 79792266297612001) (M := M133)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM133
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_161_7_23 : PLift (Valid 161 7 23) := by
  refine ⟨?_⟩
  apply transfer (a := 1341068619663964900807) (b := 148035889) (M := M161)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM161
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_161_23_7 : PLift (Valid 161 23 7) := by
  refine ⟨?_⟩
  apply transfer (a := 148035889) (b := 1341068619663964900807) (M := M161)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM161
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_143_11_13 : PLift (Valid 143 11 13) := by
  refine ⟨?_⟩
  apply transfer (a := 34522712143931) (b := 137858491849) (M := M143)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM143
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_143_13_11 : PLift (Valid 143 13 11) := by
  refine ⟨?_⟩
  apply transfer (a := 137858491849) (b := 34522712143931) (M := M143)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM143
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_187_11_17 : PLift (Valid 187 11 17) := by
  refine ⟨?_⟩
  apply transfer (a := 505447028499293771) (b := 2015993900449) (M := M187)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM187
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_187_17_11 : PLift (Valid 187 17 11) := by
  refine ⟨?_⟩
  apply transfer (a := 2015993900449) (b := 505447028499293771) (M := M187)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM187
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_209_11_19 : PLift (Valid 209 11 19) := by
  refine ⟨?_⟩
  apply transfer (a := 61159090448414546291) (b := 6131066257801) (M := M209)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM209
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_209_19_11 : PLift (Valid 209 19 11) := by
  refine ⟨?_⟩
  apply transfer (a := 6131066257801) (b := 61159090448414546291) (M := M209)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM209
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_221_13_17 : PLift (Valid 221 13 17) := by
  refine ⟨?_⟩
  apply transfer (a := 8650415919381337933) (b := 582622237229761) (M := M221)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM221
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_221_17_13 : PLift (Valid 221 17 13) := by
  refine ⟨?_⟩
  apply transfer (a := 582622237229761) (b := 8650415919381337933) (M := M221)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM221
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_247_13_19 : PLift (Valid 247 13 19) := by
  refine ⟨?_⟩
  apply transfer (a := 1461920290375446110677) (b := 2213314919066161) (M := M247)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM247
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_247_19_13 : PLift (Valid 247 19 13) := by
  refine ⟨?_⟩
  apply transfer (a := 2213314919066161) (b := 1461920290375446110677) (M := M247)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM247
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_323_17_19 : PLift (Valid 323 17 19) := by
  refine ⟨?_⟩
  apply transfer (a := 239072435685151324847153) (b := 288441413567621167681) (M := M323)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM323
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private def case_323_19_17 : PLift (Valid 323 19 17) := by
  refine ⟨?_⟩
  apply transfer (a := 288441413567621167681) (b := 239072435685151324847153) (M := M323)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueM323
  exact byProgression (by decide) (by decide) (by decide) (by decide +kernel)

end NonprimeCheck


namespace NonprimeCheck
open OMA.A349093ThresholdSieve

private def Both : List (ℕ × ℕ × ℕ) → Prop
  | [] => True
  | (m,p,q) :: ts => (Valid m p q ∧ Valid m q p) ∧ Both ts

private theorem getBoth {ts : List (ℕ × ℕ × ℕ)} (v : Both ts)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ ts) :
    Valid t.1 t.2.1 t.2.2 ∧ Valid t.1 t.2.2 t.2.1 := by
  induction ts with
  | nil => simp at ht
  | cons a ts ih =>
    obtain ⟨m,p,q⟩ := a
    rcases List.mem_cons.mp ht with rfl | h
    · exact v.1
    · exact ih v.2 h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem allCases : Both candidates := by
  have ordering : candidates = [
    (6,2,3), (12,2,3), (18,2,3), (24,2,3), (30,2,3), (36,2,3),
    (42,2,3), (48,2,3), (54,2,3), (60,2,3), (66,2,3), (72,2,3),
    (78,2,3), (84,2,3), (10,2,5), (20,2,5), (30,2,5), (40,2,5),
    (50,2,5), (60,2,5), (70,2,5), (80,2,5), (14,2,7), (28,2,7),
    (42,2,7), (56,2,7), (70,2,7), (84,2,7), (22,2,11), (44,2,11),
    (66,2,11), (26,2,13), (52,2,13), (78,2,13), (34,2,17), (68,2,17),
    (38,2,19), (76,2,19), (46,2,23), (58,2,29), (62,2,31), (74,2,37),
    (82,2,41), (15,3,5), (30,3,5), (45,3,5), (60,3,5), (75,3,5),
    (90,3,5), (105,3,5), (21,3,7), (42,3,7), (63,3,7), (84,3,7),
    (105,3,7), (33,3,11), (66,3,11), (99,3,11), (39,3,13), (78,3,13),
    (51,3,17), (102,3,17), (57,3,19), (69,3,23), (87,3,29), (93,3,31),
    (35,5,7), (70,5,7), (105,5,7), (140,5,7), (55,5,11), (110,5,11),
    (65,5,13), (130,5,13), (85,5,17), (95,5,19), (115,5,23), (145,5,29),
    (77,7,11), (154,7,11), (91,7,13), (182,7,13), (119,7,17), (133,7,19),
    (161,7,23), (143,11,13), (187,11,17), (209,11,19), (221,13,17), (247,13,19),
    (323,17,19)] := by decide
  rw [ordering]
  refine ⟨⟨case_6_2_3.down, case_6_3_2.down⟩, ?_⟩
  refine ⟨⟨case_12_2_3.down, case_12_3_2.down⟩, ?_⟩
  refine ⟨⟨case_18_2_3.down, case_18_3_2.down⟩, ?_⟩
  refine ⟨⟨case_24_2_3.down, case_24_3_2.down⟩, ?_⟩
  refine ⟨⟨case_30_2_3.down, case_30_3_2.down⟩, ?_⟩
  refine ⟨⟨case_36_2_3.down, case_36_3_2.down⟩, ?_⟩
  refine ⟨⟨case_42_2_3.down, case_42_3_2.down⟩, ?_⟩
  refine ⟨⟨case_48_2_3.down, case_48_3_2.down⟩, ?_⟩
  refine ⟨⟨case_54_2_3.down, case_54_3_2.down⟩, ?_⟩
  refine ⟨⟨case_60_2_3.down, case_60_3_2.down⟩, ?_⟩
  refine ⟨⟨case_66_2_3.down, case_66_3_2.down⟩, ?_⟩
  refine ⟨⟨case_72_2_3.down, case_72_3_2.down⟩, ?_⟩
  refine ⟨⟨case_78_2_3.down, case_78_3_2.down⟩, ?_⟩
  refine ⟨⟨case_84_2_3.down, case_84_3_2.down⟩, ?_⟩
  refine ⟨⟨case_10_2_5.down, case_10_5_2.down⟩, ?_⟩
  refine ⟨⟨case_20_2_5.down, case_20_5_2.down⟩, ?_⟩
  refine ⟨⟨case_30_2_5.down, case_30_5_2.down⟩, ?_⟩
  refine ⟨⟨case_40_2_5.down, case_40_5_2.down⟩, ?_⟩
  refine ⟨⟨case_50_2_5.down, case_50_5_2.down⟩, ?_⟩
  refine ⟨⟨case_60_2_5.down, case_60_5_2.down⟩, ?_⟩
  refine ⟨⟨case_70_2_5.down, case_70_5_2.down⟩, ?_⟩
  refine ⟨⟨case_80_2_5.down, case_80_5_2.down⟩, ?_⟩
  refine ⟨⟨case_14_2_7.down, case_14_7_2.down⟩, ?_⟩
  refine ⟨⟨case_28_2_7.down, case_28_7_2.down⟩, ?_⟩
  refine ⟨⟨case_42_2_7.down, case_42_7_2.down⟩, ?_⟩
  refine ⟨⟨case_56_2_7.down, case_56_7_2.down⟩, ?_⟩
  refine ⟨⟨case_70_2_7.down, case_70_7_2.down⟩, ?_⟩
  refine ⟨⟨case_84_2_7.down, case_84_7_2.down⟩, ?_⟩
  refine ⟨⟨case_22_2_11.down, case_22_11_2.down⟩, ?_⟩
  refine ⟨⟨case_44_2_11.down, case_44_11_2.down⟩, ?_⟩
  refine ⟨⟨case_66_2_11.down, case_66_11_2.down⟩, ?_⟩
  refine ⟨⟨case_26_2_13.down, case_26_13_2.down⟩, ?_⟩
  refine ⟨⟨case_52_2_13.down, case_52_13_2.down⟩, ?_⟩
  refine ⟨⟨case_78_2_13.down, case_78_13_2.down⟩, ?_⟩
  refine ⟨⟨case_34_2_17.down, case_34_17_2.down⟩, ?_⟩
  refine ⟨⟨case_68_2_17.down, case_68_17_2.down⟩, ?_⟩
  refine ⟨⟨case_38_2_19.down, case_38_19_2.down⟩, ?_⟩
  refine ⟨⟨case_76_2_19.down, case_76_19_2.down⟩, ?_⟩
  refine ⟨⟨case_46_2_23.down, case_46_23_2.down⟩, ?_⟩
  refine ⟨⟨case_58_2_29.down, case_58_29_2.down⟩, ?_⟩
  refine ⟨⟨case_62_2_31.down, case_62_31_2.down⟩, ?_⟩
  refine ⟨⟨case_74_2_37.down, case_74_37_2.down⟩, ?_⟩
  refine ⟨⟨case_82_2_41.down, case_82_41_2.down⟩, ?_⟩
  refine ⟨⟨case_15_3_5.down, case_15_5_3.down⟩, ?_⟩
  refine ⟨⟨case_30_3_5.down, case_30_5_3.down⟩, ?_⟩
  refine ⟨⟨case_45_3_5.down, case_45_5_3.down⟩, ?_⟩
  refine ⟨⟨case_60_3_5.down, case_60_5_3.down⟩, ?_⟩
  refine ⟨⟨case_75_3_5.down, case_75_5_3.down⟩, ?_⟩
  refine ⟨⟨case_90_3_5.down, case_90_5_3.down⟩, ?_⟩
  refine ⟨⟨case_105_3_5.down, case_105_5_3.down⟩, ?_⟩
  refine ⟨⟨case_21_3_7.down, case_21_7_3.down⟩, ?_⟩
  refine ⟨⟨case_42_3_7.down, case_42_7_3.down⟩, ?_⟩
  refine ⟨⟨case_63_3_7.down, case_63_7_3.down⟩, ?_⟩
  refine ⟨⟨case_84_3_7.down, case_84_7_3.down⟩, ?_⟩
  refine ⟨⟨case_105_3_7.down, case_105_7_3.down⟩, ?_⟩
  refine ⟨⟨case_33_3_11.down, case_33_11_3.down⟩, ?_⟩
  refine ⟨⟨case_66_3_11.down, case_66_11_3.down⟩, ?_⟩
  refine ⟨⟨case_99_3_11.down, case_99_11_3.down⟩, ?_⟩
  refine ⟨⟨case_39_3_13.down, case_39_13_3.down⟩, ?_⟩
  refine ⟨⟨case_78_3_13.down, case_78_13_3.down⟩, ?_⟩
  refine ⟨⟨case_51_3_17.down, case_51_17_3.down⟩, ?_⟩
  refine ⟨⟨case_102_3_17.down, case_102_17_3.down⟩, ?_⟩
  refine ⟨⟨case_57_3_19.down, case_57_19_3.down⟩, ?_⟩
  refine ⟨⟨case_69_3_23.down, case_69_23_3.down⟩, ?_⟩
  refine ⟨⟨case_87_3_29.down, case_87_29_3.down⟩, ?_⟩
  refine ⟨⟨case_93_3_31.down, case_93_31_3.down⟩, ?_⟩
  refine ⟨⟨case_35_5_7.down, case_35_7_5.down⟩, ?_⟩
  refine ⟨⟨case_70_5_7.down, case_70_7_5.down⟩, ?_⟩
  refine ⟨⟨case_105_5_7.down, case_105_7_5.down⟩, ?_⟩
  refine ⟨⟨case_140_5_7.down, case_140_7_5.down⟩, ?_⟩
  refine ⟨⟨case_55_5_11.down, case_55_11_5.down⟩, ?_⟩
  refine ⟨⟨case_110_5_11.down, case_110_11_5.down⟩, ?_⟩
  refine ⟨⟨case_65_5_13.down, case_65_13_5.down⟩, ?_⟩
  refine ⟨⟨case_130_5_13.down, case_130_13_5.down⟩, ?_⟩
  refine ⟨⟨case_85_5_17.down, case_85_17_5.down⟩, ?_⟩
  refine ⟨⟨case_95_5_19.down, case_95_19_5.down⟩, ?_⟩
  refine ⟨⟨case_115_5_23.down, case_115_23_5.down⟩, ?_⟩
  refine ⟨⟨case_145_5_29.down, case_145_29_5.down⟩, ?_⟩
  refine ⟨⟨case_77_7_11.down, case_77_11_7.down⟩, ?_⟩
  refine ⟨⟨case_154_7_11.down, case_154_11_7.down⟩, ?_⟩
  refine ⟨⟨case_91_7_13.down, case_91_13_7.down⟩, ?_⟩
  refine ⟨⟨case_182_7_13.down, case_182_13_7.down⟩, ?_⟩
  refine ⟨⟨case_119_7_17.down, case_119_17_7.down⟩, ?_⟩
  refine ⟨⟨case_133_7_19.down, case_133_19_7.down⟩, ?_⟩
  refine ⟨⟨case_161_7_23.down, case_161_23_7.down⟩, ?_⟩
  refine ⟨⟨case_143_11_13.down, case_143_13_11.down⟩, ?_⟩
  refine ⟨⟨case_187_11_17.down, case_187_17_11.down⟩, ?_⟩
  refine ⟨⟨case_209_11_19.down, case_209_19_11.down⟩, ?_⟩
  refine ⟨⟨case_221_13_17.down, case_221_17_13.down⟩, ?_⟩
  refine ⟨⟨case_247_13_19.down, case_247_19_13.down⟩, ?_⟩
  refine ⟨⟨case_323_17_19.down, case_323_19_17.down⟩, ?_⟩
  trivial

theorem completeBound : OMA.R_oeis_a349093_R1.H1 := by
  apply sufficient
  intro t ht n hn hs w
  obtain ⟨direct, reverse⟩ := getBoth allCases ht
  rcases w with ⟨a,b⟩ | ⟨a,b⟩
  · exact direct n hn hs a b
  · exact reverse n hn hs a b

end NonprimeCheck

theorem OMA.solution : OMA.R_oeis_a349093_R1.H1 := NonprimeCheck.completeBound
