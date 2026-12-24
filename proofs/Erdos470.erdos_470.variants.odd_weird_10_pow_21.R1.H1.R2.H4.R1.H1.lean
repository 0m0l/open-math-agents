import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1

/-
# The ten-prime case of the odd weird number search

Wenjie Fang proved the finite bound in arXiv:2207.12906. Here n is an odd
abundant multiple of three below 10^21 with ten distinct prime factors.
Every proper divisor is deficient. We prove n is pseudoperfect.

Write E = σ(n) - 2n. It is enough to remove distinct proper divisors
summing to E. For E ≥ 80 the proof uses the large-excess argument of
apullin (PR 139751) with certificates for this threshold and support size.
The ordered factor enumeration and subset sums build on PieLord757
(PR 132374). Both contributions are used under Apache-2.0.

At least two primes have exponent one, so E is 2 modulo 4.
The twenty possible excesses below 80 are 2, 6, ..., 78. Split n = b*m
at a prime-power boundary. Since σ(b) divides 2*b*m+E, two Euclidean
remainders can rule out a whole interval of m. Otherwise we check
residue classes, subset sums of divisors of b, and necessary conditions
for (m, σ(m)) modulo 9 and 16. If a prime q divides m exactly once,
then q+1 divides σ(m).
For one last prime, a linear equation or the bound at exponent two
suffices to discard most branches. All exclusions and all finite
certificates used by the final theorem are checked in Lean.

Original contribution by masmt555 (codex, gpt-6.2-astra).
Revision of PR 148245 prepared locally with Codex.
-/

section
/- Restrictions on the last prime power of a primitive abundant integer.
The divisor sum of the earlier factors determines the only possible prime
when its exponent is greater than one. -/

open ArithmeticFunction Finset

namespace OMA.WeirdEleven

private theorem geom_bound (s d q : ℕ) (h : s + d ≤ q * d) (a : ℕ) :
    s * (∑ i ∈ range (a + 1), q ^ i) + d ≤ (s + d) * q ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [geom_sum_succ (n := a+1), pow_succ' q a]
    calc
      s * (q * (∑ i ∈ range (a+1), q^i) + 1) + d =
          q * (s * (∑ i ∈ range (a+1), q^i)) + (s + d) := by ring
      _ ≤ q * (s * (∑ i ∈ range (a+1), q^i)) + q * d := Nat.add_le_add_left h _
      _ = q * (s * (∑ i ∈ range (a+1), q^i) + d) := by ring
      _ ≤ q * ((s+d) * q^a) := Nat.mul_le_mul_left q ih
      _ = (s+d) * (q * q^a) := by ring

private theorem sigma_eq (n : ℕ) : sigma 1 n = n.properDivisors.sum id + n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  rfl

private theorem sigma_prime_mul (b q : ℕ) (hp : q.Prime) (hc : b.Coprime q) :
    sigma 1 (b*q) = sigma 1 b * (q + 1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  have h := sigma_one_apply_prime_pow (i := 1) hp
  simpa [Finset.sum_range_succ, Nat.add_comm] using congrArg (sigma 1 b * ·) h

/-- If both b and b*q are deficient and b*q^a is abundant, q is determined
by b, independent of the exponent. For a primitive abundant number and a≥2
the two deficiency hypotheses hold automatically. -/
theorem last_prime_of_deficient_prefix {b q a : ℕ} (hp : q.Prime) (hc : b.Coprime q)
    (hb : b.Deficient) (hbq : (b*q).Deficient) (ha : (b*q^a).Abundant) :
    q = sigma 1 b / (2*b - sigma 1 b) + 1 := by
  let s := sigma 1 b
  let d := 2*b - s
  have hs : s < 2*b := by
    dsimp [s]
    rw [sigma_eq]
    change b.properDivisors.sum id < b at hb
    omega
  have hd : 0 < d := by dsimp [d]; omega
  have hsd : s+d = 2*b := by dsimp [d]; omega
  have hlow : s < q*d := by
    have h' := sigma_eq (b*q)
    rw [sigma_prime_mul b q hp hc] at h'
    change (b*q).properDivisors.sum id < b*q at hbq
    change s * (q+1) = _ at h'
    have lt : s*(q+1) < 2*(b*q) := by omega
    nlinarith only [lt, congrArg (· * q) hsd]
  have hhigh : q*d < s+d := by
    by_contra! h
    have bound := geom_bound s d q h a
    have eq := sigma_eq (b*q^a)
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right a),
      sigma_one_apply_prime_pow hp] at eq
    change s * _ = _ at eq
    change b*q^a < (b*q^a).properDivisors.sum id at ha
    rw [hsd] at bound
    nlinarith only [eq, ha, bound, hd]
  have lo : s/d < q := (Nat.div_lt_iff_lt_mul hd).2 hlow
  have qp := hp.pos
  have hi : q-1 ≤ s/d := (Nat.le_div_iff_mul_le hd).2 (by
    rw [Nat.sub_mul, one_mul]
    omega)
  change q = s/d + 1
  omega

/-- For the last prime to exponent one, the excess and q satisfy an exact
linear equation. Thus each exceptional excess gives at most one prime. -/
theorem simple_last_equation {b q E : ℕ} (hp : q.Prime) (hc : b.Coprime q)
    (hb : b.Deficient) (he : sigma 1 (b*q) = 2*(b*q) + E) :
    E + (2*b - sigma 1 b)*q = sigma 1 b := by
  have hb' := sigma_eq b
  change b.properDivisors.sum id < b at hb
  have h : sigma 1 b + (2*b - sigma 1 b) = 2*b := by omega
  rw [sigma_prime_mul b q hp hc] at he
  nlinarith only [he, congrArg (· * q) h]

end OMA.WeirdEleven
end

section
/- Factor and prime enumeration adapted from PieLord757, Left to Solve PR #132374 (Apache-2.0). -/

open ArithmeticFunction

namespace OMA.WeirdSeven

def factValue : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e) :: t => p^e * factValue t

def geom (p : ℕ) (e : ℕ) : ℕ := ∑ i ∈ Finset.range (e+1), p^i

def factSigma : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e) :: t => geom p e * factSigma t

def factValid : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,_) :: t => decide p.Prime && decide (p.Coprime (factValue t)) && factValid t

theorem sigmaFact (fs : List (ℕ × ℕ)) (h : factValid fs = true) :
    sigma 1 (factValue fs) = factSigma fs := by
  induction fs with
  | nil => simp [factValue, factSigma]
  | cons pe t ih =>
    obtain ⟨p,e⟩ := pe
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [factValue, factSigma, isMultiplicative_sigma.map_mul_of_coprime (h.1.2.pow_left e),
      sigma_one_apply_prime_pow h.1.1, geom, ih h.2]

end OMA.WeirdSeven

open ArithmeticFunction
namespace OMA.WeirdSeven

theorem primePowerMap_value (ps : List ℕ) (e : ℕ → ℕ) :
    factValue (ps.map fun p => (p, e p)) = (ps.map fun p => p ^ e p).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [factValue, ih]

theorem primePowerMap_coprime {p : ℕ} (hp : p.Prime) (e : ℕ → ℕ) (ps : List ℕ)
    (hprime : ∀ q ∈ ps, q.Prime) (hnot : p ∉ ps) :
    p.Coprime (factValue (ps.map fun q => (q, e q))) := by
  induction ps with
  | nil => simp [factValue]
  | cons q qs ih =>
    simp only [List.mem_cons, not_or] at hnot
    have hq := hprime q (by simp)
    apply Nat.coprime_mul_iff_right.mpr
    exact ⟨((Nat.coprime_primes hp hq).mpr hnot.1).pow_right _, ih
      (fun r hr => hprime r (List.mem_cons_of_mem _ hr)) hnot.2⟩

theorem primePowerMap_valid (ps : List ℕ) (e : ℕ → ℕ) (hd : ps.Nodup)
    (hprime : ∀ p ∈ ps, p.Prime) : factValid (ps.map fun p => (p, e p)) = true := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases List.nodup_cons.mp hd with ⟨hnot, hd⟩
    have hp := hprime p (by simp)
    have ht : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, factValid, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hp, primePowerMap_coprime hp e ps ht hnot⟩, ih hd ht⟩

theorem factors_of_primeFactorsList {n : ℕ} (hn : n ≠ 0) (ps : List ℕ) (hd : ps.Nodup)
    (hs : ps.toFinset = n.primeFactors) :
    let fs := ps.map fun p => (p, n.factorization p)
    factValue fs = n ∧ factValid fs = true ∧ ∀ pe ∈ fs, pe.1.Prime ∧ 0 < pe.2 := by
  dsimp only
  have hmem (p : ℕ) (hp : p ∈ ps) : p ∈ n.primeFactors :=
    hs ▸ List.mem_toFinset.mpr hp
  refine ⟨?_, primePowerMap_valid ps n.factorization hd
    (fun p hp => Nat.prime_of_mem_primeFactors (hmem p hp)), ?_⟩
  · rw [primePowerMap_value, ← List.prod_toFinset _ hd, hs]
    exact (Nat.prod_primeFactors_pow_factorization hn).symm
  · intro pe hpe
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpe
    have hprime := Nat.prime_of_mem_primeFactors (hmem p hp)
    exact ⟨hprime, hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors (hmem p hp))⟩

theorem factValue_append_factors (xs ys : List (ℕ × ℕ)) :
    factValue (xs ++ ys) = factValue xs * factValue ys := by
  induction xs with
  | nil => simp [factValue]
  | cons a xs ih => rcases a with ⟨p,e⟩; simp [factValue, ih, mul_assoc]

theorem factValid_append_split {xs ys : List (ℕ × ℕ)} (h : factValid (xs ++ ys) = true) :
    factValid xs = true ∧ factValid ys = true ∧ (factValue xs).Coprime (factValue ys) := by
  induction xs with
  | nil => simpa [factValid, factValue] using h
  | cons a xs ih =>
    obtain ⟨p,e⟩ := a
    simp only [List.cons_append, factValid, Bool.and_eq_true, decide_eq_true_eq,
      factValue_append_factors, Nat.coprime_mul_iff_right] at h
    obtain ⟨hx,hy,hxy⟩ := ih h.2
    exact ⟨by simpa only [factValid, Bool.and_eq_true, decide_eq_true_eq] using And.intro (And.intro h.1.1 h.1.2.1) hx, hy,
      Nat.coprime_mul_iff_left.mpr ⟨h.1.2.2.pow_left e, hxy⟩⟩

theorem factValue_pos_of_valid {xs : List (ℕ × ℕ)} (hv : factValid xs = true) :
    0 < factValue xs := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    obtain ⟨p,e⟩ := a
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact Nat.mul_pos (pow_pos hv.1.1.pos _) (ih hv.2)

theorem factValue_one_lt_of_nonempty {xs : List (ℕ × ℕ)} (hv : factValid xs = true)
    (hexp : ∀ pe ∈ xs, 0 < pe.2) (hne : xs ≠ []) : 1 < factValue xs := by
  obtain ⟨⟨p,e⟩,tail,rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hv
  have he := hexp (p,e) (by simp)
  have hpow : 1 < p ^ e := one_lt_pow₀ hv.1.1.one_lt (Nat.ne_of_gt he)
  exact hpow.trans_le (Nat.le_mul_of_pos_right _ (factValue_pos_of_valid hv.2))

theorem prefixSigmaLt {pre tail : List (ℕ × ℕ)} {n : ℕ}
    (hval : factValue (pre ++ tail) = n) (hv : factValid (pre ++ tail) = true)
    (hexp : ∀ pe ∈ tail, 0 < pe.2) (ht : tail ≠ [])
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient) :
    factSigma pre < 2 * factValue pre := by
  obtain ⟨hpre, htail, _⟩ := factValid_append_split hv
  have hp := factValue_pos_of_valid hpre
  have hgt := factValue_one_lt_of_nonempty htail hexp ht
  rw [factValue_append_factors] at hval
  have hlt : factValue pre < n := by
    rw [← hval]
    simpa using (Nat.mul_lt_mul_of_pos_left hgt hp)
  have hd := primitive _ (Nat.mem_properDivisors.mpr ⟨⟨_, hval.symm⟩, hlt⟩)
  rw [← sigmaFact pre hpre, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at hd
  omega

end OMA.WeirdSeven

namespace OMA.WeirdTwelve

/-- Products of the first m lower bounds and of their predecessors. -/
def minRest12 (sentinel : ℕ) : ℕ → List ℕ → ℕ × ℕ
  | 0, _ => (1, 1)
  | m+1, [] => (sentinel^(m+1), (sentinel-1)^(m+1))
  | m+1, p::ps =>
    let z := minRest12 sentinel m ps
    (p*z.1, (p-1)*z.2)

def cut12 (k s u v : ℕ) : Bool :=
  Nat.ble (10^21) (Nat.mul k u) || Nat.ble (Nat.mul s u) (Nat.mul (Nat.mul 2 k) v)

/-- Try successive exponents at p while the new proper prefix can still occur. -/
def powers12 (k s p u : ℕ) (step : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
    (fun _ more e z g =>
      let zz := Nat.mul z p
      let gg := Nat.add (Nat.mul g p) 1
      let x := Nat.mul k zz
      let y := Nat.mul s gg
      Nat.ble (10^21) (Nat.mul x u) || Nat.ble (Nat.mul 2 x) y ||
        (step (e+1) x y && more (e+1) zz gg))

theorem powers12_zero (k s p u : ℕ) (step : ℕ → ℕ → ℕ → Bool) (e z g : ℕ) :
    powers12 k s p u step 0 e z g = true := rfl

theorem powers12_succ (k s p u : ℕ) (step : ℕ → ℕ → ℕ → Bool) (fuel e z g : ℕ) :
    powers12 k s p u step (fuel+1) e z g =
      if 10^21 ≤ k*(z*p)*u ∨ 2*(k*(z*p)) ≤ s*(g*p+1) then true
      else step (e+1) (k*(z*p)) (s*(g*p+1)) &&
        powers12 k s p u step fuel (e+1) (z*p) (g*p+1) := by
  let stop := Nat.ble (10^21) (k*(z*p)*u) || Nat.ble (2*(k*(z*p))) (s*(g*p+1))
  have spec : stop = true ↔ 10^21 ≤ k*(z*p)*u ∨ 2*(k*(z*p)) ≤ s*(g*p+1) := by
    simp only [stop, Bool.or_eq_true, Nat.ble_eq]
  change (stop || (step (e+1) (k*(z*p)) (s*(g*p+1)) &&
    powers12 k s p u step fuel (e+1) (z*p) (g*p+1))) = _
  split
  · rw [spec.mpr ‹_›, Bool.true_or]
  · rw [Bool.eq_false_iff.mpr (mt spec.mp ‹_›), Bool.false_or]

/-- Enumerate possible next primes. An exhausted atlas still requires a cutoff. -/
def primes12 (sentinel r k s : ℕ)
    (step : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool) : List ℕ → Bool
  | [] =>
    let z := minRest12 sentinel (r+1) []
    cut12 k s z.1 z.2
  | p::ps =>
    let z := minRest12 sentinel r ps
    cut12 k s (p*z.1) ((p-1)*z.2) ||
      (powers12 k s p z.1 (fun e x y => step p e x y ps) 48 0 1 1 &&
       primes12 sentinel r k s step ps)

end OMA.WeirdTwelve

namespace OMA.WeirdSeven

theorem minProdLe {t : List (ℕ × ℕ)}
    (pr : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2) : (t.map Prod.fst).prod ≤ factValue t := by
  induction t with
  | nil => decide
  | cons a t ih =>
    obtain ⟨p,e⟩ := a
    obtain ⟨hp,he⟩ := pr (p,e) (.head _)
    change 2 ≤ p at hp
    change 1 ≤ e at he
    have h : p^1 ≤ p^e := Nat.pow_le_pow_right (by omega) he
    rw [pow_one] at h
    exact Nat.mul_le_mul h (ih fun a ha => pr a (.tail _ ha))

private theorem sigmaProdLeValueProd {t : List (ℕ × ℕ)}
    (pr : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2) :
    factSigma t * (t.map fun a => a.1 - 1).prod ≤ factValue t * (t.map Prod.fst).prod := by
  induction t with
  | nil => decide
  | cons a t ih =>
    obtain ⟨p,e⟩ := a
    have hp : 2 ≤ p := (pr _ (.head _)).1
    have hg : geom p e * (p - 1) ≤ p^e * p := by
      rw [geom, geom_sum_mul_of_one_le (show 1 ≤ p by omega), pow_succ]
      exact Nat.sub_le _ _
    have ht := ih fun a ha => pr a (.tail _ ha)
    simpa only [factSigma, factValue, List.map_cons, List.prod_cons, mul_comm, mul_left_comm,
      mul_assoc] using Nat.mul_le_mul hg ht

theorem upperForTrace {x y : ℕ} {t : List (ℕ × ℕ)}
    (pr : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2)
    (ab : 2 * (x * factValue t) < y * factSigma t) :
    2*x*(t.map fun a => a.1-1).prod < y*(t.map Prod.fst).prod := by
  have hpos : 0 < (t.map fun a => a.1 - 1).prod := by
    apply List.prod_pos
    intro n hn
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hn
    exact Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) (pr a ha).1)
  have h₁ := Nat.mul_lt_mul_of_pos_right ab hpos
  have h₂ := Nat.mul_le_mul_left y (sigmaProdLeValueProd pr)
  refine lt_of_mul_lt_mul_right (a := factValue t) ?_ (Nat.zero_le _)
  calc
    _ = (2 * (x * factValue t)) * (t.map fun a => a.1-1).prod := by ac_rfl
    _ < _ := h₁
    _ = y * (factSigma t * (t.map fun a => a.1-1).prod) := by ac_rfl
    _ ≤ _ := h₂
    _ = _ := by ac_rfl

end OMA.WeirdSeven

namespace OMA.WeirdTwelve
open OMA.WeirdSeven ArithmeticFunction

def sortedFactors (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map fun p => (p,n.factorization p)

structure Actual (n : ℕ) (fs : List (ℕ × ℕ)) : Prop where
  value : factValue fs = n
  valid : factValid fs = true
  sigma_eq : sigma 1 n = factSigma fs
  sorted : fs.Pairwise (fun a b => a.1 < b.1)
  factors : ∀ a ∈ fs, a.1.Prime ∧ Odd a.1 ∧ 0 < a.2
  card : fs.length = n.primeFactors.card
  abundant : n.Abundant
  primitive : ∀ d ∈ n.properDivisors, d.Deficient

theorem sortedFactors_actual {n : ℕ} (ho : Odd n) (ab : n.Abundant)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : Actual n (sortedFactors n) := by
  obtain ⟨val,valid,pos⟩ := factors_of_primeFactorsList ab.pos.ne' n.primeFactors.sort
    (Finset.sort_nodup ..) (by simp)
  refine ⟨val,valid,?_,?_,?_,by simp [sortedFactors],ab,prim⟩
  · exact (congrArg (sigma 1) val.symm).trans (sigmaFact _ valid)
  · simpa [sortedFactors, List.pairwise_map] using
      List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  · intro a ha
    obtain ⟨hp,he⟩ := pos a ha
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp ha
    exact ⟨hp, ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (by simpa using hp')), he⟩

theorem factSigma_append (xs ys : List (ℕ × ℕ)) :
    factSigma (xs++ys) = factSigma xs * factSigma ys := by
  induction xs with
  | nil => simp [factSigma]
  | cons a xs ih => obtain ⟨p,e⟩ := a; simp [factSigma,ih,Nat.mul_assoc]

theorem matchedFloors {ls : List ℕ} {t : List (ℕ × ℕ)}
    (match' : ls.Forall₂ (fun p a => p ≤ a.1) t) (hp : ∀ p∈ls, 2 ≤ p) :
    ls.prod ≤ (t.map Prod.fst).prod ∧
    (ls.map (·-1)).prod * (t.map Prod.fst).prod ≤
      ls.prod * (t.map (fun a => a.1-1)).prod := by
  induction match' with
  | nil => simp
  | @cons p a ls t h _ ih =>
    obtain ⟨lo,ratio⟩ := ih (fun q mq => hp q (.tail _ mq))
    have p2 := hp p (.head _)
    have step : (p-1)*a.1 ≤ p*(a.1-1) := by
      have q1 : a.1-1+1=a.1 := by omega
      have p1 : p-1+1=p := by omega
      nlinarith only [h, congrArg (· * a.1) p1, congrArg (p * ·) q1]
    refine ⟨Nat.mul_le_mul h lo, ?_⟩
    simpa only [List.map_cons,List.prod_cons,mul_assoc,mul_comm,mul_left_comm]
      using Nat.mul_le_mul step ratio

theorem Actual.prefixMatched {n cap : ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre++tail))
    (hc : n < cap) {floors : List ℕ}
    (mt : floors.Forall₂ (fun p a => p ≤ a.1) tail) (hp : ∀ p∈floors, 2 ≤ p) :
    factValue pre * floors.prod < cap ∧
    2 * factValue pre * (floors.map (·-1)).prod < factSigma pre * floors.prod := by
  obtain ⟨low,ratio⟩ := matchedFloors mt hp
  have pos : ∀ a∈tail, 2 ≤ a.1 ∧ 1 ≤ a.2 := by
    intro a ha
    have h := f.factors a (List.mem_append_right _ ha)
    exact ⟨h.1.two_le,h.2.2⟩
  have val := f.value
  rw [factValue_append_factors] at val
  have hs := f.sigma_eq
  rw [factSigma_append] at hs
  have ab : 2*(factValue pre * factValue tail) < factSigma pre * factSigma tail := by
    rw [val,←hs,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have a := f.abundant
    unfold Nat.Abundant at a
    omega
  refine ⟨(Nat.mul_le_mul_left _ (low.trans (minProdLe pos))).trans_lt (val.trans_lt hc), ?_⟩
  have cut := upperForTrace pos ab
  have poss : 0 < (floors.map (·-1)).prod := by
    apply List.prod_pos
    intro q hq
    obtain ⟨p,lp,rfl⟩ := List.mem_map.mp hq
    have h := hp p lp
    omega
  have h₁ := Nat.mul_lt_mul_of_pos_right cut poss
  have h₂ := Nat.mul_le_mul_left (factSigma pre) ratio
  apply lt_of_mul_lt_mul_right (a := (tail.map fun a => a.1-1).prod) _ (Nat.zero_le _)
  calc
    _ = (2*factValue pre*(tail.map fun a => a.1-1).prod) * (floors.map (·-1)).prod := by ac_rfl
    _ < _ := h₁
    _ = factSigma pre * ((floors.map (·-1)).prod * (tail.map Prod.fst).prod) := by ac_rfl
    _ ≤ _ := h₂
    _ = _ := by ac_rfl

theorem Actual.deficientPrefix {n : ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre++tail))
    (ht : tail ≠ []) : factSigma pre < 2 * factValue pre :=
  prefixSigmaLt f.value f.valid (fun a ha => (f.factors a (List.mem_append_right _ ha)).2.2) ht f.primitive

theorem Actual.partialDvd {n p e u : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (hu : u ≤ e) :
    factValue pre * p^u ∣ n := by
  refine ⟨p^(e-u)*factValue tail, ?_⟩
  have h := f.value.symm
  rw [factValue_append_factors,factValue] at h
  have he : p^e = p^u*p^(e-u) := by rw [←pow_add, Nat.add_sub_of_le hu]
  rw [h,he]
  ac_rfl

theorem Actual.deficientPartial {n p e u : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (hu : u < e) :
    sigma 1 (factValue pre*p^u) < 2*(factValue pre*p^u) := by
  obtain ⟨pv,tv,_⟩ := factValid_append_split f.valid
  have kp := factValue_pos_of_valid pv
  have pp := (f.factors (p,e) (List.mem_append_right _ (.head _))).1.one_lt
  have tv' := (factValid_append_split (xs := [(p,e)]) (ys:=tail) tv).2.1
  have tpos := factValue_pos_of_valid tv'
  have hl := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right pp hu) kp
  have hval := f.value
  rw [factValue_append_factors,factValue,←Nat.mul_assoc] at hval
  have hl' : factValue pre*p^u < n :=
    hl.trans_le ((Nat.le_mul_of_pos_right _ tpos).trans_eq hval)
  have pr := f.primitive _ (Nat.mem_properDivisors.mpr ⟨f.partialDvd hu.le,hl'⟩)
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at pr
  omega

theorem Actual.sigmaPartial {n p e u : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (hu : u ≤ e) :
    sigma 1 (factValue pre*p^u) = factSigma pre * geom p u := by
  obtain ⟨pv,_,cp⟩ := factValid_append_split f.valid
  have hp := (f.factors (p,e) (List.mem_append_right _ (.head _))).1
  have dvd : p^u ∣ factValue ((p,e)::tail) :=
    (pow_dvd_pow p hu).trans (dvd_mul_right _ _)
  rw [isMultiplicative_sigma.map_mul_of_coprime (cp.of_dvd_right dvd),
    sigmaFact pre pv,sigma_one_apply_prime_pow hp,geom]

theorem Actual.partialBounds {n cap p e u : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (hc : n < cap) (hu : u ≤ e)
    (proper : u < e ∨ tail ≠ []) :
    factValue pre*p^u < cap ∧ factSigma pre * geom p u < 2*(factValue pre*p^u) := by
  refine ⟨(Nat.le_of_dvd f.abundant.pos (f.partialDvd hu)).trans_lt hc, ?_⟩
  rcases lt_or_eq_of_le hu with h | rfl
  · rw [←f.sigmaPartial hu]
    exact f.deficientPartial h
  · have fpre : Actual n ((pre ++ [(p,u)])++tail) := by simpa using f
    have cut := fpre.deficientPrefix (by simpa using proper)
    simpa [factSigma_append,factValue_append_factors,factValue,factSigma] using cut

end OMA.WeirdTwelve

namespace OMA.WeirdSeven.PrimeAtlas

structure Atlas (lo sentinel : ℕ) (ps : List ℕ) : Prop where
  le_sentinel : lo ≤ sentinel
  complete : ∀ p : ℕ, p.Prime → lo ≤ p → p < sentinel → p ∈ ps
  sorted : ps.Pairwise (· < ·)
  bounds : ∀ p ∈ ps, lo ≤ p ∧ p < sentinel

theorem Atlas.tail {lo sentinel x : ℕ} {ps : List ℕ} (h : Atlas lo sentinel (x::ps)) :
    Atlas (x+1) sentinel ps := by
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

end OMA.WeirdSeven.PrimeAtlas

namespace OMA.WeirdTwelve
open OMA.WeirdSeven OMA.WeirdSeven.PrimeAtlas

private def floorList (v : ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | m+1, [] => List.replicate (m+1) v
  | m+1, p::ps => p::floorList v m ps

private theorem minRest_eq (v m : ℕ) (ps : List ℕ) :
    minRest12 v m ps = ((floorList v m ps).prod, ((floorList v m ps).map (·-1)).prod) := by
  induction m generalizing ps with
  | zero => simp [floorList,minRest12]
  | succ m ih =>
    cases ps with
    | nil => simp [floorList,minRest12]
    | cons p ps => simp [floorList,minRest12,ih]

private theorem floorList_nil (v m : ℕ) : floorList v m [] = List.replicate m v := by
  cases m  <;> rfl

private theorem paddedMatch {lo v : ℕ} {ps : List ℕ} {t : List (ℕ×ℕ)}
    (A : Atlas lo v ps) (hl : 2  ≤  lo) (st : t.Pairwise (fun a b => a.1  <  b.1))
    (pr : ∀ a∈t, a.1.Prime ∧ lo  ≤  a.1) :
    (floorList v t.length ps).Forall₂ (fun p a => p  ≤  a.1) t ∧
      ∀ p ∈ floorList v t.length ps, 2  ≤  p := by
  induction t generalizing lo ps with
  | nil => simp [floorList]
  | cons a t ih =>
    obtain ⟨ap,low⟩ := pr a (.head _)
    have h := A.head_le ap low
    have st' := List.pairwise_cons.mp st
    cases ps with
    | nil =>
      have h' := ih A hl st'.2 (fun b mb => pr b (.tail _ mb))
      rw [floorList_nil] at h' ⊢
      simp only [List.length_cons,List.replicate_succ]
      exact ⟨.cons h h'.1, fun p m => (List.mem_cons.mp m).elim
        (fun eq => eq ▸ hl.trans A.le_sentinel) (h'.2 p)⟩
    | cons q qs =>
      have qlo := (A.bounds q (.head _)).1
      change q  ≤  a.1 at h
      have h' := ih A.tail (by omega) st'.2 (fun b mb =>
        ⟨(pr b (.tail _ mb)).1, by have := st'.1 b mb; omega⟩)
      simp only [List.length_cons,floorList]
      exact ⟨.cons h h'.1, fun p m => (List.mem_cons.mp m).elim
        (fun eq => eq ▸ hl.trans qlo) (h'.2 p)⟩

theorem Actual.minRestBounds {n : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre++tail)) (cap : n < 10^21) {lo v : ℕ} {ps : List ℕ}
    (A : Atlas lo v ps) (low : 2 ≤ lo) (floors : ∀ a∈tail, lo  ≤  a.1) :
    let z := minRest12 v tail.length ps
    factValue pre*z.1  <  10^21 ∧ 2*factValue pre*z.2  <  factSigma pre*z.1 := by
  let st := (List.pairwise_append.mp f.sorted).2.1
  obtain ⟨mt,hp⟩ := paddedMatch A low st (fun a ha =>
    ⟨(f.factors a (List.mem_append_right _ ha)).1, floors a ha⟩)
  simpa only [minRest_eq] using f.prefixMatched cap mt hp

theorem Actual.minRest_le {n : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre++tail)) {lo v : ℕ} {ps : List ℕ}
    (A : Atlas lo v ps) (low : 2 ≤ lo) (floors : ∀ a∈tail, lo ≤ a.1) :
    (minRest12 v tail.length ps).1 ≤ factValue tail := by
  obtain ⟨mt,hp⟩ := paddedMatch A low (List.pairwise_append.mp f.sorted).2.1 (fun a ha =>
    ⟨(f.factors a (List.mem_append_right _ ha)).1, floors a ha⟩)
  rw [minRest_eq]
  apply (matchedFloors mt hp).1.trans
  apply minProdLe
  intro a ha
  have h := f.factors a (List.mem_append_right _ ha)
  exact ⟨h.1.two_le, h.2.2⟩

theorem Actual.cut12_false {n : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre++tail)) (cap : n < 10^21) {lo v : ℕ} {ps : List ℕ}
    (A : Atlas lo v ps) (low : 2 ≤ lo) (floors : ∀ a∈tail, lo  ≤  a.1) :
    cut12 (factValue pre) (factSigma pre) (minRest12 v tail.length ps).1
      (minRest12 v tail.length ps).2 = false := by
  obtain ⟨h₁,h₂⟩ := f.minRestBounds cap A low floors
  exact Bool.or_eq_false_iff.mpr
    ⟨Bool.eq_false_iff.mpr (mt Nat.le_of_ble_eq_true h₁.not_ge),
      Bool.eq_false_iff.mpr (mt Nat.le_of_ble_eq_true h₂.not_ge)⟩

private theorem geom_succ12 (p k : ℕ) : geom p (k+1) = geom p k * p + 1 := by
  unfold geom
  rw [geom_sum_succ,Nat.mul_comm p]

theorem powers12_extract {k s p u fuel done target : ℕ} {step : ℕ→ℕ→ℕ→Bool}
    (gt : done < target) (hmax : target ≤ done+fuel)
    (live : ∀ i, done < i → i ≤ target → k*p^i*u < 10^21 ∧ s*geom p i < 2*(k*p^i))
    (ok : powers12 k s p u step fuel done (p^done) (geom p done)=true) :
    step target (k*p^target) (s*geom p target)=true := by
  induction fuel generalizing done with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨cap,defi⟩ := live (done+1) (by omega) (by omega)
    have pass : ¬(10^21 ≤ k*p^(done+1)*u ∨ 2*(k*p^(done+1)) ≤ s*geom p (done+1)) := by omega
    rw [powers12_succ,←pow_succ,←geom_succ12,if_neg pass,Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le (show done+1 ≤ target by omega) with eq | lt
    · exact eq ▸ ok.1
    · exact ih lt (by omega) (fun i h => live i (by omega)) ok.2

theorem exp_lt_49 {n p e : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (cap : n < 10^21) : e < 49 := by
  have h := f.factors (p,e) (List.mem_append_right _ (.head _))
  have p2 : 2 ≤ p := h.1.two_le
  have odd : ¬2∣p := h.2.1.not_two_dvd_nat
  have p3 : 3 ≤ p := by omega
  have vp := factValue_pos_of_valid (factValid_append_split f.valid).1
  have vd := Nat.le_of_dvd f.abundant.pos (f.partialDvd (u:=e) le_rfl)
  by_contra! he
  have low : 3^49  ≤  p^e := (Nat.pow_le_pow_left p3 _).trans (Nat.pow_le_pow_right (by omega) he)
  have up := Nat.le_mul_of_pos_left (p^e) vp
  have huge : 10^21  ≤  3^49 := by decide
  omega

theorem Actual.primes12_extract {n p e : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (cap : n < 10^21) (nonempty : tail ≠ [])
    {lo v : ℕ} {ps : List ℕ} (A : Atlas lo v ps) (low : 2 ≤ lo) (lp : lo ≤ p)
    {step : ℕ→ℕ→ℕ→ℕ→List ℕ→Bool}
    (ok : primes12 v tail.length (factValue pre) (factSigma pre) step ps = true) :
    ∃ post, Atlas (p+1) v post ∧
      step p e (factValue pre*p^e) (factSigma pre*geom p e) post = true := by
  have fpd := f.factors (p,e) (List.mem_append_right _ (.head _))
  have sorted := (List.pairwise_append.mp f.sorted).2.1
  have larger := (List.pairwise_cons.mp sorted).1
  have lt49 := exp_lt_49 f cap
  induction ps generalizing lo with
  | nil =>
    have no := f.cut12_false cap A low (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ht
      · exact lp
      · exact lp.trans (larger a ht).le)
    exact False.elim (Bool.noConfusion (ok.symm.trans no))
  | cons q qs ih =>
    have qlo := (A.bounds q (.head _)).1
    have qp : q ≤ p := A.head_le fpd.1 lp
    have no := f.cut12_false cap A low (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ht
      · exact lp
      · exact lp.trans (larger a ht).le)
    change cut12 _ _ (q*(minRest12 v tail.length qs).1) ((q-1)*(minRest12 v tail.length qs).2) = false at no
    simp only [primes12,no,Bool.false_or,Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le qp with rfl | lt
    · refine ⟨qs,A.tail,?_⟩
      have fs : Actual n ((pre ++ [(q,e)])++tail) := by simpa using f
      have capq := (fs.minRestBounds cap A.tail (by omega) (fun a ha => larger a ha)).1
      simp only [factValue_append_factors,factValue,mul_one] at capq
      have live (i : ℕ) (_hi : 0 < i) (hie : i ≤ e) :
          factValue pre*q^i*(minRest12 v tail.length qs).1  <  10^21 ∧
          factSigma pre*geom q i  <  2*(factValue pre*q^i) := by
        refine ⟨?_, (f.partialBounds cap hie (Or.inr nonempty)).2⟩
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hie))).trans_lt capq
      apply powers12_extract (step:=fun i x y => step q i x y qs) (done:=0) (fuel:=48) fpd.2.2 (by omega) live
      simpa [geom] using ok.1
    · exact ih A.tail (by omega) (by omega) ok.2

end OMA.WeirdTwelve
end

section
namespace OMA.WeirdEleven.Replay

structure Low where
  ds : List ℕ
  bits : ℕ

namespace Low

def initial : Low := ⟨[1], 3⟩

end Low
end OMA.WeirdEleven.Replay
end

section
/-
A bit at position z on a prefix records a sum of distinct small divisors.
The shift-and-union argument and complement-of-excess observation also appear
in open-math-agents PR #132374, in particular in lowSubsetBits_sound and
pseudoOfExcessCover. Here the state can be updated as prime factors are added.
-/

open ArithmeticFunction Finset

namespace OMA.WeirdEleven

def BitsSound (ds : List ℕ) (bits : ℕ) : Prop :=
  ∀ z : ℕ, bits.testBit z = true → ∃ s ⊆ ds.toFinset, s.sum id = z

def addDivisor (bits d : ℕ) : ℕ := (bits ||| (bits <<< d)) % 2^391

theorem bitsSound_step_raw {ds : List ℕ} {bits d : ℕ}
    (h : BitsSound ds bits) (fresh : d ∉ ds) :
    BitsSound (d :: ds) (bits ||| (bits <<< d)) := by
  intro z hz
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at hz
  rcases hz with old | ⟨dz, old⟩
  · obtain ⟨s, hs, sum⟩ := h z old
    exact ⟨s, hs.trans (by simp), sum⟩
  · obtain ⟨s, hs, sum⟩ := h (z-d) old
    have nd : d ∉ s := fun hd => fresh (List.mem_toFinset.mp (hs hd))
    refine ⟨insert d s, by simpa using Finset.insert_subset_insert d hs, ?_⟩
    rw [Finset.sum_insert nd, id_eq, sum]
    omega

theorem bitsSound_step {ds : List ℕ} {bits d : ℕ}
    (h : BitsSound ds bits) (fresh : d ∉ ds) :
    BitsSound (d::ds) (addDivisor bits d) := by
  intro z hz
  simp only [addDivisor, Nat.testBit_mod_two_pow, Bool.and_eq_true] at hz
  exact bitsSound_step_raw h fresh z hz.2

theorem bitsSound_empty : BitsSound [] 1 := by
  intro z hz
  have eq := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hz
  exact ⟨∅, Finset.empty_subset _, by simp [eq]⟩

theorem bitsSound_one : BitsSound [1] 3 := by
  have h := bitsSound_step (d:=1) bitsSound_empty (by simp)
  have hv : addDivisor 1 1 = 3 := by decide +kernel
  simpa only [hv] using h

private theorem pseudo_of_excess_subset {n E : ℕ} {s : Finset ℕ} (hn : 0<n)
    (hsub : s ⊆ n.properDivisors) (sum : s.sum id = E)
    (hsig : sigma 1 n = 2*n+E) : n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have hcomp := Finset.sum_sdiff hsub (f:=id)
  rw [sum] at hcomp
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsig
  simp only [id_eq] at hcomp
  omega

/-- Enough when the prefix is the full integer: each used divisor is at most its total E. -/
theorem bitsSound_pseudo {ds : List ℕ} {bits b n E : ℕ}
    (sound : BitsSound ds bits) (divs : ∀ d ∈ ds, d ∣ b)
    (hb : 0 < b) (bn : b ∣ n) (lt : b < n)
    (hsig : sigma 1 n = 2*n + E) (test : bits.testBit E = true) : n.Pseudoperfect := by
  obtain ⟨s, hs, sum⟩ := sound E test
  have hsub : s ⊆ n.properDivisors := by
    intro d hd
    have hd' := divs d (List.mem_toFinset.mp (hs hd))
    exact Nat.mem_properDivisors.mpr ⟨hd'.trans bn, (Nat.le_of_dvd hb hd').trans_lt lt⟩
  exact pseudo_of_excess_subset (by omega) hsub sum hsig

/-- Consecutive prime-power layers have disjoint divisor lists. -/
theorem next_layer_not_dvd {p b d a : ℕ} (hp : 0 < p) (unit : ¬ p ∣ b) :
    ¬ d * p^(a+1) ∣ b * p^a := by
  intro h
  have hpow : p^(a+1) ∣ b * p^a := (dvd_mul_left _ _).trans h
  rw [pow_succ'] at hpow
  exact unit (Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos hp) hpow)
end OMA.WeirdEleven
end

section
/- The small-divisor state remains sound while the factors of the prefix grow. -/
namespace OMA.WeirdEleven.Replay.Low

def Valid (b : ℕ) (s : Replay.Low) : Prop :=
  BitsSound s.ds s.bits ∧ s.ds.Nodup ∧ ∀ d ∈ s.ds, d ∣ b

theorem valid_initial : Valid 1 initial := by
  refine ⟨bitsSound_one, by simp [initial], ?_⟩
  simp [initial]

theorem Valid.mono {b c : ℕ} {s : Replay.Low} (h : Valid b s) (bc : b ∣ c) :
    Valid c s := ⟨h.1, h.2.1, fun d hd => (h.2.2 d hd).trans bc⟩

theorem Valid.pseudo {b n E : ℕ} {s : Replay.Low} (h : Valid b s)
    (hb : 0<b) (bn : b∣n) (lt : b<n)
    (hsig : ArithmeticFunction.sigma 1 n = 2*n+E) (test : s.bits.testBit E = true) :
    n.Pseudoperfect :=
  bitsSound_pseudo h.1 h.2.2 hb bn lt hsig test

end OMA.WeirdEleven.Replay.Low
end

section
namespace OMA.WeirdEleven.Replay

open OMA.WeirdTwelve

/-- A proposed negative inverse, taking two Euclidean steps at a time.
Every use checks the congruence before excluding a residue class. -/
def negInv (x m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ _ => 0) (fun _ step a b u v =>
      cond (Nat.beq b 0) (Nat.sub m u)
        (let r := Nat.mod a b
         cond (Nat.beq r 0) v
           (let t := Nat.add u (Nat.mul (Nat.div a b) v)
            step r (Nat.mod b r) t (Nat.add v (Nat.mul (Nat.div b r) t)))))
    64 x m 1 0

def residueOut (m lo hi r : ℕ) : Bool :=
  !(Nat.ble r hi) || !(Nat.ble lo (Nat.add r (Nat.mul (Nat.div (Nat.sub hi r) m) m)))

end OMA.WeirdEleven.Replay
end

section
open OMA.WeirdSeven OMA.WeirdTwelve OMA.WeirdEleven

namespace OMA.WeirdTen.Low

/-- If T=pq and both exponents are one, then σ(T)=T+p+q+1 and its
sum and product determine the discriminant of the pair. -/
def badPair (b s E t : ℕ) : Bool :=
  let total := (2*b*t+E)/s
  let sum := total-t-1
  decide (sum^2<4*t ∨ ¬IsSquare (sum^2-4*t))

def overflow (b s floor bits : ℕ) : Bool :=
  let g := (2*b).gcd s
  let per := s/g
  let x := 2*b/g
  let hi := (10^21-1)/b
  let k := Replay.negInv x per
  decide (hi < floor^3 ∧ 0 < per ∧ hi/per < 128 ∧ (x*k+1)%per = 0) &&
  (List.range 20).all fun i =>
    let E := 4*i+2
    bits.testBit E || decide (E%g ≠ 0) ||
      (List.range (hi/per+1)).all fun j =>
        let t := (k*(E/g))%per + per*j
        decide (t < floor^2 ∨ hi<t) || badPair b s E t

def primesGuard (sentinel r k s : ℕ) (guard : Bool)
    (step : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool) : List ℕ → Bool
  | [] =>
    let z := minRest12 sentinel (r+1) []
    cut12 k s z.1 z.2 || guard
  | p::ps =>
    let z := minRest12 sentinel r ps
    cut12 k s (p*z.1) ((p-1)*z.2) ||
      (powers12 k s p z.1 (fun e x y => step p e x y ps) 48 0 1 1 &&
       primesGuard sentinel r k s guard step ps)

end OMA.WeirdTen.Low
end

section
open OMA.WeirdSeven OMA.WeirdTwelve OMA.WeirdEleven OMA.WeirdEleven.Replay
namespace OMA.WeirdTen.Narrow
def addOne (state : Low) (d : ℕ) : Low :=
  if d ≤ 78 then ⟨d :: state.ds, (state.bits ||| (state.bits <<< d)) % 2^79⟩ else state

def addLayer (z : ℕ) (base state : Low) : Low :=
  base.ds.foldl (fun acc d => addOne acc (d*z)) state

def stages (p : ℕ) (base : Low) : ℕ → Low
  | 0 => base
  | e+1 => addLayer (p^(e+1)) base (stages p base e)

/-- We only need some divisors, so powers above the bit-mask bound can be omitted.
For a large new prime it suffices to add that prime alone. -/
def extend (p e : ℕ) (base : Low) : Low :=
  if 78 < p then base else
    if 26 < p ∧ 0 < e then addOne base p else
    stages p base (min e (if p ≤ 3 then 3 else if p ≤ 7 then 2 else 1))

/-- A final prime to the first power forces s mod (2*b-s) ≤ E.
At higher exponents the prime is determined, and its square must have
excess at most E by primitivity. -/
def early (b s : ℕ) : Bool :=
  let d := Nat.sub (Nat.mul 2 b) s
  let q := Nat.add (Nat.div s d) 1
  let z := Nat.mul q q
  Nat.ble 79 (Nat.mod s d) &&
    Nat.ble (Nat.add (Nat.mul (Nat.mul 2 b) z) 79)
      (Nat.mul s (Nat.add (Nat.add z q) 1))

end OMA.WeirdTen.Narrow
end

section
namespace OMA.WeirdEleven.Replay
open OMA.WeirdSeven.PrimeAtlas

private def factorialBound : ℕ := 380892263763056972698595524350736933545970238573408427883655838887865527498969322620843829924502074302514052524979028027751108334657896696442372994639480443832950613971571859528835715269633083149369445271480789636247481797836800000000000000000000000000000000000
private theorem factorialBound_eq : factorialBound = Nat.factorial 149 := by decide +kernel

private def primeFilter (n : ℕ) : Bool :=
  if n ≤ 149 then decide n.Prime else n.gcd factorialBound == 1

private theorem primeFilter_of_prime {p : ℕ} (hp : p.Prime) : primeFilter p = true := by
  by_cases h : p ≤ 149
  · simp [primeFilter, h, hp]
  simp only [primeFilter, h, if_false, beq_iff_eq, factorialBound_eq]
  exact hp.coprime_iff_not_dvd.mpr (fun hd => h (hp.dvd_factorial.mp hd))

private theorem atlasRange (a k : ℕ) : Atlas a (a+k) ((List.range' a k).filter primeFilter) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro p hp hl hh
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨hl, hh⟩, primeFilter_of_prime hp⟩
  · exact (List.pairwise_lt_range' 1 (by decide)).filter _
  · intro p hp
    exact List.mem_range'_1.mp (List.mem_filter.mp hp).1

private theorem atlasJoin {a b c : ℕ} {xs ys : List ℕ}
    (left : Atlas a b xs) (right : Atlas b c ys) : Atlas a c (xs++ys) := by
  refine ⟨left.le_sentinel.trans right.le_sentinel, ?_, ?_, ?_⟩
  · intro p hp hl hh
    by_cases h : p < b
    · exact List.mem_append_left _ (left.complete p hp hl h)
    · exact List.mem_append_right _ (right.complete p hp (by omega) hh)
  · exact List.pairwise_append.mpr ⟨left.sorted, right.sorted, fun i hi j hj =>
      (left.bounds i hi).2.trans_le (right.bounds j hj).1⟩
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact ⟨(left.bounds p h).1, (left.bounds p h).2.trans_le right.le_sentinel⟩
    · exact ⟨left.le_sentinel.trans (right.bounds p h).1, (right.bounds p h).2⟩

private def part0 : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421]
/- The large finite certificates are stored in PLift so each data declaration
contains an actual proof. The later theorems use its down projection.
The large Boolean tests still use decide +kernel. -/
set_option maxRecDepth 10000 in
private def cert0 : PLift (Atlas 4 431 part0) := ⟨by
  have h : part0 = (List.range' 4 427).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 4 427⟩

private def part1 : List ℕ := [431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953]
set_option maxRecDepth 10000 in
private def cert1 : PLift (Atlas 431 967 part1) := ⟨by
  have h : part1 = (List.range' 431 536).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 431 536⟩

private def part2 : List ℕ := [967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531]
set_option maxRecDepth 10000 in
private def cert2 : PLift (Atlas 967 1543 part2) := ⟨by
  have h : part2 = (List.range' 967 576).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 967 576⟩

private def part3 : List ℕ := [1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137]
set_option maxRecDepth 10000 in
private def cert3 : PLift (Atlas 1543 2141 part3) := ⟨by
  have h : part3 = (List.range' 1543 598).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 1543 598⟩

private def part4 : List ℕ := [2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753]
set_option maxRecDepth 10000 in
private def cert4 : PLift (Atlas 2141 2767 part4) := ⟨by
  have h : part4 = (List.range' 2141 626).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 2141 626⟩

private def part5 : List ℕ := [2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449]
set_option maxRecDepth 10000 in
private def cert5 : PLift (Atlas 2767 3457 part5) := ⟨by
  have h : part5 = (List.range' 2767 690).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 2767 690⟩

private def part6 : List ℕ := [3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079]
set_option maxRecDepth 10000 in
private def cert6 : PLift (Atlas 3457 4091 part6) := ⟨by
  have h : part6 = (List.range' 3457 634).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 3457 634⟩

private def part7 : List ℕ := [4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783]
set_option maxRecDepth 10000 in
private def cert7 : PLift (Atlas 4091 4787 part7) := ⟨by
  have h : part7 = (List.range' 4091 696).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 4091 696⟩

private def part8 : List ℕ := [4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471]
set_option maxRecDepth 10000 in
private def cert8 : PLift (Atlas 4787 5477 part8) := ⟨by
  have h : part8 = (List.range' 4787 690).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 4787 690⟩

private def part9 : List ℕ := [5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151]
set_option maxRecDepth 10000 in
private def cert9 : PLift (Atlas 5477 6163 part9) := ⟨by
  have h : part9 = (List.range' 5477 686).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 5477 686⟩

private def part10 : List ℕ := [6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857]
set_option maxRecDepth 10000 in
private def cert10 : PLift (Atlas 6163 6863 part10) := ⟨by
  have h : part10 = (List.range' 6163 700).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 6163 700⟩

private def part11 : List ℕ := [6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577]
set_option maxRecDepth 10000 in
private def cert11 : PLift (Atlas 6863 7583 part11) := ⟨by
  have h : part11 = (List.range' 6863 720).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 6863 720⟩

private def part12 : List ℕ := [7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297]
set_option maxRecDepth 10000 in
private def cert12 : PLift (Atlas 7583 8311 part12) := ⟨by
  have h : part12 = (List.range' 7583 728).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 7583 728⟩

private def part13 : List ℕ := [8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029]
set_option maxRecDepth 10000 in
private def cert13 : PLift (Atlas 8311 9041 part13) := ⟨by
  have h : part13 = (List.range' 8311 730).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 8311 730⟩

private def part14 : List ℕ := [9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743]
set_option maxRecDepth 10000 in
private def cert14 : PLift (Atlas 9041 9749 part14) := ⟨by
  have h : part14 = (List.range' 9041 708).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 9041 708⟩

private def part15 : List ℕ := [9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477]
set_option maxRecDepth 10000 in
private def cert15 : PLift (Atlas 9749 10487 part15) := ⟨by
  have h : part15 = (List.range' 9749 738).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 9749 738⟩

private def part16 : List ℕ := [10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261]
set_option maxRecDepth 10000 in
private def cert16 : PLift (Atlas 10487 11273 part16) := ⟨by
  have h : part16 = (List.range' 10487 786).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 10487 786⟩

private def part17 : List ℕ := [11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041]
set_option maxRecDepth 10000 in
private def cert17 : PLift (Atlas 11273 12043 part17) := ⟨by
  have h : part17 = (List.range' 11273 770).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 11273 770⟩

private def part18 : List ℕ := [12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757]
set_option maxRecDepth 10000 in
private def cert18 : PLift (Atlas 12043 12763 part18) := ⟨by
  have h : part18 = (List.range' 12043 720).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 12043 720⟩

private def part19 : List ℕ := [12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499, 13513, 13523]
set_option maxRecDepth 10000 in
private def cert19 : PLift (Atlas 12763 13537 part19) := ⟨by
  have h : part19 = (List.range' 12763 774).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 12763 774⟩

private def part20 : List ℕ := [13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323, 14327, 14341]
set_option maxRecDepth 10000 in
private def cert20 : PLift (Atlas 13537 14347 part20) := ⟨by
  have h : part20 = (List.range' 13537 810).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 13537 810⟩

private def part21 : List ℕ := [14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479, 14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083]
set_option maxRecDepth 10000 in
private def cert21 : PLift (Atlas 14347 15091 part21) := ⟨by
  have h : part21 = (List.range' 14347 744).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 14347 744⟩

private def part22 : List ℕ := [15091, 15101, 15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359, 15361, 15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443, 15451, 15461, 15467, 15473, 15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787, 15791]
set_option maxRecDepth 10000 in
private def cert22 : PLift (Atlas 15091 15797 part22) := ⟨by
  have h : part22 = (List.range' 15091 706).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 15091 706⟩

private def part23 : List ℕ := [15797, 15803, 15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923, 15937, 15959, 15971, 15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249, 16253, 16267, 16273, 16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381, 16411, 16417, 16421, 16427, 16433, 16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553, 16561, 16567, 16573, 16603, 16607, 16619]
set_option maxRecDepth 10000 in
private def cert23 : PLift (Atlas 15797 16631 part23) := ⟨by
  have h : part23 = (List.range' 15797 834).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 15797 834⟩

private def part24 : List ℕ := [16631, 16633, 16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703, 16729, 16741, 16747, 16759, 16763, 16787, 16811, 16823, 16829, 16831, 16843, 16871, 16879, 16883, 16889, 16901, 16903, 16921, 16927, 16931, 16937, 16943, 16963, 16979, 16981, 16987, 16993, 17011, 17021, 17027, 17029, 17033, 17041, 17047, 17053, 17077, 17093, 17099, 17107, 17117, 17123, 17137, 17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209, 17231, 17239, 17257, 17291, 17293, 17299, 17317, 17321, 17327, 17333, 17341, 17351, 17359, 17377, 17383, 17387, 17389, 17393, 17401]
set_option maxRecDepth 10000 in
private def cert24 : PLift (Atlas 16631 17417 part24) := ⟨by
  have h : part24 = (List.range' 16631 786).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 16631 786⟩

private def part25 : List ℕ := [17417, 17419, 17431, 17443, 17449, 17467, 17471, 17477, 17483, 17489, 17491, 17497, 17509, 17519, 17539, 17551, 17569, 17573, 17579, 17581, 17597, 17599, 17609, 17623, 17627, 17657, 17659, 17669, 17681, 17683, 17707, 17713, 17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791, 17807, 17827, 17837, 17839, 17851, 17863, 17881, 17891, 17903, 17909, 17911, 17921, 17923, 17929, 17939, 17957, 17959, 17971, 17977, 17981, 17987, 17989, 18013, 18041, 18043, 18047, 18049, 18059, 18061, 18077, 18089, 18097, 18119, 18121, 18127, 18131, 18133, 18143, 18149, 18169]
set_option maxRecDepth 10000 in
private def cert25 : PLift (Atlas 17417 18181 part25) := ⟨by
  have h : part25 = (List.range' 17417 764).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 17417 764⟩

private def part26 : List ℕ := [18181, 18191, 18199, 18211, 18217, 18223, 18229, 18233, 18251, 18253, 18257, 18269, 18287, 18289, 18301, 18307, 18311, 18313, 18329, 18341, 18353, 18367, 18371, 18379, 18397, 18401, 18413, 18427, 18433, 18439, 18443, 18451, 18457, 18461, 18481, 18493, 18503, 18517, 18521, 18523, 18539, 18541, 18553, 18583, 18587, 18593, 18617, 18637, 18661, 18671, 18679, 18691, 18701, 18713, 18719, 18731, 18743, 18749, 18757, 18773, 18787, 18793, 18797, 18803, 18839, 18859, 18869, 18899, 18911, 18913, 18917, 18919, 18947, 18959, 18973, 18979, 19001, 19009, 19013, 19031]
set_option maxRecDepth 10000 in
private def cert26 : PLift (Atlas 18181 19037 part26) := ⟨by
  have h : part26 = (List.range' 18181 856).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 18181 856⟩

private def part27 : List ℕ := [19037, 19051, 19069, 19073, 19079, 19081, 19087, 19121, 19139, 19141, 19157, 19163, 19181, 19183, 19207, 19211, 19213, 19219, 19231, 19237, 19249, 19259, 19267, 19273, 19289, 19301, 19309, 19319, 19333, 19373, 19379, 19381, 19387, 19391, 19403, 19417, 19421, 19423, 19427, 19429, 19433, 19441, 19447, 19457, 19463, 19469, 19471, 19477, 19483, 19489, 19501, 19507, 19531, 19541, 19543, 19553, 19559, 19571, 19577, 19583, 19597, 19603, 19609, 19661, 19681, 19687, 19697, 19699, 19709, 19717, 19727, 19739, 19751, 19753, 19759, 19763, 19777, 19793, 19801, 19813]
set_option maxRecDepth 10000 in
private def cert27 : PLift (Atlas 19037 19819 part27) := ⟨by
  have h : part27 = (List.range' 19037 782).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 19037 782⟩

private def part28 : List ℕ := [19819, 19841, 19843, 19853, 19861, 19867, 19889, 19891, 19913, 19919, 19927, 19937, 19949, 19961, 19963, 19973, 19979, 19991, 19993, 19997]
set_option maxRecDepth 10000 in
private def cert28 : PLift (Atlas 19819 20000 part28) := ⟨by
  have h : part28 = (List.range' 19819 181).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 19819 181⟩

def wide : List ℕ := (part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15 ++ (part16 ++ (part17 ++ (part18 ++ (part19 ++ (part20 ++ (part21 ++ (part22 ++ (part23 ++ (part24 ++ (part25 ++ (part26 ++ (part27 ++ part28))))))))))))))))))))))))))))
set_option maxRecDepth 10000 in
theorem wideAtlas : Atlas 4 20000 wide := (atlasJoin cert0.down (atlasJoin cert1.down (atlasJoin cert2.down (atlasJoin cert3.down (atlasJoin cert4.down (atlasJoin cert5.down (atlasJoin cert6.down (atlasJoin cert7.down (atlasJoin cert8.down (atlasJoin cert9.down (atlasJoin cert10.down (atlasJoin cert11.down (atlasJoin cert12.down (atlasJoin cert13.down (atlasJoin cert14.down (atlasJoin cert15.down (atlasJoin cert16.down (atlasJoin cert17.down (atlasJoin cert18.down (atlasJoin cert19.down (atlasJoin cert20.down (atlasJoin cert21.down (atlasJoin cert22.down (atlasJoin cert23.down (atlasJoin cert24.down (atlasJoin cert25.down (atlasJoin cert26.down (atlasJoin cert27.down cert28.down))))))))))))))))))))))))))))
end OMA.WeirdEleven.Replay
end

section
/- An integer mask records all feasible small excesses before any modular inverse is computed. -/
open OMA.WeirdSeven OMA.WeirdTwelve OMA.WeirdEleven OMA.WeirdEleven.Replay
namespace OMA.WeirdTen.Rapid

structure Gate where
  mask : ℕ
  quotients : List ℕ

def gate (g : ℕ) : Gate :=
  cond (Nat.beq g 2) ⟨322380218563901113254980,[1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39]⟩ (
  cond (Nat.beq g 6) ⟨302305259898749761880128,[1, 3, 5, 7, 9, 11, 13]⟩ (
  cond (Nat.beq g 10) ⟨1180592746618391888896,[1, 3, 5, 7]⟩ (
  cond (Nat.beq g 30) ⟨1073741824,[1]⟩ (
  cond (Nat.beq g 14) ⟨1180591625115457830912,[1, 3, 5]⟩ (
  cond (Nat.beq g 22) ⟨73786976294842400768,[1, 3]⟩ (
  cond (Nat.beq g 42) ⟨4398046511104,[1]⟩ (
  cond (Nat.beq g 18) ⟨18014398509744128,[1, 3]⟩ (
  cond (Nat.beq g 26) ⟨302231454903657360785408,[1, 3]⟩ (
  cond (Nat.beq g 34) ⟨17179869184,[1]⟩ (
  cond (Nat.beq g 38) ⟨274877906944,[1]⟩ (
  cond (Nat.beq g 46) ⟨70368744177664,[1]⟩ (
  cond (Nat.beq g 50) ⟨1125899906842624,[1]⟩ (
  cond (Nat.beq g 54) ⟨18014398509481984,[1]⟩ (
  cond (Nat.beq g 58) ⟨288230376151711744,[1]⟩ (
  cond (Nat.beq g 62) ⟨4611686018427387904,[1]⟩ (
  cond (Nat.beq g 66) ⟨73786976294838206464,[1]⟩ (
  cond (Nat.beq g 70) ⟨1180591620717411303424,[1]⟩ (
  cond (Nat.beq g 74) ⟨18889465931478580854784,[1]⟩ (
  cond (Nat.beq g 78) ⟨302231454903657293676544,[1]⟩ (
  cond (Nat.beq g 1) ⟨322380218563901113254980,[2, 6, 10, 14, 18, 22, 26, 30, 34, 38, 42, 46, 50, 54, 58, 62, 66, 70, 74, 78]⟩ (
  cond (Nat.beq g 3) ⟨302305259898749761880128,[2, 6, 10, 14, 18, 22, 26]⟩ (
  cond (Nat.beq g 5) ⟨1180592746618391888896,[2, 6, 10, 14]⟩ (
  cond (Nat.beq g 7) ⟨1180591625115457830912,[2, 6, 10]⟩ (
  cond (Nat.beq g 9) ⟨18014398509744128,[2, 6]⟩ (
  cond (Nat.beq g 11) ⟨73786976294842400768,[2, 6]⟩ (
  cond (Nat.beq g 13) ⟨302231454903657360785408,[2, 6]⟩ (
  cond (Nat.beq g 15) ⟨1073741824,[2]⟩ (
  cond (Nat.beq g 17) ⟨17179869184,[2]⟩ (
  cond (Nat.beq g 19) ⟨274877906944,[2]⟩ (
  cond (Nat.beq g 21) ⟨4398046511104,[2]⟩ (
  cond (Nat.beq g 23) ⟨70368744177664,[2]⟩ (
  cond (Nat.beq g 25) ⟨1125899906842624,[2]⟩ (
  cond (Nat.beq g 27) ⟨18014398509481984,[2]⟩ (
  cond (Nat.beq g 29) ⟨288230376151711744,[2]⟩ (
  cond (Nat.beq g 31) ⟨4611686018427387904,[2]⟩ (
  cond (Nat.beq g 33) ⟨73786976294838206464,[2]⟩ (
  cond (Nat.beq g 35) ⟨1180591620717411303424,[2]⟩ (
  cond (Nat.beq g 37) ⟨18889465931478580854784,[2]⟩ (
  cond (Nat.beq g 39) ⟨302231454903657293676544,[2]⟩ (
    ⟨0,[]⟩))))))))))))))))))))))))))))))))))))))))

private theorem gate_table : ∀ x : Fin 78, ∀ j : Fin (78/(x.val+1)+1),
    (x.val+1)*j.val%4=2 →
      (gate (x.val+1)).mask.testBit ((x.val+1)*j.val) = true ∧
      j.val ∈ (gate (x.val+1)).quotients := by decide +kernel

theorem gate_hits {g j : ℕ} (pos : 0 < g) (upper : g ≤ 78) (bound : j ≤ 78/g)
    (md : g*j%4=2) :
    (gate g).mask.testBit (g*j) = true ∧ j ∈ (gate g).quotients := by
  let a : Fin 78 := ⟨g-1,by omega⟩
  have ag : a.val+1=g := by dsimp [a]; omega
  let t : Fin (78/(a.val+1)+1) := ⟨j, by rw [ag]; omega⟩
  simpa only [ag,t] using gate_table a t (by simpa only [ag,t] using md)

/-- Look for a pair of consecutive remainders giving a gap wider than
the entire interval of residual products. The stopping test uses no
extended-Euclidean coefficients. Running out of steps never closes a case. -/
def gap (limit : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun _ _ => false) (fun _ next a b =>
      let r := Nat.mod a b
      cond (Nat.ble r limit) (!(Nat.ble b 156))
        (next r (Nat.mod b r)))

def closed (b s lo : ℕ) (low : Replay.Low) : Bool :=
  let twice := Nat.mul 2 b
  let g := Nat.gcd twice s
  !(Nat.ble g 78) ||
    (let w := gate g
     Nat.beq (Nat.land low.bits w.mask) w.mask ||
       (let hi := Nat.div 999999999999999999999 b
        let period := Nat.div s g
        (Nat.ble (Nat.mul hi 1024) s &&
          gap (Nat.div s (Nat.mul 2 hi)) 24 twice s) ||
        !(Nat.ble period (Nat.div hi 8)) && !(Nat.ble period 1) &&
          (let x := Nat.div twice g
           let k := Replay.negInv x period
           Nat.beq (Nat.mod (Nat.add (Nat.mul x k) 1) period) 0 &&
             cond (Nat.beq (Nat.land (Nat.lor low.bits (Nat.shiftLeft 1 g)) w.mask) w.mask)
               (residueOut period lo hi (Nat.mod k period))
               (w.quotients.all fun j =>
                  low.bits.testBit (Nat.mul g j) ||
                    residueOut period lo hi (Nat.mod (Nat.mul k j) period)))))

end OMA.WeirdTen.Rapid
end

section
namespace OMA.WeirdTen.Window

/-- Inspect a residue class downwards, stopping at the first viable cofactor or at the lower bound. -/
def down (period lo : ℕ) (possible : ℕ → Bool) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ more z => !(Nat.ble lo z) ||
      (!possible z && (!(Nat.ble period z) || more (Nat.sub z period))))

private theorem down_succ (period lo : ℕ) (possible : ℕ → Bool) (fuel z : ℕ) :
    down period lo possible (fuel+1) z =
      (!(Nat.ble lo z) || (!possible z &&
         (!(Nat.ble period z) || down period lo possible fuel (z-period)))) := rfl

private theorem down_fails {period lo m : ℕ} {possible : ℕ → Bool}
    (pos : 0 < period) (floor : lo ≤ m) (passes : possible m = true) :
    ∀ d fuel : ℕ, d<fuel → down period lo possible fuel (m+period*d) = false := by
  intro d
  induction d with
  | zero => intro fuel h; cases fuel with
            | zero => omega
            | succ f => simp [down_succ, Nat.ble_eq_true_of_le floor, passes]
  | succ d ih =>
    intro fuel h
    cases fuel with
    | zero => omega
    | succ f =>
      have z : m+period*(d+1)=m+period*d+period := by ring
      rw [z,down_succ, Nat.ble_eq_true_of_le (by omega : lo ≤ m+period*d+period),
        Nat.ble_eq_true_of_le (by omega : period ≤ m+period*d+period)]
      simp [ih f (by omega)]

def dead (period lo hi res : ℕ) (possible : ℕ → Bool) : Bool :=
  if hi<res then true else
    let last := (hi-res)/period
    down period lo possible (last+1) (res + period*last)

theorem not_dead {m period lo hi res : ℕ} {possible : ℕ → Bool}
    (pos : 0 < period) (floor : lo ≤ m) (cap : m ≤ hi) (modEq : res=m%period)
    (passes : possible m = true) : dead period lo hi res possible = false := by
  let k := m/period
  let last := (hi-res)/period
  have orig : res+period*k=m := by rw[modEq]; exact Nat.mod_add_div _ _
  have kb : k≤last := (Nat.le_div_iff_mul_le pos).mpr (by rw[Nat.mul_comm];omega)
  have eq : res+period*last=m+period*(last-k) := by
    rw [← orig,show res+period*k+period*(last-k)=res+period*(k+(last-k)) by ring,
      Nat.add_sub_of_le kb]
  change (if hi<res then true else down period lo possible (last+1) (res+period*last))=false
  rw [if_neg (by omega),eq]
  exact down_fails pos floor passes _ _ (Nat.lt_succ_of_le (Nat.sub_le ..))

end OMA.WeirdTen.Window
end

section
/- A congruence on the remaining product and a necessary test on its divisor sum. -/
open OMA.WeirdEleven
namespace OMA.WeirdTen.Window

def cut (b s lo : ℕ) (low : Replay.Low) (test : ℕ → ℕ → Bool) : Bool :=
  let g := (2*b).gcd s
  if 78 < g then true else
    let w := Rapid.gate g
    if low.bits &&& w.mask == w.mask then true else
      let hi := (10^21-1)/b
      let period := s/g
      if hi/16 < period ∧ 1 < period then
        let x := 2*b/g
        let k := Replay.negInv x period
        decide ((x*k+1)%period=0) &&
          w.quotients.all fun j =>
            low.bits.testBit (g*j) || dead period lo hi ((k*j)%period) (test (g*j))
      else false

private theorem linear_branch_residue {x m h k period : ℕ}
    (hleft : period ∣ x*m+h) (hinv : (x*k+1)%period=0) :
    k*h % period = m % period := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  have l := (ZMod.natCast_eq_zero_iff _ period).mpr hleft
  have r := (ZMod.natCast_eq_zero_iff _ period).mpr (Nat.dvd_of_mod_eq_zero hinv)
  push_cast at l r ⊢
  linear_combination (k : ZMod period)*l - (m : ZMod period)*r

theorem cut_bits {b s m E lo : ℕ} {low : Replay.Low} {test : ℕ → ℕ → Bool} (hb : 0 < b) (hs : 0 < s)
    (hdiv : s ∣ 2 * b * m + E) (hl : lo ≤ m) (hc : b * m < 10^21) (hE : E ≤ 78)
    (hmod : E % 4 = 2) (hm : 0 < E) (good : test E m = true) (h : cut b s lo low test = true) :
    low.bits.testBit E = true := by
  let g := Nat.gcd (2*b) s
  let period := s/g
  let x := 2*b/g
  let hi := (10^21-1)/b
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hs
  have gs : g ∣ s := Nat.gcd_dvd_right _ _
  have gb : g ∣ 2*b := Nat.gcd_dvd_left _ _
  have ge : g ∣ E := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left gb m)).mpr
    (gs.trans hdiv)
  obtain ⟨j,hj⟩ := ge
  have jpos : 0 < j := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, mul_zero] at hj
    exact hm.ne' hj
  have jbound : j ≤ 78/g := (Nat.le_div_iff_mul_le hg).mpr (by simpa [hj, Nat.mul_comm] using hE)
  have sg : g*period = s := Nat.mul_div_cancel' gs
  have bg : g*x = 2*b := Nat.mul_div_cancel' gb
  have pm : 0 < period := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, mul_zero] at sg
    exact hs.ne sg
  have maxm : m ≤ hi := (Nat.le_div_iff_mul_le hb).mpr <| by
    rw [Nat.mul_comm]
    omega
  have div' : period ∣ x*m+j := by
    have d : g*period ∣ g*(x*m+j) := by
      rw [sg, Nat.mul_add, ← Nat.mul_assoc, bg, ← hj]
      exact hdiv
    exact Nat.dvd_of_mul_dvd_mul_left hg d
  have gu : g ≤ 78 := (Nat.le_mul_of_pos_right g jpos).trans (hj ▸ hE)
  obtain ⟨hit,mem⟩ := Rapid.gate_hits hg gu jbound (hj ▸ hmod)
  unfold cut at h
  change (if 78 < g then _ else _) = true at h
  rw [if_neg (Nat.not_lt_of_ge gu)] at h
  dsimp only at h
  split at h
  · rename_i covers
    have all : low.bits &&& (Rapid.gate g).mask = (Rapid.gate g).mask := beq_iff_eq.mp covers
    have bit := congrArg (fun z : ℕ => z.testBit (g*j)) all
    rw [hj]
    simpa only [Nat.testBit_and,hit,Bool.and_true] using bit
  · split at h
    · simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
      let k := Replay.negInv x period
      have trueInv : (x*k+1)%period = 0 := h.1
      have found := h.2 j mem
      change (low.bits.testBit (g*j) ||
        dead period lo hi (k*j%period) (test (g*j))) = true at found
      have same := linear_branch_residue div' trueInv
      have notout := not_dead pm hl maxm same (hj ▸ good)
      rw [notout,Bool.or_false] at found
      simpa only [hj] using found
    · contradiction

end OMA.WeirdTen.Window
end

section
namespace OMA.WeirdMean
open OMA.WeirdSeven

private theorem geom_ends (p e : ℕ) (he : 0 < e) : 1+p^e ≤ geom p e := by
  cases e with
  | zero => omega
  | succ e =>
    rw [geom,Finset.sum_range_succ]
    have h : p^0 ≤ ∑ i ∈ Finset.range (e+1), p^i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (p^i)) (Finset.mem_range.mpr (by omega))
    simpa only [pow_zero] using Nat.add_le_add_right h (p^(e+1))

private theorem one_factor (u a : ℝ) (hu : 0<u) (ha : 0<a) :
    (u/a) ^ (u+1)⁻¹ * ((u+1)*a) ≤ u*(a+1) := by
  have h := Real.geom_mean_le_arith_mean2_weighted
    (show 0≤(u+1)⁻¹ by positivity) (show 0≤u/(u+1) by positivity)
    (show 0≤u/a by positivity) (show (0:ℝ)≤1 by norm_num)
    (show (u+1)⁻¹ + u/(u+1)=1 by field_simp; ring)
  simp only [Real.one_rpow,mul_one] at h
  have h' := mul_le_mul_of_nonneg_right h (show 0≤(u+1)*a by positivity)
  calc
    _ ≤ _ := h'
    _ = _ := by field_simp; ring

private theorem weighted (xs : List (ℕ×ℕ)) (u : ℝ) (hu : 0<u)
    (pos : ∀ x∈xs, 0<x.1 ∧ 0<x.2) :
    (u^xs.length / (factValue xs:ℝ)) ^ (u+1)⁻¹ * ((u+1)^xs.length * (factValue xs:ℝ))
    ≤ u^xs.length * (factSigma xs:ℝ) := by
  induction xs with
  | nil => simp [factValue,factSigma]
  | cons z xs ih =>
    rcases z with ⟨p,e⟩
    obtain ⟨pp,ep⟩ := pos (p,e) (.head _)
    have rest := ih (fun x hx => pos x (.tail _ hx))
    let a : ℝ := (p:ℝ)^e
    let t : ℝ := factValue xs
    have ap : 0<a := by dsimp [a]; positivity
    have tp : 0<t := by
      dsimp only [t]
      exact_mod_cast (show 0<factValue xs by
        suffices ∀ v : List (ℕ×ℕ), (∀ x∈v, 0<x.1) → 0<factValue v from
          this xs (fun x hx => (pos x (.tail _ hx)).1)
        intro v
        induction v with
        | nil => simp [factValue]
        | cons z v hv =>
          intro h
          exact Nat.mul_pos (pow_pos (h z (.head _)) _)
            (hv (fun x hx => h x (.tail _ hx))))
    have g : a+1 ≤ (geom p e:ℝ) := by
      dsimp [a]
      exact_mod_cast (by simpa [Nat.add_comm] using geom_ends p e ep : p^e+1≤geom p e)
    have term := (one_factor u a hu ap).trans (mul_le_mul_of_nonneg_left g hu.le)
    have comb := mul_le_mul term rest
      (by positivity : 0 ≤ (u ^ xs.length / ↑(factValue xs)) ^ (u + 1)⁻¹ *
         ((u + 1) ^ xs.length * ↑(factValue xs))) (by positivity : 0 ≤ u * (geom p e : ℝ))
    simp only [List.length_cons,factValue,factSigma,Nat.cast_mul,Nat.cast_pow,pow_succ]
    change ((u^xs.length*u)/(a*t))^(u+1)⁻¹ * _ ≤ _
    rw [show u^xs.length*u/(a*t) = (u/a)*(u^xs.length/t) by ring]
    rw [Real.mul_rpow (by positivity) (by positivity)]
    convert! comb using 1 <;> first | rfl | (try dsimp [a,t]); ring

/-- The geometric mean of 1+1/Q over the prime powers is at least
1+1/u whenever their product is at most u raised to the number of factors. -/
theorem tail_abundance (xs : List (ℕ×ℕ)) {u : ℕ} (hu : 0<u)
    (pos : ∀ x∈xs, 0<x.1 ∧ 0<x.2) (size : factValue xs ≤ u^xs.length) :
    (u+1)^xs.length * factValue xs ≤ u^xs.length * factSigma xs := by
  have w := weighted xs (u:ℝ) (by exact_mod_cast hu) pos
  by_cases z : factValue xs=0
  · simp [z]
  have tp : 0 < (factValue xs:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero z)
  have val : (1:ℝ) ≤ (u:ℝ)^xs.length / (factValue xs:ℝ) :=
    (le_div_iff₀ tp).mpr (by simpa using (show (factValue xs:ℝ) ≤ (u:ℝ)^xs.length by exact_mod_cast size))
  have scale := Real.one_le_rpow val (by positivity : 0 ≤ ((u:ℝ)+1)⁻¹)
  have left := mul_le_mul_of_nonneg_right scale (show 0 ≤ ((u:ℝ)+1)^xs.length * (factValue xs:ℝ) by positivity)
  exact_mod_cast ((by simpa only [one_mul] using left) : ((u:ℝ)+1)^xs.length * (factValue xs:ℝ) ≤ _).trans w

private theorem bernoulli (u r : ℕ) : u^r*(u+r) ≤ u*(u+1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have larger := Nat.mul_le_mul_right (u+1) ih
    rw [pow_succ, pow_succ]
    nlinarith only [larger, Nat.zero_le (u^r*r)]

/-- A lower bound using just the first two terms of the binomial expansion. -/
theorem tail_abundance_linear (xs : List (ℕ×ℕ)) {u : ℕ} (hu : 0<u)
    (pos : ∀ x∈xs, 0<x.1 ∧ 0<x.2) (bound : factValue xs ≤ u^xs.length) :
    (u+xs.length)*factValue xs ≤ u*factSigma xs := by
  let r := xs.length
  have a := tail_abundance xs hu pos bound
  have lower : u^r*((u+r)*factValue xs) ≤ u^r*(u*factSigma xs) := calc
    _ = (u^r*(u+r))*factValue xs := by ring
    _ ≤ (u*(u+1)^r)*factValue xs := Nat.mul_le_mul_right _ (bernoulli u r)
    _ = u*((u+1)^r*factValue xs) := by ring
    _ ≤ u*(u^r*factSigma xs) := Nat.mul_le_mul_left _ a
    _ = u^r*(u*factSigma xs) := by ring
  exact Nat.le_of_mul_le_mul_left lower (pow_pos hu _)

/-- An integer-only cut, meaningful for short deficits.  Given a true suffix,
its prefix divisor sum and excess cannot satisfy both numerical inequalities. -/
theorem cheap_exclusion (xs : List (ℕ×ℕ)) {b s E u : ℕ} (hu : 0<u)
    (pos : ∀ x∈xs, 0<x.1 ∧ 0<x.2) (alive : s≤2*b)
    (tailpos : 0<factValue xs) (small : E≤factValue xs)
    (bound : factValue xs ≤ u^xs.length) (cut : (2*b-s+1)*u < s*xs.length)
    (eq : s*factSigma xs = 2*b*factValue xs+E) : False := by
  have lower := tail_abundance_linear xs hu pos bound
  have comb : (s*(u+xs.length))*factValue xs ≤ (u*(2*b+1))*factValue xs := calc
    _ = s*((u+xs.length)*factValue xs) := by ring
    _ ≤ s*(u*factSigma xs) := Nat.mul_le_mul_left _ lower
    _ = u*(2*b*factValue xs+E) := by rw [←eq]; ring
    _ ≤ u*(2*b*factValue xs+factValue xs) := Nat.mul_le_mul_left _ (Nat.add_le_add_left small _)
    _ = (u*(2*b+1))*factValue xs := by ring
  have hi := Nat.le_of_mul_le_mul_right comb tailpos
  have hdef := congrArg (fun t : ℕ => t*u) (Nat.add_sub_of_le alive)
  nlinarith only [hi,hdef,cut]

/-- The executable first-order test. It needs one natural division and a small power. -/
def cut78 (b s lo hi r : ℕ) : Bool :=
  let u := (r*s-1)/(2*b-s+1)
  decide (78≤lo ∧ 0<u ∧ hi≤u^r)

theorem cut78_sound (xs : List (ℕ×ℕ)) {b s E lo hi : ℕ}
    (pos : ∀ x∈xs, 0<x.1 ∧ 0<x.2) (alive : s≤2*b)
    (Esmall : E≤78) (lb : lo≤factValue xs) (ub : factValue xs≤hi)
    (flag : cut78 b s lo hi xs.length=true) (actual : s*factSigma xs=2*b*factValue xs+E) :
    False := by
  let d := 2*b-s+1
  let u := (xs.length*s-1)/d
  change decide (78≤lo ∧ 0<u ∧ hi≤u^xs.length)=true at flag
  obtain ⟨small,up,bound⟩ := of_decide_eq_true flag
  have npos : 0 < xs.length*s := by
    by_contra! h
    have z : xs.length*s=0 := by omega
    simp [u,z] at up
  have floor : d*u < xs.length*s :=
    (Nat.mul_div_le (xs.length*s-1) d).trans_lt (by omega)
  exact cheap_exclusion xs up pos alive (by omega) (by omega) (ub.trans bound)
    (by simpa [d,Nat.mul_comm] using floor) actual

end OMA.WeirdMean
end

section
open OMA.WeirdSeven OMA.WeirdTwelve OMA.WeirdEleven
open OMA.WeirdTen.Low (primesGuard overflow)
namespace OMA.WeirdTen.Combo

abbrev Test := ℕ → ℕ → ℕ → ℕ → ℕ → Bool

/-- The table test accepts every true tail of its length and exponent budget. -/
def Sound (test : Test) : Prop :=
  ∀ (p extra : ℕ) (tail : List (ℕ × ℕ)),
    (∀ a ∈ tail, a.1.Prime ∧ p ≤ a.1 ∧ 0 < a.2) →
    (tail.map (fun a => a.2-1)).sum ≤ extra →
    test p tail.length extra (factValue tail) (factSigma tail) = true

def window (test : Test) (r b s lo p : ℕ) (low : Replay.Low) : Bool :=
  let extra := Nat.log p (((10^21-1)/b)/lo)
  let augmentedSigma := s * 2^(r-extra)
  Window.cut b augmentedSigma lo low (fun E m => test p r extra m ((2*b*m+E)/s))

def run (test : Test) (sentinel : ℕ) : ℕ → ℕ → ℕ → Replay.Low → List ℕ → Bool
  | 0, _, _, _, _ => false
  | r+1, b, s, low, ps =>
    let z := minRest12 sentinel (r+1) ps
    if Nat.beq r 0 && Narrow.early b s then true else
    if Rapid.closed b s z.1 low || cut12 b s z.1 z.2 ||
       OMA.WeirdMean.cut78 b s z.1 ((10^21-1)/b) (r+1) ||
       (decide (0 < z.1) && window test (r+1) b s z.1 (ps.headD sentinel) low) then true
    else if r=0 then false
    else if r=1 then primesGuard sentinel 1 b s (overflow b s sentinel low.bits)
      (fun p e x y post => run test sentinel r x y (Narrow.extend p e low) post) ps
    else primes12 sentinel r b s
      (fun p e x y post => run test sentinel r x y (Narrow.extend p e low) post) ps

def root (test : Test) (sentinel tails e : ℕ) (ps : List ℕ) : Bool :=
  run test sentinel tails (3^e) ((3^(e+1)-1)/2) (Narrow.extend 3 e Replay.Low.initial) ps

end OMA.WeirdTen.Combo
end

section
/- Extra powers of two in the divisor sum of the unknown odd prime-power tail. -/

open OMA.WeirdSeven

namespace OMA.WeirdTen

private def repeated (tail : List (ℕ × ℕ)) : ℕ :=
  (tail.filter (fun a => a.2 ≠ 1)).length

private def baseProduct (tail : List (ℕ × ℕ)) : ℕ := (tail.map Prod.fst).prod

/-- Each repeated exponent uses at least one more factor above the lower bound. -/
private theorem tail_mass (p : ℕ) (tail : List (ℕ × ℕ))
    (shape : ∀ a ∈ tail, p ≤ a.1 ∧ 0 < a.1 ∧ 0 < a.2) :
    p ^ repeated tail * baseProduct tail ≤ factValue tail := by
  induction tail with
  | nil => simp [repeated,baseProduct,factValue]
  | cons a t ih =>
    obtain ⟨q,e⟩ := a
    obtain ⟨pq, qp, ep⟩ := shape _ (.head _)
    have prev := ih (fun a ha => shape a (.tail _ ha))
    by_cases he : e = 1
    · subst e
      simp [repeated, baseProduct, factValue, Nat.mul_comm, Nat.mul_assoc] at prev ⊢
      nlinarith only [Nat.mul_le_mul_right q prev]
    · have qsq : p*q ≤ q^e := (Nat.mul_le_mul_right q pq).trans (by rw [←sq]; exact Nat.pow_le_pow_right qp (by omega))
      have h := Nat.mul_le_mul qsq prev
      simpa [repeated, baseProduct, factValue, he, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

/-- Each exponent equal to one contributes an even factor q+1 to σ. -/
private theorem tail_sigma_twos (tail : List (ℕ × ℕ)) (odd : ∀ a ∈ tail, Odd a.1) :
    2 ^ (tail.length - repeated tail) ∣ factSigma tail := by
  induction tail with
  | nil => simp [repeated,factSigma]
  | cons a t ih =>
    obtain ⟨q,e⟩ := a
    have ht := ih (fun p hp => odd p (.tail _ hp))
    have count : repeated t ≤ t.length := List.length_filter_le ..
    by_cases he : e = 1
    · subst e
      have hq := Nat.odd_iff.mp (odd (q,1) (.head t))
      change q % 2 = 1 at hq
      have even : 2 ∣ geom q 1 := by simp [geom, Finset.sum_range_succ]; omega
      have hsum : t.length + 1 - repeated t = (t.length - repeated t) + 1 := by omega
      have same : repeated ((q,1)::t) = repeated t := by simp [repeated]
      rw [List.length_cons, same, hsum, pow_succ]
      simpa only [factSigma, Nat.mul_comm] using Nat.mul_dvd_mul even ht
    · simpa [repeated, factSigma, he] using ht.trans (dvd_mul_left (factSigma t) (geom q e))

/-- The budget determines how many of the still unknown prime powers must
have exponent one. The result can strengthen the prefix modulus in the sieve. -/
theorem extra_tail_twos {p lo m : ℕ} {tail : List (ℕ × ℕ)} (floor : 1 < p)
    (shape : ∀ a ∈ tail, p ≤ a.1 ∧ 0 < a.1 ∧ 0 < a.2)
    (odd : ∀ a ∈ tail, Odd a.1) (base : lo ≤ (tail.map Prod.fst).prod)
    (pos : 0 < lo) (mass : factValue tail ≤ m) :
    2 ^ (tail.length - Nat.log p (m / lo)) ∣ factSigma tail := by
  have cap : p ^ repeated tail * lo ≤ m :=
    (Nat.mul_le_mul_left _ base).trans ((tail_mass p tail shape).trans mass)
  have exponent := Nat.le_log_of_pow_le floor ((Nat.le_div_iff_mul_le pos).mpr cap)
  exact (Nat.pow_dvd_pow 2 (by omega : tail.length - Nat.log p (m/lo) ≤ tail.length - repeated tail)).trans (tail_sigma_twos tail odd)

end OMA.WeirdTen
end

section
open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.PrimeAtlas OMA.WeirdTwelve
namespace OMA.WeirdTen

private theorem minRest_empty (v k : ℕ) : (minRest12 v k []).1 = v^k := by
  cases k <;> simp [minRest12]

theorem minRest_primes {lo v : ℕ} {ps : List ℕ} {tail : List (ℕ × ℕ)}
    (atlas : Atlas lo v ps) (sort : tail.Pairwise (fun a b => a.1 < b.1))
    (shape : ∀ a ∈ tail, a.1.Prime ∧ lo ≤ a.1) :
    (minRest12 v tail.length ps).1 ≤ (tail.map Prod.fst).prod := by
  induction tail generalizing lo ps with
  | nil => simp [minRest12]
  | cons a t ih =>
    have head := shape a (.head _)
    have h := atlas.head_le head.1 head.2
    obtain ⟨larger,ordered⟩ := List.pairwise_cons.mp sort
    cases ps with
    | nil =>
      have rest := ih atlas ordered (fun b hb => shape b (.tail _ hb))
      rw [minRest_empty] at rest ⊢
      simpa [pow_succ', List.length_cons] using Nat.mul_le_mul h rest
    | cons q qs =>
      change q ≤ a.1 at h
      have rest := ih atlas.tail ordered (fun b hb =>
        ⟨(shape b (.tail _ hb)).1, by have := larger b hb; omega⟩)
      simpa [minRest12] using Nat.mul_le_mul h rest

theorem suffix_modulus {n E lo v : ℕ} {pre tail : List (ℕ × ℕ)} {ps : List ℕ}
    (f : Actual n (pre++tail)) (atlas : Atlas lo v ps) (low : 2 ≤ lo)
    (floors : ∀ a∈tail, lo ≤ a.1) (cap : n < 10^21) (eqn : sigma 1 n = 2*n+E)
    (pos : 0 < (minRest12 v tail.length ps).1) :
    factSigma pre * 2 ^ (tail.length - Nat.log lo (((10^21-1)/factValue pre)/(minRest12 v tail.length ps).1))
       ∣ 2*(factValue pre)*(factValue tail) + E := by
  have shape (a) (ha : a∈tail) := f.factors a (List.mem_append_right pre ha)
  have base := minRest_primes atlas (List.pairwise_append.mp f.sorted).2.1
    (fun a ha => ⟨(shape a ha).1,floors a ha⟩)
  have val := f.value
  rw [factValue_append_factors] at val
  have positive : 0 < factValue pre := factValue_pos_of_valid (factValid_append_split f.valid).1
  have room : factValue tail ≤ (10^21-1)/factValue pre :=
    (Nat.le_div_iff_mul_le positive).mpr (by rw [Nat.mul_comm,val]; omega)
  have h := extra_tail_twos low (fun a ha => ⟨floors a ha,(shape a ha).1.pos,(shape a ha).2.2⟩)
    (fun a ha => (shape a ha).2.1) base pos room
  rw [Nat.mul_assoc, val, ← eqn, f.sigma_eq, factSigma_append]
  exact Nat.mul_dvd_mul_left _ h

end OMA.WeirdTen
end

section
/- Bound the sum of the exponents beyond the first copy of each prime. -/
open OMA.WeirdSeven OMA.WeirdSeven.PrimeAtlas OMA.WeirdTwelve
namespace OMA.WeirdTen.Window

theorem tail_mass {p : ℕ} (t : List (ℕ × ℕ))
    (shape : ∀ a ∈ t, p ≤ a.1 ∧ 0 < a.2) :
    p ^ (t.map (fun a => a.2-1)).sum * (t.map Prod.fst).prod ≤ factValue t := by
  induction t with
  | nil => simp [factValue]
  | cons a t ih =>
    obtain ⟨q,e⟩ := a
    obtain ⟨hq,he⟩ := shape _ (.head _)
    have tail := ih (fun a ha => shape a (.tail _ ha))
    have head : p^(e-1)*q ≤ q^e := by
      have h := Nat.mul_le_mul_right q (Nat.pow_le_pow_left hq (e-1))
      rwa [←pow_succ, Nat.sub_add_cancel he] at h
    have both := Nat.mul_le_mul head tail
    simpa only [List.map_cons,List.sum_cons,List.prod_cons,pow_add,factValue,
      Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using both

theorem budget {n lo v : ℕ} {pre t : List (ℕ × ℕ)} {ps : List ℕ}
    (f : Actual n (pre++t)) (atlas : Atlas lo v ps) (floor : 2 ≤ lo)
    (floors : ∀ a∈t,lo≤a.1) (cap : n<10^21)
    (pos : 0 < (minRest12 v t.length ps).1) :
    (t.map (fun a => a.2-1)).sum ≤
      Nat.log lo (((10^21-1)/factValue pre)/(minRest12 v t.length ps).1) := by
  have shape (a) (ha : a∈t) := f.factors a (List.mem_append_right pre ha)
  have floorRad := OMA.WeirdTen.minRest_primes atlas (List.pairwise_append.mp f.sorted).2.1
    (fun a ha => ⟨(shape a ha).1,floors a ha⟩)
  have mass := tail_mass (p:=lo) t (fun a ha => ⟨floors a ha,(shape a ha).2.2⟩)
  have val := f.value
  rw [factValue_append_factors] at val
  have bp := factValue_pos_of_valid (factValid_append_split f.valid).1
  have room : factValue t ≤ (10^21-1)/factValue pre :=
    (Nat.le_div_iff_mul_le bp).mpr (by rw [Nat.mul_comm,val]; omega)
  exact Nat.le_log_of_pow_le floor ((Nat.le_div_iff_mul_le pos).mpr
    ((Nat.mul_le_mul_left _ floorRad).trans (mass.trans room)))

end OMA.WeirdTen.Window
end

section
open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.PrimeAtlas OMA.WeirdTwelve OMA.WeirdEleven OMA.WeirdEleven.Replay
namespace OMA.WeirdTen.Narrow
private theorem valid_add {b d : ℕ} {s : Replay.Low} (h : Low.Valid b s)
    (fresh : d ∉ s.ds) (hd : d ∣ b) : Low.Valid b (addOne s d) := by
  unfold addOne
  split
  · exact ⟨(by
      intro z hz
      simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true] at hz
      exact bitsSound_step_raw h.1 fresh z hz.2), List.nodup_cons.mpr ⟨fresh,h.2.1⟩,
      fun j hj => (List.mem_cons.mp hj).elim (fun eq => eq ▸ hd) (h.2.2 j)⟩
  · exact h

private theorem valid_fold {b z : ℕ} (hz : 0 < z) (src : List ℕ) (state : Replay.Low)
    (h : Low.Valid b state) (nd : src.Nodup)
    (fresh : ∀ d ∈ src, d*z ∉ state.ds)
    (div : ∀ d ∈ src, d*z ∣ b) :
    Low.Valid b (src.foldl (fun acc d => addOne acc (d*z)) state) := by
  induction src generalizing state with
  | nil => exact h
  | cons d ds ih =>
    obtain ⟨dnot,dsnd⟩ := List.nodup_cons.mp nd
    apply ih (addOne state (d*z)) (valid_add h (fresh d (by simp)) (div d (by simp))) dsnd
    · intro j hj
      have old := fresh j (List.mem_cons_of_mem d hj)
      have neq : j*z ≠ d*z := fun h => dnot (Nat.eq_of_mul_eq_mul_right hz h ▸ hj)
      unfold addOne
      split
      · exact fun hmem => (List.mem_cons.mp hmem).elim neq old
      · exact old
    · exact fun j hj => div j (List.mem_cons_of_mem d hj)

theorem valid_stages {p b : ℕ} {base : Replay.Low} (hp : 0<p) (hpb : ¬ p∣b)
    (hv : Low.Valid b base) (e : ℕ) : Low.Valid (b * p^e) (stages p base e) := by
  induction e with
  | zero => simpa [stages] using hv
  | succ e ih =>
    rw [stages, addLayer]
    have lift : b * p^e ∣ b * p^(e+1) := Nat.mul_dvd_mul_left b
      (pow_dvd_pow p (by omega))
    apply valid_fold (Nat.pow_pos hp) base.ds _ (ih.mono lift) hv.2.1
    · intro d _ old
      exact next_layer_not_dvd hp hpb (ih.2.2 _ old)
    · intro d hd
      exact Nat.mul_dvd_mul (hv.2.2 d hd) dvd_rfl

theorem valid_extend {p b e : ℕ} {base : Replay.Low} (_hb : 0<b) (hp : p.Prime)
    (hpb : ¬p∣b) (hv : Low.Valid b base) : Low.Valid (b*p^e) (extend p e base) := by
  unfold extend
  split
  · exact hv.mono (dvd_mul_right ..)
  · split
    · next he =>
      apply valid_add (hv.mono (dvd_mul_right ..))
      · exact fun hm => hpb (hv.2.2 p hm)
      · exact (dvd_pow_self p he.2.ne').trans (dvd_mul_left _ _)
    · exact (valid_stages hp.pos hpb hv _).mono
        (Nat.mul_dvd_mul_left _ (pow_dvd_pow p (min_le_left _ _)))

private theorem deficient_of_sigma {b : ℕ} (h : sigma 1 b < 2*b) : b.Deficient := by
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  change b.properDivisors.sum id+b < 2*b at h
  change b.properDivisors.sum id<b
  omega

theorem early_false {n E q e : ℕ} {pre : List (ℕ×ℕ)}
    (f : Actual n (pre++[(q,e)])) (cap : n<10^21) (le : E≤78)
    (eq : sigma 1 n=2*n+E) : early (factValue pre) (factSigma pre) = false := by
  let b := factValue pre
  let s := factSigma pre
  have num : b*q^e=n := by simpa [b,factValue_append_factors,factValue] using f.value
  have sg : s*geom q e=2*(b*q^e)+E := by
    rw [num,←eq,f.sigma_eq,factSigma_append]
    simp [s,factSigma]
  have hp := f.factors (q,e) (List.mem_append_right _ (.head _))
  obtain ⟨vp,_,cop⟩ := factValid_append_split f.valid
  have sEq : sigma 1 b=s := sigmaFact pre vp
  have deficient : s<2*b := f.deficientPrefix (by simp)
  have bp : b.Deficient := deficient_of_sigma (sEq ▸ deficient)
  have cp : b.Coprime q := by
    apply cop.of_dvd_right
    simp only [factValue,mul_one]
    exact dvd_pow_self q hp.2.2.ne'
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp ok
  by_cases one : e=1
  · subst e
    rw [pow_one] at num
    have he : sigma 1 (b*q) = 2*(b*q)+E := by simpa only [num] using eq
    have hh := simple_last_equation hp.1 cp bp he
    rw [sEq] at hh
    have hs : 79 ≤ s%(2*b-s) := Nat.le_of_ble_eq_true h1
    have rem : s%(2*b-s) ≤ E := by
      calc
        _ = (E+(2*b-s)*q)%(2*b-s) := congrArg (· % (2*b-s)) hh.symm
        _ = E%(2*b-s) := Nat.add_mul_mod_self_left ..
        _ ≤ E := Nat.mod_le _ _
    omega
  · have ee : 2≤e := by have := hp.2.2; omega
    have d1 := f.deficientPartial (u:=1) (by omega : 1<e)
    simp only [pow_one] at d1
    have ab : (b*q^e).Abundant := num ▸ f.abundant
    have qval := last_prime_of_deficient_prefix hp.1 cp bp (deficient_of_sigma d1) ab
    rw [sEq] at qval
    change q = s/(2*b-s)+1 at qval
    have bad : 2*b*(q*q)+79 ≤ s*(q*q+q+1) := by
      rw [qval]
      exact Nat.le_of_ble_eq_true h2
    have bound : s*geom q 2 ≤ 2*(b*q^2)+78 := by
      rcases eq_or_lt_of_le ee with same | lt
      · subst e
        rw [sg]
        exact Nat.add_le_add_left le _
      · have hsq : s*geom q 2 < 2*(b*q^2) := (f.partialBounds cap ee (Or.inl lt)).2
        omega
    have g : geom q 2 = q*q+q+1 := by
      simp [geom, Finset.sum_range_succ, pow_two]
      ring
    rw [g, ←Nat.mul_assoc, pow_two] at bound
    omega

end OMA.WeirdTen.Narrow
end

section
/- Guarded variant of the prime-atlas extraction from the existing eleven- and twelve-factor replay. -/
open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.PrimeAtlas OMA.WeirdTwelve
namespace OMA.WeirdTen.Low
theorem guard_extract {n p e : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (cap : n < 10^21) (nonempty : tail ≠ [])
    {lo v : ℕ} {ps : List ℕ} (A : Atlas lo v ps) (low : 2 ≤ lo) (lp : lo ≤ p)
    {guard : Bool} {step : ℕ→ℕ→ℕ→ℕ→List ℕ→Bool}
    (ok : primesGuard v tail.length (factValue pre) (factSigma pre) guard step ps = true) :
    (guard=true ∧ v≤p) ∨ ∃ post, Atlas (p+1) v post ∧
      step p e (factValue pre*p^e) (factSigma pre*geom p e) post = true := by
  have fpd := f.factors (p,e) (List.mem_append_right _ (.head _))
  have sorted := (List.pairwise_append.mp f.sorted).2.1
  have larger := (List.pairwise_cons.mp sorted).1
  have lt49 := exp_lt_49 f cap
  induction ps generalizing lo with
  | nil =>
    have no := f.cut12_false cap A low (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ht
      · exact lp
      · exact lp.trans (larger a ht).le)
    change (cut12 _ _ (minRest12 v (tail.length+1) []).1 (minRest12 v (tail.length+1) []).2 || guard) = true at ok
    change cut12 _ _ (minRest12 v (tail.length+1) []).1 (minRest12 v (tail.length+1) []).2 = false at no
    simp only [no,Bool.false_or] at ok
    refine Or.inl ⟨ok,?_⟩
    by_contra! lt
    exact List.not_mem_nil (A.complete p fpd.1 lp lt)
  | cons q qs ih =>
    have qlo := (A.bounds q (.head _)).1
    have qp : q ≤ p := A.head_le fpd.1 lp
    have no := f.cut12_false cap A low (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ht
      · exact lp
      · exact lp.trans (larger a ht).le)
    change cut12 _ _ (q*(minRest12 v tail.length qs).1) ((q-1)*(minRest12 v tail.length qs).2) = false at no
    simp only [primesGuard,no,Bool.false_or,Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le qp with rfl | lt
    · refine Or.inr ⟨qs,A.tail,?_⟩
      have fs : Actual n ((pre ++ [(q,e)])++tail) := by simpa using f
      have capq := (fs.minRestBounds cap A.tail (by omega) (fun a ha => larger a ha)).1
      simp only [factValue_append_factors,factValue,mul_one] at capq
      have live (i : ℕ) (_hi : 0 < i) (hie : i ≤ e) :
          factValue pre*q^i*(minRest12 v tail.length qs).1  <  10^21 ∧
          factSigma pre*geom q i  <  2*(factValue pre*q^i) := by
        refine ⟨?_, (f.partialBounds cap hie (Or.inr nonempty)).2⟩
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hie))).trans_lt capq
      apply powers12_extract (step:=fun i x y => step q i x y qs) (done:=0) (fuel:=48) fpd.2.2 (by omega) live
      simpa [geom] using ok.1
    · exact ih A.tail (by omega) (by omega) ok.2

end OMA.WeirdTen.Low
end

section
open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.PrimeAtlas OMA.WeirdTwelve OMA.WeirdEleven
namespace OMA.WeirdTen.Low

private theorem pair_ok {b s E p q : ℕ} (hs : 0<s) (pq : p≤q)
    (hsig : s*((p+1)*(q+1))=2*b*(p*q)+E) : badPair b s E (p*q) = false := by
  have z : (2*b*(p*q)+E)/s = (p+1)*(q+1) := by
    rw [←hsig,Nat.mul_div_cancel_left _ hs]
  have reduce : (p+1)*(q+1)-p*q-1 = p+q := by
    rw [show (p+1)*(q+1)=p*q+(p+q)+1 by ring]
    omega
  have qi : p+(q-p)=q := Nat.add_sub_of_le pq
  have de : (p+q)^2 = 4*(p*q)+(q-p)^2 := by
    conv_lhs => rw [←qi]
    conv_rhs => arg 1; rw [←qi]
    ring
  have sq : IsSquare ((p+q)^2-4*(p*q)) := by
    refine ⟨q-p,?_⟩
    rw [de, Nat.add_sub_cancel_left, pow_two]
  simp only [badPair,z,reduce,decide_eq_false_iff_not]
  exact not_or.mpr ⟨by rw [de]; omega,not_not_intro sq⟩

/-- The two exponents must both be one when the cube of their common lower
bound exceeds the largest feasible suffix product. -/
private theorem first_power {F p q a c hi : ℕ} (pp : 0<p) (qq : 0<q)
    (fp : F≤p) (fq : F≤q) (cc : 0<c) (h : p^a*q^c≤hi) (hj : hi<F^3) : a≤1 := by
  by_contra! aa
  have hpow := (Nat.pow_le_pow_left fp 2).trans (Nat.pow_le_pow_right pp aa)
  have hlow := fq.trans (show q≤q^c from
    by simpa only [pow_one] using Nat.pow_le_pow_right qq (show 1≤c by omega))
  have bound := (Nat.mul_le_mul hpow hlow).trans h
  exact (Nat.not_le_of_lt hj) (by simpa only [pow_succ] using bound)

private theorem congruence {x m j k period : ℕ} (d : period ∣ x*m+j)
    (checked : (x*k+1)%period=0) : k*j%period = m%period := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  have a := (ZMod.natCast_eq_zero_iff _ period).mpr d
  have b := (ZMod.natCast_eq_zero_iff _ period).mpr (Nat.dvd_of_mod_eq_zero checked)
  push_cast at a b ⊢
  linear_combination (k:ZMod period)*a - (m:ZMod period)*b

private theorem overflow_pair_bit {b s floor bits p q E : ℕ} (hb : 0<b) (hs : 0<s)
    (fp : floor≤p) (pq : p≤q) (hc : b*(p*q)<10^21) (le : E≤78) (md : E%4=2)
    (hsig : s*((p+1)*(q+1))=2*b*(p*q)+E) (ok : overflow b s floor bits=true) :
    bits.testBit E=true := by
  let g := (2*b).gcd s
  let per := s/g
  let x := 2*b/g
  let hi := (10^21-1)/b
  let k := Replay.negInv x per
  let t := p*q
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ hs
  have gs : g∣s := Nat.gcd_dvd_right _ _
  have gb : g∣2*b := Nat.gcd_dvd_left _ _
  have ds : s∣2*b*t+E := ⟨_,hsig.symm⟩
  have ge : g∣E := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left gb t)).mpr (gs.trans ds)
  have d : per∣x*t+E/g := by
    apply Nat.dvd_of_mul_dvd_mul_left gp
    rw [show g*per=s from Nat.mul_div_cancel' gs,Nat.mul_add,←Nat.mul_assoc,
      show g*x=2*b from Nat.mul_div_cancel' gb,Nat.mul_div_cancel' ge]
    exact ds
  have tlo : floor^2≤t := by simpa only [pow_two] using Nat.mul_le_mul fp (fp.trans pq)
  have thi : t≤hi := (Nat.le_div_iff_mul_le hb).2 (by simpa [t,Nat.mul_comm] using (show b*(p*q)≤10^21-1 by omega))
  change (decide (hi < floor^3 ∧ 0 < per ∧ hi/per < 128 ∧ (x*k+1)%per=0) && _) = true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨_,pp,_,inv⟩,all⟩ := ok
  have index : E/4 ∈ List.range 20 := List.mem_range.mpr (by omega)
  have idx : 4*(E/4)+2=E := by omega
  specialize all (E/4) index
  rw [idx] at all
  change ((bits.testBit E || decide (E%g ≠ 0)) ||
    (List.range (hi/per+1)).all (fun j => decide ((k*(E/g))%per+per*j < floor^2 ∨
      hi < (k*(E/g))%per+per*j) || badPair b s E ((k*(E/g))%per+per*j))) = true at all
  simp only [Nat.mod_eq_zero_of_dvd ge,ne_eq,not_true_eq_false,decide_false,Bool.or_false,
    Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq] at all
  rcases all with bit | rest
  · exact bit
  · have jidx : t/per ∈ List.range (hi/per+1) :=
      List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right thi))
    specialize rest (t/per) jidx
    have res := congruence d inv
    have eq : k*(E/g)%per + per*(t/per) = t := by rw [res]; exact Nat.mod_add_div _ _
    rw [eq] at rest
    rcases rest with (lt | lt) | bad
    · exact (Nat.not_lt_of_ge tlo lt).elim
    · exact (Nat.not_lt_of_ge thi lt).elim
    · exact Bool.noConfusion (bad.symm.trans (pair_ok hs pq hsig))

theorem overflow_bit {n E fl p q a c : ℕ} {pre : List (ℕ×ℕ)} {u : Replay.Low}
    (f : Actual n (pre++[(p,a),(q,c)])) (fp : fl≤p) (cap : n<10^21) (le : E≤78)
    (md : E%4=2) (eq : sigma 1 n=2*n+E)
    (h : overflow (factValue pre) (factSigma pre) fl u.bits=true) : u.bits.testBit E=true := by
  let b := factValue pre
  let s := factSigma pre
  let hi := (10^21-1)/b
  have vp := (factValid_append_split f.valid).1
  have bp : 0<b := factValue_pos_of_valid vp
  have sp : 0<s := by
    change 0<factSigma pre
    rw [←sigmaFact pre vp]
    exact sigma_pos 1 _ bp.ne'
  have hp := f.factors (p,a) (List.mem_append_right _ (by simp))
  have hq := f.factors (q,c) (List.mem_append_right _ (by simp))
  have pq : p<q := (List.pairwise_cons.mp (List.pairwise_append.mp f.sorted).2.1).1 (q,c) (by simp)
  have num : b*(p^a*q^c)=n := by simpa [b,factValue_append_factors,factValue] using f.value
  have lim : p^a*q^c≤hi := (Nat.le_div_iff_mul_le bp).2 (by rw [Nat.mul_comm,num]; omega)
  have cc : hi<fl^3 := by
    change (decide (hi < fl^3 ∧ _ ∧ _ ∧ _) && _) = true at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1
  have exA := first_power hp.1.pos hq.1.pos fp (fp.trans pq.le) hq.2.2 lim cc
  have exC := first_power hq.1.pos hp.1.pos (fp.trans pq.le) fp hp.2.2
    (by simpa only [Nat.mul_comm] using lim) cc
  have A : a=1 := by have := hp.2.2; omega
  have C : c=1 := by have := hq.2.2; omega
  subst a c
  simp only [pow_one] at num
  apply overflow_pair_bit bp sp fp pq.le (num ▸ cap) le md _ h
  rw [Nat.mul_assoc 2 b (p*q),num,←eq,f.sigma_eq,factSigma_append]
  simp [s,factSigma,geom,Finset.sum_range_succ,Nat.add_comm]

end OMA.WeirdTen.Low
end

section
open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.PrimeAtlas OMA.WeirdTwelve OMA.WeirdEleven OMA.WeirdEleven.Replay
namespace OMA.WeirdTen.Rapid
private theorem within_residue {m period lo hi r : ℕ} (hp : 0 < period)
    (hl : lo ≤ m) (hh : m ≤ hi) (hr : r = m%period) :
    residueOut period lo hi r = false := by
  subst r
  have hq : m%period + m/period*period = m := by
    rw [Nat.mul_comm]
    exact Nat.mod_add_div _ _
  have hmul : (m/period)*period ≤ hi - m%period := by omega
  have hdiv := (Nat.le_div_iff_mul_le hp).mpr hmul
  have hlast := Nat.mul_le_mul_right period hdiv
  have first : m%period ≤ hi := by omega
  have second : lo ≤ m%period + (hi-m%period)/period*period := by omega
  change (!(Nat.ble (m%period) hi) ||
    !(Nat.ble lo (m%period + (hi-m%period)/period*period))) = false
  rw [Nat.ble_eq_true_of_le first, Nat.ble_eq_true_of_le second]
  rfl

private theorem linear_branch_residue {x m h k period : ℕ}
    (hleft : period ∣ x*m+h) (hinv : (x*k+1)%period=0) :
    k*h % period = m % period := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  have l := (ZMod.natCast_eq_zero_iff _ period).mpr hleft
  have r := (ZMod.natCast_eq_zero_iff _ period).mpr (Nat.dvd_of_mod_eq_zero hinv)
  push_cast at l r ⊢
  linear_combination (k : ZMod period)*l - (m : ZMod period)*r

/-- If s divides a₀*m+E, two consecutive Euclidean remainders a,b carry
coefficients u,v with s = b*u + a*v. In particular, the next positive-side
remainder r is paired with k > 0 such that b*k ≤ s and s divides r*m+k*E.
For 2*hi*r ≤ s and b > 156 the latter number is strictly between 0 and s. -/
private theorem gap_false {m E s limit hi : ℕ}
    (hm : m ≤ hi) (he : 0 < E) (le : E ≤ 78) (lim : 2*hi*limit ≤ s)
    (fuel a b u v : ℕ) (hp : 0 < u) (det : b*u+a*v = s)
    (left : (a : ZMod s)*m + u*E = 0) (right : (b : ZMod s)*m = v*E) :
    gap limit fuel a b = false := by
  induction fuel generalizing a b u v with
  | zero => rfl
  | succ fuel ih =>
    let r := a%b
    let k := u+(a/b)*v
    have pos : 0 < k := Nat.lt_of_lt_of_le hp (Nat.le_add_right ..)
    have step : b*k+r*v = s := by
      calc
        _ = b*u+(a%b+b*(a/b))*v := by unfold k r; ring
        _ = s := by rw [Nat.mod_add_div, det]
    have rel : (r : ZMod s)*m + k*E = 0 := by
      have z := congrArg (Nat.cast : ℕ → ZMod s) (Nat.mod_add_div a b)
      unfold k r
      push_cast at z ⊢
      linear_combination left + (m : ZMod s)*z - ((a/b : ℕ) : ZMod s)*right
    change cond (Nat.ble r limit) (!(Nat.ble b 156)) (gap limit fuel r (b%r)) = false
    by_cases small : r ≤ limit
    · rw [Nat.ble_eq_true_of_le small]
      have close : b ≤ 156 := by
        by_contra! large
        have dv : s ∣ r*m+k*E := by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          push_cast
          exact rel
        have nonzero : 0 < r*m+k*E := by have := Nat.mul_pos pos he; omega
        have first : 2*(r*m) ≤ s := by
          calc
            _ = 2*m*r := by ring
            _ ≤ 2*hi*limit := Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) small
            _ ≤ s := lim
        have second : 2*(k*E) < s := by
          calc
            _ = 2*E*k := by ring
            _ < b*k := Nat.mul_lt_mul_of_pos_right (by omega) pos
            _ ≤ s := by omega
        have := Nat.le_of_dvd nonzero dv
        omega
      rw [Nat.ble_eq_true_of_le close]
      rfl
    · rw [Bool.eq_false_iff.mpr (mt Nat.le_of_ble_eq_true small)]
      let t := v+(b/r)*k
      have step' : b%r*k+r*t = s := by
        calc
          _ = (b%r+r*(b/r))*k+r*v := by unfold t; ring
          _ = s := by rw [Nat.mod_add_div, step]
      have rel' : ((b%r : ℕ) : ZMod s)*m = t*E := by
        have z := congrArg (Nat.cast : ℕ → ZMod s) (Nat.mod_add_div b r)
        unfold t
        push_cast at z ⊢
        linear_combination right + (m : ZMod s)*z - ((b/r : ℕ) : ZMod s)*rel
      exact ih r (b%r) k t pos step' rel rel'

/-- A branch closed by scanning all feasible excesses and their congruence classes
already has a subset-sum bit for the actual excess. -/
theorem closed_bits {b s m E lo : ℕ} {low : Replay.Low} (hb : 0 < b) (hs : 0 < s)
    (hdiv : s ∣ 2 * b * m + E) (hl : lo ≤ m) (hc : b * m < 10^21) (hE : E ≤ 78)
    (hmod : E % 4 = 2) (hm : 0 < E) (h : closed b s lo low = true) :
    low.bits.testBit E = true := by
  let g := Nat.gcd (2*b) s
  let period := s/g
  let x := 2*b/g
  let hi := (10^21-1)/b
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hs
  have gs : g ∣ s := Nat.gcd_dvd_right _ _
  have gb : g ∣ 2*b := Nat.gcd_dvd_left _ _
  have ge : g ∣ E := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left gb m)).mpr
    (gs.trans hdiv)
  obtain ⟨j,hj⟩ := ge
  have jpos : 0 < j := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, mul_zero] at hj
    exact hm.ne' hj
  have jbound : j ≤ 78/g := (Nat.le_div_iff_mul_le hg).mpr (by simpa [hj, Nat.mul_comm] using hE)
  have sg : g*period = s := Nat.mul_div_cancel' gs
  have bg : g*x = 2*b := Nat.mul_div_cancel' gb
  have pm : 0 < period := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, mul_zero] at sg
    exact hs.ne sg
  have maxm : m ≤ hi := (Nat.le_div_iff_mul_le hb).mpr <| by
    rw [Nat.mul_comm]
    omega
  have div' : period ∣ x*m+j := by
    have d : g*period ∣ g*(x*m+j) := by
      rw [sg, Nat.mul_add, ← Nat.mul_assoc, bg, ← hj]
      exact hdiv
    exact Nat.dvd_of_mul_dvd_mul_left hg d
  have gu : g ≤ 78 := (Nat.le_mul_of_pos_right g jpos).trans (hj ▸ hE)
  obtain ⟨hits,mem⟩ := gate_hits hg gu jbound (hj ▸ hmod)
  have bits_at (z : ℕ) (hz : z &&& (gate g).mask = (gate g).mask) :
      z.testBit (g*j) = true := by
    have h' := congrArg (fun n : ℕ => n.testBit (g*j)) hz
    simpa only [Nat.testBit_and,hits,Bool.and_true] using h'
  simp only [closed, Bool.or_eq_true] at h
  rcases h with large | covered | gapHit | rest
  · change (!(Nat.ble g 78)) = true at large
    rw [Nat.ble_eq_true_of_le gu] at large
    contradiction
  · exact hj ▸ bits_at low.bits (Nat.eq_of_beq_eq_true covered)
  · have hit := (Bool.and_eq_true_iff.mp gapHit).2
    have first : ((2*b : ℕ) : ZMod s)*m + (1 : ℕ)*E = 0 := by
      have eq := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
      push_cast at eq ⊢
      simpa only [one_mul] using eq
    have bound : 2*hi*(s/(2*hi)) ≤ s := Nat.mul_div_le _ _
    have no := gap_false maxm hm hE bound 24 (2*b) s 1 0 (by decide) (by simp)
      first (by simp)
    exact (Bool.false_ne_true (no.symm.trans hit)).elim
  · obtain ⟨_,pass⟩ := Bool.and_eq_true_iff.mp rest
    obtain ⟨hinv,passed⟩ := Bool.and_eq_true_iff.mp pass
    let k := Replay.negInv x period
    have good : (x*k+1)%period=0 := Nat.eq_of_beq_eq_true hinv
    have actual := linear_branch_residue div' good
    rw [Bool.cond_eq_ite] at passed
    split at passed
    · rename_i cover
      by_cases one : j=1
      · subst j
        simp only [mul_one] at actual
        have no := within_residue pm hl maxm actual
        change residueOut period lo hi (k%period)=true at passed
        exact (Bool.false_ne_true (no.symm.trans passed)).elim
      · have b' := bits_at (low.bits ||| (1 <<< g)) (Nat.eq_of_beq_eq_true cover)
        have diff : g ≠ g*j := by
          have hlt := Nat.mul_lt_mul_of_pos_left (by omega : 1<j) hg
          simpa using hlt.ne
        rw [hj]
        simpa [Nat.testBit_or,Nat.shiftLeft_eq,diff] using b'
    · have got := List.all_eq_true.mp passed j mem
      have no := within_residue pm hl maxm actual
      change (low.bits.testBit (g*j) || residueOut period lo hi ((k*j)%period)) = true at got
      simpa only [no,Bool.or_false,hj] using got

end OMA.WeirdTen.Rapid
end

section
open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.PrimeAtlas OMA.WeirdTwelve OMA.WeirdEleven OMA.WeirdEleven.Replay
namespace OMA.WeirdTen.Combo
open OMA.WeirdTen.Narrow (valid_extend extend)
open OMA.WeirdTen.Low (guard_extract overflow_bit)

private theorem headAtlas {lo v : ℕ} {ps : List ℕ} (h : Atlas lo v ps) :
    lo ≤ ps.headD v ∧ Atlas (ps.headD v) v ps := by
  cases ps with
  | nil =>
    change lo ≤ v ∧ Atlas v v []
    exact ⟨h.le_sentinel, le_refl _, fun q _ hq hlt => (Nat.not_lt_of_ge hq hlt).elim, h.sorted, by simp⟩
  | cons p t =>
    have pb := h.bounds p (.head _)
    refine ⟨pb.1, pb.2.le, fun q prime hq => h.complete q prime (pb.1.trans hq), h.sorted, ?_⟩
    intro q hq
    refine ⟨?_, (h.bounds q hq).2⟩
    rcases List.mem_cons.mp hq with rfl | ht
    · exact le_refl _
    · exact ((List.pairwise_cons.mp h.sorted).1 q ht).le

private theorem branch_bits {test : Test} (htest : Sound test)
    {n E lo v : ℕ} {pre tail : List (ℕ×ℕ)} {low : Replay.Low} {ps : List ℕ}
    (cap : n<10^21) (small : E≤78) (modfour : E%4=2) (pos : 0<E)
    (eqn : sigma 1 n=2*n+E) (f : Actual n (pre++tail)) (ne : tail≠[])
    (atlas : Atlas lo v ps) (floor : 2≤lo) (floors : ∀ a∈tail, lo≤a.1)
    (ok : (Rapid.closed (factValue pre) (factSigma pre) (minRest12 v tail.length ps).1 low ||
      OMA.WeirdMean.cut78 (factValue pre) (factSigma pre) (minRest12 v tail.length ps).1
        ((10^21-1)/factValue pre) tail.length ||
      (decide (0 < (minRest12 v tail.length ps).1) &&
        window test tail.length (factValue pre) (factSigma pre) (minRest12 v tail.length ps).1
          (ps.headD v) low)) = true) : low.bits.testBit E = true := by
  have valid := (factValid_append_split f.valid).1
  have bp := factValue_pos_of_valid valid
  have sp : 0 < factSigma pre := (sigmaFact pre valid) ▸ sigma_pos 1 _ bp.ne'
  have val := f.value
  rw [factValue_append_factors] at val
  have room : factValue tail ≤ (10^21-1)/factValue pre :=
    (Nat.le_div_iff_mul_le bp).mpr (by rw [Nat.mul_comm, val]; omega)
  have scale : factSigma pre * factSigma tail = 2 * factValue pre * factValue tail + E := by
    rw [Nat.mul_assoc,val,← eqn,f.sigma_eq,factSigma_append]
  have lb := f.minRest_le atlas floor floors
  have shape (a) (ha : a∈tail) := f.factors a (List.mem_append_right pre ha)
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with (plain | mean) | ⟨positive,win⟩
  · have dvd : factSigma pre ∣ 2 * factValue pre * factValue tail + E :=
      ⟨_,scale.symm⟩
    exact Rapid.closed_bits bp sp dvd lb (val ▸ cap) small modfour pos plain
  · exact (OMA.WeirdMean.cut78_sound tail (fun a ha => ⟨(shape a ha).1.pos,(shape a ha).2.2⟩)
      (f.deficientPrefix ne).le small lb room mean scale).elim
  · obtain ⟨head,atlas'⟩ := headAtlas atlas
    have atHead (a) (ha : a∈tail) := atlas.head_le (shape a ha).1 (floors a ha)
    have expBound := Window.budget f atlas' (floor.trans head) atHead cap positive
    have dv := suffix_modulus f atlas' (floor.trans head) atHead cap eqn positive
    have good := htest _ _ tail (fun a ha => ⟨(shape a ha).1,atHead a ha,(shape a ha).2.2⟩) expBound
    have quotient : (2 * factValue pre * factValue tail + E) / factSigma pre = factSigma tail := by
      rw [← scale, Nat.mul_div_cancel_left _ sp]
    unfold window at win
    apply Window.cut_bits bp (Nat.mul_pos sp (Nat.two_pow_pos _)) dv lb (val ▸ cap) small modfour pos _ win
    simpa only [quotient] using good

private theorem bit_gives_pseudo {n E : ℕ} {pre tail : List (ℕ×ℕ)} {low : Replay.Low}
    (f : Actual n (pre++tail)) (ne : tail≠[]) (vec : Replay.Low.Valid (factValue pre) low)
    (eqn : sigma 1 n=2*n+E) (bit : low.bits.testBit E=true) : n.Pseudoperfect := by
  obtain ⟨hp,ht,_⟩ := factValid_append_split f.valid
  have bp := factValue_pos_of_valid hp
  have val := f.value
  rw [factValue_append_factors] at val
  have mp := factValue_one_lt_of_nonempty ht
    (fun a ha => (f.factors a (List.mem_append_right pre ha)).2.2) ne
  exact vec.pseudo bp ⟨_,val.symm⟩ (val ▸ (by simpa using Nat.mul_lt_mul_of_pos_left mp bp)) eqn bit

theorem run_sound {test : Test} (htest : Sound test) {n E v : ℕ} (cap : n<10^21) (small : E≤78)
    (modfour : E%4=2) (pos : 0<E) (eqn : sigma 1 n=2*n+E)
    (r : ℕ) {pre tail : List (ℕ×ℕ)} {lo : ℕ} {low : Replay.Low} {ps : List ℕ}
    (len : tail.length=r) (f : Actual n (pre++tail))
    (vec : Replay.Low.Valid (factValue pre) low)
    (atlas : Atlas lo v ps) (floor : 2≤lo) (floors : ∀ a∈tail, lo≤a.1)
    (ok : run test v r (factValue pre) (factSigma pre) low ps = true) : n.Pseudoperfect := by
  induction r generalizing pre tail lo low ps with
  | zero => simp [run] at ok
  | succ r ih =>
    have ne : tail≠[] := by rintro rfl; simp at len
    have no := f.cut12_false cap atlas floor floors
    rw [len] at no
    simp only [run, no, Bool.or_false] at ok
    split at ok
    · rename_i testLast
      obtain ⟨zr, hit⟩ := Bool.and_eq_true_iff.mp testLast
      have z : r=0 := Nat.eq_of_beq_eq_true zr
      subst r
      obtain ⟨⟨q,e⟩,rfl⟩ := List.length_eq_one_iff.mp len
      exact (Bool.false_ne_true ((Narrow.early_false f cap small eqn).symm.trans hit)).elim
    split at ok
    · rename_i closed
      apply bit_gives_pseudo f ne vec eqn
      exact branch_bits htest cap small modfour pos eqn f ne atlas floor floors (len ▸ closed)
    · by_cases zero : r=0
      · subst r
        simp at ok
      · simp only [if_neg zero] at ok
        cases tail with
        | nil => contradiction
        | cons a t =>
          obtain ⟨p,e⟩ := a
          have tlen : t.length=r := by simpa using len
          have nt : t≠[] := by rintro rfl; simp_all
          let step := fun p e x y post => run test v r x y (extend p e low) post
          have finish (post : List ℕ) (a' : Atlas (p+1) v post)
              (check : step p e (factValue pre*p^e) (factSigma pre*geom p e) post = true) :
              n.Pseudoperfect := by
            let pre' := pre++[(p,e)]
            have f' : Actual n (pre'++t) := by simpa [pre'] using f
            obtain ⟨vp, _, cop⟩ := factValid_append_split f.valid
            have hp := f.factors (p,e) (List.mem_append_right pre (.head _))
            have pd : p ∣ factValue ((p,e)::t) :=
              (dvd_pow_self p hp.2.2.ne').trans (dvd_mul_right ..)
            have fresh := hp.1.coprime_iff_not_dvd.mp (cop.of_dvd_right pd).symm
            have next := valid_extend (e:=e) (factValue_pos_of_valid vp) hp.1 fresh vec
            have larger := (List.pairwise_cons.mp (List.pairwise_append.mp f.sorted).2.1).1
            refine ih (low:=extend p e low) tlen f' ?_ a'
              (by have := hp.1.two_le; omega) (fun a ha => larger a ha) ?_
            · simpa [pre',factValue_append_factors,factValue] using next
            · simpa [pre',step,factValue_append_factors,factSigma_append,factValue,factSigma] using check
          by_cases one : r=1
          · simp only [if_pos one] at ok
            have ts : t.length=1 := tlen.trans one
            rw [←ts] at ok
            rcases guard_extract f cap nt atlas floor (floors _ (.head _)) ok with outside | inner
            · obtain ⟨⟨q,c⟩,rfl⟩ := List.length_eq_one_iff.mp ts
              exact bit_gives_pseudo f ne vec eqn (overflow_bit f outside.2 cap small modfour eqn outside.1)
            · obtain ⟨post,atls,ch⟩ := inner
              exact finish post atls ch
          · simp only [if_neg one] at ok
            rw [←tlen] at ok
            obtain ⟨post,atls,ch⟩ := f.primes12_extract cap nt atlas floor (floors _ (.head _)) ok
            exact finish post atls (by simpa [step,tlen] using ch)

end OMA.WeirdTen.Combo
end

section
namespace OMA.WeirdTen.PairTab

/-- Seven exponent budgets per row. Each field contains the M² attainable-pair bits.
The initial row and closure of every transition are checked below. -/
def table (M r v : Nat) : Nat :=
  let i := Nat.add (Nat.mul r 7) v
  if Nat.beq M 9 then
    Nat.land (Nat.shiftRight 0x49ff80093ff00127fe0024ffc0049ff80093ff00127fe0024ffc0049ff80093ef00126fe0024ff4004977800935f00127f2002498c00492a80093c10012406002484400494080093ff00127fe0024ffc0049ff80093ff00127fe0024ffc0049ff80093ff00127f60024bfc0049ef80093eb00124fe0024f74004954800920f00126320024884004902800930100127fe0024ffc0049ff80093ff00127fe0024ffc0049ff80093ff00127fe0024ff40049f7800937f00127f20024bbc0049af80093c100124c60024954004940800920300124220024ffc0049ff80093ff00127fe0024ffc0049ff80093ff00127fe0024ffc0049ef80093fb00125fe0024f740049f5800927f00126320024aa40049078009301001244200248140049ff80093ff00127fe0024ffc0049ff80093ff00127fe0024ffc0049ff800937f00127fa0024fbc0049af80093f900125de00249540049e0800926300124220024a0400490180093ff00127fe0024ffc0049ff80093ff00127fe0024ffc0049ff80093ff00125fe0024f7c0049fd800927f00127ba0024fac004907800931900125520024814004980800922100127fe0024ffc0049ff80093ff00127fe0024ffc0049ff80093ff00127fe0024fbc0049bf80093fd00125de0024d7c0049fc800926300124aa0024f04004901800921100125020024ffc0049ff80093ff00127fe0024ffc0049ff80093ff00127fe0024ffc0049fd80092ff00127be0024fac00493f80093dd0012552002483c00498c8009221001240a0024c040049ff80093ff00127fe0024ff40049f780093ff00127fa0024fbc0049ff80093f900125de0024d7c0049fc80092ef00126be0024f0400493180092550012502002480c004908800937c00107d80004ff80049ae00083e800025fc0024d700041f4000127e001263800206a000081f00093180010150000407800018c00080a8000201c0000c000040100001004000000000000000000010000000000000000000080000000000000000000400000000000000000002000000000000000000010000000000000000000080000000000000000000400 (Nat.mul i 81)) 2417851639229258349412351
  else
    Nat.land (Nat.shiftRight 0x1000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000101000000010000010100000001000001010000000100000101000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000001010000111100000101000011110000010100001111000001010000111100000001000001010000000100000101000000010000010100000001000001010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000101000055110000111100005511000001010000115500001111000011550000010100001111000001010000111100000101000011110000010100001111000000010000010100000001000001010000000100000101000000010000010100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000010100005511000011110000f5b100000101000011550000111100001b5f0000010100005511000011110000551100000101000011550000111100001155000001010000111100000101000011110000010100001111000001010000111100000001000001010000000100000101000000010000010100000001000001010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000010100005555000011110000f5f500000101000055550000111100005f5f0000010100005511000011110000f5b100000101000011550000111100001b5f000001010000551100001111000055110000010100001155000011110000115500000101000011110000010100001111000001010000111100000101000011110000000100000101000000010000010100000001000001010000000100000101000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000010100005555000011110000ffff0000010100005555000011110000ffff0000010100005555000011110000f5f500000101000055550000111100005f5f0000010100005511000011110000f5b100000101000011550000111100001b5f00000101000055110000111100005511000001010000115500001111000011550000010100001111000001010000111100000101000011110000010100001111000000010000010100000001000001010000000100000101000000010000010100000001000000010000000100000001000000010000000100000001000000010000010100005555000011110000ffff0000010100005555000011110000ffff0000010100005555000011110000ffff0000010100005555000011110000ffff0000010100005555000011110000f5f500000101000055550000111100005f5f0000010100005511000011110000f5b100000101000011550000111100001b5f0000010100005511000011110000551100000101000011550000111100001155000001010000111100000101000011110000010100001111000001010000111100000001000001010000000100000101000000010000010100000001000001010000010100005555000011110000ffff0000010100005555000011110000ffff0000010100005555000011110000ffff0000010100005555000011110000ffff0000010100005551000011110000ffbf0000010100005155000011110000bfff0000010100005551000011110000f5b500000101000051550000111100001f5f0000010100005501000011110000e5b100000101000011450000111100000b5f000001010000540100001111000044110000010100001045000011110000005500000101000010010000010100000011000001010000100100000101000000110000000100005500000011110000edb80000010100001144000011110000abfe0000000100005400000011100000ecb80000010100001044000011100000aafe0000000100005400000011100000e4b000000101000010440000111000002a7e0000000100005000000011000000a4b000000101000010400000011000002a3e0000000100005000000011000000a4b000000101000010400000011000000a1e0000000100004000000010000000a4a000000100000000400000001000000a0e000000010000400000001000000004000000010000000040000000100000000400000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000020000 (Nat.mul i 256)) 115792089237316195423570985008687907853269984665640564039457584007913129639935

def allowed (M r v x y : Nat) : Bool :=
  decide (10 < r ∨ 6 < v) || (table M r v).testBit ((x%M)*M + y%M)

end OMA.WeirdTen.PairTab
end

section
/- Local divisor-sum pairs modulo nine and sixteen. -/
namespace OMA.WeirdTen.Window

def pairTests (floor r extra x y : Nat) : Bool :=
  (if 9 < floor then PairTab.allowed 9 r extra x y else true) &&
  (if 16 < floor then PairTab.allowed 16 r extra x y else true)

end OMA.WeirdTen.Window
end

section
namespace OMA.WeirdTen.PairTab

def geomFast (p : Nat) : Nat → Nat
  | 0 => 1
  | e+1 => geomFast p e*p + 1

def mapped (M pow geo i : Nat) : Nat :=
  ((i/M)*pow%M)*M + (i%M)*geo%M

/-- Eight binary decisions suggest a bit in the tables of at most 256 bits. -/
def lastBit (bits : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun lo => lo)
    (fun j more lo =>
       let mid := Nat.add lo (Nat.shiftLeft 1 j)
       more (cond (Nat.beq (Nat.shiftRight bits mid) 0) lo mid)) 8 0

/-- Check one image bit, remove that input bit, and require all input bits
to have disappeared when the fuel runs out. Even the choice of bit needs no
correctness assumption. -/
def scanImage (M pow geo after : ℕ) : ℕ → ℕ → Bool
  | 0, bits => Nat.beq bits 0
  | fuel+1, bits =>
    Nat.beq bits 0 ||
      (let j := lastBit bits
       after.testBit (mapped M pow geo j) &&
         scanImage M pow geo after fuel (bits ^^^ (1 <<< j)))

def imageOK (M pow geo before after : Nat) : Bool :=
  scanImage M pow geo after (M*M) before

def rowOK (M r v : Nat) : Bool :=
  let after := table M (r+1) v
  (List.range M).all fun a =>
    !(a.gcd M == 1) || (List.range (v+1)).all fun j =>
      imageOK M (a^(j+1)%M) (geomFast a (j+1)%M) (table M r (v-j)) after

end OMA.WeirdTen.PairTab
end

section
namespace OMA.WeirdTen.PairTab

set_option maxRecDepth 20000 in
def row_9_0 : PLift ((List.range 7).all (rowOK 9 0) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
def row_9_1 : PLift ((List.range 7).all (rowOK 9 1) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
def row_9_2 : PLift ((List.range 7).all (rowOK 9 2) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
def row_9_3 : PLift ((List.range 7).all (rowOK 9 3) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
def row_9_4 : PLift ((List.range 7).all (rowOK 9 4) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
def row_9_5 : PLift ((List.range 7).all (rowOK 9 5) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
def row_9_6 : PLift ((List.range 7).all (rowOK 9 6) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
def row_9_7 : PLift ((List.range 7).all (rowOK 9 7) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
def row_9_8 : PLift ((List.range 7).all (rowOK 9 8) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
def row_9_9 : PLift ((List.range 7).all (rowOK 9 9) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
def row_16_0 : PLift ((List.range 7).all (rowOK 16 0) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
def row_16_1 : PLift ((List.range 7).all (rowOK 16 1) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
def row_16_2 : PLift ((List.range 7).all (rowOK 16 2) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
def row_16_3 : PLift ((List.range 7).all (rowOK 16 3) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
def row_16_4 : PLift ((List.range 7).all (rowOK 16 4) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
def row_16_5 : PLift ((List.range 7).all (rowOK 16 5) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
def row_16_6 : PLift ((List.range 7).all (rowOK 16 6) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
def row_16_7 : PLift ((List.range 7).all (rowOK 16 7) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
def row_16_8 : PLift ((List.range 7).all (rowOK 16 8) = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 20000 in
def row_16_9 : PLift ((List.range 7).all (rowOK 16 9) = true) := ⟨by decide +kernel⟩

end OMA.WeirdTen.PairTab
end

section
open OMA.WeirdSeven
namespace OMA.WeirdTen.PairTab

theorem geomFast_eq (p e : ℕ) : geomFast p e = geom p e := by
  induction e with
  | zero => simp [geom,geomFast]
  | succ e ih =>
    rw [geomFast,ih]
    symm
    unfold geom
    rw [geom_sum_succ,Nat.mul_comm p]

private theorem scanImage_sound {M pow geo after fuel bits i : ℕ}
    (ok : scanImage M pow geo after fuel bits = true) (hit : bits.testBit i = true) :
    after.testBit (mapped M pow geo i) = true := by
  induction fuel generalizing bits with
  | zero =>
    rw [scanImage, Nat.beq_eq] at ok
    simp [ok] at hit
  | succ fuel ih =>
    rw [scanImage, Bool.or_eq_true, Nat.beq_eq] at ok
    rcases ok with rfl | step
    · simp at hit
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp step
    by_cases same : lastBit bits = i
    · exact same ▸ first
    · apply ih rest
      simp [Nat.testBit_xor, Nat.shiftLeft_eq, same, hit]

theorem rowOK_step {M r v a j x y : ℕ} (hM : 0<M) (h : rowOK M r v = true) (ha : a<M)
    (unit : a.Coprime M) (hj : j≤v) (hy : y<M)
    (inside : (table M r (v-j)).testBit (x*M+y)=true) :
    (table M (r+1) v).testBit (((x*(a^(j+1)%M))%M)*M + y*(geom a (j+1)%M)%M)=true := by
  unfold rowOK at h
  have h1 : _ := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  change ((!(a.gcd M == 1)) || _) = true at h1
  have gcd : a.gcd M=1 := unit
  simp only [gcd,beq_self_eq_true,Bool.not_true,Bool.false_or] at h1
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr (by omega))
  have h3 := scanImage_sound h2 inside
  have div : (x*M+y)/M=x := by
    rw [Nat.mul_comm x M,Nat.mul_add_div hM,Nat.div_eq_of_lt hy,Nat.add_zero]
  have mod' : (x*M+y)%M=y := by simp [Nat.add_mod,Nat.mod_eq_of_lt hy]
  simpa only [mapped,div,mod',geomFast_eq] using h3

end OMA.WeirdTen.PairTab
end

section
namespace OMA.WeirdTen.PairTab

private theorem rows_9 (r v : ℕ) (hr : r<10) (hv : v≤6) : rowOK 9 r v = true := by
  have mem : v ∈ List.range 7 := List.mem_range.mpr (by omega)
  interval_cases r
  · exact List.all_eq_true.mp row_9_0.down v mem
  · exact List.all_eq_true.mp row_9_1.down v mem
  · exact List.all_eq_true.mp row_9_2.down v mem
  · exact List.all_eq_true.mp row_9_3.down v mem
  · exact List.all_eq_true.mp row_9_4.down v mem
  · exact List.all_eq_true.mp row_9_5.down v mem
  · exact List.all_eq_true.mp row_9_6.down v mem
  · exact List.all_eq_true.mp row_9_7.down v mem
  · exact List.all_eq_true.mp row_9_8.down v mem
  · exact List.all_eq_true.mp row_9_9.down v mem

private theorem rows_16 (r v : ℕ) (hr : r<10) (hv : v≤6) : rowOK 16 r v = true := by
  have mem : v ∈ List.range 7 := List.mem_range.mpr (by omega)
  interval_cases r
  · exact List.all_eq_true.mp row_16_0.down v mem
  · exact List.all_eq_true.mp row_16_1.down v mem
  · exact List.all_eq_true.mp row_16_2.down v mem
  · exact List.all_eq_true.mp row_16_3.down v mem
  · exact List.all_eq_true.mp row_16_4.down v mem
  · exact List.all_eq_true.mp row_16_5.down v mem
  · exact List.all_eq_true.mp row_16_6.down v mem
  · exact List.all_eq_true.mp row_16_7.down v mem
  · exact List.all_eq_true.mp row_16_8.down v mem
  · exact List.all_eq_true.mp row_16_9.down v mem

theorem rows_checked {M r v : ℕ} (hm : M=9 ∨ M=16) (hr : r<10) (hv : v≤6) : rowOK M r v=true := by
  rcases hm with rfl | rfl
  · exact rows_9 r v hr hv
  · exact rows_16 r v hr hv

private theorem initial_checked_9 : (List.range 7).all (fun v => (table 9 0 v).testBit 10)=true := by decide +kernel
private theorem initial_checked_16 : (List.range 7).all (fun v => (table 16 0 v).testBit 17)=true := by decide +kernel

theorem initial_checked {M v : ℕ} (hm : M=9 ∨ M=16) (hv : v≤6) :
    (table M 0 v).testBit ((1%M)*M+1%M)=true := by
  have mem : v ∈ List.range 7 := List.mem_range.mpr (by omega)
  rcases hm with rfl | rfl
  · exact List.all_eq_true.mp initial_checked_9 v mem
  · exact List.all_eq_true.mp initial_checked_16 v mem

end OMA.WeirdTen.PairTab
end

section
namespace OMA.WeirdPair
open OMA.WeirdSeven

private theorem geom_step (q e : ℕ) : geom q (e+1)=geom q e+q^(e+1) := by
  exact Finset.sum_range_succ (fun j => q^j) (e+1)

theorem geom_mod (q M e : ℕ) : geom (q%M) e % M = geom q e % M := by
  change geom (q%M) e ≡ geom q e [MOD M]
  induction e with
  | zero => simp [geom]; rfl
  | succ e ih =>
    rw [geom_step,geom_step]
    exact ih.add ((Nat.mod_modEq q M).pow _)

theorem coprime_mod {q M : ℕ} (hp : q.Prime) (lt : M<q) (pos : 0<M) :
    (q%M).Coprime M := by
  change (q%M).gcd M=1
  rw [←Nat.gcd_rec M q,Nat.gcd_comm M q]
  exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos lt)

end OMA.WeirdPair
end

section
open OMA.WeirdSeven
namespace OMA.WeirdTen.PairTab

private theorem tail_test {M : ℕ} (hm : M=9 ∨ M=16) (fs : List (ℕ×ℕ)) (v : ℕ)
    (hf : ∀ a∈fs, a.1.Prime ∧ M<a.1 ∧ 0<a.2)
    (hv : (fs.map (fun a => a.2-1)).sum≤v) (rows : fs.length≤10) (budget : v≤6) :
    (table M fs.length v).testBit ((factValue fs%M)*M+factSigma fs%M)=true := by
  have mp : 0<M := by rcases hm with rfl | rfl <;> decide
  induction fs generalizing v with
  | nil => exact initial_checked hm budget
  | cons a fs ih =>
    rcases a with ⟨p,e⟩
    obtain ⟨prime,large,hpos⟩ := hf (p,e) (.head _)
    let j := e-1
    have eq : e=j+1 := by dsimp [j]; omega
    have sz : j + (fs.map (fun a => a.2-1)).sum ≤ v := hv
    have jv : j≤v := by omega
    have rlt : fs.length<10 := by simp only [List.length_cons] at rows; omega
    have hsub := ih (v-j) (fun a ha => hf a (.tail _ ha)) (by omega) rlt.le (by omega)
    have x := rowOK_step mp (rows_checked hm rlt budget) (Nat.mod_lt p mp)
      (OMA.WeirdPair.coprime_mod prime large mp) jv
      (Nat.mod_lt (factSigma fs) mp) hsub
    have power : (p%M)^(j+1)%M=p^e%M := by
      rw [←eq]
      exact (Nat.pow_mod p e M).symm
    have geo : geom (p%M) (j+1)%M=geom p e%M := by rw [←eq,OMA.WeirdPair.geom_mod]
    rw [power,geo, ←Nat.mul_mod, ←Nat.mul_mod] at x
    simpa only [factValue,factSigma,List.length_cons,Nat.mul_comm (factValue fs),
      Nat.mul_comm (factSigma fs)] using x

theorem allowed_actual (M v : ℕ) (fs : List (ℕ×ℕ)) (hm : M=9 ∨ M=16)
    (hf : ∀ a∈fs, a.1.Prime ∧ M<a.1 ∧ 0<a.2)
    (hv : (fs.map (fun a => a.2-1)).sum≤v) :
    allowed M fs.length v (factValue fs) (factSigma fs)=true := by
  by_cases hor : 10<fs.length ∨ 6<v
  · simp [allowed,hor]
  · simp only [allowed,hor,decide_false,Bool.false_or]
    exact tail_test hm fs v hf hv (by omega) (by omega)
end OMA.WeirdTen.PairTab
end

section
/- The two modular tests contain every tail that occurs in the ordered prime factorization. -/
namespace OMA.WeirdTen.Window

theorem pairTests_sound : Combo.Sound pairTests := by
  intro floor extra tail factors mass
  simp only [pairTests,Bool.and_eq_true]
  constructor
  · split
    · rename_i h
      exact PairTab.allowed_actual 9 extra tail (Or.inl rfl) (fun a ha =>
        ⟨(factors a ha).1,h.trans_le (factors a ha).2.1,(factors a ha).2.2⟩) mass
    · rfl
  · split
    · rename_i h
      exact PairTab.allowed_actual 16 extra tail (Or.inr rfl) (fun a ha =>
        ⟨(factors a ha).1,h.trans_le (factors a ha).2.1,(factors a ha).2.2⟩) mass
    · rfl

end OMA.WeirdTen.Window
end

section
open OMA.WeirdSeven OMA.WeirdTen
namespace OMA.WeirdSmallFactor

/-- If q divides the residual product exactly once, one factor of its divisor sum is 1+q. -/
theorem single_dvd (q : ℕ) (prime : q.Prime) (tail : List (ℕ × ℕ))
    (h : ∀ a ∈ tail, a.1.Prime ∧ 0 < a.2) (dvd : q ∣ factValue tail)
    (once : ¬q^2 ∣ factValue tail) : q+1 ∣ factSigma tail := by
  induction tail with
  | nil => simp [factValue] at dvd; exact (prime.one_lt.not_ge dvd.le).elim
  | cons a tail ih =>
    obtain ⟨p,e⟩ := a
    obtain ⟨pp, ep⟩ := h _ (.head _)
    change 0<e at ep
    change q ∣ p^e*factValue tail at dvd
    change q+1 ∣ geom p e * factSigma tail
    rcases prime.dvd_mul.mp dvd with hd|hd
    · have eq : q=p := (Nat.prime_dvd_prime_iff_eq prime pp).mp (prime.dvd_of_dvd_pow hd)
      subst p
      have he : e=1 := by
        by_contra ne
        have h2 : 2≤e := by omega
        exact once ((pow_dvd_pow q h2).trans (dvd_mul_right _ _))
      subst e
      have hg : geom q 1 = q+1 := by simp [geom, Finset.sum_range_succ, Nat.add_comm]
      rw [hg]; exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih (fun a ha => h a (.tail _ ha)) hd
        (fun bad => once (dvd_mul_of_dvd_right bad _))) _

end OMA.WeirdSmallFactor
end

section
open OMA.WeirdSeven OMA.WeirdTen
namespace OMA.WeirdWheel

/- A wheel contains only primes known to be smaller than any prime in the residual product. -/
def cutoff (p : ℕ) : ℕ :=
  if 79 < p then 79 else if 53 < p then 53 else if 37 < p then 37 else if 23 < p then 23 else if 13 < p then 13 else if 7 < p then 7 else if 3 < p then 3 else 0

def modulus (p : ℕ) : ℕ :=
  if 79 < p then 3217644767340672907899084554130 else if 53 < p then 32589158477190044730 else if 37 < p then 7420738134810 else if 23 < p then 223092870 else if 13 < p then 30030 else if 7 < p then 210 else if 3 < p then 6 else 1

private theorem modulus_spec (p : ℕ) : modulus p = primorial (cutoff p) := by
  unfold modulus cutoff
  repeat' split
  all_goals decide +kernel

private theorem coprime (p : ℕ) (tail : List (ℕ × ℕ))
    (h : ∀ a ∈ tail, a.1.Prime ∧ p ≤ a.1 ∧ 0 < a.2) :
    (factValue tail).Coprime (modulus p) := by
  induction tail with
  | nil => simp [factValue]
  | cons a t ih =>
    obtain ⟨hp,hp',he⟩ := h a (.head _)
    have hb : cutoff p < a.1 := by
      unfold cutoff
      repeat' split
      all_goals first | omega | exact hp.pos
    have hn : ¬a.1 ∣ modulus p := by
      rw [modulus_spec, hp.dvd_primorial_iff]; omega
    rcases a with ⟨q,e⟩
    exact (Nat.coprime_mul_iff_left).mpr ⟨(hp.coprime_iff_not_dvd.mpr hn).pow_left e,
      ih (fun z hz => h z (.tail _ hz))⟩

def screened (p r extra t s : ℕ) : Bool :=
  decide (t.gcd (modulus p) = 1) && OMA.WeirdTen.Window.pairTests p r extra t s

theorem screened_sound : Combo.Sound screened := by
  intro p extra tail hpos hsum
  simp only [screened, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨coprime p tail hpos,
    OMA.WeirdTen.Window.pairTests_sound p extra tail hpos hsum⟩

end OMA.WeirdWheel
end

section
open OMA.WeirdSeven OMA.WeirdTen
namespace OMA.WeirdSmallFactor

/-- Every integer from two through n+1 has a nontrivial gcd with W. -/
def covers (W : ℕ) : ℕ → Bool :=
  Nat.rec true (fun n ok => ok && !(Nat.beq (Nat.gcd (n+2) W) 1))

private theorem covers_spec (W n : ℕ) (h : covers W n = true) {q : ℕ}
    (low : 2 ≤ q) (high : q ≤ n+1) : ¬q.Coprime W := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (_ && _) = true at h
    obtain ⟨prev, last⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.eq_or_lt_of_le high with eq | lt
    · subst q
      change ¬ Nat.gcd (n+2) W = 1
      intro one
      rw [one, Nat.beq_refl] at last
      contradiction
    · exact ih prev (by omega)

private theorem bound_of_cover (K W : ℕ) (covers : ∀ q : ℕ, 2 ≤ q → q ≤ K → ¬q.Coprime W)
    (tail : List (ℕ × ℕ)) (h : ∀ a ∈ tail, a.1.Prime ∧ 0<a.2)
    (hg : (factValue tail).Coprime W) : (K+1)^tail.length ≤ factValue tail := by
  induction tail with
  | nil => simp [factValue]
  | cons a tail ih =>
    obtain ⟨q,e⟩ := a
    obtain ⟨pq, he⟩ := h _ (.head _)
    obtain ⟨hq, ht⟩ := (Nat.coprime_mul_iff_left).mp hg
    have gt : K<q := by
      by_contra! bad
      exact covers q pq.two_le bad (hq.of_dvd_left (dvd_pow_self q he.ne'))
    rw [List.length_cons, pow_succ', factValue]
    exact Nat.mul_le_mul ((Nat.succ_le_iff.mpr gt).trans (Nat.le_pow he))
      (ih (fun a ha => h a (.tail _ ha)) ht)

private theorem pos_product (xs : List (ℕ × ℕ))
    (shape : ∀ a ∈ xs, a.1.Prime ∧ 0 < a.2) : 0 < factValue xs := by
  induction xs with
  | nil => simp [factValue]
  | cons a xs ih =>
    obtain ⟨p,e⟩ := a
    exact Nat.mul_pos (pow_pos (shape (p,e) (.head _)).1.pos _)
      (ih (fun a ha => shape a (.tail _ ha)))

/-- A prime factor of a residual product cannot be below its prime floor. -/
private theorem prime_ge {floor q : ℕ} (hq : q.Prime) (xs : List (ℕ × ℕ))
    (shape : ∀ a ∈ xs, a.1.Prime ∧ floor ≤ a.1 ∧ 0 < a.2)
    (hd : q ∣ factValue xs) : floor ≤ q := by
  induction xs with
  | nil =>
    rw [factValue] at hd
    exact (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | cons a xs ih =>
    obtain ⟨p,e⟩ := a
    change q ∣ p^e * factValue xs at hd
    rcases hq.dvd_mul.mp hd with h | h
    · obtain ⟨hp,hlo,_⟩ := shape (p,e) (.head _)
      have eq : q=p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
      exact eq.symm ▸ (show floor ≤ p from hlo)
    · exact ih (fun a ha => shape a (.tail _ ha)) h

/-- In the small-gcd case a genuine residual product forces the gcd itself to be prime.
The fallback takes the least prime factor when this size argument does not apply. -/
def check (floor bound prim : ℕ) (r t sig : ℕ) : Bool :=
  let g := Nat.gcd t prim
  if g = 1 then Nat.ble (Nat.pow (bound+1) r) t
  else
    let q := if Nat.ble (Nat.mul floor floor) g then g.minFac else g
    Nat.ble floor q &&
      (Nat.beq (Nat.mod t (Nat.mul q q)) 0 || Nat.beq (Nat.mod sig (q+1)) 0)

theorem check_sound {b W : ℕ} (wheel : ∀ q : ℕ, 2 ≤ q → q ≤ b → ¬q.Coprime W) (floor extra : ℕ)
    (tail : List (ℕ × ℕ)) (h : ∀ a ∈ tail, a.1.Prime ∧ floor ≤ a.1 ∧ 0 < a.2)
    (_ : (tail.map (fun a => a.2-1)).sum ≤ extra) :
    check floor b W tail.length (factValue tail) (factSigma tail) = true := by
  have shape (a) (ha : a ∈ tail) := And.intro (h a ha).1 (h a ha).2.2
  simp only [check]
  split
  · rename_i eq
    rw [Nat.ble_eq]
    exact bound_of_cover b W wheel tail shape eq
  · rename_i ne
    let g := (factValue tail).gcd W
    have prime := Nat.minFac_prime (show g≠1 from ne)
    have dv := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left _ _)
    have lower := prime_ge prime tail h dv
    have chosen : (if Nat.ble (Nat.mul floor floor) g then g.minFac else g) = g.minFac := by
      split
      · rfl
      · next hsmall =>
        have below : g < floor*floor := Nat.lt_of_not_ge fun hge =>
          hsmall (Nat.ble_eq_true_of_le hge)
        have gpos : 0 < g := Nat.gcd_pos_of_pos_left _ (pos_product tail shape)
        have isprime : g.Prime := by
          by_contra hnp
          have small := Nat.minFac_sq_le_self gpos hnp
          rw [pow_two] at small
          exact below.not_ge ((Nat.mul_le_mul lower lower).trans small)
        exact isprime.minFac_eq.symm
    rw [chosen]
    refine Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq_true_of_le lower, ?_⟩
    by_cases sq : g.minFac^2 ∣ factValue tail
    · apply Bool.or_eq_true_iff.mpr; left
      apply (show ∀ x : ℕ, x = 0 → Nat.beq x 0 = true from fun x hx => hx ▸ Nat.beq_refl 0)
      exact Nat.mod_eq_zero_of_dvd (by simpa [pow_two] using sq)
    · apply Bool.or_eq_true_iff.mpr; right
      apply (show ∀ x : ℕ, x = 0 → Nat.beq x 0 = true from fun x hx => hx ▸ Nat.beq_refl 0)
      exact Nat.mod_eq_zero_of_dvd (single_dvd g.minFac prime tail shape dv sq)

/-- Packed product of all primes through 4093. -/
def product4093 : ℕ := 0x4fe43c99ab1d4b82fb62181608cdf254da35e2509ca1ed2c61a2bc632b4ab01e7665bdc31494e92728925dd7211e8f94b33cf972e2da39b982cb3198b48b74f444d48c40a4286b87bea0b342dd5b00cfd3fe713196fe1a8ef91bfdb256567e83d0f5e4ef8f6f9ff93a21acff3cb617353bc083f1ab635e8507d26ee4308e43ea5d24dde0b1c0b54c1ae384925f2bc1b4283dd5a1d6818e43ed2055fb92d7615f7aeeeb20453336aede273f9dbc43147355bed9561b3167d47f61365a5992721e1c3cd5e6b1b79446b05bc870771d736d4107df5b51059b9a3bff8319130832b54f6820037de9ea7b9cf653b6d1c0d9a37e82d299f2b2116364710c914889f6c5c434731116567cef6d762085c1ce7e7f208db9f843b93d4478594a76af1793d223c27d0702cd452d627568648bad61b1ef7ec587d8ee97c3ad83eef04dd264c0ea1dad1adea22ae802a68734da7e4a1312de6e133630b46620919769a561060cc0caedfd396a9ade2550c1603d29840d68d64c2926fe0d7d245f1819f8ec09ed98e718eb0c68415bd6dbcceb2ae3a354611db9601f72512100a679c9baadc7e2ef50684dae00f67df611174a37f0e0d4ab9828a78c8e5d7a07fd94fd92813231964f0475240b9a774bf08d679d0ff0f27ba0923366a8e3d56f04134f2f87b6acb0e79f4806136de2f7443a0a3d2f3a4716ec861f62dcfc63f58a181987d26ec1c05015a9223b822688cd18e8934197b55f94bd3fbbf956d93c74cb54193fa4235492be0371bac7c60c03b2d3ab16fac739a8b664739ac4334684779568f7ba8358664e5012ef9447d20db63182edebe75ec48aa62444146a198b25836d74d954225debb8bde3fd1fc702db92d856c497cf39a316cdb72d61f205a8eeffbbf4e1c08e4fdc500a6931ff93603bdb5302749b6faa6674a337c963c027a1af07146ea2a7db8fb555d5fc9a6c63def4697757c11e623c79733d1a9e1ed585af2fe3667580230c2bfdb9bb81938dbf0a7cbf93ef619c08baa76

set_option maxRecDepth 12000 in
private theorem product4093_checks : covers product4093 4092 = true := by decide +kernel

private theorem product4093_spec : ∀ q : ℕ, 2 ≤ q → q ≤ 4093 → ¬q.Coprime product4093 :=
  fun _ lo hi => covers_spec product4093 _ product4093_checks lo hi

def screened4093 (p r e t s : ℕ) : Bool :=
  OMA.WeirdWheel.screened p r e t s && check p 4093 product4093 r t s

theorem screened4093_sound : Combo.Sound screened4093 := by
  intro p e tail h he
  exact Bool.and_eq_true_iff.mpr ⟨OMA.WeirdWheel.screened_sound p e tail h he,
    check_sound product4093_spec p e tail h he⟩

end OMA.WeirdSmallFactor
end

section
open Finset ArithmeticFunction

namespace OMA.WeirdTen

private def initialOddPrimes (k : ℕ) : Finset ℕ :=
  (range (k+1)).filter fun p => p.Prime ∧ p % 2 = 1

private theorem primorial_floor {k : ℕ} (hk : 0 < k) (t : Finset ℕ)
    (h : ∀ p ∈ t, p.Prime ∧ p % 2 = 1)
    (hc : (initialOddPrimes k).card ≤ t.card) :
    (initialOddPrimes k).prod id ≤ t.prod id := by
  let s := initialOddPrimes k
  have small : ∀ p ∈ s \ t, p ≤ k := by
    intro p hp
    exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (mem_sdiff.mp hp).1).1)
  have large : ∀ p ∈ t \ s, k ≤ p := by
    intro p hp
    obtain ⟨pt, ps⟩ := mem_sdiff.mp hp
    by_contra! short
    exact ps (mem_filter.mpr ⟨mem_range.mpr (by omega),h p pt⟩)
  have sizes : (s \ t).card ≤ (t \ s).card := by
    have h1 := card_sdiff_add_card_inter s t
    have h2 := card_sdiff_add_card_inter t s
    rw [inter_comm t s] at h2
    change s.card ≤ t.card at hc
    omega
  have hdiff := ((s \ t).prod_le_pow_card id k small).trans
    ((Nat.pow_le_pow_right hk sizes).trans ((t \ s).pow_card_le_prod id k large))
  change s.prod id ≤ t.prod id
  rw [← prod_inter_mul_prod_sdiff s t id, ← prod_inter_mul_prod_sdiff t s id,
    inter_comm t s]
  exact Nat.mul_le_mul_left _ hdiff

theorem two_single_factors {n : ℕ} (hn : n < 10^21) (ho : Odd n)
    (hc : n.primeFactors.card = 10)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient) :
    2 ≤ (n.primeFactors.filter fun p => n.factorization p = 1).card := by
  let t := n.primeFactors.filter fun p => n.factorization p ≠ 1
  have fact (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd ho.pos.ne'
      (Nat.dvd_of_mem_primeFactors hp)
  have elig (p : ℕ) (hp : p ∈ n.primeFactors) : p.Prime ∧ p % 2 = 1 :=
    ⟨Nat.prime_of_mem_primeFactors hp,Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))⟩
  by_contra! hfew
  have htc : 9 ≤ t.card := by
    have hpart := card_filter_add_card_filter_not (s := n.primeFactors)
      (fun p => n.factorization p = 1)
    have hpart' : (n.primeFactors.filter fun p => n.factorization p = 1).card + t.card =
        n.primeFactors.card := by simpa [t, ne_eq] using hpart
    omega
  have hpows : n.primeFactors.prod id * t.prod id ≤ n := by
    apply le_trans _ (Nat.prod_primeFactors_pow_factorization ho.pos.ne').ge
    change _ * (n.primeFactors.filter fun p => n.factorization p ≠ 1).prod id ≤ _
    rw [prod_filter, ← prod_mul_distrib]
    apply prod_le_prod'
    intro p hp
    have hpos := (elig p hp).1.pos
    have he := fact p hp
    change p * (if n.factorization p ≠ 1 then p else 1) ≤ p ^ n.factorization p
    split_ifs with h
    · rw [← pow_two]
      exact Nat.pow_le_pow_right hpos (by omega)
    · simp_all

  have hmem (q : ℕ) (hq : q.Prime ∧ q % 2 = 1) (hle : q ≤ 13) : q ∈ n.primeFactors := by
    by_contra hmiss
    have hmt : q ∉ t := fun h => hmiss (mem_filter.mp h).1
    have ext (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime ∧ p % 2 = 1) :
        ∀ p ∈ insert q F, p.Prime ∧ p % 2 = 1 := by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact hq
      · exact hF p hp
    have h10 := primorial_floor (k := 31) (by decide) (insert q t)
      (ext t (fun p hp => elig p (mem_filter.mp hp).1))
      (by rw [card_insert_of_notMem hmt, show (initialOddPrimes 31).card = 10 by decide]; omega)
    have h11 := primorial_floor (k := 37) (by decide) (insert q n.primeFactors)
      (ext n.primeFactors elig) (by rw [card_insert_of_notMem hmiss, hc]; decide)
    rw [prod_insert hmt] at h10
    rw [prod_insert hmiss] at h11
    have joint := Nat.mul_le_mul h11 h10
    change _ ≤ q * n.primeFactors.prod id * (q * t.prod id) at joint
    rw [show q * n.primeFactors.prod id * (q * t.prod id) =
      q*q*(n.primeFactors.prod id*t.prod id) by ring] at joint
    have bound := joint.trans (Nat.mul_le_mul (Nat.mul_le_mul hle hle) hpows)
    have cap : 13*13*10^21 ≤ (initialOddPrimes 37).prod id * (initialOddPrimes 31).prod id := by decide +kernel
    omega
  have hd (q : ℕ) (hq : q.Prime ∧ q % 2 = 1) (hle : q ≤ 13) : q ∣ n :=
    Nat.dvd_of_mem_primeFactors (hmem q hq hle)
  have d15 : 3*5 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd (hd 3 (by decide) (by decide)) (hd 5 (by decide) (by decide))
  have d105 : 15*7 ∣ n := (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd d15 (hd 7 (by decide) (by decide))
  have d1155 : 105*11 ∣ n := (by decide : Nat.Coprime 105 11).mul_dvd_of_dvd_of_dvd d105 (hd 11 (by decide) (by decide))
  have d15015 : 1155*13 ∣ n := (by decide : Nat.Coprime 1155 13).mul_dvd_of_dvd_of_dvd d1155 (hd 13 (by decide) (by decide))
  have h11 := primorial_floor (k := 31) (by decide) n.primeFactors elig (by rw [hc]; decide)
  have prodpos : 0 < t.prod id := Finset.prod_pos (fun p hp => (elig p (mem_filter.mp hp).1).1.pos)
  have hn' := (Nat.le_mul_of_pos_right (n.primeFactors.prod id) prodpos).trans hpows
  have floor : 15015 < (initialOddPrimes 31).prod id := by decide +kernel
  have hdef := primitive 15015 (Nat.mem_properDivisors.mpr ⟨d15015,floor.trans_le (h11.trans hn')⟩)
  exact (by decide +kernel : ¬ Nat.Deficient 15015) hdef

theorem four_dvd_sigma_of_ten {n : ℕ} (hn : n < 10^21) (ho : Odd n)
    (hc : n.primeFactors.card = 10)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient) : 4 ∣ sigma 1 n := by
  let s := n.primeFactors.filter fun p => n.factorization p = 1
  have h8 : 4 ∣ 2^s.card := Nat.pow_dvd_pow 2 (two_single_factors hn ho hc primitive)
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul ho.pos.ne']
  apply h8.trans
  change 2 ^ (n.primeFactors.filter fun p => n.factorization p = 1).card ∣ _
  rw [← prod_const (s := n.primeFactors.filter fun p => n.factorization p = 1) 2, prod_filter]
  apply prod_dvd_prod_of_dvd
  intro p hp
  split_ifs with he
  · rw [he]
    have h := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    simp [Finset.sum_range_succ]
    omega
  · exact one_dvd _

/-- For an abundant odd integer in this range the excess of the proper divisor sum is 2 mod 4. -/
theorem excess_mod_four_of_ten {n : ℕ} (hn : n < 10^21) (ho : Odd n)
    (hc : n.primeFactors.card = 10)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient) (ha : n.Abundant) :
    (n.properDivisors.sum id - n) % 4 = 2 := by
  obtain ⟨s, hs⟩ := four_dvd_sigma_of_ten hn ho hc primitive
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  change n.properDivisors.sum id + n = 4 * s at hs
  change n < n.properDivisors.sum id at ha
  have hodd := Nat.odd_iff.mp ho
  omega

end OMA.WeirdTen
end

section
/- Join the central divisor cover and the exact finite low-excess computation. -/

open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.PrimeAtlas OMA.WeirdTwelve OMA.WeirdEleven

namespace OMA.WeirdTen

theorem tenFactorization {n : ℕ} (ho : Odd n) (ab : n.Abundant)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (h3 : 3 ∣ n) (hc : n.primeFactors.card=10) :
    ∃ e tail, sortedFactors n = (3,e)::tail ∧ tail.length=9 ∧ Actual n ((3,e)::tail) := by
  have f := sortedFactors_actual ho ab prim
  have hl := f.card.trans hc
  obtain ⟨⟨p,e⟩,tail,ht,hlen⟩ := List.length_eq_succ_iff.mp hl
  have eqf := ht.symm
  rw [eqf] at f
  have mem3 : (3,n.factorization 3) ∈ sortedFactors n := by
    apply List.mem_map.mpr
    exact ⟨3, by simpa using Nat.mem_primeFactors.mpr ⟨by decide, h3, ab.pos.ne'⟩, rfl⟩
  have hp := f.factors (p,e) (.head _)
  have hp2 := hp.1.two_le
  have hpo : Odd p := hp.2.1
  have head3 : p=3 := by
    rw [eqf] at mem3
    rcases List.mem_cons.mp mem3 with h | h
    · exact (congrArg Prod.fst h).symm
    · have lt := (List.pairwise_cons.mp f.sorted).1 _ h
      change p<3 at lt
      have opp := hpo.not_two_dvd_nat
      omega
  subst p
  exact ⟨e,tail,eqf,hlen,f⟩

theorem geom_three (e : ℕ) : geom 3 e = (3^(e+1)-1)/2 := by
  have h : 2 * geom 3 e + 1 = 3^(e+1) := by
    induction e with
    | zero => simp [geom]
    | succ e ih =>
      rw [geom, Finset.sum_range_succ]
      change 2 * (geom 3 e + 3^(e+1)) + 1 = _
      rw [pow_succ (n:=e+1)]
      omega
  omega

private theorem exponent_le {n e : ℕ} {tail : List (ℕ×ℕ)}
    (f : Actual n ((3,e)::tail)) (cap : n<10^21)
    (len : tail.length=9) (lb : ∀ a∈tail, 4 ≤ a.1) : e≤21 := by
  have ht := Actual.minRest_le (pre:=[(3,e)]) (tail:=tail) f Replay.wideAtlas (by decide) lb
  rw [len] at ht
  have floor : 33426748355 ≤ factValue tail := by
    exact (show (minRest12 20000 9 Replay.wide).1 = 33426748355 by decide +kernel) ▸ ht
  have hv : 3^e * factValue tail = n := f.value
  by_contra! many
  have p : 3^22 ≤ 3^e := Nat.pow_le_pow_right (by decide) many
  have bound := Nat.mul_le_mul p floor
  rw [hv] at bound
  omega

/-- For a known high-excess proof, it suffices to handle the twenty-one possible
exponents of the smallest prime and the nine larger prime powers. -/
theorem proof_of_excess_cases (cutoff : ℕ)
    (high : ∀ n < 10^21, Odd n → n.Abundant →
      (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n → n.primeFactors.card=10 →
      cutoff ≤ n.properDivisors.sum id - n → n.Pseudoperfect)
    (low : ∀ {n E e : ℕ} {tail : List (ℕ×ℕ)},
      Actual n ((3,e)::tail) → tail.length=9 → (∀ a∈tail, 4 ≤ a.1) →
      0 < e → e ≤ 21 → n < 10^21 → E < cutoff → E%4=2 → 0<E →
      sigma 1 n = 2*n+E → n.Pseudoperfect) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1.H1 := by
  intro n cap ho ab prim div card
  let E := n.properDivisors.sum id - n
  by_cases large : cutoff ≤ E
  · exact high n cap ho ab prim div card large
  obtain ⟨e,tail,_,len,f⟩ := tenFactorization ho ab prim div card
  have he := (f.factors (3,e) (by simp)).2.2
  have floor : ∀ a∈tail, 4 ≤ a.1 := fun a ha => (List.pairwise_cons.mp f.sorted).1 a ha
  have pos : n<n.properDivisors.sum id := ab
  apply low (E:=E) f len floor he (exponent_le f cap len floor) cap (by omega)
      (excess_mod_four_of_ten cap ho card prim ab) (by dsimp [E]; omega)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  change n.properDivisors.sum id+n = 2*n+(n.properDivisors.sum id-n)
  omega

end OMA.WeirdTen
end

section
namespace OMA.WeirdEleven.Replay.Forest
open OMA.WeirdTwelve

structure Edge where
  p : ℕ
  e : ℕ
  x : ℕ
  y : ℕ
  post : List ℕ

def exponentEdges {α : Type} (k s p u : ℕ) (emit : ℕ → ℕ → ℕ → α) :
    ℕ → ℕ → ℕ → ℕ → List α
  | 0, _, _, _ => []
  | fuel+1, e, z, g =>
    let zz := z*p
    let gg := g*p+1
    let x := k*zz
    let y := s*gg
    if 10^21 ≤ x*u ∨ 2*x ≤ y then []
    else emit (e+1) x y :: exponentEdges k s p u emit fuel (e+1) zz gg

private theorem exponentEdges_all {α : Type} (k s p u : ℕ) (emit : ℕ → ℕ → ℕ → α)
    (f : α → Bool) (fuel e z g : ℕ) :
    (exponentEdges k s p u emit fuel e z g).all f =
      powers12 k s p u (fun i x y => f (emit i x y)) fuel e z g := by
  induction fuel generalizing e z g with
  | zero => rfl
  | succ fuel ih =>
    simp only [exponentEdges, powers12_succ]
    split
    · rfl
    · simp only [List.all_cons, ih]

def primeEdges (v r b s : ℕ) : List ℕ → List Edge
  | [] => []
  | p::ps =>
    let z := minRest12 v r ps
    if cut12 b s (p*z.1) ((p-1)*z.2) then []
    else
      exponentEdges b s p z.1 (fun e x y => ⟨p,e,x,y,ps⟩) 48 0 1 1 ++
      primeEdges v r b s ps

theorem enumerate (v r b s : ℕ) (f : Edge → Bool) (ps : List ℕ) :
    primes12 v r b s (fun p e x y post => f ⟨p,e,x,y,post⟩) ps =
      (primes12 v r b s (fun _ _ _ _ _ => true) ps &&
        (primeEdges v r b s ps).all f) := by
  induction ps with
  | nil => simp [primeEdges, primes12]
  | cons p ps ih =>
    simp only [primeEdges, primes12]
    split
    next h => simp [h]
    next h =>
      simp only [h, Bool.false_or, List.all_append, exponentEdges_all]
      have he : powers12 b s p (minRest12 v r ps).1 (fun _ _ _ => true) 48 0 1 1 = true := by
        have eqn := exponentEdges_all b s p (minRest12 v r ps).1
          (fun _ _ _ => ()) (fun _ => true) 48 0 1 1
        exact eqn.symm.trans (List.all_eq_true.mpr (by simp))
      rw [he, ih]
      generalize powers12 b s p (minRest12 v r ps).1 _ 48 0 1 1 = x
      generalize primes12 v r b s _ ps = y
      generalize (primeEdges v r b s ps).all f = z
      cases x <;> cases y <;> cases z <;> rfl

/-- In a strictly increasing pool, the primes after p are determined by p. -/
def afterPrime (ps : List ℕ) (p : ℕ) : List ℕ :=
  ps.dropWhile (fun q => Nat.ble q p)

private theorem emitted_tail {a : Edge} {k s p z fuel i u g : ℕ} {ps : List ℕ}
    (mem : a ∈ exponentEdges k s p z (fun e x y => (⟨p,e,x,y,ps⟩ : Edge)) fuel i u g) :
    a.p = p ∧ a.post = ps := by
  induction fuel generalizing i u g with
  | zero => simp [exponentEdges] at mem
  | succ fuel ih =>
    simp only [exponentEdges] at mem
    split at mem
    · contradiction
    · rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨rfl,rfl⟩
      · exact ih later

theorem suffix_of_mem {v r b s : ℕ} {ps : List ℕ} {a : Edge}
    (sorted : ps.Pairwise (· < ·)) (mem : a ∈ primeEdges v r b s ps) :
    a.p ∈ ps ∧ a.post = afterPrime ps a.p := by
  induction ps with
  | nil => simp [primeEdges] at mem
  | cons p ps ih =>
    obtain ⟨less,ordered⟩ := List.pairwise_cons.mp sorted
    simp only [primeEdges] at mem
    split at mem
    · contradiction
    · rcases List.mem_append.mp mem with first | later
      · obtain ⟨prime,post⟩ := emitted_tail first
        rw [prime,post]
        refine ⟨.head _, ?_⟩
        unfold afterPrime
        rw [List.dropWhile_cons_of_pos (p := fun q => Nat.ble q p) (Nat.ble_eq_true_of_le (le_refl p))]
        cases ps with
        | nil => rfl
        | cons q qs =>
          have neq : ¬ Nat.ble q p = true := mt Nat.le_of_ble_eq_true (less q (.head _)).not_ge
          rw [List.dropWhile_cons_of_neg (p := fun q => Nat.ble q p) neq]
      · obtain ⟨hp,tail⟩ := ih ordered later
        refine ⟨.tail _ hp, ?_⟩
        unfold afterPrime at tail ⊢
        rw [List.dropWhile_cons_of_pos (p := fun q => Nat.ble q a.p) (Nat.ble_eq_true_of_le (less a.p hp).le)]
        exact tail

def sameFront (a b : Edge) : Bool :=
  Nat.beq a.p b.p && Nat.beq a.e b.e && Nat.beq a.x b.x && Nat.beq a.y b.y

theorem edge_eq {a b : Edge} {ps : List ℕ} (ha : a.post = afterPrime ps a.p)
    (hb : b.post = afterPrime ps b.p) (ok : sameFront a b = true) : a = b := by
  rcases a with ⟨p,e,x,y,post⟩
  rcases b with ⟨q,f,z,t,tail⟩
  simp only [sameFront, Bool.and_eq_true, Nat.beq_eq] at ok
  obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := ok
  have eq : post = tail := ha.trans hb.symm
  rw [eq]

end OMA.WeirdEleven.Replay.Forest
end

section
open OMA.WeirdSeven OMA.WeirdTwelve OMA.WeirdEleven
open OMA.WeirdEleven.Replay.Forest

open OMA.WeirdTen
namespace OMA.WeirdTen.CombinedTen

structure Node where
  later : ℕ
  b : ℕ
  s : ℕ
  low : Replay.Low
  pool : List ℕ
  sorted : pool.Pairwise (· < ·)

def first (e : ℕ) : Node :=
  ⟨8, 3^e, (3^(e+1)-1)/2, Narrow.extend 3 e Replay.Low.initial, Replay.wide, Replay.wideAtlas.sorted⟩

def edge (u : Node) (key : ℕ) : Edge :=
  let i := key/48
  let p := Replay.wide[i]?.getD 0
  let e := key%48+1
  ⟨p,e,u.b*p^e,u.s*((p^(e+1)-1)/(p-1)),afterPrime u.pool p⟩

def next (u : Node) (key : ℕ) : Node :=
  let a := edge u key
  ⟨u.later-1,a.x,a.y,Narrow.extend a.p a.e u.low,a.post,
    u.sorted.sublist (List.dropWhile_sublist (fun q => Nat.ble q a.p))⟩

abbrev Good (u : Node) : Prop := Combo.run OMA.WeirdSmallFactor.screened4093 20000 (u.later+1) u.b u.s u.low u.pool = true

structure Done (u : Node) where
  key : ℕ
  valid : Good (next u key)

def remainder (u : Node) (keys : List ℕ) : Bool :=
  decide (1<u.later) && primes12 20000 u.later u.b u.s (fun p e x y post =>
    (keys.any fun key => sameFront ⟨p,e,x,y,post⟩ (edge u key)) ||
    Combo.run OMA.WeirdSmallFactor.screened4093 20000 u.later x y (Narrow.extend p e u.low) post) u.pool

theorem joinKeys (u : Node) (keys : List ℕ) (rest : remainder u keys = true)
    (children : List (Done u)) (same : children.map Done.key = keys) : Good u := by
  simp only [remainder, Bool.and_eq_true, decide_eq_true_eq] at rest
  obtain ⟨hr,rest⟩ := rest
  let checked (a : Edge) := Combo.run OMA.WeirdSmallFactor.screened4093 20000 u.later a.x a.y (Narrow.extend a.p a.e u.low) a.post
  let test (a : Edge) := (keys.any fun k => sameFront a (edge u k)) || checked a
  change primes12 20000 u.later u.b u.s (fun p e x y post => test ⟨p,e,x,y,post⟩) u.pool = true at rest
  rw [enumerate _ _ _ _ test, Bool.and_eq_true, List.all_eq_true] at rest
  change Combo.run OMA.WeirdSmallFactor.screened4093 20000 (u.later+1) u.b u.s u.low u.pool = true
  rw [Combo.run]
  split
  · rfl
  split
  · rfl
  · simp only [show u.later≠0 by omega,show u.later≠1 by omega,if_false]
    change primes12 20000 u.later u.b u.s (fun p e x y post => checked ⟨p,e,x,y,post⟩) u.pool = true
    rw [enumerate _ _ _ _ checked, Bool.and_eq_true, List.all_eq_true]
    refine ⟨rest.1,?_⟩
    intro a ha
    have h := rest.2 a ha
    change ((keys.any fun k => sameFront a (edge u k)) || checked a) = true at h
    simp only [Bool.or_eq_true] at h
    rcases h with matchKey | ok
    · obtain ⟨k,hk,agree⟩ := List.any_eq_true.mp matchKey
      have eq : a = edge u k := edge_eq (suffix_of_mem u.sorted ha).2 rfl agree
      subst a
      rw [← same] at hk
      rcases List.mem_map.mp hk with ⟨v,hv,rfl⟩
      have ok := v.valid
      change Combo.run OMA.WeirdSmallFactor.screened4093 20000 (u.later-1+1) _ _ _ _ = true at ok
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ u.later)] at ok
    · exact ok

def root (sentinel e : ℕ) (ps : List ℕ) : Bool :=
  Combo.run OMA.WeirdSmallFactor.screened4093 sentinel 9 (3^e) ((3^(e+1)-1)/2) (Narrow.extend 3 e Replay.Low.initial) ps

theorem result (e : ℕ) (h : Good (first e)) : root 20000 e Replay.wide = true := h

end OMA.WeirdTen.CombinedTen
end

section
/- The large-excess proof and its finite certificates are from apullin, Left to Solve PR #139751, commit b3ff9f783a2b2711b247de204441dc56c2953aae (Apache-2.0). -/

/- Arithmetic and subset sum lemmas adapted from the merged fourteen-prime leaf. -/

namespace OMA.WeirdTen.High

open Finset

abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem slot_index_le {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) :
    index x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [Slot.upper, hf, hs] using (index_le_limitingIndex (e := x.2) hp.one_lt)
  · simp [Slot.upper, hf, hs, he hf]

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem slot_prod_upper {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ss.map Slot.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (slot_index_le h₁) ih ?_ ((index_nonneg _ _).trans (slot_index_le h₁))
    exact coordinate_prod_nonneg _

theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact mul_le_mul ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

theorem slot_fits_split {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) (hf : s.fixed = false) :
    ({s with fixed := true} : Slot).Fits x ∨ ({s with exponent := s.exponent + 1} : Slot).Fits x := by
  obtain ⟨hp, hq, he, _⟩ := h
  by_cases eq : s.exponent = x.2
  · exact Or.inl ⟨hp, hq, he, fun _ => eq⟩
  · exact Or.inr ⟨hp, hq, by dsimp; omega, by simp [hf]⟩

theorem minimum_dvd {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
    number (ss.map Slot.minimum) ∣ number xs := by
  induction h with
  | nil => exact dvd_rfl
  | @cons s x ss xs hfit _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum, hfit.2.1]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hfit.2.2.1) ih

theorem exists_fit_of_mem {s : Slot} {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs hfit ht ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, by simp, hfit⟩
    · obtain ⟨y, hy, hsy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hxs : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs hfit ht ih =>
    obtain ⟨hp, hpw⟩ := hxs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨htp, htw⟩ := ih ⟨fun y hy => hp y (List.mem_cons_of_mem _ hy), htail⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, hfit.2.1] using hfit.1, htp⟩
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, htw⟩
      intro y hy
      obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, hzmem, hzfit⟩ := exists_fit_of_mem ht htmem
      simpa only [Slot.minimum, hfit.2.1, hzfit.2.1] using horder z hzmem

open Finset

structure Box where
  slots : List Slot
  next : ℕ
  remaining : ℕ

def Box.Matches (b : Box) (xs ys : Coordinates) : Prop :=
  List.Forall₂ Slot.Fits b.slots xs ∧ TailFits b.next ys ∧ ys.length = b.remaining

def Box.Closed (b : Box) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

def Box.minimum (b : Box) : Coordinates := b.slots.map Slot.minimum

def Box.upper (b : Box) : ℚ := (b.slots.map Slot.upper).prod * tailUpper b.next b.remaining

def Slot.upperNum (s : Slot) : ℕ :=
  if s.fixed then powerSum s.prime s.exponent else s.prime

def Slot.upperDen (s : Slot) : ℕ :=
  if s.fixed then s.prime ^ s.exponent else s.prime - 1

def tailNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailNum (p + 2) r

def tailDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => (p - 1) * tailDen (p + 2) r

def Box.upperNum (b : Box) : ℕ := (b.slots.map Slot.upperNum).prod * tailNum b.next b.remaining

def Box.upperDen (b : Box) : ℕ := (b.slots.map Slot.upperDen).prod * tailDen b.next b.remaining

theorem Slot.upper_eq (s : Slot) (hp : 1 < s.prime) :
    s.upper = (s.upperNum : ℚ) / (s.upperDen : ℚ) := by
  cases hs : s.fixed
  · have h : 1 ≤ s.prime := by omega
    simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, limitingIndex, Nat.cast_sub h]
  · simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, index]

theorem slot_upper_eq {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    (ss.map Slot.upper).prod = ((ss.map Slot.upperNum).prod : ℚ) /
      ((ss.map Slot.upperDen).prod : ℚ) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [s.upper_eq (h s (by simp)), ih (fun t ht => h t (by simp [ht])), div_mul_div_comm]

theorem tailUpper_eq {p : ℕ} (hp : 1 < p) (r : ℕ) :
    tailUpper p r = (tailNum p r : ℚ) / (tailDen p r : ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper, tailNum, tailDen]
  | succ r ih =>
    simp only [tailUpper, tailNum, tailDen, Nat.cast_mul, limitingIndex]
    rw [ih (by omega), div_mul_div_comm, Nat.cast_sub (show 1 ≤ p by omega)]
    simp

theorem Slot.upperDen_pos (s : Slot) (hp : 1 < s.prime) : 0 < s.upperDen := by
  unfold Slot.upperDen
  split
  · exact pow_pos (by omega) _
  · omega

theorem slot_den_pos {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    0 < (ss.map Slot.upperDen).prod := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    exact Nat.mul_pos (s.upperDen_pos (h s (by simp))) (ih (fun t ht => h t (by simp [ht])))

theorem tail_den_pos {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 < tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem close_of_upper_le_two {b : Box} (hnext : 1 < b.next) (hbound : b.upper ≤ 2) :
    b.Closed := by
  intro xs ys ⟨hxs, hys, hylen⟩ hvalid hw _
  have hprod :
      ((xs ++ ys).map fun x => index x.1 x.2).prod ≤ b.upper := by
    rw [List.map_append, List.prod_append, Box.upper, ← hylen]
    have h := slot_prod_upper hxs
    exact mul_le_mul h (tail_prod_upper hnext hys) (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans h)
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hprod
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (hprod.trans hbound)

theorem close_of_upperNum_le {b : Box} (hnext : 1 < b.next)
    (hbound : b.upperNum ≤ 2 * b.upperDen) : b.Closed := by
  intro xs ys hmatch hcoord hw hprim
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hfit⟩ := exists_fit_of_mem hmatch.1 hs
    rw [hfit.2.1]
    exact hfit.1.one_lt
  have hden : 0 < b.upperDen := Nat.mul_pos (slot_den_pos hslot) (tail_den_pos hnext _)
  have h : b.upper ≤ 2 := by
    rw [Box.upper, slot_upper_eq hslot, tailUpper_eq hnext, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (b.upperNum : ℚ) / (b.upperDen : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  exact close_of_upper_le_two hnext h xs ys hmatch hcoord hw hprim

theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: as => decide (a < b) && tightlySorted (b :: as)

theorem tightlySorted_pairwise {ds : List ℕ} (h : tightlySorted ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => exact .nil
  | cons a ds ih =>
    cases ds with
    | nil => exact .cons (by simp) .nil
    | cons b ds =>
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

theorem tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

theorem forall₂_slot_split {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (h : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) (hf : s.fixed = false) :
    List.Forall₂ Slot.Fits (ss.set i {s with fixed := true}) xs ∨
    List.Forall₂ Slot.Fits (ss.set i {s with exponent := s.exponent + 1}) xs := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hfit _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      rcases slot_fits_split hfit hf with h | h
      · exact Or.inl (.cons h (by assumption))
      · exact Or.inr (.cons h (by assumption))
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      rcases ih hi with h | h
      · exact Or.inl (.cons hfit h)
      · exact Or.inr (.cons hfit h)

theorem close_split_slot {b : Box} {i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).Closed)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).Closed) :
    b.Closed := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hw hprim
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hw hprim
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hw hprim

theorem close_split_next {ss : List Slot} {p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).Closed)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) :=
        ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by
        simp [List.append_assoc]
      rw [eq] at hcoord hw hprim
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hw hprim
    · have hlt : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hlt, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hw hprim

theorem number_gt_one_of_tail {p : ℕ} {ys : Coordinates} (h : TailFits p ys)
    (hne : ys ≠ []) : 1 < number ys := by
  induction ys generalizing p with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, hq, hprime, _, he, ht⟩ := h
    have hpow : 1 < q ^ e := one_lt_pow₀ (by omega) he.ne'
    rw [number_cons]
    change 1 < q ^ e * number ys
    by_cases hnil : ys = []
    · simpa [hnil, number] using hpow
    · exact hpow.trans_le (Nat.le_mul_of_pos_right _ (ih ht hnil).pos)

theorem close_minimum_with_tail {b : Box} (hr : 0 < b.remaining)
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum) : b.Closed := by
  intro xs ys ⟨hfit, htail, hylen⟩ hvalid hw hprimitive
  have hne : ys ≠ [] := by
    rintro rfl
    simp at hylen
    omega
  have hlarge := number_gt_one_of_tail htail hne
  have hxs : 0 < number xs := number_pos (primeCoordinates_left hvalid).1
  have hdvd := minimum_dvd hfit
  have hlt : number b.minimum < number (xs ++ ys) := by
    rw [number_append]
    exact (Nat.le_of_dvd hxs hdvd).trans_lt (by
      simpa using (Nat.mul_lt_mul_of_pos_left hlarge hxs))
  have hmem : number b.minimum ∈ (number (xs ++ ys)).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨by
      rw [number_append]
      exact dvd_mul_of_dvd_left hdvd _, hlt⟩
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  exact (deficient_iff_divisorSum_lt hv).mp (hprimitive _ hmem) |>.not_ge hnondef

def slotEqual (a b : Slot) : Bool :=
  decide ((a.prime, a.exponent, a.fixed) = (b.prime, b.exponent, b.fixed))

theorem slotEqual_iff_eq (a b : Slot) : slotEqual a b = true ↔ a = b := by
  cases a; cases b; simp [slotEqual, Slot.mk.injEq]

def slotsEqual : List Slot → List Slot → Bool
  | [], [] => true
  | a :: as, b :: bs => slotEqual a b && slotsEqual as bs
  | _, _ => false

theorem slotsEqual_iff_eq (as bs : List Slot) : slotsEqual as bs = true ↔ as = bs := by
  induction as generalizing bs <;> cases bs <;>
    simp [slotsEqual, slotEqual_iff_eq, *]

def boxEqual (a b : Box) : Bool :=
  slotsEqual a.slots b.slots && decide (a.next = b.next) && decide (a.remaining = b.remaining)

theorem boxEqual_iff_eq (a b : Box) : boxEqual a b = true ↔ a = b := by
  cases a; cases b; simp [boxEqual, slotsEqual_iff_eq, Box.mk.injEq, and_assoc]

def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem primeCoordinates_sigma {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => ∑ i ∈ Finset.range (x.2 + 1), x.1 ^ i)).prod =
      ArithmeticFunction.sigma 1 n := by
  rw [primeCoordinates_prod_map,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp

/-- A nonzero natural number has an exact increasing coordinate list for its
prime powers and divisor sum. When the number is odd, so is every row prime. -/

theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailMinimum (p + 2) r

theorem tailMinimum_mono {p q : ℕ} (hpq : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r generalizing p q with
  | zero => simp [tailMinimum]
  | succ r ih => exact Nat.mul_le_mul hpq (ih (by omega))

theorem tailMinimum_le_number {ys : Coordinates} {p : ℕ} (h : TailFits p ys) :
    tailMinimum p ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [tailMinimum, number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hprime, _, he, ht⟩ := h
    rw [number_cons]
    simp only [List.length_cons, tailMinimum]
    refine Nat.mul_le_mul (hpq.trans ?_) ?_
    · simpa using (Nat.pow_le_pow_right hprime.pos (show 1 ≤ e by omega))
    · exact (tailMinimum_mono (show p + 2 ≤ q + 2 by omega) _).trans (ih ht)

def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

theorem closeBelow_of_minimum_ge {b : Box} {B : ℕ}
    (hB : B ≤ number b.minimum * tailMinimum b.next b.remaining) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt hw _
  have hxpos : 0 < number xs := number_pos (primeCoordinates_left hcoord).1
  have hx : number b.minimum ≤ number xs := Nat.le_of_dvd hxpos (minimum_dvd hf)
  have hy' := tailMinimum_le_number ht
  rw [hy] at hy'
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

theorem closedBelow_of_closed {b : Box} (h : b.Closed) (B : ℕ) : b.ClosedBelow B :=
  fun xs ys hm hv _ hw hp => h xs ys hm hv hw hp

theorem closeBelow_split_slot {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hlt hw hprim
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim

theorem closeBelow_split_next {ss : List Slot} {B p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).ClosedBelow B)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hlt hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) := ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at hcoord hlt hw hprim
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hlt hw hprim
    · have hqmin : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hqmin, hqlo, hq, hqodd, he, ht⟩, hlen⟩
        hcoord hlt hw hprim

/-- A rank list specifies a lower bound for each initial prime coordinate.
When fewer coordinates occur, the unused lower bounds have no effect. -/
def RankFloor : List ℕ → Coordinates → Prop
  | [], _ => True
  | _ :: _, [] => True
  | p :: ps, x :: xs => p ≤ x.1 ∧ RankFloor ps xs

theorem tailFits_weaken {p q : ℕ} {xs : Coordinates} (hp : p ≤ q) (h : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    exact ⟨hp.trans hlo, hpos, hprime, hodd, he, ht⟩

theorem number_ge_floor_product {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : ps.length ≤ xs.length)
    (hp : ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2) : ps.prod ≤ number xs := by
  induction ps generalizing xs with
  | nil => exact number_pos (fun x hx => (hp x hx).1)
  | cons p ps ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hle, ht⟩ := hr
      obtain ⟨hq, he⟩ := hp (q, e) (by simp)
      have hpq : p ≤ q ^ e := hle.trans (by
        simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ e by omega))
      exact Nat.mul_le_mul hpq
        (ih ht (by simpa using hlen) (fun y hy => hp y (List.mem_cons_of_mem _ hy)))

theorem one_le_limitingIndex {p : ℕ} (hp : 1 < p) : 1 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  unfold limitingIndex
  rw [le_div_iff₀ (sub_pos.mpr hp')]
  linarith

theorem floorIndex_ge_one {ps : List ℕ} (hp : ∀ p ∈ ps, 1 < p) :
    1 ≤ (ps.map limitingIndex).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (one_le_limitingIndex (hp p (by simp)))
      (ih (fun q hq => hp q (by simp [hq])))

theorem floorIndex_upper {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : xs.length ≤ ps.length)
    (hp : ∀ p ∈ ps, 1 < p) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ps.map limitingIndex).prod := by
  induction ps generalizing xs with
  | nil =>
    have hn : xs = [] := by simpa using hlen
    simp [hn]
  | cons p ps ih =>
    cases xs with
    | nil => exact floorIndex_ge_one hp
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hpq, ht⟩ := hr
      have hp' := hp p (by simp)
      have hq : 1 < q := hp'.trans_le hpq
      exact mul_le_mul ((index_le_limitingIndex hq).trans (limitingIndex_antitone hp' hpq))
        (ih ht (by simpa using hlen) (fun r hr => hp r (by simp [hr])))
        (coordinate_prod_nonneg _) (limitingIndex_nonneg hp')

/-- A fresh divisor extends a covered interval whenever its two translates touch. -/
theorem subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hs]
    omega

/-- Complementing within the divisor set reflects an interval of covered sums. -/
theorem subsetSumIntervalReflect {D : Finset ℕ} {a b : ℕ}
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (hab : a ≤ b) (hb : b ≤ ∑ d ∈ D, d) :
    ∀ x, (∑ d ∈ D, d) - b ≤ x → x ≤ (∑ d ∈ D, d) - a →
      ∃ t ⊆ D, ∑ d ∈ t, d = x := by
  intro x hlow hhigh
  obtain ⟨t, ht, hs⟩ := hcover ((∑ d ∈ D, d) - x) (by omega) (by omega)
  refine ⟨D \ t, Finset.sdiff_subset, ?_⟩
  have htotal := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  omega

/-- If a fresh factor makes the minimum nondeficient while another distinct
prime is still required, every member of the branch has a nondeficient divisor. -/
theorem close_nondeficient_squarefree_prefix {ss : List Slot} {q next r : ℕ}
    (hr : 0 < r)
    (hnondef : 2 * number (ss.map Slot.minimum) * q ≤
      divisorSum (ss.map Slot.minimum) * (1 + q)) :
    (⟨ss ++ [⟨q, 1, false⟩], next, r⟩ : Box).Closed := by
  apply close_minimum_with_tail (b := ⟨ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)], next, r⟩) hr
  change 2 * number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum) ≤
    divisorSum ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
  rw [List.map_append, number_append, divisorSum_append, ← Nat.mul_assoc]
  simpa [Slot.minimum, number, divisorSum, powerSum] using hnondef

/-- A jump at a fixed size cutoff closes the skipped heads and the continuation. -/
theorem closeBelow_jump_next {ss : List Slot} {B p stop r : ℕ}
    (hskip : (⟨ss, stop, r + 1⟩ : Box).ClosedBelow B)
    (htake : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hsize hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    by_cases hqcut : q < stop
    · have hfit : Slot.Fits ⟨q, 1, false⟩ (q, e) := ⟨hq, rfl, he, by simp⟩
      have hsplit : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [hsplit] at hcoord hsize hw hprim
      exact htake q hpq hqcut hq hqodd (xs ++ [(q, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hsize hw hprim
    · exact hskip xs ((q, e) :: ys)
        ⟨hx, ⟨Nat.le_of_not_gt hqcut, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hsize hw hprim

/-- Test against a product of smaller primes. False positives cost a branch
but cannot lead to a prime being skipped. -/
def mayBeOddPrime (n : ℕ) : Bool :=
  Nat.beq (n.gcd (OMA.WeirdWheel.modulus n)) 1

theorem mayBeOddPrime_of_prime {n : ℕ} (hp : n.Prime) : mayBeOddPrime n = true := by
  rw [mayBeOddPrime, Nat.beq_eq]
  have h := OMA.WeirdWheel.coprime n [(n,1)] (by simp [hp])
  simpa [OMA.WeirdSeven.factValue] using h.gcd_eq_one

/-- Advance past at most `fuel` odd composite numbers. A stopped scan is
still a lower bound, whether or not its returned endpoint is prime. -/
def firstAllowedOdd (p : ℕ) : ℕ → ℕ
  | 0 => p
  | fuel + 1 => if mayBeOddPrime p then p else firstAllowedOdd (p + 2) fuel

theorem firstAllowedOdd_ge (p fuel : ℕ) : p ≤ firstAllowedOdd p fuel := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · rfl
    · exact (Nat.le_add_right _ _).trans (ih _)

theorem firstAllowedOdd_odd {p : ℕ} (hp : Odd p) (fuel : ℕ) : Odd (firstAllowedOdd p fuel) := by
  induction fuel generalizing p with
  | zero => exact hp
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hp
    · exact ih (by obtain ⟨k, hk⟩ := hp; exact ⟨k + 1, by omega⟩)

theorem firstAllowedOdd_le_prime {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hprime : q.Prime) (hle : p ≤ q) (fuel : ℕ) : firstAllowedOdd p fuel ≤ q := by
  induction fuel generalizing p with
  | zero => exact hle
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hle
    · next h =>
      have hneq : p ≠ q := by
        intro he
        subst q
        exact h (mayBeOddPrime_of_prime hprime)
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ih ⟨a + 1, by omega⟩ (by omega)

def tailPrimeFloor (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    let q := firstAllowedOdd p 32
    q :: tailPrimeFloor (q + 2) r

theorem tailPrimeFloor_length (p r : ℕ) : (tailPrimeFloor p r).length = r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [tailPrimeFloor, List.length_cons, ih]

theorem tailPrimeFloor_gt_one {p : ℕ} (hp : 1 < p) (r : ℕ) :
    ∀ q ∈ tailPrimeFloor p r, 1 < q := by
  induction r generalizing p with
  | zero => simp [tailPrimeFloor]
  | succ r ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.trans_le (firstAllowedOdd_ge _ _)
    · apply ih (hp.trans_le ((firstAllowedOdd_ge _ _).trans (Nat.le_add_right _ _))) _ hq

theorem tailPrimeFloor_correct {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    (r : ℕ) : RankFloor (tailPrimeFloor p r) xs := by
  induction r generalizing p xs with
  | zero => trivial
  | succ r ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hlo, _, hprime, hodd, _, ht'⟩ := ht
      have hfirst := firstAllowedOdd_le_prime hp hodd hprime hlo 32
      have hodd' : Odd (firstAllowedOdd p 32 + 2) := by
        obtain ⟨k, hk⟩ := firstAllowedOdd_odd hp 32
        exact ⟨k + 1, by omega⟩
      exact ⟨hfirst, ih hodd' (tailFits_weaken (by omega) ht')⟩

theorem tailFits_prime_pos {p : ℕ} {xs : Coordinates} (ht : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2 := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨_, _, hq, _, he, htail⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hq, he⟩
    · exact ih htail y hy

theorem tailPrimeFloor_product_le {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    {r : ℕ} (hr : r ≤ xs.length) : (tailPrimeFloor p r).prod ≤ number xs := by
  exact number_ge_floor_product (tailPrimeFloor_correct hp ht _)
    (by simpa only [tailPrimeFloor_length] using hr) (tailFits_prime_pos ht)

theorem closeBelow_of_ranked_minimum_ge {b : Box} {B : ℕ} (hodd : Odd b.next)
    (hB : B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) : b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt _ _
  have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hcoord).1) (minimum_dvd hf)
  have hy' := tailPrimeFloor_product_le hodd ht hy.ge
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

def rankedUpperNum (b : Box) : ℕ :=
  (b.slots.map Slot.upperNum).prod * (tailPrimeFloor b.next b.remaining).prod

def rankedUpperDen (b : Box) : ℕ :=
  (b.slots.map Slot.upperDen).prod * ((tailPrimeFloor b.next b.remaining).map (· - 1)).prod

theorem ranked_indices_eq {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    (ps.map limitingIndex).prod = (ps.prod : ℚ) / (((ps.map (· - 1)).prod : ℕ) : ℚ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : 1 ≤ p := (h p (by simp)).le.trans (by omega)
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [ih (fun q hq => h q (by simp [hq])), ← div_mul_div_comm, limitingIndex, Nat.cast_sub hp]
    simp

theorem ranked_floor_den_pos {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    0 < (ps.map (· - 1)).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp := h p (by simp)
    exact Nat.mul_pos (by omega : 0 < p - 1) (ih (fun q hq => h q (by simp [hq])))

theorem close_of_ranked_upper {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hbound : rankedUpperNum b ≤ 2 * rankedUpperDen b) : b.Closed := by
  intro xs ys ⟨hslots, htail, hlen⟩ hvalid hw _
  let ps := tailPrimeFloor b.next b.remaining
  have hp : ∀ q ∈ ps, 1 < q := tailPrimeFloor_gt_one hnext _
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hx⟩ := exists_fit_of_mem hslots hs
    rw [hx.2.1]
    exact hx.1.one_lt
  have hden : 0 < rankedUpperDen b := Nat.mul_pos (slot_den_pos hslot) (ranked_floor_den_pos hp)
  have hupper : (b.slots.map Slot.upper).prod * (ps.map limitingIndex).prod ≤ 2 := by
    rw [slot_upper_eq hslot, ranked_indices_eq hp, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (rankedUpperNum b : ℚ) / (rankedUpperDen b : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  have hrat := floorIndex_upper (tailPrimeFloor_correct hodd htail b.remaining)
    (by simpa only [tailPrimeFloor_length] using hlen.le) hp
  have hle : ((xs ++ ys).map (fun x => index x.1 x.2)).prod ≤ 2 := by
    rw [List.map_append, List.prod_append]
    exact (mul_le_mul (slot_prod_upper hslots) hrat (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans (slot_prod_upper hslots))).trans hupper
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hle
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge hle

def exponentBudget (B : ℕ) (b : Box) : ℕ :=
  (B - 1) / (number b.minimum * (tailPrimeFloor b.next b.remaining).prod)

def floorSlot (p : ℕ) : Slot := ⟨p, 1, false⟩

def exponentCapSlot (R : ℕ) (s : Slot) : ℕ × ℕ :=
  (s.prime, if s.fixed then s.exponent else s.exponent + Nat.log s.prime R)

/-- Keep fixed exponents and cap each open exponent by the integer logarithm
of the leftover size budget. Fresh slots use the ranked prime floors. -/
def exponentCapCoordinates (B : ℕ) (b : Box) : Coordinates :=
  ((b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot).map
    (exponentCapSlot (exponentBudget B b)))

theorem index_succ_of_pos {p e : ℕ} (hp : 0 < p) :
    index p (e + 1) = index p e + 1 / (p : ℚ) ^ (e + 1) := by
  have hsum : powerSum p (e + 1) = p * powerSum p e + 1 := by
    simp only [powerSum_eq_sum]
    exact geom_sum_succ
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold index
  rw [hsum, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_div, pow_succ',
    mul_div_mul_left _ _ hp0]

theorem index_mono_exponent {p : ℕ} (hp : 0 < p) : Monotone (index p) := by
  apply monotone_nat_of_le_succ
  intro e
  rw [index_succ_of_pos hp]
  exact le_add_of_nonneg_right (by positivity)

theorem index_antitone_base {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (e : ℕ) :
    index q e ≤ index p e := by
  induction e with
  | zero => simp [index, powerSum]
  | succ e ih =>
    rw [index_succ_of_pos hp, index_succ_of_pos (hp.trans_le hpq)]
    have hpR : (0 : ℚ) < p := by exact_mod_cast hp
    have hpqR : (p : ℚ) ≤ q := by exact_mod_cast hpq
    exact add_le_add ih (one_div_le_one_div_of_le (pow_pos hpR _)
      (pow_le_pow_left₀ hpR.le hpqR _))

def NumericalFit (s : Slot) (x : ℕ × ℕ) : Prop :=
  1 < s.prime ∧ s.prime ≤ x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

theorem numericalFit_of_slotFits {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) : List.Forall₂ NumericalFit ss xs := by
  apply h.imp
  intro s x hx
  obtain ⟨hp, hq, he, hfix⟩ := hx
  exact ⟨hq ▸ hp.one_lt, hq.le, he, hfix⟩

theorem numericalFit_of_rankFloor {ps : List ℕ} {xs : Coordinates} {p : ℕ}
    (hr : RankFloor ps xs) (hl : ps.length = xs.length)
    (hps : ∀ q ∈ ps, 1 < q) (ht : TailFits p xs) :
    List.Forall₂ NumericalFit (ps.map floorSlot) xs := by
  induction ps generalizing xs p with
  | nil =>
    have hx : xs = [] := List.length_eq_zero_iff.mp hl.symm
    subst xs
    exact .nil
  | cons q ps ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      obtain ⟨t, e⟩ := x
      obtain ⟨hle, htail⟩ := hr
      obtain ⟨_, _, _, _, he, ht'⟩ := ht
      exact .cons ⟨hps q (by simp), hle, he, by simp [floorSlot]⟩
        (ih htail (by simpa using hl) (fun q' hq' => hps q' (List.mem_cons_of_mem _ hq')) ht')

theorem numericalFit_pow_le {s : Slot} {x : ℕ × ℕ} (h : NumericalFit s x) :

    s.prime ^ s.exponent ≤ x.1 ^ x.2 :=
  (Nat.pow_le_pow_right (Nat.zero_lt_one.trans h.1) h.2.2.1).trans
    (Nat.pow_le_pow_left h.2.1 _)

theorem numericalFit_minimum_pos_le {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ number (ss.map Slot.minimum) ≤ number xs := by
  induction h with
  | nil => exact ⟨Nat.one_pos, le_rfl⟩
  | @cons s x ss xs hx _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum]
    exact ⟨Nat.mul_pos (pow_pos (Nat.zero_lt_one.trans hx.1) _) ih.1,
      Nat.mul_le_mul (numericalFit_pow_le hx) ih.2⟩

theorem numericalFit_cap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ NumericalFit ss xs)
    (hsize : number xs < number (ss.map Slot.minimum) * (R + 1)) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs := by
  induction h with
  | nil => exact .nil
  | @cons s x ss xs hx ht ih =>
    simp only [List.map_cons, number_cons, Slot.minimum] at hsize
    have htail := numericalFit_minimum_pos_le ht
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hsizeTail : number xs < number (ss.map Slot.minimum) * (R + 1) := by
      apply Nat.lt_of_mul_lt_mul_left (a := s.prime ^ s.exponent)
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (numericalFit_pow_le hx)).trans_lt hsize
    have hpower : s.prime ^ (x.2 - s.exponent) ≤ R := by
      by_contra! hh
      have hmul : (s.prime ^ s.exponent * number (ss.map Slot.minimum)) *
          s.prime ^ (x.2 - s.exponent) ≤ x.1 ^ x.2 * number xs := by
        calc
          _ = s.prime ^ x.2 * number (ss.map Slot.minimum) := by
            rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hx.2.2.1]
          _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) htail.2
      exact hsize.not_ge ((Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hh)).trans hmul)
    have he : x.2 ≤ (exponentCapSlot R s).2 := by
      cases hf : s.fixed
      · have hh := Nat.le_log_of_pow_le hx.1 hpower
        simp only [exponentCapSlot, hf, Bool.false_eq_true, if_false]
        have hle := hx.2.2.1
        omega
      · simp [exponentCapSlot, hf, hx.2.2.2 hf]
    exact .cons ⟨hx, he⟩ (ih hsizeTail)

theorem match_capped_numericalFit {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hsize : number (xs ++ ys) < B) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot (exponentBudget B b) s).2)
      (b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot) (xs ++ ys) := by
  obtain ⟨hslots, ht, hl⟩ := hmatch
  let ps := tailPrimeFloor b.next b.remaining
  let ss := b.slots ++ ps.map floorSlot
  let A := number b.minimum * ps.prod
  let R := exponentBudget B b
  have hfit : List.Forall₂ NumericalFit ss (xs ++ ys) :=
    List.rel_append (numericalFit_of_slotFits hslots)
      (numericalFit_of_rankFloor (tailPrimeFloor_correct hodd ht b.remaining)
        ((tailPrimeFloor_length b.next b.remaining).trans hl.symm)
        (tailPrimeFloor_gt_one hnext _) ht)
  have hAeq : number (ss.map Slot.minimum) = A := by
    simp only [ss, A, Box.minimum, List.map_append, number_append]
    congr 1
    induction ps with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons, number_cons, List.prod_cons, Slot.minimum, floorSlot,
        pow_one, ih]
  have hA : 0 < A := hAeq ▸ (numericalFit_minimum_pos_le hfit).1
  have hnextSize : B - 1 < A * (R + 1) := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hA]
    exact Nat.lt_succ_self _
  have hR : number (xs ++ ys) < number (ss.map Slot.minimum) * (R + 1) := by
    rw [hAeq]
    omega
  exact numericalFit_cap hfit hR

def freezeSlot (R : ℕ) (s : Slot) : Slot :=
  {s with fixed := s.fixed || decide (R < s.prime)}

/-- Fix all old exponents that cannot grow below the size cutoff in one pass.
The minimum value and the count of fresh factors stay the same. -/
def freezeSizeSlots (B : ℕ) (b : Box) : Box :=
  {b with slots := b.slots.map (freezeSlot (exponentBudget B b))}

theorem slots_fit_frozen {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (hf : List.Forall₂ Slot.Fits ss xs)
    (hcap : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    List.Forall₂ Slot.Fits (ss.map (freezeSlot R)) xs := by
  induction hf with
  | nil => exact .nil
  | @cons s x ss xs hs _ ih =>
    cases hcap with
    | cons hc hcs =>
      refine .cons ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩ (ih hcs)
      intro hfix
      change (s.fixed || decide (R < s.prime)) = true at hfix
      obtain hf | hsmall := Bool.or_eq_true_iff.mp hfix
      · exact hs.2.2.2 hf
      · have hlog : Nat.log s.prime R = 0 := Nat.log_of_lt (of_decide_eq_true hsmall)
        apply Nat.le_antisymm hs.2.2.1
        have hre := hc.2
        simp only [exponentCapSlot, hlog, Nat.add_zero, ite_self] at hre
        exact hre

theorem freezeSizeSlots_closes {B : ℕ} {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : (freezeSizeSlots B b).ClosedBelow B) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw hproper
  have hslots := List.forall₂_take b.slots.length
    (match_capped_numericalFit hnext hodd hmatch hsize)
  rw [hmatch.1.length_eq] at hslots
  have hx : (b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot).take xs.length = b.slots := by
    rw [← hmatch.1.length_eq]
    simp
  rw [hx, List.take_left] at hslots
  exact h xs ys ⟨slots_fit_frozen hmatch.1 hslots, hmatch.2⟩ hcoords hsize hw hproper

open Finset

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

theorem testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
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
      rw [sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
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

/-- Verify that each next divisor touches the current interval, then extend. -/
def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

theorem cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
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
      ext d
      simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

theorem cover_of_verified_divisor_interval {n a b : ℕ} {ds ws : List ℕ}
    (hnodup : (ds ++ ws).Nodup)
    (hdiv : ∀ d ∈ ds ++ ws, d ∣ n ∧ d < n)
    (hbit : bitIntervalOk ds a b = true)
    (hgrow : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  have hnd := (List.nodup_append.mp hnodup).1
  have hc := cover_of_growIntervalOk hnodup (cover_of_bitIntervalOk hnd hbit) hgrow
  intro x hlo hhi
  obtain ⟨t, ht, hs⟩ := hc x hlo hhi
  exact ⟨t, fun d hd => Nat.mem_properDivisors.mpr (hdiv d (List.mem_toFinset.mp (ht hd))), hs⟩

theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (hDE : D ⊆ E)
    (h : Covered D a b) : Covered E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans hDE, hs⟩

def divisorListOk (n : ℕ) (ds : List ℕ) : Bool :=
  tightlySorted ds && ds.all (fun d => decide (d ∣ n ∧ d < n))

theorem divisorListOk_sound {n : ℕ} {ds : List ℕ} (h : divisorListOk n ds = true) :
    ds.Nodup ∧ ds.toFinset ⊆ n.properDivisors := by
  simp only [divisorListOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨tightlySorted_nodup h.1, fun d hd => Nat.mem_properDivisors.mpr (h.2 d (List.mem_toFinset.mp hd))⟩

theorem cover_of_validated_bits {n a b : ℕ} {ds : List ℕ}
    (hd : divisorListOk n ds = true) (hb : bitIntervalOk ds a b = true) :
    Covered n.properDivisors a b :=
  cover_mono (divisorListOk_sound hd).2 (cover_of_bitIntervalOk (divisorListOk_sound hd).1 hb)

theorem cover_of_validated_growth {n a b : ℕ} {ds ws : List ℕ}
    (hd : divisorListOk n (ds ++ ws) = true)
    (hb : bitIntervalOk ds a b = true) (hg : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  obtain ⟨hnodup, hsub⟩ := divisorListOk_sound hd
  exact cover_mono hsub (cover_of_growIntervalOk hnodup
    (cover_of_bitIntervalOk (List.nodup_append.mp hnodup).1 hb) hg)

theorem sum_toFinset_of_nodup {ds : List ℕ} (h : ds.Nodup) :
    ∑ d ∈ ds.toFinset, d = ds.sum := by
  simpa using List.sum_toFinset (fun x : ℕ => x) h

theorem cover_reflected_bits {n a b : ℕ} {small ds : List ℕ}
    (hd : divisorListOk n ds = true) (hsmall : small.toFinset ⊆ ds.toFinset)
    (hs : small.Nodup) (hb : bitIntervalOk small a b = true)
    (hab : a ≤ b) (hb' : b ≤ ds.sum) :
    Covered n.properDivisors (ds.sum - b) (ds.sum - a) := by
  obtain ⟨hnd, hsub⟩ := divisorListOk_sound hd
  have hc := cover_mono hsmall (cover_of_bitIntervalOk hs hb)
  rw [← sum_toFinset_of_nodup hnd] at hb' ⊢
  exact cover_mono hsub (subsetSumIntervalReflect hc hab hb')

def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ → List ℕ)
    (fun xs ys => xs ++ ys) (fun _ merge xs ys =>
      List.casesOn xs ys (fun x xt =>
        List.casesOn ys xs (fun y yt =>
          cond (Nat.ble x y) (x :: merge xt ys) (y :: merge xs yt))))

/-- Produce candidate divisors by merging scaled copies. The list is independently
checked for ordering, divisibility and coverage by the certificate checker. -/
def sortedDivisors : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs =>
    let ds := sortedDivisors fs
    Nat.rec (motive := fun _ => List ℕ) ds
      (fun i xs => mergeDivisors ((i+2)*ds.length) ds (xs.map (Nat.mul p))) e

def smallPrefix : ℕ → List ℕ → List ℕ
  | _, [] => []
  | room, d :: ds => if d ≤ room then d :: smallPrefix (room - d) ds else []

def highestPresent : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | fuel + 1, bits, lo =>
    let mid := lo + 2 ^ fuel
    if bits >>> mid = 0 then highestPresent fuel bits lo
    else highestPresent fuel bits mid

def effectiveLow (bits total : ℕ) : ℕ :=
  let mask := 2 ^ (total / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else highestPresent 10 missing 0 + 1

def nextThreshold (b : Box) : ℕ :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  let bound := s / (2 * n - s)
  2 * ((bound + 1) / 2) + 1

theorem nextThreshold_odd (b : Box) : Odd (nextThreshold b) :=
  ⟨_, rfl⟩

theorem threshold_odd_product_le {b : Box} {q : ℕ} (hq : Odd q)
    (hlt : q < nextThreshold b)
    (hdef : divisorSum b.minimum < 2 * number b.minimum) :
    (2 * number b.minimum - divisorSum b.minimum) * q ≤ divisorSum b.minimum := by
  let d := 2 * number b.minimum - divisorSum b.minimum
  have hd : 0 < d := Nat.sub_pos_of_lt hdef
  let k := divisorSum b.minimum / d
  have hqk : q ≤ k := by
    obtain ⟨a, ha⟩ := hq
    change q < 2 * ((k + 1) / 2) + 1 at hlt
    omega
  exact (Nat.mul_le_mul_left d hqk).trans (Nat.mul_div_le _ _)

def chooseWideSlot (b : Box) : Option ℕ :=
  let num := (b.slots.map Slot.upperNum).prod
  let den := (b.slots.map Slot.upperDen).prod
  let limit := if b.remaining = 1 then
      if num < 2 * den && (2 * den - 1) / (2 * den - num) - b.next < 20
      then b.next else 0
    else if b.remaining = 2 && 100 < b.next then b.next * b.next else b.next
  ((b.slots.zipIdx.filter (fun (s, _) => !s.fixed)).foldl
    (fun best (s, i) =>
      let key := s.prime ^ (s.exponent + 1)
      if (limit = 0 || b.remaining = 0 || key < limit) &&
        key < best.1
      then (key, some i) else best)
    (b.slots.foldl (fun n s => max n (s.prime ^ (s.exponent + 1) + 1)) 1, none)).2

open Finset

/-- Each weight is at most `G` plus the sum of the preceding weights. -/
def PrefixGapBound : ℕ → List ℕ → Prop
  | _, [] => True
  | G, d :: ds => d ≤ G ∧ PrefixGapBound (G + d) ds

theorem PrefixGapBound.scale {G : ℕ} {ds : List ℕ} (h : PrefixGapBound G ds) (v : ℕ) :
    PrefixGapBound (v * G) (ds.map (v * ·)) := by
  induction ds generalizing G with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := h
    exact ⟨Nat.mul_le_mul_left v hd, by simpa only [Nat.mul_add] using ih hs⟩

theorem growIntervalOk_of_prefixGapBound {C T G : ℕ} {ws : List ℕ}
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    growIntervalOk C (T - C) ws = true := by
  induction ws generalizing T G with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, htail⟩ := hgap
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show T - C + w = T + w - C by omega]
    exact ih htail (by omega)

/-- Append fresh weights in order to a covered central interval. The budget
allows each weight to exceed its preceding weights' sum by at most `G`. -/
theorem cover_of_fresh_prefixGapBound {D : Finset ℕ} {ws : List ℕ} {C T G : ℕ}
    (hcover : Covered D C (T - C)) (hnd : ws.Nodup) (hfresh : Disjoint D ws.toFinset)
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    Covered (D ∪ ws.toFinset) C (T + ws.sum - C) := by
  have hnodup : (D.toList ++ ws).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _, hnd, ?_⟩
    intro d hd d' hd' h
    subst d'
    exact (Finset.disjoint_left.mp hfresh) (Finset.mem_toList.mp hd) (List.mem_toFinset.mpr hd')
  have hg := cover_of_growIntervalOk hnodup (by simpa using hcover)
    (growIntervalOk_of_prefixGapBound hgap hwidth)
  simpa only [List.toFinset_append, Finset.toList_toFinset, show T - C + ws.sum = T + ws.sum - C by omega]
    using hg

theorem sumDivisors_coprime_prime_power {u p : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (b : ℕ) : (∑ d ∈ (u * p ^ b).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (b + 1), p ^ j := by
  rw [((hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right b).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp]

theorem sumProperDivisors_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) =
      (∑ d ∈ (u * p ^ a).properDivisors, d) + p ^ (a + 1) * (∑ d ∈ u.properDivisors, d) + u * p ^ a := by
  let hsum := sumDivisors_coprime_prime_power hp hpu
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      (∑ d ∈ (u * p ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * p ^ (a + 1) := by
    rw [hsum, hsum, sum_range_succ, Nat.mul_add]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  omega

/-- Raise the exponent of `p` by appending the scaled proper divisors of `u`,
then the old full number `m`. The two budget tests express the first interval
lift with additive inequalities over naturals. -/
theorem cover_raise_coprime_prime_power {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let n := u * p ^ (a + 1)
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m n v T U hcover hscaled hlast
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hp.pos _
  have hm : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hn : n = m * p := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro hvm
    apply hpu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm p, mul_comm u] using hvm
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact ⟨e, hds ▸ List.mem_toFinset.mpr he, heq.symm⟩
  have hfresh : Disjoint m.properDivisors ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := hval hd'
    exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hsum : ws.sum = v * U := by
    unfold U
    rw [← hds, sum_toFinset_of_nodup hnd]
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have hc := cover_of_fresh_prefixGapBound hcover hws hfresh (hgap.scale v) hscaled
  rw [hsum] at hc
  have hnot : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := hval h
      exact hvnot ⟨e, he⟩
  have hmore := subsetSumIntervalInsert hnot hc (by omega : C + m ≤ T + v * U - C + 1)
  have hsub : insert m (m.properDivisors ∪ ws.toFinset) ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m p
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_properDivisors.mpr
        ⟨(Nat.mem_properDivisors.mp hd).1.trans hmdvd, (Nat.mem_properDivisors.mp hd).2.trans hmlt⟩
    · obtain ⟨e, he, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have htotal : (∑ d ∈ n.properDivisors, d) = T + v * U + m :=
    sumProperDivisors_raise_coprime_prime_power (a := a) hp hpu
  rw [htotal, show T + v * U + m - C = T + v * U - C + m by omega]
  exact cover_mono hsub hmore

theorem mul_sumProperDivisors_le_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    p * (∑ d ∈ (u * p ^ a).properDivisors, d) ≤ (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) := by
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      p * (∑ d ∈ (u * p ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_coprime_prime_power hp hpu (a + 1), sumDivisors_coprime_prime_power hp hpu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hm : u * p ^ (a + 1) = p * (u * p ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hm]
  omega

/-- If the first interval lift succeeds with a positive lower endpoint, the
same ordered cofactor divisors and budget tests certify all higher exponents. -/
theorem cover_raise_coprime_prime_power_add {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hC : 0 < C) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    ∀ j : ℕ, let n := u * p ^ (a + j)
      Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m v T U hcover hscaled hlast j
  let M (b : ℕ) := u * p ^ b
  let V (b : ℕ) := p ^ (b + 1)
  let S (b : ℕ) := ∑ d ∈ (M b).properDivisors, d
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) :
      p * x + 2 * C ≤ p * y + 1 := by
    have hm := Nat.mul_le_mul_left p (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hp.pos
    omega
  have hstep (b : ℕ) (hc : Covered (M b).properDivisors C (S b - C))
      (hs : V b * G + 2 * C ≤ S b + 1) (hl : M b + 2 * C ≤ S b + V b * U + 1) :
      Covered (M (b + 1)).properDivisors C (S (b + 1) - C) ∧
      V (b + 1) * G + 2 * C ≤ S (b + 1) + 1 ∧
      M (b + 1) + 2 * C ≤ S (b + 1) + V (b + 1) * U + 1 := by
    have hM : M (b + 1) = p * M b := by
      unfold M
      rw [pow_succ]
      ac_rfl
    have hV : V (b + 1) = p * V b := by simp only [V, pow_succ']
    have hS : p * S b ≤ S (b + 1) := mul_sumProperDivisors_le_raise_coprime_prime_power hp hpu
    refine ⟨cover_raise_coprime_prime_power (a := b) hu hp hpu hnd hds hgap hc hs hl, ?_, ?_⟩
    · rw [hV, mul_assoc]
      exact (hpush hs).trans (Nat.add_le_add_right hS 1)
    · rw [hM, hV, mul_assoc p (V b) U]
      have hh := hpush hl
      rw [Nat.mul_add] at hh
      exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hS _) 1)
  have hall (i : ℕ) : Covered (M (a + i)).properDivisors C (S (a + i) - C) ∧
      V (a + i) * G + 2 * C ≤ S (a + i) + 1 ∧
      M (a + i) + 2 * C ≤ S (a + i) + V (a + i) * U + 1 := by
    induction i with
    | zero => exact ⟨hcover, hscaled, hlast⟩
    | succ i ih => exact hstep (a + i) ih.1 ih.2.1 ih.2.2
  exact (hall j).1

/-- Each proper divisor is at most `g` plus the sum of the smaller proper divisors. -/
def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

theorem sum_filtered_toFinset_eq_listSum {ds : List ℕ} (hnd : ds.Nodup) (d : ℕ) :
    (∑ x ∈ ds.toFinset.filter (· < d), x) = (ds.filter (fun x => decide (x < d))).sum := by
  rw [← sum_toFinset_of_nodup (hnd.filter (fun x => decide (x < d))), List.toFinset_filter]
  simp

theorem prefixGapBound_of_sortedLT {ds : List ℕ} {g : ℕ} (hs : ds.SortedLT)
    (hg : ∀ d ∈ ds, d ≤ g + (ds.filter (fun x => decide (x < d))).sum) :
    PrefixGapBound g ds := by
  induction ds generalizing g with
  | nil => trivial
  | cons w ds ih =>
    obtain ⟨hsmall, htail⟩ := List.pairwise_cons.mp hs.pairwise
    refine ⟨?_, ih htail.sortedLT ?_⟩
    · have hnil : ds.filter (fun d => decide (d < w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        simpa only [decide_eq_true_eq] using not_lt_of_gt (hsmall d hd)
      have hw := hg w List.mem_cons_self
      simpa [List.filter_cons, hnil] using hw
    · intro d hd
      have hh := hg d (List.mem_cons_of_mem _ hd)
      simpa [List.filter_cons, hsmall d hd, Nat.add_assoc] using hh

/-- Sorting the proper divisors gives a duplicate-free increasing list
whose prefix gap is bounded by `g`. -/
theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d hmem
  rw [← sum_filtered_toFinset_eq_listSum (Finset.sort_nodup _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr hmem)

def HasSubsetSum (D : Finset ℕ) (x : ℕ) : Prop := ∃ t ⊆ D, ∑ d ∈ t, d = x

def DenseLowSums (D : Finset ℕ) (C G : ℕ) : Prop :=
  ∀ j, j + G ≤ C → ∃ x, j ≤ x ∧ x < j + G ∧ HasSubsetSum D x

theorem DenseLowSums.mono {D E : Finset ℕ} {C G : ℕ} (h : DenseLowSums D C G)
    (hsub : D ⊆ E) : DenseLowSums E C G := by
  intro j hj
  obtain ⟨x, hx, hy, t, ht, hs⟩ := h j hj
  exact ⟨x, hx, hy, t, ht.trans hsub, hs⟩

theorem gapUpTo_of_central_and_low {n C G : ℕ}
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ n.properDivisors, d)
    (hcovered : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hlow : DenseLowSums n.properDivisors C G) : GapUpTo n G := by
  intro d hd
  let D := n.properDivisors
  let T := ∑ v ∈ D, v
  let S := ∑ v ∈ D.filter (· < d), v
  change d ≤ G + S
  by_contra! hgap
  have hdT : d ≤ T := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  have hC' : 2 * C ≤ T := hC
  have hgap' : S + G < d := by omega
  obtain ⟨x, hx, hx', t, hsub, hsum⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ HasSubsetSum D x := by
    by_cases hS : S < C
    · by_cases hspace : S + 1 + G ≤ C
      · obtain ⟨x, hx, hx', hp⟩ := hlow (S + 1) hspace
        exact ⟨x, by omega, by omega, hp⟩
      · have hc := hcovered C le_rfl (by omega : C ≤ T - C)
        exact ⟨C, hS, by omega, hc⟩
    · by_cases hS' : S < T - C
      · have hc := hcovered (S + 1) (by omega) (by omega : S + 1 ≤ T - C)
        exact ⟨S + 1, by omega, by omega, hc⟩
      · let j := T - (S + G)
        have hj : j + G ≤ C := by dsimp [j]; omega
        obtain ⟨z, hz, hz', t, ht, hs⟩ := hlow j hj
        have ht' := sum_sdiff (f := fun v : ℕ => v) ht
        change (∑ v ∈ D \ t, v) + (∑ v ∈ t, v) = T at ht'
        refine ⟨T - z, ?_, ?_, D \ t, sdiff_subset, ?_⟩
        · dsimp [j] at hz'
          omega
        · dsimp [j] at hz
          omega
        · omega
  have hsmall : t ⊆ D.filter (· < d) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hsub hv, ?_⟩
    have hle : v ≤ ∑ k ∈ t, k := single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hv
    omega
  have hle : (∑ v ∈ t, v) ≤ S := sum_le_sum_of_subset hsmall
  omega

/-- Bit j is set if some subset sum is in [j,j+G). -/
def windowBits (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | G+1 => windowBits bits G ||| (bits >>> G)

theorem windowBits_hit {bits j G : ℕ} (h : (windowBits bits G).testBit j = true) :
    ∃ i < G, bits.testBit (j+i) = true := by
  induction G with
  | zero => simp [windowBits] at h
  | succ G ih =>
    rw [windowBits, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨i,hi,hit⟩ := ih h
      exact ⟨i, by omega, hit⟩
    · exact ⟨G, by omega, by simpa [Nat.add_comm] using h⟩

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let mask := 2^(C+1-G)-1
  Nat.beq (windowBits (subsetBits ds) G &&& mask) mask

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, Nat.beq_eq] at h
  have bit := congrArg (fun n : ℕ => n.testBit j) h
  have lt : j < C+1-G := by omega
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true lt, Bool.and_true] at bit
  obtain ⟨i, hi, hbit⟩ := windowBits_hit bit
  exact ⟨j+i, by omega, by omega, testBit_subsetBits hn hbit⟩

def lowModulusOk (ds : List ℕ) (C M : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range C).all (fun i => !(decide (M ∣ i)) || bits.testBit i)

theorem lowModulusOk_sound {ds : List ℕ} {C M : ℕ} (hn : ds.Nodup)
    (h : lowModulusOk ds C M = true) : ∀ i < C, M ∣ i → HasSubsetSum ds.toFinset i := by
  intro i hi hd
  simp only [lowModulusOk, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact testBit_subsetBits hn ((h i hi).resolve_left fun hno => hno hd)

theorem pseudoperfect_of_central_and_modulus {n C M : ℕ}
    (hA : n.Abundant) (hc : C ≤ n)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hsmall : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x)
    (hm : M ∣ 2 * n) (hs : M ∣ ∑ d ∈ n.divisors, d) : n.Pseudoperfect := by
  let T := ∑ d ∈ n.properDivisors, d
  let excess := T - n
  have ha : n < T := hA
  have heq := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change (∑ d ∈ n.divisors, d) = T + n at heq
  have hdvd : M ∣ excess := by
    have hd := Nat.dvd_sub hs hm
    rwa [heq, show T + n - 2 * n = excess by dsimp [excess]; omega] at hd
  have hwitness : HasSubsetSum n.properDivisors excess := by
    by_cases h : excess < C
    · exact hsmall excess h hdvd
    · exact hcover excess (by omega) (by dsimp [excess]; omega : excess ≤ T - C)
  obtain ⟨t, ht, hsum⟩ := hwitness
  refine ⟨hA.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ v ∈ n.properDivisors \ t, v) + (∑ v ∈ t, v) = T at hdiff
  dsimp [excess] at hsum
  omega

open Finset

/-- Append fresh weights in increasing order. The sum of the fresh weights
smaller than `d` is the extra budget available when inserting `d`. -/
theorem cover_of_fresh_finset_steps {D E : Finset ℕ} {C T : ℕ}
    (hcover : Covered D C (T - C)) (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (T + (∑ x ∈ E, x) - C) := by
  induction E using Finset.induction_on_max with
  | empty => simpa using hcover
  | insert d E hlt ih =>
    have hnd : d ∉ E := fun hd => (lt_irrefl d) (hlt d hd)
    have hfilter (x : ℕ) (hx : x ≤ d) : (insert d E).filter (· < x) = E.filter (· < x) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge hx)]
    have hc := ih (hdis.mono_right (Finset.subset_insert _ _)) (fun x hx => by
      have h := hstep x (Finset.mem_insert_of_mem hx)
      rwa [hfilter x (hlt x hx).le] at h)
    have hb := hstep d (Finset.mem_insert_self _ _)
    rw [hfilter d le_rfl, Finset.filter_true_of_mem hlt] at hb
    have hnot : d ∉ D ∪ E := by
      have hdD : d ∉ D := fun hd =>
        (Finset.disjoint_left.mp hdis) hd (Finset.mem_insert_self _ _)
      simp [hdD, hnd]
    have hc' := subsetSumIntervalInsert hnot hc (by omega : C + d ≤ T + (∑ x ∈ E, x) - C + 1)
    rw [Finset.sum_insert hnd, Finset.union_insert]
    rw [show T + (d + ∑ x ∈ E, x) - C = T + (∑ x ∈ E, x) - C + d by omega]
    exact hc'

/-- A gap bound for the old proper divisors gives a central interval lift
for a prime already present. The divisors of the prime-free cofactor supply
a disjoint budget for the new weights. -/
theorem cover_raise_existing_prime {u q a C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (ha : 0 < a) :
    let n := u * q ^ a
    let T := ∑ d ∈ n.properDivisors, d
    GapUpTo n G → Covered n.properDivisors C (T - C) →
    q * G + 2 * C ≤ (∑ d ∈ u.divisors, d) + 1 →
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  intro n T hgap hcover hbound
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hn : 0 < n := Nat.mul_pos hu (pow_pos hq.pos a)
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors := by
    exact (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hqn : q ∣ n := by
    have hqa : q ∣ q ^ a := by
      simpa only [pow_one] using pow_dvd_pow q ha
    exact dvd_mul_of_dvd_right hqa u
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha
    have hult : u < n := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (dvd_mul_right u (q ^ a)), (Nat.le_of_dvd hu hdu).trans_lt hult⟩
  have hstep (d : ℕ) (hd : d ∈ E) :
      d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1 := by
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
          exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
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
    change _ ≤ q * G + q * (∑ x ∈ D.filter (· < w), x) at hgw
    rw [← hIsum] at hgw
    change _ ≤ T + (∑ x ∈ E.filter (· < q * w), x) at htot
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  change Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) at hf
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf

theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h, hdlt.trans_le (Nat.le_of_dvd hm h)⟩

/-- Increasing the exponents of primes already present preserves the
central interval if each prime passes the lift budget at the original core. -/
theorem cover_mul_existing_prime_factors {u k C G : ℕ} (hu : 0 < u) (hk : 0 < k)
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hcovered : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hlow : DenseLowSums u.properDivisors C G)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ k →
      q ∣ u ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] u).divisors, d) + 1) :
    Covered (u * k).properDivisors C ((∑ d ∈ (u * k).properDivisors, d) - C) := by
  revert hk hprimes
  induction k using induction_on_primes with
  | zero => omega
  | one =>
    intro _ _
    simpa using hcovered
  | prime_mul q k hq ih =>
    intro hkq hprimes
    have hk : 0 < k := Nat.pos_of_mul_pos_left hkq
    have hcov := ih hk (fun p hp hpk => hprimes p hp (dvd_mul_of_dvd_right hpk q))
    let n := u * k
    have hn : 0 < n := Nat.mul_pos hu hk
    have hun : u ∣ n := dvd_mul_right u k
    have hsub := properDivisorSubsetOfDvd hn hun
    have hgap : GapUpTo n G :=
      gapUpTo_of_central_and_low hG (hC.trans (Finset.sum_le_sum_of_subset hsub))
        hcov (hlow.mono hsub)
    obtain ⟨hqu, hbound⟩ := hprimes q hq (dvd_mul_right q k)
    let v := ordCompl[q] n
    have hv : 0 < v := Nat.ordCompl_pos q hn.ne'
    have hqv : ¬ q ∣ v := hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hn.ne')
    have hqn : q ∣ n := dvd_mul_of_dvd_left hqu k
    have ha : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.ne' hqn
    have hvn : v * q ^ n.factorization q = n :=
      (mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self n q)
    have hsubv : (ordCompl[q] u).divisors ⊆ v.divisors :=
      Nat.divisors_subset_of_dvd hv.ne' (Nat.ordCompl_dvd_ordCompl_of_dvd hun q)
    have hbudget : q * G + 2 * C ≤ (∑ d ∈ v.divisors, d) + 1 :=
      hbound.trans (Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsubv) 1)
    have hlift := cover_raise_existing_prime (C := C) (G := G) hv hq hqv ha
      (by simpa only [hvn] using hgap) (by simpa only [hvn] using hcov) hbudget
    simpa only [hvn, n, Nat.mul_assoc, mul_comm k q] using hlift

theorem coprime_coordinateProduct {p : ℕ} {xs : Coordinates} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (number xs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [← pow_one p]
  exact Nat.coprime_pow_primes _ _ hp (hv x hx) (hf x hx)

theorem erase_coordinate {fs : Coordinates} {p e : ℕ}
    (hv : PrimeCoordinates fs) (hm : (p, e) ∈ fs) :
    let rest := fs.erase (p, e)
    PrimeCoordinates rest ∧ p.Prime ∧ ¬p ∣ number rest ∧ number fs = number rest * p ^ e := by
  intro rest
  have hrest : PrimeCoordinates rest :=
    ⟨fun x hx => hv.1 x (List.erase_subset hx), hv.2.erase (p, e)⟩
  have hp := hv.1 (p, e) hm
  have hpw : (fs.map Prod.fst).Pairwise (· ≠ ·) :=
    List.pairwise_map.mpr (hv.2.imp fun h => Nat.ne_of_lt h)
  have hperm := List.perm_cons_erase hm
  have hn : p ∉ rest.map Prod.fst := by
    have hd := (hperm.map Prod.fst).nodup_iff.mp hpw
    exact (List.nodup_cons.mp hd).1
  have hfresh (x : ℕ × ℕ) (hx : x ∈ rest) : p ≠ x.1 := by
    intro he
    apply hn
    rw [he]
    exact List.mem_map_of_mem hx
  refine ⟨hrest, hp, hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp hrest.1 hfresh), ?_⟩
  have hnum := (hperm.map (fun x => x.1 ^ x.2)).prod_nat
  simpa [number, Nat.mul_comm] using hnum

/-- A covered interval reaching the midpoint of the full divisor total
extends to its reflection by taking complements. -/
theorem cover_proper_central {n lo hi : ℕ}
    (h : Covered n.properDivisors lo hi) (hlo : lo ≤ hi)
    (hhi : hi ≤ ∑ d ∈ n.properDivisors, d)
    (hmid : (∑ d ∈ n.properDivisors, d) / 2 ≤ hi) :
    Covered n.properDivisors lo ((∑ d ∈ n.properDivisors, d) - lo) := by
  intro x hx hy
  by_cases hx' : x ≤ hi
  · exact h x hx hx'
  · exact subsetSumIntervalReflect h hlo hhi x (by omega) hy

structure CentralCoverData where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ

def CentralCoverData.ok (data : CentralCoverData) (n total : ℕ) : Bool :=
  let high := data.seedHigh + data.growth.sum
  divisorListOk n (data.seed ++ data.growth) &&
    bitIntervalOk data.seed data.low data.seedHigh &&
    growIntervalOk data.low data.seedHigh data.growth &&
    decide (data.low ≤ high ∧ high ≤ total ∧ total / 2 ≤ high)

theorem CentralCoverData.sound {data : CentralCoverData} {n total : ℕ}
    (hsum : ∑ d ∈ n.properDivisors, d = total) (h : data.ok n total = true) :
    Covered n.properDivisors data.low (total - data.low) := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← hsum]
  exact cover_proper_central (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2)
    h.2.1 (hsum.symm ▸ h.2.2.1) (hsum.symm ▸ h.2.2.2)

theorem properDivisors_subset_of_dvd {u v : ℕ} (hv : 0 < v) (huv : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hd.trans huv, hlt.trans_le (Nat.le_of_dvd hv huv)⟩

def CentralCoverData.growUntil (low target : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | high, d :: ds =>
    if high < target && low + d ≤ high + 1 then
      d :: CentralCoverData.growUntil low target (high + d) ds
    else []

def buildCentralCover (fs : Coordinates) : CentralCoverData :=
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let seed := smallPrefix 1024 ds
  let low := effectiveLow (subsetBits seed) seed.sum
  let high := seed.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop seed.length)
  ⟨seed, growth, low, high⟩

/-- The modulus carried by the minimum prefix and the divisor sums at its
fixed exponents. -/
def paletteModulus (b : Box) : ℕ :=
  Nat.gcd (2 * number b.minimum)
    ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

theorem fixedPowerSum_prod_dvd {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) :
    ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod ∣ divisorSum xs := by
  induction hfit with
  | nil => simp [divisorSum]
  | @cons s x ss xs hs _ ih =>
    cases hf : s.fixed
    · simpa [List.filter_cons, hf, divisorSum] using
        dvd_mul_of_dvd_right ih (powerSum x.1 x.2)
    · have hsum : powerSum s.prime s.exponent = powerSum x.1 x.2 := by
        rw [hs.2.1, hs.2.2.2 hf]
      simpa [List.filter_cons, hf, hsum, divisorSum] using
        Nat.mul_dvd_mul (dvd_rfl : powerSum x.1 x.2 ∣ powerSum x.1 x.2) ih

/-- The modulus survives all admissible exponent increases, and adjoining
any tail preserves both divisibilities. -/
theorem paletteModulus_dvd_append {b : Box} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits b.slots xs) (tail : Coordinates) :
    paletteModulus b ∣ 2 * number (xs ++ tail) ∧
      paletteModulus b ∣ divisorSum (xs ++ tail) := by
  constructor
  · have hmin : number b.minimum ∣ number xs := minimum_dvd hfit
    have hg : paletteModulus b ∣ 2 * number b.minimum := Nat.gcd_dvd_left _ _
    rw [number_append]
    exact hg.trans (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left hmin _))
  · have hg : paletteModulus b ∣
        ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod :=
      Nat.gcd_dvd_right _ _
    rw [divisorSum_append]
    exact dvd_mul_of_dvd_left (hg.trans (fixedPowerSum_prod_dvd hfit)) _

theorem number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact fun q hq hd => (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @cons s x ss xs hx htail ih =>
    obtain ⟨hq, he, hle, hfix⟩ := hx
    obtain ⟨k, hk, hnumber, hprimes⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Nat.mul_pos (pow_pos (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, hnumber]
      rw [← he, ← Nat.add_sub_of_le hle, pow_add]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have hzero : extra = 0 := by dsimp [extra]; rw [hfix hf]; simp
            rw [hzero, pow_zero] at h
            exact (hp.ne_one (Nat.dvd_one.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (Nat.dvd_prime hs).mp (hp.dvd_of_dvd_pow h) with h | hp'
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, hp'.symm⟩
      · obtain ⟨t, ht, hfix', heq⟩ := hprimes p hp h
        exact ⟨t, List.mem_cons_of_mem _ ht, hfix', heq⟩

theorem coprime_coordinate_concat {xs ys : Coordinates} (hv : PrimeCoordinates (xs ++ ys)) :
    (number xs).Coprime (number ys) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  have hy' := hv.1 y (List.mem_append_right _ hy)
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  exact coprime_coordinateProduct hy'
    (primeCoordinates_left hv).1 (fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx y hy).ne.symm)

theorem properSum_of_validCoordinates {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∑ d ∈ (number fs).properDivisors, d = divisorSum fs - number fs := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hs
  omega

theorem CentralCoverData.seed_sound {data : CentralCoverData} {n T : ℕ}
    (hok : data.ok n T = true) : data.seed.Nodup ∧ data.seed.toFinset ⊆ n.properDivisors := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hnodup, hseed⟩ := divisorListOk_sound hok.1.1.1
  refine ⟨(List.nodup_append.mp hnodup).1, ?_⟩
  intro x hx
  exact hseed (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))

open Finset

/-- At each known prime, check the two inequalities for lifting the cover
to all powers of that prime. -/
def knownTailLiftOk (C G : ℕ) (pre : Coordinates) : Coordinates → Bool
  | [] => true
  | (p, e) :: ys =>
    let m := number pre
    let T := divisorSum pre - m
    decide (p * G + 2 * C ≤ T + 1 ∧ m + 2 * C ≤ (p + 1) * T + 1) &&
      knownTailLiftOk C G (pre ++ [(p, e)]) ys

theorem knownTailLiftOk_sound {pre ys : Coordinates} {C G : ℕ}
    (hv : PrimeCoordinates (pre ++ ys)) (hC : 0 < C) (hG : 0 < G)
    (hCT : 2 * C ≤ ∑ d ∈ (number pre).properDivisors, d)
    (hlow : DenseLowSums (number pre).properDivisors C G)
    (hcovered : Covered (number pre).properDivisors C
      ((∑ d ∈ (number pre).properDivisors, d) - C))
    (hok : knownTailLiftOk C G pre ys = true) :
    Covered (number (pre ++ ys)).properDivisors C
      ((∑ d ∈ (number (pre ++ ys)).properDivisors, d) - C) := by
  induction ys generalizing pre with
  | nil => simpa only [List.append_nil] using hcovered
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    let m := number pre
    let T := ∑ d ∈ m.properDivisors, d
    let new := pre ++ [(p, e)]
    have hpre := primeCoordinates_left hv
    have hm : 0 < m := number_pos hpre.1
    have hp : p.Prime := hv.1 (p, e) (List.mem_append_right _ (by simp))
    have hnot : ¬ p ∣ m := by
      apply hp.coprime_iff_not_dvd.mp
      exact coprime_coordinateProduct hp hpre.1 fun x hx =>
        ((List.pairwise_append.mp hv.2).2.2 x hx (p, e) (by simp)).ne.symm
    have hT : T = divisorSum pre - m := properSum_of_validCoordinates hpre
    simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hlift := cover_raise_coprime_prime_power_add (a := 0) hm hp hnot hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _)
      (gapUpTo_of_central_and_low hG hCT hcovered hlow).prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hlift
    have hs : p * G + 2 * C ≤ T + 1 := by rw [hT]; exact hok.1.1
    have hl : m + 2 * C ≤ T + p * T + 1 := by
      rw [hT]
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm (p * _)] using hok.1.2
    have heq : number new = m * p ^ e := by
      rw [number_append, number_cons, show number [] = 1 from rfl, Nat.mul_one]
    have hv' : PrimeCoordinates (new ++ ys) := by
      simpa only [new, List.append_assoc, List.singleton_append] using hv
    have hm' : 0 < number new := number_pos (primeCoordinates_left hv').1
    have hsub := properDivisors_subset_of_dvd hm' (heq.symm ▸ dvd_mul_right m (p ^ e))
    have hnew := ih hv' (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub)
      (heq.symm ▸ hlift hcovered hs hl e) hok.2
    simpa only [new, List.append_assoc, List.singleton_append] using hnew

theorem prefixCoverFromData {b : Box} {G k : ℕ}
    (hv : PrimeCoordinates b.minimum) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    data.ok (number pre) (divisorSum pre - number pre) = true →
    2 * data.low ≤ divisorSum pre - number pre →
    0 < data.low → 0 < G → lowDensityOk data.seed data.low G = true →
    knownTailLiftOk data.low G pre (b.minimum.drop k) = true →
    Covered (number b.minimum).properDivisors data.low
      (divisorSum b.minimum - number b.minimum - data.low) ∧
    data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors := by
  intro pre data hdata hCT hC hG hlow htail
  let ys := b.minimum.drop k
  have heq : pre ++ ys = b.minimum := List.take_append_drop k _
  have hv' : PrimeCoordinates (pre ++ ys) := heq.symm ▸ hv
  have hpre := primeCoordinates_left hv'
  have hsum := properSum_of_validCoordinates hpre
  have hcovered := CentralCoverData.sound hsum hdata
  have ⟨hnd, hsub⟩ := CentralCoverData.seed_sound hdata
  have hdense := (lowDensityOk_sound hnd hlow).mono hsub
  have hc := knownTailLiftOk_sound hv' hC hG
    (hsum.symm ▸ hCT) hdense (hsum.symm ▸ hcovered) htail
  have hdvd : number pre ∣ number b.minimum := by
    rw [← heq, number_append]
    exact dvd_mul_right _ _
  rw [heq, properSum_of_validCoordinates hv] at hc
  exact ⟨hc, hnd, hsub.trans (properDivisors_subset_of_dvd (number_pos hv.1) hdvd)⟩

open Finset

def properSum (u : ℕ) : ℕ := ∑ d ∈ u.properDivisors, d

def excess (u : ℕ) : ℕ := properSum u - u

theorem scaledProperSum (u : ℕ) {k : ℕ} (hk : 0 < k) :
    properSum u * k ≤ properSum (u * k) := by
  let f := fun d : ℕ => d * k
  have hsub : u.properDivisors.image f ⊆ (u * k).properDivisors := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hxd, hxl⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right hxd k, Nat.mul_lt_mul_of_pos_right hxl hk⟩
  unfold properSum
  rw [Finset.sum_mul]
  have he : (∑ d ∈ u.properDivisors.image f, d) = ∑ d ∈ u.properDivisors, f d := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_right hk hab
  rw [← he]
  exact Finset.sum_le_sum_of_subset hsub

theorem tail_pow_le {p : ℕ} {ys : Coordinates} (ht : TailFits p ys) :
    p ^ ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [number]
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨hpq, _, hq, _, he, ht⟩ := ht
    simp only [List.length_cons, number_cons, pow_succ]
    have hfirst : p ≤ q ^ e := hpq.trans (by
      simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ e from he))
    exact (Nat.mul_le_mul (ih (tailFits_weaken (by omega : p ≤ q + 2) ht)) hfirst).trans_eq
      (Nat.mul_comm _ _)

/-- At a tail with r remaining primes, each is at least the next prime q.
Thus A * q^r is a lower bound on the completed number. Compare the
first q for which the interval could fail with the size cutoff. -/
def liftTailCheck (B m t C G : ℕ) (a p : ℕ) : ℕ → Bool
  | 0 => true
  | r + 1 =>
    let q := firstAllowedOdd p 32
    let u := (a * t + 1 - 2 * C) / G
    decide (B ≤ m * a * (u + 1) ^ (r + 1)) &&
      liftTailCheck B m t C G (a * q) (q + 2) r

theorem sizeBoundsHead {B m t C G a p r : ℕ}
    (ht : 2 * C ≤ t * a + 1) (hB : m * a * p ^ r < B)
    (hgate : B ≤ m * a * ((a * t + 1 - 2 * C) / G + 1) ^ r) :
    p * G + 2 * C ≤ t * a + 1 := by
  let z := a * t + 1 - 2 * C
  have hlim : p ≤ z / G := by
    by_contra! hbad
    have hpow := Nat.pow_le_pow_left (show z / G + 1 ≤ p by omega) r
    exact (hB.not_ge (hgate.trans (Nat.mul_le_mul_left (m * a) hpow)))
  have hmul := (Nat.mul_le_mul_right G hlim).trans
    (by simpa only [mul_comm] using (Nat.mul_div_le z G))
  rw [mul_comm t a] at ht ⊢
  dsimp [z] at hmul
  omega

theorem liftTailCheck_sound {B m t C G P a p u k : ℕ} {ys : Coordinates}
    (hm : 0 < m) (hC : 0 < C) (hG : 0 < G) (htC : 2 * C ≤ t)
    (hlarge : m + 2 * C - 1 ≤ (P + 1) * t)
    (hu : u = m * k) (hk : 0 < k) (ha : a ≤ k) (ha0 : 0 < a)
    (hT : t * k ≤ properSum u) (hp : P ≤ p) (hodd : Odd p)
    (htail : TailFits p ys) (hv : PrimeCoordinates ys) (hcop : u.Coprime (number ys))
    (hsize : u * number ys < B) (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C (properSum u - C))
    (hcheck : liftTailCheck B m t C G a p ys.length = true) :
    Covered (u * number ys).properDivisors C (properSum (u * number ys) - C) := by
  induction ys generalizing a p u k with
  | nil => simpa [number] using hcover
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨hpq, hqgt, hq, hoq, he, ht⟩ := htail
    have hhead : firstAllowedOdd p 32 ≤ q := firstAllowedOdd_le_prime hodd hoq hq hpq 32
    have hq0 : 0 < q := hq.pos
    have hpow : 0 < q ^ e := pow_pos hq0 _
    have hpowge : firstAllowedOdd p 32 ≤ q ^ e := hhead.trans
      (by simpa using Nat.pow_le_pow_right hq0 (show 1 ≤ e from he))
    have hpos : 0 < u := hu.symm ▸ Nat.mul_pos hm hk
    have hco : u.Coprime q := hcop.of_dvd_right (by
      rw [number_cons]
      exact (dvd_pow_self q he.ne').trans (dvd_mul_right _ _))
    have hnot : ¬ q ∣ u := hq.coprime_iff_not_dvd.mp hco.symm
    have hval : PrimeCoordinates xs :=
      ⟨fun z hz => hv.1 z (List.mem_cons_of_mem _ hz), (List.pairwise_cons.mp hv.2).2⟩
    have hqcop : q.Coprime (number xs) := coprime_coordinateProduct hq hval.1
      (fun z hz => ((List.pairwise_cons.mp hv.2).1 z hz).ne)
    have hta : t * a ≤ properSum u := (Nat.mul_le_mul_left t ha).trans hT
    have htca : 2 * C ≤ t * a := htC.trans (Nat.le_mul_of_pos_right _ ha0)
    have htcu : 2 * C ≤ properSum u := htca.trans hta
    have hmin : m * a * q ^ ((q, e) :: xs).length < B := by
      apply lt_of_le_of_lt _ hsize
      rw [hu]
      apply Nat.mul_le_mul (Nat.mul_le_mul_left _ ha)
      exact tail_pow_le (show TailFits q ((q, e) :: xs) from ⟨le_rfl, hqgt, hq, hoq, he, ht⟩)
    simp only [List.length_cons, liftTailCheck, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    have hsmall : q * G + 2 * C ≤ properSum u + 1 :=
      (sizeBoundsHead (by omega : 2 * C ≤ t * a + 1) hmin hcheck.1).trans
        (Nat.add_le_add_right hta 1)
    have hbudget : u + 2 * C ≤ (q + 1) * properSum u + 1 := by
      have hh : m + (2 * C - 1) ≤ (P + 1) * t := by omega
      have h1 := Nat.mul_le_mul_right k hh
      have h2 := Nat.mul_le_mul (show P + 1 ≤ q + 1 by omega) hT
      rw [Nat.add_mul, Nat.mul_assoc] at h1
      have h3 := Nat.le_mul_of_pos_right (2 * C - 1) hk
      omega
    have hlift := cover_raise_coprime_prime_power_add (a := 0) hpos hq hnot hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _)
      (gapUpTo_of_central_and_low hG htcu hcover hlow).prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hlift
    have hnew : Covered (u * q ^ e).properDivisors C (properSum (u * q ^ e) - C) :=
      hlift hcover hsmall (by
        rw [Nat.add_mul, Nat.one_mul] at hbudget
        change u + 2 * C ≤ properSum u + q * properSum u + 1
        omega) e
    rw [number_cons, ← Nat.mul_assoc] at hsize ⊢
    have hupos : 0 < u * q ^ e := Nat.mul_pos hpos hpow
    have hfpos : 0 < firstAllowedOdd p 32 := (show 0 < p by
      obtain ⟨j, hj⟩ := hodd
      omega).trans_le (firstAllowedOdd_ge _ _)
    have heq : u * q ^ e = m * (k * q ^ e) := by rw [hu, Nat.mul_assoc]
    have hnext := tailFits_weaken (Nat.add_le_add_right hhead 2) ht
    have hodd' : Odd (firstAllowedOdd p 32 + 2) := by
      obtain ⟨j, hj⟩ := firstAllowedOdd_odd hodd 32
      exact ⟨j + 1, by omega⟩
    have hp' : P ≤ firstAllowedOdd p 32 + 2 :=
      hp.trans ((firstAllowedOdd_ge p 32).trans (Nat.le_add_right _ _))
    apply ih heq (Nat.mul_pos hk hpow) (Nat.mul_le_mul ha hpowge)
      (Nat.mul_pos ha0 hfpos) _ hp'
      hodd' hnext hval _ hsize _ hnew hcheck.2
    · rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ hT).trans (scaledProperSum _ hpow)
    · exact Nat.Coprime.mul_left
        (hcop.of_dvd_right (by rw [number_cons]; exact dvd_mul_left _ _))
        (hqcop.pow_left _)
    · exact hlow.mono (properDivisorSubsetOfDvd hupos (dvd_mul_right _ _))

def Box.ClosedWhere (b : Box) (B : ℕ) (Q : ℕ → Prop) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → Q (number (xs ++ ys)) → False

theorem closedWhere_of_closedBelow {b : Box} {B : ℕ} {Q : ℕ → Prop}
    (h : b.ClosedBelow B) : b.ClosedWhere B Q :=
  fun xs ys hm hv hn hw hp _ => h xs ys hm hv hn hw hp

def maxLowGap (data : CentralCoverData) : ℕ :=
  let bits := subsetBits data.seed
  let (_, g) := (List.range (data.low + 1)).foldl (fun (last, g) i =>
    if bits.testBit i then (i, max g (i - last)) else (last, g)) (0, 0)
  g

/-- A certificate uses the first k prime powers to build a short interval,
then lifts it across the known coordinates and the size bounded tail. -/
def coverCheck (B C₀ : ℕ) (b : Box) (k : ℕ) : Bool :=
  let fs := b.minimum
  let ns := number fs
  let T := divisorSum fs - ns
  let pre := fs.take k
  let data := buildCentralCover pre
  let C := data.low
  let G := maxLowGap data
  decide (0 < C ∧ 0 < G ∧ C ≤ C₀ ∧ C ≤ ns ∧ 2 * C ≤ divisorSum pre - number pre) &&
  decide (b.remaining = 0 ∨ ns + 2 * C - 1 ≤ (b.next + 1) * T) &&
  liftTailCheck B ns T C G 1 b.next b.remaining &&
  b.slots.all (fun s => s.fixed || decide (0 < s.exponent ∧
    s.prime * G + 2 * C ≤ divisorSum (fs.erase s.minimum) + 1)) &&
  knownTailLiftOk C G pre (fs.drop k) &&
  lowDensityOk data.seed C G &&
  data.ok (number pre) (divisorSum pre - number pre)

theorem coverCheck_sound {B C₀ : ℕ} {b : Box} {k : ℕ} {Q : ℕ → Prop}
    (hQ : ∀ u, Q u → C₀ ≤ excess u)
    (hodd : Odd b.next) (hok : coverCheck B C₀ b k = true) :
    b.ClosedWhere B Q := by
  intro xs ys hmatch hv hsize hw _ hqual
  have hxs := primeCoordinates_left hv
  have hys : PrimeCoordinates ys :=
    ⟨fun y hy => hv.1 y (List.mem_append_right _ hy), (List.pairwise_append.mp hv.2).2.1⟩
  have hbase := minimum_valid hmatch.1 hxs
  let fs := b.minimum
  let n := number fs
  let pre := fs.take k
  let data := buildCentralCover pre
  let C := data.low
  let G := maxLowGap data
  let u := number xs
  change PrimeCoordinates fs at hbase
  dsimp only [coverCheck] at hok
  change (decide (0 < C ∧ 0 < G ∧ C ≤ C₀ ∧ C ≤ n ∧ 2 * C ≤ divisorSum pre - number pre) &&
    decide (b.remaining = 0 ∨ n + 2 * C - 1 ≤ (b.next + 1) * (divisorSum fs - n)) &&
    liftTailCheck B n (divisorSum fs - n) C G 1 b.next b.remaining &&
    b.slots.all (fun s => s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * C ≤ divisorSum (fs.erase s.minimum) + 1)) &&
    knownTailLiftOk C G pre (fs.drop k) &&
    lowDensityOk data.seed C G &&
    data.ok (number pre) (divisorSum pre - number pre)) = true at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hc, hg, hc₀, hcn, hcT⟩, hlarge⟩, hcheck⟩, hslots⟩, htail⟩, hlow⟩, hdata⟩ := hok
  obtain ⟨hcert, hsnd, hseedsub⟩ := prefixCoverFromData hbase hdata hcT hc hg hlow htail
  have hbaseT := properSum_of_validCoordinates hbase
  change properSum n = divisorSum fs - n at hbaseT
  have hct : 2 * C ≤ properSum n := by
    have hpre : PrimeCoordinates pre := by
      have hfull : PrimeCoordinates (pre ++ fs.drop k) := by
        rw [show pre ++ fs.drop k = fs from List.take_append_drop k fs]
        exact hbase
      exact primeCoordinates_left hfull
    have hpreT : properSum (number pre) = divisorSum pre - number pre :=
      properSum_of_validCoordinates hpre
    have hdiv : number pre ∣ n := by
      dsimp [n]
      rw [← List.take_append_drop k fs, number_append]
      exact dvd_mul_right _ _
    exact (hpreT.symm ▸ hcT).trans
      (sum_le_sum_of_subset (properDivisorSubsetOfDvd (number_pos hbase.1) hdiv))
  have hfixedLow : DenseLowSums n.properDivisors C G := (lowDensityOk_sound hsnd hlow).mono hseedsub
  have hn : 0 < n := number_pos hbase.1
  have hu : 0 < u := number_pos hxs.1
  obtain ⟨j, hj, heq, hprimes⟩ := number_of_fits_mul hmatch.1
  have heq' : u = n * j := heq
  have hnU : n ∣ u := ⟨j, heq'⟩
  have hsub := properDivisorSubsetOfDvd hu hnU
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ j) :
      q ∣ n ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ fs := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := fs.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hbase hsm
    change PrimeCoordinates rest at hrest
    change ¬ q ∣ number rest at hnot
    have hnumber' : n = number rest * q ^ s.exponent := hnumber
    have hco : ordCompl[q] n = number rest := by
      rw [hnumber', Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot]
    constructor
    · have hdvd : q ^ s.exponent ∣ n := by rw [hnumber']; exact dvd_mul_left _ _
      exact (dvd_pow_self q he.ne').trans hdvd
    · rw [hco, ← divisorSum_eq hrest]
      simpa only [Slot.minimum, hp'] using hbudget
  have hpreCover : Covered u.properDivisors C (properSum u - C) := by
    rw [heq']
    change Covered n.properDivisors C (divisorSum fs - n - C) at hcert
    rw [← hbaseT] at hcert
    exact cover_mul_existing_prime_factors hn hj hg hct hcert hfixedLow hcofactor
  have hfinal : Covered (u * number ys).properDivisors C (properSum (u * number ys) - C) := by
    rcases hlarge with hz | hlarge
    · have ey : ys = [] := List.length_eq_zero_iff.mp (hmatch.2.2.trans hz)
      simpa only [ey, show number [] = 1 from rfl, Nat.mul_one] using hpreCover
    · have hs : properSum n * j ≤ properSum u := heq'.symm ▸ scaledProperSum n hj
      rw [← hbaseT] at hcheck hlarge
      rw [← hmatch.2.2] at hcheck
      rw [number_append] at hsize
      exact liftTailCheck_sound hn hc hg hct hlarge heq' hj hj (by decide) hs
        le_rfl hodd hmatch.2.1 hys (coprime_coordinate_concat hv) hsize
        (hfixedLow.mono hsub) hpreCover hcheck
  rw [number_append] at hw hqual
  have hcn' : C ≤ u * number ys := hcn.trans
    (Nat.le_of_dvd hw.1.pos (hnU.trans (dvd_mul_right _ _)))
  have hex : C ≤ excess (u * number ys) := hc₀.trans (hQ _ hqual)
  have htop : u * number ys ≤ properSum (u * number ys) - C := by
    unfold excess at hex
    omega
  obtain ⟨s, hs, ht⟩ := hfinal _ hcn' htop
  exact hw.2 ⟨hw.1.pos, s, hs, ht⟩

theorem where_split_slot {b : Box} {B i : ℕ} {Q : ℕ → Prop} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedWhere B Q)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).ClosedWhere B Q) :
    b.ClosedWhere B Q := by
  intro xs ys ⟨hf₂, ht, hr⟩ hv hn hw hp hq
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hv hn hw hp hq
  · exact h₂ xs ys ⟨h, ht, hr⟩ hv hn hw hp hq

theorem where_jump_next {ss : List Slot} {B p stop r : ℕ} {Q : ℕ → Prop}
    (hskip : (⟨ss, stop, r + 1⟩ : Box).ClosedWhere B Q)
    (htake : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).ClosedWhere B Q) :
    (⟨ss, p, r + 1⟩ : Box).ClosedWhere B Q := by
  intro xs ys ⟨hx, hy, hlen⟩ hv hn hw hp hqual
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    by_cases hqcut : q < stop
    · have hfit : Slot.Fits ⟨q, 1, false⟩ (q, e) := ⟨hq, rfl, he, by simp⟩
      have hsplit : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [hsplit] at hv hn hw hp hqual
      exact htake q hpq hqcut hq hqodd (xs ++ [(q, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hv hn hw hp hqual
    · exact hskip xs ((q, e) :: ys)
        ⟨hx, ⟨Nat.le_of_not_gt hqcut, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hv hn hw hp hqual

theorem where_split_next {ss : List Slot} {B p r : ℕ} {Q : ℕ → Prop}
    (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).ClosedWhere B Q)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).ClosedWhere B Q) :
    (⟨ss, p, r + 1⟩ : Box).ClosedWhere B Q := by
  apply where_jump_next hskip
  intro q hlo hhi hq hoq
  have heq : q = p := by
    obtain ⟨a, ha⟩ := hodd
    obtain ⟨b, hb⟩ := hoq
    omega
  subst q
  exact htake hq

theorem where_freeze {B : ℕ} {b : Box} {Q : ℕ → Prop}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : (freezeSizeSlots B b).ClosedWhere B Q) : b.ClosedWhere B Q := by
  intro xs ys hmatch hcoords hsize hw hproper hqual
  have hslots := List.forall₂_take b.slots.length
    (match_capped_numericalFit hnext hodd hmatch hsize)
  rw [hmatch.1.length_eq] at hslots
  have hx : (b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot).take xs.length = b.slots := by
    rw [← hmatch.1.length_eq]
    simp
  rw [hx, List.take_left] at hslots
  exact h xs ys ⟨slots_fit_frozen hmatch.1 hslots, hmatch.2⟩ hcoords hsize hw hproper hqual

def advanceBox (b : Box) : Box := {b with next := firstAllowedOdd b.next 32}

theorem where_advance {B : ℕ} {b : Box} {Q : ℕ → Prop}
    (hodd : Odd b.next)
    (h : (advanceBox b).ClosedWhere B Q) :
    b.ClosedWhere B Q := by
  intro xs ys ⟨hx, hy, hlen⟩ hv hn hw hp hqual
  have htail : TailFits (firstAllowedOdd b.next 32) ys := by
    cases ys with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      exact ⟨firstAllowedOdd_le_prime hodd hy.2.2.2.1 hy.2.2.1 hy.1 32, hy.2⟩
  exact h xs ys ⟨hx, htail, hlen⟩ hv hn hw hp hqual

theorem where_threshold {B : ℕ} {b : Box} {Q : ℕ → Prop}
    (hdef : divisorSum b.minimum < 2 * number b.minimum) (hr : 1 < b.remaining)
    (h : ({b with next := nextThreshold b} : Box).ClosedWhere B Q) :
    b.ClosedWhere B Q := by
  rcases b with ⟨ss, p, r⟩
  cases r with
  | zero => simp at hr
  | succ r =>
    apply where_jump_next h
    intro q _ hcut _ ho
    apply closedWhere_of_closedBelow
    apply closedBelow_of_closed
    apply close_nondeficient_squarefree_prefix (by simpa using hr)
    have hu := threshold_odd_product_le ho hcut hdef
    let m := number (ss.map Slot.minimum)
    let s := divisorSum (ss.map Slot.minimum)
    have hz : 2 * m ≤ 2 * m - s + s := by omega
    have hm := Nat.mul_le_mul_right q hz
    rw [Nat.add_mul] at hm
    rw [Nat.mul_add, Nat.mul_one]
    exact hm.trans (Nat.add_le_add_right hu _)

theorem where_excluded {B : ℕ} {b : Box} {Q : ℕ → Prop} {exc : List ℕ}
    (hQ : ∀ u, Q u → ∀ d ∈ exc, ¬ d ∣ u)
    (h : exc.any (fun d => decide (d ∣ number b.minimum)) = true) :
    b.ClosedWhere B Q := by
  intro xs ys hm _ _ _ _ hqual
  obtain ⟨d, hd, hdiv⟩ := List.any_eq_true.mp h
  exact hQ _ hqual d hd ((of_decide_eq_true hdiv).trans (by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hm.1) _))

def replayCentral (B C : ℕ) (exc : List ℕ) (cut : Box → Bool)
    (suggest : Box → ℕ) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    let b := advanceBox b
    if cut b then true
    else if exc.any (fun d => decide (d ∣ number b.minimum)) then true
    else if B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod then true
    else
      let b := freezeSizeSlots B b
      if rankedUpperNum b ≤ 2 * rankedUpperDen b then true
      else if 2 * number b.minimum ≤ divisorSum b.minimum then decide (0 < b.remaining)
      else if 0 < suggest b && coverCheck B C b (suggest b) then true
      else if 0 < b.remaining && b.next < nextThreshold b then
        1 < b.remaining && replayCentral B C exc cut suggest fuel {b with next := nextThreshold b}
      else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
        | some (i, s) =>
          if s.fixed then false
          else replayCentral B C exc cut suggest fuel {b with slots := b.slots.set i {s with fixed := true}} &&
            replayCentral B C exc cut suggest fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
        | none =>
          match b.remaining with
          | 0 => false
          | r + 1 =>
            (if mayBeOddPrime b.next then
              replayCentral B C exc cut suggest fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
            else true) &&
            replayCentral B C exc cut suggest fuel ⟨b.slots, b.next + 2, r + 1⟩

theorem replayCentral_sound {B C : ℕ} {exc : List ℕ} {cut : Box → Bool}
    {suggest : Box → ℕ} {Q : ℕ → Prop} {fuel : ℕ} {b : Box}
    (hC : ∀ n, Q n → C ≤ excess n)
    (hE : ∀ n, Q n → ∀ d ∈ exc, ¬ d ∣ n)
    (hc : ∀ b, cut b = true → b.ClosedWhere B Q)
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : replayCentral B C exc cut suggest fuel b = true) :
    b.ClosedWhere B Q := by
  induction fuel generalizing b with
  | zero => contradiction
  | succ fuel ih =>
    rw [replayCentral] at h
    apply where_advance hodd
    have hn : 1 < firstAllowedOdd b.next 32 := hnext.trans_le (firstAllowedOdd_ge _ _)
    have ho := firstAllowedOdd_odd hodd 32
    dsimp only at h
    generalize he : advanceBox b = p at h ⊢
    have hnext' : 1 < p.next := by rw [← he]; exact hn
    have hodd' : Odd p.next := by rw [← he]; exact ho
    split at h
    · exact hc _ ‹_›
    split at h
    · exact where_excluded hE ‹_›
    split at h
    · exact closedWhere_of_closedBelow (closeBelow_of_ranked_minimum_ge hodd' ‹_›)
    apply where_freeze hnext' hodd'
    generalize hb : freezeSizeSlots B p = f at h ⊢
    have hnextf : 1 < f.next := by rw [← hb]; exact hnext'
    have hoddf : Odd f.next := by rw [← hb]; exact hodd'
    split at h
    · exact closedWhere_of_closedBelow (closedBelow_of_closed
        (close_of_ranked_upper hnextf hoddf ‹_›) B)
    split at h
    · exact closedWhere_of_closedBelow (closedBelow_of_closed
        (close_minimum_with_tail (of_decide_eq_true h) ‹_›) B)
    split at h
    · exact coverCheck_sound hC hoddf (Bool.and_eq_true_iff.mp ‹_›).2
    split at h
    · next ht =>
      have ht₁ := (Bool.and_eq_true_iff.mp ht).1
      have ht₂ := of_decide_eq_true (Bool.and_eq_true_iff.mp ht).2
      obtain ⟨hr, hrec⟩ := Bool.and_eq_true_iff.mp h
      exact where_threshold (Nat.lt_of_not_ge ‹_›) (of_decide_eq_true hr)
        (ih (hnextf.trans ht₂) (nextThreshold_odd _) hrec)
    split at h
    · next i s hs =>
      have hi : f.slots[i]? = some s := by
        obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
        cases hg : f.slots[j]? <;> simp_all
      split at h
      · contradiction
      · have hf : s.fixed = false := by simp_all
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        exact where_split_slot hi hf (ih hnextf hoddf h₁) (ih hnextf hoddf h₂)
    · rcases f with ⟨ss, p', r⟩
      cases r with
      | zero => contradiction
      | succ r =>
        obtain ⟨htake, hskip⟩ := Bool.and_eq_true_iff.mp h
        have ho' : Odd (p' + 2) := by
          obtain ⟨j, hj⟩ := hoddf
          exact ⟨j + 1, by dsimp at hj; omega⟩
        have hn' : 1 < p' + 2 := by dsimp at hnextf; omega
        apply where_split_next hoddf (ih hn' ho' hskip)
        intro hp
        exact ih hn' ho' (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using htake)

def rootBox (r : ℕ) : Box := ⟨[⟨3, 1, false⟩], 5, r⟩

theorem rootBox_sound {B r n : ℕ} {Q : ℕ → Prop}
    (hroot : (rootBox r).ClosedWhere B Q) (hsize : n < B) (ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (h3 : 3 ∣ n) (hc : n.primeFactors.card = r + 1)
    (hQ : Q n) : n.Pseudoperfect := by
  by_contra hn
  obtain ⟨ys, hshape, hlo⟩ := primeCoordinates_three ho h3
  let x := (3, n.factorization 3)
  have hprime : (x :: ys).Pairwise (fun a b => a.1 < b.1) := by
    rw [← hshape]
    exact primeCoordinates_pairwise n
  have hx (y : ℕ × ℕ) (hy : y ∈ x :: ys) : y.1.Prime ∧ 0 < y.2 := by
    rw [← hshape] at hy
    exact primeCoordinates_prime_pos hy
  have hy : TailFits 5 ys := by
    apply tailFits_of_sorted (by decide : 2 < 5) hlo _ (List.pairwise_cons.mp hprime).2
    intro y hy
    have hy' : y ∈ x :: ys := List.mem_cons_of_mem _ hy
    have hmem : y ∈ primeCoordinates n := hshape.symm ▸ hy'
    exact ⟨(hx y hy').1, primeCoordinates_odd ho hmem, (hx y hy').2⟩
  have hlen : ys.length = r := by
    have h := primeCoordinates_length n
    rw [hshape, List.length_cons, hc] at h
    omega
  have he : number ([x] ++ ys) = n := by
    change number ((3, n.factorization 3) :: ys) = n
    rw [← hshape]
    exact primeCoordinates_prod ho.pos.ne'
  have hfit : Slot.Fits ⟨3, 1, false⟩ x :=
    ⟨Nat.prime_three, rfl, Nat.prime_three.factorization_pos_of_dvd ho.pos.ne' h3, by simp⟩
  exact hroot [x] ys ⟨.cons hfit .nil, hy, hlen⟩
    ⟨fun y hy => (hx y hy).1, hprime⟩
    (he.symm ▸ hsize) (he.symm ▸ ⟨ha, hn⟩) (he.symm ▸ hprim) (he.symm ▸ hQ)

def residualCondition (C : ℕ) (exc : List ℕ) (n : ℕ) : Prop :=
  C ≤ excess n ∧ ∀ d ∈ exc, ¬ d ∣ n

inductive VerifiedBoxes (B : ℕ) (Q : ℕ → Prop) : List Box → Prop
  | nil : VerifiedBoxes B Q []
  | cons {b bs} : b.ClosedWhere B Q → VerifiedBoxes B Q bs → VerifiedBoxes B Q (b :: bs)

theorem VerifiedBoxes.sound {B : ℕ} {Q : ℕ → Prop} {cuts : List Box}
    (hf : VerifiedBoxes B Q cuts) {b : Box} (hb : b ∈ cuts) : b.ClosedWhere B Q := by
  induction hf with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

end OMA.WeirdTen.High
end

section
namespace OMA.WeirdTen.High

/-- Each value k is only a suggested prefix length for the cover.
For the boxes visited, the two three-bit table entries have xor k.
For all inputs, a positive suggestion must still pass coverCheck. -/
def ten80HintNum (n : ℕ) : ℕ :=
  let left := Nat.shiftRight 0x3d000c4140000000600600c00028044c0000020500303dc0800000000400002d000000000020600000000003002100000007a000040000006001a80000c0000008082103240100a0000022c000100000000000438000000940002000004000940a00ac0c00024100800000003000004000804e000000040000000009e00c0006a00040001e000020c0100140000009800000400000000005e00000948800000205b10000000028800140000060000000000a008000a8000000900345140020000100000a80000140000000000140004140000000006000004000000005f1800000020e1000000200000040018dc0000008440041c00000004301330000001c400014000000003004001d1080800048000000201430000100002000001270a0045004000067800000000004000000400010ce0003000000724100000140380800600200100e20a00a00000000080000100000000000e00800880100800000008200028000407800003a000000036031400c0000118001006000004000040800d001000004000c611800b000b0e0040000062108000020d00280f410004002804080060000098014000003000161d008004000000100000005000000a20000000004010038000002000000c000000280001030e400300014000000000010014002010030000000002cc00a001070000008c0000004020204100000200018100000000800100030a00000000140000a00800040000180000000600030004028600000140705045000060024600800408000004021010107000025000000000000014200000004000000000022000000120040000200140078000000140000000080a000001000038000009406000007288200019000000000c40010101000c0000000801000000bc6000804000100000000a00000000038180140140002a010200080070024000001c00000046000000000000000008000181280000030000000000000080008200008200000000020000008c40c0000040038000004000a00020000000c00000000b40000000028040000000a0012880002810000800400002100000000034000000000010000000504002000400003000b0008000000040288000001392280001c0100000000000100100000000640120000000800000000800003002000020200000a000006001c000010480002010000d0000000000180000280000000000c0a38084805100000000720000000000004104000000003100000000000020028600004800000c010006270185400000000006100000000000080200100060060000281801000006000180001200000000180000000000000000000280c4000c00100800000020005000001008000021000300000000004a000200000000000420400000200800000041600c0000005030000020000000000100000000000600000020000007800060000000000020004008100600000101000004c00000000020000ec0080000000000000000001a00000c03000020040005406018000000000085000004000000000000000002000005000800000005020800180038003800000000e0002c0000000e00008380000006010200000050201c00c0020000800000002000000800800000000000000000000600000000000000000340000018000028000000100005000104000a00000000000000000100000000a00000000020000000000000800000000a07000000b40225000000110000000200000000200000000038000010000028008600000000000000000000000000000000000020000000000008000020000020000000008000000000c0014b000080600000000000000000000008000000000000000000000
    (Nat.mul 3 (Nat.mod n 3557))
  let right := Nat.shiftRight 0x8310188200380100c082d14011480002080002000000020546000000502894014010003000500012001b005100000a205400180000030800040000081030000000002000000050001400200201c0000000000000000803000800a000000000002040050180800000200000051c400000000004001000012002804040000002c00000050581f000400180001004144000a43800000000b00000010a20105000000020900005a00018002100000018000000028000000105140004082818000000e00000020000003024e200000000004060000c00000000010000189000000282001001800001840040008038000000060000040a0000002000600106000000130140a000000000000800c4100008040e00000a40020040a0400060080002080082000562d002805860168008000100005000a20028004200000100900000100000004000000000140e00100820140150000600000803000104140144000020300002008118600a08000000b05120100340000000128804200100e00a00000000000a0011800d000800000044004120000004100000003e00000780a000000000180000001c60036d8000c00000000000120005600000000020a400080000271100000058001400000c0000140040e002000281c48090000000200000046c08050008202e00200200008060180c5e02007a00800006800000000a000000080002001034c0800800000180a00000a000c800000001402000000002894000000000000000c00010000080000040000100000160000080000012b000000000000004000000c40a00000000000000000700600005000000428020821020010000000a00d45000000005600b401000000c000000000034000803880020008402000000401c00006c000000700004000800a00000a00900003004000a000040c0020000005100a241058213c01201008b0028107a3d0000c40240c082080c10882ca001000e8020006e30022220000100020000024000e00800000620f200070600000c30046800032000250000040000c0005100000000004c050070c0100000000000004029004805080a058001000180000281042000001000101600088001043e6000000100000018100000028000020000200000a080100008041a4000005000204011740000a00000030800004000000000000a00000100000047020000a000200251061401448000200200000000004050280000041000280000000140000200181000080180241600000200280c0005800180128620020018000004a00000d9c000000a04000800104a008190009c00000000060c00200000c09406008040030c4000040000628004120000800004944100028000a00004018000148108004000000100010002020000080000a00e0000000080510000014000b000a000190000001c20000001000000000000040000280000000000021a000480c0008068008400280a8000140000003600000800000000a08000100600000140a00001a05004000000000000004000918000003803140a043c4800047000300000038000a00205034000a00000800800a000020000000000051400008050230c0000815100000828100020000044000a006009110206000000000080240001a0000000000900500f00240023ac06040000001400000c00000400000001078040000007c0c00020000a000000006c01001200050000040c00000000000000043008008215288000002000441456200290080000000001000280000000008000060840000c02000180000000010000000000000080281000038020000001180201c0c05c006c00280009a00000010000000000008000000030c4000100028008
    (Nat.mul 3 (Nat.mod n 3571))
  Nat.land 7 (Nat.xor left right)

def ten80Hint (b : Box) : ℕ := ten80HintNum (number b.minimum)

theorem ten80Block {fuel : ℕ} {b : Box} {cuts : List Box}
    (hf : VerifiedBoxes (10^21) (residualCondition 80 []) cuts)
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : replayCentral (10^21) 80 [] (fun q => cuts.any (boxEqual q)) ten80Hint fuel b = true) :
    b.ClosedWhere (10^21) (residualCondition 80 []) := by
  apply replayCentral_sound (fun _ h => h.1) (fun _ h => h.2) _ hnext hodd h
  intro q hq
  obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hq
  exact (boxEqual_iff_eq q c).mp he ▸ hf.sound hc

end OMA.WeirdTen.High
end

section
namespace OMA.WeirdTen.High

/-- A checked region of the factor search for E ≥ 80. Each child cut
used below has its own certificate in an earlier declaration. -/
abbrev Region80 (b : Box) := PLift (b.ClosedWhere (10^21) (residualCondition 80 []))

set_option maxRecDepth 32000 in
def ten80Block0 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨311,1,true⟩],421,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block1 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩],421,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block2 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩],421,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block3 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨331,1,true⟩],419,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block4 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨337,1,true⟩],419,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block5 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨347,1,true⟩],419,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block6 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨349,1,true⟩],419,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block7 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨353,1,true⟩],419,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block8 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨359,1,true⟩],419,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block9 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨367,1,true⟩],419,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block10 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨373,1,true⟩],419,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block11 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨379,1,true⟩],419,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block12 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨383,1,true⟩],419,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block13 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨389,1,true⟩],419,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block14 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨397,1,true⟩],419,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block15 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨401,1,true⟩],419,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block16 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],409,7⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block17 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨311,1,true⟩],401,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block0.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block18 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩],401,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block1.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block19 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩],401,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block2.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block20 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨389,1,true⟩],401,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block13.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block21 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨397,1,false⟩],401,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block14.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block22 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨331,1,true⟩],397,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block3.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block23 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨337,1,true⟩],397,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block4.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block24 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨347,1,true⟩],397,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block5.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block25 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨349,1,true⟩],397,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block6.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block26 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨353,1,true⟩],397,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block7.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block27 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨359,1,true⟩],397,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block8.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block28 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨367,1,true⟩],397,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block9.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block29 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨373,1,true⟩],397,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block10.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block30 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨379,1,true⟩],397,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block11.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block31 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨383,1,true⟩],397,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block12.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block32 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨311,1,true⟩],389,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block17.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block33 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩],389,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block18.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block34 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩],389,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block19.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block35 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],389,7⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block20.down (.cons ten80Block21.down (.cons ten80Block15.down (.cons ten80Block16.down .nil)))) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block36 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨331,1,true⟩],383,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block22.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block37 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨337,1,true⟩],383,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block23.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block38 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨347,1,true⟩],383,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block24.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block39 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨349,1,true⟩],383,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block25.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block40 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨353,1,true⟩],383,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block26.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block41 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨311,1,true⟩],379,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block32.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block42 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩],379,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block33.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block43 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩],379,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block34.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block44 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨359,1,true⟩],379,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block27.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block45 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨367,1,true⟩],379,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block28.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block46 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨373,1,false⟩],379,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block29.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block47 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],379,7⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block30.down (.cons ten80Block31.down (.cons ten80Block35.down .nil))) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block48 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨331,1,true⟩],373,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block36.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block49 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨337,1,true⟩],373,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block37.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block50 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨347,1,true⟩],373,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block38.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block51 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨349,1,true⟩],373,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block39.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block52 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨353,1,true⟩],373,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block40.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block53 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨311,1,true⟩],367,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block41.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block54 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩],367,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block42.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block55 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩],367,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block43.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block56 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨359,1,false⟩],367,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block44.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block57 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨331,1,true⟩],359,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block48.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block58 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨337,1,true⟩],359,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block49.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block59 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨347,1,true⟩],359,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block50.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block60 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨349,1,true⟩],359,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block51.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block61 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨353,1,false⟩],359,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block52.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block62 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨311,1,true⟩],353,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block53.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block63 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩],353,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block54.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block64 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩],353,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block55.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block65 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨331,1,true⟩],349,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block57.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block66 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨337,1,true⟩],349,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block58.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block67 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨347,1,false⟩],349,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block59.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block68 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],349,7⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block60.down (.cons ten80Block61.down (.cons ten80Block56.down (.cons ten80Block45.down (.cons ten80Block46.down (.cons ten80Block47.down .nil)))))) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block69 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨311,1,true⟩,⟨313,1,true⟩],347,5⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block70 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨311,1,true⟩,⟨317,1,true⟩],347,5⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block71 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨311,1,true⟩,⟨331,1,true⟩],347,5⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block72 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨311,1,true⟩],347,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block62.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block73 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨317,1,true⟩],347,5⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block74 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨331,1,true⟩],347,5⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block75 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩],347,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block63.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block76 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩],347,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block64.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block77 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨331,1,false⟩],337,5⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block78 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨331,1,false⟩],337,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block65.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block79 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨311,1,true⟩],331,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block71.down (.cons ten80Block72.down .nil)) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block80 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩],331,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block74.down (.cons ten80Block75.down .nil)) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block96 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨337,1,true⟩],367,5⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block97 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨337,1,true⟩,⟨347,1,true⟩],359,5⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block81 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],317,7⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block77.down (.cons ten80Block96.down (.cons ten80Block76.down (.cons ten80Block78.down (.cons ten80Block97.down (.cons ten80Block66.down (.cons ten80Block67.down (.cons ten80Block68.down .nil)))))))) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block98 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩],883,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block99 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩],821,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block98.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block100 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩],739,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block99.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block101 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩],659,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block100.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block82 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩],617,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block101.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block102 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨13,1,true⟩],277,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block103 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨13,1,true⟩],191,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block102.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block104 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨13,1,false⟩],107,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block103.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block83 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨13,1,false⟩],101,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block104.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block105 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],263,7⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block69.down (.cons ten80Block70.down (.cons ten80Block79.down (.cons ten80Block73.down (.cons ten80Block80.down (.cons ten80Block81.down .nil)))))) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block106 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],197,7⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block105.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block107 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],131,7⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block106.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block84 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],113,7⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block107.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block108 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨29,1,false⟩,⟨37,1,false⟩],41,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block109 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨29,1,false⟩,⟨41,1,false⟩],59,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block110 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨29,1,false⟩],41,7⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block109.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block111 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨37,1,false⟩],41,7⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block112 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],53,5⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block113 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩],31,8⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block111.down (.cons ten80Block112.down .nil)) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block114 : Region80 ⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨37,1,false⟩],41,7⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block115 : Region80 ⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨41,1,false⟩,⟨53,1,false⟩],67,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block116 : Region80 ⟨[⟨3,3,false⟩,⟨5,1,true⟩,⟨41,1,false⟩],47,7⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block115.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block117 : Region80 ⟨[⟨3,3,false⟩,⟨5,1,true⟩],47,8⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block85 : Region80 ⟨[⟨3,2,false⟩,⟨5,1,true⟩],29,8⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block108.down (.cons ten80Block110.down (.cons ten80Block113.down (.cons ten80Block114.down (.cons ten80Block116.down (.cons ten80Block117.down .nil)))))) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block118 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨37,1,false⟩],53,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block119 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,false⟩],53,7⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block120 : Region80 ⟨[⟨3,1,true⟩,⟨5,2,false⟩,⟨7,1,false⟩],47,7⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block86 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨7,1,false⟩],29,7⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block118.down (.cons ten80Block119.down (.cons ten80Block120.down .nil))) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block121 : Region80 ⟨[⟨3,2,false⟩,⟨5,1,true⟩,⟨19,1,false⟩],29,7⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block122 : Region80 ⟨[⟨3,2,false⟩,⟨5,1,false⟩,⟨23,1,false⟩],29,7⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block123 : Region80 ⟨[⟨3,2,true⟩,⟨5,2,false⟩],43,8⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block124 : Region80 ⟨[⟨3,3,false⟩,⟨5,2,false⟩],41,8⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block87 : Region80 ⟨[⟨3,2,false⟩,⟨5,1,false⟩],19,8⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block121.down (.cons ten80Block122.down (.cons ten80Block85.down (.cons ten80Block123.down (.cons ten80Block124.down .nil))))) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block125 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],37,5⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block126 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨17,1,false⟩],29,7⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block127 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨17,1,false⟩],19,7⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block125.down (.cons ten80Block126.down .nil)) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block128 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨23,1,false⟩],29,7⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block129 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,false⟩],19,8⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block128.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block88 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,false⟩],17,8⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block127.down (.cons ten80Block129.down .nil)) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block130 : Region80 ⟨[⟨3,2,false⟩,⟨7,1,false⟩,⟨17,1,false⟩],23,7⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block131 : Region80 ⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨29,1,false⟩],31,7⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block132 : Region80 ⟨[⟨3,3,false⟩,⟨7,1,false⟩],31,8⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block133 : Region80 ⟨[⟨3,2,false⟩,⟨7,1,false⟩],23,8⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block131.down (.cons ten80Block132.down .nil)) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block89 : Region80 ⟨[⟨3,2,false⟩,⟨7,1,false⟩],17,8⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block130.down (.cons ten80Block133.down .nil)) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block134 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩],577,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block82.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block135 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩],487,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block134.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block136 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩],409,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block135.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block137 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨17,1,false⟩],127,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block138 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨17,1,false⟩],61,6⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block137.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block139 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨7,1,false⟩],13,7⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block83.down (.cons ten80Block138.down (.cons ten80Block86.down .nil))) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block90 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨7,1,false⟩],11,7⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block136.down (.cons ten80Block139.down .nil)) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block140 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨11,1,false⟩],29,7⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block141 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨11,1,false⟩],17,7⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block140.down .nil) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block142 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩],23,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block143 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩],29,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block144 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,false⟩,⟨13,1,false⟩],29,7⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block91 : Region80 ⟨[⟨3,1,true⟩,⟨5,1,false⟩],11,8⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block141.down (.cons ten80Block142.down (.cons ten80Block143.down (.cons ten80Block144.down (.cons ten80Block88.down .nil))))) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block145 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨11,1,false⟩],59,7⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block146 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨13,1,false⟩],31,7⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block147 : Region80 ⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨17,1,false⟩],41,7⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block148 : Region80 ⟨[⟨3,2,false⟩,⟨5,1,false⟩],13,8⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block146.down (.cons ten80Block147.down (.cons ten80Block87.down .nil))) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block92 : Region80 ⟨[⟨3,2,false⟩,⟨5,1,false⟩],11,8⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block145.down (.cons ten80Block148.down .nil)) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block149 : Region80 ⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨13,1,false⟩],17,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block150 : Region80 ⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],37,5⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block151 : Region80 ⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨23,1,false⟩],37,6⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block152 : Region80 ⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩],23,7⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block150.down (.cons ten80Block151.down .nil)) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block153 : Region80 ⟨[⟨3,1,true⟩,⟨7,1,false⟩],17,8⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block93 : Region80 ⟨[⟨3,1,true⟩,⟨7,1,false⟩],11,8⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block149.down (.cons ten80Block152.down (.cons ten80Block153.down .nil))) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block154 : Region80 ⟨[⟨3,2,false⟩,⟨11,1,false⟩,⟨13,1,false⟩],29,7⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block155 : Region80 ⟨[⟨3,2,false⟩,⟨11,1,false⟩],19,8⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block156 : Region80 ⟨[⟨3,2,false⟩,⟨11,1,false⟩],13,8⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block154.down (.cons ten80Block155.down .nil)) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block157 : Region80 ⟨[⟨3,2,false⟩,⟨13,1,false⟩],17,8⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block94 : Region80 ⟨[⟨3,2,false⟩],11,9⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block156.down (.cons ten80Block157.down .nil)) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block158 : Region80 ⟨[⟨3,2,false⟩,⟨7,1,false⟩,⟨11,1,false⟩],23,7⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block159 : Region80 ⟨[⟨3,2,false⟩,⟨7,1,false⟩,⟨13,1,false⟩],19,7⟩ :=
  ⟨ten80Block (fuel := 160) .nil (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block160 : Region80 ⟨[⟨3,1,false⟩],7,9⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block93.down (.cons ten80Block158.down (.cons ten80Block159.down (.cons ten80Block89.down (.cons ten80Block94.down .nil))))) (by decide) (by decide) (by decide +kernel)⟩

set_option maxRecDepth 32000 in
def ten80Block95 : Region80 ⟨[⟨3,1,false⟩],5,9⟩ :=
  ⟨ten80Block (fuel := 160) (.cons ten80Block90.down (.cons ten80Block84.down (.cons ten80Block91.down (.cons ten80Block92.down (.cons ten80Block160.down .nil))))) (by decide) (by decide) (by decide +kernel)⟩

theorem ten_high80 {n : ℕ} (hn : n < 10^21) (ho : Odd n) (ha : n.Abundant)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) (h3 : 3 ∣ n) (hc : n.primeFactors.card = 10)
    (he : 80 ≤ (∑ d ∈ n.properDivisors, d) - n) : n.Pseudoperfect := by
  apply rootBox_sound (r:=9) (B:=10^21) (Q:=residualCondition 80 []) ten80Block95.down hn ho ha hd h3 hc
  exact ⟨he,by simp⟩

end OMA.WeirdTen.High
end

section
/- The remaining computation consists exactly of the twenty-one root rows. -/

open OMA.WeirdEleven OMA.WeirdSeven OMA.WeirdSeven.PrimeAtlas OMA.WeirdTwelve

namespace OMA.WeirdTen.CombinedTen

theorem from_narrow_rows (rows : ∀ e : ℕ, 0 < e → e ≤ 21 → root 20000 e Replay.wide = true) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1.H1 := by
  apply proof_of_excess_cases 80 (fun _ => High.ten_high80)
  intro n E e tail f len floors epos elim cap small modfour pos eqn
  have bits : Replay.Low.Valid (3^e) (Narrow.extend 3 e Replay.Low.initial) := by
    simpa using Narrow.valid_extend (e:=e) (by decide : 0<1) Nat.prime_three
      (by decide) Replay.Low.valid_initial
  have row := rows e epos elim
  rw [root, ← geom_three] at row
  exact Combo.run_sound OMA.WeirdSmallFactor.screened4093_sound cap (by omega) modfour pos eqn 9 (pre:=[(3,e)]) (tail:=tail) len f
    (low:=Narrow.extend 3 e Replay.Low.initial) (by simpa [factValue] using bits)
    Replay.wideAtlas (by decide) floors (by simpa [factValue,factSigma] using row)

end OMA.WeirdTen.CombinedTen
end

section
namespace OMA.WeirdTen.CombinedTen
/- Nodes 0 to 20 start with powers 3^1 to 3^21. For the other nodes,
a key 48*i+j selects the prime with zero-based index i in the atlas and exponent j+1.
The h certificates cover all transitions except the listed ones. Each
listed transition has a separate child certificate used by joinKeys.
We name the internal nodes u0, u1, etc. A leaf is defined at its test. -/
abbrev Leaf (u : Node) (key : ℕ) := PLift (Good (next u key))
abbrev Residual (u : Node) (keys : List ℕ) := PLift (remainder u keys = true)

def u0 := first 1
def u1 := first 2
def u2 := first 3
def u3 := first 4
def u4 := first 5
def u5 := first 6
def u6 := first 7
def u7 := first 8
def u8 := first 9
def u21 := next u0 0
def u22 := next u0 1
def u23 := next u0 3

def u24 := next u0 5
def u25 := next u0 48
def u26 := next u0 49
def u27 := next u0 50
def u28 := next u0 51
def u31 := next u0 96
def u35 := next u1 1
def u37 := next u1 48
def u38 := next u1 49
def u39 := next u1 50
def u40 := next u1 51
def u46 := next u2 48
def u47 := next u2 49

def u48 := next u2 50
def u49 := next u2 51
def u50 := next u2 96
def u51 := next u2 97
def u52 := next u2 98
def u54 := next u2 144
def u55 := next u3 1
def u56 := next u3 48
def u57 := next u3 49
def u58 := next u3 50
def u60 := next u3 144
def u62 := next u4 48
def u65 := next u5 48
def u68 := next u5 96

def u72 := next u6 48
def u74 := next u6 96
def u77 := next u7 48
def u79 := next u21 144
def u80 := next u21 145
def u81 := next u21 146
def u83 := next u21 192
def u84 := next u21 193
def u88 := next u22 48
def u89 := next u22 97
def u90 := next u22 144
def u93 := next u23 48
def u95 := next u23 144

def u97 := next u25 96
def u98 := next u25 98
def u99 := next u25 99
def u100 := next u25 145
def u103 := next u26 96
def u104 := next u26 98
def u105 := next u26 145
def u106 := next u27 96
def u108 := next u27 145
def u110 := next u28 96
def u116 := next u37 96
def u119 := next u37 193

def u120 := next u37 240
def u121 := next u37 241
def u124 := next u38 288
def u125 := next u39 96
def u127 := next u39 240
def u131 := next u46 96
def u133 := next u46 145
def u134 := next u46 193
def u135 := next u46 240
def u136 := next u46 241
def u138 := next u46 288

def u147 := next u48 240
def u152 := next u50 144
def u156 := next u51 144
def u160 := next u56 145
def u161 := next u56 193
def u162 := next u56 240
def u165 := next u56 288

def u170 := next u58 240
def u178 := next u65 240
def u180 := next u65 288
def u181 := next u68 144
def u186 := next u74 144
def u189 := next u79 240
def u190 := next u79 241

def u192 := next u79 288
def u193 := next u79 289
def u195 := next u80 240
def u196 := next u80 241
def u197 := next u80 288
def u199 := next u81 240
def u201 := next u83 240
def u202 := next u83 241
def u205 := next u84 240
def u208 := next u88 432
def u210 := next u88 528
def u214 := next u89 144

def u217 := next u90 193
def u218 := next u90 240
def u225 := next u97 145
def u226 := next u97 147
def u227 := next u97 192
def u228 := next u97 193
def u230 := next u97 240
def u232 := next u98 145
def u233 := next u98 192
def u236 := next u100 192
def u238 := next u103 145
def u239 := next u103 192

def u244 := next u106 145
def u245 := next u106 192
def u246 := next u106 193
def u247 := next u106 240
def u251 := next u110 192
def u252 := next u116 193
def u253 := next u116 240
def u256 := next u119 240
def u258 := next u120 288
def u263 := next u127 288

def u266 := next u131 240
def u267 := next u131 384
def u269 := next u133 240
def u270 := next u133 288
def u271 := next u133 336
def u272 := next u133 384
def u274 := next u134 240
def u278 := next u135 288
def u280 := next u135 336

def u288 := next u152 240
def u300 := next u162 288
def u306 := next u178 288
def u309 := next u181 240

def u312 := next u189 288
def u313 := next u189 289
def u314 := next u189 384
def u317 := next u189 480
def u319 := next u190 288
def u321 := next u190 384
def u323 := next u192 384
def u327 := next u195 288
def u329 := next u195 384
def u332 := next u197 384
def u335 := next u201 288

def u336 := next u201 289
def u338 := next u202 288
def u339 := next u205 288
def u340 := next u208 528
def u341 := next u208 720
def u354 := next u225 192
def u356 := next u225 240
def u358 := next u225 288

def u362 := next u227 240
def u363 := next u227 241
def u364 := next u227 288
def u366 := next u228 240
def u368 := next u230 288
def u371 := next u236 240
def u376 := next u239 288
def u381 := next u245 240
def u382 := next u245 288

def u390 := next u253 384
def u396 := next u258 336

def u417 := next u278 336
def u419 := next u278 384
def u421 := next u280 384
def u422 := next u288 288

def u432 := next u312 384
def u433 := next u312 385
def u435 := next u312 480
def u437 := next u312 528
def u439 := next u312 576
def u441 := next u312 624
def u442 := next u312 672
def u445 := next u313 384
def u451 := next u314 480
def u453 := next u314 528

def u456 := next u319 384
def u463 := next u323 432
def u466 := next u327 384
def u467 := next u327 480
def u475 := next u335 384
def u477 := next u335 480

def u490 := next u354 288
def u491 := next u354 336
def u492 := next u354 384
def u493 := next u354 432
def u496 := next u356 288
def u497 := next u356 336
def u498 := next u356 384
def u502 := next u362 288
def u503 := next u362 336

def u505 := next u362 384
def u507 := next u364 336
def u513 := next u376 336
def u519 := next u390 768

def u531 := next u432 576
def u532 := next u432 624
def u533 := next u432 672
def u534 := next u432 768
def u535 := next u432 816
def u536 := next u432 864
def u537 := next u432 912
def u538 := next u432 960
def u544 := next u435 528
def u545 := next u435 576
def u546 := next u435 624
def u547 := next u435 672
def u548 := next u435 720

def u553 := next u437 576
def u554 := next u437 624
def u555 := next u437 672
def u556 := next u437 720
def u561 := next u439 624
def u562 := next u439 672
def u572 := next u451 528

def u586 := next u475 528

def u623 := next u502 384

def u624 := next u502 576
def u630 := next u503 384

def h0 : Residual u0 [0,1,3,5,48,49,50,51,52,53,96,97,98,99] := ⟨by decide +kernel⟩
def h1 : Residual u1 [1,3,48,49,50,51,52,53,96,97,98] := ⟨by decide +kernel⟩
def h2 : Residual u2 [48,49,50,51,96,97,98,99,144] := ⟨by decide +kernel⟩
def h3 : Residual u3 [1,48,49,50,51,144] := ⟨by decide +kernel⟩
def h4 : Residual u4 [1,48,50,96] := ⟨by decide +kernel⟩
def h5 : Residual u5 [48,49,50,96,97,98,144] := ⟨by decide +kernel⟩
def h6 : Residual u6 [48,49,96,97,144] := ⟨by decide +kernel⟩
def h7 : Residual u7 [48] := ⟨by decide +kernel⟩
def h8 : Residual u8 [48] := ⟨by decide +kernel⟩
def v9 : PLift (Good (first 10)) := ⟨by decide +kernel⟩
def v10 : PLift (Good (first 11)) := ⟨by decide +kernel⟩
def v11 : PLift (Good (first 12)) := ⟨by decide +kernel⟩

def v12 : PLift (Good (first 13)) := ⟨by decide +kernel⟩
def v13 : PLift (Good (first 14)) := ⟨by decide +kernel⟩
def v14 : PLift (Good (first 15)) := ⟨by decide +kernel⟩
def v15 : PLift (Good (first 16)) := ⟨by decide +kernel⟩
def v16 : PLift (Good (first 17)) := ⟨by decide +kernel⟩
def v17 : PLift (Good (first 18)) := ⟨by decide +kernel⟩
def v18 : PLift (Good (first 19)) := ⟨by decide +kernel⟩
def v19 : PLift (Good (first 20)) := ⟨by decide +kernel⟩
def v20 : PLift (Good (first 21)) := ⟨by decide +kernel⟩
def h21 : Residual u21 [144,145,146,147,192,193,194,240,241] := ⟨by decide +kernel⟩
def h22 : Residual u22 [48,97,144,193,240] := ⟨by decide +kernel⟩
def h23 : Residual u23 [48,97,144] := ⟨by decide +kernel⟩

def h24 : Residual u24 [144] := ⟨by decide +kernel⟩
def h25 : Residual u25 [96,98,99,145,147,192] := ⟨by decide +kernel⟩
def h26 : Residual u26 [96,98,145] := ⟨by decide +kernel⟩
def h27 : Residual u27 [96,98,145,192] := ⟨by decide +kernel⟩
def h28 : Residual u28 [96,145] := ⟨by decide +kernel⟩
def v29 : Leaf u0 52 := ⟨by decide +kernel⟩
def v30 : Leaf u0 53 := ⟨by decide +kernel⟩
def h31 : Residual u31 [144] := ⟨by decide +kernel⟩
def v32 : Leaf u0 97 := ⟨by decide +kernel⟩
def v33 : Leaf u0 98 := ⟨by decide +kernel⟩
def v34 : Leaf u0 99 := ⟨by decide +kernel⟩
def h35 : Residual u35 [193,289,432] := ⟨by decide +kernel⟩

def v36 : Leaf u1 3 := ⟨by decide +kernel⟩
def h37 : Residual u37 [96,98,99,193,240,241,242,288] := ⟨by decide +kernel⟩
def h38 : Residual u38 [288] := ⟨by decide +kernel⟩
def h39 : Residual u39 [96,193,240,288] := ⟨by decide +kernel⟩
def h40 : Residual u40 [96,240] := ⟨by decide +kernel⟩
def v41 : Leaf u1 52 := ⟨by decide +kernel⟩
def v42 : Leaf u1 53 := ⟨by decide +kernel⟩
def v43 : Leaf u1 96 := ⟨by decide +kernel⟩
def v44 : Leaf u1 97 := ⟨by decide +kernel⟩
def v45 : Leaf u1 98 := ⟨by decide +kernel⟩
def h46 : Residual u46 [96,98,145,193,240,241,242,288,289,290,336] := ⟨by decide +kernel⟩
def h47 : Residual u47 [145,193,288] := ⟨by decide +kernel⟩

def h48 : Residual u48 [96,193,240,241,288] := ⟨by decide +kernel⟩
def h49 : Residual u49 [240,288] := ⟨by decide +kernel⟩
def h50 : Residual u50 [144,145,146,240] := ⟨by decide +kernel⟩
def h51 : Residual u51 [144] := ⟨by decide +kernel⟩
def h52 : Residual u52 [144] := ⟨by decide +kernel⟩
def v53 : Leaf u2 99 := ⟨by decide +kernel⟩
def h54 : Residual u54 [193] := ⟨by decide +kernel⟩
def h55 : Residual u55 [432] := ⟨by decide +kernel⟩
def h56 : Residual u56 [145,193,240,241,242,288,336] := ⟨by decide +kernel⟩
def h57 : Residual u57 [145,193,288] := ⟨by decide +kernel⟩
def h58 : Residual u58 [240,288] := ⟨by decide +kernel⟩
def v59 : Leaf u3 51 := ⟨by decide +kernel⟩

def h60 : Residual u60 [193] := ⟨by decide +kernel⟩
def v61 : Leaf u4 1 := ⟨by decide +kernel⟩
def h62 : Residual u62 [193,240] := ⟨by decide +kernel⟩
def v63 : Leaf u4 50 := ⟨by decide +kernel⟩
def v64 : Leaf u4 96 := ⟨by decide +kernel⟩
def h65 : Residual u65 [96,145,193,240,241,288] := ⟨by decide +kernel⟩
def v66 : Leaf u5 49 := ⟨by decide +kernel⟩
def v67 : Leaf u5 50 := ⟨by decide +kernel⟩
def h68 : Residual u68 [144] := ⟨by decide +kernel⟩
def v69 : Leaf u5 97 := ⟨by decide +kernel⟩
def v70 : Leaf u5 98 := ⟨by decide +kernel⟩
def v71 : Leaf u5 144 := ⟨by decide +kernel⟩

def h72 : Residual u72 [96,145,240,288] := ⟨by decide +kernel⟩
def v73 : Leaf u6 49 := ⟨by decide +kernel⟩
def h74 : Residual u74 [144] := ⟨by decide +kernel⟩
def v75 : Leaf u6 97 := ⟨by decide +kernel⟩
def v76 : Leaf u6 144 := ⟨by decide +kernel⟩
def h77 : Residual u77 [96,240] := ⟨by decide +kernel⟩
def v78 : Leaf u8 48 := ⟨by decide +kernel⟩
def h79 : Residual u79 [240,241,242,288,289,290] := ⟨by decide +kernel⟩
def h80 : Residual u80 [240,241,288,289] := ⟨by decide +kernel⟩
def h81 : Residual u81 [240,241] := ⟨by decide +kernel⟩
def v82 : Leaf u21 147 := ⟨by decide +kernel⟩
def h83 : Residual u83 [240,241,288,289] := ⟨by decide +kernel⟩

def h84 : Residual u84 [240,288] := ⟨by decide +kernel⟩
def v85 : Leaf u21 194 := ⟨by decide +kernel⟩
def v86 : Leaf u21 240 := ⟨by decide +kernel⟩
def v87 : Leaf u21 241 := ⟨by decide +kernel⟩
def h88 : Residual u88 [337,432,481,528,625,720,768] := ⟨by decide +kernel⟩
def h89 : Residual u89 [144,193,432] := ⟨by decide +kernel⟩
def h90 : Residual u90 [193,240,289] := ⟨by decide +kernel⟩
def v91 : Leaf u22 193 := ⟨by decide +kernel⟩
def v92 : Leaf u22 240 := ⟨by decide +kernel⟩
def h93 : Residual u93 [432,528,720] := ⟨by decide +kernel⟩
def v94 : Leaf u23 97 := ⟨by decide +kernel⟩
def h95 : Residual u95 [193,240] := ⟨by decide +kernel⟩

def v96 : Leaf u24 144 := ⟨by decide +kernel⟩
def h97 : Residual u97 [145,147,192,193,194,240,241] := ⟨by decide +kernel⟩
def h98 : Residual u98 [145,192,193] := ⟨by decide +kernel⟩
def h99 : Residual u99 [192] := ⟨by decide +kernel⟩
def h100 : Residual u100 [192,193] := ⟨by decide +kernel⟩
def v101 : Leaf u25 147 := ⟨by decide +kernel⟩
def v102 : Leaf u25 192 := ⟨by decide +kernel⟩
def h103 : Residual u103 [145,192,193,288] := ⟨by decide +kernel⟩
def h104 : Residual u104 [192] := ⟨by decide +kernel⟩
def h105 : Residual u105 [192] := ⟨by decide +kernel⟩
def h106 : Residual u106 [145,192,193,240,241] := ⟨by decide +kernel⟩
def v107 : Leaf u27 98 := ⟨by decide +kernel⟩

def h108 : Residual u108 [192] := ⟨by decide +kernel⟩
def v109 : Leaf u27 192 := ⟨by decide +kernel⟩
def h110 : Residual u110 [145,192] := ⟨by decide +kernel⟩
def v111 : Leaf u28 145 := ⟨by decide +kernel⟩
def v112 : Leaf u31 144 := ⟨by decide +kernel⟩
def v113 : Leaf u35 193 := ⟨by decide +kernel⟩
def v114 : Leaf u35 289 := ⟨by decide +kernel⟩
def v115 : Leaf u35 432 := ⟨by decide +kernel⟩
def h116 : Residual u116 [193,240,337,384] := ⟨by decide +kernel⟩
def v117 : Leaf u37 98 := ⟨by decide +kernel⟩
def v118 : Leaf u37 99 := ⟨by decide +kernel⟩
def h119 : Residual u119 [240,288] := ⟨by decide +kernel⟩

def h120 : Residual u120 [288,336] := ⟨by decide +kernel⟩
def h121 : Residual u121 [288] := ⟨by decide +kernel⟩
def v122 : Leaf u37 242 := ⟨by decide +kernel⟩
def v123 : Leaf u37 288 := ⟨by decide +kernel⟩
def h124 : Residual u124 [336] := ⟨by decide +kernel⟩
def h125 : Residual u125 [240] := ⟨by decide +kernel⟩
def v126 : Leaf u39 193 := ⟨by decide +kernel⟩
def h127 : Residual u127 [288,336] := ⟨by decide +kernel⟩
def v128 : Leaf u39 288 := ⟨by decide +kernel⟩
def v129 : Leaf u40 96 := ⟨by decide +kernel⟩
def v130 : Leaf u40 240 := ⟨by decide +kernel⟩
def h131 : Residual u131 [193,240,384,432] := ⟨by decide +kernel⟩

def v132 : Leaf u46 98 := ⟨by decide +kernel⟩
def h133 : Residual u133 [240,288,336,384,432] := ⟨by decide +kernel⟩
def h134 : Residual u134 [240,288,336,384] := ⟨by decide +kernel⟩
def h135 : Residual u135 [288,289,336,384] := ⟨by decide +kernel⟩
def h136 : Residual u136 [288] := ⟨by decide +kernel⟩
def v137 : Leaf u46 242 := ⟨by decide +kernel⟩
def h138 : Residual u138 [336,384] := ⟨by decide +kernel⟩
def v139 : Leaf u46 289 := ⟨by decide +kernel⟩
def v140 : Leaf u46 290 := ⟨by decide +kernel⟩
def v141 : Leaf u46 336 := ⟨by decide +kernel⟩
def v142 : Leaf u47 145 := ⟨by decide +kernel⟩
def v143 : Leaf u47 193 := ⟨by decide +kernel⟩

def v144 : Leaf u47 288 := ⟨by decide +kernel⟩
def v145 : Leaf u48 96 := ⟨by decide +kernel⟩
def v146 : Leaf u48 193 := ⟨by decide +kernel⟩
def h147 : Residual u147 [288,336] := ⟨by decide +kernel⟩
def v148 : Leaf u48 241 := ⟨by decide +kernel⟩
def v149 : Leaf u48 288 := ⟨by decide +kernel⟩
def v150 : Leaf u49 240 := ⟨by decide +kernel⟩
def v151 : Leaf u49 288 := ⟨by decide +kernel⟩
def h152 : Residual u152 [193,240,288,289,336] := ⟨by decide +kernel⟩
def v153 : Leaf u50 145 := ⟨by decide +kernel⟩
def v154 : Leaf u50 146 := ⟨by decide +kernel⟩
def v155 : Leaf u50 240 := ⟨by decide +kernel⟩

def h156 : Residual u156 [288,336] := ⟨by decide +kernel⟩
def v157 : Leaf u52 144 := ⟨by decide +kernel⟩
def v158 : Leaf u54 193 := ⟨by decide +kernel⟩
def v159 : Leaf u55 432 := ⟨by decide +kernel⟩
def h160 : Residual u160 [240,336,384,432] := ⟨by decide +kernel⟩
def h161 : Residual u161 [240,336] := ⟨by decide +kernel⟩
def h162 : Residual u162 [288,289,336,384] := ⟨by decide +kernel⟩
def v163 : Leaf u56 241 := ⟨by decide +kernel⟩
def v164 : Leaf u56 242 := ⟨by decide +kernel⟩
def h165 : Residual u165 [336] := ⟨by decide +kernel⟩
def v166 : Leaf u56 336 := ⟨by decide +kernel⟩
def v167 : Leaf u57 145 := ⟨by decide +kernel⟩

def v168 : Leaf u57 193 := ⟨by decide +kernel⟩
def v169 : Leaf u57 288 := ⟨by decide +kernel⟩
def h170 : Residual u170 [288] := ⟨by decide +kernel⟩
def v171 : Leaf u58 288 := ⟨by decide +kernel⟩
def v172 : Leaf u60 193 := ⟨by decide +kernel⟩
def v173 : Leaf u62 193 := ⟨by decide +kernel⟩
def v174 : Leaf u62 240 := ⟨by decide +kernel⟩
def v175 : Leaf u65 96 := ⟨by decide +kernel⟩
def v176 : Leaf u65 145 := ⟨by decide +kernel⟩
def v177 : Leaf u65 193 := ⟨by decide +kernel⟩
def h178 : Residual u178 [288,336] := ⟨by decide +kernel⟩
def v179 : Leaf u65 241 := ⟨by decide +kernel⟩

def h180 : Residual u180 [336] := ⟨by decide +kernel⟩
def h181 : Residual u181 [240,288] := ⟨by decide +kernel⟩
def v182 : Leaf u72 96 := ⟨by decide +kernel⟩
def v183 : Leaf u72 145 := ⟨by decide +kernel⟩
def v184 : Leaf u72 240 := ⟨by decide +kernel⟩
def v185 : Leaf u72 288 := ⟨by decide +kernel⟩
def h186 : Residual u186 [240] := ⟨by decide +kernel⟩
def v187 : Leaf u77 96 := ⟨by decide +kernel⟩
def v188 : Leaf u77 240 := ⟨by decide +kernel⟩
def h189 : Residual u189 [288,289,384,385,433,480,528] := ⟨by decide +kernel⟩
def h190 : Residual u190 [288,289,384,480] := ⟨by decide +kernel⟩
def v191 : Leaf u79 242 := ⟨by decide +kernel⟩

def h192 : Residual u192 [384,385,432] := ⟨by decide +kernel⟩
def h193 : Residual u193 [384] := ⟨by decide +kernel⟩
def v194 : Leaf u79 290 := ⟨by decide +kernel⟩
def h195 : Residual u195 [288,289,384,480] := ⟨by decide +kernel⟩
def h196 : Residual u196 [288] := ⟨by decide +kernel⟩
def h197 : Residual u197 [384,432] := ⟨by decide +kernel⟩
def v198 : Leaf u80 289 := ⟨by decide +kernel⟩
def h199 : Residual u199 [288] := ⟨by decide +kernel⟩
def v200 : Leaf u81 241 := ⟨by decide +kernel⟩
def h201 : Residual u201 [288,289,384] := ⟨by decide +kernel⟩
def h202 : Residual u202 [288] := ⟨by decide +kernel⟩
def v203 : Leaf u83 288 := ⟨by decide +kernel⟩

def v204 : Leaf u83 289 := ⟨by decide +kernel⟩
def h205 : Residual u205 [288] := ⟨by decide +kernel⟩
def v206 : Leaf u84 288 := ⟨by decide +kernel⟩
def v207 : Leaf u88 337 := ⟨by decide +kernel⟩
def h208 : Residual u208 [528,720,768,1056,1152] := ⟨by decide +kernel⟩
def v209 : Leaf u88 481 := ⟨by decide +kernel⟩
def h210 : Residual u210 [720,768,864] := ⟨by decide +kernel⟩
def v211 : Leaf u88 625 := ⟨by decide +kernel⟩
def v212 : Leaf u88 720 := ⟨by decide +kernel⟩
def v213 : Leaf u88 768 := ⟨by decide +kernel⟩
def h214 : Residual u214 [912,1056,1344] := ⟨by decide +kernel⟩
def v215 : Leaf u89 193 := ⟨by decide +kernel⟩

def v216 : Leaf u89 432 := ⟨by decide +kernel⟩
def h217 : Residual u217 [432] := ⟨by decide +kernel⟩
def h218 : Residual u218 [289,528] := ⟨by decide +kernel⟩
def v219 : Leaf u90 289 := ⟨by decide +kernel⟩
def v220 : Leaf u93 432 := ⟨by decide +kernel⟩
def v221 : Leaf u93 528 := ⟨by decide +kernel⟩
def v222 : Leaf u93 720 := ⟨by decide +kernel⟩
def v223 : Leaf u95 193 := ⟨by decide +kernel⟩
def v224 : Leaf u95 240 := ⟨by decide +kernel⟩
def h225 : Residual u225 [192,193,240,241,288,336,384] := ⟨by decide +kernel⟩
def h226 : Residual u226 [192] := ⟨by decide +kernel⟩
def h227 : Residual u227 [240,241,288,336] := ⟨by decide +kernel⟩

def h228 : Residual u228 [240,288] := ⟨by decide +kernel⟩
def v229 : Leaf u97 194 := ⟨by decide +kernel⟩
def h230 : Residual u230 [288] := ⟨by decide +kernel⟩
def v231 : Leaf u97 241 := ⟨by decide +kernel⟩
def h232 : Residual u232 [192] := ⟨by decide +kernel⟩
def h233 : Residual u233 [240] := ⟨by decide +kernel⟩
def v234 : Leaf u98 193 := ⟨by decide +kernel⟩
def v235 : Leaf u99 192 := ⟨by decide +kernel⟩
def h236 : Residual u236 [240,288] := ⟨by decide +kernel⟩
def v237 : Leaf u100 193 := ⟨by decide +kernel⟩
def h238 : Residual u238 [192,288,336] := ⟨by decide +kernel⟩
def h239 : Residual u239 [288,336] := ⟨by decide +kernel⟩

def v240 : Leaf u103 193 := ⟨by decide +kernel⟩
def v241 : Leaf u103 288 := ⟨by decide +kernel⟩
def v242 : Leaf u104 192 := ⟨by decide +kernel⟩
def v243 : Leaf u105 192 := ⟨by decide +kernel⟩
def h244 : Residual u244 [192,240,288] := ⟨by decide +kernel⟩
def h245 : Residual u245 [240,288,336] := ⟨by decide +kernel⟩
def h246 : Residual u246 [240] := ⟨by decide +kernel⟩
def h247 : Residual u247 [288] := ⟨by decide +kernel⟩
def v248 : Leaf u106 241 := ⟨by decide +kernel⟩
def v249 : Leaf u108 192 := ⟨by decide +kernel⟩
def v250 : Leaf u110 145 := ⟨by decide +kernel⟩
def h251 : Residual u251 [240] := ⟨by decide +kernel⟩

def h252 : Residual u252 [384,432] := ⟨by decide +kernel⟩
def h253 : Residual u253 [337,384,481,720,768] := ⟨by decide +kernel⟩
def v254 : Leaf u116 337 := ⟨by decide +kernel⟩
def v255 : Leaf u116 384 := ⟨by decide +kernel⟩
def h256 : Residual u256 [288,336] := ⟨by decide +kernel⟩
def v257 : Leaf u119 288 := ⟨by decide +kernel⟩
def h258 : Residual u258 [336,384] := ⟨by decide +kernel⟩
def v259 : Leaf u120 336 := ⟨by decide +kernel⟩
def v260 : Leaf u121 288 := ⟨by decide +kernel⟩
def v261 : Leaf u124 336 := ⟨by decide +kernel⟩
def v262 : Leaf u125 240 := ⟨by decide +kernel⟩
def h263 : Residual u263 [336] := ⟨by decide +kernel⟩

def v264 : Leaf u127 336 := ⟨by decide +kernel⟩
def v265 : Leaf u131 193 := ⟨by decide +kernel⟩
def h266 : Residual u266 [720,768,864,912] := ⟨by decide +kernel⟩
def h267 : Residual u267 [432] := ⟨by decide +kernel⟩
def v268 : Leaf u131 432 := ⟨by decide +kernel⟩
def h269 : Residual u269 [528,576,672,768] := ⟨by decide +kernel⟩
def h270 : Residual u270 [384,432,528] := ⟨by decide +kernel⟩
def h271 : Residual u271 [384] := ⟨by decide +kernel⟩
def h272 : Residual u272 [432,528] := ⟨by decide +kernel⟩
def v273 : Leaf u133 432 := ⟨by decide +kernel⟩
def h274 : Residual u274 [336,384,528] := ⟨by decide +kernel⟩
def v275 : Leaf u134 288 := ⟨by decide +kernel⟩

def v276 : Leaf u134 336 := ⟨by decide +kernel⟩
def v277 : Leaf u134 384 := ⟨by decide +kernel⟩
def h278 : Residual u278 [336,337,384,528] := ⟨by decide +kernel⟩
def v279 : Leaf u135 289 := ⟨by decide +kernel⟩
def h280 : Residual u280 [384] := ⟨by decide +kernel⟩
def v281 : Leaf u135 384 := ⟨by decide +kernel⟩
def v282 : Leaf u136 288 := ⟨by decide +kernel⟩
def v283 : Leaf u138 336 := ⟨by decide +kernel⟩
def v284 : Leaf u138 384 := ⟨by decide +kernel⟩
def v285 : Leaf u147 288 := ⟨by decide +kernel⟩
def v286 : Leaf u147 336 := ⟨by decide +kernel⟩
def v287 : Leaf u152 193 := ⟨by decide +kernel⟩

def h288 : Residual u288 [288,289,336,384] := ⟨by decide +kernel⟩
def v289 : Leaf u152 288 := ⟨by decide +kernel⟩
def v290 : Leaf u152 289 := ⟨by decide +kernel⟩
def v291 : Leaf u152 336 := ⟨by decide +kernel⟩
def v292 : Leaf u156 288 := ⟨by decide +kernel⟩
def v293 : Leaf u156 336 := ⟨by decide +kernel⟩
def v294 : Leaf u160 240 := ⟨by decide +kernel⟩
def v295 : Leaf u160 336 := ⟨by decide +kernel⟩
def v296 : Leaf u160 384 := ⟨by decide +kernel⟩
def v297 : Leaf u160 432 := ⟨by decide +kernel⟩
def v298 : Leaf u161 240 := ⟨by decide +kernel⟩
def v299 : Leaf u161 336 := ⟨by decide +kernel⟩

def h300 : Residual u300 [336,384,528] := ⟨by decide +kernel⟩
def v301 : Leaf u162 289 := ⟨by decide +kernel⟩
def v302 : Leaf u162 336 := ⟨by decide +kernel⟩
def v303 : Leaf u162 384 := ⟨by decide +kernel⟩
def v304 : Leaf u165 336 := ⟨by decide +kernel⟩
def v305 : Leaf u170 288 := ⟨by decide +kernel⟩
def h306 : Residual u306 [336,384] := ⟨by decide +kernel⟩
def v307 : Leaf u178 336 := ⟨by decide +kernel⟩
def v308 : Leaf u180 336 := ⟨by decide +kernel⟩
def h309 : Residual u309 [288] := ⟨by decide +kernel⟩
def v310 : Leaf u181 288 := ⟨by decide +kernel⟩
def v311 : Leaf u186 240 := ⟨by decide +kernel⟩

def h312 : Residual u312 [384,385,433,480,481,528,529,576,577,624,672,720,768] := ⟨by decide +kernel⟩
def h313 : Residual u313 [384,480,528,576,624] := ⟨by decide +kernel⟩
def h314 : Residual u314 [433,480,481,528,576] := ⟨by decide +kernel⟩
def v315 : Leaf u189 385 := ⟨by decide +kernel⟩
def v316 : Leaf u189 433 := ⟨by decide +kernel⟩
def h317 : Residual u317 [528] := ⟨by decide +kernel⟩
def v318 : Leaf u189 528 := ⟨by decide +kernel⟩
def h319 : Residual u319 [384,480,528,576,624,672] := ⟨by decide +kernel⟩
def v320 : Leaf u190 289 := ⟨by decide +kernel⟩
def h321 : Residual u321 [480] := ⟨by decide +kernel⟩
def v322 : Leaf u190 480 := ⟨by decide +kernel⟩
def h323 : Residual u323 [432,480,528] := ⟨by decide +kernel⟩

def v324 : Leaf u192 385 := ⟨by decide +kernel⟩
def v325 : Leaf u192 432 := ⟨by decide +kernel⟩
def v326 : Leaf u193 384 := ⟨by decide +kernel⟩
def h327 : Residual u327 [384,480,528,576,624,672] := ⟨by decide +kernel⟩
def v328 : Leaf u195 289 := ⟨by decide +kernel⟩
def h329 : Residual u329 [480,528] := ⟨by decide +kernel⟩
def v330 : Leaf u195 480 := ⟨by decide +kernel⟩
def v331 : Leaf u196 288 := ⟨by decide +kernel⟩
def h332 : Residual u332 [432] := ⟨by decide +kernel⟩
def v333 : Leaf u197 432 := ⟨by decide +kernel⟩
def v334 : Leaf u199 288 := ⟨by decide +kernel⟩
def h335 : Residual u335 [384,385,480,528,576] := ⟨by decide +kernel⟩

def h336 : Residual u336 [384] := ⟨by decide +kernel⟩
def v337 : Leaf u201 384 := ⟨by decide +kernel⟩
def h338 : Residual u338 [384] := ⟨by decide +kernel⟩
def h339 : Residual u339 [384] := ⟨by decide +kernel⟩
def h340 : Residual u340 [2160,2400,2640,2688,2784,2880] := ⟨by decide +kernel⟩
def h341 : Residual u341 [1056] := ⟨by decide +kernel⟩
def v342 : Leaf u208 768 := ⟨by decide +kernel⟩
def v343 : Leaf u208 1056 := ⟨by decide +kernel⟩
def v344 : Leaf u208 1152 := ⟨by decide +kernel⟩
def v345 : Leaf u210 720 := ⟨by decide +kernel⟩
def v346 : Leaf u210 768 := ⟨by decide +kernel⟩
def v347 : Leaf u210 864 := ⟨by decide +kernel⟩

def v348 : Leaf u214 912 := ⟨by decide +kernel⟩
def v349 : Leaf u214 1056 := ⟨by decide +kernel⟩
def v350 : Leaf u214 1344 := ⟨by decide +kernel⟩
def v351 : Leaf u217 432 := ⟨by decide +kernel⟩
def v352 : Leaf u218 289 := ⟨by decide +kernel⟩
def v353 : Leaf u218 528 := ⟨by decide +kernel⟩
def h354 : Residual u354 [288,336,384,432,576,624] := ⟨by decide +kernel⟩
def v355 : Leaf u225 193 := ⟨by decide +kernel⟩
def h356 : Residual u356 [288,336,384,576] := ⟨by decide +kernel⟩
def v357 : Leaf u225 241 := ⟨by decide +kernel⟩
def h358 : Residual u358 [336,384] := ⟨by decide +kernel⟩
def v359 : Leaf u225 336 := ⟨by decide +kernel⟩

def v360 : Leaf u225 384 := ⟨by decide +kernel⟩
def v361 : Leaf u226 192 := ⟨by decide +kernel⟩
def h362 : Residual u362 [288,336,337,384] := ⟨by decide +kernel⟩
def h363 : Residual u363 [288] := ⟨by decide +kernel⟩
def h364 : Residual u364 [336,384] := ⟨by decide +kernel⟩
def v365 : Leaf u227 336 := ⟨by decide +kernel⟩
def h366 : Residual u366 [288,336] := ⟨by decide +kernel⟩
def v367 : Leaf u228 288 := ⟨by decide +kernel⟩
def h368 : Residual u368 [336] := ⟨by decide +kernel⟩
def v369 : Leaf u232 192 := ⟨by decide +kernel⟩
def v370 : Leaf u233 240 := ⟨by decide +kernel⟩
def h371 : Residual u371 [288] := ⟨by decide +kernel⟩

def v372 : Leaf u236 288 := ⟨by decide +kernel⟩
def v373 : Leaf u238 192 := ⟨by decide +kernel⟩
def v374 : Leaf u238 288 := ⟨by decide +kernel⟩
def v375 : Leaf u238 336 := ⟨by decide +kernel⟩
def h376 : Residual u376 [336,384] := ⟨by decide +kernel⟩
def v377 : Leaf u239 336 := ⟨by decide +kernel⟩
def v378 : Leaf u244 192 := ⟨by decide +kernel⟩
def v379 : Leaf u244 240 := ⟨by decide +kernel⟩
def v380 : Leaf u244 288 := ⟨by decide +kernel⟩
def h381 : Residual u381 [288,336,384] := ⟨by decide +kernel⟩
def h382 : Residual u382 [336] := ⟨by decide +kernel⟩
def v383 : Leaf u245 336 := ⟨by decide +kernel⟩

def v384 : Leaf u246 240 := ⟨by decide +kernel⟩
def v385 : Leaf u247 288 := ⟨by decide +kernel⟩
def v386 : Leaf u251 240 := ⟨by decide +kernel⟩
def v387 : Leaf u252 384 := ⟨by decide +kernel⟩
def v388 : Leaf u252 432 := ⟨by decide +kernel⟩
def v389 : Leaf u253 337 := ⟨by decide +kernel⟩
def h390 : Residual u390 [768,864,912] := ⟨by decide +kernel⟩
def v391 : Leaf u253 481 := ⟨by decide +kernel⟩
def v392 : Leaf u253 720 := ⟨by decide +kernel⟩
def v393 : Leaf u253 768 := ⟨by decide +kernel⟩
def v394 : Leaf u256 288 := ⟨by decide +kernel⟩
def v395 : Leaf u256 336 := ⟨by decide +kernel⟩

def h396 : Residual u396 [384,528] := ⟨by decide +kernel⟩
def v397 : Leaf u258 384 := ⟨by decide +kernel⟩
def v398 : Leaf u263 336 := ⟨by decide +kernel⟩
def v399 : Leaf u266 720 := ⟨by decide +kernel⟩
def v400 : Leaf u266 768 := ⟨by decide +kernel⟩
def v401 : Leaf u266 864 := ⟨by decide +kernel⟩
def v402 : Leaf u266 912 := ⟨by decide +kernel⟩
def v403 : Leaf u267 432 := ⟨by decide +kernel⟩
def v404 : Leaf u269 528 := ⟨by decide +kernel⟩
def v405 : Leaf u269 576 := ⟨by decide +kernel⟩
def v406 : Leaf u269 672 := ⟨by decide +kernel⟩
def v407 : Leaf u269 768 := ⟨by decide +kernel⟩

def v408 : Leaf u270 384 := ⟨by decide +kernel⟩
def v409 : Leaf u270 432 := ⟨by decide +kernel⟩
def v410 : Leaf u270 528 := ⟨by decide +kernel⟩
def v411 : Leaf u271 384 := ⟨by decide +kernel⟩
def v412 : Leaf u272 432 := ⟨by decide +kernel⟩
def v413 : Leaf u272 528 := ⟨by decide +kernel⟩
def v414 : Leaf u274 336 := ⟨by decide +kernel⟩
def v415 : Leaf u274 384 := ⟨by decide +kernel⟩
def v416 : Leaf u274 528 := ⟨by decide +kernel⟩
def h417 : Residual u417 [384,528] := ⟨by decide +kernel⟩
def v418 : Leaf u278 337 := ⟨by decide +kernel⟩
def h419 : Residual u419 [528,576] := ⟨by decide +kernel⟩

def v420 : Leaf u278 528 := ⟨by decide +kernel⟩
def h421 : Residual u421 [528] := ⟨by decide +kernel⟩
def h422 : Residual u422 [384] := ⟨by decide +kernel⟩
def v423 : Leaf u288 289 := ⟨by decide +kernel⟩
def v424 : Leaf u288 336 := ⟨by decide +kernel⟩
def v425 : Leaf u288 384 := ⟨by decide +kernel⟩
def v426 : Leaf u300 336 := ⟨by decide +kernel⟩
def v427 : Leaf u300 384 := ⟨by decide +kernel⟩
def v428 : Leaf u300 528 := ⟨by decide +kernel⟩
def v429 : Leaf u306 336 := ⟨by decide +kernel⟩
def v430 : Leaf u306 384 := ⟨by decide +kernel⟩
def v431 : Leaf u309 288 := ⟨by decide +kernel⟩

def h432 : Residual u432 [528,576,624,672,768,816,864,912,960,1008,1056,1104,1200] := ⟨by decide +kernel⟩
def h433 : Residual u433 [576] := ⟨by decide +kernel⟩
def v434 : Leaf u312 433 := ⟨by decide +kernel⟩
def h435 : Residual u435 [528,576,624,672,720,768,816,864,912] := ⟨by decide +kernel⟩
def v436 : Leaf u312 481 := ⟨by decide +kernel⟩
def h437 : Residual u437 [576,624,672,720,768,816,864,912] := ⟨by decide +kernel⟩
def v438 : Leaf u312 529 := ⟨by decide +kernel⟩
def h439 : Residual u439 [624,672,720,768,816,864] := ⟨by decide +kernel⟩
def v440 : Leaf u312 577 := ⟨by decide +kernel⟩
def h441 : Residual u441 [672,720,768] := ⟨by decide +kernel⟩
def h442 : Residual u442 [720] := ⟨by decide +kernel⟩
def v443 : Leaf u312 720 := ⟨by decide +kernel⟩

def v444 : Leaf u312 768 := ⟨by decide +kernel⟩
def h445 : Residual u445 [576] := ⟨by decide +kernel⟩
def v446 : Leaf u313 480 := ⟨by decide +kernel⟩
def v447 : Leaf u313 528 := ⟨by decide +kernel⟩
def v448 : Leaf u313 576 := ⟨by decide +kernel⟩
def v449 : Leaf u313 624 := ⟨by decide +kernel⟩
def v450 : Leaf u314 433 := ⟨by decide +kernel⟩
def h451 : Residual u451 [528,576,624,672] := ⟨by decide +kernel⟩
def v452 : Leaf u314 481 := ⟨by decide +kernel⟩
def h453 : Residual u453 [576,624] := ⟨by decide +kernel⟩
def v454 : Leaf u314 576 := ⟨by decide +kernel⟩
def v455 : Leaf u317 528 := ⟨by decide +kernel⟩

def h456 : Residual u456 [624] := ⟨by decide +kernel⟩
def v457 : Leaf u319 480 := ⟨by decide +kernel⟩
def v458 : Leaf u319 528 := ⟨by decide +kernel⟩
def v459 : Leaf u319 576 := ⟨by decide +kernel⟩
def v460 : Leaf u319 624 := ⟨by decide +kernel⟩
def v461 : Leaf u319 672 := ⟨by decide +kernel⟩
def v462 : Leaf u321 480 := ⟨by decide +kernel⟩
def h463 : Residual u463 [480] := ⟨by decide +kernel⟩
def v464 : Leaf u323 480 := ⟨by decide +kernel⟩
def v465 : Leaf u323 528 := ⟨by decide +kernel⟩
def h466 : Residual u466 [672,768,816,864] := ⟨by decide +kernel⟩
def h467 : Residual u467 [816] := ⟨by decide +kernel⟩

def v468 : Leaf u327 528 := ⟨by decide +kernel⟩
def v469 : Leaf u327 576 := ⟨by decide +kernel⟩
def v470 : Leaf u327 624 := ⟨by decide +kernel⟩
def v471 : Leaf u327 672 := ⟨by decide +kernel⟩
def v472 : Leaf u329 480 := ⟨by decide +kernel⟩
def v473 : Leaf u329 528 := ⟨by decide +kernel⟩
def v474 : Leaf u332 432 := ⟨by decide +kernel⟩
def h475 : Residual u475 [480,528,576,624,672] := ⟨by decide +kernel⟩
def v476 : Leaf u335 385 := ⟨by decide +kernel⟩
def h477 : Residual u477 [528,576] := ⟨by decide +kernel⟩
def v478 : Leaf u335 528 := ⟨by decide +kernel⟩
def v479 : Leaf u335 576 := ⟨by decide +kernel⟩

def v480 : Leaf u336 384 := ⟨by decide +kernel⟩
def v481 : Leaf u338 384 := ⟨by decide +kernel⟩
def v482 : Leaf u339 384 := ⟨by decide +kernel⟩
def v483 : Leaf u340 2160 := ⟨by decide +kernel⟩
def v484 : Leaf u340 2400 := ⟨by decide +kernel⟩
def v485 : Leaf u340 2640 := ⟨by decide +kernel⟩
def v486 : Leaf u340 2688 := ⟨by decide +kernel⟩
def v487 : Leaf u340 2784 := ⟨by decide +kernel⟩
def v488 : Leaf u340 2880 := ⟨by decide +kernel⟩
def v489 : Leaf u341 1056 := ⟨by decide +kernel⟩
def h490 : Residual u490 [1968,2064,2112,2208,2352,2496,2592,2688,2736,2784,2976,3024,3072,3168,3264,3312,3456,3504] := ⟨by decide +kernel⟩
def h491 : Residual u491 [864,912,1008,1536] := ⟨by decide +kernel⟩

def h492 : Residual u492 [816,864] := ⟨by decide +kernel⟩
def h493 : Residual u493 [576] := ⟨by decide +kernel⟩
def v494 : Leaf u354 576 := ⟨by decide +kernel⟩
def v495 : Leaf u354 624 := ⟨by decide +kernel⟩
def h496 : Residual u496 [1104,1200,1344,1536] := ⟨by decide +kernel⟩
def h497 : Residual u497 [624] := ⟨by decide +kernel⟩
def h498 : Residual u498 [912] := ⟨by decide +kernel⟩
def v499 : Leaf u356 576 := ⟨by decide +kernel⟩
def v500 : Leaf u358 336 := ⟨by decide +kernel⟩
def v501 : Leaf u358 384 := ⟨by decide +kernel⟩
def h502 : Residual u502 [384,576,624,672,720,816,864] := ⟨by decide +kernel⟩
def h503 : Residual u503 [384,576,624] := ⟨by decide +kernel⟩

def v504 : Leaf u362 337 := ⟨by decide +kernel⟩
def h505 : Residual u505 [576] := ⟨by decide +kernel⟩
def v506 : Leaf u363 288 := ⟨by decide +kernel⟩
def h507 : Residual u507 [384,432] := ⟨by decide +kernel⟩
def v508 : Leaf u364 384 := ⟨by decide +kernel⟩
def v509 : Leaf u366 288 := ⟨by decide +kernel⟩
def v510 : Leaf u366 336 := ⟨by decide +kernel⟩
def v511 : Leaf u368 336 := ⟨by decide +kernel⟩
def v512 : Leaf u371 288 := ⟨by decide +kernel⟩
def h513 : Residual u513 [624] := ⟨by decide +kernel⟩
def v514 : Leaf u376 384 := ⟨by decide +kernel⟩
def v515 : Leaf u381 288 := ⟨by decide +kernel⟩

def v516 : Leaf u381 336 := ⟨by decide +kernel⟩
def v517 : Leaf u381 384 := ⟨by decide +kernel⟩
def v518 : Leaf u382 336 := ⟨by decide +kernel⟩
def h519 : Residual u519 [1632] := ⟨by decide +kernel⟩
def v520 : Leaf u390 864 := ⟨by decide +kernel⟩
def v521 : Leaf u390 912 := ⟨by decide +kernel⟩
def v522 : Leaf u396 384 := ⟨by decide +kernel⟩
def v523 : Leaf u396 528 := ⟨by decide +kernel⟩
def v524 : Leaf u417 384 := ⟨by decide +kernel⟩
def v525 : Leaf u417 528 := ⟨by decide +kernel⟩
def v526 : Leaf u419 528 := ⟨by decide +kernel⟩
def v527 : Leaf u419 576 := ⟨by decide +kernel⟩

def v528 : Leaf u421 528 := ⟨by decide +kernel⟩
def v529 : Leaf u422 384 := ⟨by decide +kernel⟩
def v530 : Leaf u432 528 := ⟨by decide +kernel⟩
def h531 : Residual u531 [4128] := ⟨by decide +kernel⟩
def h532 : Residual u532 [2160,2400,2496,2592,2736] := ⟨by decide +kernel⟩
def h533 : Residual u533 [1632,1680,1728,1776] := ⟨by decide +kernel⟩
def h534 : Residual u534 [1344,1392,1488] := ⟨by decide +kernel⟩
def h535 : Residual u535 [1200,1248,1344] := ⟨by decide +kernel⟩
def h536 : Residual u536 [1200,1248] := ⟨by decide +kernel⟩
def h537 : Residual u537 [1056,1104] := ⟨by decide +kernel⟩
def h538 : Residual u538 [1008,1056] := ⟨by decide +kernel⟩
def v539 : Leaf u432 1008 := ⟨by decide +kernel⟩

def v540 : Leaf u432 1056 := ⟨by decide +kernel⟩
def v541 : Leaf u432 1104 := ⟨by decide +kernel⟩
def v542 : Leaf u432 1200 := ⟨by decide +kernel⟩
def v543 : Leaf u433 576 := ⟨by decide +kernel⟩
def h544 : Residual u544 [1344,1392,1488,1536,1632,1728,1776] := ⟨by decide +kernel⟩
def h545 : Residual u545 [1104,1200,1248,1344] := ⟨by decide +kernel⟩
def h546 : Residual u546 [960,1008] := ⟨by decide +kernel⟩
def h547 : Residual u547 [816,864,912] := ⟨by decide +kernel⟩
def h548 : Residual u548 [816,864] := ⟨by decide +kernel⟩
def v549 : Leaf u435 768 := ⟨by decide +kernel⟩
def v550 : Leaf u435 816 := ⟨by decide +kernel⟩
def v551 : Leaf u435 864 := ⟨by decide +kernel⟩

def v552 : Leaf u435 912 := ⟨by decide +kernel⟩
def h553 : Residual u553 [1056,1104,1200] := ⟨by decide +kernel⟩
def h554 : Residual u554 [912,960] := ⟨by decide +kernel⟩
def h555 : Residual u555 [768,816] := ⟨by decide +kernel⟩
def h556 : Residual u556 [768] := ⟨by decide +kernel⟩
def v557 : Leaf u437 768 := ⟨by decide +kernel⟩
def v558 : Leaf u437 816 := ⟨by decide +kernel⟩
def v559 : Leaf u437 864 := ⟨by decide +kernel⟩
def v560 : Leaf u437 912 := ⟨by decide +kernel⟩
def h561 : Residual u561 [768,816] := ⟨by decide +kernel⟩
def h562 : Residual u562 [720] := ⟨by decide +kernel⟩
def v563 : Leaf u439 720 := ⟨by decide +kernel⟩

def v564 : Leaf u439 768 := ⟨by decide +kernel⟩
def v565 : Leaf u439 816 := ⟨by decide +kernel⟩
def v566 : Leaf u439 864 := ⟨by decide +kernel⟩
def v567 : Leaf u441 672 := ⟨by decide +kernel⟩
def v568 : Leaf u441 720 := ⟨by decide +kernel⟩
def v569 : Leaf u441 768 := ⟨by decide +kernel⟩
def v570 : Leaf u442 720 := ⟨by decide +kernel⟩
def v571 : Leaf u445 576 := ⟨by decide +kernel⟩
def h572 : Residual u572 [624] := ⟨by decide +kernel⟩
def v573 : Leaf u451 576 := ⟨by decide +kernel⟩
def v574 : Leaf u451 624 := ⟨by decide +kernel⟩
def v575 : Leaf u451 672 := ⟨by decide +kernel⟩

def v576 : Leaf u453 576 := ⟨by decide +kernel⟩
def v577 : Leaf u453 624 := ⟨by decide +kernel⟩
def v578 : Leaf u456 624 := ⟨by decide +kernel⟩
def v579 : Leaf u463 480 := ⟨by decide +kernel⟩
def v580 : Leaf u466 672 := ⟨by decide +kernel⟩
def v581 : Leaf u466 768 := ⟨by decide +kernel⟩
def v582 : Leaf u466 816 := ⟨by decide +kernel⟩
def v583 : Leaf u466 864 := ⟨by decide +kernel⟩
def v584 : Leaf u467 816 := ⟨by decide +kernel⟩
def v585 : Leaf u475 480 := ⟨by decide +kernel⟩
def h586 : Residual u586 [672] := ⟨by decide +kernel⟩
def v587 : Leaf u475 576 := ⟨by decide +kernel⟩

def v588 : Leaf u475 624 := ⟨by decide +kernel⟩
def v589 : Leaf u475 672 := ⟨by decide +kernel⟩
def v590 : Leaf u477 528 := ⟨by decide +kernel⟩
def v591 : Leaf u477 576 := ⟨by decide +kernel⟩
def v592 : Leaf u490 1968 := ⟨by decide +kernel⟩
def v593 : Leaf u490 2064 := ⟨by decide +kernel⟩
def v594 : Leaf u490 2112 := ⟨by decide +kernel⟩
def v595 : Leaf u490 2208 := ⟨by decide +kernel⟩
def v596 : Leaf u490 2352 := ⟨by decide +kernel⟩
def v597 : Leaf u490 2496 := ⟨by decide +kernel⟩
def v598 : Leaf u490 2592 := ⟨by decide +kernel⟩
def v599 : Leaf u490 2688 := ⟨by decide +kernel⟩

def v600 : Leaf u490 2736 := ⟨by decide +kernel⟩
def v601 : Leaf u490 2784 := ⟨by decide +kernel⟩
def v602 : Leaf u490 2976 := ⟨by decide +kernel⟩
def v603 : Leaf u490 3024 := ⟨by decide +kernel⟩
def v604 : Leaf u490 3072 := ⟨by decide +kernel⟩
def v605 : Leaf u490 3168 := ⟨by decide +kernel⟩
def v606 : Leaf u490 3264 := ⟨by decide +kernel⟩
def v607 : Leaf u490 3312 := ⟨by decide +kernel⟩
def v608 : Leaf u490 3456 := ⟨by decide +kernel⟩
def v609 : Leaf u490 3504 := ⟨by decide +kernel⟩
def v610 : Leaf u491 864 := ⟨by decide +kernel⟩
def v611 : Leaf u491 912 := ⟨by decide +kernel⟩

def v612 : Leaf u491 1008 := ⟨by decide +kernel⟩
def v613 : Leaf u491 1536 := ⟨by decide +kernel⟩
def v614 : Leaf u492 816 := ⟨by decide +kernel⟩
def v615 : Leaf u492 864 := ⟨by decide +kernel⟩
def v616 : Leaf u493 576 := ⟨by decide +kernel⟩
def v617 : Leaf u496 1104 := ⟨by decide +kernel⟩
def v618 : Leaf u496 1200 := ⟨by decide +kernel⟩
def v619 : Leaf u496 1344 := ⟨by decide +kernel⟩
def v620 : Leaf u496 1536 := ⟨by decide +kernel⟩
def v621 : Leaf u497 624 := ⟨by decide +kernel⟩
def v622 : Leaf u498 912 := ⟨by decide +kernel⟩
def h623 : Residual u623 [4416] := ⟨by decide +kernel⟩

def h624 : Residual u624 [912] := ⟨by decide +kernel⟩
def v625 : Leaf u502 624 := ⟨by decide +kernel⟩
def v626 : Leaf u502 672 := ⟨by decide +kernel⟩
def v627 : Leaf u502 720 := ⟨by decide +kernel⟩
def v628 : Leaf u502 816 := ⟨by decide +kernel⟩
def v629 : Leaf u502 864 := ⟨by decide +kernel⟩
def h630 : Residual u630 [1152] := ⟨by decide +kernel⟩
def v631 : Leaf u503 576 := ⟨by decide +kernel⟩
def v632 : Leaf u503 624 := ⟨by decide +kernel⟩
def v633 : Leaf u505 576 := ⟨by decide +kernel⟩
def v634 : Leaf u507 384 := ⟨by decide +kernel⟩
def v635 : Leaf u507 432 := ⟨by decide +kernel⟩

def v636 : Leaf u513 624 := ⟨by decide +kernel⟩
def v637 : Leaf u519 1632 := ⟨by decide +kernel⟩
def v638 : Leaf u531 4128 := ⟨by decide +kernel⟩
def v639 : Leaf u532 2160 := ⟨by decide +kernel⟩
def v640 : Leaf u532 2400 := ⟨by decide +kernel⟩
def v641 : Leaf u532 2496 := ⟨by decide +kernel⟩
def v642 : Leaf u532 2592 := ⟨by decide +kernel⟩
def v643 : Leaf u532 2736 := ⟨by decide +kernel⟩
def v644 : Leaf u533 1632 := ⟨by decide +kernel⟩
def v645 : Leaf u533 1680 := ⟨by decide +kernel⟩
def v646 : Leaf u533 1728 := ⟨by decide +kernel⟩
def v647 : Leaf u533 1776 := ⟨by decide +kernel⟩

def v648 : Leaf u534 1344 := ⟨by decide +kernel⟩
def v649 : Leaf u534 1392 := ⟨by decide +kernel⟩
def v650 : Leaf u534 1488 := ⟨by decide +kernel⟩
def v651 : Leaf u535 1200 := ⟨by decide +kernel⟩
def v652 : Leaf u535 1248 := ⟨by decide +kernel⟩
def v653 : Leaf u535 1344 := ⟨by decide +kernel⟩
def v654 : Leaf u536 1200 := ⟨by decide +kernel⟩
def v655 : Leaf u536 1248 := ⟨by decide +kernel⟩
def v656 : Leaf u537 1056 := ⟨by decide +kernel⟩
def v657 : Leaf u537 1104 := ⟨by decide +kernel⟩
def v658 : Leaf u538 1008 := ⟨by decide +kernel⟩
def v659 : Leaf u538 1056 := ⟨by decide +kernel⟩

def v660 : Leaf u544 1344 := ⟨by decide +kernel⟩
def v661 : Leaf u544 1392 := ⟨by decide +kernel⟩
def v662 : Leaf u544 1488 := ⟨by decide +kernel⟩
def v663 : Leaf u544 1536 := ⟨by decide +kernel⟩
def v664 : Leaf u544 1632 := ⟨by decide +kernel⟩
def v665 : Leaf u544 1728 := ⟨by decide +kernel⟩
def v666 : Leaf u544 1776 := ⟨by decide +kernel⟩
def v667 : Leaf u545 1104 := ⟨by decide +kernel⟩
def v668 : Leaf u545 1200 := ⟨by decide +kernel⟩
def v669 : Leaf u545 1248 := ⟨by decide +kernel⟩
def v670 : Leaf u545 1344 := ⟨by decide +kernel⟩
def v671 : Leaf u546 960 := ⟨by decide +kernel⟩

def v672 : Leaf u546 1008 := ⟨by decide +kernel⟩
def v673 : Leaf u547 816 := ⟨by decide +kernel⟩
def v674 : Leaf u547 864 := ⟨by decide +kernel⟩
def v675 : Leaf u547 912 := ⟨by decide +kernel⟩
def v676 : Leaf u548 816 := ⟨by decide +kernel⟩
def v677 : Leaf u548 864 := ⟨by decide +kernel⟩
def v678 : Leaf u553 1056 := ⟨by decide +kernel⟩
def v679 : Leaf u553 1104 := ⟨by decide +kernel⟩
def v680 : Leaf u553 1200 := ⟨by decide +kernel⟩
def v681 : Leaf u554 912 := ⟨by decide +kernel⟩
def v682 : Leaf u554 960 := ⟨by decide +kernel⟩
def v683 : Leaf u555 768 := ⟨by decide +kernel⟩

def v684 : Leaf u555 816 := ⟨by decide +kernel⟩
def v685 : Leaf u556 768 := ⟨by decide +kernel⟩
def v686 : Leaf u561 768 := ⟨by decide +kernel⟩
def v687 : Leaf u561 816 := ⟨by decide +kernel⟩
def v688 : Leaf u562 720 := ⟨by decide +kernel⟩
def v689 : Leaf u572 624 := ⟨by decide +kernel⟩
def v690 : Leaf u586 672 := ⟨by decide +kernel⟩
def v691 : Leaf u623 4416 := ⟨by decide +kernel⟩
def v692 : Leaf u624 912 := ⟨by decide +kernel⟩
def v693 : Leaf u630 1152 := ⟨by decide +kernel⟩

theorem v630 : Good u630 :=
  joinKeys u630 [1152] h630.down
    [⟨1152,v693.down⟩] rfl
theorem v624 : Good u624 :=
  joinKeys u624 [912] h624.down
    [⟨912,v692.down⟩] rfl
theorem v623 : Good u623 :=
  joinKeys u623 [4416] h623.down
    [⟨4416,v691.down⟩] rfl
theorem v586 : Good u586 :=
  joinKeys u586 [672] h586.down
    [⟨672,v690.down⟩] rfl
theorem v572 : Good u572 :=
  joinKeys u572 [624] h572.down
    [⟨624,v689.down⟩] rfl
theorem v562 : Good u562 :=
  joinKeys u562 [720] h562.down
    [⟨720,v688.down⟩] rfl
theorem v561 : Good u561 :=
  joinKeys u561 [768,816] h561.down
    [⟨768,v686.down⟩,⟨816,v687.down⟩] rfl
theorem v556 : Good u556 :=
  joinKeys u556 [768] h556.down
    [⟨768,v685.down⟩] rfl
theorem v555 : Good u555 :=
  joinKeys u555 [768,816] h555.down
    [⟨768,v683.down⟩,⟨816,v684.down⟩] rfl
theorem v554 : Good u554 :=
  joinKeys u554 [912,960] h554.down
    [⟨912,v681.down⟩,⟨960,v682.down⟩] rfl
theorem v553 : Good u553 :=
  joinKeys u553 [1056,1104,1200] h553.down
    [⟨1056,v678.down⟩,⟨1104,v679.down⟩,⟨1200,v680.down⟩] rfl
theorem v548 : Good u548 :=
  joinKeys u548 [816,864] h548.down
    [⟨816,v676.down⟩,⟨864,v677.down⟩] rfl
theorem v547 : Good u547 :=
  joinKeys u547 [816,864,912] h547.down
    [⟨816,v673.down⟩,⟨864,v674.down⟩,⟨912,v675.down⟩] rfl
theorem v546 : Good u546 :=
  joinKeys u546 [960,1008] h546.down
    [⟨960,v671.down⟩,⟨1008,v672.down⟩] rfl
theorem v545 : Good u545 :=
  joinKeys u545 [1104,1200,1248,1344] h545.down
    [⟨1104,v667.down⟩,⟨1200,v668.down⟩,⟨1248,v669.down⟩,⟨1344,v670.down⟩] rfl
theorem v544 : Good u544 :=
  joinKeys u544 [1344,1392,1488,1536,1632,1728,1776] h544.down
    [⟨1344,v660.down⟩,⟨1392,v661.down⟩,⟨1488,v662.down⟩,⟨1536,v663.down⟩,⟨1632,v664.down⟩,⟨1728,v665.down⟩,⟨1776,v666.down⟩] rfl
theorem v538 : Good u538 :=
  joinKeys u538 [1008,1056] h538.down
    [⟨1008,v658.down⟩,⟨1056,v659.down⟩] rfl
theorem v537 : Good u537 :=
  joinKeys u537 [1056,1104] h537.down
    [⟨1056,v656.down⟩,⟨1104,v657.down⟩] rfl
theorem v536 : Good u536 :=
  joinKeys u536 [1200,1248] h536.down
    [⟨1200,v654.down⟩,⟨1248,v655.down⟩] rfl
theorem v535 : Good u535 :=
  joinKeys u535 [1200,1248,1344] h535.down
    [⟨1200,v651.down⟩,⟨1248,v652.down⟩,⟨1344,v653.down⟩] rfl
theorem v534 : Good u534 :=
  joinKeys u534 [1344,1392,1488] h534.down
    [⟨1344,v648.down⟩,⟨1392,v649.down⟩,⟨1488,v650.down⟩] rfl
theorem v533 : Good u533 :=
  joinKeys u533 [1632,1680,1728,1776] h533.down
    [⟨1632,v644.down⟩,⟨1680,v645.down⟩,⟨1728,v646.down⟩,⟨1776,v647.down⟩] rfl
theorem v532 : Good u532 :=
  joinKeys u532 [2160,2400,2496,2592,2736] h532.down
    [⟨2160,v639.down⟩,⟨2400,v640.down⟩,⟨2496,v641.down⟩,⟨2592,v642.down⟩,⟨2736,v643.down⟩] rfl
theorem v531 : Good u531 :=
  joinKeys u531 [4128] h531.down
    [⟨4128,v638.down⟩] rfl
theorem v519 : Good u519 :=
  joinKeys u519 [1632] h519.down
    [⟨1632,v637.down⟩] rfl
theorem v513 : Good u513 :=
  joinKeys u513 [624] h513.down
    [⟨624,v636.down⟩] rfl
theorem v507 : Good u507 :=
  joinKeys u507 [384,432] h507.down
    [⟨384,v634.down⟩,⟨432,v635.down⟩] rfl
theorem v505 : Good u505 :=
  joinKeys u505 [576] h505.down
    [⟨576,v633.down⟩] rfl
theorem v503 : Good u503 :=
  joinKeys u503 [384,576,624] h503.down
    [⟨384,v630⟩,⟨576,v631.down⟩,⟨624,v632.down⟩] rfl
theorem v502 : Good u502 :=
  joinKeys u502 [384,576,624,672,720,816,864] h502.down
    [⟨384,v623⟩,⟨576,v624⟩,⟨624,v625.down⟩,⟨672,v626.down⟩,⟨720,v627.down⟩,⟨816,v628.down⟩,⟨864,v629.down⟩] rfl
theorem v498 : Good u498 :=
  joinKeys u498 [912] h498.down
    [⟨912,v622.down⟩] rfl
theorem v497 : Good u497 :=
  joinKeys u497 [624] h497.down
    [⟨624,v621.down⟩] rfl
theorem v496 : Good u496 :=
  joinKeys u496 [1104,1200,1344,1536] h496.down
    [⟨1104,v617.down⟩,⟨1200,v618.down⟩,⟨1344,v619.down⟩,⟨1536,v620.down⟩] rfl
theorem v493 : Good u493 :=
  joinKeys u493 [576] h493.down
    [⟨576,v616.down⟩] rfl
theorem v492 : Good u492 :=
  joinKeys u492 [816,864] h492.down
    [⟨816,v614.down⟩,⟨864,v615.down⟩] rfl
theorem v491 : Good u491 :=
  joinKeys u491 [864,912,1008,1536] h491.down
    [⟨864,v610.down⟩,⟨912,v611.down⟩,⟨1008,v612.down⟩,⟨1536,v613.down⟩] rfl
theorem v490 : Good u490 :=
  joinKeys u490 [1968,2064,2112,2208,2352,2496,2592,2688,2736,2784,2976,3024,3072,3168,3264,3312,3456,3504] h490.down
    [⟨1968,v592.down⟩,⟨2064,v593.down⟩,⟨2112,v594.down⟩,⟨2208,v595.down⟩,⟨2352,v596.down⟩,⟨2496,v597.down⟩,⟨2592,v598.down⟩,⟨2688,v599.down⟩,⟨2736,v600.down⟩,⟨2784,v601.down⟩,⟨2976,v602.down⟩,⟨3024,v603.down⟩,⟨3072,v604.down⟩,⟨3168,v605.down⟩,⟨3264,v606.down⟩,⟨3312,v607.down⟩,⟨3456,v608.down⟩,⟨3504,v609.down⟩] rfl
theorem v477 : Good u477 :=
  joinKeys u477 [528,576] h477.down
    [⟨528,v590.down⟩,⟨576,v591.down⟩] rfl
theorem v475 : Good u475 :=
  joinKeys u475 [480,528,576,624,672] h475.down
    [⟨480,v585.down⟩,⟨528,v586⟩,⟨576,v587.down⟩,⟨624,v588.down⟩,⟨672,v589.down⟩] rfl
theorem v467 : Good u467 :=
  joinKeys u467 [816] h467.down
    [⟨816,v584.down⟩] rfl
theorem v466 : Good u466 :=
  joinKeys u466 [672,768,816,864] h466.down
    [⟨672,v580.down⟩,⟨768,v581.down⟩,⟨816,v582.down⟩,⟨864,v583.down⟩] rfl
theorem v463 : Good u463 :=
  joinKeys u463 [480] h463.down
    [⟨480,v579.down⟩] rfl
theorem v456 : Good u456 :=
  joinKeys u456 [624] h456.down
    [⟨624,v578.down⟩] rfl
theorem v453 : Good u453 :=
  joinKeys u453 [576,624] h453.down
    [⟨576,v576.down⟩,⟨624,v577.down⟩] rfl
theorem v451 : Good u451 :=
  joinKeys u451 [528,576,624,672] h451.down
    [⟨528,v572⟩,⟨576,v573.down⟩,⟨624,v574.down⟩,⟨672,v575.down⟩] rfl
theorem v445 : Good u445 :=
  joinKeys u445 [576] h445.down
    [⟨576,v571.down⟩] rfl
theorem v442 : Good u442 :=
  joinKeys u442 [720] h442.down
    [⟨720,v570.down⟩] rfl
theorem v441 : Good u441 :=
  joinKeys u441 [672,720,768] h441.down
    [⟨672,v567.down⟩,⟨720,v568.down⟩,⟨768,v569.down⟩] rfl
theorem v439 : Good u439 :=
  joinKeys u439 [624,672,720,768,816,864] h439.down
    [⟨624,v561⟩,⟨672,v562⟩,⟨720,v563.down⟩,⟨768,v564.down⟩,⟨816,v565.down⟩,⟨864,v566.down⟩] rfl
theorem v437 : Good u437 :=
  joinKeys u437 [576,624,672,720,768,816,864,912] h437.down
    [⟨576,v553⟩,⟨624,v554⟩,⟨672,v555⟩,⟨720,v556⟩,⟨768,v557.down⟩,⟨816,v558.down⟩,⟨864,v559.down⟩,⟨912,v560.down⟩] rfl
theorem v435 : Good u435 :=
  joinKeys u435 [528,576,624,672,720,768,816,864,912] h435.down
    [⟨528,v544⟩,⟨576,v545⟩,⟨624,v546⟩,⟨672,v547⟩,⟨720,v548⟩,⟨768,v549.down⟩,⟨816,v550.down⟩,⟨864,v551.down⟩,⟨912,v552.down⟩] rfl
theorem v433 : Good u433 :=
  joinKeys u433 [576] h433.down
    [⟨576,v543.down⟩] rfl
theorem v432 : Good u432 :=
  joinKeys u432 [528,576,624,672,768,816,864,912,960,1008,1056,1104,1200] h432.down
    [⟨528,v530.down⟩,⟨576,v531⟩,⟨624,v532⟩,⟨672,v533⟩,⟨768,v534⟩,⟨816,v535⟩,⟨864,v536⟩,⟨912,v537⟩,⟨960,v538⟩,⟨1008,v539.down⟩,⟨1056,v540.down⟩,⟨1104,v541.down⟩,⟨1200,v542.down⟩] rfl
theorem v422 : Good u422 :=
  joinKeys u422 [384] h422.down
    [⟨384,v529.down⟩] rfl
theorem v421 : Good u421 :=
  joinKeys u421 [528] h421.down
    [⟨528,v528.down⟩] rfl
theorem v419 : Good u419 :=
  joinKeys u419 [528,576] h419.down
    [⟨528,v526.down⟩,⟨576,v527.down⟩] rfl
theorem v417 : Good u417 :=
  joinKeys u417 [384,528] h417.down
    [⟨384,v524.down⟩,⟨528,v525.down⟩] rfl
theorem v396 : Good u396 :=
  joinKeys u396 [384,528] h396.down
    [⟨384,v522.down⟩,⟨528,v523.down⟩] rfl
theorem v390 : Good u390 :=
  joinKeys u390 [768,864,912] h390.down
    [⟨768,v519⟩,⟨864,v520.down⟩,⟨912,v521.down⟩] rfl
theorem v382 : Good u382 :=
  joinKeys u382 [336] h382.down
    [⟨336,v518.down⟩] rfl
theorem v381 : Good u381 :=
  joinKeys u381 [288,336,384] h381.down
    [⟨288,v515.down⟩,⟨336,v516.down⟩,⟨384,v517.down⟩] rfl
theorem v376 : Good u376 :=
  joinKeys u376 [336,384] h376.down
    [⟨336,v513⟩,⟨384,v514.down⟩] rfl
theorem v371 : Good u371 :=
  joinKeys u371 [288] h371.down
    [⟨288,v512.down⟩] rfl
theorem v368 : Good u368 :=
  joinKeys u368 [336] h368.down
    [⟨336,v511.down⟩] rfl
theorem v366 : Good u366 :=
  joinKeys u366 [288,336] h366.down
    [⟨288,v509.down⟩,⟨336,v510.down⟩] rfl
theorem v364 : Good u364 :=
  joinKeys u364 [336,384] h364.down
    [⟨336,v507⟩,⟨384,v508.down⟩] rfl
theorem v363 : Good u363 :=
  joinKeys u363 [288] h363.down
    [⟨288,v506.down⟩] rfl
theorem v362 : Good u362 :=
  joinKeys u362 [288,336,337,384] h362.down
    [⟨288,v502⟩,⟨336,v503⟩,⟨337,v504.down⟩,⟨384,v505⟩] rfl
theorem v358 : Good u358 :=
  joinKeys u358 [336,384] h358.down
    [⟨336,v500.down⟩,⟨384,v501.down⟩] rfl
theorem v356 : Good u356 :=
  joinKeys u356 [288,336,384,576] h356.down
    [⟨288,v496⟩,⟨336,v497⟩,⟨384,v498⟩,⟨576,v499.down⟩] rfl
theorem v354 : Good u354 :=
  joinKeys u354 [288,336,384,432,576,624] h354.down
    [⟨288,v490⟩,⟨336,v491⟩,⟨384,v492⟩,⟨432,v493⟩,⟨576,v494.down⟩,⟨624,v495.down⟩] rfl
theorem v341 : Good u341 :=
  joinKeys u341 [1056] h341.down
    [⟨1056,v489.down⟩] rfl
theorem v340 : Good u340 :=
  joinKeys u340 [2160,2400,2640,2688,2784,2880] h340.down
    [⟨2160,v483.down⟩,⟨2400,v484.down⟩,⟨2640,v485.down⟩,⟨2688,v486.down⟩,⟨2784,v487.down⟩,⟨2880,v488.down⟩] rfl
theorem v339 : Good u339 :=
  joinKeys u339 [384] h339.down
    [⟨384,v482.down⟩] rfl
theorem v338 : Good u338 :=
  joinKeys u338 [384] h338.down
    [⟨384,v481.down⟩] rfl
theorem v336 : Good u336 :=
  joinKeys u336 [384] h336.down
    [⟨384,v480.down⟩] rfl
theorem v335 : Good u335 :=
  joinKeys u335 [384,385,480,528,576] h335.down
    [⟨384,v475⟩,⟨385,v476.down⟩,⟨480,v477⟩,⟨528,v478.down⟩,⟨576,v479.down⟩] rfl
theorem v332 : Good u332 :=
  joinKeys u332 [432] h332.down
    [⟨432,v474.down⟩] rfl
theorem v329 : Good u329 :=
  joinKeys u329 [480,528] h329.down
    [⟨480,v472.down⟩,⟨528,v473.down⟩] rfl
theorem v327 : Good u327 :=
  joinKeys u327 [384,480,528,576,624,672] h327.down
    [⟨384,v466⟩,⟨480,v467⟩,⟨528,v468.down⟩,⟨576,v469.down⟩,⟨624,v470.down⟩,⟨672,v471.down⟩] rfl
theorem v323 : Good u323 :=
  joinKeys u323 [432,480,528] h323.down
    [⟨432,v463⟩,⟨480,v464.down⟩,⟨528,v465.down⟩] rfl
theorem v321 : Good u321 :=
  joinKeys u321 [480] h321.down
    [⟨480,v462.down⟩] rfl
theorem v319 : Good u319 :=
  joinKeys u319 [384,480,528,576,624,672] h319.down
    [⟨384,v456⟩,⟨480,v457.down⟩,⟨528,v458.down⟩,⟨576,v459.down⟩,⟨624,v460.down⟩,⟨672,v461.down⟩] rfl
theorem v317 : Good u317 :=
  joinKeys u317 [528] h317.down
    [⟨528,v455.down⟩] rfl
theorem v314 : Good u314 :=
  joinKeys u314 [433,480,481,528,576] h314.down
    [⟨433,v450.down⟩,⟨480,v451⟩,⟨481,v452.down⟩,⟨528,v453⟩,⟨576,v454.down⟩] rfl
theorem v313 : Good u313 :=
  joinKeys u313 [384,480,528,576,624] h313.down
    [⟨384,v445⟩,⟨480,v446.down⟩,⟨528,v447.down⟩,⟨576,v448.down⟩,⟨624,v449.down⟩] rfl
theorem v312 : Good u312 :=
  joinKeys u312 [384,385,433,480,481,528,529,576,577,624,672,720,768] h312.down
    [⟨384,v432⟩,⟨385,v433⟩,⟨433,v434.down⟩,⟨480,v435⟩,⟨481,v436.down⟩,⟨528,v437⟩,⟨529,v438.down⟩,⟨576,v439⟩,⟨577,v440.down⟩,⟨624,v441⟩,⟨672,v442⟩,⟨720,v443.down⟩,⟨768,v444.down⟩] rfl
theorem v309 : Good u309 :=
  joinKeys u309 [288] h309.down
    [⟨288,v431.down⟩] rfl
theorem v306 : Good u306 :=
  joinKeys u306 [336,384] h306.down
    [⟨336,v429.down⟩,⟨384,v430.down⟩] rfl
theorem v300 : Good u300 :=
  joinKeys u300 [336,384,528] h300.down
    [⟨336,v426.down⟩,⟨384,v427.down⟩,⟨528,v428.down⟩] rfl
theorem v288 : Good u288 :=
  joinKeys u288 [288,289,336,384] h288.down
    [⟨288,v422⟩,⟨289,v423.down⟩,⟨336,v424.down⟩,⟨384,v425.down⟩] rfl
theorem v280 : Good u280 :=
  joinKeys u280 [384] h280.down
    [⟨384,v421⟩] rfl
theorem v278 : Good u278 :=
  joinKeys u278 [336,337,384,528] h278.down
    [⟨336,v417⟩,⟨337,v418.down⟩,⟨384,v419⟩,⟨528,v420.down⟩] rfl
theorem v274 : Good u274 :=
  joinKeys u274 [336,384,528] h274.down
    [⟨336,v414.down⟩,⟨384,v415.down⟩,⟨528,v416.down⟩] rfl
theorem v272 : Good u272 :=
  joinKeys u272 [432,528] h272.down
    [⟨432,v412.down⟩,⟨528,v413.down⟩] rfl
theorem v271 : Good u271 :=
  joinKeys u271 [384] h271.down
    [⟨384,v411.down⟩] rfl
theorem v270 : Good u270 :=
  joinKeys u270 [384,432,528] h270.down
    [⟨384,v408.down⟩,⟨432,v409.down⟩,⟨528,v410.down⟩] rfl
theorem v269 : Good u269 :=
  joinKeys u269 [528,576,672,768] h269.down
    [⟨528,v404.down⟩,⟨576,v405.down⟩,⟨672,v406.down⟩,⟨768,v407.down⟩] rfl
theorem v267 : Good u267 :=
  joinKeys u267 [432] h267.down
    [⟨432,v403.down⟩] rfl
theorem v266 : Good u266 :=
  joinKeys u266 [720,768,864,912] h266.down
    [⟨720,v399.down⟩,⟨768,v400.down⟩,⟨864,v401.down⟩,⟨912,v402.down⟩] rfl
theorem v263 : Good u263 :=
  joinKeys u263 [336] h263.down
    [⟨336,v398.down⟩] rfl
theorem v258 : Good u258 :=
  joinKeys u258 [336,384] h258.down
    [⟨336,v396⟩,⟨384,v397.down⟩] rfl
theorem v256 : Good u256 :=
  joinKeys u256 [288,336] h256.down
    [⟨288,v394.down⟩,⟨336,v395.down⟩] rfl
theorem v253 : Good u253 :=
  joinKeys u253 [337,384,481,720,768] h253.down
    [⟨337,v389.down⟩,⟨384,v390⟩,⟨481,v391.down⟩,⟨720,v392.down⟩,⟨768,v393.down⟩] rfl
theorem v252 : Good u252 :=
  joinKeys u252 [384,432] h252.down
    [⟨384,v387.down⟩,⟨432,v388.down⟩] rfl
theorem v251 : Good u251 :=
  joinKeys u251 [240] h251.down
    [⟨240,v386.down⟩] rfl
theorem v247 : Good u247 :=
  joinKeys u247 [288] h247.down
    [⟨288,v385.down⟩] rfl
theorem v246 : Good u246 :=
  joinKeys u246 [240] h246.down
    [⟨240,v384.down⟩] rfl
theorem v245 : Good u245 :=
  joinKeys u245 [240,288,336] h245.down
    [⟨240,v381⟩,⟨288,v382⟩,⟨336,v383.down⟩] rfl
theorem v244 : Good u244 :=
  joinKeys u244 [192,240,288] h244.down
    [⟨192,v378.down⟩,⟨240,v379.down⟩,⟨288,v380.down⟩] rfl
theorem v239 : Good u239 :=
  joinKeys u239 [288,336] h239.down
    [⟨288,v376⟩,⟨336,v377.down⟩] rfl
theorem v238 : Good u238 :=
  joinKeys u238 [192,288,336] h238.down
    [⟨192,v373.down⟩,⟨288,v374.down⟩,⟨336,v375.down⟩] rfl
theorem v236 : Good u236 :=
  joinKeys u236 [240,288] h236.down
    [⟨240,v371⟩,⟨288,v372.down⟩] rfl
theorem v233 : Good u233 :=
  joinKeys u233 [240] h233.down
    [⟨240,v370.down⟩] rfl
theorem v232 : Good u232 :=
  joinKeys u232 [192] h232.down
    [⟨192,v369.down⟩] rfl
theorem v230 : Good u230 :=
  joinKeys u230 [288] h230.down
    [⟨288,v368⟩] rfl
theorem v228 : Good u228 :=
  joinKeys u228 [240,288] h228.down
    [⟨240,v366⟩,⟨288,v367.down⟩] rfl
theorem v227 : Good u227 :=
  joinKeys u227 [240,241,288,336] h227.down
    [⟨240,v362⟩,⟨241,v363⟩,⟨288,v364⟩,⟨336,v365.down⟩] rfl
theorem v226 : Good u226 :=
  joinKeys u226 [192] h226.down
    [⟨192,v361.down⟩] rfl
theorem v225 : Good u225 :=
  joinKeys u225 [192,193,240,241,288,336,384] h225.down
    [⟨192,v354⟩,⟨193,v355.down⟩,⟨240,v356⟩,⟨241,v357.down⟩,⟨288,v358⟩,⟨336,v359.down⟩,⟨384,v360.down⟩] rfl
theorem v218 : Good u218 :=
  joinKeys u218 [289,528] h218.down
    [⟨289,v352.down⟩,⟨528,v353.down⟩] rfl
theorem v217 : Good u217 :=
  joinKeys u217 [432] h217.down
    [⟨432,v351.down⟩] rfl
theorem v214 : Good u214 :=
  joinKeys u214 [912,1056,1344] h214.down
    [⟨912,v348.down⟩,⟨1056,v349.down⟩,⟨1344,v350.down⟩] rfl
theorem v210 : Good u210 :=
  joinKeys u210 [720,768,864] h210.down
    [⟨720,v345.down⟩,⟨768,v346.down⟩,⟨864,v347.down⟩] rfl
theorem v208 : Good u208 :=
  joinKeys u208 [528,720,768,1056,1152] h208.down
    [⟨528,v340⟩,⟨720,v341⟩,⟨768,v342.down⟩,⟨1056,v343.down⟩,⟨1152,v344.down⟩] rfl
theorem v205 : Good u205 :=
  joinKeys u205 [288] h205.down
    [⟨288,v339⟩] rfl
theorem v202 : Good u202 :=
  joinKeys u202 [288] h202.down
    [⟨288,v338⟩] rfl
theorem v201 : Good u201 :=
  joinKeys u201 [288,289,384] h201.down
    [⟨288,v335⟩,⟨289,v336⟩,⟨384,v337.down⟩] rfl
theorem v199 : Good u199 :=
  joinKeys u199 [288] h199.down
    [⟨288,v334.down⟩] rfl
theorem v197 : Good u197 :=
  joinKeys u197 [384,432] h197.down
    [⟨384,v332⟩,⟨432,v333.down⟩] rfl
theorem v196 : Good u196 :=
  joinKeys u196 [288] h196.down
    [⟨288,v331.down⟩] rfl
theorem v195 : Good u195 :=
  joinKeys u195 [288,289,384,480] h195.down
    [⟨288,v327⟩,⟨289,v328.down⟩,⟨384,v329⟩,⟨480,v330.down⟩] rfl
theorem v193 : Good u193 :=
  joinKeys u193 [384] h193.down
    [⟨384,v326.down⟩] rfl
theorem v192 : Good u192 :=
  joinKeys u192 [384,385,432] h192.down
    [⟨384,v323⟩,⟨385,v324.down⟩,⟨432,v325.down⟩] rfl
theorem v190 : Good u190 :=
  joinKeys u190 [288,289,384,480] h190.down
    [⟨288,v319⟩,⟨289,v320.down⟩,⟨384,v321⟩,⟨480,v322.down⟩] rfl
theorem v189 : Good u189 :=
  joinKeys u189 [288,289,384,385,433,480,528] h189.down
    [⟨288,v312⟩,⟨289,v313⟩,⟨384,v314⟩,⟨385,v315.down⟩,⟨433,v316.down⟩,⟨480,v317⟩,⟨528,v318.down⟩] rfl
theorem v186 : Good u186 :=
  joinKeys u186 [240] h186.down
    [⟨240,v311.down⟩] rfl
theorem v181 : Good u181 :=
  joinKeys u181 [240,288] h181.down
    [⟨240,v309⟩,⟨288,v310.down⟩] rfl
theorem v180 : Good u180 :=
  joinKeys u180 [336] h180.down
    [⟨336,v308.down⟩] rfl
theorem v178 : Good u178 :=
  joinKeys u178 [288,336] h178.down
    [⟨288,v306⟩,⟨336,v307.down⟩] rfl
theorem v170 : Good u170 :=
  joinKeys u170 [288] h170.down
    [⟨288,v305.down⟩] rfl
theorem v165 : Good u165 :=
  joinKeys u165 [336] h165.down
    [⟨336,v304.down⟩] rfl
theorem v162 : Good u162 :=
  joinKeys u162 [288,289,336,384] h162.down
    [⟨288,v300⟩,⟨289,v301.down⟩,⟨336,v302.down⟩,⟨384,v303.down⟩] rfl
theorem v161 : Good u161 :=
  joinKeys u161 [240,336] h161.down
    [⟨240,v298.down⟩,⟨336,v299.down⟩] rfl
theorem v160 : Good u160 :=
  joinKeys u160 [240,336,384,432] h160.down
    [⟨240,v294.down⟩,⟨336,v295.down⟩,⟨384,v296.down⟩,⟨432,v297.down⟩] rfl
theorem v156 : Good u156 :=
  joinKeys u156 [288,336] h156.down
    [⟨288,v292.down⟩,⟨336,v293.down⟩] rfl
theorem v152 : Good u152 :=
  joinKeys u152 [193,240,288,289,336] h152.down
    [⟨193,v287.down⟩,⟨240,v288⟩,⟨288,v289.down⟩,⟨289,v290.down⟩,⟨336,v291.down⟩] rfl
theorem v147 : Good u147 :=
  joinKeys u147 [288,336] h147.down
    [⟨288,v285.down⟩,⟨336,v286.down⟩] rfl
theorem v138 : Good u138 :=
  joinKeys u138 [336,384] h138.down
    [⟨336,v283.down⟩,⟨384,v284.down⟩] rfl
theorem v136 : Good u136 :=
  joinKeys u136 [288] h136.down
    [⟨288,v282.down⟩] rfl
theorem v135 : Good u135 :=
  joinKeys u135 [288,289,336,384] h135.down
    [⟨288,v278⟩,⟨289,v279.down⟩,⟨336,v280⟩,⟨384,v281.down⟩] rfl
theorem v134 : Good u134 :=
  joinKeys u134 [240,288,336,384] h134.down
    [⟨240,v274⟩,⟨288,v275.down⟩,⟨336,v276.down⟩,⟨384,v277.down⟩] rfl
theorem v133 : Good u133 :=
  joinKeys u133 [240,288,336,384,432] h133.down
    [⟨240,v269⟩,⟨288,v270⟩,⟨336,v271⟩,⟨384,v272⟩,⟨432,v273.down⟩] rfl
theorem v131 : Good u131 :=
  joinKeys u131 [193,240,384,432] h131.down
    [⟨193,v265.down⟩,⟨240,v266⟩,⟨384,v267⟩,⟨432,v268.down⟩] rfl
theorem v127 : Good u127 :=
  joinKeys u127 [288,336] h127.down
    [⟨288,v263⟩,⟨336,v264.down⟩] rfl
theorem v125 : Good u125 :=
  joinKeys u125 [240] h125.down
    [⟨240,v262.down⟩] rfl
theorem v124 : Good u124 :=
  joinKeys u124 [336] h124.down
    [⟨336,v261.down⟩] rfl
theorem v121 : Good u121 :=
  joinKeys u121 [288] h121.down
    [⟨288,v260.down⟩] rfl
theorem v120 : Good u120 :=
  joinKeys u120 [288,336] h120.down
    [⟨288,v258⟩,⟨336,v259.down⟩] rfl
theorem v119 : Good u119 :=
  joinKeys u119 [240,288] h119.down
    [⟨240,v256⟩,⟨288,v257.down⟩] rfl
theorem v116 : Good u116 :=
  joinKeys u116 [193,240,337,384] h116.down
    [⟨193,v252⟩,⟨240,v253⟩,⟨337,v254.down⟩,⟨384,v255.down⟩] rfl
theorem v110 : Good u110 :=
  joinKeys u110 [145,192] h110.down
    [⟨145,v250.down⟩,⟨192,v251⟩] rfl
theorem v108 : Good u108 :=
  joinKeys u108 [192] h108.down
    [⟨192,v249.down⟩] rfl
theorem v106 : Good u106 :=
  joinKeys u106 [145,192,193,240,241] h106.down
    [⟨145,v244⟩,⟨192,v245⟩,⟨193,v246⟩,⟨240,v247⟩,⟨241,v248.down⟩] rfl
theorem v105 : Good u105 :=
  joinKeys u105 [192] h105.down
    [⟨192,v243.down⟩] rfl
theorem v104 : Good u104 :=
  joinKeys u104 [192] h104.down
    [⟨192,v242.down⟩] rfl
theorem v103 : Good u103 :=
  joinKeys u103 [145,192,193,288] h103.down
    [⟨145,v238⟩,⟨192,v239⟩,⟨193,v240.down⟩,⟨288,v241.down⟩] rfl
theorem v100 : Good u100 :=
  joinKeys u100 [192,193] h100.down
    [⟨192,v236⟩,⟨193,v237.down⟩] rfl
theorem v99 : Good u99 :=
  joinKeys u99 [192] h99.down
    [⟨192,v235.down⟩] rfl
theorem v98 : Good u98 :=
  joinKeys u98 [145,192,193] h98.down
    [⟨145,v232⟩,⟨192,v233⟩,⟨193,v234.down⟩] rfl
theorem v97 : Good u97 :=
  joinKeys u97 [145,147,192,193,194,240,241] h97.down
    [⟨145,v225⟩,⟨147,v226⟩,⟨192,v227⟩,⟨193,v228⟩,⟨194,v229.down⟩,⟨240,v230⟩,⟨241,v231.down⟩] rfl
theorem v95 : Good u95 :=
  joinKeys u95 [193,240] h95.down
    [⟨193,v223.down⟩,⟨240,v224.down⟩] rfl
theorem v93 : Good u93 :=
  joinKeys u93 [432,528,720] h93.down
    [⟨432,v220.down⟩,⟨528,v221.down⟩,⟨720,v222.down⟩] rfl
theorem v90 : Good u90 :=
  joinKeys u90 [193,240,289] h90.down
    [⟨193,v217⟩,⟨240,v218⟩,⟨289,v219.down⟩] rfl
theorem v89 : Good u89 :=
  joinKeys u89 [144,193,432] h89.down
    [⟨144,v214⟩,⟨193,v215.down⟩,⟨432,v216.down⟩] rfl
theorem v88 : Good u88 :=
  joinKeys u88 [337,432,481,528,625,720,768] h88.down
    [⟨337,v207.down⟩,⟨432,v208⟩,⟨481,v209.down⟩,⟨528,v210⟩,⟨625,v211.down⟩,⟨720,v212.down⟩,⟨768,v213.down⟩] rfl
theorem v84 : Good u84 :=
  joinKeys u84 [240,288] h84.down
    [⟨240,v205⟩,⟨288,v206.down⟩] rfl
theorem v83 : Good u83 :=
  joinKeys u83 [240,241,288,289] h83.down
    [⟨240,v201⟩,⟨241,v202⟩,⟨288,v203.down⟩,⟨289,v204.down⟩] rfl
theorem v81 : Good u81 :=
  joinKeys u81 [240,241] h81.down
    [⟨240,v199⟩,⟨241,v200.down⟩] rfl
theorem v80 : Good u80 :=
  joinKeys u80 [240,241,288,289] h80.down
    [⟨240,v195⟩,⟨241,v196⟩,⟨288,v197⟩,⟨289,v198.down⟩] rfl
theorem v79 : Good u79 :=
  joinKeys u79 [240,241,242,288,289,290] h79.down
    [⟨240,v189⟩,⟨241,v190⟩,⟨242,v191.down⟩,⟨288,v192⟩,⟨289,v193⟩,⟨290,v194.down⟩] rfl
theorem v77 : Good u77 :=
  joinKeys u77 [96,240] h77.down
    [⟨96,v187.down⟩,⟨240,v188.down⟩] rfl
theorem v74 : Good u74 :=
  joinKeys u74 [144] h74.down
    [⟨144,v186⟩] rfl
theorem v72 : Good u72 :=
  joinKeys u72 [96,145,240,288] h72.down
    [⟨96,v182.down⟩,⟨145,v183.down⟩,⟨240,v184.down⟩,⟨288,v185.down⟩] rfl
theorem v68 : Good u68 :=
  joinKeys u68 [144] h68.down
    [⟨144,v181⟩] rfl
theorem v65 : Good u65 :=
  joinKeys u65 [96,145,193,240,241,288] h65.down
    [⟨96,v175.down⟩,⟨145,v176.down⟩,⟨193,v177.down⟩,⟨240,v178⟩,⟨241,v179.down⟩,⟨288,v180⟩] rfl
theorem v62 : Good u62 :=
  joinKeys u62 [193,240] h62.down
    [⟨193,v173.down⟩,⟨240,v174.down⟩] rfl
theorem v60 : Good u60 :=
  joinKeys u60 [193] h60.down
    [⟨193,v172.down⟩] rfl
theorem v58 : Good u58 :=
  joinKeys u58 [240,288] h58.down
    [⟨240,v170⟩,⟨288,v171.down⟩] rfl
theorem v57 : Good u57 :=
  joinKeys u57 [145,193,288] h57.down
    [⟨145,v167.down⟩,⟨193,v168.down⟩,⟨288,v169.down⟩] rfl
theorem v56 : Good u56 :=
  joinKeys u56 [145,193,240,241,242,288,336] h56.down
    [⟨145,v160⟩,⟨193,v161⟩,⟨240,v162⟩,⟨241,v163.down⟩,⟨242,v164.down⟩,⟨288,v165⟩,⟨336,v166.down⟩] rfl
theorem v55 : Good u55 :=
  joinKeys u55 [432] h55.down
    [⟨432,v159.down⟩] rfl
theorem v54 : Good u54 :=
  joinKeys u54 [193] h54.down
    [⟨193,v158.down⟩] rfl
theorem v52 : Good u52 :=
  joinKeys u52 [144] h52.down
    [⟨144,v157.down⟩] rfl
theorem v51 : Good u51 :=
  joinKeys u51 [144] h51.down
    [⟨144,v156⟩] rfl
theorem v50 : Good u50 :=
  joinKeys u50 [144,145,146,240] h50.down
    [⟨144,v152⟩,⟨145,v153.down⟩,⟨146,v154.down⟩,⟨240,v155.down⟩] rfl
theorem v49 : Good u49 :=
  joinKeys u49 [240,288] h49.down
    [⟨240,v150.down⟩,⟨288,v151.down⟩] rfl
theorem v48 : Good u48 :=
  joinKeys u48 [96,193,240,241,288] h48.down
    [⟨96,v145.down⟩,⟨193,v146.down⟩,⟨240,v147⟩,⟨241,v148.down⟩,⟨288,v149.down⟩] rfl
theorem v47 : Good u47 :=
  joinKeys u47 [145,193,288] h47.down
    [⟨145,v142.down⟩,⟨193,v143.down⟩,⟨288,v144.down⟩] rfl
theorem v46 : Good u46 :=
  joinKeys u46 [96,98,145,193,240,241,242,288,289,290,336] h46.down
    [⟨96,v131⟩,⟨98,v132.down⟩,⟨145,v133⟩,⟨193,v134⟩,⟨240,v135⟩,⟨241,v136⟩,⟨242,v137.down⟩,⟨288,v138⟩,⟨289,v139.down⟩,⟨290,v140.down⟩,⟨336,v141.down⟩] rfl
theorem v40 : Good u40 :=
  joinKeys u40 [96,240] h40.down
    [⟨96,v129.down⟩,⟨240,v130.down⟩] rfl
theorem v39 : Good u39 :=
  joinKeys u39 [96,193,240,288] h39.down
    [⟨96,v125⟩,⟨193,v126.down⟩,⟨240,v127⟩,⟨288,v128.down⟩] rfl
theorem v38 : Good u38 :=
  joinKeys u38 [288] h38.down
    [⟨288,v124⟩] rfl
theorem v37 : Good u37 :=
  joinKeys u37 [96,98,99,193,240,241,242,288] h37.down
    [⟨96,v116⟩,⟨98,v117.down⟩,⟨99,v118.down⟩,⟨193,v119⟩,⟨240,v120⟩,⟨241,v121⟩,⟨242,v122.down⟩,⟨288,v123.down⟩] rfl
theorem v35 : Good u35 :=
  joinKeys u35 [193,289,432] h35.down
    [⟨193,v113.down⟩,⟨289,v114.down⟩,⟨432,v115.down⟩] rfl
theorem v31 : Good u31 :=
  joinKeys u31 [144] h31.down
    [⟨144,v112.down⟩] rfl
theorem v28 : Good u28 :=
  joinKeys u28 [96,145] h28.down
    [⟨96,v110⟩,⟨145,v111.down⟩] rfl
theorem v27 : Good u27 :=
  joinKeys u27 [96,98,145,192] h27.down
    [⟨96,v106⟩,⟨98,v107.down⟩,⟨145,v108⟩,⟨192,v109.down⟩] rfl
theorem v26 : Good u26 :=
  joinKeys u26 [96,98,145] h26.down
    [⟨96,v103⟩,⟨98,v104⟩,⟨145,v105⟩] rfl
theorem v25 : Good u25 :=
  joinKeys u25 [96,98,99,145,147,192] h25.down
    [⟨96,v97⟩,⟨98,v98⟩,⟨99,v99⟩,⟨145,v100⟩,⟨147,v101.down⟩,⟨192,v102.down⟩] rfl
theorem v24 : Good u24 :=
  joinKeys u24 [144] h24.down
    [⟨144,v96.down⟩] rfl
theorem v23 : Good u23 :=
  joinKeys u23 [48,97,144] h23.down
    [⟨48,v93⟩,⟨97,v94.down⟩,⟨144,v95⟩] rfl
theorem v22 : Good u22 :=
  joinKeys u22 [48,97,144,193,240] h22.down
    [⟨48,v88⟩,⟨97,v89⟩,⟨144,v90⟩,⟨193,v91.down⟩,⟨240,v92.down⟩] rfl
theorem v21 : Good u21 :=
  joinKeys u21 [144,145,146,147,192,193,194,240,241] h21.down
    [⟨144,v79⟩,⟨145,v80⟩,⟨146,v81⟩,⟨147,v82.down⟩,⟨192,v83⟩,⟨193,v84⟩,⟨194,v85.down⟩,⟨240,v86.down⟩,⟨241,v87.down⟩] rfl
theorem v8 : Good u8 :=
  joinKeys u8 [48] h8.down
    [⟨48,v78.down⟩] rfl
theorem v7 : Good u7 :=
  joinKeys u7 [48] h7.down
    [⟨48,v77⟩] rfl
theorem v6 : Good u6 :=
  joinKeys u6 [48,49,96,97,144] h6.down
    [⟨48,v72⟩,⟨49,v73.down⟩,⟨96,v74⟩,⟨97,v75.down⟩,⟨144,v76.down⟩] rfl
theorem v5 : Good u5 :=
  joinKeys u5 [48,49,50,96,97,98,144] h5.down
    [⟨48,v65⟩,⟨49,v66.down⟩,⟨50,v67.down⟩,⟨96,v68⟩,⟨97,v69.down⟩,⟨98,v70.down⟩,⟨144,v71.down⟩] rfl
theorem v4 : Good u4 :=
  joinKeys u4 [1,48,50,96] h4.down
    [⟨1,v61.down⟩,⟨48,v62⟩,⟨50,v63.down⟩,⟨96,v64.down⟩] rfl
theorem v3 : Good u3 :=
  joinKeys u3 [1,48,49,50,51,144] h3.down
    [⟨1,v55⟩,⟨48,v56⟩,⟨49,v57⟩,⟨50,v58⟩,⟨51,v59.down⟩,⟨144,v60⟩] rfl
theorem v2 : Good u2 :=
  joinKeys u2 [48,49,50,51,96,97,98,99,144] h2.down
    [⟨48,v46⟩,⟨49,v47⟩,⟨50,v48⟩,⟨51,v49⟩,⟨96,v50⟩,⟨97,v51⟩,⟨98,v52⟩,⟨99,v53.down⟩,⟨144,v54⟩] rfl
theorem v1 : Good u1 :=
  joinKeys u1 [1,3,48,49,50,51,52,53,96,97,98] h1.down
    [⟨1,v35⟩,⟨3,v36.down⟩,⟨48,v37⟩,⟨49,v38⟩,⟨50,v39⟩,⟨51,v40⟩,⟨52,v41.down⟩,⟨53,v42.down⟩,⟨96,v43.down⟩,⟨97,v44.down⟩,⟨98,v45.down⟩] rfl
theorem v0 : Good u0 :=
  joinKeys u0 [0,1,3,5,48,49,50,51,52,53,96,97,98,99] h0.down
    [⟨0,v21⟩,⟨1,v22⟩,⟨3,v23⟩,⟨5,v24⟩,⟨48,v25⟩,⟨49,v26⟩,⟨50,v27⟩,⟨51,v28⟩,⟨52,v29.down⟩,⟨53,v30.down⟩,⟨96,v31⟩,⟨97,v32.down⟩,⟨98,v33.down⟩,⟨99,v34.down⟩] rfl

theorem row1 : root 20000 1 OMA.WeirdEleven.Replay.wide = true := result 1 v0
theorem row2 : root 20000 2 OMA.WeirdEleven.Replay.wide = true := result 2 v1
theorem row3 : root 20000 3 OMA.WeirdEleven.Replay.wide = true := result 3 v2
theorem row4 : root 20000 4 OMA.WeirdEleven.Replay.wide = true := result 4 v3
theorem row5 : root 20000 5 OMA.WeirdEleven.Replay.wide = true := result 5 v4
theorem row6 : root 20000 6 OMA.WeirdEleven.Replay.wide = true := result 6 v5
theorem row7 : root 20000 7 OMA.WeirdEleven.Replay.wide = true := result 7 v6
theorem row8 : root 20000 8 OMA.WeirdEleven.Replay.wide = true := result 8 v7
theorem row9 : root 20000 9 OMA.WeirdEleven.Replay.wide = true := result 9 v8
theorem row10 : root 20000 10 OMA.WeirdEleven.Replay.wide = true := result 10 v9.down
theorem row11 : root 20000 11 OMA.WeirdEleven.Replay.wide = true := result 11 v10.down
theorem row12 : root 20000 12 OMA.WeirdEleven.Replay.wide = true := result 12 v11.down
theorem row13 : root 20000 13 OMA.WeirdEleven.Replay.wide = true := result 13 v12.down
theorem row14 : root 20000 14 OMA.WeirdEleven.Replay.wide = true := result 14 v13.down
theorem row15 : root 20000 15 OMA.WeirdEleven.Replay.wide = true := result 15 v14.down
theorem row16 : root 20000 16 OMA.WeirdEleven.Replay.wide = true := result 16 v15.down
theorem row17 : root 20000 17 OMA.WeirdEleven.Replay.wide = true := result 17 v16.down
theorem row18 : root 20000 18 OMA.WeirdEleven.Replay.wide = true := result 18 v17.down
theorem row19 : root 20000 19 OMA.WeirdEleven.Replay.wide = true := result 19 v18.down
theorem row20 : root 20000 20 OMA.WeirdEleven.Replay.wide = true := result 20 v19.down
theorem row21 : root 20000 21 OMA.WeirdEleven.Replay.wide = true := result 21 v20.down

theorem allRows (e : ℕ) (he : 0 < e) (upper : e ≤ 21) :
    root 20000 e OMA.WeirdEleven.Replay.wide = true := by
  interval_cases e
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
end OMA.WeirdTen.CombinedTen
end

section
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1.H1 :=
  OMA.WeirdTen.CombinedTen.from_narrow_rows OMA.WeirdTen.CombinedTen.allRows
end
