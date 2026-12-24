import OMAReductions.R_Erdos470_erdos_470_parts_ii_R1_H2_R2
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.Prime.Factorial

/-!
# A dyadic correlation criterion for symmetric Goldbach offsets

Write j=k+3 and restrict offsets to 6i+3 for i<2^k. Both numbers
avoid 2 and 3. The first input asks for mass on each side separately.
The second concerns the signed products of the differences of the masses
of neighboring dyadic blocks. Summing the Haar identity over scales
recovers the paired von Mangoldt mass. A pointwise log bound converts
this mass to the cardinality of the prime-power support. At most one
offset in the full parent interval can lie outside the class 3 mod 6.
At j=14 the kernel counts exactly 48 offsets, all with prime endpoints.

The symmetric prime-power target is due to @yiklin21.
-/

-- Credit: @animeinc
namespace OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R2_H1_R1

open Finset ArithmeticFunction

/-- Simultaneously sufficient one-sided masses at unbounded exponents. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ k ≥ B,
    let N : ℕ := 2^k
    let C : ℕ := 2^(2*(k+3)+4)-2
    2*(N:ℝ) ≤ ∑ i ∈ range N, vonMangoldt (C-(6*i+3)) ∧
    2*(N:ℝ) ≤ ∑ i ∈ range N, vonMangoldt (C+(6*i+3))

/-- On all sufficiently late scales, the aggregate signed Haar correction
is at least minus three times the length of the index interval. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let C : ℕ := 2^(2*(k+3)+4)-2
    let block (f : ℕ → ℝ) (l r : ℕ) :=
      ∑ i ∈ range (2^l), f (r*2^l+i)
    let A := block (fun i => vonMangoldt (C-(6*i+3)))
    let B := block (fun i => vonMangoldt (C+(6*i+3)))
    (-3:ℝ)*(2:ℝ)^k ≤ ∑ l ∈ range k, (∑ r ∈ range (2^(k-(l+1))),
      (A l (2*r)-A l (2*r+1))*(B l (2*r)-B l (2*r+1))) / 2^(l+1)

lemma pair_split (a b c d : ℝ) :
    2*(a*c+b*d) = (a+b)*(c+d)+(a-b)*(c-d) := by ring

lemma sum_children (m : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (2*m), f i = ∑ r ∈ range m, (f (2*r)+f (2*r+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun r => f (2*r)+f (2*r+1))]
    ring

lemma block_split (f : ℕ → ℝ) (l r : ℕ) :
    (∑ i ∈ range (2^(l+1)), f (r*2^(l+1)+i)) =
    (∑ i ∈ range (2^l), f ((2*r)*2^l+i)) +
    (∑ i ∈ range (2^l), f ((2*r+1)*2^l+i)) := by
  rw [show 2^(l+1) = 2^l+2^l by ring, sum_range_add]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> congr 1 <;> ring

lemma haar_identity (k : ℕ) (A B : ℕ → ℕ → ℝ)
    (ha : ∀ l r, A (l+1) r = A l (2*r)+A l (2*r+1))
    (hb : ∀ l r, B (l+1) r = B l (2*r)+B l (2*r+1)) :
    (∑ r ∈ range (2^k), A 0 r * B 0 r) =
    A k 0 * B k 0 / 2^k +
    ∑ l ∈ range k, (∑ r ∈ range (2^(k-(l+1))),
      (A l (2*r)-A l (2*r+1)) * (B l (2*r)-B l (2*r+1))) / 2^(l+1) := by
  let energy (l : ℕ) := (∑ r ∈ range (2^(k-l)), A l r * B l r) / (2:ℝ)^l
  let detail (l : ℕ) := (∑ r ∈ range (2^(k-(l+1))),
    (A l (2*r)-A l (2*r+1)) * (B l (2*r)-B l (2*r+1))) / (2:ℝ)^(l+1)
  have step (l : ℕ) (hl : l < k) : energy l = energy (l+1) + detail l := by
    let m := 2^(k-(l+1))
    have count : 2^(k-l) = 2*m := by
      dsimp [m]
      rw [show k-l = k-(l+1)+1 by omega, pow_succ, mul_comm]
    have sums : 2 * (∑ i ∈ range (2*m), A l i * B l i) =
        (∑ r ∈ range m, A (l+1) r * B (l+1) r) +
        ∑ r ∈ range m, (A l (2*r)-A l (2*r+1))*(B l (2*r)-B l (2*r+1)) := by
      rw [sum_children, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro r _
      rw [ha, hb]
      exact pair_split _ _ _ _
    dsimp only [energy, detail]
    rw [count, ← add_div, pow_succ]
    change _ = ((_ : ℝ) + _) / _
    rw [← sums]
    field_simp
  have chain (l : ℕ) (hl : l ≤ k) : energy 0 = energy l + ∑ i ∈ range l, detail i := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [ih (by omega), step l (by omega), sum_range_succ]
      ring
  simpa [energy, detail] using chain k (le_refl _)

lemma cubic_threshold (k : ℕ) (hk : 17 ≤ k) : (2*k+11)^3 < 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    have grow : (2*(k+1)+11)^3 ≤ 2*(2*k+11)^3 := by
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hk
      nlinarith only [Nat.zero_le v, Nat.zero_le (v^2), Nat.zero_le (v^3)]
    omega

lemma lambda_cap {n e : ℕ} (hn : n ≤ 2^e) : vonMangoldt n ≤ (e:ℝ) := by
  by_cases hz : n = 0
  · simp [hz]
  have pos : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hz
  have cap : (n:ℝ) ≤ (2:ℝ)^e := by exact_mod_cast hn
  calc
    _ ≤ Real.log n := vonMangoldt_le_log
    _ ≤ Real.log ((2:ℝ)^e) := Real.log_le_log pos cap
    _ ≤ e := by
      rw [Real.log_pow]
      nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
        (Nat.cast_nonneg (α:=ℝ) e)]

lemma weight_to_count (k : ℕ) (hk : 17 ≤ k) :
    let N : ℕ := 2^k
    let C := 2^(2*(k+3)+4)-2
    let T (i : ℕ) := 6*i+3
    (N : ℝ) ≤ ∑ i ∈ range N, vonMangoldt (C-T i) * vonMangoldt (C+T i) →
    2*(k+3)+5 < ((Icc 3 (2^(k+3))).filter fun t =>
      IsPrimePow (C-t) ∧ IsPrimePow (C+t)).card := by
  classical
  intro N C T mass
  let E := 2*k+11
  let good := (Icc 3 (2^(k+3))).filter fun t => IsPrimePow (C-t) ∧ IsPrimePow (C+t)
  let hits := (range N).filter fun i => IsPrimePow (C-T i) ∧ IsPrimePow (C+T i)
  let w (i : ℕ) := vonMangoldt (C-T i) * vonMangoldt (C+T i)
  have width : 2^(k+3) = 8*N := by dsimp [N]; rw [pow_add]; ring
  have bound (i : ℕ) (hi : i < N) : C+T i ≤ 2^E := by
    have h8 : 8*N ≤ 2^(2*k+10) := by rw [← width]; exact Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [C,T,E]
    rw [show 2*(k+3)+4 = 2*k+10 by omega, show 2*k+11 = (2*k+10)+1 by omega, pow_succ 2 (2*k+10)]
    omega
  have support : (∑ i ∈ hits, w i) = ∑ i ∈ range N, w i := by
    apply sum_subset (filter_subset _ _)
    intro i hi hnot
    by_contra nonzero
    exact hnot (mem_filter.mpr ⟨hi, vonMangoldt_ne_zero_iff.mp (left_ne_zero_of_mul nonzero),
      vonMangoldt_ne_zero_iff.mp (right_ne_zero_of_mul nonzero)⟩)
  have hcount : hits.card ≤ good.card := by
    apply card_le_card_of_injOn T
    · intro i hi
      obtain ⟨hm, hp⟩ := mem_filter.mp hi
      have hj := mem_range.mp hm
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp [T]; omega, by dsimp [T]; omega⟩, hp⟩
    · intro i _ j _ eq
      dsimp [T] at eq
      omega
  have weights : (∑ i ∈ hits, w i) ≤ (hits.card:ℝ)*(E:ℝ)^2 := by
    calc
      _ ≤ ∑ _i ∈ hits, (E:ℝ)^2 := by
        apply sum_le_sum
        intro i hi
        have h := bound i (mem_range.mp (mem_filter.mp hi).1)
        simpa only [w, pow_two] using mul_le_mul (lambda_cap (n:=C-T i) (by omega))
          (lambda_cap h) (vonMangoldt_nonneg (n:=C+T i)) (Nat.cast_nonneg E)
      _ = _ := by simp
  change (N:ℝ) ≤ ∑ i ∈ range N, w i at mass
  rw [← support] at mass
  have counting : N ≤ hits.card * E^2 := by exact_mod_cast mass.trans weights
  have growth : E^3 < N := cubic_threshold k hk
  change 2*(k+3)+5 < good.card
  by_contra! small
  have few : hits.card ≤ E := by dsimp [E]; omega
  have := Nat.mul_le_mul_right (E^2) few
  rw [show E*E^2=E^3 by ring] at this
  omega

lemma identified_power {p n : ℕ} (prime : p.Prime) (divides : p ∣ n)
    (power : IsPrimePow n) : ∃ e : ℕ, n = p^e := by
  obtain ⟨q,e,hq,_,rfl⟩ := (isPrimePow_nat_iff n).mp power
  obtain rfl := (Nat.prime_dvd_prime_iff_eq prime hq).mp (prime.dvd_of_dvd_pow divides)
  exact ⟨e,rfl⟩

lemma odd_offset {C h d t : ℕ} (evenC : C%2=0)
    (low : 2^d < C-h) (high : C < 2^(d+1))
    (ht : t ≤ h) (power : IsPrimePow (C-t)) : t%2=1 := by
  by_contra! no
  have div : 2 ∣ C-t := by omega
  obtain ⟨e, he⟩ := identified_power Nat.prime_two div power
  have l : 2^d < 2^e := by omega
  have u : 2^e < 2^(d+1) := by omega
  rw [Nat.pow_lt_pow_iff_right (by decide : 1<2)] at l u
  omega

lemma three_power_unique {L U a b : ℕ} (short : U < 3*L)
    (la : L ≤ 3^a) (lb : L ≤ 3^b) (ua : 3^a ≤ U) (ub : 3^b ≤ U) : a=b := by
  have sep (i j : ℕ) (lt : i<j) : 3*3^i ≤ 3^j := by
    rw [mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) lt
  rcases lt_trichotomy a b with ab | ab | ab
  · have := sep a b ab
    omega
  · exact ab
  · have := sep b a ab
    omega

lemma wheel_loss (j : ℕ) :
    let h : ℕ := 2^j
    let C : ℕ := 2^(2*j+4)-2
    ((Icc 3 h).filter fun t => IsPrimePow (C-t) ∧ IsPrimePow (C+t) ∧ t%6≠3).card ≤ 1 := by
  intro h C
  let u : ℕ := 2^(2*j+3)
  have base : 2^(2*j+4) = 2*u := by dsimp [u]; rw [pow_succ 2 (2*j+3),mul_comm]
  have hc : C+2=2*u := by dsimp [C]; have := Nat.one_le_pow (2*j+3) 2 (by decide); omega
  have wide : 8*h ≤ u := by
    change 8*2^j ≤ 2^(2*j+3)
    rw [pow_add]
    have hh := Nat.pow_le_pow_right (n:=2) (by decide) (show j ≤ 2*j by omega)
    omega
  have hpos : 0 < h := Nat.two_pow_pos _
  have mod4 : 2^(2*j+4)%3 = 1 := by
    rw [show 2*j+4=2*(j+2) by omega,pow_mul,Nat.pow_mod]
    simp
  have evenC : C%2=0 := by omega
  have res : C%3=2 := by dsimp [C]; omega
  have classify (t : ℕ) (tlo : 3 ≤ t) (thi : t ≤ h)
      (minus : IsPrimePow (C-t)) (plus : IsPrimePow (C+t)) (outside : t%6≠3) :
      ∃ e : ℕ, C-h ≤ 3^e ∧ 3^e ≤ C+h ∧ (C-t=3^e ∨ C+t=3^e) := by
    have odd := odd_offset (d:=2*j+3) evenC (show u<C-h by omega)
      (show C<2^(2*j+3+1) by omega) thi minus
    have divs : 3 ∣ C-t ∨ 3 ∣ C+t := by omega
    rcases divs with hm | hp
    · obtain ⟨e,he⟩ := identified_power Nat.prime_three hm minus
      exact ⟨e, by omega, by omega, Or.inl he⟩
    · obtain ⟨e,he⟩ := identified_power Nat.prime_three hp plus
      exact ⟨e, by omega, by omega, Or.inr he⟩
  apply card_le_one.mpr
  intro s hs t ht
  obtain ⟨si,sm,sp,se⟩ := mem_filter.mp hs
  obtain ⟨ti,tm,tp,te⟩ := mem_filter.mp ht
  obtain ⟨sl,su⟩ := mem_Icc.mp si
  obtain ⟨tl,tu⟩ := mem_Icc.mp ti
  obtain ⟨a,al,au,sa⟩ := classify s sl su sm sp se
  obtain ⟨b,bl,bu,tb⟩ := classify t tl tu tm tp te
  obtain rfl := three_power_unique (show C+h < 3*(C-h) by omega) al bl au bu
  rcases sa with sa | sa <;> rcases tb with tb | tb <;> omega

lemma finite_window_powers (n : ℕ)
    (region : (4294950909 < n ∧ n ≤ 4294967291) ∨
              (4294967296 < n ∧ n ≤ 4294983678)) :
    IsPrimePow n ↔ n.Prime := by
  refine ⟨?_, fun p => p.isPrimePow⟩
  rintro pow
  obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff n).mp pow
  by_cases one : e=1
  · simpa [one] using hp
  have emax : e < 33 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    have := Nat.pow_le_pow_left hp.two_le e
    norm_num
    omega
  have steps : ∀ i : Fin 33, 2 ≤ i.val →
      Nat.nthRoot i.val 4294950909 = Nat.nthRoot i.val 4294967291 ∧
      Nat.nthRoot i.val 4294967296 = Nat.nthRoot i.val 4294983678 := by
    decide +kernel
  obtain ⟨left,right⟩ := steps ⟨e,emax⟩ (by change 2≤e; omega)
  have impossible {L U : ℕ} (same : Nat.nthRoot e L = Nat.nthRoot e U)
      (low : L < p^e) (high : p^e ≤ U) : False := by
    have le := (Nat.le_nthRoot_iff he.ne').mpr high
    have lt := (Nat.nthRoot_lt_iff he.ne').mpr low
    omega
  rcases region with h|h
  · exact (impossible left h.1 h.2).elim
  · exact (impossible right h.1 h.2).elim

lemma trial_iff {n b : ℕ} (lo : b<n) (large : 2≤n) (upper : n<(b+1)^2) :
    n.Prime ↔ n.Coprime b.factorial := by
  constructor
  · intro hp
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have := (Nat.Prime.dvd_factorial hp).mp h
    omega
  · intro cop
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨large, ?_⟩
    intro d hd hroot hdn
    have small : Nat.sqrt n < b+1 := Nat.sqrt_lt.mpr (by simpa [pow_two] using upper)
    have df := Nat.dvd_factorial (by omega : 0<d) (by omega : d≤b)
    have divides := Nat.dvd_gcd hdn df
    rw [cop.gcd_eq_one] at divides
    have := Nat.dvd_one.mp divides
    omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 60000 in
lemma exact_fourteen :
    ((Icc 3 (2^14)).filter fun t : ℕ =>
      IsPrimePow (2^32-2-t) ∧ IsPrimePow (2^32-2+t)).card = 48 := by
  let S : Finset ℕ := Icc 3 (2^14)
  let C : ℕ := 2^32-2
  let test (b t : ℕ) := ((C-t)*(C+t)).Coprime b
  have same : (S.filter fun t => IsPrimePow (C-t) ∧ IsPrimePow (C+t)) =
      S.filter (test (Nat.factorialBinarySplitting 65536)) := by
    apply filter_congr
    intro t ht
    obtain ⟨low,high⟩ := mem_Icc.mp ht
    norm_num at high
    rw [finite_window_powers _ (Or.inl (by norm_num [C]; omega)),
      finite_window_powers _ (Or.inr (by norm_num [C]; omega)),
      trial_iff (b:=65536) (by norm_num [C]; omega) (by norm_num [C]; omega)
        (by norm_num [C]; omega),
      trial_iff (n:=C+t) (b:=65536) (by norm_num [C]; omega) (by norm_num [C]; omega)
        (by norm_num [C]; omega)]
    simp only [test, ← Nat.factorial_eq_factorialBinarySplitting, Nat.coprime_mul_iff_left]
  change (S.filter _).card = 48
  rw [same]
  decide +kernel

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R2.H1 := by
  classical
  intro masses corrections bound
  by_cases small : bound ≤ 14
  · refine ⟨14,small,?_⟩
    change 33 < ((Icc 3 (2^14)).filter fun t : ℕ =>
      IsPrimePow (2^32-2-t) ∧ IsPrimePow (2^32-2+t)).card
    rw [exact_fourteen]
    decide
  obtain ⟨K, late⟩ := corrections
  obtain ⟨k, hk, hL, hR⟩ := masses (max bound (max K 17))
  refine ⟨k+3, by omega, ?_⟩
  let C : ℕ := 2^(2*(k+3)+4)-2
  let left (i : ℕ) := vonMangoldt (C-(6*i+3))
  let right (i : ℕ) := vonMangoldt (C+(6*i+3))
  let block (f : ℕ → ℝ) (l r : ℕ) := ∑ i ∈ range (2^l), f (r*2^l+i)
  let A := block left
  let B := block right
  have identity := haar_identity k A B (block_split left) (block_split right)
  let correction := ∑ l ∈ range k, (∑ r ∈ range (2^(k-(l+1))),
    (A l (2*r)-A l (2*r+1))*(B l (2*r)-B l (2*r+1))) / (2:ℝ)^(l+1)
  have err : -3*(2:ℝ)^k ≤ correction := late k (by omega)
  change _ = A k 0 * B k 0 / (2:ℝ)^k + correction at identity
  have marginalL : 2*(2:ℝ)^k ≤ A k 0 := by simpa [A,block,left,C] using hL
  have marginalR : 2*(2:ℝ)^k ≤ B k 0 := by simpa [B,block,right,C] using hR
  have positive : 0 < (2:ℝ)^k := by positivity
  have mainTerm : 4*(2:ℝ)^k ≤ A k 0 * B k 0 / (2:ℝ)^k := by
    apply (le_div_iff₀ positive).mpr
    have := mul_le_mul marginalL marginalR (by positivity) (by linarith : 0 ≤ A k 0)
    linarith
  apply weight_to_count k (by omega)
  have total : (2:ℝ)^k ≤ ∑ r ∈ range (2^k), A 0 r * B 0 r := by linarith
  simpa [A,B,block,left,right,C] using total

end OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R2_H1_R1
