import OMAReductions.R_oeis_a020495_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A020495 R1.H1: recover all upper cutoffs from one diagonal ratio.
The fixed-argument convergence and the diagonal comparison are separate
analytic tasks. The proof brackets m by a square lift of n and uses
Chebyshev only for the short gap and discarded initial primes.
Credit: @science-prince. -/

namespace OMA.R_oeis_a020495_R1_H1_R1
open Finset Filter

/-- Fixed-argument, positive convergence of the prime-ordered singular series. -/
def H1 : Prop :=
  ∀ n : ℕ, ¬ IsSquare n → ∃ s : ℝ, 0 < s ∧
    Tendsto (fun m : ℕ => ∏ p ∈ (Ico 3 (m+1)).filter Nat.Prime, (1 - (jacobiSym (n : ℤ) p : ℝ) / ((p : ℝ) - 1)))
      atTop (nhds s)

/-- A single diagonal scalar comparison; no maximum over upper endpoints. -/
def H2 : Prop :=
  let P := fun n m : ℕ => ∏ p ∈ (Ico 3 (m+1)).filter Nat.Prime, (1 - (jacobiSym (n : ℤ) p : ℝ) / ((p : ℝ) - 1))
  Tendsto (fun n : ℕ => limUnder atTop (P n) / P n n)
    (atTop ⊓ principal {n : ℕ | ¬ IsSquare n}) (nhds 1)

theorem lift_nonsquare {n k : ℕ} (hn : ¬ IsSquare n) (hk : 0 < k) :
    ¬ IsSquare (n*k^2) := by
  rintro ⟨a,e⟩
  have d : k ^ 2 ∣ a ^ 2 := by
    rw [pow_two a, ← e]
    exact Nat.dvd_mul_left _ _
  obtain ⟨b,hb⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp d
  apply hn
  refine ⟨b, Nat.mul_right_cancel (show 0 < k ^ 2 by positivity) ?_⟩
  rw [e,hb]
  ring

/-- Find a square lift in a factor-four bracket at any endpoint. -/
theorem bracket {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) :
    ∃ k : ℕ, 0 < k ∧ m ≤ n*k^2 ∧ n*k^2 ≤ 4*m := by
  let j := (m/n).sqrt
  have aux : 1 ≤ m / n := (Nat.le_div_iff_mul_le hn).mpr (by simpa using hm)
  have hj : 1 ≤ j := Nat.le_sqrt.mpr (by simpa using aux)
  refine ⟨j+1, by omega, ?_, ?_⟩
  · have b : m / n < (j+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self j)
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hn |>.mp b).le
  · have c : j^2 * n ≤ m := (Nat.le_div_iff_mul_le hn).mp (Nat.le_sqrt'.mp le_rfl)
    calc
      _ ≤ n*(2*j)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = 4*(j^2*n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 4 c

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_oeis_a020495_R1.H1 := by
  intro convergence diagonal
  let term (n p : ℕ) : ℝ := (jacobiSym (n : ℤ) p : ℝ) / p

  let band (n a b : ℕ) : ℝ :=
    ∑ p ∈ (Ico (a+1) (b+1)).filter Nat.Prime, term n p

  let Uniform : Prop :=
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ¬ IsSquare n →
      ∀ m : ℕ, n ≤ m → |band n n m| < ε

  /- Unlike Uniform, the upper endpoint need only be sufficiently large,
      with *arbitrary* dependence on n. No convergence for fixed n is assumed. -/
  let Endpoint : Prop :=
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ¬ IsSquare n →
      ∀ᶠ m : ℕ in atTop, |band n n m| < ε

  have band_add (n : ℕ) {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) :
      band n a b + band n b c = band n a c := by
    simp only [band, sum_filter]
    exact sum_Ico_consecutive _ (Nat.succ_le_succ ab) (Nat.succ_le_succ bc)

  have band_lift {n k v : ℕ} (hn : 0 < n) (hk : 0 < k) :
      band (n*k^2) (n*k^2) v = band n (n*k^2) v := by
    refine sum_congr rfl ?_
    intro p hp
    obtain ⟨h,pr⟩ := mem_filter.mp hp
    have lt : k < p :=
      lt_of_le_of_lt ((Nat.le_self_pow (by decide : 2 ≠ 0) k).trans
        (Nat.le_mul_of_pos_left _ hn)) (mem_Ico.mp h).1
    have cop : k.Coprime p := (pr.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hk lt)).symm
    have g : (k : ℤ).gcd p = 1 := by rw [Int.gcd_natCast_natCast]; exact cop
    simp only [term, Nat.cast_mul, Nat.cast_pow, jacobiSym.mul_left,
      jacobiSym.sq_one' g, mul_one]

  have abs_term_le {p b : ℕ} (n : ℕ) (hb : 0 < b) (hp : b ≤ p) :
      |term n p| ≤ 1 / (b : ℝ) := by
    have hz : |(jacobiSym (n : ℤ) p : ℝ)| ≤ 1 := by
      rcases jacobiSym.trichotomy n p with e|e|e <;> simp [e]
    unfold term
    rw [abs_div, abs_of_nonneg (show 0 ≤ (p : ℝ) from Nat.cast_nonneg p)]
    exact div_le_div₀ (by norm_num) hz (Nat.cast_pos.mpr hb) (Nat.cast_le.mpr hp)

  let cutoff (n : ℕ) : ℝ := (n : ℝ) * Real.sqrt (Real.log n)

  /- Chebyshev bounds the absolute contribution of *any* selected primes
      in (b, b sqrt(log b)], uniformly in the character numerator. -/
  have small {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ b : ℕ in atTop, (4:ℝ)*b ≤ cutoff b ∧
        ∀ n : ℕ, ∀ s : Finset ℕ,
          (∀ p ∈ s, b < p ∧ (p : ℝ) ≤ cutoff b ∧ Nat.Prime p) →
          |∑ p ∈ s, term n p| < ε := by
    let C := Real.log 4 + 1
    have cpos : 0 < C := add_pos (Real.log_pos (by norm_num)) zero_lt_one
    have ha : Tendsto (fun b : ℕ => (b : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun b : ℕ => Real.sqrt (Real.log b)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp ha)
    obtain ⟨X,hX⟩ := eventually_atTop.mp
      (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
    filter_upwards [ha.eventually (eventually_ge_atTop X), ha.eventually (eventually_gt_atTop 1),
      ht.eventually (eventually_ge_atTop 4), ht.eventually (eventually_gt_atTop (C/ε))]
      with b bx b1 b4 be
    let y := Real.sqrt (Real.log b)
    change X ≤ (b : ℝ) at bx
    change 1 < (b : ℝ) at b1
    change 4 ≤ y at b4
    change C / ε < y at be
    have bp : 0 < (b : ℝ) := by linarith
    have byp : 0 < y := by linarith
    have bcut : 4 * (b : ℝ) ≤ cutoff b := by
      unfold cutoff; rw [mul_comm 4]; exact mul_le_mul_of_nonneg_left b4 bp.le
    have bcut' : (b : ℝ) ≤ cutoff b := by linarith
    have lpos := Real.log_pos b1
    have q : y^2 = Real.log b := Real.sq_sqrt lpos.le
    refine ⟨bcut, ?_⟩
    intro n s hs
    have hsub : s ⊆ (⌊cutoff b⌋₊).primesLE := by
      intro p hp
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hs p hp).2.1, (hs p hp).2.2⟩
    have card : (#s : ℝ) ≤ C * cutoff b / Real.log b := by
      have hcard := card_le_card hsub
      rw [Nat.primesLE_card_eq_primeCounting] at hcard
      exact (Nat.cast_le.mpr hcard).trans ((hX _ (bx.trans bcut')).trans
        (div_le_div_of_nonneg_left (mul_nonneg cpos.le (bp.le.trans bcut')) lpos
           (Real.log_le_log bp bcut')))
    calc
      _ ≤ ∑ p ∈ s, |term n p| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ s, 1 / (b : ℝ) := sum_le_sum fun p hp =>
          abs_term_le n (Nat.cast_pos.mp bp) (hs p hp).1.le
      _ = (#s : ℝ) * (1 / b) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ C * cutoff b / Real.log b * (1 / b) :=
          mul_le_mul_of_nonneg_right card (by positivity)
      _ = C / y := by
        change C * ((b : ℝ) * y) / Real.log b * (1 / (b : ℝ)) = C / y
        rw [← q]
        field_simp
      _ < ε := (div_lt_iff₀ byp).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp be)

  let cropped (n m : ℕ) : ℝ :=
    ∑ p ∈ ((Ico (n+1) (m+1)).filter Nat.Prime).filter
      (fun p : ℕ => cutoff n < (p : ℝ)), term n p

  have close {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, |band n n m - cropped n m| < ε := by
    filter_upwards [small hε] with n h
    intro m
    let s := (Ico (n+1) (m+1)).filter Nat.Prime
    let f := fun p : ℕ => cutoff n < (p : ℝ)
    have he := sum_filter_add_sum_filter_not s f (term n)
    have eq : band n n m - cropped n m = ∑ p ∈ s.filter (fun p => ¬ f p), term n p := by
      change (∑ p ∈ s, term n p) - ∑ p ∈ s.filter f, term n p = _
      rw [← he, add_sub_cancel_left]
    rw [eq]
    apply h.2
    intro p hp
    obtain ⟨hs,hp'⟩ := mem_filter.mp hp
    obtain ⟨hi,pr⟩ := mem_filter.mp hs
    exact ⟨(mem_Ico.mp hi).1, le_of_not_gt hp', pr⟩

  have H1_iff_uniform : OMA.R_oeis_a020495_R1.H1 ↔ Uniform := by
    constructor
    · intro h ε e
      have he := half_pos e
      have hc := eventually_inf_principal.mp (h _ he)
      filter_upwards [hc, close he] with n hn hb
      intro ns m hm
      have H : |cropped n m| < ε/2 := hn ns m hm
      have hh := abs_sub_le (band n n m) (cropped n m) 0
      rw [sub_zero,sub_zero] at hh
      linarith [hb m]
    · intro h ε e
      have he := half_pos e
      apply eventually_inf_principal.mpr
      filter_upwards [h _ he, close he] with n hn hb
      intro ns m hm
      change |cropped n m| < ε
      have H := abs_sub_le (cropped n m) (band n n m) 0
      rw [sub_zero,sub_zero,abs_sub_comm] at H
      linarith [hn ns m hm,hb m]

  have uniform_iff_endpoint : Uniform ↔ Endpoint := by
    constructor
    · intro h ε e
      filter_upwards [h _ e] with n hn
      intro ns
      exact (eventually_ge_atTop n).mono (fun _ hm => hn ns _ hm)
    · intro h ε e
      have he : 0 < ε / 3 := by positivity
      obtain ⟨A,hA⟩ := eventually_atTop.mp (h _ he)
      obtain ⟨B,hB⟩ := eventually_atTop.mp (small he)
      filter_upwards [eventually_ge_atTop A, eventually_ge_atTop B,
        eventually_gt_atTop (0 : ℕ)] with n na nb np
      intro ns m nm
      obtain ⟨k,kp,lo,hi⟩ := bracket np nm
      have nl := nm.trans lo
      have hsmall : |band n m (n*k^2)| < ε/3 := by
        obtain ⟨c,w⟩ := hB m (nb.trans nm)
        apply w n
        intro p hp
        obtain ⟨hi',pr⟩ := mem_filter.mp hp
        obtain ⟨plo,phi⟩ := mem_Ico.mp hi'
        have pu : p ≤ 4*m := by omega
        have pu' : (p : ℝ) ≤ 4*m := by exact_mod_cast pu
        exact ⟨plo,pu'.trans c,pr⟩
      obtain ⟨v,hv,hu,hv'⟩ := ((eventually_ge_atTop (n*k^2)).and
        ((hA _ na ns).and (hA _ (na.trans nl) (lift_nonsquare ns kp)))).exists
      rw [band_lift np kp] at hv'
      have a := band_add n nm lo
      have b := band_add n nl hv
      rw [← a] at b
      rw [abs_lt] at hv' hu hsmall ⊢
      constructor <;> linarith

  /- A genuine equivalence, not an assertion that either condition holds. -/
  have H1_iff_endpoint : OMA.R_oeis_a020495_R1.H1 ↔ Endpoint := H1_iff_uniform.trans uniform_iff_endpoint

  let localFactor (n p : ℕ) : ℝ :=
    1 - (jacobiSym (n : ℤ) p : ℝ) / ((p : ℝ) - 1)

  let PP (n m : ℕ) : ℝ :=
    ∏ p ∈ (Ico 3 (m+1)).filter Nat.Prime, localFactor n p

  let cap (p : ℕ) : ℝ := 2 / ((p : ℝ) - 2)

  have local_pos (n : ℕ) {p : ℕ} (hp : 3 ≤ p) : 0 < localFactor n p := by
    have ha : (3 : ℝ) ≤ p := by exact_mod_cast hp
    have hb : 0 < (p : ℝ) - 1 := by linarith
    have hc : (jacobiSym (n : ℤ) p : ℝ) ≤ 1 := by
      rcases jacobiSym.trichotomy n p with e|e|e <;> simp [e]
    unfold localFactor
    rw [sub_pos,div_lt_iff₀ hb]
    linarith

  have PP_pos (n m : ℕ) : 0 < PP n m := by
    apply prod_pos
    intro p hp
    exact local_pos n (mem_Ico.mp (mem_filter.mp hp).1).1

  have cap_decr {p : ℕ} (hp : 3 ≤ p) : cap (p+1) ≤ cap p := by
    have ha : (3 : ℝ) ≤ p := by exact_mod_cast hp
    unfold cap
    rw [Nat.cast_add,Nat.cast_one]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

  have local_err (n : ℕ) {p : ℕ} (hp : 3 ≤ p) :
      |Real.log (localFactor n p) + term n p| ≤ cap p - cap (p+1) := by
    have ha : (3 : ℝ) ≤ p := by exact_mod_cast hp
    have h0 : (0 : ℝ) < p := by linarith
    have h1 : 0 < (p : ℝ) - 1 := by linarith
    have h2 : 0 < (p : ℝ) - 2 := by linarith
    have lo := Real.one_sub_inv_le_log_of_pos (local_pos n hp)
    have hi := Real.log_le_sub_one_of_pos (local_pos n hp)
    have eq : cap p - cap (p+1) = 2/((p:ℝ)-2) - 2/((p:ℝ)-1) := by
      simp only [cap, Nat.cast_add,Nat.cast_one]
      rw [show (p:ℝ)+1-2 = (p:ℝ)-1 by ring]
    rw [eq,abs_le]
    constructor
    · apply le_trans _ (add_le_add_left lo (term n p))
      unfold localFactor term
      rcases jacobiSym.trichotomy n p with e|e|e
      · simp only [e, Int.cast_zero, zero_div,sub_zero, inv_one,add_zero]
        field_simp
        linarith
      · simp only [e, Int.cast_one]
        rw [show 1-1/((p:ℝ)-1) = ((p:ℝ)-2)/((p:ℝ)-1) by field_simp; ring,
          inv_div]
        field_simp
        linarith
      · simp only [e, Int.cast_neg, Int.cast_one]
        rw [show 1-(-1)/((p:ℝ)-1) = (p:ℝ)/((p:ℝ)-1) by field_simp; ring,
          inv_div]
        field_simp
        linarith
    · apply le_trans (add_le_add_left hi (term n p))
      unfold localFactor term
      rcases jacobiSym.trichotomy n p with e|e|e <;>
        simp only [e,Int.cast_zero,Int.cast_neg,Int.cast_one] <;>
        field_simp <;> nlinarith

  have log_sub (n : ℕ) {m : ℕ} (hn : 2 ≤ n) (hm : n ≤ m) :
      Real.log (PP n m) - Real.log (PP n n)
        = ∑ p ∈ (Ico (n+1) (m+1)).filter Nat.Prime, Real.log (localFactor n p) := by
    have split : ∀ v : ℕ, Real.log (PP n v) =
        ∑ p ∈ (Ico 3 (v+1)).filter Nat.Prime, Real.log (localFactor n p) := by
      intro v
      apply Real.log_prod
      intro p hp
      exact (local_pos n (mem_Ico.mp (mem_filter.mp hp).1).1).ne'
    rw [split,split]
    simp only [sum_filter]
    rw [sub_eq_iff_eq_add',sum_Ico_consecutive _ (show 3 ≤ n+1 by omega)
        (Nat.succ_le_succ hm)]

  have log_bound (n : ℕ) {m : ℕ} (hn : 2 ≤ n) (hm : n ≤ m) :
      |Real.log (PP n m) - Real.log (PP n n) + band n n m| ≤ cap (n+1) := by
    unfold band
    rw [log_sub n hn hm, ← sum_add_distrib]
    let s := Ico (n+1) (m+1)
    have h : ∀ p ∈ s, 3 ≤ p := fun p hp => by have := (mem_Ico.mp hp).1; omega
    calc
      _ ≤ ∑ p ∈ s.filter Nat.Prime, |Real.log (localFactor n p) + term n p| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ s.filter Nat.Prime, (cap p - cap (p+1)) :=
        sum_le_sum fun _ hp => local_err _ (h _ (mem_filter.mp hp).1)
      _ ≤ ∑ p ∈ s, (cap p - cap (p+1)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ =>
          sub_nonneg.mpr (cap_decr (h p hp))
      _ = cap (n+1) - cap (m+1) := by
        unfold s
        rw [sum_Ico_eq_sub _ (Nat.succ_le_succ hm),sum_range_sub',sum_range_sub']
        ring
      _ ≤ _ := by
        have h' : (2:ℝ) ≤ ↑(m+1) := by exact_mod_cast (show 2 ≤ m+1 by omega)
        exact sub_le_self _ (div_nonneg (by norm_num) (sub_nonneg.mpr h'))

  let EulerEnd : Prop :=
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ¬ IsSquare n →
      ∀ᶠ m : ℕ in atTop, |Real.log (PP n m) - Real.log (PP n n)| < ε

  have cap_ev {ε : ℝ} (e : 0 < ε) : ∀ᶠ n : ℕ in atTop, cap (n+1) < ε := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (eventually_gt_atTop (2/ε + 2))] with n h
    change 2 / ε + 2 < (n : ℝ) at h
    unfold cap
    rw [Nat.cast_add,Nat.cast_one]
    have a : 0 < 2 / ε := by positivity
    have b : 2 / ε < (n : ℝ)+1-2 := by linarith
    rw [div_lt_iff₀ (a.trans b),mul_comm]
    exact (div_lt_iff₀ e).mp b

  have H1_iff_eulerEnd : OMA.R_oeis_a020495_R1.H1 ↔ EulerEnd := by
    rw [H1_iff_endpoint]
    constructor
    · intro h ε e
      filter_upwards [h _ (half_pos e), cap_ev (half_pos e),
        eventually_ge_atTop (2:ℕ)] with n a b c
      intro ns
      filter_upwards [a ns,eventually_ge_atTop n] with m d f
      have g := (log_bound _ c f).trans_lt b
      rw [abs_lt] at g d ⊢
      constructor <;> linarith
    · intro h ε e
      filter_upwards [h _ (half_pos e), cap_ev (half_pos e),
        eventually_ge_atTop (2:ℕ)] with n a b c
      intro ns
      filter_upwards [a ns,eventually_ge_atTop n] with m d f
      have g := (log_bound _ c f).trans_lt b
      rw [abs_lt] at g d ⊢
      constructor <;> linarith

  /- Diagonal comparison with the true ordered product, conditional only on
      the *fixed-argument* positive product convergence stated explicitly. -/
  have H1_iff_ratio (S : ℕ → ℝ)
      (hS : ∀ n : ℕ, ¬ IsSquare n → 0 < S n ∧ Tendsto (PP n) atTop (nhds (S n))) :
      OMA.R_oeis_a020495_R1.H1 ↔ Tendsto (fun n => S n / PP n n)
        (atTop ⊓ principal {n : ℕ | ¬ IsSquare n}) (nhds 1) := by
    let D := fun n => Real.log (S n) - Real.log (PP n n)
    let F := atTop ⊓ principal {n : ℕ | ¬ IsSquare n}
    have dlog : ∀ n : ℕ, ¬ IsSquare n →
        Tendsto (fun m => Real.log (PP n m)) atTop (nhds (Real.log (S n))) := by
      intro n ns
      exact (hS n ns).2.log (hS n ns).1.ne'
    have H : OMA.R_oeis_a020495_R1.H1 ↔ Tendsto D F (nhds 0) := by
      rw [H1_iff_eulerEnd,Metric.tendsto_nhds]
      constructor
      · intro h ε e
        apply eventually_inf_principal.mpr
        filter_upwards [h _ (half_pos e)] with n a
        intro ns
        obtain ⟨m,b,c⟩ := ((a ns).and
          (Metric.tendsto_nhds.mp (dlog n ns) _ (half_pos e))).exists
        rw [Real.dist_eq,sub_zero]
        rw [Real.dist_eq,abs_sub_comm] at c
        exact (abs_sub_le _ (Real.log (PP n m)) _).trans_lt
          (by linarith)
      · intro h ε e
        filter_upwards [eventually_inf_principal.mp (h _ (half_pos e))] with n a
        intro ns
        have b := a ns
        rw [Real.dist_eq,sub_zero] at b
        unfold D at b
        filter_upwards [Metric.tendsto_nhds.mp (dlog n ns) _ (half_pos e)] with m c
        rw [Real.dist_eq] at c
        exact (abs_sub_le _ (Real.log (S n)) _).trans_lt (by linarith)
    rw [H]
    constructor
    · intro h
      have h' := h.rexp
      rw [Real.exp_zero] at h'
      apply h'.congr'
      apply eventually_inf_principal.mpr
      filter_upwards with n ns
      change Real.exp (Real.log (S n) - Real.log (PP n n)) = _
      rw [Real.exp_sub, Real.exp_log (hS n ns).1, Real.exp_log (PP_pos n n)]
    · intro h
      have h' := h.log (by norm_num)
      rw [Real.log_one] at h'
      apply h'.congr'
      apply eventually_inf_principal.mpr
      filter_upwards with n ns
      exact Real.log_div (hS n ns).1.ne' (PP_pos n n).ne'

  let S := fun n => limUnder atTop (PP n)
  have hs : ∀ n : ℕ, ¬ IsSquare n → 0 < S n ∧ Tendsto (PP n) atTop (nhds (S n)) := by
    intro n ns
    obtain ⟨s,p,t⟩ := convergence n ns
    have eq : S n = s := t.limUnder_eq
    rw [eq]
    exact ⟨p,t⟩
  exact (H1_iff_ratio S hs).mpr diagonal

end OMA.R_oeis_a020495_R1_H1_R1

