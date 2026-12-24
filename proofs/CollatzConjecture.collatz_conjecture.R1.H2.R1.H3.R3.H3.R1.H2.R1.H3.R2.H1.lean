import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2
import Mathlib

open Finset Real CollatzConjecture

-- The logarithm of each odd multiplier is close to 1054/665 times log 2.
private theorem logApprox :
    1054 * (log 2 / 665) ≤ log 3 ∧ log 3 ≤ 1054 * (log 2 / 665) + 1/12000000 := by
  have ha : (2:ℝ)^1054 ≤ 3^665 := by
    exact_mod_cast (show (2:ℕ)^1054 ≤ 3^665 by decide +kernel)
  have hb : (3:ℝ)^665 * 20000 ≤ 2^1054 * 20001 := by
    exact_mod_cast (show (3:ℕ)^665 * 20000 ≤ 2^1054 * 20001 by decide +kernel)
  have h := Real.log_le_log (by positivity) ha
  have k := Real.log_le_log (by positivity : 0 < (3:ℝ)^665)
    (show (3:ℝ)^665 ≤ 2^1054 * (20001/20000) by rw [← mul_div_assoc, le_div_iff₀ (by norm_num)]; exact hb)
  rw [Real.log_mul (by positivity) (by positivity)] at k
  simp only [Real.log_pow, Nat.cast_ofNat] at h k
  have l := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 20001/20000)
  constructor <;> linarith

private theorem residue_inj (a : ℤ) :
    Set.InjOn (fun i : ℕ => ((a + 1054*i) % 665).toNat) (↑(range 665)) := by
  intro i hi j hj h
  simp only [mem_coe, mem_range] at hi hj
  change ((a + 1054*(i:ℤ)) % 665).toNat = ((a + 1054*(j:ℤ)) % 665).toNat at h
  have h' : (i:ℤ) - j = 665 * (359 * ((a+1054*i)/665 - (a+1054*j)/665) -
      569 * ((i:ℤ)-j)) := by omega
  omega

private theorem geomBound :
    ∑ i ∈ range 665, exp (1/10000) * exp (-(log 2 / 665)) ^ i ≤ 665 * (7225/10000) := by
  let t := log 2 / 665
  let r := exp (-t)
  have he : r ^ 665 = 1/2 := by
    unfold r
    rw [← exp_nat_mul, show (↑(665:ℕ):ℝ) * -t = -log 2 by unfold t; norm_num; ring,
        exp_neg, exp_log (by norm_num)]
    norm_num
  have hr : r ≤ 998959/1000000 := by
    unfold r
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have ht : 10421/10000000 < t := by unfold t; linarith [Real.log_two_gt_d9]
    linarith [Real.add_one_le_exp t]
  have h := geom_sum_mul r 665
  rw [he] at h
  have h0 : 0 ≤ ∑ i ∈ range 665, r ^ i := by unfold r; positivity
  have hs : ∑ i ∈ range 665, r ^ i ≤ 500000 / 1041 := by
    nlinarith only [h, mul_le_mul_of_nonneg_left hr h0]
  rw [← Finset.mul_sum]
  exact (mul_le_mul (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)) hs
    h0 (by norm_num)).trans (by norm_num)

-- Measure heights in units of log(2)/665. After removing the powers of two,
-- the integer shifts in a block are distinct modulo 665. A small initial
-- offset absorbs the accumulated drift and keeps all shifted heights nonnegative.
private theorem blockBound (L : ℕ → ℝ) (hn : ∀ i, 0 ≤ L i)
    (hs : ∀ i, ∃ d : ℕ, 1054 * (log 2/665) ≤ L (i+1) - L i + d * log 2 ∧
      L (i+1) - L i + d * log 2 ≤ 1054 * (log 2/665) + 1/10000000) :
    ∑ i ∈ range 665, exp (-L i) ≤ 665 * (7225/10000) := by
  let t := log 2 / 665
  have ht : 0 < t := by unfold t; linarith [Real.log_two_gt_d9]
  have hstep : ∀ i : ℕ, ∃ z : ℤ,
      L 0 + (1054*i - 665*(z:ℝ))*t ≤ L i ∧
      L i ≤ L 0 + (1054*i - 665*(z:ℝ))*t + i/10000000 := by
    intro i
    induction i with
    | zero => exact ⟨0, by simp⟩
    | succ i ih =>
      obtain ⟨z, lo, hi⟩ := ih
      obtain ⟨d, hl, hu⟩ := hs i
      refine ⟨z+d, ?_⟩
      push_cast
      unfold t at *
      constructor <;> linarith
  let a := ⌊(L 0 + 1/10000)/t⌋
  let f (i : ℕ) := ((a + 1054*(i:ℤ)) % 665).toNat
  have hf : (range 665).image f = range 665 := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      rw [mem_range]
      unfold f
      omega
    · rw [card_image_of_injOn (residue_inj a)]
  refine le_trans ?_ geomBound
  conv_rhs => rw [← hf, sum_image (residue_inj a)]
  apply sum_le_sum
  intro i hi
  rw [← exp_nat_mul, ← exp_add, exp_le_exp]
  obtain ⟨z, lo, hu⟩ := hstep i
  have hi' : (i:ℝ) < 665 := by exact_mod_cast mem_range.mp hi
  have ha : (a:ℝ)*t ≤ L 0 + 1/10000 := (le_div_iff₀ ht).mp (Int.floor_le _)
  have hb : L 0 + 1/10000 < ((a:ℝ)+1)*t := (div_lt_iff₀ ht).mp (Int.lt_floor_add_one _)
  have hz : (0:ℤ) ≤ a + 1054*i - 665*z := by
    by_contra! h
    have hc : (a:ℝ) + 1054*i - 665*z ≤ -1 := by exact_mod_cast (show a + 1054*i - 665*z ≤ -1 by omega)
    nlinarith only [hn i, hb, hi', hu, mul_le_mul_of_nonneg_right hc ht.le]
  have hf' : (f i:ℝ) ≤ (a:ℝ) + 1054*i - 665*z := by
    have hm : (a+1054*(i:ℤ)-665*z)%665 = (a+1054*i)%665 := by omega
    unfold f
    exact_mod_cast (show (((a+1054*(i:ℤ))%665).toNat:ℤ) ≤ a+1054*i-665*z by omega)
  change -L i ≤ 1/10000 + (f i:ℝ)* -t
  nlinarith only [ha, lo, mul_le_mul_of_nonneg_right hf' ht.le]

private def stripTwos (y : ℕ) : ℕ :=
  if h : 0 < y ∧ Even y then stripTwos (y/2) else y
termination_by y
decreasing_by omega

private abbrev M11 : ℝ := 3149150839155122112940

private theorem strip_spec (S : Finset ℕ) (hS : ∀ y ∈ S, collatzStep y ∈ S)
    (hM : ∀ y ∈ S, M11 ≤ (y:ℝ)) (y : ℕ) (hy : y ∈ S) :
    stripTwos y ∈ S.filter (fun z => z%2=1) ∧ ∃ d : ℕ, y = stripTwos y * 2^d := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    have hp : 0 < y := by
      have := hM y hy
      exact_mod_cast (show (0:ℝ) < y by unfold M11 at *; linarith)
    rw [stripTwos]
    split
    · rename_i h
      have he := h.2
      have hm := hS y hy
      rw [collatzStep, if_pos he] at hm
      obtain ⟨ho,d,hd⟩ := ih (y/2) (by omega) hm
      refine ⟨ho, d+1, ?_⟩
      rw [pow_succ, ← mul_assoc, ← hd]
      rw [Nat.even_iff] at he
      omega
    · rename_i h
      have he : ¬ Even y := fun e => h ⟨hp,e⟩
      rw [Nat.even_iff] at he
      exact ⟨mem_filter.mpr ⟨hy, by omega⟩, 0, by simp⟩

private theorem orbit_image (x k : ℕ) (hk : 0 < k) (hc : collatzStep^[k] x = x) :
    let S := (range k).image (fun i => collatzStep^[i] x)
    S.image collatzStep = S := by
  intro S
  ext y
  constructor
  · intro h
    obtain ⟨_, hz, rfl⟩ := mem_image.mp h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    rw [← Function.iterate_succ_apply' collatzStep]
    rw [mem_range] at hi
    by_cases h : i+1 = k
    · rw [Nat.succ_eq_add_one, h, hc]
      exact mem_image.mpr ⟨0, mem_range.mpr hk, rfl⟩
    exact mem_image.mpr ⟨i+1, mem_range.mpr (by omega), rfl⟩
  · intro h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    rw [mem_range] at hi
    cases i with
    | zero =>
      refine mem_image.mpr ⟨collatzStep^[k-1] x, mem_image.mpr ⟨k-1, mem_range.mpr (by omega), rfl⟩, ?_⟩
      rw [← Function.iterate_succ_apply' collatzStep, show (k-1).succ = k by omega, hc]
      rfl
    | succ i =>
      exact mem_image.mpr ⟨_, mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩,
        (Function.iterate_succ_apply' _ _ _).symm⟩

private def jump11 (y : ℕ) := stripTwos (collatzStep y)

-- Apply invariance to a function constant along each run of halvings.
-- Cancelling the even terms gives invariance under the next-odd map.
private theorem odd_sum (S : Finset ℕ) (hp : ∀ y ∈ S, M11 ≤ (y:ℝ))
    (hperm : ∀ f : ℕ → ℝ, ∑ y ∈ S, f (collatzStep y) = ∑ y ∈ S, f y)
    (f : ℕ → ℝ) :
    ∑ y ∈ S with y%2=1, f (jump11 y) = ∑ y ∈ S with y%2=1, f y := by
  have h := hperm (fun y => f (stripTwos y))
  rw [← sum_filter_add_sum_filter_not S (fun y => y%2=1) (fun y => f (stripTwos (collatzStep y))),
      ← sum_filter_add_sum_filter_not S (fun y => y%2=1) (fun y => f (stripTwos y))] at h
  have hev : ∑ y ∈ S with ¬y%2=1, f (stripTwos (collatzStep y)) =
      ∑ y ∈ S with ¬y%2=1, f (stripTwos y) := by
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨hy, hn⟩ := mem_filter.mp hy
    have e : Even y := Nat.even_iff.mpr (by omega)
    have hpos : 0 < y := by
      have := hp y hy
      exact_mod_cast (show (0:ℝ) < y by unfold M11 at *; linarith)
    rw [stripTwos.eq_def y, dif_pos ⟨hpos,e⟩, collatzStep, if_pos e]
  rw [hev] at h
  refine (add_right_cancel h).trans (sum_congr rfl fun y hy => ?_)
  have e : ¬ Even y := by
    have := (mem_filter.mp hy).2
    rw [Nat.even_iff]
    omega
  rw [stripTwos.eq_def y, dif_neg (fun h => e h.2)]

private noncomputable def L11 (y : ℕ) := log y - log M11
private noncomputable def err11 (y : ℕ) := log (1 + 1/(3*(y:ℝ)))

private theorem increment11 (y : ℕ) (hy : M11 ≤ (y:ℝ)) (ho : y%2=1) :
    log (collatzStep y) - log y = log 3 + err11 y := by
  have hp : (0:ℝ) < y := by unfold M11 at *; linarith
  have he : ¬ Even y := by rw [Nat.even_iff]; omega
  rw [collatzStep, if_neg he]
  push_cast
  unfold err11
  rw [show 3*(y:ℝ)+1 = 3*y*(1+1/(3*y)) by field_simp,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  ring

-- Average the block inequality over all odd starting points. Blocks may wrap
-- around the cycle and the period need not be a multiple of 665.
private theorem avg11 (S : Finset ℕ) (hS : ∀ y ∈ S, collatzStep y ∈ S)
    (hp : ∀ y ∈ S, M11 ≤ (y:ℝ))
    (hperm : ∀ f : ℕ → ℝ, ∑ y ∈ S, f (collatzStep y) = ∑ y ∈ S, f y) :
    let A := S.filter (fun y => y%2=1)
    ∑ y ∈ A, exp (-L11 y) ≤ A.card * (7225/10000 : ℝ) := by
  intro A
  have hblock (y : ℕ) (hy : y ∈ A) :
      ∑ i ∈ range 665, exp (-L11 (jump11^[i] y)) ≤ 665 * (7225/10000) := by
    have hm (i : ℕ) : jump11^[i] y ∈ A := by
      induction i with
      | zero => exact hy
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact (strip_spec S hS hp _ (hS _ (mem_filter.mp ih).1)).1
    apply blockBound (fun i => L11 (jump11^[i] y))
    · intro i
      exact sub_nonneg.mpr (Real.log_le_log (by unfold M11; norm_num) (hp _ (mem_filter.mp (hm i)).1))
    intro i
    rw [Function.iterate_succ_apply']
    let z := jump11^[i] y
    obtain ⟨hz, ho⟩ := mem_filter.mp (hm i)
    have hpos : (0:ℝ) < z := lt_of_lt_of_le (by unfold M11; norm_num) (hp z hz)
    obtain ⟨ht,d,hd⟩ := strip_spec S hS hp _ (hS z hz)
    have hj : (0:ℝ) < jump11 z := lt_of_lt_of_le (by unfold M11; norm_num) (hp _ (mem_filter.mp ht).1)
    have heq : L11 (jump11 z) - L11 z + d * log 2 = log 3 + err11 z := by
      rw [← increment11 z (hp z hz) ho]
      have hcast : (collatzStep z:ℝ) = (jump11 z:ℝ) * (2:ℝ)^d := by exact_mod_cast hd
      rw [hcast, Real.log_mul hj.ne' (by positivity), Real.log_pow]
      unfold L11
      ring
    refine ⟨d, ?_⟩
    change 1054 * (log 2/665) ≤ L11 (jump11 z) - L11 z + d * log 2 ∧
      L11 (jump11 z) - L11 z + d * log 2 ≤ _
    rw [heq]
    have hu : 1/(3*(z:ℝ)) ≤ 1/1000000000 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have := hp z hz
      unfold M11 at *
      linarith
    unfold err11
    constructor
    · exact logApprox.1.trans (le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (by positivity))))
    · linarith [logApprox.2, Real.log_le_sub_one_of_pos (show 0 < 1+1/(3*(z:ℝ)) by positivity)]
  have he (i : ℕ) : ∑ y ∈ A, exp (-L11 (jump11^[i] y)) = ∑ y ∈ A, exp (-L11 y) := by
    induction i with
    | zero => rfl
    | succ i ih => exact (odd_sum S hp hperm (fun y => exp (-L11 (jump11^[i] y)))).trans ih
  have hb := sum_le_sum hblock
  rw [sum_comm] at hb
  simp only [he, sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat] at hb
  linarith

private theorem errBound11 (y : ℕ) (hy : M11 ≤ (y:ℝ)) :
    err11 y ≤ exp (-L11 y) / (3*M11) := by
  have hp : (0:ℝ) < y := by unfold M11 at *; linarith
  have hM : 0 < M11 := by unfold M11; norm_num
  unfold L11 err11
  rw [neg_sub, Real.exp_sub, Real.exp_log hM, Real.exp_log hp]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [add_sub_cancel_left]
  exact le_of_eq (by field_simp)

private theorem constant11 :
    log 3 + (7225/10000) / (3*M11) ≤
      log 9447452517465366338820722533 - log 3149150839155122112940000000 := by
  have h := Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < 3*3149150839155122112940000000 / 9447452517465366338820722533)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at h
  unfold M11
  linarith

-- The total change in log height around the cycle vanishes.
private theorem balance11 (S : Finset ℕ) (hp : ∀ y ∈ S, M11 ≤ (y:ℝ))
    (hperm : ∀ f : ℕ → ℝ, ∑ y ∈ S, f (collatzStep y) = ∑ y ∈ S, f y) :
    let A := S.filter (fun y => y%2=1)
    let B := S.filter (fun y => ¬y%2=1)
    (B.card:ℝ) * log 2 = A.card * log 3 + ∑ y ∈ A, err11 y := by
  intro A B
  let D (y : ℕ) := log (collatzStep y) - log y
  have h0 : ∑ y ∈ S, D y = 0 := by
    unfold D
    rw [sum_sub_distrib, hperm (fun y => log y), sub_self]
  have hA : ∑ y ∈ A, D y = A.card * log 3 + ∑ y ∈ A, err11 y := by
    calc
      _ = ∑ y ∈ A, (log 3 + err11 y) := sum_congr rfl fun y hy =>
        increment11 y (hp y (mem_filter.mp hy).1) (mem_filter.mp hy).2
      _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have hB : ∑ y ∈ B, D y = B.card * (-log 2) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨hy, hn⟩ := mem_filter.mp hy
    have he : Even y := Nat.even_iff.mpr (by omega)
    have ht : (0:ℝ) < y := lt_of_lt_of_le (by unfold M11; norm_num) (hp y hy)
    have h2 : (collatzStep y:ℝ) = y / (2:ℝ) := by
      rw [eq_div_iff (by norm_num)]
      exact_mod_cast (show collatzStep y * 2 = y by
        rw [collatzStep, if_pos he]
        rw [Nat.even_iff] at he
        omega)
    unfold D
    rw [h2, Real.log_div ht.ne' (by norm_num)]
    ring
  have hsum : ∑ y ∈ A, D y + ∑ y ∈ B, D y = ∑ y ∈ S, D y :=
    sum_filter_add_sum_filter_not S _ D
  rw [hA, hB, h0] at hsum
  linarith

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2.H1 := by
  intro x k hk hc hmin
  let S := (range k).image (fun i => collatzStep^[i] x)
  let A := S.filter (fun y => y%2=1)
  let B := S.filter (fun y => ¬y%2=1)
  have he : S.image collatzStep = S := orbit_image x k hk hc
  have hs : ∀ y ∈ S, collatzStep y ∈ S := by
    intro y hy
    exact he ▸ (mem_image_of_mem collatzStep hy)
  have hp : ∀ y ∈ S, M11 ≤ (y:ℝ) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    unfold M11
    exact_mod_cast hmin i (mem_range.mp hi)
  have hperm (f : ℕ → ℝ) : ∑ y ∈ S, f (collatzStep y) = ∑ y ∈ S, f y := by
    have hinj : Set.InjOn collatzStep (↑S) := card_image_iff.mp (by rw [he])
    exact (sum_image hinj).symm.trans (congrArg (fun s => ∑ y ∈ s, f y) he)
  have hbal : (B.card:ℝ) * log 2 = A.card * log 3 + ∑ y ∈ A, err11 y := balance11 S hp hperm
  have hx : x ∈ S := mem_image.mpr ⟨0, mem_range.mpr hk, rfl⟩
  have hne : A.Nonempty := ⟨_, (strip_spec S hs hp x hx).1⟩
  have hpos : 0 < ∑ y ∈ A, err11 y := by
    apply sum_pos _ hne
    intro y hy
    have h : (0:ℝ) < y := lt_of_lt_of_le (by unfold M11; norm_num) (hp y (mem_filter.mp hy).1)
    exact Real.log_pos (lt_add_of_pos_right _ (by positivity))
  have hub : ∑ y ∈ A, err11 y ≤ A.card * ((7225/10000 : ℝ) / (3*M11)) := by
    calc
      _ ≤ ∑ y ∈ A, exp (-L11 y) / (3*M11) :=
        sum_le_sum fun y hy => errBound11 y (hp y (mem_filter.mp hy).1)
      _ ≤ _ := by
        rw [← sum_div, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (avg11 S hs hp hperm) (by unfold M11; positivity)
  change 3^A.card < 2^B.card ∧
    2^B.card * 3149150839155122112940000000^A.card ≤ 9447452517465366338820722533^A.card
  constructor
  · have h : (3:ℝ)^A.card < 2^B.card := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      linarith
    exact_mod_cast h
  · have h : (2:ℝ)^B.card * 3149150839155122112940000000^A.card ≤
        9447452517465366338820722533^A.card := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
      linarith only [hbal, hub, mul_le_mul_of_nonneg_left constant11 (Nat.cast_nonneg (α := ℝ) A.card)]
    exact_mod_cast h
