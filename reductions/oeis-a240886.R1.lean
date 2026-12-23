import OMAStatements.S_oeis_a240886

namespace OMA.R_oeis_a240886_R1

open Finset OMA.S_oeis_a240886

def H1 : Prop := ∀ prime : ℕ, prime < 2^24 →
  (prime ∈ S ↔ prime ∈ ({23,31,47,59,695689,698471,883517,992609,992737,993037,1314239,1324361,
    1324571,1326511,1327289,1766291,3174029} : Set ℕ))

def H2 : Prop := ∀ octave part : ℕ, 16 ≤ octave → part < 256 → (256+part)*2^octave < 3^1760 →
  digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave

def H3 : Prop := ∀ number : ℕ, 60184 ≤ number →
  (number.primeCounting : ℝ)*(Real.log (number : ℝ)-11/10) ≤ (number : ℝ)

theorem digit_append (number digit : ℕ) (small : digit < 3) :
    (Nat.digits 3 (digit+3*number)).sum = digit+(Nat.digits 3 number).sum := by
  by_cases both : digit=0 ∧ number=0
  · simp [both.1,both.2]
  · rw [Nat.digits_add 3 (by decide) digit number small (by tauto),List.sum_cons]

private theorem triples (weight : ℕ → ℚ) (count : ℕ) :
    ∑ index ∈ range (3*count), weight index =
    ∑ index ∈ range count, (weight (0+3*index)+weight (1+3*index)+weight (2+3*index)) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Nat.mul_succ]
    simp only [sum_range_succ,ih,zero_add]
    rw [Nat.add_comm 1 (3*count),Nat.add_comm 2 (3*count)]; ring

theorem digit_moment (rate : ℚ) (width : ℕ) :
    ∑ number ∈ range (3^width), rate^(Nat.digits 3 number).sum = (1+rate+rate^2)^width := by
  induction width with
  | zero => simp
  | succ width ih =>
    rw [pow_succ' 3 width,triples]
    calc
      _ = ∑ index ∈ range (3^width), (1+rate+rate^2)*rate^(Nat.digits 3 index).sum := by
        apply sum_congr rfl; intro index _
        rw [digit_append index 0 (by decide),digit_append index 1 (by decide),digit_append index 2 (by decide)]
        simp only [zero_add,pow_add,pow_one]; ring
      _ = _ := by rw [← mul_sum,ih]; exact (pow_succ' (1+rate+rate^2) width).symm

private theorem bernoulli (extra : ℕ) : 1+(extra : ℚ)/7 ≤ (8/7 : ℚ)^extra := by
  induction extra with
  | zero => norm_num
  | succ extra ih =>
    rw [pow_succ]; push_cast
    nlinarith only [mul_le_mul_of_nonneg_right ih (show (0:ℚ)≤8/7 by norm_num),Nat.cast_nonneg (α := ℚ) extra]

private theorem linear_bound (value cutoff : ℕ) :
    (value : ℚ) ≤ cutoff + (7/(8/7 : ℚ)^cutoff)*(8/7 : ℚ)^value := by
  by_cases below : value ≤ cutoff
  · exact (show (value : ℚ) ≤ cutoff by exact_mod_cast below).trans (le_add_of_nonneg_right (by positivity))
  · obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge below)
    push_cast; rw [pow_add]
    have positive : (8/7 : ℚ)^cutoff ≠ 0 := by positivity
    field_simp [positive]; linarith only [bernoulli extra]

private theorem exponential_tail {width : ℕ} (wide : 1760 ≤ width) :
    (169/168 : ℚ)^width/(8/7 : ℚ)^(width/11) < 1/8085 := by
  let blocks := width/11
  let rest := width%11
  have split : width=11*blocks+rest := by dsimp [blocks,rest]; omega
  have blockbound : (169/168 : ℚ)^11/(8/7) ≤ 15/16 := by norm_num
  have rembound : (169/168 : ℚ)^rest ≤ 2 := by
    calc _ ≤ (169/168 : ℚ)^10 := pow_le_pow_right₀ (by norm_num) (by dsimp [rest]; omega)
         _ ≤ 2 := by norm_num
  have enough : 160 ≤ blocks := by dsimp [blocks]; omega
  change (169/168 : ℚ)^width/(8/7 : ℚ)^blocks < _
  calc
    _ = ((169/168 : ℚ)^11/(8/7))^blocks * (169/168 : ℚ)^rest := by
      nth_rw 1 [split]; rw [pow_add,pow_mul,div_pow ((169/168 : ℚ)^11) (8/7 : ℚ) blocks]; ring
    _ ≤ (15/16 : ℚ)^blocks*2 := mul_le_mul (pow_le_pow_left₀ (by norm_num) blockbound _) rembound (by positivity) (by positivity)
    _ ≤ (15/16 : ℚ)^160*2 := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (a := (15/16:ℚ)) (by norm_num) (by norm_num) enough) (by norm_num)
    _ < _ := by norm_num

theorem weighted_upper {number width : ℕ} (upper : number ≤ 3^width) :
    (digitSumPrimesBelow number : ℚ) ≤ ((range number).filter Nat.Prime).card*(width+width/11 : ℕ) +
    (7/(8/7 : ℚ)^(width+width/11))*(1+8/7+(8/7)^2)^width := by
  let primes := (range number).filter Nat.Prime
  let cutoff := width+width/11
  have bounds := Finset.sum_le_sum (s := primes) (fun index _ => linear_bound (Nat.digits 3 index).sum cutoff)
  have inside : primes ⊆ range (3^width) := (filter_subset _ _).trans (range_mono upper)
  have moment := Finset.sum_le_sum_of_subset_of_nonneg (f := fun index => (8/7 : ℚ)^(Nat.digits 3 index).sum) inside (fun _ _ _ => by positivity)
  rw [digit_moment] at moment
  rw [sum_add_distrib,sum_const,← mul_sum,nsmul_eq_mul] at bounds
  unfold digitSumPrimesBelow; rw [Nat.cast_sum]
  exact bounds.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left moment (show (0:ℚ) ≤ 7/(8/7 : ℚ)^cutoff by positivity)))

theorem digit_sum_lt_of_count {number width : ℕ} (wide : 1760 ≤ width)
    (lower : 3^(width-1) ≤ number) (upper : number ≤ 3^width)
    (count : 35*width*((range number).filter Nat.Prime).card ≤ 32*number) : digitSumPrimesBelow number < number := by
  have normalized : (7/(8/7 : ℚ)^(width+width/11))*(1+8/7+(8/7)^2)^width =
      7*(3 : ℚ)^width*((169/168 : ℚ)^width/(8/7 : ℚ)^(width/11)) := by
    rw [show (1+8/7+(8/7)^2 : ℚ)=3*(8/7)*(169/168) by norm_num,pow_add,mul_pow,mul_pow]
    field_simp
  have scale : (3:ℚ)^width ≤ 3*(number:ℚ) := by
    have low : (3:ℚ)^(width-1) ≤ number := by exact_mod_cast lower
    calc _ = 3*(3:ℚ)^(width-1) := by nth_rw 1 [show width=width-1+1 by omega]; rw [pow_succ']
         _ ≤ _ := by gcongr
  have tail := mul_lt_mul_of_pos_left (exponential_tail wide) (show (0:ℚ)<7*3^width by positivity)
  let cardinality := ((range number).filter Nat.Prime).card
  have cardbound : 35*(width : ℚ)*cardinality ≤ 32*(number : ℚ) := by exact_mod_cast count
  have cutbound : 11*((width+width/11 : ℕ) : ℚ) ≤ 12*(width : ℚ) := by exact_mod_cast (show 11*(width+width/11) ≤ 12*width by omega)
  have bulk := mul_le_mul_of_nonneg_left cutbound (Nat.cast_nonneg (α := ℚ) cardinality)
  have most := weighted_upper upper
  rw [normalized] at most
  change (digitSumPrimesBelow number : ℚ) ≤ (cardinality : ℚ)*((width+width/11 : ℕ) : ℚ) + _ at most
  exact_mod_cast (show (digitSumPrimesBelow number : ℚ) < number by linarith only [most,tail,scale,bulk,cardbound])

theorem digit_sum_lt_large (primeEstimate : H3) {number : ℕ} (huge : 3^1760 ≤ number) :
    digitSumPrimesBelow number < number := by
  let width := Nat.log 3 number+1
  have upper : number < 3^width := Nat.lt_pow_succ_log_self (by decide) number
  have wide : 1760 ≤ width := by
    by_contra short
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show width ≤ 1760 by omega)
    omega
  have npos : 0 < number := (show 0 < 3^1760 by positivity).trans_le huge
  have lower : 3^(width-1) ≤ number := by simpa [width] using Nat.pow_log_le_self 3 npos.ne'
  have low : 60184 ≤ number := (show 60184 ≤ 3^11 by decide).trans ((Nat.pow_le_pow_right (by decide) (show 11 ≤ width-1 by omega)).trans lower)
  apply digit_sum_lt_of_count wide lower upper.le
  have logbound := Real.log_le_log (show (0:ℝ) < 3^(width-1) by positivity) (show (3:ℝ)^(width-1) ≤ number by exact_mod_cast lower)
  rw [Real.log_pow,Nat.cast_sub (show 1 ≤ width by omega),Nat.cast_one] at logbound
  have wreal : (1760:ℝ) ≤ width := by exact_mod_cast wide
  have scaled := mul_le_mul_of_nonneg_left Real.log_three_gt_d9.le (show (0:ℝ) ≤ width-1 by linarith only [wreal])
  have scale : (35/32:ℝ)*width ≤ Real.log (number:ℝ)-11/10 := by linarith only [logbound,scaled,wreal]
  have card_bound : ((range number).filter Nat.Prime).card ≤ number.primeCounting := by
    change number.primesBelow.card ≤ number.primeCounting
    rw [Nat.primesBelow_card_eq_primeCounting']; exact Nat.monotone_primeCounting' (Nat.le_succ number)
  have result : (((range number).filter Nat.Prime).card : ℝ)*((35/32:ℝ)*width) ≤ number :=
    (mul_le_mul (by exact_mod_cast card_bound) scale (by positivity) (Nat.cast_nonneg number.primeCounting)).trans (primeEstimate number low)
  exact_mod_cast (show (35:ℝ)*width*((range number).filter Nat.Prime).card ≤ 32*number by linarith only [result])

private theorem increasing : Monotone digitSumPrimesBelow := by
  intro smaller larger order
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun value member => Finset.mem_filter.mpr
    ⟨Finset.range_mono order (Finset.mem_filter.mp member).1,(Finset.mem_filter.mp member).2⟩) (fun _ _ _ => Nat.zero_le _)

theorem digit_sum_lt_middle (blocks : H2) {number : ℕ} (above : 2^24 ≤ number) (below : number < 3^1760) :
    digitSumPrimesBelow number < number := by
  have npos : 0 < number := (by decide : 0 < 2^24).trans_le above
  have biglog : 24 ≤ Nat.log 2 number := (Nat.le_log_iff_pow_le (by decide) npos.ne').mpr above
  let octave := Nat.log 2 number-8
  let unit := 2^octave
  have widthpos : 0 < unit := by dsimp [unit]; positivity
  have same : 2^(Nat.log 2 number)=256*unit := by
    have eq : Nat.log 2 number=8+octave := by dsimp [octave]; omega
    nth_rw 1 [eq]; rw [pow_add]; rfl
  have bottom := Nat.pow_log_le_self 2 npos.ne'
  have top := Nat.lt_pow_succ_log_self (by decide : 1 < 2) number
  rw [same] at bottom
  rw [pow_succ,same] at top
  let quotient := number/unit
  have first : 256 ≤ quotient := (Nat.le_div_iff_mul_le widthpos).mpr bottom
  have last : quotient < 512 := (Nat.div_lt_iff_lt_mul widthpos).mpr (by nlinarith only [top])
  let part := quotient-256
  have left : (256+part)*unit ≤ number := by
    rw [show 256+part=quotient by dsimp [part];omega]
    exact Nat.div_mul_le_self _ _
  have right : number < (257+part)*unit := by
    rw [show 257+part=quotient+1 by dsimp [part];omega]
    exact (Nat.div_lt_iff_lt_mul widthpos).mp (Nat.lt_succ_self _)
  have step := blocks octave part (by dsimp [octave]; omega) (by dsimp [part]; omega) (left.trans_lt below)
  exact (increasing right.le).trans_lt (step.trans_le left)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a240886.main := by
  intro finitePrefix middle primeEstimate
  ext number
  by_cases small : number < 2^24
  · exact finitePrefix number small
  · have deficit : digitSumPrimesBelow number < number := by
      by_cases huge : 3^1760 ≤ number
      · exact digit_sum_lt_large primeEstimate huge
      · exact digit_sum_lt_middle middle (by omega) (by omega)
    constructor
    · rintro ⟨_,hit⟩; omega
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; omega

end OMA.R_oeis_a240886_R1
