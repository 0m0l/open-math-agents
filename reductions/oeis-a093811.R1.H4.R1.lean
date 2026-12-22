import OMAReductions.R_oeis_a093811_R1

namespace OMA.R_oeis_a093811_R1_H4_R1

open OMA.S_oeis_a093811 Finset Filter
open scoped Topology

set_option maxHeartbeats 4000000 in
private theorem cutoffTail {number places : ℕ} (lower : 10 ^ (places - 1) ≤ number)
    (upper : number < 10 ^ places) (cut : ℕ) :
    176 * 9 ^ cut * (∑ divisor ∈ number.divisors.filter (fun divisor => 10 ^ cut ≤ number / divisor),
      (Nat.digits 10 divisor).prod) ≤ 50625 * 5 ^ cut * 9 ^ places := by
  let weight (value : ℕ) : ℕ := (Nat.digits 10 value).prod

  let mass (size : ℕ) : ℕ := ∑ value ∈ Finset.range size, weight value

  let band (value decade : ℕ) : Finset ℕ :=
    value.divisors.filter fun divisor => 10^decade ≤ value / divisor ∧ value / divisor < 10^(decade+1)

  have prefix_weight (tail value : ℕ) : weight value ≤ 9^tail * weight (value / 10^tail) := by
    induction tail generalizing value with
    | zero => simp
    | succ tail ih =>
      have one : weight value ≤ 9 * weight (value/10) := by
        cases value with
        | zero => decide
        | succ value =>
          dsimp only [weight]
          rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) (Nat.succ_pos value), List.prod_cons]
          exact Nat.mul_le_mul_right _ (by omega)
      calc
        weight value ≤ 9 * weight (value/10) := one
        _ ≤ 9 * (9^tail * weight ((value/10)/10^tail)) := Nat.mul_le_mul_left 9 (ih _)
        _ = _ := by rw [Nat.div_div_eq_div_mul, pow_succ, pow_succ]; ac_rfl

  have block_mass (head : ℕ) (hp : 0 < head) :
      (∑ digit ∈ Finset.range 10, weight (10*head+digit)) = 45*weight head := by
    calc
      _ = ∑ digit ∈ Finset.range 10, digit * weight head := by
        apply Finset.sum_congr rfl
        intro digit hd
        dsimp only [weight]
        rw [Nat.add_comm, Nat.digits_add 10 (by decide) digit head (Finset.mem_range.mp hd)
          (Or.inr (ne_of_gt hp)), List.prod_cons]
      _ = _ := by rw [← Finset.sum_mul]; norm_num [Finset.sum_range_succ]

  have mass_ten (size : ℕ) (hs : 0 < size) : mass (10*size) = 45*mass size+1 := by
    induction size with
    | zero => omega
    | succ size ih =>
      cases size with
      | zero => decide
      | succ prev =>
        have hi := ih (Nat.succ_pos prev)
        dsimp only [mass] at hi ⊢
        rw [show 10*(prev+1+1) = 10*(prev+1)+10 by ring, Finset.sum_range_add,
          block_mass _ (Nat.succ_pos prev), hi, Finset.sum_range_succ (f := weight) (prev+1)]
        ring

  have mass_power (width : ℕ) : 44 * mass (10^width) + 1 = 45^(width+1) := by
    induction width with
    | zero => decide
    | succ width ih =>
      rw [pow_succ (10 : ℕ), Nat.mul_comm (10^width) 10, mass_ten _ (by positivity), pow_succ (45 : ℕ)]
      omega

  have separation {value first second firstIndex secondIndex ceiling step : ℕ}
      (hf : first*firstIndex = value) (hs : second*secondIndex = value) (hpos : 0 < firstIndex)
      (horder : first < second) (hi : firstIndex ≤ ceiling) (hj : secondIndex ≤ ceiling)
      (hstep : step * (ceiling*ceiling) ≤ value) : first+step ≤ second := by
    have hrev : secondIndex < firstIndex := by
      by_contra! hn
      have hlt := Nat.mul_lt_mul_of_pos_right horder hpos
      have hle := Nat.mul_le_mul_left second hn
      omega
    obtain ⟨gap, he⟩ := Nat.exists_eq_add_of_le horder.le
    rw [he] at hs ⊢
    have hle := Nat.mul_le_mul_left first (show secondIndex+1 ≤ firstIndex by omega)
    have hfg : first ≤ gap*secondIndex := by nlinarith only [hle,hf,hs]
    have hbound : value ≤ gap * (ceiling * ceiling) := calc
      value = first * firstIndex := hf.symm
      _ ≤ (gap * secondIndex) * firstIndex := Nat.mul_le_mul_right _ hfg
      _ ≤ (gap * ceiling) * ceiling := Nat.mul_le_mul (Nat.mul_le_mul_left gap hj) hi
      _ = _ := by ring
    have hg : step ≤ gap := by
      by_contra! bad
      have bp : 0 < ceiling := by omega
      have := Nat.mul_lt_mul_of_pos_right bad (show 0 < ceiling*ceiling by positivity)
      omega
    omega

  have band_prefix_mass {value decade tail width : ℕ}
      (hsize : value < 10^(tail+width) * 10^decade)
      (hsep : tail = 0 ∨ 10^tail * (10^(decade+1)*10^(decade+1)) ≤ value) :
      (∑ divisor ∈ band value decade, weight divisor) ≤ 9^tail * mass (10^width) := by
    let digits := fun divisor : ℕ => divisor / 10^tail
    have facts {divisor : ℕ} (hd : divisor ∈ band value decade) :
        divisor*(value/divisor) = value ∧ 10^decade ≤ value/divisor ∧ value/divisor < 10^(decade+1) := by
      obtain ⟨hm, hl, hh⟩ := Finset.mem_filter.mp hd
      exact ⟨Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm), hl, hh⟩
    have hrange : (band value decade).image digits ⊆ Finset.range (10^width) := by
      intro block hb
      obtain ⟨divisor, hd, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨he, hlo, _⟩ := facts hd
      apply Finset.mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (10 : ℕ)^tail)).mpr
      by_contra! hbad
      have hh := Nat.mul_le_mul hbad hlo
      rw [he] at hh
      rw [pow_add, Nat.mul_comm (10^tail) (10^width)] at hsize
      omega
    have strictly {first second : ℕ} (hf : first ∈ band value decade) (hs : second ∈ band value decade)
        (hlt : first < second) : digits first < digits second := by
      rcases hsep with hz | hspacing
      · simpa [digits,hz] using hlt
      · obtain ⟨hef, hlf, hhf⟩ := facts hf
        obtain ⟨hes, _, hhs⟩ := facts hs
        have hpos : 0 < value/first := lt_of_lt_of_le (by positivity : 0 < (10 : ℕ)^decade) hlf
        have hg := separation hef hes hpos hlt hhf.le hhs.le hspacing
        have he := Nat.div_le_div_right (c := 10^tail) hg
        rw [Nat.add_div_right _ (by positivity)] at he
        exact he
    have hinj : Set.InjOn digits (↑(band value decade) : Set ℕ) := by
      intro first hf second hs he
      rcases lt_trichotomy first second with hlt | hsame | hgt
      · exact ((strictly hf hs hlt).ne he).elim
      · exact hsame
      · exact ((strictly hs hf hgt).ne he.symm).elim
    calc
      _ ≤ ∑ divisor ∈ band value decade, 9^tail * weight (digits divisor) :=
        Finset.sum_le_sum fun divisor _ => prefix_weight tail divisor
      _ = 9^tail * ∑ divisor ∈ band value decade, weight (digits divisor) := (Finset.mul_sum ..).symm
      _ = 9^tail * ∑ block ∈ (band value decade).image digits, weight block := by rw [Finset.sum_image hinj]
      _ ≤ 9^tail * mass (10^width) := Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset hrange)

  let bandWeight (value decade : ℕ) : ℕ := ∑ divisor ∈ band value decade, weight divisor

  let tailWeight (value decade : ℕ) : ℕ :=
    ∑ divisor ∈ value.divisors.filter (fun divisor => 10^decade ≤ value/divisor), weight divisor

  have scale_mass {value decade tail width : ℕ}
      (hb : bandWeight value decade ≤ 9^tail * mass (10^width)) :
      44*9^decade*bandWeight value decade ≤ 9^decade*9^tail*45^(width+1) := by
    have hm := mass_power width
    calc
      _ ≤ 44*9^decade*(9^tail*mass (10^width)) := Nat.mul_le_mul_left _ hb
      _ = 9^decade*9^tail*(44*mass (10^width)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

  have band_geometric {value width : ℕ} (hlo : 10^(width-1) ≤ value) (hhi : value < 10^width)
      (decade : ℕ) : 44*9^decade*bandWeight value decade ≤ 5625*5^decade*9^width := by
    by_cases hwide : 2*decade+3 ≤ width
    · obtain ⟨tail, ht⟩ := Nat.exists_eq_add_of_le hwide
      have size : value < 10^(tail+(decade+3))*10^decade := by
        rw [← pow_add, show tail+(decade+3)+decade=width by omega]; exact hhi
      have sep : 10^tail*(10^(decade+1)*10^(decade+1)) ≤ value := by
        rw [← pow_add, ← pow_add, show tail+(decade+1+(decade+1))=width-1 by omega]; exact hlo
      calc
        _ ≤ 9^decade*9^tail*45^(decade+3+1) := scale_mass (band_prefix_mass size (Or.inr sep))
        _ = _ := by
          rw [show width = decade+decade+tail+3 by omega, show (45 : ℕ) = 5*9 by decide]
          simp only [pow_add,mul_pow]; ring
    · by_cases hj : decade ≤ width
      · obtain ⟨extra, he⟩ := Nat.exists_eq_add_of_le hj
        have size : value < 10^(0+extra)*10^decade := by
          rw [← pow_add, show 0+extra+decade=width by omega]; exact hhi
        have hpow : (5 : ℕ)^extra ≤ 5^(decade+3) := Nat.pow_le_pow_right (by decide) (by omega)
        calc
          _ ≤ 9^decade*9^0*45^(extra+1) := scale_mass (band_prefix_mass size (Or.inl rfl))
          _ = 45*5^extra*9^width := by rw [he, show (45 : ℕ)=5*9 by decide]; simp only [pow_add,mul_pow]; ring
          _ ≤ 45*5^(decade+3)*9^width := by gcongr
          _ = _ := by rw [pow_add]; ring
      · have hemp : band value decade = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro divisor hd
          have hq := (Finset.mem_filter.mp hd).2.1
          have hbig : (10 : ℕ)^width ≤ 10^decade := Nat.pow_le_pow_right (by decide) (by omega)
          have hsmall := Nat.div_le_self value divisor
          omega
        simp [bandWeight, hemp]

  have tail_split (value decade : ℕ) :
      tailWeight value decade = bandWeight value decade + tailWeight value (decade+1) := by
    let remaining := value.divisors.filter fun divisor => 10^decade ≤ value/divisor
    have lesser : remaining.filter (fun divisor => value/divisor < 10^(decade+1)) = band value decade := by
      ext divisor; simp [remaining,band,and_assoc]
    have larger : remaining.filter (fun divisor => ¬ value/divisor < 10^(decade+1)) =
        value.divisors.filter (fun divisor => 10^(decade+1) ≤ value/divisor) := by
      have hg : (10 : ℕ)^decade ≤ 10^(decade+1) := Nat.pow_le_pow_right (by decide) (by omega)
      ext divisor; simp only [remaining,Finset.mem_filter,not_lt]; constructor <;> intro h
      · exact ⟨h.1.1,h.2⟩
      · exact ⟨⟨h.1,le_trans hg h.2⟩,h.2⟩
    dsimp only [tailWeight, bandWeight]
    change (∑ divisor ∈ remaining, weight divisor) = _
    rw [← Finset.sum_filter_add_sum_filter_not remaining (fun divisor => value/divisor < 10^(decade+1)) weight,
      lesser,larger]

  have uniform_tail {value width : ℕ} (hlo : 10^(width-1) ≤ value) (hhi : value < 10^width)
      (decade : ℕ) : 176*9^decade*tailWeight value decade ≤ 50625*5^decade*9^width := by
    have induct (depth start : ℕ) (hcover : width ≤ start+depth) :
        176*9^start*tailWeight value start ≤ 50625*5^start*9^width := by
      induction depth generalizing start with
      | zero =>
        have high : (10 : ℕ)^width ≤ 10^start := Nat.pow_le_pow_right (by decide) (by omega)
        have empty : value.divisors.filter (fun divisor => 10^start ≤ value/divisor) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro divisor hd
          have lower := (Finset.mem_filter.mp hd).2
          have upper := Nat.div_le_self value divisor
          omega
        simp [tailWeight, empty]
      | succ depth ih =>
        have rest := ih (start+1) (by omega)
        have head := band_geometric hlo hhi start
        rw [pow_succ (9 : ℕ),pow_succ (5 : ℕ)] at rest
        rw [tail_split value start]
        nlinarith only [head, rest]
    exact induct width decade (by omega)
  exact uniform_tail lower upper cut

private theorem normalizedTail (number cut : ℕ) (positive : 0 < number) :
    ((∑ divisor ∈ number.divisors.filter (fun divisor => 10 ^ cut ≤ number / divisor),
      (Nat.digits 10 divisor).prod : ℕ) : ℝ) / (9 : ℝ) ^ Real.logb 10 number ≤
      (455625 / 176 : ℝ) * (5 / 9 : ℝ) ^ cut := by
  let places := Nat.log 10 number
  let leftover : ℕ := ∑ divisor ∈ number.divisors.filter (fun divisor => 10 ^ cut ≤ number / divisor),
    (Nat.digits 10 divisor).prod
  let scale : ℝ := (9 : ℝ) ^ Real.logb 10 number
  change (leftover : ℝ) / scale ≤ _
  have lower : 10 ^ places ≤ number := Nat.pow_log_le_self 10 positive.ne'
  have upper : number < 10 ^ (places + 1) := Nat.lt_pow_succ_log_self (by decide) number
  have raw : 176 * 9 ^ cut * leftover ≤ 50625 * 5 ^ cut * 9 ^ (places + 1) :=
    cutoffTail (places := places + 1) (by simpa only [Nat.add_sub_cancel] using lower) upper cut
  have realRaw : 176 * (9 : ℝ) ^ cut * leftover ≤ 50625 * (5 : ℝ) ^ cut * 9 ^ (places + 1) := by
    exact_mod_cast raw
  have expLower : (places : ℝ) ≤ Real.logb 10 number := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 10) (by exact_mod_cast positive)).2
    rw [Real.rpow_natCast]
    exact_mod_cast lower
  have weightLower : (9 : ℝ) ^ places ≤ scale := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) expLower
  have scaled : 176 * (9 : ℝ) ^ cut * leftover ≤ 455625 * (5 : ℝ) ^ cut * scale := calc
    _ ≤ 50625 * (5 : ℝ) ^ cut * 9 ^ (places + 1) := realRaw
    _ = 455625 * (5 : ℝ) ^ cut * 9 ^ places := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left weightLower (by positivity)
  have scalePos : 0 < scale := Real.rpow_pos_of_pos (by norm_num) _
  apply (div_le_iff₀ scalePos).2
  rw [div_pow, show (455625 / 176 : ℝ) * (5 ^ cut / 9 ^ cut) * scale =
      455625 * 5 ^ cut * scale / (176 * 9 ^ cut) by field_simp]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 176 * 9 ^ cut)).2
  linarith only [scaled]

private theorem finiteHead (number cut : ℕ) (positive : number ≠ 0) :
    (∑ divisor ∈ number.divisors.filter (fun divisor => number / divisor < 10 ^ cut),
      (Nat.digits 10 divisor).prod) =
    ∑ cofactor ∈ (range (10 ^ cut)).filter (fun cofactor => 0 < cofactor ∧ cofactor ∣ number),
      (Nat.digits 10 (number / cofactor)).prod := by
  have same : number.divisors.filter (fun cofactor => cofactor < 10 ^ cut) =
      (range (10 ^ cut)).filter (fun cofactor => 0 < cofactor ∧ cofactor ∣ number) := by
    ext cofactor
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨member, small⟩
      exact ⟨small, Nat.pos_of_mem_divisors member, Nat.dvd_of_mem_divisors member⟩
    · rintro ⟨small, _, divides⟩
      exact ⟨Nat.mem_divisors.mpr ⟨divides, positive⟩, small⟩
  rw [← same, sum_filter, sum_filter]
  let term := fun cofactor => if cofactor < 10 ^ cut then (Nat.digits 10 (number / cofactor)).prod else 0
  calc
    _ = ∑ divisor ∈ number.divisors, term (number / divisor) := by
      apply sum_congr rfl
      intro divisor member
      simp only [term, Nat.div_div_self (Nat.dvd_of_mem_divisors member) positive]
    _ = _ := Nat.sum_div_divisors number term

def H1 : Prop := ∀ cut : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ number : ℕ in atTop, recordAt number → Even number →
  ((∑ cofactor ∈ (range (10 ^ cut)).filter (fun cofactor => 0 < cofactor ∧ cofactor ∣ number),
    (Nat.digits 10 (number / cofactor)).prod : ℕ) : ℝ) / (9 : ℝ) ^ Real.logb 10 number ≤ 4 / 3 + ε

def H2 : Prop := ∀ cut : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ number : ℕ in atTop, recordAt number → Odd number →
  ((∑ cofactor ∈ (range (10 ^ cut)).filter (fun cofactor => 0 < cofactor ∧ cofactor ∣ number),
    (Nat.digits 10 (number / cofactor)).prod : ℕ) : ℝ) / (9 : ℝ) ^ Real.logb 10 number ≤ 4 / 3 + ε

theorem main : H1 → H2 → OMA.R_oeis_a093811_R1.H4 := by
  intro evenBound oddBound ε positive
  have limit : Tendsto (fun cut : ℕ => (455625 / 176 : ℝ) * (5 / 9 : ℝ) ^ cut) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (455625 / 176 : ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 5 / 9) (by norm_num))
  have halfPos : 0 < ε / 2 := by linarith
  obtain ⟨cut, small⟩ := (limit.eventually (gt_mem_nhds halfPos)).exists
  filter_upwards [evenBound cut (ε / 2) halfPos, oddBound cut (ε / 2) halfPos,
    eventually_gt_atTop (0 : ℕ)] with number heven hodd numberPos
  intro record
  let headSum : ℕ := ∑ cofactor ∈ (range (10 ^ cut)).filter (fun cofactor => 0 < cofactor ∧ cofactor ∣ number),
    (Nat.digits 10 (number / cofactor)).prod
  let tailSum : ℕ := ∑ divisor ∈ number.divisors.filter (fun divisor => 10 ^ cut ≤ number / divisor),
    (Nat.digits 10 divisor).prod
  let scale : ℝ := (9 : ℝ) ^ Real.logb 10 number
  have headBound : (headSum : ℝ) / scale ≤ 4 / 3 + ε / 2 := by
    rcases Nat.even_or_odd number with even | odd
    · exact heven record even
    · exact hodd record odd
  have total : digitProductSum number = headSum + tailSum := by
    have split := sum_filter_add_sum_filter_not number.divisors (fun divisor => number / divisor < 10 ^ cut)
      (fun divisor => (Nat.digits 10 divisor).prod)
    rw [finiteHead number cut numberPos.ne'] at split
    simpa only [digitProductSum, headSum, tailSum, not_lt] using split.symm
  have tailBound : (tailSum : ℝ) / scale ≤ (455625 / 176 : ℝ) * (5 / 9 : ℝ) ^ cut :=
    normalizedTail number cut numberPos
  change (455625 / 176 : ℝ) * (5 / 9 : ℝ) ^ cut < ε / 2 at small
  change (digitProductSum number : ℝ) / scale ≤ 4 / 3 + ε
  rw [total, Nat.cast_add, add_div]
  linarith only [headBound, tailBound, small]

end OMA.R_oeis_a093811_R1_H4_R1
