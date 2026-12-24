import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R3
-- Credit: @longvvy

/-!
For E the pentagonal series over F₂, the form in question is
X^21 (E^63)(X^8). Certify a binary prefix B of E^63 by checking
E B = E(X^64) modulo X^8192, then count bits in dyadic prefixes.
-/

open PowerSeries Finset
open OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R3.PartitionTransfer

namespace ParityBound

abbrev Series := PowerSeries (ZMod 2)

noncomputable def unpack (a : ℕ) : Series :=
  PowerSeries.mk fun i => if a.testBit i then 1 else 0

lemma bit_coeff (a i : ℕ) : coeff i (unpack a) = if a.testBit i then 1 else 0 :=
  coeff_mk _ _

lemma unpack_zero : unpack 0 = 0 := by
  ext i
  simp [bit_coeff]

lemma unpack_one : unpack 1 = 1 := by
  ext i
  rw [bit_coeff, coeff_one, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi : i = 0
  · simp [hi]
  · have h : 1 < (2:ℕ)^i := one_lt_pow₀ (by decide) hi
    simp [Nat.div_eq_of_lt h, hi]

lemma unpack_xor (a b : ℕ) : unpack (a ^^^ b) = unpack a + unpack b := by
  ext i
  rw [map_add, bit_coeff, bit_coeff, bit_coeff, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

lemma unpack_shift (a e : ℕ) : unpack (a <<< e) = X^e * unpack a := by
  ext i
  rw [coeff_X_pow_mul', bit_coeff, bit_coeff, Nat.testBit_shiftLeft]
  by_cases h : e ≤ i <;> simp [h]

def mix (a d r : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => mix a d r i ^^^ (a <<< (d * pentagonal ((i : ℤ) - r)))

noncomputable def block (r n : ℕ) : Series :=
  ∑ i ∈ range n, X ^ pentagonal ((i : ℤ) - r)

lemma mix_spec (a d r n : ℕ) (hd : d ≠ 0) :
    unpack (mix a d r n) = expand d hd (block r n) * unpack a := by
  induction n with
  | zero => simp [mix, block, unpack_zero]
  | succ i ih =>
    have h : block r (i+1) = block r i + X ^ pentagonal ((i : ℤ) - r) :=
      sum_range_succ _ _
    rw [mix, unpack_xor, ih, unpack_shift, h, map_add, map_pow, expand_X, ← pow_mul, add_mul]

noncomputable def E : Series := pentagonalSeries (ZMod 2)

lemma pent_coeff (z : ℤ) : coeff (pentagonal z) E = 1 := by
  rw [E, coeff_pentagonalSeries_pentagonal]
  have h : -(1 : ZMod 2) = 1 := by decide
  rcases Int.units_eq_one_or (Int.negOnePow z) with hz | hz <;> simp [hz, h]

lemma block_spec (r n : ℕ) (hn : n ≤ r^2) :
    (X : Series)^n ∣ block r (2*r+1) - E := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, sub_eq_zero, block, map_sum]
  by_cases h : m ∈ Set.range pentagonal
  · obtain ⟨z, rfl⟩ := h
    have hsq : z^2 < (r:ℤ)^2 :=
      (z_square z).trans_lt (by exact_mod_cast (hm.trans_le hn))
    have hlo : -(r:ℤ) < z := by
      by_contra! hz
      nlinarith
    have hhi : z < r := by
      by_contra! hz
      nlinarith
    let j := (z+r).toNat
    have hj : (j:ℤ) - r = z := by dsimp [j]; omega
    rw [sum_eq_single_of_mem j (mem_range.mpr (by dsimp [j]; omega)), hj,
      coeff_X_pow, if_pos rfl, pent_coeff]
    intro i _ hi
    rw [coeff_X_pow, if_neg]
    intro heq
    have := pentagonal_injective heq
    omega
  · rw [E, coeff_pentagonalSeries_eq_zero _ h]
    apply sum_eq_zero
    intro i _
    rw [coeff_X_pow, if_neg]
    exact fun heq => h ⟨_, heq.symm⟩

-- A proposed coefficient vector, in little-endian bit order.
def word : ℕ := 0x846e184b5f69d922198113c5301711938d25b23451f302393b26821bc63b21f5aa7311766a35b51604812299b56199a2751a1efd807272cf356215e7d790d13f8691211e1d2712b3f20ba33bb3d6462935932e183114b47e803563318038d2bfe214597203b339938ab217117b3f43c31e093d43705bdfe4a8d4f5910b35a91295578d70f36b2267b13cb89ba97a1b892607194bde3062f32578b4889f73037b0a24d50740e3875692d619d376a9135536b05759668a7bb40771e3a07a221e790d32230e9722e347f2118861d089e9737b39d116301733a84116fc3183613a4ae5eb70a6321b1117ca1dd48f9b0b55724853387a5f3d765dbd6d1a918951b2159ba657021a9e3ad19e5f89be575f6317355f06a4fb7a69d26e44230b1f6395303715a11a14d01b5b37ed0131239f20f05398fd977c25c53172abf83ab4603c65a3eb321cb182192539123a98143349bb360b79330083421ff9478d356b15f1538575f121cf318a32378224bf0532572a6172c179309d7d79d2303a1421b2fc4a7ae9314711fbcb257660d17774c68a1706bd2c3aa5af5370011120291a1da727101a8f6b7b77b1749ee4339221f814bdaa5d13e8c120739bc2239cbdae27907139124113bcae1f5357131c676eb6f29e614f1e245915a57ff4f5c303e5ea22b847239937131bf30e2d53077a6d4941c197b63a13b7f90201a21af02713f348db747c122d30966d12a3235006d3a11974f38af3f33799a203915ccbb213111171cd0682f2195705211b964e62ee647e13f9f0266c3e0359711e21939fa15136e5b333b82b0e65701b7e0257907f0bf9709a29b55017247b276b9538da4431a706b12389327035e222433071383fcb1701f207e2f20351092afc5f1f85b75318ac053d737872da389036a751662639f30aad85f533a2eb0f595338da3e7d330701099b246daf367317204d34ff640ab5bc5e17e30f9023d3a3b1d47e3a41206313b02b93a2655920f394b7417db07765414294a2990389ef8251f2473c325c132b56f82716011b473817b6f930afa2229530783e23b39a3dc39da358b10be552183b6720661a3a01df207b93110b9b20f71f718917612b45dd626db5331fb820582fd27e046b65b57e9b3361c672b2913da9e3d8dba5d11b174185c7243a43bda15679782239631f12139b81736340f2ffaa3145fbd21a316b97b6b30733ebb3a2479be1305f46f9b3256f0fa0123c2367a331129fd0efbc30d31b3e1930373226d9f3993963b54038d72b7730acf24734a29b134b1134b55034b52e0d3b92bb575fb923917072b7b9c516f8381de03d3891834630373f29c3711134813c232eb9f4977e4213d777d2b32d1bb0635f36039bf853930077b6bd3b46b532be33e665a23f5718fb26b1774d51a2c5276edf133bb791b39e394343b17b1afb219770fb

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma certificate : mix word 1 96 193 % 2^8192 = mix 1 64 12 25 % 2^8192 := by
  decide +kernel

lemma congr_bits (a b n : ℕ) (h : a % 2^n = b % 2^n) :
    (X : Series)^n ∣ unpack a - unpack b := by
  rw [X_pow_dvd_iff]
  intro i hi
  have e := congrArg (fun t : ℕ => t.testBit i) h
  simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and] at e
  rw [map_sub, bit_coeff, bit_coeff, e, sub_self]

lemma convolution : (X : Series)^8192 ∣ E * unpack word - E^64 := by
  have h := congr_bits _ _ _ certificate
  rw [mix_spec _ _ _ _ (by decide), mix_spec _ _ _ _ (by decide),
    expand_one_apply, unpack_one, mul_one] at h
  have h₁ := dvd_mul_of_dvd_left (block_spec 96 8192 (by decide)) (unpack word)
  rw [sub_mul] at h₁
  have h₂ := map_dvd (expand 64 (by decide) (R := ZMod 2)) (block_spec 12 128 (by decide))
  have h64 : E^64 = expand 64 (by decide) E := char_two_expand E 6
  rw [map_pow, expand_X, ← pow_mul, map_sub, ← h64] at h₂
  have hd := dvd_add h h₂
  rw [sub_add_sub_cancel] at hd
  have hh := dvd_sub hd h₁
  rw [sub_sub_sub_cancel_left] at hh
  exact hh

lemma bits_correct (i : ℕ) (hi : i < 8192) :
    coeff i (E^63) = if word.testBit i then 1 else 0 := by
  let P := PowerSeries.mk fun a => (Nat.partitionNumber a : ZMod 2)
  have hp : P * E = 1 := prod_eq_one
  have h := dvd_mul_of_dvd_right convolution P
  rw [show E^64 = E * E^63 from pow_succ' E 63, ← mul_sub, ← mul_assoc, hp, one_mul] at h
  have hh := X_pow_dvd_iff.mp h i hi
  rw [map_sub, sub_eq_zero, bit_coeff] at hh
  exact hh.symm

-- Recursively split the first 2^k bits into equal halves.
def pop : ℕ → ℕ → ℕ
  | 0, a => a % 2
  | k+1, a => pop k a + pop k (a >>> (2^k))

lemma pop_spec (k a : ℕ) :
    pop k a = ((range (2^k)).filter fun i => a.testBit i).card := by
  rw [card_filter]
  induction k generalizing a with
  | zero =>
    simp only [pop, pow_zero, range_one, sum_singleton, Nat.testBit_zero, decide_eq_true_eq]
    split <;> omega
  | succ k ih =>
    rw [pop, ih, ih, pow_succ, mul_two, sum_range_add]
    simp only [Nat.testBit_shiftRight]

lemma form_coeff (i : ℕ) :
    coeff (8*i+21) ((X * E^24)^21) = coeff i (E^63) := by
  have h : (E^63)^8 = expand 8 (by decide) (E^63) := char_two_expand _ 3
  rw [mul_pow, coeff_X_pow_mul, ← pow_mul, show 24*21 = 63*8 by decide, pow_mul,
      h, coeff_expand_mul]

noncomputable def count (y : ℝ) : ℕ :=
  ((range (⌊y⌋₊+1)).filter fun n => coeff n ((X * E^24)^21) ≠ 0).card

lemma lower (y : ℝ) (k : ℕ) (hk : 2^k ≤ 8192) (hy : (↑(8*2^k+13 : ℕ) : ℝ) ≤ y) :
    pop k word ≤ count y := by
  rw [pop_spec]
  apply card_le_card_of_injOn (fun i => 8*i+21)
  · intro i hi
    obtain ⟨hr, hb⟩ := mem_filter.mp hi
    have he := mem_range.mp hr
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_, ?_⟩
    · have := Nat.le_floor hy
      change 8*i+21 < ⌊y⌋₊+1
      omega
    · rw [form_coeff, bits_correct i (he.trans_le hk), if_pos hb]
      exact one_ne_zero
  · intro i _ j _ hij
    dsimp at hij
    omega

open Real

lemma log_bound (y : ℝ) (a b : ℕ) (hy : (3:ℝ)^a ≤ y) (hab : b^8 ≤ a^7) :
    (b:ℝ) ≤ log y ^ (7/8:ℝ) := by
  have he : 1 ≤ log 3 := (le_log_iff_exp_le (by norm_num)).mpr (by linarith [exp_one_lt_d9])
  have ha : (a:ℝ) ≤ log y := by
    calc
      (a:ℝ) ≤ (a:ℝ) * log 3 := le_mul_of_one_le_right (by positivity) he
      _ = log (3^a) := (log_pow _ _).symm
      _ ≤ log y := log_le_log (by positivity) hy
  have hp := (Nat.cast_nonneg (α := ℝ) a).trans ha
  apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (rpow_nonneg hp _)
  rw [← rpow_mul_natCast hp, show (7/8:ℝ) * ↑(8:ℕ) = ↑(7:ℕ) by norm_num, rpow_natCast]
  exact (show (b:ℝ)^8 ≤ (a:ℝ)^7 by exact_mod_cast hab).trans (pow_le_pow_left₀ (by positivity) ha 7)

lemma cover (y : ℝ) (k c : ℕ) (b : ℝ) (hk : 2^k ≤ 8192)
    (hc : pop k word = c) (hlo : (↑(8*2^k+13 : ℕ) : ℝ) ≤ y)
    (hb : 0 < b) (hlog : b ≤ log y ^ (7/8:ℝ)) (hhi : y ≤ (c:ℝ) * (50*b)) :
    y / (50 * log y ^ (7/8:ℝ)) ≤ (count y : ℝ) := by
  have hd := hb.trans_le hlog
  have h := lower y k hk hlo
  rw [hc] at h
  have h' : (c:ℝ) ≤ count y := by exact_mod_cast h
  apply (div_le_iff₀ (by positivity)).mpr
  exact hhi.trans (mul_le_mul h' (mul_le_mul_of_nonneg_left hlog (by norm_num))
    (by positivity) (by positivity))

end ParityBound

open ParityBound Real

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R3.H1 := by
  intro y hy hy'
  have hl : 3 ≤ log y ^ (7/8:ℝ) := by
    simpa using log_bound y 4 3 (by linarith) (by decide)
  rcases le_total y 1037 with hi | ha
  · exact cover y 4 10 3 (by decide) (by decide +kernel) (by norm_num; linarith)
      (by norm_num) hl (by norm_num; linarith)
  rcases le_total y 8205 with hi | hb
  · exact cover y 7 71 3 (by decide) (by decide +kernel) (by norm_num; linarith)
      (by norm_num) hl (by norm_num; linarith)
  rcases le_total y 65549 with hi | hc
  · exact cover y 10 527 3 (by decide) (by decide +kernel) (by norm_num; linarith)
      (by norm_num) hl (by norm_num; linarith)
  have hl' : 6 ≤ log y ^ (7/8:ℝ) := by
    simpa using log_bound y 8 6 (by linarith) (by decide)
  exact cover y 13 3964 6 (by decide) (by decide +kernel) (by norm_num; linarith)
    (by norm_num) hl' (by norm_num; linarith)
