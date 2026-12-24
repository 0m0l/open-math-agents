import OMAStatements.S_three_digit_palindrome_in_some_base_density_one

-- Problem: three-digit-palindrome-in-some-base-density-one
-- Upstream: https://mathoverflow.net/questions/519586
-- Credit: @EugeneDraitsev

/- Matching outer digits makes n(1/b - 1/b³) + 1/(2b) close to an integer.
On the exceptional set S where there is no such base, a geometric sum
at this argument has norm at most b. -/
namespace ThreeDigits
open Finset Filter
open scoped ComplexConjugate
open OMA.S_three_digit_palindrome_in_some_base_density_one

noncomputable def wave (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

lemma wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  simp only [wave, mul_add, Complex.ofReal_add, Complex.exp_add]

lemma wave_neg (x : ℝ) : wave (-x) = conj (wave x) := by
  unfold wave
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg, Complex.ofReal_neg, neg_mul]

lemma wave_nat (n : ℕ) (x : ℝ) : wave (n * x) = wave x ^ n := by
  unfold wave
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

lemma wave_int (a : ℤ) : wave a = 1 := by
  unfold wave
  convert Complex.exp_int_mul_two_pi_mul_I a using 2
  push_cast
  ring

lemma wave_period (x : ℝ) (a : ℤ) : wave (x + a) = wave x := by
  rw [wave_add, wave_int, mul_one]

lemma wave_norm (x : ℝ) : ‖wave x‖ = 1 := by
  unfold wave
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma wave_small {x : ℝ} (hx : 0 ≤ x) : ‖wave x - 1‖ ≤ 8 * x := by
  have hp := Real.pi_pos
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * x)).trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) hx

lemma wave_large {x d : ℝ} (hd : 0 ≤ d) (hl : d ≤ x) (hu : x ≤ 1 - d) :
    4 * d ≤ ‖wave x - 1‖ := by
  unfold wave
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * Real.pi * x / 2 = Real.pi * x by ring]
  suffices hh : 2 * d ≤ Real.sin (Real.pi * x) by
    exact le_trans (by linarith : 4 * d ≤ 2 * Real.sin (Real.pi * x)) (le_abs_self _)
  have hp := Real.pi_pos
  have aux : ∀ y : ℝ, d ≤ y → y ≤ 1 / 2 → 2 * d ≤ Real.sin (Real.pi * y) := by
    intro y hy ht
    have hl' : 0 ≤ y := hd.trans hy
    refine le_trans ?_ (Real.mul_le_sin (x := Real.pi * y)
      (by positivity) (by nlinarith))
    rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']
    linarith
  by_cases h : x ≤ 1/2
  · exact aux x hl h
  · rw [← Real.sin_pi_sub, show Real.pi - Real.pi * x = Real.pi * (1 - x) by ring]
    exact aux _ (by linarith) (by linarith)

lemma pal_of_digits {b n : ℕ} (hb : 2 ≤ b) (hlo : b^2 ≤ n) (hhi : n < b^3)
    (he : n % b = n / b^2) : n ∈ A 3 := by
  have hpos : 0 < b := by omega
  have ha : 0 < n / b^2 := Nat.div_pos hlo (by positivity)
  have ht : n / b^2 < b := (Nat.div_lt_iff_lt_mul (by positivity : 0 < b^2)).mpr
    (by simpa only [show b * b^2 = b^3 by ring] using hhi)
  have hn : 0 < n := lt_of_lt_of_le (by positivity) hlo
  have hd : 0 < n / b := Nat.div_pos (by nlinarith) hpos
  refine ⟨hn, b, hb, ?_⟩
  rw [Nat.digits_def' hb hn, Nat.digits_def' hb hd, Nat.div_div_eq_div_mul,
    ← sq, he, Nat.digits_of_lt _ _ ha.ne' ht]
  exact ⟨rfl, List.Palindrome.cons_concat _ (List.Palindrome.singleton _)⟩

noncomputable def freq (b : ℕ) : ℝ := 1 / (b : ℝ) - 1 / (b : ℝ)^3
noncomputable def centre (b : ℕ) : ℝ := 1 / (2 * (b : ℝ))


/- Up to a whole turn, the phase is the last digit minus the
   leading digit and a number in [0,1), shifted by half a digit. -/
lemma outer_gap {b n : ℕ} (hb : 2 ≤ b) (hlo : b^2 ≤ n) (hhi : n < b^3)
    (miss : n ∉ A 3) : 2 / (b : ℝ) ≤ ‖wave (n * freq b + centre b) - 1‖ := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have he : n % b ≠ n / b^2 := fun h => miss (pal_of_digits hb hlo hhi h)
  let a : ℝ := ↑(n / b^2)
  let c : ℝ := ↑(n % b)
  let v : ℝ := (n : ℝ) / (b : ℝ)^2
  have hc : c + 1 ≤ b := by unfold c; exact_mod_cast Nat.mod_lt n (show 0 < b by omega)
  have hc0 : 0 ≤ c := by unfold c; positivity
  have ha0 : 0 ≤ a := by unfold a; positivity
  have ha : a ≤ v := by
    refine (le_div_iff₀ (by positivity : 0 < (b : ℝ)^2)).mpr ?_
    unfold a
    exact_mod_cast Nat.div_mul_le_self n (b^2)
  have ha' : v < a + 1 := by
    refine (div_lt_iff₀ (by positivity : 0 < (b : ℝ)^2)).mpr ?_
    unfold a
    exact_mod_cast Nat.lt_mul_div_succ n (show 0 < b^2 by positivity) |>.trans_eq (Nat.mul_comm ..)
  have hv : v < b := by
    refine (div_lt_iff₀ (by positivity : 0 < (b : ℝ)^2)).mpr ?_
    rw [show (b : ℝ) * (b : ℝ)^2 = (b : ℝ)^3 by ring]
    exact_mod_cast hhi
  let z := (c - v + 1 / 2) / b
  have hdiv : (n : ℝ) = c + b * (↑(n / b) : ℝ) := by
    unfold c
    exact_mod_cast (Nat.mod_add_div n b).symm
  have hp : (n : ℝ) * freq b + centre b = z + (↑((n / b : ℕ) : ℤ) : ℝ) := by
    unfold z v centre freq
    rw [Int.cast_natCast]
    field_simp
    linarith [congrArg (fun x : ℝ => x * (b : ℝ)^2) hdiv]
  rw [hp, wave_period, show (2 : ℝ) / b = 4 * (1 / (2 * b)) by ring]
  rcases Nat.lt_or_gt_of_ne he with h | h
  · have hh : c + 1 ≤ a := by unfold a c; exact_mod_cast h
    rw [← wave_period z 1]
    push_cast
    apply wave_large (by positivity)
    · unfold z; field_simp; linarith
    · unfold z; field_simp; linarith
  · have hh : a + 1 ≤ c := by unfold a c; exact_mod_cast h
    apply wave_large (by positivity)
    · unfold z; field_simp; linarith
    · unfold z; field_simp; linarith

noncomputable def kernel (L : ℕ) (x : ℝ) : ℂ := ∑ i ∈ range L, wave (i * x)

lemma kernel_mul (L : ℕ) (x : ℝ) :
    kernel L x * (wave x - 1) = wave (L * x) - 1 := by
  simp only [kernel, wave_nat, geom_sum_mul]

lemma kernel_bound {b n : ℕ} (hb : 2 ≤ b) (hlo : b^2 ≤ n) (hhi : n < b^3)
    (miss : n ∉ A 3) (L : ℕ) :
    ‖kernel L (n * freq b + centre b)‖ ≤ b := by
  let x := n * freq b + centre b
  have hpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hw : (2 : ℝ) ≤ ‖wave x - 1‖ * b :=
    (div_le_iff₀ hpos).mp (outer_gap hb hlo hhi miss)
  have h : ‖kernel L x‖ * ‖wave x - 1‖ ≤ 2 := by
    rw [← norm_mul, kernel_mul]
    exact (norm_sub_le _ _).trans (by rw [wave_norm, norm_one]; norm_num)
  exact le_of_mul_le_mul_right (h.trans (by rwa [mul_comm (b : ℝ)]))
    (pos_of_mul_pos_left (by linarith : 0 < ‖wave x - 1‖ * b) hpos.le)

end ThreeDigits

/- Averaging a triple product of geometric sums on S forces the Fourier
transform of S to have large total absolute value at the first 8B
harmonics of 1/b - 1/b³ for each b in [B,2B). -/
namespace ThreeDigits
open Finset Filter
open scoped ComplexConjugate
open OMA.S_three_digit_palindrome_in_some_base_density_one

noncomputable def poly (S : Finset ℕ) (x : ℝ) : ℂ := ∑ n ∈ S, wave (n * x)

noncomputable def band (S : Finset ℕ) (L : ℕ) (x : ℝ) : ℝ :=
  ∑ h ∈ Icc 1 L, ‖poly S (h * x)‖

lemma wave_sub (x y : ℝ) : wave (x - y) = wave x * conj (wave y) := by
  rw [sub_eq_add_neg, wave_add, wave_neg]

lemma wave_zero : wave 0 = 1 := by simp [wave]

noncomputable def corr (S : Finset ℕ) (f c : ℝ) (i j : ℕ) : ℂ :=
  ∑ n ∈ S, wave (i * (n * f + c)) * conj (wave (j * (n * f + c)))

lemma corr_diag (S : Finset ℕ) (f c : ℝ) (i : ℕ) :
    corr S f c i i = S.card := by
  simp [corr, ← wave_sub, wave_zero]

lemma corr_pos (S : Finset ℕ) (f c : ℝ) (i j : ℕ) (h : j ≤ i) :
    ‖corr S f c i j‖ = ‖poly S ((i - j : ℕ) * f)‖ := by
  have he : corr S f c i j = poly S ((i - j : ℕ) * f) * wave ((i - j : ℕ) * c) := by
    unfold corr poly
    rw [sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [← wave_sub, ← wave_add, Nat.cast_sub h]
    congr 1
    ring
  rw [he, norm_mul, wave_norm, mul_one]

lemma corr_neg (S : Finset ℕ) (f c : ℝ) (i j : ℕ) (h : i ≤ j) :
    ‖corr S f c i j‖ = ‖poly S ((j - i : ℕ) * f)‖ := by
  have he : corr S f c i j = conj (corr S f c j i) := by
    simp [corr, map_sum, mul_comm]
  rw [he, Complex.norm_conj, corr_pos S f c j i h]

lemma transport {α β : Type} [DecidableEq β] {s : Finset α} {t : Finset β}
    (m : α → β) (g : β → ℝ) (pos : ∀ i, 0 ≤ g i)
    (into : ∀ i ∈ s, m i ∈ t) (inj : Set.InjOn m ↑s) :
    (∑ i ∈ s, g (m i)) ≤ ∑ j ∈ t, g j := by
  rw [← sum_image inj]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr into) (fun i _ _ => pos i)

lemma corr_tail (S : Finset ℕ) (f c : ℝ) {k l L : ℕ} (hk : k < l) (hl : l ≤ L) :
    ‖(∑ j ∈ range l, corr S f c k j) - S.card‖ ≤ 2 * band S L f := by
  rw [← add_sum_erase (range l) (fun j => corr S f c k j) (mem_range.mpr hk), corr_diag,
    add_sub_cancel_left, two_mul]
  let T := (range l).erase k
  let g : ℕ → ℝ := fun i => ‖poly S (i * f)‖
  refine (norm_sum_le T _).trans ?_
  rw [← sum_filter_add_sum_filter_not T (fun j => j < k)]
  apply add_le_add
  · have H : ∀ j ∈ T.filter (fun j => j < k), j < k := fun j hj => (mem_filter.mp hj).2
    refine le_trans (b := ∑ j ∈ T.filter (fun j => j < k), g (k - j)) ?_ ?_
    · exact le_of_eq (sum_congr rfl fun j hj => corr_pos S f c k j (H j hj).le)
    · apply transport (fun j => k - j) g (fun i => norm_nonneg _)
      · intro j hj
        have := H j hj
        rw [mem_Icc]
        omega
      · intro i hi j hj e
        have := H i hi
        have := H j hj
        dsimp at e
        omega
  · have H : ∀ j ∈ T.filter (fun j => ¬ j < k), k < j ∧ j < l := by
      intro j hj
      simp only [T, mem_filter, mem_erase, mem_range] at hj
      omega
    refine le_trans (b := ∑ j ∈ T.filter (fun j => ¬ j < k), g (j - k)) ?_ ?_
    · exact le_of_eq (sum_congr rfl fun j hj => corr_neg S f c k j (H j hj).1.le)
    · apply transport (fun j => j - k) g (fun i => norm_nonneg _)
      · intro j hj
        have := H j hj
        rw [mem_Icc]
        omega
      · intro i hi j hj e
        have := H i hi
        have := H j hj
        dsimp at e
        omega


lemma corr_row (S : Finset ℕ) (f c : ℝ) {k l L : ℕ} (hk : k < l) (hl : l ≤ L) :
    let r := ∑ n ∈ S, (wave (k * (n * f + c)) * conj (kernel l (n * f + c))).re
    S.card - 2 * band S L f ≤ r ∧ r ≤ S.card + 2 * band S L f := by
  let z := ∑ j ∈ range l, corr S f c k j
  have he : z = ∑ n ∈ S, wave (k * (n * f + c)) * conj (kernel l (n * f + c)) := by
    unfold z corr kernel
    rw [sum_comm]
    simp only [map_sum, mul_sum]
  have h : |(z - S.card).re| ≤ 2 * band S L f :=
    (Complex.abs_re_le_norm _).trans (corr_tail S f c hk hl)
  rw [Complex.sub_re, Complex.natCast_re, he, Complex.re_sum, abs_le] at h
  dsimp only
  constructor <;> linarith

lemma energy_kernel (S : Finset ℕ) (f c : ℝ) {l L : ℕ} (hl : l ≤ L) :
    (∑ n ∈ S, ‖kernel l (n * f + c)‖ ^ 2) ≤ l * ((S.card : ℝ) + 2 * band S L f) := by
  calc
    _ = ∑ n ∈ S, ∑ i ∈ range l,
          (wave (i * (n * f + c)) * conj (kernel l (n * f + c))).re := by
      refine sum_congr rfl fun n _ => ?_
      rw [← Complex.re_sum, ← sum_mul]
      change _ = (kernel l _ * conj (kernel l _)).re
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    _ ≤ _ := by
      rw [sum_comm]
      simpa only [card_range, nsmul_eq_mul] using
        sum_le_card_nsmul (range l) (fun i => ∑ n ∈ S,
          (wave (i * (n * f + c)) * conj (kernel l (n * f + c))).re)
          ((S.card : ℝ) + 2 * band S L f)
          (fun i hi => (corr_row S f c (mem_range.mp hi) hl).2)

/- For a set missing the digit condition in one base, the nonzero
   harmonics must be large in aggregate. The triple product has a
   diagonal contribution for every pair i,j, since i+j < 2l. -/
lemma big_band (S : Finset ℕ) (f c : ℝ) (l : ℕ) (hl : 0 < l)
    (miss : ∀ n ∈ S, ‖kernel (2*l) (n * f + c)‖ ≤ (l : ℝ) / 2) :
    (S.card : ℝ) ≤ 6 * band S (2*l) f := by
  let L := 2*l
  let z := fun n : ℕ => (n : ℝ) * f + c
  let q := fun n : ℕ => (kernel l (z n) * kernel l (z n) * conj (kernel L (z n))).re
  let d := (S.card : ℝ) - 2 * band S L f
  have lower : (l : ℝ) * (l * d) ≤ ∑ n ∈ S, q n := by
    calc
      _ = ∑ _i ∈ range l, ∑ _j ∈ range l, d := by simp
      _ ≤ ∑ i ∈ range l, ∑ j ∈ range l, ∑ n ∈ S,
            (wave (((i+j : ℕ) : ℝ) * z n) * conj (kernel L (z n))).re := by
        refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
        apply (corr_row S f c (k := i+j) (l := L) (L := L) _ le_rfl).1
        unfold L
        exact Nat.add_lt_add (mem_range.mp hi) (mem_range.mp hj) |>.trans_eq (two_mul l).symm
      _ = _ := by
        simp_rw [sum_comm (s := range l) (t := S)]
        refine sum_congr rfl fun n hn => ?_
        unfold q kernel
        simp only [Nat.cast_add, add_mul, wave_add, sum_mul, mul_sum, Complex.re_sum]
        exact sum_comm
  have upper : (∑ n ∈ S, q n) ≤ ((l : ℝ) / 2) * (l * (S.card + 2 * band S L f)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (energy_kernel S f c (l := l)
      (L := L) (by unfold L; omega)) (by positivity : 0 ≤ (l : ℝ) / 2))
    rw [mul_sum]
    refine sum_le_sum fun n hn => (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, sq, mul_comm]
    exact mul_le_mul_of_nonneg_right (miss n hn) (by positivity)
  have h := lower.trans upper
  have lp : 0 < (l : ℝ) := by exact_mod_cast hl
  apply (mul_le_mul_iff_right₀ lp).mp
  apply (mul_le_mul_iff_right₀ lp).mp
  unfold d L at h
  linarith

lemma base_band (S : Finset ℕ) {b B : ℕ} (hb : 2 ≤ b) (hb' : b ≤ 2*B)
    (miss : ∀ n ∈ S, b^2 ≤ n ∧ n < b^3 ∧ n ∉ A 3) :
    (S.card : ℝ) ≤ 6 * band S (8 * B) (freq b) := by
  rw [show 8 * B = 2 * (4 * B) by omega]
  apply big_band S (freq b) (centre b) _ (by omega)
  intro n hn
  obtain ⟨hl,hu,hm⟩ := miss n hn
  refine (kernel_bound hb hl hu hm _).trans ?_
  push_cast
  linarith [show (b : ℝ) ≤ 2 * B by exact_mod_cast hb']

end ThreeDigits

/- Summation by parts gives a common majorant on each interval of length
1/N. Its squared sum is bounded by discrete orthogonality. -/
namespace ThreeDigits
open Finset Filter
open scoped ComplexConjugate

lemma wave_ne {x : ℝ} (p : 0 < x) (q : x < 1) : wave x ≠ 1 := by
  intro e
  have t := wave_large (d := min x (1-x)) (by positivity)
    (min_le_left _ _) (x := x) (by linarith [min_le_right x (1-x)])
  rw [e, sub_self, norm_zero] at t
  have : 0 < min x (1-x) := lt_min p (by linarith)
  linarith

lemma orthog {N n m : ℕ} (hn : n ∈ Icc 1 N) (hm : m ∈ Icc 1 N) :
    (∑ j ∈ range (8*N), wave (n * ((j : ℝ) / N)) * conj (wave (m * ((j : ℝ) / N)))) =
    if n = m then (↑(8*N : ℕ) : ℂ) else 0 := by
  rw [mem_Icc] at hn hm
  have np : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let x : ℝ := ((n : ℝ) - m) / N
  have eq : (∑ j ∈ range (8*N), wave (n * ((j : ℝ) / N)) * conj (wave (m * ((j : ℝ) / N)))) =
      kernel (8*N) x := by
    refine sum_congr rfl fun j _ => ?_
    rw [← wave_sub]
    unfold x
    congr 1
    ring
  rw [eq]
  split_ifs with h
  · subst n
    simp [kernel, x, wave_zero]
  · have hh : wave x ≠ 1 := by
      have lo : (n : ℝ) < m + N := by exact_mod_cast (show n < m + N by omega)
      have hi : (m : ℝ) < n + N := by exact_mod_cast (show m < n + N by omega)
      rcases lt_or_gt_of_ne h with h | h
      · have less : (n : ℝ) < m := by exact_mod_cast h
        have lt0 : x < 0 := div_neg_of_neg_of_pos (by linarith) np
        have gt : -1 < x := (lt_div_iff₀ np).mpr (by linarith)
        intro e
        apply wave_ne (x := -x) (by linarith) (by linarith)
        rw [wave_neg, e, map_one]
      · have less : (m : ℝ) < n := by exact_mod_cast h
        exact wave_ne (div_pos (by linarith) np) ((div_lt_iff₀ np).mpr (by linarith))
    have endp : (↑(8*N : ℕ) : ℝ) * x = (↑(8 * ((n : ℤ)-m) : ℤ) : ℝ) := by
      unfold x
      push_cast
      field_simp
    have hh' := kernel_mul (8*N) x
    rw [endp, wave_int, sub_self] at hh'
    exact (mul_eq_zero.mp hh').resolve_right (sub_ne_zero.mpr hh)

lemma parseval (S : Finset ℕ) {N : ℕ} (h : S ⊆ Icc 1 N) :
    ∑ j ∈ range (8*N), ‖poly S (j / (N : ℝ))‖^2 = (8:ℝ) * N * S.card := by
  apply Complex.ofReal_injective
  push_cast
  have he (z : ℂ) : (↑‖z‖ : ℂ) ^ 2 = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp_rw [he]
  calc
    _ = ∑ n ∈ S, ∑ m ∈ S, ∑ j ∈ range (8*N),
        wave (n * ((j : ℝ)/N)) * conj (wave (m * ((j : ℝ)/N))) := by
      simp only [poly, map_sum, sum_mul, mul_sum]
      rw [sum_comm, sum_comm (s := S) (t := S)]
      exact sum_congr rfl fun n _ => sum_comm
    _ = ∑ _n ∈ S, (↑(8*N : ℕ) : ℂ) := by
      refine sum_congr rfl fun n hn => ?_
      rw [sum_eq_single_of_mem n hn]
      · rw [orthog (h hn) (h hn), if_pos rfl]
      · intro m hm hne
        rw [orthog (h hn) (h hm), if_neg (Ne.symm hne)]
    _ = _ := by simp [mul_comm]

lemma telescoping {n N : ℕ} (h : n ≤ N) (z : ℕ → ℂ) :
    z n = z N + ∑ k ∈ range N, if n ≤ k then z k - z (k+1) else 0 := by
  induction N, h using Nat.le_induction with
  | base =>
    have hzero : (∑ k ∈ range n, if n ≤ k then z k - z (k+1) else 0) = 0 :=
      sum_eq_zero fun k hk => if_neg (not_le.mpr (mem_range.mp hk))
    rw [hzero, add_zero]
  | succ a h ih =>
    rw [sum_range_succ, if_pos h, ih]
    ring


lemma abel (S : Finset ℕ) {N : ℕ} (h : S ⊆ Icc 1 N) (y d : ℝ) :
    poly S (y+d) = poly S y * wave (N*d) +
      ∑ k ∈ range N, poly (S.filter (fun n => n ≤ k)) y *
        (wave (k*d) - wave ((↑(k+1 : ℕ) : ℝ)*d)) := by
  simp only [poly, sum_filter, sum_mul]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [mul_add, wave_add]
  conv_lhs => rhs; rw [telescoping (mem_Icc.mp (h hn)).2 (fun a : ℕ => wave (a*d))]
  rw [mul_add, mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

noncomputable def sample (S : Finset ℕ) (N j : ℕ) : ℝ :=
  ‖poly S (j / (N : ℝ))‖ + 8 / (N : ℝ) *
    ∑ k ∈ range N, ‖poly (S.filter (fun n => n ≤ k)) (j / (N : ℝ))‖

lemma sample_pos (S : Finset ℕ) (N j : ℕ) : 0 ≤ sample S N j := by
  unfold sample
  positivity

lemma sample_le (S : Finset ℕ) {N : ℕ} (hn : 0 < N) (h : S ⊆ Icc 1 N)
    (x : ℝ) (hx : 0 ≤ x) : ‖poly S x‖ ≤ sample S N ⌊N * x⌋₊ := by
  let j := ⌊N * x⌋₊
  let y := (j : ℝ) / N
  let d := x - y
  have npos : (0 : ℝ) < N := by positivity
  have hd : 0 ≤ d := sub_nonneg.mpr ((div_le_iff₀ npos).mpr
    (by rw [mul_comm]; exact Nat.floor_le (by positivity)))
  have ht : 8 * d ≤ 8 / N := by
    unfold d y
    field_simp
    linarith [show (N : ℝ) * x < j + 1 from Nat.lt_floor_add_one _]
  have congrx : poly S x = poly S (y+d) :=
    congrArg (poly S) (by unfold d; ring)
  rw [congrx, abel S h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, wave_norm, mul_one]
  refine add_le_add le_rfl ((norm_sum_le _ _).trans ?_)
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [norm_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul, wave_add, ← mul_one_sub,
    norm_mul, norm_sub_rev (1 : ℂ), wave_norm, one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((wave_small hd).trans ht) (norm_nonneg _)

lemma cauchy {ι : Type} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, g i)^2 ≤ s.card * ∑ i ∈ s, (g i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) g

lemma sample_energy (S : Finset ℕ) {N : ℕ} (hn : 0 < N) (h : S ⊆ Icc 1 N) :
    (∑ j ∈ range (8*N), (sample S N j)^2) ≤ 1040 * (N : ℝ)^2 := by
  have cs : (S.card : ℝ) ≤ N := by
    exact_mod_cast (card_le_card h).trans (by simp)
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  let A := fun j k : ℕ => ‖poly (S.filter (fun n => n ≤ k)) (j / (N : ℝ))‖
  have hA : (∑ j ∈ range (8*N), ∑ k ∈ range N, (A j k)^2) ≤ (N : ℝ)*(8*N*N) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _k ∈ range N, (8 : ℝ) * N * N := by
        unfold A
        exact sum_le_sum fun k _ => by
          rw [parseval _ ((filter_subset _ _).trans h)]
          exact mul_le_mul_of_nonneg_left
            (le_trans (Nat.cast_le.mpr (card_filter_le _ _)) cs) (by positivity)
      _ = _ := by simp
  calc
    _ ≤ ∑ j ∈ range (8*N), (2 * ‖poly S (j / (N : ℝ))‖^2 +
        (2 * (8 / (N : ℝ))^2 * N) * ∑ k ∈ range N, (A j k)^2) := by
      refine sum_le_sum fun j _ => ?_
      let y := ‖poly S (j / (N : ℝ))‖
      have hh := cauchy (range N) (A j)
      rw [card_range] at hh
      change (y + 8 / (N : ℝ) * ∑ k ∈ range N, A j k)^2 ≤ 2*y^2 + _
      nlinarith only [sq_nonneg (y - 8 / (N : ℝ) * ∑ k ∈ range N, A j k),
        mul_le_mul_of_nonneg_left hh (sq_nonneg (8 / (N : ℝ)))]
    _ ≤ 2 * (8 * N * (N : ℝ)) + (2 * (8 / (N : ℝ))^2 * N) * (N * (8*N*N)) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, parseval _ h]
      gcongr
    _ = _ := by field_simp; ring

end ThreeDigits

/- Frequency separation. In one mesh interval, coding h/b at resolution
1/(4B²) takes only 40 values and determines that rational exactly.
For B = a t² and N = t⁶ the small correction -h/b³ bounds the
difference of numerators for equal rationals by 16a³. -/
namespace ThreeDigits
open Finset Filter

/- The sampling mesh has step 1/N. The main rational part h/b of a
   frequency is known to within 9/B² from its mesh cell. -/
def points (B : ℕ) := Ico B (2*B) ×ˢ Icc 1 (8*B)

noncomputable def rat (p : ℕ × ℕ) : ℝ := (p.2 : ℝ) / p.1
noncomputable def loc (p : ℕ × ℕ) : ℝ := (p.2 : ℝ) * freq p.1
noncomputable def bin (N : ℕ) (p : ℕ × ℕ) : ℕ := ⌊N * loc p⌋₊
noncomputable def code (B : ℕ) (p : ℕ × ℕ) : ℕ := ⌊4 * (B : ℝ)^2 * rat p⌋₊ % 40

lemma card_points (B : ℕ) : (points B).card = 8*B^2 := by
  rw [points, card_product, Nat.card_Ico, Nat.card_Icc]
  rw [show 2*B-B=B by omega, show 8*B+1-1=8*B by omega]
  ring

lemma coords {B : ℕ} {p : ℕ × ℕ} (h : p ∈ points B) :
    B ≤ p.1 ∧ p.1 < 2*B ∧ 1 ≤ p.2 ∧ p.2 ≤ 8*B := by
  simp only [points, mem_product, mem_Ico, mem_Icc] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

lemma rat_bounds {B : ℕ} {p : ℕ × ℕ} (h : p ∈ points B) :
    0 < rat p ∧ rat p ≤ 8 := by
  obtain ⟨ha,hb,hc,hd⟩ := coords h
  have hp : (0 : ℝ) < p.1 := by exact_mod_cast (show 0 < p.1 by omega)
  have hk : (0 : ℝ) < p.2 := by exact_mod_cast (show 0 < p.2 by omega)
  exact ⟨div_pos hk hp, (div_le_iff₀ hp).mpr (by exact_mod_cast (show p.2 ≤ 8*p.1 by omega))⟩

lemma loc_formula (p : ℕ × ℕ) : loc p = rat p - rat p / (p.1 : ℝ)^2 := by
  unfold loc rat freq
  simp only [div_eq_mul_inv]
  ring

lemma loc_bounds {B : ℕ} {p : ℕ × ℕ} (h : p ∈ points B) :
    0 ≤ loc p ∧ loc p < 8 ∧ loc p ≤ rat p ∧ rat p ≤ loc p + 8 / (B : ℝ)^2 := by
  obtain ⟨ha,hb,_⟩ := coords h
  have hp : (1 : ℝ) ≤ p.1 := by exact_mod_cast (show 1 ≤ p.1 by omega)
  have hB : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  obtain ⟨h0,h8⟩ := rat_bounds h
  have ht : 0 < rat p / (p.1 : ℝ)^2 := by positivity
  have hs : rat p / (p.1 : ℝ)^2 ≤ rat p :=
    div_le_self h0.le (one_le_pow₀ hp)
  have hg : rat p / (p.1 : ℝ)^2 ≤ 8 / (B : ℝ)^2 := by gcongr
  rw [loc_formula]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

lemma bin_lt {B N : ℕ} (hn : 0 < N) {p : ℕ × ℕ} (h : p ∈ points B) :
    bin N p ∈ range (8*N) := by
  rw [mem_range]
  have hq := (loc_bounds h).1
  apply Nat.floor_lt (by positivity) |>.mpr
  push_cast
  rw [mul_comm (8:ℝ)]
  exact mul_lt_mul_of_pos_left (loc_bounds h).2.1 (by positivity)

lemma mesh {B N : ℕ} {p q : ℕ × ℕ} (_hp : p ∈ points B) (hq : q ∈ points B)
    (he : bin N p = bin N q) : (N : ℝ) * (loc p - loc q) < 1 := by
  have hh := (loc_bounds hq).1
  have h1 : (N : ℝ) * loc p < (↑(bin N p) : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : (↑(bin N q) : ℝ) ≤ N * loc q := Nat.floor_le (by positivity)
  rw [he] at h1
  linarith

lemma near_rat {B N : ℕ} (hn : B^2 ≤ N) {p q : ℕ × ℕ}
    (hp : p ∈ points B) (hq : q ∈ points B) (he : bin N p = bin N q) :
    ⌊4 * (B : ℝ)^2 * rat p⌋₊ < ⌊4 * (B : ℝ)^2 * rat q⌋₊ + 38 := by
  obtain ⟨ha,hb,_⟩ := coords hp
  have hB : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hc : (B : ℝ)^2 ≤ N := by exact_mod_cast hn
  have h1 : (B : ℝ)^2 * (loc p - loc q) < 1 := by
    rcases le_total (loc p - loc q) 0 with k|k
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) k) zero_lt_one
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc k) (mesh hp hq he)
  have h2 : (B : ℝ)^2 * (rat p - loc p) ≤ 8 := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    linarith [(loc_bounds hp).2.2.2]
  have h3 := mul_le_mul_of_nonneg_left (loc_bounds hq).2.2.1 (sq_nonneg (B : ℝ))
  have hr := (rat_bounds hp).1
  apply Nat.floor_lt (by positivity) |>.mpr
  push_cast
  linarith [Nat.lt_floor_add_one (4 * (B : ℝ)^2 * rat q)]

lemma rational_order {B : ℕ} {p q : ℕ × ℕ} (hp : p ∈ points B) (hq : q ∈ points B)
    (he : ⌊4 * (B : ℝ)^2 * rat p⌋₊ = ⌊4 * (B : ℝ)^2 * rat q⌋₊) :
    rat p ≤ rat q := by
  obtain ⟨hp0,hp1,_⟩ := coords hp
  obtain ⟨hq0,hq1,_⟩ := coords hq
  have pp : (0 : ℝ) < p.1 := by exact_mod_cast (show 0 < p.1 by omega)
  have qp : (0 : ℝ) < q.1 := by exact_mod_cast (show 0 < q.1 by omega)
  have bound : (p.1 : ℝ) * q.1 ≤ 4 * (B : ℝ)^2 := by
    have := Nat.mul_le_mul hp1.le hq1.le
    rw [show (4:ℝ) * (B : ℝ)^2 = (2 * B) * (2 * B) by ring]
    exact_mod_cast this
  have qq := (rat_bounds hq).1
  have ht := Nat.lt_floor_add_one (4 * (B : ℝ)^2 * rat p)
  rw [he] at ht
  have hd : 4 * (B : ℝ)^2 * (rat p - rat q) < 1 := by
    linarith [Nat.floor_le (show 0 ≤ 4 * (B : ℝ)^2 * rat q by positivity)]
  by_contra! h
  have hr := lt_of_le_of_lt (mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr h.le)) hd
  unfold rat at hr h
  rw [div_lt_div_iff₀ qp pp] at h
  have heq : p.1 * (q.1 : ℝ) * (p.2 / (p.1 : ℝ) - q.2 / (q.1 : ℝ)) =
      (p.2 : ℝ) * q.1 - q.2 * p.1 := by field_simp
  rw [heq] at hr
  have hn : q.2 * p.1 < p.2 * q.1 := by exact_mod_cast h
  linarith [show (q.2 : ℝ) * p.1 + 1 ≤ p.2 * (q.1 : ℝ) by exact_mod_cast hn]

lemma rat_unique {B N : ℕ} (hn : B^2 ≤ N) {p q : ℕ × ℕ}
    (hp : p ∈ points B) (hq : q ∈ points B) (he : bin N p = bin N q)
    (hc : code B p = code B q) : rat p = rat q := by
  have h1 := near_rat hn hp hq he
  have h2 := near_rat hn hq hp he.symm
  unfold code at hc
  have ht : ⌊4 * (B : ℝ)^2 * rat p⌋₊ = ⌊4 * (B : ℝ)^2 * rat q⌋₊ := by omega
  exact le_antisymm (rational_order hp hq ht) (rational_order hq hp ht.symm)


lemma rat_cross {B : ℕ} {p q : ℕ × ℕ} (hp : p ∈ points B) (hq : q ∈ points B)
    (he : rat p = rat q) : p.2 * q.1 = q.2 * p.1 := by
  obtain ⟨hp0,hp1,_⟩ := coords hp
  obtain ⟨hq0,hq1,_⟩ := coords hq
  have pp : (0 : ℝ) < p.1 := by exact_mod_cast (show 0 < p.1 by omega)
  have qp : (0 : ℝ) < q.1 := by exact_mod_cast (show 0 < q.1 by omega)
  unfold rat at he
  rw [div_eq_div_iff pp.ne' qp.ne'] at he
  exact_mod_cast he

lemma rat_ext {B : ℕ} {p q : ℕ × ℕ} (hp : p ∈ points B) (hq : q ∈ points B)
    (he : rat p = rat q) (e : p.2 = q.2) : p = q := by
  have h := rat_cross hp hq he
  rw [← e] at h
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left (coords hp).2.2.1 h.symm) e

lemma step_id {B : ℕ} {p q : ℕ × ℕ} (hp : p ∈ points B) (hq : q ∈ points B)
    (he : rat p = rat q) : (loc p - loc q) * (p.1 : ℝ)^2 * (q.1 : ℝ)^2 =
      ((p.2 : ℝ) - q.2) * (p.1 + (q.1 : ℝ)) := by
  obtain ⟨hp0,hp1,_⟩ := coords hp
  obtain ⟨hq0,hq1,_⟩ := coords hq
  have pp : (0 : ℝ) < p.1 := by exact_mod_cast (show 0 < p.1 by omega)
  have qp : (0 : ℝ) < q.1 := by exact_mod_cast (show 0 < q.1 by omega)
  have ep : (p.2 : ℝ) = rat p * p.1 := (div_mul_cancel₀ _ pp.ne').symm
  have eq : (q.2 : ℝ) = rat q * q.1 := (div_mul_cancel₀ _ qp.ne').symm
  rw [loc_formula, loc_formula, ep, eq, he]
  field_simp
  ring

/- At the scale B = a t², N = t⁶. Within one mesh cell,
   repeated rational parts have harmonics only O(a³) apart. -/
lemma harmonic_gap {a t : ℕ} (ha : 0 < a) (ht : 0 < t)
    {p q : ℕ × ℕ} (hp : p ∈ points (a*t^2)) (hq : q ∈ points (a*t^2))
    (he : bin (t^6) p = bin (t^6) q) (hr : rat p = rat q) :
    p.2 ≤ q.2 + 16*a^3 := by
  obtain ⟨hpb,hpl,_⟩ := coords hp
  obtain ⟨hqb,hql,_⟩ := coords hq
  let B : ℝ := (a : ℝ)*t^2
  have hp0 : B ≤ p.1 := by unfold B; exact_mod_cast hpb
  have hq0 : B ≤ q.1 := by unfold B; exact_mod_cast hqb
  have hp1 : (p.1 : ℝ) ≤ 2*B := by unfold B; exact_mod_cast hpl.le
  have hq1 : (q.1 : ℝ) ≤ 2*B := by unfold B; exact_mod_cast hql.le
  have hB : 0 < B := by unfold B; positivity
  have tp : 0 < (t : ℝ)^6 := by positivity
  have mesh' : (t : ℝ)^6 * (loc p - loc q) < 1 := by
    simpa only [Nat.cast_pow] using mesh hp hq he
  by_cases hh : p.2 ≤ q.2
  · omega
  have pos : 0 ≤ (p.2 : ℝ) - q.2 := sub_nonneg.mpr (by exact_mod_cast (le_of_not_ge hh))
  have h : ((p.2 : ℝ) - q.2) * ((t : ℝ)^6 * B) ≤ 16 * (a : ℝ)^3 * (t^6 * B) := by
    calc
      _ ≤ ((p.2 : ℝ) - q.2) * ((t : ℝ)^6 * (p.1 + (q.1 : ℝ))) := by gcongr; linarith
      _ = (t : ℝ)^6 * (loc p - loc q) * p.1^2 * q.1^2 := by
        linear_combination - (t : ℝ)^6 * step_id hp hq hr
      _ ≤ 1 * (p.1 : ℝ)^2 * q.1^2 := by gcongr
      _ ≤ 1 * (2*B)^2 * (2*B)^2 := by gcongr
      _ = _ := by unfold B; ring
  have z := (mul_le_mul_iff_left₀ (mul_pos tp hB)).mp h
  have g : (p.2 : ℝ) ≤ q.2 + 16*(a:ℝ)^3 := by linarith
  exact_mod_cast g

def exceptional (a t : ℕ) (p : ℕ × ℕ) : Prop :=
  p.2 ≤ a*t ∨ ∃ d ∈ Icc 1 (32*a^3*t), ∃ e ∈ Icc 1 (16*a^3), p.2*d = p.1*e

lemma near_exception {a t : ℕ} (ha : 0 < a) (ht : 0 < t)
    {p q : ℕ × ℕ} (hp : p ∈ points (a*t^2)) (hq : q ∈ points (a*t^2))
    (he : bin (t^6) p = bin (t^6) q) (hr : rat p = rat q) (hlt : p.2 < q.2) :
    exceptional a t p := by
  by_cases sm : p.2 ≤ a*t
  · exact Or.inl sm
  have h := harmonic_gap ha ht hq hp he.symm hr.symm
  have eq := rat_cross hp hq hr
  have c := coords hp
  have pp : 0 < p.1 := by nlinarith [show 0 < a*t^2 by positivity]
  have lt : p.1 < q.1 := by
    by_contra! hle
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left p.2 hle))
      (lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hlt pp) eq.symm)
  have rel : p.2 * (q.1-p.1) = p.1 * (q.2-p.2) := by
    rw [Nat.mul_sub, Nat.mul_sub, eq]
    ac_rfl
  have hd : q.1-p.1 ≤ 32*a^3*t := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a*t by positivity)
    calc
      _ ≤ p.2 * (q.1-p.1) := Nat.mul_le_mul_right _ (le_of_not_ge sm)
      _ = _ := rel
      _ ≤ (2*(a*t^2)) * (16*a^3) := Nat.mul_le_mul c.2.1.le (by omega)
      _ = _ := by ring
  exact Or.inr ⟨_, mem_Icc.mpr ⟨by omega, hd⟩, q.2-p.2, mem_Icc.mpr ⟨by omega, by omega⟩, rel⟩

end ThreeDigits

/- Pairs with both the same mesh cell and the same rational are isolated
after removing Oₐ(Bt) pairs. Even before removal the multiplicity is
bounded in terms of a alone. -/
namespace ThreeDigits
open Finset Filter
open OMA.S_three_digit_palindrome_in_some_base_density_one

def cap (a : ℕ) := 40 * (16*a^3+1)
def cost (a : ℕ) := a + 32*a^3*(16*a^3)

lemma layer_le {a t : ℕ} (ht : a ≤ t) : (a*t^2)^2 ≤ t^6 := by
  calc
    _ ≤ (t*t^2)^2 := by gcongr
    _ = _ := by ring

lemma all_count {a t : ℕ} (ha : 0 < a) (ht : a ≤ t) (j : ℕ) :
    ((points (a*t^2)).filter (fun p => bin (t^6) p = j)).card ≤ cap a := by
  let m := 16*a^3+1
  change _ ≤ 40 * m
  rw [← card_range 40, ← card_range m, ← card_product]
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => (code (a*t^2) p, p.2 % m))
  · intro p _
    apply mem_product.mpr
    exact ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), mem_range.mpr (Nat.mod_lt _ (by unfold m; omega))⟩
  · intro p hp q hq h
    obtain ⟨hp, ep⟩ := mem_filter.mp hp
    obtain ⟨hq, eq⟩ := mem_filter.mp hq
    have e := ep.trans eq.symm
    have hr := rat_unique (layer_le ht) hp hq e (congrArg Prod.fst h)
    have hm : p.2 ≡ q.2 [MOD m] := congrArg Prod.snd h
    apply rat_ext hp hq hr
    apply le_antisymm
    · have h1 := harmonic_gap ha (ha.trans_le ht) hp hq e hr
      exact hm.le_of_lt_add (by unfold m; omega)
    · have h2 := harmonic_gap ha (ha.trans_le ht) hq hp e.symm hr.symm
      exact hm.symm.le_of_lt_add (by unfold m; omega)

lemma good_count {a t : ℕ} (ha : 0 < a) (ht : a ≤ t) (j : ℕ)
    (s : Finset (ℕ × ℕ)) (sub : s ⊆ points (a*t^2))
    (ok : ∀ p ∈ s, ¬ exceptional a t p) :
    (s.filter (fun p => bin (t^6) p = j)).card ≤ 40 := by
  rw [← card_range 40]
  apply card_le_card_of_injOn (code (a*t^2))
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide))
  · intro p hp q hq h
    obtain ⟨hp, ep⟩ := mem_filter.mp hp
    obtain ⟨hq, eq⟩ := mem_filter.mp hq
    have e := ep.trans eq.symm
    have hr := rat_unique (layer_le ht) (sub hp) (sub hq) e h
    rcases lt_trichotomy p.2 q.2 with he | he | he
    · exact False.elim (ok p hp (near_exception ha (ha.trans_le ht) (sub hp) (sub hq) e hr he))
    · exact rat_ext (sub hp) (sub hq) hr he
    · exact False.elim (ok q hq
        (near_exception ha (ha.trans_le ht) (sub hq) (sub hp) e.symm hr.symm he))

lemma bad_count (a t : ℕ) (s : Finset (ℕ × ℕ)) (sub : s ⊆ points (a*t^2))
    (bad : ∀ p ∈ s, exceptional a t p) : s.card ≤ (a*t^2) * (cost a * t) := by
  let B := a*t^2
  let bases := Ico B (2*B)
  let small := bases ×ˢ Icc 1 (a*t)
  let ops := bases ×ˢ (Icc 1 (32*a^3*t) ×ˢ Icc 1 (16*a^3))
  let g : ℕ × ℕ × ℕ → ℕ × ℕ := fun x => (x.1, x.1*x.2.2/x.2.1)
  have incl : s ⊆ small ∪ ops.image g := by
    intro p hp
    obtain ⟨h0,h1,h2,h3⟩ := coords (sub hp)
    have hb : p.1 ∈ bases := mem_Ico.mpr ⟨h0,h1⟩
    rw [mem_union]
    rcases bad p hp with h|⟨d,hd,e,he,eq⟩
    · exact Or.inl (mem_product.mpr ⟨hb, mem_Icc.mpr ⟨h2,h⟩⟩)
    · refine Or.inr (mem_image.mpr ⟨(p.1,d,e),
        mem_product.mpr ⟨hb,mem_product.mpr ⟨hd,he⟩⟩, ?_⟩)
      have hd' := (mem_Icc.mp hd).1
      exact Prod.ext rfl (Nat.eq_div_of_mul_eq_left (by omega : d ≠ 0) eq).symm
  have hb : bases.card = B := by unfold bases; rw [Nat.card_Ico]; omega
  calc
    _ ≤ _ := card_le_card incl
    _ ≤ _ := card_union_le _ _
    _ ≤ small.card + ops.card := Nat.add_le_add_left card_image_le _
    _ = _ := by
      unfold small ops
      simp only [card_product, hb, Nat.card_Icc, Nat.add_sub_cancel]
      unfold B cost
      ring

lemma fiber_sum {s : Finset (ℕ × ℕ)} {J : Finset ℕ} {N C : ℕ}
    (g : ℕ → ℝ) (pos : ∀ j, 0 ≤ g j) (into : ∀ p ∈ s, bin N p ∈ J)
    (cap' : ∀ j, (s.filter (fun p => bin N p = j)).card ≤ C) :
    (∑ p ∈ s, g (bin N p)) ≤ C * ∑ j ∈ J, g j := by
  rw [← sum_fiberwise_of_maps_to' into, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cap' j)) (pos _)

end ThreeDigits

/- Cauchy–Schwarz absorbs the removed pairs. For each of m fixed blocks we
obtain an estimate of |S| in terms of the same sampled function, with
weights 1/B supported on at most 8B² cells and an error of at most 6N/m. -/
namespace ThreeDigits
open Finset Filter
open OMA.S_three_digit_palindrome_in_some_base_density_one

lemma bad_scale {a t m : ℕ} (ha : 0 < a) (ht : m^2 * cost a * cap a * 1040 ≤ t)
    {s : Finset (ℕ × ℕ)} (sub : s ⊆ points (a*t^2)) (bad : ∀ p ∈ s, exceptional a t p) :
    m^2 * s.card * cap a * 1040 ≤ (a*t^2)^2 := by
  calc
    _ ≤ m^2 * (a*t^2 * (cost a * t)) * cap a * 1040 := by
      have := bad_count _ _ s sub bad
      gcongr
    _ = a*t^2 * t * (m^2 * cost a * cap a * 1040) := by ring
    _ ≤ a*t^2 * t * t := by gcongr
    _ ≤ (a*t^2)^2 := by
      rw [mul_assoc, ← sq, sq (a*t^2)]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ ha)

lemma bad_sum {a t m : ℕ} (ha : 0 < a) (ht : a ≤ t)
    (ht' : m^2 * cost a * cap a * 1040 ≤ t)
    {S : Finset ℕ} (inside : S ⊆ Icc 1 (t^6))
    {s : Finset (ℕ × ℕ)} (sub : s ⊆ points (a*t^2)) (bad : ∀ p ∈ s, exceptional a t p) :
    m * (∑ p ∈ s, sample S (t^6) (bin (t^6) p)) ≤ (↑(a*t^2) : ℝ) * ↑(t^6 : ℕ) := by
  have hn : 0 < t^6 := pow_pos (ha.trans_le ht) _
  let N := t^6
  let g := sample S N
  have b : (∑ p ∈ s, g (bin N p)^2) ≤ (cap a : ℝ) * (1040 * (N : ℝ)^2) := by
    refine le_trans (fiber_sum (N := N) (fun j => g j ^ 2) (fun _ => sq_nonneg _)
      (fun p hp => bin_lt hn (sub hp)) (C := cap a) ?_)
      (mul_le_mul_of_nonneg_left (sample_energy _ hn inside) (Nat.cast_nonneg _))
    exact fun j => le_trans (card_le_card (filter_subset_filter _ sub)) (all_count ha ht j)
  have w : (m : ℝ)^2 * s.card * cap a * 1040 ≤ (↑(a*t^2 : ℕ) : ℝ)^2 := by
    exact_mod_cast bad_scale ha ht' sub bad
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow]
  calc
    _ ≤ (m : ℝ)^2 * (s.card * ((cap a : ℝ) * (1040 * (N : ℝ)^2))) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact le_trans (cauchy s (fun p => g (bin N p)))
        (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))
    _ = (m : ℝ)^2 * s.card * cap a * 1040 * (N : ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right w (sq_nonneg _)

lemma band_layer {B N : ℕ} (hb : 2 ≤ B) (hn : 0 < N)
    {S : Finset ℕ} (inside : S ⊆ Icc 1 N)
    (miss : ∀ b ∈ Ico B (2*B), ∀ n ∈ S, b^2 ≤ n ∧ n < b^3 ∧ n ∉ A 3) :
    (B : ℝ) * S.card ≤ 6 * ∑ p ∈ points B, sample S N (bin N p) := by
  have card : (Ico B (2*B)).card = B := by rw [Nat.card_Ico]; omega
  calc
    _ = ∑ _ ∈ Ico B (2*B), (S.card : ℝ) := by rw [sum_const, nsmul_eq_mul, card]
    _ ≤ ∑ b ∈ Ico B (2*B), 6 * band S (8 * B) (freq b) := by
      refine sum_le_sum fun b h => base_band S (hb.trans (mem_Ico.mp h).1)
        (mem_Ico.mp h).2.le (miss b h)
    _ = 6 * ∑ p ∈ points B, ‖poly S (loc p)‖ := by
      rw [← mul_sum, points, sum_product]; rfl
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum fun p hp => sample_le S hn inside _ (loc_bounds hp).1

noncomputable def bins (B N : ℕ) := (points B).image (bin N)

noncomputable def weight (B N j : ℕ) : ℝ := by
  classical
  exact if j ∈ bins B N then 1 / (B : ℝ) else 0

lemma w_pos (B N j : ℕ) : 0 ≤ weight B N j := by
  unfold weight; split <;> positivity

lemma w_le (B N j : ℕ) : weight B N j ≤ 1 / (B : ℝ) := by
  unfold weight; split <;> first | exact le_rfl | positivity

lemma weighted {B N : ℕ} (hb : 0 < B) (hn : 0 < N) (g : ℕ → ℝ) :
    (B : ℝ) * (∑ j ∈ range (8*N), weight B N j * g j) = ∑ j ∈ bins B N, g j := by
  have hB : (B : ℝ) ≠ 0 := by positivity
  have sub : bins B N ⊆ range (8*N) := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact bin_lt hn hp
  rw [mul_sum, ← sum_subset sub (f := fun j => B * (weight B N j * g j)) (by
    intro j _ hj
    simp [weight, hj])]
  exact sum_congr rfl fun j hj => by simp [weight, hj, hB]

lemma one_layer {a t m : ℕ} (ha : 2 ≤ a) (ht : a ≤ t)
    (ht' : m^2 * cost a * cap a * 1040 ≤ t)
    {S : Finset ℕ} (inside : S ⊆ Icc 1 (t^6))
    (miss : ∀ b ∈ Ico (a*t^2) (2*(a*t^2)), ∀ n ∈ S, b^2 ≤ n ∧ n < b^3 ∧ n ∉ A 3) :
    (m : ℝ) * S.card ≤ 240 * m *
      (∑ j ∈ range (8*t^6), weight (a*t^2) (t^6) j * sample S (t^6) j) + 6 * ↑(t^6 : ℕ) := by
  classical
  let B := a*t^2
  let N := t^6
  have ha0 : 0 < a := by omega
  have ht0 : 0 < t := by omega
  have hb : 2 ≤ B := ha.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hb0 : 0 < B := by omega
  have hn : 0 < N := by unfold N; positivity
  let g := sample S N
  let F := fun p => g (bin N p)
  let d := (points B).filter (exceptional a t)
  let u := (points B).filter (fun p => ¬ exceptional a t p)
  have disc : (m : ℝ) * (∑ p ∈ d, F p) ≤ (B : ℝ) * N :=
    bad_sum ha0 ht ht' inside (filter_subset _ _) (fun _ hp => (mem_filter.mp hp).2)
  have reg : (∑ p ∈ u, F p) ≤ 40 * ∑ j ∈ bins B N, g j := by
    refine le_trans (fiber_sum (N := N) g (sample_pos S N)
      (fun p hp => mem_image_of_mem _ (mem_filter.mp hp).1)
      (fun j => good_count ha0 ht j u (filter_subset _ _) (fun _ hp => (mem_filter.mp hp).2))) ?_
    norm_num [bins]
  have tot := band_layer hb hn inside miss
  rw [← sum_filter_add_sum_filter_not (points B) (exceptional a t) F] at tot
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hb0 : (0 : ℝ) < B)
  rw [mul_add, mul_left_comm (↑(a*t^2 : ℕ) : ℝ) (240*m), weighted hb0 hn]
  linarith only [mul_le_mul_of_nonneg_left tot (Nat.cast_nonneg (α := ℝ) m), disc,
    mul_le_mul_of_nonneg_left reg (Nat.cast_nonneg (α := ℝ) m)]

end ThreeDigits

/- For B doubling at each step, the sum of all earlier weights has total
mass at most 8B. The squared norm of the combined weight therefore
increases by at most 24 per block, even when the supports overlap. -/
namespace ThreeDigits
open Finset Filter
open OMA.S_three_digit_palindrome_in_some_base_density_one

def scale (i : ℕ) := 2^(i+1)
def base (i t : ℕ) := scale i * t^2
lemma scale_two (i : ℕ) : 2 ≤ scale i := by unfold scale; rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (by positivity)
lemma base_mono {i m : ℕ} (h : i ≤ m) (t : ℕ) : base i t ≤ base m t := by
  unfold base scale; gcongr; norm_num

lemma base_pos (i : ℕ) {t : ℕ} (ht : 0 < t) : 0 < base i t := by
  unfold base scale; positivity

lemma base_step (i t : ℕ) : base (i+1) t = 2 * base i t := by
  unfold base scale; ring

noncomputable def combined (m t j : ℕ) := ∑ i ∈ range m, weight (base i t) (t^6) j

lemma combined_pos (m t j : ℕ) : 0 ≤ combined m t j :=
  sum_nonneg fun _ _ => w_pos _ _ _

lemma weights_mass {B N : ℕ} (hb : 0 < B) (hn : 0 < N) :
    (∑ j ∈ range (8*N), weight B N j) ≤ 8 * B := by
  have he := weighted hb hn (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul] at he
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hb : (0 : ℝ) < B)
  rw [he]
  have hc : (bins B N).card ≤ 8*B^2 := by rw [← card_points]; exact card_image_le
  calc
    _ ≤ (↑(8*B^2 : ℕ) : ℝ) := Nat.cast_le.mpr hc
    _ = _ := by push_cast; ring

lemma combined_step (m t j : ℕ) :
    combined (m+1) t j = combined m t j + weight (base m t) (t^6) j :=
  sum_range_succ _ _

lemma combined_mass (m : ℕ) {t : ℕ} (ht : 0 < t) :
    (∑ j ∈ range (8*t^6), combined m t j) ≤ 8 * base m t := by
  induction m with
  | zero => simp [combined]
  | succ m ih =>
    simp_rw [combined_step, sum_add_distrib]
    rw [base_step]
    push_cast
    linarith only [ih, weights_mass (base_pos m ht) (pow_pos ht 6)]

lemma energy_step {x y b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : y ≤ 1 / b) :
    (x+y)^2 ≤ x^2 + (2*x+y)/b := by
  calc
    _ = x^2 + (2*x+y)*y := by ring
    _ ≤ x^2 + (2*x+y)*(1 / b) := by gcongr
    _ = _ := by ring

lemma combined_energy (m : ℕ) {t : ℕ} (ht : 0 < t) :
    (∑ j ∈ range (8*t^6), (combined m t j)^2) ≤ 24 * m := by
  induction m with
  | zero => simp [combined]
  | succ m ih =>
    let J := range (8*t^6)
    have hb : 0 < (base m t : ℝ) := Nat.cast_pos.mpr (base_pos m ht)
    simp_rw [combined_step]
    calc
      _ ≤ ∑ j ∈ J, ((combined m t j)^2 +
          (2 * combined m t j + weight (base m t) (t^6) j) / base m t) :=
        sum_le_sum fun j _ => energy_step (combined_pos m t j) (w_pos _ _ _) (w_le _ _ _)
      _ ≤ 24 * (m : ℝ) + 24 := by
        rw [sum_add_distrib, ← sum_div, sum_add_distrib, ← mul_sum]
        apply add_le_add ih
        rw [div_le_iff₀ hb]
        unfold J
        linarith only [combined_mass m ht, weights_mass (base_pos m ht) (pow_pos ht 6)]
      _ = _ := by push_cast; ring

lemma dot_bound (k : ℕ) {t : ℕ} (ht : 0 < t)
    {S : Finset ℕ} (inside : S ⊆ Icc 1 (t^6)) :
    (∑ j ∈ range (8*t^6), combined (k^2) t j * sample S (t^6) j) ≤
      200 * k * ↑(t^6 : ℕ) := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ 24 * (↑(k^2 : ℕ) : ℝ) * (1040 * (↑(t^6 : ℕ) : ℝ)^2) := by
      exact mul_le_mul (combined_energy _ ht) (sample_energy _ (pow_pos ht 6) inside)
        (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ ≤ _ := by
      push_cast
      ring_nf
      gcongr
      norm_num

end ThreeDigits

/- Sum the estimates with m = k² blocks. The combined weight has norm
O(k), so the common exceptional set has size O(N/k). -/
namespace ThreeDigits
open Finset Filter
open OMA.S_three_digit_palindrome_in_some_base_density_one

def ready (m t : ℕ) := ∀ i ∈ range m, scale i ≤ t ∧ m^2 * cost (scale i) * cap (scale i) * 1040 ≤ t

lemma eventually_ready (m : ℕ) : ∀ᶠ t in atTop, ready m t := by
  unfold ready
  refine (eventually_all_finset _).mpr fun i _ => ?_
  exact (eventually_ge_atTop _).and (eventually_ge_atTop _)

lemma in_blocks {t m : ℕ} (ht : 0 < t) (T : ready m t)
    {S : Finset ℕ} (inside : S ⊆ Icc 1 (t^6))
    (miss : ∀ n ∈ S, (base m t)^2 ≤ n ∧ n ∉ A 3) {i : ℕ} (hi : i ∈ range m) :
    (m : ℝ) * S.card ≤ 240 * m *
      (∑ j ∈ range (8*t^6), weight (base i t) (t^6) j * sample S (t^6) j) + 6 * ↑(t^6 : ℕ) := by
  apply one_layer (scale_two i) (T i hi).1 (T i hi).2 inside
  intro b hb n hn
  obtain ⟨hl,hu⟩ := mem_Ico.mp hb
  have hh : b ≤ base m t := hu.le.trans (by
    change 2 * base i t ≤ _; rw [← base_step]; exact base_mono (mem_range.mp hi) t)
  have hlo : t^2 < b := lt_of_lt_of_le
    (lt_mul_of_one_lt_left (by positivity) (scale_two i)) hl
  refine ⟨le_trans (Nat.pow_le_pow_left hh 2) (miss n hn).1, ?_, (miss n hn).2⟩
  apply lt_of_le_of_lt (mem_Icc.mp (inside hn)).2
  rw [show t^6 = (t^2)^3 by ring]
  exact Nat.pow_lt_pow_left hlo (by decide)

lemma blocks {t m : ℕ} (ht : 0 < t) (T : ready m t) (hm : 0 < m)
    {S : Finset ℕ} (inside : S ⊆ Icc 1 (t^6))
    (miss : ∀ n ∈ S, (base m t)^2 ≤ n ∧ n ∉ A 3) :
    (m : ℝ) * S.card ≤ 240 *
      (∑ j ∈ range (8*t^6), combined m t j * sample S (t^6) j) + 6 * ↑(t^6 : ℕ) := by
  have h := sum_le_sum (s := range m) (fun _ hi => in_blocks ht T inside miss hi)
  rw [sum_const, sum_add_distrib, ← mul_sum, sum_comm, sum_const, card_range,
    nsmul_eq_mul, nsmul_eq_mul] at h
  simp_rw [← sum_mul] at h
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : (0 : ℝ) < m)
  rw [mul_add, ← mul_assoc (m : ℝ) 240, mul_comm (m : ℝ) 240]
  exact h

lemma big_miss {t k : ℕ} (ht : 0 < t) (T : ready (k^2) t) (hk : 0 < k)
    {S : Finset ℕ} (inside : S ⊆ Icc 1 (t^6))
    (miss : ∀ n ∈ S, (base (k^2) t)^2 ≤ n ∧ n ∉ A 3) :
    k * S.card ≤ 48006 * t^6 := by
  have h := blocks ht T (by positivity) inside miss
  have h' := dot_bound k ht inside
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : (k : ℝ) * S.card ≤ 48006 * ↑(t^6 : ℕ) := by
    apply le_of_mul_le_mul_left _ hk'
    have h6 := mul_le_mul_of_nonneg_right hk1 (Nat.cast_nonneg (α := ℝ) (t^6))
    rw [Nat.cast_pow] at h
    linarith only [h, h', h6]
  exact_mod_cast hs

end ThreeDigits

/- For each fixed k the discarded initial segment has length Oₖ(t⁴).
Pass from sixth powers to arbitrary N, then let k be arbitrarily large. -/
namespace ThreeDigits
open Finset Filter
open OMA.S_three_digit_palindrome_in_some_base_density_one

noncomputable def misses (N : ℕ) := by
  classical
  exact (Icc 1 N).filter (fun n => n ∉ A 3)

lemma miss_mem {n N : ℕ} : n ∈ misses N ↔ n ∈ Icc 1 N ∧ n ∉ A 3 := by
  classical
  exact mem_filter

lemma miss_mono {N M : ℕ} (h : N ≤ M) : (misses N).card ≤ (misses M).card := by
  apply card_le_card
  intro n hn
  obtain ⟨hl,hu⟩ := miss_mem.mp hn
  exact miss_mem.mpr ⟨Icc_subset_Icc le_rfl h hl, hu⟩

lemma miss_compl (N : ℕ) : (A 3 ∩ Set.Icc 1 N).ncard + (misses N).card = N := by
  classical
  have E : A 3 ∩ Set.Icc 1 N = (↑((Icc 1 N).filter (fun n => n ∈ A 3)) : Set ℕ) := by
    ext
    simp [and_comm]
  rw [E, Set.ncard_coe_finset, misses, card_filter_add_card_filter_not, Nat.card_Icc]
  omega

lemma pow_bound {k : ℕ} (hk : 0 < k) :
    ∀ᶠ t : ℕ in atTop, k * (misses (t^6)).card ≤ 48007 * t^6 := by
  filter_upwards [eventually_gt_atTop 0, eventually_ready (k^2),
    eventually_ge_atTop (k * (scale (k^2))^2)] with t ht T hg
  let B := base (k^2) t
  let S := (misses (t^6)).filter (fun n => B^2 ≤ n)
  have incl : misses (t^6) ⊆ S ∪ range (B^2) := by
    intro n hn
    rcases le_or_gt (B^2) n with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,h⟩)
    · exact mem_union_right _ (mem_range.mpr h)
  have hs : k * S.card ≤ 48006 * t^6 := by
    refine big_miss ht T hk ?_ ?_
    · exact fun _ hn => (miss_mem.mp (mem_filter.mp hn).1).1
    · exact fun _ hn => ⟨(mem_filter.mp hn).2, (miss_mem.mp (mem_filter.mp hn).1).2⟩
  have hs' : k * B^2 ≤ t^6 := by
    calc
      _ = k * (scale (k^2))^2 * t^4 := by unfold B base; ring
      _ ≤ t^2 * t^4 := Nat.mul_le_mul_right _ (hg.trans (Nat.le_self_pow (by decide) _))
      _ = _ := by ring
  have hc := (card_le_card incl).trans (card_union_le _ _)
  rw [card_range] at hc
  have hm := Nat.mul_le_mul_left k hc
  rw [Nat.mul_add] at hm
  omega

lemma next_power {N : ℕ} (hn : 0 < N) : ∃ t : ℕ, N ≤ t^6 ∧ t^6 ≤ 64 * N := by
  have H : ∃ t : ℕ, N ≤ t^6 := ⟨N, Nat.le_self_pow (by decide) _⟩
  let t := Nat.find H
  have ht : N ≤ t^6 := Nat.find_spec H
  refine ⟨t, ht, ?_⟩
  by_cases h : t ≤ 1
  · have := Nat.pow_le_pow_left h 6
    exact this.trans (by norm_num; omega)
  have hl : (t-1)^6 < N := lt_of_not_ge (Nat.find_min H (show t - 1 < t by omega))
  calc
    _ ≤ (2 * (t - 1))^6 := Nat.pow_le_pow_left (by omega) _
    _ = 64 * (t - 1)^6 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hl.le

lemma miss_bound {k : ℕ} (hk : 0 < k) :
    ∀ᶠ N in atTop, k * (misses N).card ≤ 3072448 * N := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (pow_bound hk)
  filter_upwards [eventually_ge_atTop (T^6), eventually_gt_atTop 0] with N hN hn
  obtain ⟨t,hi,hu⟩ := next_power hn
  have ht : T ≤ t := (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp (hN.trans hi)
  exact (Nat.mul_le_mul_left _ (miss_mono hi)).trans ((hT t ht).trans (by omega))

lemma density : Tendsto (fun N : ℕ => ((A 3 ∩ Set.Icc 1 N).ncard : ℝ) / N) atTop (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨k, hk⟩ := exists_nat_gt (3072448 / ε)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk' := (div_lt_iff₀ he).mp hk
  filter_upwards [eventually_gt_atTop 0, miss_bound (Nat.cast_pos.mp hk0)] with N hN H
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h : (k : ℝ) * (misses N).card < ↑k * ε * N :=
    lt_of_le_of_lt (by exact_mod_cast H) (mul_lt_mul_of_pos_right hk' hn)
  have a : ((misses N).card : ℝ) / N < ε := by
    rw [div_lt_iff₀ hn]
    rw [mul_assoc] at h
    exact lt_of_mul_lt_mul_left h hk0.le
  have hc : ((A 3 ∩ Set.Icc 1 N).ncard : ℝ) + (misses N).card = N := by
    exact_mod_cast miss_compl N
  have sub : (N : ℝ) - (A 3 ∩ Set.Icc 1 N).ncard = (misses N).card := by linarith only [hc]
  rw [Real.dist_eq, abs_sub_comm, ← div_self hn.ne', ← sub_div, sub, abs_of_nonneg (by positivity)]
  exact a

end ThreeDigits

theorem OMA.solution : type_of% @OMA.S_three_digit_palindrome_in_some_base_density_one.main :=
  ThreeDigits.density
