import OMAReductions.R_OeisA120424_conjecture1_R1

/-! # Half-Fibonacci gap tails from divisibility counts and individual valuations

For an even transformed value, the sequence averages consecutive odd values until
their difference has lost all its factors of two. Thus a valuation of s gives a
gap of s + 2. Counting exceedances by level then controls the total excess.
-/

-- Credit: @peters

namespace OMA.R_OeisA120424_conjecture1_R1_H2_R1

open OeisA120424 Finset Filter
open scoped Topology

/-- One constant bounds the count of events divisible by each power of two.
The additive allowance permits isolated large valuations. -/
def H1 : Prop :=
  let position := Nat.nth (fun n => f (a n) % 2 = 0)
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ t : ℕ,
    (((range m).filter (fun j => 2 ^ (t + 1) ∣ f (a (position j)))).card : ℝ) ≤
      C * ((m : ℝ) / (((t : ℝ) + 1) * (t + 2)) + 1)

/-- The exponent of two in an individual event is sublinear in its event index. -/
def H2 : Prop :=
  let position := Nat.nth (fun n => f (a n) % 2 = 0)
  Tendsto (fun j : ℕ => (padicValNat 2 (f (a (position j))) : ℝ) / (j + 1)) atTop (𝓝 0)

lemma first_even_after_halvings (b : ℕ → ℕ)
    (step : ∀ i, b (i + 2) = f (b i + b (i + 1))) {i s : ℕ} {q : ℤ}
    (ho : Odd (b i)) (hq : Odd q) (hd : (b (i + 1) : ℤ) - b i = 2 ^ s * q) :
    b (i + (s + 1)) % 2 = 0 ∧ ∀ r ≤ s, Odd (b (i + r)) := by
  induction s generalizing i q with
  | zero =>
    simp only [pow_zero, one_mul] at hd
    constructor
    · change b (i + 1) % 2 = 0
      obtain ⟨v, hv⟩ := hq
      rw [Nat.odd_iff] at ho
      omega
    · intro r hr
      simpa [show r = 0 by omega] using ho
  | succ s ih =>
    rw [show (2 : ℤ) ^ (s + 1) * q = 2 * (2 ^ s * q) by ring] at hd
    have hnext : Odd (b (i + 1)) := by rw [Nat.odd_iff] at ho ⊢; omega
    have hav : 2 * (b (i + 2) : ℤ) = b i + b (i + 1) := by
      rw [Nat.odd_iff] at ho hnext
      rw [step, f, if_pos (by omega : (b i + b (i + 1)) % 2 = 0)]
      omega
    have hd' : (b ((i + 1) + 1) : ℤ) - b (i + 1) = 2 ^ s * (-q) := by
      change (b (i + 2) : ℤ) - b (i + 1) = _
      linarith
    obtain ⟨he, hinner⟩ := ih (i := i + 1) hnext hq.neg hd'
    rw [show i + 1 + (s + 1) = i + (s + 1 + 1) by omega] at he
    refine ⟨he, ?_⟩
    intro r hr
    cases r with
    | zero => simpa using ho
    | succ l =>
      have hh := hinner l (by omega)
      rwa [show i + 1 + l = i + (l + 1) by omega] at hh

lemma transformed_pos (n : ℕ) : 0 < f (a n) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h0 h1 =>
    rw [a]
    change 0 < (if (f (a (n + 1)) + f (a n)) % 2 = 0 then
      (f (a (n + 1)) + f (a n)) / 2 else f (a (n + 1)) + f (a n))
    split_ifs <;> omega

lemma return_index (j : ℕ) :
    let b := fun n => f (a n)
    let P := fun n => b n % 2 = 0
    let pos := Nat.nth P
    pos (j + 1) = pos j + padicValNat 2 (b (pos j)) + 2 := by
  let b := fun n => f (a n)
  let P := fun n => b n % 2 = 0
  let pos := Nat.nth P
  change pos (j + 1) = pos j + padicValNat 2 (b (pos j)) + 2
  have step (n : ℕ) : b (n + 2) = f (b n + b (n + 1)) := by dsimp only [b]; rw [a, Nat.add_comm]
  have cop (n : ℕ) : (b n).Coprime (b (n + 1)) := by
    induction n with
    | zero => decide
    | succ n ih =>
      change (b (n + 1)).Coprime (b (n + 2))
      rw [step]
      apply Nat.Coprime.of_dvd_right _ (Nat.coprime_add_self_right.mpr ih.symm)
      unfold f
      split_ifs
      · exact ⟨2, by omega⟩
      · exact dvd_rfl
  have firstReturn (n : ℕ) (hn : P n) :
      let s := padicValNat 2 (b n)
      P (n + s + 2) ∧ ∀ m, n < m → m < n + s + 2 → ¬ P m := by
    let s := padicValNat 2 (b n)
    let q := Nat.divMaxPow (b n) 2
    have hv : b n = 2 ^ s * q := (Nat.pow_padicValNat_mul_divMaxPow 2 (b n)).symm
    have hq : Odd q := Nat.not_even_iff_odd.mp (fun h => Nat.not_dvd_divMaxPow
      (by decide : 1 < 2) (transformed_pos n).ne' (even_iff_two_dvd.mp h))
    have hqz : Odd (q : ℤ) := by obtain ⟨u, hu⟩ := hq; exact ⟨u, by exact_mod_cast hu⟩
    have ho : Odd (b (n + 1)) := by
      by_contra hno
      have hd := even_iff_two_dvd.mp ((Nat.even_or_odd _).resolve_right hno)
      have ht := Nat.eq_one_of_dvd_coprimes (cop n) (Nat.dvd_of_mod_eq_zero hn) hd
      omega
    have he : b (n + 2) = b n + b (n + 1) := by
      rw [step, f, if_neg]
      rw [Nat.odd_iff] at ho
      change b n % 2 = 0 at hn
      omega
    have hd : (b (n + 2) : ℤ) - b (n + 1) = 2 ^ s * (q : ℤ) := by
      rw [he, Nat.cast_add]
      have hv' : (b n : ℤ) = 2 ^ s * (q : ℤ) := by exact_mod_cast hv
      linarith
    obtain ⟨hterm, hi⟩ := first_even_after_halvings b step (i := n + 1) ho hqz hd
    rw [show n + 1 + (s + 1) = n + s + 2 by omega] at hterm
    refine ⟨hterm, ?_⟩
    intro m hm low
    have hodd := hi (m - (n + 1)) (by omega)
    rw [show n + 1 + (m - (n + 1)) = m by omega, Nat.odd_iff] at hodd
    change b m % 2 ≠ 0
    omega
  have above (N : ℕ) : ∃ n, N ≤ n ∧ P n := by
    induction N with
    | zero => exact ⟨2, by decide, by decide⟩
    | succ k ih =>
      obtain ⟨n, hn, he⟩ := ih
      exact ⟨n + padicValNat 2 (b n) + 2, by omega, (firstReturn n he).1⟩
  have inf : (Set.ofPred P).Infinite := Set.infinite_of_forall_exists_gt (fun n => by
    obtain ⟨m, hm, he⟩ := above (n + 1)
    exact ⟨m, he, by omega⟩)
  have hj : pos j < pos (j + 1) := Nat.nth_strictMono inf (Nat.lt_succ_self j)
  obtain ⟨he, hi⟩ := firstReturn (pos j) (Nat.nth_mem_of_infinite inf j)
  apply le_antisymm
  · by_contra! bad
    have hu := Nat.le_nth_of_lt_nth_succ (p := P) (k := j) bad he
    change _ ≤ pos j at hu
    omega
  · by_contra! bad
    exact hi _ hj bad (Nat.nth_mem_of_infinite inf (j + 1))

lemma reciprocal_sum (K U : ℕ) :
    ∑ t ∈ Ico K U, (1 : ℝ) / (((t : ℝ) + 1) * (t + 2)) ≤ 1 / ((K : ℝ) + 1) := by
  by_cases h : K ≤ U
  · let v := fun t : ℕ => -((1 : ℝ) / ((t : ℝ) + 1))
    have he (t : ℕ) : (1 : ℝ) / (((t : ℝ) + 1) * (t + 2)) = v (t + 1) - v t := by
      dsimp [v]
      push_cast
      have ha : (t : ℝ) + 1 ≠ 0 := by positivity
      have hb : (t : ℝ) + 2 ≠ 0 := by positivity
      rw [show (t : ℝ) + 1 + 1 = t + 2 by ring]
      field_simp
      ring
    simp_rw [he]
    rw [Finset.sum_Ico_sub v h]
    dsimp [v]
    have hp : 0 ≤ (1 : ℝ) / ((U : ℝ) + 1) := by positivity
    linarith
  · have hempty : Ico K U = ∅ := by ext i; simp only [mem_Ico, notMem_empty, iff_false]; omega
    rw [hempty, sum_empty]
    positivity

lemma count_layers (u : ℕ → ℕ) (K m : ℕ) :
    ∑ j ∈ range m, max ((u j : ℝ) - K) 0 =
      ∑ t ∈ Ico K ((range m).sup u), (((range m).filter fun j => t < u j).card : ℝ) := by
  let U := (range m).sup u
  have one (j : ℕ) (hj : j ∈ range m) :
      max ((u j : ℝ) - K) 0 = ∑ t ∈ Ico K U, if t < u j then (1 : ℝ) else 0 := by
    have hu : u j ≤ U := Finset.le_sup hj
    rw [Finset.sum_boole]
    have he : ((Ico K U).filter fun t => t < u j) = Ico K (u j) := by
      ext t
      simp only [mem_filter, mem_Ico]
      omega
    rw [he, Nat.card_Ico]
    by_cases hK : K ≤ u j
    · rw [Nat.cast_sub hK, max_eq_left (by exact_mod_cast (show (0 : ℤ) ≤ (u j : ℤ) - K by omega))]
    · have hle : (u j : ℝ) ≤ K := by exact_mod_cast (show u j ≤ K by omega)
      rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, max_eq_right (by linarith)]
  calc
    _ = ∑ j ∈ range m, ∑ t ∈ Ico K U, if t < u j then (1 : ℝ) else 0 := sum_congr rfl one
    _ = ∑ t ∈ Ico K U, ∑ j ∈ range m, if t < u j then (1 : ℝ) else 0 := sum_comm
    _ = _ := by simp only [sum_boole, U]

lemma aggregate (u : ℕ → ℕ) {C : ℝ} (hC : 0 < C) (m K : ℕ)
    (hcount : ∀ t : ℕ, (((range m).filter fun j => t < u j).card : ℝ) ≤
      C * ((m : ℝ) / (((t : ℝ) + 1) * (t + 2)) + 1)) :
    ∑ j ∈ range m, max ((u j : ℝ) - K) 0 ≤
      C * (m : ℝ) / ((K : ℝ) + 1) + C * ((range m).sup u : ℕ) := by
  let U := (range m).sup u
  rw [count_layers]
  calc
    _ ≤ ∑ t ∈ Ico K U, ((C * m) * ((1 : ℝ) / (((t : ℝ) + 1) * (t + 2))) + C) := by
      apply sum_le_sum
      intro t ht
      exact (hcount t).trans_eq (by simp only [div_eq_mul_inv, one_mul]; ring)
    _ = (C * m) * (∑ t ∈ Ico K U, (1 : ℝ) / (((t : ℝ) + 1) * (t + 2))) +
          C * ((U - K : ℕ) : ℝ) := by
      rw [sum_add_distrib, ←mul_sum, sum_const, Nat.card_Ico, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have hr := mul_le_mul_of_nonneg_left (reciprocal_sum K U) (by positivity : 0 ≤ C * m)
      have hsub := mul_le_mul_of_nonneg_left (show ((U - K : ℕ) : ℝ) ≤ U by exact_mod_cast Nat.sub_le U K) hC.le
      change _ ≤ C * (m : ℝ) / ((K : ℝ) + 1) + C * U
      simp only [div_eq_mul_inv, one_mul] at hr ⊢
      exact add_le_add hr hsub

lemma sublinear_max (u : ℕ → ℕ)
    (h : Tendsto (fun j : ℕ => (u j : ℝ) / (j + 1)) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ => (((range m).sup u : ℕ) : ℝ) / m) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (h.eventually_lt_const he)
  let B := (range J).sup u
  obtain ⟨M, hM⟩ := exists_nat_gt ((B : ℝ) / ε)
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (1 : ℕ)] with m hm hpos
  obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup (range m) (nonempty_range_iff.mpr (by omega)) u
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), hmax]
  apply (div_lt_iff₀ hm').mpr
  by_cases hjJ : j < J
  · have hle : u j ≤ B := Finset.le_sup (Finset.mem_range.mpr hjJ)
    have hmM : (M : ℝ) ≤ m := by exact_mod_cast hm
    have hb := (div_lt_iff₀ he).mp (hM.trans_le hmM)
    have hle' : (u j : ℝ) ≤ B := by exact_mod_cast hle
    linarith
  · have hv := (div_lt_iff₀ (by positivity : (0 : ℝ) < j + 1)).mp (hJ j (by omega))
    have hle : (j : ℝ) + 1 ≤ m := by exact_mod_cast (show j + 1 ≤ m from mem_range.mp hj)
    exact hv.trans_le (mul_le_mul_of_nonneg_left hle he.le)

theorem main : H1 → H2 → OMA.R_OeisA120424_conjecture1_R1.H2 := by
  let b := fun n => f (a n)
  let position := Nat.nth (fun n => b n % 2 = 0)
  let u := fun j => padicValNat 2 (b (position j))
  rintro ⟨C, hC, hfreq⟩ hsub ε he
  have hd (t j : ℕ) : t < u j ↔ 2 ^ (t + 1) ∣ b (position j) :=
    (padicValNat_dvd_iff_le (transformed_pos (position j)).ne').symm
  have hmax := sublinear_max u hsub
  have hε : 0 < ε / (2 * C) := by positivity
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * C / ε)
  filter_upwards [eventually_ge_atTop K₀] with K hK
  have hKcast : (K₀ : ℝ) ≤ K := by exact_mod_cast hK
  have hKsmall : C / ((K : ℝ) + 1) < ε / 2 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have hv := (div_lt_iff₀ he).mp (hK₀.trans_le hKcast)
    linarith
  filter_upwards [hfreq, hmax.eventually_lt_const hε, eventually_ge_atTop (1 : ℕ)] with m hf hm hposm
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have count (t : ℕ) : (((range m).filter fun j => t < u j).card : ℝ) ≤
      C * ((m : ℝ) / (((t : ℝ) + 1) * (t + 2)) + 1) := by
    simpa only [hd, b, position] using hf t
  have bound := aggregate u hC m K count
  have hgap (j : ℕ) : (position (j + 1) : ℝ) = position j + u j + 2 := by
    exact_mod_cast return_index j
  have hexact (j : ℕ) :
      (position (j + 1) : ℝ) - position j - ((K : ℝ) + 2) = (u j : ℝ) - K := by rw [hgap]; ring
  change (∑ j ∈ range m, max ((position (j + 1) : ℝ) - position j - ((K : ℝ) + 2)) 0) / (m : ℝ) ≤ ε
  simp_rw [hexact]
  apply (div_le_iff₀ hm').mpr
  have hbig := (div_lt_iff₀ hm').mp hm
  have hprod := mul_lt_mul_of_pos_left hbig hC
  have hden : C * (ε / (2 * C) * (m : ℝ)) = (ε / 2) * m := by field_simp
  rw [hden] at hprod
  have hsmall := mul_lt_mul_of_pos_right hKsmall hm'
  have hterm : C * (m : ℝ) / ((K : ℝ) + 1) = C / ((K : ℝ) + 1) * m := by ring
  rw [hterm] at bound
  linarith

end OMA.R_OeisA120424_conjecture1_R1_H2_R1
