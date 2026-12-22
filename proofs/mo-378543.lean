import OMAStatements.S_mo_378543

namespace OMA.S_mo_378543

def arity (n : ℕ) : ℕ := 3 * n ^ 3

def weightSum (n : ℕ) : ℕ := n * (n + 1) / 2

def momentIndex (n : ℕ) : ℕ := weightSum n + n ^ 3

def admissible (n L : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p - 1 ∣ n →
    Nat.ModEq (p ^ (1 + n.factorization p + if p = 2 then 1 else 0)) L (arity n)

noncomputable def charOne (x : ℝ) : ℂ :=
  Complex.exp (↑(2 * Real.pi * x) * Complex.I)

noncomputable def polySum (n X : ℕ) (b : Fin n → ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc 1 X, charOne (∑ j : Fin n, b j * (x : ℝ) ^ (j.val + 1))

noncomputable def twistSum (n X : ℕ) (a t : ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc 1 X, charOne (a * (x : ℝ) ^ n + t * x)

def Moments (n : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
    (∫ b in Set.Icc (0 : Fin n → ℝ) 1, ‖polySum n X b‖ ^ (2 * momentIndex n)) ≤
      C * (X : ℝ) ^ ((2 * (momentIndex n : ℝ) - weightSum n) + 1 / 1000) ∧
    (∫ a in Set.Icc (0 : ℝ) 1, ‖twistSum n X a 0‖ ^ (2 * momentIndex n)) ≤
      C * (X : ℝ) ^ ((2 * (momentIndex n : ℝ) - n) + 1 / 1000)

noncomputable def arcScale (X : ℕ) : ℝ := (X : ℝ) ^ (1 / 8 : ℝ)

def Major (n X : ℕ) (a : ℝ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ arcScale X ∧
    ∃ u : ℤ, |a - (u : ℝ) / q| ≤ arcScale X / (X : ℝ) ^ n

def MinorBound (n : ℕ) : Prop :=
  ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ a t : ℝ, ¬ Major n X a →
    ‖twistSum n X a t‖ ≤ (X : ℝ) ^ (1 - 1 / (100 * (momentIndex n : ℝ)) : ℝ)

def sievePrimes (Z : ℕ) : Finset ℕ :=
  (Finset.range (Z + 1)).filter Nat.Prime

def sieveMod (Z : ℕ) : ℕ := ∏ p ∈ sievePrimes Z, p

noncomputable def density (Z : ℕ) : ℝ :=
  ∏ p ∈ sievePrimes Z, (1 - 1 / (p : ℝ))

noncomputable def sieveWt (Z x : ℕ) : ℝ :=
  if x.Coprime (sieveMod Z) then (density Z)⁻¹ else 0

noncomputable def complete (n Z q a : ℕ) : ℂ :=
  (∑ x ∈ Finset.range (sieveMod Z * q),
    (sieveWt Z x : ℂ) * charOne ((a : ℝ) * (x : ℝ) ^ n / q)) /
    ((sieveMod Z : ℂ) * q)

def reduced (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun a => a.Coprime q)

noncomputable def absLevel (n Z r q : ℕ) : ℝ :=
  ∑ a ∈ reduced q, ‖complete n Z q a‖ ^ r

noncomputable def level (n Z L q : ℕ) : ℂ :=
  ∑ a ∈ reduced q, complete n Z q a ^ arity n * charOne (-(a : ℝ) * L / q)

def SeriesBounds (n : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ Z : ℕ,
    Summable (fun j : ℕ => absLevel n Z (arity n) (j + 1)) ∧
    Summable (fun j : ℕ => absLevel n Z (arity n - 2) (j + 1)) ∧
    ∀ L : ℕ, admissible n L → c ≤ (∑' j : ℕ, level n Z L (j + 1)).re

def solutions (n r X L Z : ℕ) : Finset (Fin r → Fin X) :=
  Finset.univ.filter fun x =>
    (∑ i, ((x i).val + 1) ^ n) = L ∧ ∀ i, ((x i).val + 1).Coprime (sieveMod Z)

def fixedPair (n X L : ℕ) (i j : Fin (arity n)) (u v : ℕ) :
    Finset (Fin (arity n) → Fin X) :=
  Finset.univ.filter fun x =>
    i ≠ j ∧ (∑ k, ((x k).val + 1) ^ n) = L ∧
      (x i).val + 1 = u ∧ (x j).val + 1 = v

def CountBounds (n : ℕ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ∀ L : ℕ, ∀ i j : Fin (arity n), ∀ u v : ℕ,
    ((fixedPair n X L i j u v).card : ℝ) ≤ C * (X : ℝ) ^ (arity n - 2 - n)) ∧
  (∃ c : ℝ, 0 < c ∧ ∀ Z : ℕ, 3 ≤ Z → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    admissible n L → ∃ X : ℕ, 1 ≤ X ∧
      c * density Z ^ arity n * (X : ℝ) ^ (arity n - n) ≤
        ((solutions n (arity n) X L Z).card : ℝ))

def Progression (n : ℕ) : Prop :=
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → admissible n L →
    ∃ a : Fin (arity n) → ℕ, (∀ i, 0 < a i) ∧
      Pairwise (fun i j => (a i).Coprime (a j)) ∧ (∑ i, a i ^ n) = L

section
open MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section

private theorem ch_add (a b : ℝ) :
    charOne (a + b) = charOne a * charOne b := by
  simp only [charOne, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem ch_conj (a : ℝ) : conj (charOne a) = charOne (-a) := by
  unfold charOne
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    mul_neg, Complex.ofReal_neg, neg_mul]

private theorem ch_norm (a : ℝ) : ‖charOne a‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

private theorem ch_sum {α : Type} (s : Finset α) (f : α → ℝ) :
    charOne (∑ i ∈ s, f i) = ∏ i ∈ s, charOne (f i) := by
  simp only [charOne, mul_sum, Complex.ofReal_sum, sum_mul, Complex.exp_sum]

private theorem ch_int (k : ℤ) :
    (∫ x in Set.Icc (0 : ℝ) 1, charOne (x * k)) = if k = 0 then 1 else 0 := by
  by_cases h : k = 0
  · simp [h, charOne, Measure.real, Real.volume_Icc]
  rw [if_neg h, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  let w : ℂ := k * (2 * Real.pi * Complex.I)
  have hw : w ≠ 0 := by
    unfold w
    exact mul_ne_zero (by exact_mod_cast h)
      (mul_ne_zero (by exact_mod_cast (by positivity : (2 : ℝ) * Real.pi ≠ 0)) Complex.I_ne_zero)
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => Complex.exp (y * w) / w)
      (charOne (x * k)) x := by
    have h0 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 x := by
      exact Complex.ofRealCLM.hasDerivAt
    have h1 := ((h0.mul_const w).cexp).div_const w
    change HasDerivAt _ (Complex.exp ((x : ℂ) * w) * ((1 : ℂ) * w) / w) x at h1
    rw [one_mul, mul_div_cancel_right₀ _ hw] at h1
    convert h1 using 1
    simp only [charOne, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
    congr 1
    unfold w
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (by unfold charOne; exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  have he : Complex.exp w = 1 := by
    unfold w
    convert Complex.exp_int_mul_two_pi_mul_I k using 2
  simp [he]

private def ev {n : ℕ} (v : Fin n → ℤ) (b : Fin n → ℝ) :=
  charOne (∑ j, b j * (v j : ℝ))

private theorem ev_cont {n : ℕ} (v : Fin n → ℤ) : Continuous (ev v) := by
  unfold ev charOne
  fun_prop

private theorem ev_norm {n : ℕ} (v : Fin n → ℤ) (b : Fin n → ℝ) :
    ‖ev v b‖ = 1 := ch_norm _

private theorem ev_add {n : ℕ} (v w : Fin n → ℤ) (b : Fin n → ℝ) :
    ev (v + w) b = ev v b * ev w b := by
  simp [ev, mul_add, sum_add_distrib, ch_add]

private theorem ev_sub {n : ℕ} (v w : Fin n → ℤ) (b : Fin n → ℝ) :
    ev (v - w) b = ev v b * conj (ev w b) := by
  simp only [ev, Pi.sub_apply, Int.cast_sub, mul_sub, sum_sub_distrib]
  rw [sub_eq_add_neg, ch_add, ch_conj]

private theorem ev_sum {n : ℕ} {α : Type} (s : Finset α) (f : α → Fin n → ℤ)
    (b : Fin n → ℝ) :
    ev (∑ i ∈ s, f i) b = ∏ i ∈ s, ev (f i) b := by
  simp only [ev, Finset.sum_apply, Int.cast_sum, mul_sum]
  rw [sum_comm, ch_sum]

private theorem ev_int {n : ℕ} (v : Fin n → ℤ) :
    (∫ b in Set.Icc (0 : Fin n → ℝ) 1, ev v b) = if v = 0 then 1 else 0 := by
  classical
  have he : Set.Icc (0 : Fin n → ℝ) 1 = Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext b
    simp [Set.mem_Icc, Pi.le_def]
  simp only [ev, ch_sum, he]
  rw [show (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ => volume) from rfl,
    Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod (f := fun j (t : ℝ) => charOne (t * v j))]
  simp only [ch_int]
  by_cases h : v = 0
  · simp [h]
  · rw [if_neg h]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ j) (if_neg hj)

private def wave {n : ℕ} {α : Type} (s : Finset α) (f : α → Fin n → ℤ)
    (b : Fin n → ℝ) : ℂ := ∑ x ∈ s, ev (f x) b

private theorem wave_cont {n : ℕ} {α : Type} (s : Finset α) (f : α → Fin n → ℤ) :
    Continuous (wave s f) := by
  unfold wave
  exact continuous_finsetSum _ fun _ _ => ev_cont _

private def pairsEq {α β γ : Type} [DecidableEq γ]
    (s : Finset α) (t : Finset β) (f : α → γ) (g : β → γ) : ℝ :=
  ∑ x ∈ s, ∑ y ∈ t, if f x = g y then (1 : ℝ) else 0

private theorem inner_int {n : ℕ} {α β : Type} (s : Finset α) (t : Finset β)
    (f : α → Fin n → ℤ) (g : β → Fin n → ℤ) :
    (∫ b in Set.Icc (0 : Fin n → ℝ) 1, wave s f b * conj (wave t g b)) =
      (pairsEq s t f g : ℂ) := by
  simp only [wave, map_sum, sum_mul]
  simp only [mul_sum, ← ev_sub]
  rw [integral_finsetSum _ (fun i _ =>
    (continuous_finsetSum _ (fun j _ => ev_cont _)).integrableOn_Icc)]
  unfold pairsEq
  simp only [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (ev_cont _).integrableOn_Icc)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ev_int]
  by_cases h : f i = g j <;> simp [sub_eq_zero, h]

private def energy {n : ℕ} (F : (Fin n → ℝ) → ℂ) : ℝ :=
  ∫ b in Set.Icc (0 : Fin n → ℝ) 1, ‖F b‖ ^ 2

private theorem cast_intM {α : Type} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    ((∫ x, f x ∂μ : ℝ) : ℂ) = ∫ x, (f x : ℂ) ∂μ := by
  symm
  apply integral_ofReal

private theorem diag_int {n : ℕ} {α : Type} (s : Finset α) (f : α → Fin n → ℤ) :
    energy (wave s f) = pairsEq s s f f := by
  apply Complex.ofReal_injective
  rw [← inner_int, energy, cast_intM]
  simp [Complex.mul_conj, Complex.sq_norm]

private theorem pairs_bound {n : ℕ} {α : Type} (s : Finset α) (f : α → Fin n → ℤ)
    (u : Fin n → ℤ) :
    pairsEq s s f (fun y => f y + u) ≤ energy (wave s f) := by
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← inner_int]
  apply (norm_integral_le_integral_norm _).trans
  apply le_of_eq
  unfold energy
  apply integral_congr_ae
  filter_upwards with b
  simp only [norm_mul, RCLike.norm_conj, wave, ev_add, ← sum_mul, ev_norm, mul_one, pow_two]

private def vec (n : ℕ) (x : ℤ) : Fin n → ℤ := fun j => x ^ (j.val + 1)

private def vals {X : ℕ} (x : Fin X) : ℤ := (x.val : ℤ) + 1

private def tot (n : ℕ) {r X : ℕ} (x : Fin r → Fin X) : Fin n → ℤ :=
  ∑ i, vec n (vals (x i))

private def moment (n r X : ℕ) : ℝ :=
  ∫ b in Set.Icc (0 : Fin n → ℝ) 1, ‖polySum n X b‖ ^ (2 * r)

private theorem pos_sum {M : Type} [AddCommMonoid M] (X : ℕ) (f : ℕ → M) :
    ∑ x ∈ Finset.Icc 1 X, f x = ∑ x : Fin X, f (x.val + 1) := by
  symm
  apply sum_bij (fun x _ => x.val + 1)
  · intro x _
    exact mem_Icc.mpr ⟨by omega, x.isLt⟩
  · intro x _ y _ h
    exact Fin.ext (by omega)
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_Icc.mp hx
    exact ⟨⟨x - 1, by omega⟩, mem_univ _, by simp [Nat.sub_add_cancel h1]⟩
  · intros
    rfl

private theorem poly_eq (n X : ℕ) : polySum n X = wave univ (fun i : Fin X => vec n (vals i)) := by
  funext b
  rw [polySum, pos_sum]
  simp [wave, ev, vec, vals]

private theorem poly_cont (n X : ℕ) : Continuous (polySum n X) := by
  rw [poly_eq]
  exact wave_cont _ _

private theorem wave_pow {n : ℕ} {α : Type} [Fintype α] (r : ℕ) (f : α → Fin n → ℤ) :
    wave univ (fun x : Fin r → α => ∑ i, f (x i)) =
      fun b => wave univ f b ^ r := by
  classical
  funext b
  simp only [wave, ev_sum, Fintype.sum_pow]

private theorem moment_eq (n r X : ℕ) :
    moment n r X = pairsEq univ univ (@tot n r X) (@tot n r X) := by
  rw [← diag_int]
  unfold tot
  rw [wave_pow r (fun i : Fin X => vec n (vals i)), ← poly_eq]
  simp only [energy, moment, norm_pow, ← pow_mul, mul_comm r 2]

private theorem moment_nonneg (n r X : ℕ) : 0 ≤ moment n r X :=
  integral_nonneg (fun _ => by positivity)

private theorem moment_triv (n r X : ℕ) : moment n r X ≤ (X : ℝ) ^ (2 * r) := by
  rw [moment_eq, pairsEq]
  calc
    _ ≤ ∑ _x : Fin r → Fin X, ∑ _y : Fin r → Fin X, (1 : ℝ) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      split <;> norm_num
    _ = _ := by simp [two_mul, pow_add]

private theorem twist_int (n r X : ℕ) :
    (∫ a in Set.Icc (0 : ℝ) 1, ‖twistSum n X a 0‖ ^ (2 * r)) =
      pairsEq univ univ (fun x : Fin r → Fin X => ∑ i, vals (x i) ^ n)
        (fun y : Fin r → Fin X => ∑ i, vals (y i) ^ n) := by
  let F : (Fin r → Fin X) → ℤ := fun x => ∑ i, vals (x i) ^ n
  have h (a : ℝ) : twistSum n X a 0 ^ r = ∑ x, charOne (a * (F x : ℝ)) := by
    rw [twistSum, pos_sum, Fintype.sum_pow]
    simp [F, vals, mul_sum, ch_sum]
  apply Complex.ofReal_injective
  rw [cast_intM]
  have h2 (a : ℝ) : ((‖twistSum n X a 0‖ ^ (2 * r) : ℝ) : ℂ) =
      ∑ x, ∑ y, charOne (a * ((F x - F y : ℤ) : ℝ)) := by
    rw [mul_comm 2 r, pow_mul, ← norm_pow, Complex.sq_norm, ← Complex.mul_conj, h]
    simp only [map_sum, sum_mul]
    simp only [mul_sum, ch_conj, ← ch_add, Int.cast_sub, mul_sub]
    simp only [sub_eq_add_neg]
  simp only [h2]
  have hct (x y : Fin r → Fin X) :
      Continuous (fun a : ℝ => charOne (a * ((F x - F y : ℤ) : ℝ))) := by
    unfold charOne
    fun_prop
  rw [integral_finsetSum _ (fun x _ =>
    (continuous_finsetSum _ (fun y _ => hct x y)).integrableOn_Icc)]
  unfold pairsEq
  simp only [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => (hct x y).integrableOn_Icc)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ch_int]
  change (if F x - F y = 0 then (1 : ℂ) else 0) =
    Complex.ofReal (if F x = F y then 1 else 0)
  by_cases he : F x = F y <;> simp [sub_eq_zero, he]

private theorem weight_step (n : ℕ) :
    weightSum (n+1) = weightSum n + (n+1) := by
  unfold weightSum
  rw [show (n+1) * (n+1+1) = n * (n+1) + 2 * (n+1) by ring]
  omega

private theorem weight_eq (n : ℕ) : (∑ j : Fin n, (j.val + 1)) = weightSum n := by
  induction n with
  | zero => simp [weightSum]
  | succ n ih => simp [Fin.sum_univ_castSucc, ih, weight_step]

private theorem tot_bounds {n r X : ℕ} (x : Fin r → Fin X) (j : Fin n) :
    0 ≤ tot n x j ∧ tot n x j ≤ (r : ℤ) * X ^ (j.val + 1) := by
  rw [tot, Finset.sum_apply]
  constructor
  · apply sum_nonneg
    intro i _
    unfold vec vals
    positivity
  calc
    _ ≤ ∑ _i : Fin r, (X : ℤ) ^ (j.val + 1) := by
      refine sum_le_sum fun i _ => pow_le_pow_left₀ ?_ ?_ _
      · unfold vals
        positivity
      · unfold vals
        exact_mod_cast (x i).isLt
    _ = _ := by simp

private theorem projection (n r X : ℕ) (hX : 1 ≤ X) :
    (∫ a in Set.Icc (0 : ℝ) 1, ‖twistSum (n+1) X a 0‖ ^ (2 * r)) ≤
      ((2 * (r : ℝ) + 1) ^ n * (X : ℝ) ^ weightSum n) * moment (n+1) r X := by
  classical
  let A := Fin r → Fin X
  let F : A → Fin (n+1) → ℤ := tot (n+1)
  let L : A → ℤ := fun x => ∑ i, vals (x i) ^ (n+1)
  let B := fun j : Fin n => r * X ^ (j.val + 1)
  let U := (j : Fin n) → Fin (2 * B j + 1)
  let d : U → Fin (n+1) → ℤ := fun u => Fin.snoc
    (fun j : Fin n => ((u j).val : ℤ) - B j) 0
  have hd (x y : A) (h : L x = L y) : ∃ u : U, F x = F y + d u := by
    have hB (z : A) (j : Fin n) : 0 ≤ F z j.castSucc ∧ F z j.castSucc ≤ (B j : ℤ) := by
      simpa [B, F] using tot_bounds (n := n+1) z j.castSucc
    let v := fun j : Fin n => F x j.castSucc - F y j.castSucc + B j
    have hv (j : Fin n) : 0 ≤ v j ∧ v j ≤ 2 * (B j : ℤ) := by
      have := hB x j
      have := hB y j
      unfold v
      omega
    refine ⟨fun j => ⟨(v j).toNat, by have := hv j; omega⟩, ?_⟩
    funext j
    cases j using Fin.lastCases with
    | last =>
      simpa [F, tot, vec, d, Finset.sum_apply, L] using h
    | cast j =>
      have := hv j
      simp only [Pi.add_apply, d, Fin.snoc_castSucc, Int.toNat_of_nonneg this.1]
      unfold v
      ring
  have hc : (Fintype.card U : ℝ) ≤ (2 * (r : ℝ) + 1) ^ n * (X : ℝ) ^ weightSum n := by
    simp only [U, Fintype.card_pi, Fintype.card_fin, B, Nat.cast_prod, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    calc
      _ ≤ ∏ j : Fin n, (2 * (r : ℝ) + 1) * (X : ℝ) ^ (j.val + 1) := by
        refine prod_le_prod (fun j _ => by positivity) fun j _ => ?_
        have : (1 : ℝ) ≤ (X : ℝ) ^ (j.val + 1) := one_le_pow₀ (by exact_mod_cast hX)
        linarith
      _ = _ := by rw [prod_mul_distrib, prod_pow_eq_pow_sum, weight_eq]; simp
  rw [twist_int]
  calc
    pairsEq univ univ L L ≤ ∑ u : U, pairsEq univ univ F (fun y => F y + d u) := by
      unfold pairsEq
      rw [sum_comm (s := (univ : Finset U))]
      apply sum_le_sum
      intro x _
      rw [sum_comm (s := (univ : Finset U))]
      apply sum_le_sum
      intro y _
      split
      · rename_i h
        obtain ⟨u,hu⟩ := hd x y h
        apply le_trans _ (single_le_sum (f := fun v => if F x = F y + d v then (1 : ℝ) else 0)
          (fun _ _ => by split <;> norm_num) (mem_univ u))
        simp [hu]
      · exact sum_nonneg fun _ _ => by split <;> norm_num
    _ ≤ ∑ _u : U, moment (n+1) r X := by
      refine sum_le_sum fun u _ => ?_
      rw [moment_eq, ← diag_int]
      exact pairs_bound _ _ _
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (moment_nonneg ..)

private def etaM (n i : ℕ) : ℝ := weightSum n * (1 - 1 / (n : ℝ)) ^ i

private def exponentM (n r i : ℕ) : ℝ := 2 * (r : ℝ) - weightSum n + etaM n i

private theorem twice_weightM (n : ℕ) : 2 * weightSum n = n*n + n := by
  induction n with
  | zero => simp [weightSum]
  | succ n ih =>
    rw [weight_step, mul_add, ih]
    ring

private theorem weight_le (n : ℕ) : n ≤ weightSum n := by
  induction n with
  | zero => omega
  | succ n ih => rw [weight_step]; omega

private theorem eta_small_aux (n : ℕ) (hn : 13 ≤ n) :
    (weightSum n : ℝ) * (2/5 : ℝ) ^ n ≤ 1/1000 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [weightSum]
  | succ n hn ih =>
    rw [weight_step, Nat.cast_add, Nat.cast_add, Nat.cast_one, pow_succ, ← mul_assoc,
      mul_right_comm]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h1 : (13 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (n : ℝ) ≤ weightSum n := by exact_mod_cast weight_le n
    linarith

private theorem eta_small (n : ℕ) (hn : 13 ≤ n) :
    etaM n (n^2) ≤ 1/1000 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : (0 : ℝ) < n := zero_lt_one.trans_le hn'
  have ha : 0 ≤ 1 - 1 / (n : ℝ) :=
    sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  have hb : (1 - 1 / (n : ℝ)) ^ n ≤ 2/5 := by
    calc
      _ ≤ Real.exp (-(1 / (n : ℝ))) ^ n :=
        pow_le_pow_left₀ ha (by linarith [Real.add_one_le_exp (-(1 / (n : ℝ)))]) _
      _ = Real.exp (-1) := by rw [← Real.exp_nat_mul, mul_neg, one_div, mul_inv_cancel₀ hp.ne']
      _ ≤ 2/5 := by
        rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
        linarith [Real.exp_one_gt_d9]
  unfold etaM
  rw [pow_two n, pow_mul]
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg ha _) hb n)
    (Nat.cast_nonneg _)) (eta_small_aux n hn)

private def boundM (n r : ℕ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → moment n r X ≤ C * (X : ℝ) ^ a

private def costM (n r : ℕ) : ℝ :=
  n + ((2 * r + (weightSum n - n) : ℕ) : ℝ) / n

private def stepM (n r : ℕ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ X : ℕ, 1 ≤ X → ∃ U : ℕ, 1 ≤ U ∧
    (U : ℝ) ≤ D * (X : ℝ) ^ (1 - 1 / (n : ℝ)) ∧
    moment n (r+n) X ≤ D * (X : ℝ) ^ costM n r * moment n r U

private theorem apply_stepM {n r i : ℕ} (hn : 13 ≤ n) (hr : weightSum n ≤ r)
    (hs : stepM n r) (hb : boundM n r (exponentM n r i)) :
    boundM n (r+n) (exponentM n (r+n) (i+1)) := by
  obtain ⟨D,hD,hDU⟩ := hs
  obtain ⟨C,hC,hCU⟩ := hb
  let a := exponentM n r i
  let b := 1 - 1 / (n : ℝ)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : (0 : ℝ) < n := zero_lt_one.trans_le hn'
  have hbp : 0 ≤ b := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  have hap : 0 ≤ a := by
    have h : (weightSum n : ℝ) ≤ r := by exact_mod_cast hr
    have he : 0 ≤ etaM n i := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hbp _)
    unfold a exponentM
    linarith
  have he : costM n r + b * a = exponentM n (r+n) (i+1) := by
    unfold a b costM exponentM etaM
    rw [Nat.cast_add, Nat.cast_sub (weight_le n), pow_succ]
    push_cast
    have hw : 2 * (weightSum n : ℝ) = (n : ℝ)*n + n := by exact_mod_cast twice_weightM n
    generalize (1 - 1 / (n : ℝ)) ^ i = u
    field_simp
    linarith only [hw]
  refine ⟨D * C * D ^ a, by positivity, ?_⟩
  intro X hX
  have hxp : (0 : ℝ) < X := by exact_mod_cast hX
  obtain ⟨U,hU,hUd,hM⟩ := hDU X hX
  calc
    _ ≤ D * (X : ℝ) ^ costM n r * (C * (D * (X : ℝ) ^ b) ^ a) := by
      refine hM.trans (mul_le_mul_of_nonneg_left ((hCU U hU).trans ?_) (by positivity))
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hUd hap) hC.le
    _ = _ := by
      rw [Real.mul_rpow hD.le (by positivity), ← Real.rpow_mul hxp.le,
        ← he, Real.rpow_add hxp]
      ring

private theorem iterateM (n : ℕ) (hn : 13 ≤ n)
    (hs : ∀ r : ℕ, weightSum n ≤ r → stepM n r) (i : ℕ) :
    boundM n (weightSum n + i*n) (exponentM n (weightSum n + i*n) i) := by
  induction i with
  | zero =>
    refine ⟨1, by norm_num, fun X _ => ?_⟩
    simp only [zero_mul, add_zero, exponentM, etaM, pow_zero, mul_one, sub_add_cancel, one_mul]
    rw [show 2 * (weightSum n : ℝ) = ((2 * weightSum n : ℕ) : ℝ) by simp,
      Real.rpow_natCast]
    exact moment_triv ..
  | succ i ih =>
    rw [Nat.succ_mul, ← add_assoc]
    exact apply_stepM hn (by omega) (hs _ (by omega)) ih

private theorem mixedM (n : ℕ) (hn : 13 ≤ n)
    (hs : ∀ r : ℕ, weightSum n ≤ r → stepM n r) :
    boundM n (momentIndex n) ((2 * (momentIndex n : ℝ) - weightSum n) + 1 / 1000) := by
  have h := iterateM n hn hs (n^2)
  rw [show weightSum n + n ^ 2 * n = momentIndex n by unfold momentIndex; ring] at h
  obtain ⟨C,hC,hM⟩ := h
  refine ⟨C,hC, fun X hX => (hM X hX).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX)
    (add_le_add le_rfl (eta_small n hn))

private theorem moments_of_mixed (n : ℕ) (hn : 13 ≤ n)
    (hm : boundM n (momentIndex n) ((2 * (momentIndex n : ℝ) - weightSum n) + 1 / 1000)) :
    Moments n := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨C,hC,hM⟩ := hm
    let r := momentIndex (n+1)
    let A := (2 * (r : ℝ) + 1) ^ n
    have hA : 0 < A := by unfold A; positivity
    refine ⟨max C (A * C), lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
    intro X hX
    have hxp : (0 : ℝ) < X := by exact_mod_cast hX
    constructor
    · exact (hM X hX).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · refine le_trans (projection n r X hX) ?_
      calc
        _ ≤ A * (X : ℝ) ^ weightSum n *
            (C * (X : ℝ) ^ (2 * (r : ℝ) - weightSum (n+1) + 1/1000)) :=
          mul_le_mul_of_nonneg_left (hM X hX) (by positivity)
        _ = A * C * (X : ℝ) ^ (2 * (r : ℝ) - ((n+1 : ℕ) : ℝ) + 1/1000) := by
          rw [← Real.rpow_natCast (X : ℝ) (weightSum n), weight_step, Nat.cast_add,
            mul_mul_mul_comm A _ C _, ← Real.rpow_add hxp]
          congr 2
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

section
open Polynomial
variable {R : Type} [CommRing R] {n : ℕ}

private def polM (x : Fin n → R) : R[X] := ∏ i, (1 + C (x i) * X)
private def omM (x : Fin n → R) (i : Fin n) : R[X] :=
  ∏ j ∈ univ.erase i, (1 + C (x j) * X)

private theorem derivM (x : Fin n → R) (k : ℕ) :
    (polM x).coeff (k+1) * ((k+1 : ℕ) : R) =
      ∑ i, x i * (omM x i).coeff k := by
  rw [Nat.cast_add, Nat.cast_one, ← coeff_derivative]
  let f : Fin n → R[X] := fun i => 1 + C (x i) * X
  have hf (i : Fin n) : derivative (f i) = C (x i) := by simp [f]
  have hd (s : Finset (Fin n)) : derivative (∏ i ∈ s, f i) =
      ∑ i ∈ s, C (x i) * ∏ j ∈ s.erase i, f j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi, derivative_mul, hf, ih, sum_insert hi, erase_insert hi]
      have hs : (∑ j ∈ s, C (x j) * ∏ a ∈ (insert i s).erase j, f a) =
          f i * (∑ j ∈ s, C (x j) * ∏ a ∈ s.erase j, f a) := by
        rw [mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
        have he : (insert i s).erase j = insert i (s.erase j) := by
          ext a
          simp only [mem_erase, mem_insert]
          grind
        have hnot : i ∉ s.erase j := fun h => hi (mem_erase.mp h).2
        rw [he, prod_insert hnot]
        ring
      rw [hs]
  have hc (s : Finset (Fin n)) (g : Fin n → R[X]) :
      (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi, coeff_add, ih, sum_insert hi]
  change (derivative (∏ i, f i)).coeff k =
    ∑ i, x i * (∏ j ∈ univ.erase i, f j).coeff k
  rw [hd, hc]
  simp only [coeff_C_mul]

private theorem polM_split (x : Fin n → R) (i : Fin n) :
    polM x = omM x i + (C (x i) * omM x i) * X := by
  rw [polM, ← mul_prod_erase _ _ (mem_univ i)]
  simp only [omM, add_mul, one_mul]
  ring

private theorem topM (x : Fin n → R) (s : Finset (Fin n)) (k : ℕ) (hk : s.card ≤ k) :
    (∏ i ∈ s, (1 + C (x i) * X)).coeff k =
      if s.card = k then ∏ i ∈ s, x i else 0 := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp [coeff_one, eq_comm]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hk ⊢
    cases k with
    | zero => omega
    | succ k =>
      rw [prod_insert hi, prod_insert hi, add_mul, one_mul,
        mul_right_comm (C (x i)) X, coeff_add, coeff_mul_X, coeff_C_mul,
        ih (k+1) (by omega), ih k (by omega)]
      simp only [if_neg (show s.card ≠ k + 1 by omega), zero_add, Nat.succ.injEq]
      split <;> simp_all

private theorem polM_eq {x y : Fin n → R} (hpow : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      ∑ i, x i ^ j = ∑ i, y i ^ j) (hu : ∀ j : ℕ, 1 ≤ j → j ≤ n → IsUnit (j : R)) :
    ∏ i, x i = ∏ i, y i := by
  have aux (k : ℕ) (h : ∀ a ≤ k, (polM x).coeff a = (polM y).coeff a)
      (j : ℕ) (hj : 1 ≤ j) (hjk : j+k ≤ n) :
      ∑ i, x i ^ j * (omM x i).coeff k = ∑ i, y i ^ j * (omM y i).coeff k := by
    induction k generalizing j with
    | zero =>
      have h0 (z : Fin n → R) (i : Fin n) :
          (omM z i).coeff 0 = (polM z).coeff 0 := by
        rw [polM_split z i, coeff_add, coeff_mul_X_zero, add_zero]
      simp only [h0, ← sum_mul, h 0 le_rfl, hpow j hj (by omega)]
    | succ k ih =>
      have h1 (z : Fin n → R) :
          ∑ i, z i ^ j * (omM z i).coeff (k+1) =
            (∑ i, z i ^ j) * (polM z).coeff (k+1) -
              ∑ i, z i ^ (j+1) * (omM z i).coeff k := by
        rw [sum_mul, ← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        rw [polM_split z i, coeff_add, coeff_mul_X, coeff_C_mul, pow_succ]
        ring
      rw [h1 x, h1 y, hpow j hj (by omega), h _ le_rfl,
        ih (fun a ha => h a (by omega)) (j+1) (by omega) (by omega)]
  have hc (k : ℕ) (hk : k ≤ n) : (polM x).coeff k = (polM y).coeff k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero =>
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero,
          polM, polM, eval_prod, eval_prod]
        simp
      | succ k =>
        apply (hu (k+1) (by omega) hk).mul_left_cancel
        rw [mul_comm ((↑(k+1 : ℕ)) : R), mul_comm ((↑(k+1 : ℕ)) : R), derivM, derivM]
        simpa only [pow_one] using
          aux k (fun a ha => ih a (by omega) (by omega)) 1 le_rfl (by omega)
  have ht (z : Fin n → R) : (polM z).coeff n = ∏ i, z i := by
    simpa [polM] using topM z univ n (by simp)
  rw [← ht, ← ht y]
  exact hc n le_rfl

end

private theorem shiftM {α : Type} [Fintype α] {x y : α → ℤ}
    {m n : ℕ} (h : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      (∑ i, ((x i : ℤ) : ZMod m) ^ j) = ∑ i, ((y i : ℤ) : ZMod m) ^ j)
    (t : ℤ) (j : ℕ) (hj : j ≤ n) :
    (∑ i, ((↑(x i - t) : ZMod m)) ^ j) = ∑ i, (↑(y i - t) : ZMod m) ^ j := by
  simp only [Int.cast_sub]
  simp only [sub_eq_add_neg, add_pow]
  rw [sum_comm, sum_comm (s := (univ : Finset α))]
  refine sum_congr rfl fun k hk => ?_
  rw [← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul]
  by_cases hk0 : k = 0
  · simp [hk0]
  rw [h k (by omega) (by have := mem_range.mp hk; omega)]

private theorem prodM {n p : ℕ} (hp : p.Prime) (hn : n < p) (x y : Fin n → ℤ)
    (h : ∀ j : Fin n, (∑ i, x i ^ (j.val+1)) ≡ (∑ i, y i ^ (j.val+1)) [ZMOD (p : ℤ)^n])
    (t : ℤ) :
    (∏ i, (x i - t)) ≡ (∏ i, (y i - t)) [ZMOD (p : ℤ)^n] := by
  have hu (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ n) : IsUnit (j : ZMod (p^n)) := by
    have hc := hp.coprime_iff_not_dvd.mpr
      (show ¬p ∣ j from fun hd => by have := Nat.le_of_dvd hj hd; omega)
    exact (ZMod.unitOfCoprime j (hc.symm.pow_right n)).isUnit
  have hpow (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ n) :
      ∑ i, (x i : ZMod (p^n)) ^ j = ∑ i, (y i : ZMod (p^n)) ^ j := by
    have he := h ⟨j-1,by omega⟩
    change (∑ i, x i ^ (j-1+1)) ≡ (∑ i, y i ^ (j-1+1)) [ZMOD (p : ℤ)^n] at he
    rw [Nat.sub_add_cancel hj] at he
    simpa using (ZMod.intCast_eq_intCast_iff (∑ i, x i ^ j) (∑ i, y i ^ j) (p^n)).mpr
      (by simpa using he)
  have ht := polM_eq (x := fun i => (↑(x i - t) : ZMod (p^n)))
    (y := fun i => (↑(y i - t) : ZMod (p^n))) (fun j _ hj => shiftM hpow t j hj) hu
  have hcast : ((↑(∏ i, (x i - t)) : ZMod (p^n))) = ↑(∏ i, (y i - t)) := by
    simpa using ht
  simpa using (ZMod.intCast_eq_intCast_iff _ _ (p^n)).mp hcast

private theorem prime_hits {p : ℤ} (hp : Prime p) {α : Type} (s : Finset α)
    (f : α → ℤ) (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (hp.not_dvd_one (by simpa using h)).elim
  | @insert a s ha ih =>
    rw [prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h | h
    · exact ⟨a, mem_insert_self .., h⟩
    · obtain ⟨i,hi,hd⟩ := ih h
      exact ⟨i, mem_insert_of_mem hi, hd⟩

private theorem prime_remove {p a b : ℤ} (hp : Prime p) (hb : ¬p ∣ b) (k : ℕ)
    (h : p ^ k ∣ a * b) : p ^ k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at h ⊢
    have ha := (hp.dvd_mul.mp (dvd_trans (dvd_mul_right _ _) h)).resolve_right hb
    obtain ⟨c,rfl⟩ := ha
    rw [mul_assoc] at h
    exact mul_dvd_mul_left _ (ih (a := c) ((mul_dvd_mul_iff_left hp.ne_zero).mp h))

private def goodM {n X : ℕ} (p : ℕ) (x : Fin n → Fin X) : Prop :=
  ∀ i j, i ≠ j → ¬ (p : ℤ) ∣ vals (x i) - vals (x j)

private def shiftedM {n X : ℕ} (t : ℤ) (x : Fin n → Fin X) (j : Fin n) : ℤ :=
  ∑ i, (vals (x i) - t) ^ (j.val+1)

private theorem hitsM {n X p : ℕ} (hp : p.Prime) (hn : n < p) (hx : X ≤ p^n)
    {x y : Fin n → Fin X} (hy : goodM p y) (t : ℤ)
    (he : ∀ j : Fin n, shiftedM t x j ≡ shiftedM t y j [ZMOD (p : ℤ)^n])
    (i : Fin n) : ∃ j, x i = y j := by
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let f := fun j => (vals (y j) - t) - (vals (x i) - t)
  have hprod : (p : ℤ)^n ∣ ∏ j, f j := by
    have hh := prodM hp hn (fun j => vals (x j) - t) (fun j => vals (y j) - t) he (vals (x i) - t)
    have hz : (∏ j, (vals (x j) - t - (vals (x i) - t))) = 0 :=
      prod_eq_zero (mem_univ i) (sub_self _)
    rw [hz, Int.modEq_iff_dvd, sub_zero] at hh
    exact hh
  have hn' : 1 ≤ n := by have := i.isLt; omega
  obtain ⟨j,_,hj⟩ := prime_hits hpr univ f
    (dvd_trans (dvd_pow_self _ (by omega : n ≠ 0)) hprod)
  have hco : ¬ (p : ℤ) ∣ ∏ a ∈ univ.erase j, f a := by
    intro hd
    obtain ⟨a,ha,hd⟩ := prime_hits hpr _ _ hd
    apply hy a j (mem_erase.mp ha).1
    simpa [f, sub_sub_sub_cancel_right] using dvd_sub hd hj
  rw [← mul_prod_erase _ _ (mem_univ j)] at hprod
  have hd := prime_remove hpr hco n hprod
  have heq : f j = 0 := by
    by_contra h
    have hab : (p : ℤ)^n ∣ |f j| := by
      rcases le_total 0 (f j) with h' | h'
      · rwa [abs_of_nonneg h']
      · rw [abs_of_nonpos h']
        exact dvd_neg.mpr hd
    have hb := Int.le_of_dvd (abs_pos.mpr h) hab
    have hc : (X : ℤ) ≤ (p : ℤ)^n := by exact_mod_cast hx
    have hlt : |f j| < (X : ℤ) := by
      unfold f vals
      rw [abs_lt]
      omega
    exact (hlt.trans_le hc).not_ge hb
  refine ⟨j, Fin.ext ?_⟩
  unfold f vals at heq
  omega

private theorem deficitM (n : ℕ) :
    (∑ j : Fin n, (n - (j.val+1))) = weightSum n - n := by
  have ha : (∑ j : Fin n, (n - (j.val+1))) + weightSum n = n*n := by
    rw [← weight_eq, ← sum_add_distrib]
    calc
      _ = ∑ _j : Fin n, n := sum_congr rfl fun j _ => Nat.sub_add_cancel j.isLt
      _ = _ := by simp
  have hb := twice_weightM n
  omega

private theorem congr_countM {n X p : ℕ} (hp : p.Prime) (hn : n < p) (hx : X ≤ p^n)
    (t : ℤ) (x : Fin n → Fin X) (s : Finset (Fin n → Fin X))
    (hs : ∀ y ∈ s, goodM p y ∧ ∀ j : Fin n,
      (p : ℤ)^(j.val+1) ∣ shiftedM t y j - shiftedM t x j) :
    s.card ≤ p^(weightSum n - n) * n^n := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let A := (j : Fin n) → ZMod (p ^ (n - (j.val+1)))
  have hc : Fintype.card A = p^(weightSum n - n) := by
    simp only [A, Fintype.card_pi, ZMod.card, prod_pow_eq_pow_sum, deficitM]
  have hd (y : ↥s) (j : Fin n) := (hs y.val y.property).2 j
  choose q hq using hd
  let code : ↥s → A := fun y j => (q y j : ZMod _)
  have he (y z : ↥s) (h : code y = code z) (j : Fin n) :
      shiftedM t y.val j ≡ shiftedM t z.val j [ZMOD (p : ℤ)^n] := by
    have hh := (ZMod.intCast_eq_intCast_iff (q y j) (q z j) (p^(n-(j.val+1)))).mp
      (congrFun h j)
    rw [Int.modEq_iff_dvd, Nat.cast_pow] at hh
    rw [Int.modEq_iff_dvd]
    have h1 := mul_dvd_mul_left ((p : ℤ)^(j.val+1)) hh
    rw [← pow_add, Nat.add_sub_of_le j.isLt, mul_sub, ← hq, ← hq, sub_sub_sub_cancel_right] at h1
    exact h1
  have hex (a : Set.range code) : ∃ z, code z = a.val := a.property
  choose rep hrep using hex
  have hf (y : ↥s) (i : Fin n) : ∃ j, y.val i = (rep ⟨code y, y, rfl⟩).val j := by
    let a : Set.range code := ⟨code y, y, rfl⟩
    exact hitsM hp hn hx (hs _ (rep a).property).1 t (he y _ (hrep a).symm) i
  choose index hindex using hf
  let key : ↥s → A × (Fin n → Fin n) := fun y => (code y, index y)
  have hinj : Function.Injective key := by
    intro y z h
    have h1 : code y = code z := congrArg Prod.fst h
    have h2 : index y = index z := congrArg Prod.snd h
    have h3 : (⟨code y, y, rfl⟩ : Set.range code) = ⟨code z, z, rfl⟩ := Subtype.ext h1
    apply Subtype.ext
    funext i
    exact (hindex y i).trans (by rw [h3, h2]; exact (hindex z i).symm)
  simpa [Fintype.card_prod, hc, Fintype.card_fun] using Fintype.card_le_of_injective key hinj

private theorem shift_kernel {α : Type} [Fintype α] (x y : α → ℤ)
    (n : ℕ) (he : ∀ j : Fin n, ∑ i, x i^(j.val+1) = ∑ i, y i^(j.val+1))
    (t : ℤ) (j : Fin n) : ∑ i, (x i - t)^(j.val+1) = ∑ i, (y i - t)^(j.val+1) := by
  simp only [sub_eq_add_neg, add_pow]
  rw [sum_comm, sum_comm (s := (univ : Finset α))]
  apply sum_congr rfl
  intro k hk
  rw [← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul]
  by_cases h : k = 0
  · simp [h]
  have hh := he ⟨k-1,by have := mem_range.mp hk; omega⟩
  change ∑ i, x i^(k-1+1) = ∑ i, y i^(k-1+1) at hh
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hh
  rw [hh]

private def boxM {r X : ℕ} (A : Fin r → Finset (Fin X)) : Finset (Fin r → Fin X) :=
  univ.filter fun x => ∀ i, x i ∈ A i

private theorem box_wave {n r X : ℕ} (A : Fin r → Finset (Fin X)) (b : Fin n → ℝ) :
    wave (boxM A) (@tot n r X) b =
      ∏ i, wave (A i) (fun x => vec n (vals x)) b := by
  have hw (i : Fin r) : wave (A i) (fun x => vec n (vals x)) b =
      ∑ x : Fin X, if x ∈ A i then ev (vec n (vals x)) b else 0 := by
    rw [← sum_filter]
    simp [wave]
  simp_rw [hw]
  rw [Fintype.prod_sum]
  simp only [wave, boxM, sum_filter, tot, ev_sum]
  refine sum_congr rfl fun x _ => ?_
  split
  · rename_i h
    simp [h]
  · rename_i h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

private def rowM (r : ℕ) {X : ℕ} (A : Finset (Fin X)) :=
  boxM (fun _ : Fin r => A)

private def blockM (n : ℕ) {X : ℕ} (A : Finset (Fin X)) :=
  wave A (fun x => vec n (vals x))

private theorem row_wave (n r : ℕ) {X : ℕ} (A : Finset (Fin X)) (b : Fin n → ℝ) :
    wave (rowM r A) (tot n) b = blockM n A b ^ r := by
  rw [rowM, box_wave]
  simp [blockM]

private def joinM {n r X : ℕ} (z : (Fin n → Fin X) × (Fin r → Fin X)) :=
  tot n z.1 + tot n z.2

private theorem join_wave {n r X : ℕ} (s : Finset (Fin n → Fin X)) (A : Finset (Fin X))
    (b : Fin n → ℝ) :
    wave (s ×ˢ rowM r A) (@joinM n r X) b = wave s (tot n) b * blockM n A b ^ r := by
  rw [← row_wave]
  unfold wave
  rw [sum_product, sum_mul]
  simp only [joinM, ev_add, mul_sum]

private def liftM {X U : ℕ} (q : Fin X → Fin U) {r : ℕ} (u : Fin r → Fin X) :=
  fun i => q (u i)

private theorem shift_join {n r X U p : ℕ} (t : ℤ) (q : Fin X → Fin U)
    {x y : Fin n → Fin X} {u v : Fin r → Fin X}
    (hu : ∀ i, vals (u i) - t = (p : ℤ) * vals (q (u i)))
    (hv : ∀ i, vals (v i) - t = (p : ℤ) * vals (q (v i)))
    (he : joinM (x,u) = joinM (y,v)) (j : Fin n) :
    shiftedM t x j + (p : ℤ)^(j.val+1) * tot n (liftM q u) j =
      shiftedM t y j + (p : ℤ)^(j.val+1) * tot n (liftM q v) j := by
  let a (z : Fin n → Fin X) (w : Fin r → Fin X) :=
    Sum.elim (fun i => vals (z i)) (fun i => vals (w i))
  have h (k : Fin n) : ∑ i, a x u i ^ (k.val+1) = ∑ i, a y v i ^ (k.val+1) := by
    simpa [a, Fintype.sum_sum_type, joinM, tot, Finset.sum_apply, vec] using congrFun he k
  have H := shift_kernel _ _ n h t j
  simpa only [a, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hu, hv, mul_pow,
    shiftedM, tot, Finset.sum_apply, vec, liftM, mul_sum] using H

private theorem inner_countM {n r X U p : ℕ} (hp : 0 < p)
    (t : ℤ) (q : Fin X → Fin U) (A : Finset (Fin X))
    (ha : ∀ z ∈ A, vals z - t = (p : ℤ) * vals (q z))
    (x y : Fin n → Fin X) :
    pairsEq (rowM r A) (rowM r A) (fun u => joinM (x,u)) (fun v => joinM (y,v)) ≤
      if ∀ j : Fin n, (p : ℤ)^(j.val+1) ∣ shiftedM t y j - shiftedM t x j
      then moment n r U else 0 := by
  classical
  let S := rowM r A
  let P := fun u v : Fin r → Fin X => joinM (x,u) = joinM (y,v)
  have hv (u : Fin r → Fin X) (hu : u ∈ S) (i : Fin r) :
      vals (u i) - t = (p : ℤ) * vals (q (u i)) := ha _ ((mem_filter.mp hu).2 i)
  have hinj : Set.InjOn (liftM q (r := r)) (S : Set (Fin r → Fin X)) := by
    intro u hu v hv' h
    funext i
    have h1 := hv u hu i
    have h2 := hv v hv' i
    have he : q (u i) = q (v i) := congrFun h i
    rw [he] at h1
    apply Fin.ext
    unfold vals at h1 h2
    omega
  have hid (u : Fin r → Fin X) (hu : u ∈ S) (v : Fin r → Fin X) (hv' : v ∈ S)
      (he : P u v) (j : Fin n) :
      (p : ℤ)^(j.val+1) * (tot n (liftM q u) j - tot n (liftM q v) j) =
        shiftedM t y j - shiftedM t x j := by
    rw [mul_sub]
    linarith only [shift_join t q (hv u hu) (hv v hv') he j]
  by_cases hex : ∃ u ∈ S, ∃ v ∈ S, P u v
  · obtain ⟨a,ha',b,hb',he⟩ := hex
    let d := tot n (liftM q a) - tot n (liftM q b)
    rw [if_pos (show ∀ j : Fin n, (p : ℤ)^(j.val+1) ∣ shiftedM t y j - shiftedM t x j from
      fun j => ⟨d j, (hid a ha' b hb' he j).symm⟩)]
    have hrel (u : Fin r → Fin X) (hu : u ∈ S) (v : Fin r → Fin X) (hv' : v ∈ S)
        (he' : P u v) : tot n (liftM q u) = tot n (liftM q v) + d := by
      rw [add_comm, ← sub_eq_iff_eq_add]
      funext j
      exact mul_left_cancel₀ (by positivity : (p : ℤ)^(j.val+1) ≠ 0)
        ((hid u hu v hv' he' j).trans (hid a ha' b hb' he j).symm)
    rw [moment_eq, ← diag_int]
    apply le_trans _ (pairs_bound _ _ d)
    let T := S.image (liftM q)
    let F (u v : Fin r → Fin U) := if tot n u = tot n v + d then (1 : ℝ) else 0
    have hF (u v) : 0 ≤ F u v := by unfold F; split <;> norm_num
    calc
      _ ≤ ∑ u ∈ T, ∑ v ∈ T, F u v := by
        unfold T
        rw [sum_image hinj]
        apply sum_le_sum
        intro u hu
        rw [sum_image hinj]
        apply sum_le_sum
        intro v hv'
        split
        · rename_i h
          exact le_of_eq (if_pos (hrel u hu v hv' h)).symm
        · exact hF _ _
      _ ≤ ∑ u, ∑ v, F u v := by
        refine le_trans (sum_le_sum fun u _ =>
          sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun v _ _ => hF u v)) ?_
        exact sum_le_sum_of_subset_of_nonneg (subset_univ T) fun u _ _ =>
          sum_nonneg fun v _ => hF u v
  · push Not at hex
    have hz : pairsEq S S (fun u => joinM (x,u)) (fun v => joinM (y,v)) = 0 :=
      sum_eq_zero fun u hu => sum_eq_zero fun v hv => if_neg (hex u hu v hv)
    change pairsEq S S (fun u => joinM (x,u)) (fun v => joinM (y,v)) ≤ _
    rw [hz]
    split
    · exact moment_nonneg ..
    · exact le_rfl

private theorem good_countM {n r X U p : ℕ} (hp : p.Prime) (hn : n < p)
    (hx : X ≤ p^n) (t : ℤ) (q : Fin X → Fin U) (A : Finset (Fin X))
    (ha : ∀ z ∈ A, vals z - t = (p : ℤ) * vals (q z))
    (s : Finset (Fin n → Fin X)) (hs : ∀ x ∈ s, goodM p x) :
    energy (fun b => wave s (tot n) b * blockM n A b ^ r) ≤
      (X : ℝ)^n * ((p : ℝ)^(weightSum n - n) * (n : ℝ)^n) * moment n r U := by
  classical
  simp_rw [← join_wave]
  rw [diag_int]
  let F := fun x y : Fin n → Fin X => pairsEq (rowM r A) (rowM r A)
    (fun u => joinM (x,u)) (fun v => joinM (y,v))
  let C := (p : ℝ)^(weightSum n - n) * (n : ℝ)^n
  have hsum (x : Fin n → Fin X) : ∑ y ∈ s, F x y ≤ C * moment n r U := by
    let P (y : Fin n → Fin X) := ∀ j : Fin n,
      (p : ℤ)^(j.val+1) ∣ shiftedM t y j - shiftedM t x j
    have hc := congr_countM hp hn hx t x (s.filter P) (fun y hy =>
      ⟨hs _ (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩)
    calc
      _ ≤ ∑ y ∈ s, if P y then moment n r U else 0 :=
        sum_le_sum fun y _ => inner_countM hp.pos t q A ha x y
      _ ≤ _ := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (moment_nonneg ..)
        unfold C
        exact_mod_cast hc
  calc
    _ = ∑ x ∈ s, ∑ y ∈ s, F x y := by
      simp only [pairsEq, F, sum_product]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _x ∈ s, C * moment n r U := sum_le_sum fun x _ => hsum x
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_assoc ((X : ℝ)^n)]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg
        (show 0 ≤ C by unfold C; positivity) (moment_nonneg n r U))
      exact_mod_cast (show s.card ≤ X ^ n by simpa [Fintype.card_fun] using card_le_univ s)

private theorem block_countM {n r X U p : ℕ} (hp : 0 < p)
    (t : ℤ) (q : Fin X → Fin U) (A : Finset (Fin X))
    (ha : ∀ z ∈ A, vals z - t = (p : ℤ) * vals (q z)) (hX : 1 ≤ X) :
    (∫ b in Set.Icc (0 : Fin n → ℝ) 1, ‖blockM n A b‖ ^ (2*r)) ≤ moment n r U := by
  let x : Fin n → Fin X := fun _ => ⟨0,hX⟩
  have h := inner_countM (r := r) hp t q A ha x x
  simp only [sub_self, dvd_zero, implies_true, if_true, joinM, add_right_inj, pairsEq] at h
  have hm : energy (wave (rowM r A) (tot n)) ≤ moment n r U := by
    rw [diag_int]
    exact h
  simpa only [energy, row_wave, norm_pow, ← pow_mul, mul_comm r 2] using hm

private theorem block_leM {n X U p : ℕ} (t : ℤ) (q : Fin X → Fin U) (A : Finset (Fin X))
    (ha : ∀ z ∈ A, vals z - t = (p : ℤ) * vals (q z)) (b : Fin n → ℝ) :
    ‖blockM n A b‖ ≤ (U : ℝ) := by
  have hq : Set.InjOn q ↑A := by
    intro u hu v hv he
    have h1 := ha u hu
    have h2 := ha v hv
    rw [he] at h1
    apply Fin.ext
    unfold vals at h1 h2
    omega
  calc
    _ ≤ ∑ z ∈ A, ‖ev (vec n (vals z)) b‖ := norm_sum_le _ _
    _ = (A.card : ℝ) := by simp [ev_norm]
    _ ≤ _ := by
      have hh := card_le_univ (A.image q)
      rw [card_image_of_injOn hq, Fintype.card_fin] at hh
      exact_mod_cast hh

private theorem cross_le {n : ℕ} {α : Type} (s t : Finset α) (f : α → Fin n → ℤ) :
    pairsEq s t f f ≤ ∫ b in Set.Icc (0 : Fin n → ℝ) 1, ‖wave s f b‖ * ‖wave t f b‖ := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← inner_int]
  simpa only [norm_mul, RCLike.norm_conj] using
    norm_integral_le_integral_norm
      (μ := volume.restrict (Set.Icc (0 : Fin n → ℝ) 1))
      (fun b => wave s f b * conj (wave t f b))

private theorem coverM {α β γ : Type} [DecidableEq γ] [DecidableEq α]
    (s g : Finset α) (B : Finset β) (A : β → Finset α)
    (h : ∀ x ∈ s, x ∈ g ∨ ∃ b ∈ B, x ∈ A b) (f : α → γ) :
    pairsEq s s f f ≤ pairsEq g s f f + ∑ b ∈ B, pairsEq (A b) s f f := by
  classical
  let F (x : α) : ℝ := ∑ y ∈ s, if f x = f y then (1 : ℝ) else 0
  have hF (x) : 0 ≤ F x := sum_nonneg fun _ _ => by split <;> norm_num
  let T := s ∪ g ∪ B.biUnion A
  have ht (a : Finset α) (ha : a ⊆ T) : ∑ x ∈ a, F x = ∑ x ∈ T, if x ∈ a then F x else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr ha]
  have hu (b) (hb : b ∈ B) : pairsEq (A b) s f f =
      ∑ x ∈ T, if x ∈ A b then F x else 0 :=
    ht _ (fun x hx => mem_union_right _ (mem_biUnion.mpr ⟨b,hb,hx⟩))
  rw [sum_congr rfl hu, sum_comm]
  change (∑ x ∈ s, F x) ≤ (∑ x ∈ g, F x) + _
  rw [ht s (by unfold T; grind), ht g (by unfold T; grind), ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have h0 (a : Finset α) : 0 ≤ if x ∈ a then F x else 0 := by split <;> simp [hF]
  have hb : 0 ≤ ∑ b ∈ B, if x ∈ A b then F x else 0 := sum_nonneg fun _ _ => h0 _
  split
  · rename_i hx
    rcases h x hx with hg | ⟨b,hb',hx⟩
    · rw [if_pos hg]; exact le_add_of_nonneg_right hb
    · refine le_add_of_nonneg_of_le (h0 g) ?_
      exact le_trans (if_pos hx).symm.le (single_le_sum (f := fun b => if x ∈ A b then F x else 0)
        (fun b _ => h0 _) hb')
  · exact add_nonneg (h0 g) hb

private def residueM {X : ℕ} {p : ℕ} (a : Fin p) : Finset (Fin X) :=
  univ.filter fun x => x.val % p = a.val

private def doubleM {n X : ℕ} (i j : Fin n) (A : Finset (Fin X)) : Finset (Fin n → Fin X) :=
  boxM (fun k => if k = i ∨ k = j then A else univ)

private theorem double_wave {n X : ℕ} (i j : Fin n) (h : i ≠ j)
    (A : Finset (Fin X)) (b : Fin n → ℝ) :
    wave (doubleM i j A) (tot n) b = blockM n A b ^ 2 * polySum n X b ^ (n-2) := by
  rw [doubleM, box_wave, ← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ _ (mem_erase.mpr ⟨h.symm,mem_univ j⟩)]
  have he : (∏ k ∈ (univ.erase i).erase j,
      wave (if k = i ∨ k = j then A else univ) (fun x => vec n (vals x)) b) =
      ∏ _k ∈ (univ.erase i).erase j, polySum n X b := by
    refine prod_congr rfl fun k hk => ?_
    obtain ⟨h1,h2⟩ := mem_erase.mp hk
    rw [if_neg (not_or.mpr ⟨(mem_erase.mp h2).1,h1⟩), poly_eq]
  rw [he, prod_const, card_erase_of_mem (mem_erase.mpr ⟨h.symm,mem_univ j⟩),
    card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  simp [blockM, pow_two, mul_assoc, Nat.sub_sub]

private theorem main_coverM {n r X p : ℕ} (hp : 0 < p) (s : Finset (Fin n → Fin X))
    (hs : ∀ x, goodM p x → x ∈ s) :
    moment n (r+n) X ≤
      (∫ b in Set.Icc (0 : Fin n → ℝ) 1, ‖wave s (tot n) b‖ *
        ‖polySum n X b‖ ^ r * ‖polySum n X b‖ ^ (n+r)) +
      ∑ z ∈ ((univ : Finset (Fin n)).offDiag ×ˢ (univ : Finset (Fin p))),
        ∫ b in Set.Icc (0 : Fin n → ℝ) 1,
          ‖blockM n (residueM (X := X) z.2) b‖ ^ 2 *
            ‖polySum n X b‖ ^ (n-2) * ‖polySum n X b‖ ^ r * ‖polySum n X b‖ ^ (n+r) := by
  classical
  let T : Finset (Fin r → Fin X) := rowM r univ
  let V := (univ : Finset (Fin n → Fin X)) ×ˢ T
  let B := ((univ : Finset (Fin n)).offDiag ×ˢ (univ : Finset (Fin p)))
  let A := fun z : (Fin n × Fin n) × Fin p =>
    doubleM z.1.1 z.1.2 (residueM (X := X) z.2) ×ˢ T
  have hc (w) (hw : w ∈ V) : w ∈ s ×ˢ T ∨ ∃ z ∈ B, w ∈ A z := by
    obtain ⟨x,u⟩ := w
    have hu : u ∈ T := (mem_product.mp hw).2
    by_cases h : goodM p x
    · exact Or.inl (mem_product.mpr ⟨hs x h,hu⟩)
    unfold goodM at h
    push Not at h
    obtain ⟨i,j,hij,hd⟩ := h
    let a : Fin p := ⟨(x j).val % p,Nat.mod_lt _ hp⟩
    have he : (x i).val % p = (x j).val % p := by
      have hh : (p : ℤ) ∣ ((x i).val : ℤ) - (x j).val := by simpa [vals] using hd
      exact ((Nat.modEq_iff_dvd).mpr (dvd_neg.mp (by rwa [neg_sub])) :
        Nat.ModEq p (x i).val (x j).val)
    right
    refine ⟨((i,j),a),mem_product.mpr ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hij⟩,mem_univ _⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hu⟩⟩
    intro k
    change x k ∈ (if k = i ∨ k = j then residueM a else univ)
    split
    · rename_i hk
      rcases hk with rfl | rfl <;> simp [residueM, a, he]
    · exact mem_univ _
  have hw (b : Fin n → ℝ) : wave V joinM b = polySum n X b ^ (n+r) := by
    unfold V T
    rw [join_wave, pow_add]
    have h0 : wave (univ : Finset (Fin n → Fin X)) (tot n) b = blockM n (X := X) univ b ^ n := by
      simpa [rowM, boxM] using row_wave n n (univ : Finset (Fin X)) b
    rw [h0, poly_eq]
    rfl
  have hv : moment n (r+n) X = pairsEq V V joinM joinM := by
    rw [← diag_int]
    simp only [moment, energy, hw, norm_pow, ← pow_mul, mul_comm (n+r) 2, add_comm r n]
  rw [hv]
  apply (coverM V _ B A hc joinM).trans
  apply add_le_add
  · apply (cross_le _ _ _).trans
    exact le_of_eq (by simp only [T, hw, join_wave, norm_mul, norm_pow, blockM, poly_eq])
  · apply sum_le_sum
    intro z hz
    apply (cross_le _ _ _).trans
    have hz' := (mem_offDiag.mp (mem_product.mp hz).1).2.2
    exact le_of_eq (by simp only [A, T, hw, join_wave, double_wave _ _ hz', norm_mul, norm_pow,
      blockM, poly_eq])

private theorem weighted_powerM {p k : ℕ} (hp : 0 < p) (hk : 0 < k)
    (x : Fin p → ℝ) (hx : ∀ i, 0 ≤ x i) (y : ℝ) (hy : 0 ≤ y)
    (hle : y ≤ ∑ i, x i) :
    y ^ k ≤ (p : ℝ) ^ (k-1) * ∑ i, x i ^ k := by
  let w := fun _ : Fin p => 1 / (p : ℝ)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : ∑ i, w i = 1 := by simp [w, hp'.ne']
  have h2 := (convexOn_pow k).map_sum_le (t := univ) (w := w) (p := x)
    (fun _ _ => by unfold w; positivity) h1 (fun i _ => hx i)
  simp only [smul_eq_mul, w, ← mul_sum, mul_pow, one_div, inv_pow] at h2
  refine (pow_le_pow_left₀ hy hle _).trans ?_
  rw [← mul_le_mul_iff_right₀ (show (0 : ℝ) < ((p : ℝ) ^ k)⁻¹ by positivity)]
  refine h2.trans_eq ?_
  rw [← mul_assoc,
    show (p : ℝ) ^ k = (p : ℝ) ^ (k-1) * p by rw [← pow_succ, Nat.sub_add_cancel hk]]
  field_simp

private theorem split_waveM {n X p : ℕ} (hp : 0 < p) (b : Fin n → ℝ) :
    polySum n X b = ∑ a : Fin p, blockM n (residueM (X := X) a) b := by
  let f : Fin X → Fin p := fun x => ⟨x.val % p,Nat.mod_lt _ hp⟩
  rw [poly_eq]
  unfold blockM wave residueM
  simpa only [Fin.ext_iff, f] using
    (sum_fiberwise univ f (fun x => ev (vec n (vals x)) b)).symm

private theorem good_integralM {n r X U p : ℕ} (hp : p.Prime) (hn : n < p)
    (hr : 0 < r) (hx : X ≤ p^n)
    (q : Fin X → Fin U) (t : Fin p → ℤ)
    (ha : ∀ a : Fin p, ∀ z ∈ residueM (X := X) a, vals z - t a = (p : ℤ) * vals (q z))
    (s : Finset (Fin n → Fin X)) (hs : ∀ x ∈ s, goodM p x) :
    (∫ b in Set.Icc (0 : Fin n → ℝ) 1, ‖wave s (tot n) b‖ *
        ‖polySum n X b‖ ^ r * ‖polySum n X b‖ ^ (n+r)) ≤
      (n : ℝ) ^ n * ((X : ℝ)^n * (p : ℝ)^(2*r+(weightSum n - n))) * moment n r U +
        moment n (r+n) X / 4 := by
  let G := wave s (tot n)
  let f := polySum n X
  let V := Set.Icc (0 : Fin n → ℝ) 1
  let F := fun a : Fin p => blockM n (residueM (X := X) a)
  have cG : Continuous G := wave_cont ..
  have cf : Continuous f := poly_cont ..
  have cF (a : Fin p) : Continuous (F a) := wave_cont ..
  let H := fun b => ‖G b‖ ^ 2 * ‖f b‖ ^ (2*r)
  have hH : (∫ b in V, H b) ≤
      (n : ℝ) ^ n * ((X : ℝ)^n * (p : ℝ)^(2*r+(weightSum n - n))) * moment n r U := by
    let W := fun (a : Fin p) b => ‖G b * F a b ^ r‖ ^ 2
    have hW (a : Fin p) : Continuous (W a) := by unfold W; fun_prop
    have hw (a : Fin p) : (∫ b in V, W a b) ≤
        (X : ℝ)^n * ((p : ℝ)^(weightSum n - n) * (n : ℝ)^n) * moment n r U :=
      good_countM hp hn hx (t a) q _ (ha a) s hs
    calc
      _ ≤ ∫ b in V, (p : ℝ)^(2*r-1) * ∑ a, W a b := by
        apply integral_mono
        · exact (show Continuous H by unfold H; fun_prop).integrableOn_Icc
        · exact (continuous_const.mul (continuous_finsetSum _ fun i _ => hW i)).integrableOn_Icc
        intro b
        have hh := weighted_powerM hp.pos (by omega : 0 < 2*r)
          (fun a => ‖F a b‖) (fun a => norm_nonneg _) ‖f b‖ (norm_nonneg _)
          (by unfold f; rw [split_waveM hp.pos]; exact norm_sum_le _ _)
        simp only [W, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm r 2, ← mul_sum]
        unfold H
        exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by ring)
      _ = (p : ℝ)^(2*r-1) * ∑ a, ∫ b in V, W a b := by
        rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hW i).integrableOn_Icc)]
      _ ≤ (p : ℝ)^(2*r-1) * ∑ _a : Fin p,
          (X : ℝ)^n * ((p : ℝ)^(weightSum n - n) * (n : ℝ)^n) * moment n r U :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => hw a) (by positivity)
      _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← pow_succ,
          Nat.sub_add_cancel (by omega : 1 ≤ 2*r), pow_add]
        ring
  calc
    _ ≤ ∫ b in V, H b + ‖f b‖ ^ (2*(r+n)) / 4 := by
      change (∫ b in V, ‖G b‖ * ‖f b‖ ^ r * ‖f b‖ ^ (n+r)) ≤ _
      apply integral_mono
      · exact Continuous.integrableOn_Icc (by fun_prop)
      · exact Continuous.integrableOn_Icc (by unfold H; fun_prop)
      intro b
      change ‖G b‖ * ‖f b‖ ^ r * ‖f b‖ ^ (n+r) ≤ H b + ‖f b‖ ^ (2*(r+n)) / 4
      unfold H
      rw [add_comm r n, mul_comm 2 (n+r), mul_comm 2 r, pow_mul, pow_mul]
      nlinarith only [sq_nonneg (‖G b‖ * ‖f b‖ ^ r - ‖f b‖ ^ (n+r) / 2)]
    _ ≤ _ := by
      rw [integral_add (Continuous.integrableOn_Icc (by unfold H; fun_prop))
        (Continuous.integrableOn_Icc (by fun_prop)), integral_div]
      exact add_le_add hH le_rfl

private theorem youngM (d u v : ℝ) (hd : 0 ≤ d) (_hu : 0 ≤ u) (_hv : 0 ≤ v)
    (n r : ℕ) (hn : 2 ≤ n) :
    d * (u^2 * v^(n-2) * v^r * v^(n+r)) ≤
      v^(2*(r+n)) + d^(r+n) * u^(2*(r+n)) := by
  rw [mul_assoc (u^2 * v^(n-2)), mul_assoc (u^2), ← pow_add, ← pow_add, ← mul_assoc d,
    show n-2+(r+(n+r)) = 2*(r+n-1) by omega, pow_mul, pow_mul, pow_mul,
    ← mul_pow]
  by_cases h : d*u^2 ≤ v^2
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (v^2)^(r+n-1))).trans_eq
      (by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r+n)])
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg _) (le_of_not_ge h) (r+n-1)) (by positivity)).trans_eq
        (by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r+n)])

private theorem bad_integralM {n r X U p : ℕ} (hp : 0 < p) (hn : 2 ≤ n) (hX : 1 ≤ X)
    (q : Fin X → Fin U) (t : ℤ) (A : Finset (Fin X))
    (ha : ∀ z ∈ A, vals z - t = (p : ℤ) * vals (q z)) (d : ℝ) (hd : 0 < d) :
    (∫ b in Set.Icc (0 : Fin n → ℝ) 1, ‖blockM n A b‖ ^ 2 *
        ‖polySum n X b‖ ^ (n-2) * ‖polySum n X b‖ ^ r * ‖polySum n X b‖ ^ (n+r)) ≤
      (moment n (r+n) X + d^(r+n) * (U : ℝ)^(2*n) * moment n r U) / d := by
  let f := polySum n X
  let g := blockM n A
  have hf : Continuous f := poly_cont ..
  have hg : Continuous g := wave_cont ..
  rw [le_div_iff₀ hd, mul_comm, ← integral_const_mul]
  let V := Set.Icc (0 : Fin n → ℝ) 1
  calc
    _ ≤ ∫ b in V, ‖f b‖ ^ (2*(r+n)) + d^(r+n) * (U : ℝ)^(2*n) * ‖g b‖ ^ (2*r) := by
      change (∫ b in V, d * (‖g b‖^2 * ‖f b‖^(n-2) * ‖f b‖^r * ‖f b‖^(n+r))) ≤ _
      apply integral_mono
      · exact Continuous.integrableOn_Icc (by fun_prop)
      · exact Continuous.integrableOn_Icc (by fun_prop)
      intro b
      refine (youngM d ‖g b‖ ‖f b‖ hd.le (norm_nonneg _) (norm_nonneg _) n r hn).trans ?_
      refine add_le_add le_rfl ?_
      rw [show 2*(r+n) = 2*n + 2*r by omega, pow_add ‖g b‖, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (block_leM t q A ha b) _) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [integral_add (Continuous.integrableOn_Icc (by fun_prop))
        (Continuous.integrableOn_Icc (by fun_prop)), integral_const_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (block_countM hp t q A ha hX) (by positivity))

private theorem prime_recurrenceM {n r X U p : ℕ} (hp : p.Prime) (hn : 13 ≤ n) (hpn : n < p)
    (hr : weightSum n ≤ r) (hX : 1 ≤ X) (hx : X ≤ p^n)
    (q : Fin X → Fin U) (t : Fin p → ℤ)
    (ha : ∀ a : Fin p, ∀ z ∈ residueM (X := X) a, vals z - t a = (p : ℤ) * vals (q z)) :
    moment n (r+n) X ≤
      (2 * (n : ℝ)^n * ((X : ℝ)^n * (p : ℝ)^(2*r+(weightSum n - n))) +
       (4 * (n : ℝ)^2 * p)^(r+n) * (U : ℝ)^(2*n)) * moment n r U := by
  classical
  let s := (univ : Finset (Fin n → Fin X)).filter (goodM p)
  let d := 4 * (n : ℝ)^2 * p
  let B := ((univ : Finset (Fin n)).offDiag ×ˢ (univ : Finset (Fin p)))
  have hN : 0 < n := by omega
  have hd : 0 < d := by unfold d; have := hp.pos; positivity
  have hc : (B.card : ℝ) ≤ d / 4 := by
    have h1 : B.card ≤ n^2 * p := by
      simpa [B, Fintype.card_prod, pow_two] using card_le_univ B
    unfold d
    linarith [show (B.card : ℝ) ≤ (n : ℝ)^2 * p by exact_mod_cast h1]
  have hgo := good_integralM (r := r) hp hpn
    (by have := weight_le n; omega) hx q t ha s (fun _ hx => (mem_filter.mp hx).2)
  have hi := main_coverM (X := X) (r := r) hp.pos s
    (fun x h => mem_filter.mpr ⟨mem_univ _,h⟩)
  let K := moment n (r+n) X + d^(r+n) * (U : ℝ)^(2*n) * moment n r U
  have hk : 0 ≤ K := add_nonneg (moment_nonneg ..)
    (mul_nonneg (by positivity) (moment_nonneg ..))
  have hb (z : (Fin n × Fin n) × Fin p) (_ : z ∈ B) :=
    bad_integralM (r := r) hp.pos (by omega : 2 ≤ n) hX q (t z.2) _ (ha z.2) d hd
  have hall := hi.trans (add_le_add hgo (sum_le_sum hb))
  rw [sum_const, nsmul_eq_mul] at hall
  have hc' : (B.card : ℝ) * (K/d) ≤ K/4 :=
    (mul_le_mul_of_nonneg_right hc (div_nonneg hk hd.le)).trans_eq (by field_simp)
  have h2 := hall.trans (add_le_add le_rfl hc')
  have h4 := mul_nonneg (show 0 ≤ d^(r+n) * (U : ℝ)^(2*n) by positivity) (moment_nonneg n r U)
  unfold K d at h2
  unfold d at h4
  linarith only [h2,h4]

private theorem prime_scaleM (n X : ℕ) (hn : 13 ≤ n) (hX : 1 ≤ X) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ X ≤ p^n ∧
      (p : ℝ) ≤ (2 * (n + 1 : ℝ)) * (X : ℝ) ^ (1 / (n : ℝ)) ∧
      ((X / p + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ (1 - 1 / (n : ℝ)) ∧
      (p : ℝ) * ((X / p + 1 : ℕ) : ℝ) ≤ (2 * (n+1 : ℝ) + 1) * X := by
  let Y := (X : ℝ) ^ (1 / (n : ℝ))
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hy : 1 ≤ Y := Real.one_le_rpow hx (by positivity)
  have h1 : Y ≤ X := by
    apply Real.rpow_le_self_of_one_le hx
    exact (div_le_iff₀ (zero_lt_one.trans_le hn')).mpr (by linarith)
  have hx' : (0 : ℝ) < X := zero_lt_one.trans_le hx
  have hy' : 0 < Y := zero_lt_one.trans_le hy
  obtain ⟨p,hp,hlo,hhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (n + ⌊Y⌋₊) (by omega)
  have hpy : Y ≤ p := le_trans (Nat.lt_floor_add_one Y).le
    (by exact_mod_cast (show ⌊Y⌋₊ + 1 ≤ p by omega))
  have hp' : (0 : ℝ) < p := hy'.trans_le hpy
  have hu : (p : ℝ) ≤ 2 * (n + 1 : ℝ) * Y := by
    have hu1 : (p : ℝ) ≤ 2 * (n + (⌊Y⌋₊ : ℝ)) := by exact_mod_cast hhi
    nlinarith [Nat.floor_le hy'.le, mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg n)]
  have hxy : Y^n = (X : ℝ) := by
    unfold Y
    rw [one_div, Real.rpow_inv_natCast_pow hx'.le (by omega : n ≠ 0)]
  have hxp : ((X / p : ℕ) : ℝ) * p ≤ X := by exact_mod_cast Nat.div_mul_le_self X p
  refine ⟨p,hp,by omega,?_,hu,?_,?_⟩
  · exact_mod_cast (show (X : ℝ) ≤ (p : ℝ)^n from
      hxy.symm.le.trans (pow_le_pow_left₀ hy'.le hpy _))
  · rw [Real.rpow_sub hx', Real.rpow_one, Nat.cast_add, Nat.cast_one]
    change ((X / p : ℕ) : ℝ) + 1 ≤ 2 * ((X : ℝ) / Y)
    have hdiv : ((X / p : ℕ) : ℝ) ≤ (X : ℝ) / Y :=
      (le_div_iff₀ hy').mpr ((mul_le_mul_of_nonneg_left hpy (by positivity)).trans hxp)
    linarith [(one_le_div hy').mpr h1]
  · rw [Nat.cast_add, Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (n+1 : ℝ))]

private theorem absorbM {n r X U p : ℕ} (hn : 13 ≤ n) (hr : weightSum n ≤ r)
    (hp : 0 < p) (hx : X ≤ p^n) (D : ℝ) (hD : 0 < D)
    (hu : (p : ℝ) * U ≤ D * X) :
    (4 * (n : ℝ)^2 * p)^(r+n) * (U : ℝ)^(2*n) ≤
      ((4 * (n : ℝ)^2)^(r+n) * D^(2*n)) * ((X : ℝ)^n * (p : ℝ)^(2*r+(weightSum n-n))) := by
  have hK := twice_weightM n
  have h1 := weight_le n
  have h2 : r-n+n*n ≤ 2*r+(weightSum n-n) := by omega
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hxp : (X : ℝ)^n ≤ (p : ℝ)^(n*n) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hx) _
  calc
    _ = (4 * (n : ℝ)^2)^(r+n) * (p : ℝ)^(r-n) * ((p : ℝ)*U)^(2*n) := by
      rw [mul_pow _ (p : ℝ), mul_pow (p : ℝ) (U : ℝ),
        ← mul_assoc _ ((p : ℝ)^(2*n)), mul_assoc _ ((p : ℝ)^(r-n)),
        ← pow_add, show r-n+2*n = r+n by omega]
    _ ≤ (4 * (n : ℝ)^2)^(r+n) * (p : ℝ)^(r-n) * (D * X)^(2*n) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _) (by positivity)
    _ = (4 * (n : ℝ)^2)^(r+n) * D^(2*n) *
          ((X : ℝ)^n * ((p : ℝ)^(r-n) * (X : ℝ)^n)) := by
      rw [mul_pow D, two_mul n, pow_add (X : ℝ)]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
      refine (mul_le_mul_of_nonneg_left hxp (by positivity : (0 : ℝ) ≤ (p : ℝ)^(r-n))).trans ?_
      rw [← pow_add]
      exact pow_le_pow_right₀ hp' h2

private theorem step_proofM (n : ℕ) (hn : 13 ≤ n) (r : ℕ) (hr : weightSum n ≤ r) :
    stepM n r := by
  let e := 2*r+(weightSum n-n)
  let D := 2 * (n + 1 : ℝ)
  let K := 2 * (n : ℝ)^n + (4 * (n : ℝ)^2)^(r+n) * (D+1)^(2*n)
  have hN : 0 < n := by omega
  have hD : 0 < D := by unfold D; positivity
  have hK : 0 < K := by unfold K; positivity
  refine ⟨max 2 (K * D^e), by positivity, ?_⟩
  intro X hX
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  obtain ⟨p,hp,hpn,hxp,hpY,hU,hpU⟩ := prime_scaleM n X hn hX
  let U := X / p + 1
  let q : Fin X → Fin U := fun x => ⟨x.val / p,
    Nat.lt_succ_of_le (Nat.div_le_div_right x.isLt.le)⟩
  let t := fun a : Fin p => (a.val : ℤ) + 1 - p
  have ha (a : Fin p) (z : Fin X) (hz : z ∈ residueM a) :
      vals z - t a = (p : ℤ) * vals (q z) := by
    have he : z.val % p = a.val := (mem_filter.mp hz).2
    have h1 := Nat.mod_add_div z.val p
    rw [he] at h1
    have h2 : (a.val : ℤ) + p * ((z.val / p : ℕ) : ℤ) = z.val := by exact_mod_cast h1
    simp only [vals, q, t]
    linarith
  refine ⟨U, Nat.succ_pos _, hU.trans (mul_le_mul_of_nonneg_right (le_max_left ..)
    (by positivity)), ?_⟩
  have hb := absorbM hn hr hp.pos hxp (D+1) (by positivity) hpU
  have hh : (X : ℝ)^n * (p : ℝ)^e ≤ D^e * (X : ℝ)^costM n r := by
    calc
      _ ≤ (X : ℝ)^n * (D * (X : ℝ)^(1/(n : ℝ)))^e :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpY _) (by positivity)
      _ = _ := by
        have he : costM n r = (n : ℝ) + 1 / (n : ℝ) * (e : ℝ) := by
          unfold costM e
          ring
        rw [mul_pow, he, Real.rpow_add hx, Real.rpow_natCast, Real.rpow_mul hx.le, Real.rpow_natCast]
        ring
  refine (prime_recurrenceM hp hn hpn hr hX hxp q t ha).trans ?_
  apply mul_le_mul_of_nonneg_right _ (moment_nonneg ..)
  calc
    _ ≤ K * ((X : ℝ)^n * (p : ℝ)^e) := by
      unfold K e
      rw [add_mul]
      exact add_le_add le_rfl hb
    _ ≤ K * (D^e * (X : ℝ)^costM n r) := mul_le_mul_of_nonneg_left hh hK.le
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

end
end

theorem part_moments (n : ℕ) (hn : 13 ≤ n) : Moments n := by
  exact moments_of_mixed n hn (mixedM n hn (step_proofM n hn))

section
open Finset MeasureTheory Filter

private theorem ma_norm (x : ℝ) : ‖charOne x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem ma_add (x y : ℝ) : charOne (x + y) = charOne x * charOne y := by
  unfold charOne
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem ma_int (u : ℤ) : charOne (u : ℝ) = 1 := by
  unfold charOne
  convert Complex.exp_int_mul_two_pi_mul_I u using 2; push_cast; ring

private theorem ma_period (n : ℕ) (b : Fin n → ℝ) (x : ℕ) :
    charOne (∑ j, Int.fract (b j) * (x : ℝ) ^ (j.val + 1)) =
    charOne (∑ j, b j * (x : ℝ) ^ (j.val + 1)) := by
  let k : ℤ := ∑ j, ⌊b j⌋ * (x : ℤ) ^ (j.val + 1)
  have he : (∑ j, b j * (x : ℝ) ^ (j.val + 1)) =
      (∑ j, Int.fract (b j) * (x : ℝ) ^ (j.val + 1)) + (k : ℝ) := by
    unfold k
    push_cast
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [← add_mul, Int.fract_add_floor]
  rw [he, ma_add, ma_int, mul_one]

private noncomputable def ma_raw (n h : ℕ) (a t : ℝ) (j : Fin n) : ℝ :=
  a * (h : ℝ) ^ (n - (j.val + 1)) * n.choose (j.val + 1) +
    if j.val = 0 then t else 0

private noncomputable def ma_ctr (n h : ℕ) (a t : ℝ) (j : Fin n) : ℝ :=
  Int.fract (ma_raw n h a t j)

set_option maxHeartbeats 1000000 in
private theorem ma_binom (n h : ℕ) (hn : 0 < n) (a t x : ℝ) :
    (a * (h : ℝ) ^ n + t * h) + (∑ j, ma_raw n h a t j * x ^ (j.val + 1)) =
      a * (x + h) ^ n + t * (x + h) := by
  let z : Fin n := ⟨0, hn⟩
  have ht : (∑ j : Fin n, (if j.val = 0 then t else 0) * x ^ (j.val + 1)) = t * x := by
    rw [sum_eq_single z]
    · simp [z]
    · intro j _ hj
      have hj' : j.val ≠ 0 := fun he => hj (Fin.ext he)
      simp [hj']
    · simp
  have hb : (x + h) ^ n = (h : ℝ) ^ n +
      ∑ j : Fin n, x ^ (j.val + 1) * (h : ℝ) ^ (n - (j.val + 1)) *
        n.choose (j.val + 1) := by
    rw [add_pow, sum_range_succ']
    let f := fun i : ℕ => x ^ (i + 1) * (h : ℝ) ^ (n - (i + 1)) * n.choose (i + 1)
    have hf : (∑ j : Fin n, f j.val) = ∑ i ∈ range n, f i :=
      by apply Fin.sum_univ_eq_sum_range
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    exact (add_comm _ _).trans (congrArg ((h : ℝ) ^ n + ·) hf.symm)
  simp only [ma_raw, add_mul, sum_add_distrib]
  rw [ht, hb, mul_add a, mul_sum]
  have he : (∑ j : Fin n, a * (h : ℝ) ^ (n - (j.val + 1)) * n.choose (j.val + 1) *
      x ^ (j.val + 1)) =
      ∑ j : Fin n, a * (x ^ (j.val + 1) * (h : ℝ) ^ (n - (j.val + 1)) *
        n.choose (j.val + 1)) := by
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  ring

private theorem ma_range (X : ℕ) (f : ℕ → ℂ) :
    ∑ x ∈ Icc 1 X, f x = ∑ i ∈ range X, f (i + 1) := by
  symm
  refine sum_bij (fun i _ => i + 1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact mem_Icc.mpr ⟨by omega, mem_range.mp hi⟩
  · intro i _ j _ h
    exact Nat.add_right_cancel h
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_Icc.mp hx
    exact ⟨x - 1, mem_range.mpr (by omega), by omega⟩

private theorem ma_endpoints (X h : ℕ) (f : ℕ → ℂ) (hf : ∀ i, ‖f i‖ = 1) :
    ‖∑ i ∈ range X, f i‖ ≤ ‖∑ i ∈ range X, f (i + h)‖ + 2 * (h : ℝ) := by
  have hsmall (b : ℕ) : ‖∑ i ∈ range h, f (b + i)‖ ≤ (h : ℝ) := by
    apply (norm_sum_le _ _).trans
    simp [hf]
  have he : (∑ i ∈ range X, f i) =
      ((∑ i ∈ range h, f (0 + i)) + ∑ i ∈ range X, f (i + h)) -
      ∑ i ∈ range h, f (X + i) := by
    apply eq_sub_of_add_eq
    rw [← sum_range_add, Nat.add_comm X h, sum_range_add]
    simp [Nat.add_comm h]
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (hsmall X)).trans ?_)
  linarith [hsmall 0]

set_option maxHeartbeats 1000000 in
private theorem ma_translate (n X h : ℕ) (hn : 0 < n) (a t : ℝ) :
    ‖twistSum n X a t‖ ≤ ‖polySum n X (ma_ctr n h a t)‖ + 2 * (h : ℝ) := by
  let f := fun i : ℕ => charOne (a * ((i + 1 : ℕ) : ℝ) ^ n + t * ((i + 1 : ℕ) : ℝ))
  let c := a * (h : ℝ) ^ n + t * h
  have he : charOne c * polySum n X (ma_ctr n h a t) = ∑ i ∈ range X, f (i + h) := by
    unfold polySum
    rw [ma_range, mul_sum]
    refine sum_congr rfl ?_
    intro i _
    unfold ma_ctr
    rw [ma_period, ← ma_add]
    unfold c f
    rw [ma_binom n h hn]
    push_cast
    congr 1
    ring_nf
  have hh := ma_endpoints X h f (fun _ => ma_norm _)
  rw [← he, norm_mul, ma_norm, one_mul] at hh
  unfold twistSum
  rw [ma_range]
  exact hh

private theorem ma_special (n h : ℕ) (hn : 13 ≤ n) (a t : ℝ)
    (j : Fin n) (hj : j.val = n - 2) :
    ma_ctr n h a t j = Int.fract ((h : ℝ) * n * a) := by
  have he : n.choose (j.val + 1) = n := by
    rw [show j.val + 1 = n - 1 by omega, Nat.choose_symm (by omega : 1 ≤ n),
      Nat.choose_one_right]
  unfold ma_ctr ma_raw
  rw [if_neg (by omega : j.val ≠ 0), he, show n - (j.val + 1) = 1 by omega, pow_one]
  congr 1
  ring

private theorem ma_minor_lower (n X d : ℕ) (hn : 13 ≤ n) (hd : 1 ≤ d)
    (a : ℝ) (u : ℤ) (ha : ¬ Major n X a) (hq : (d : ℝ) * n ≤ arcScale X) :
    (d : ℝ) * (arcScale X / (X : ℝ) ^ n) < |(d : ℝ) * n * a - u| := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hq' : (0 : ℝ) < (d : ℝ) * n := by
    exact_mod_cast Nat.mul_pos (show 0 < d by omega) (show 0 < n by omega)
  have he : arcScale X / (X : ℝ) ^ n < |a - (u : ℝ) / (d * n : ℕ)| := by
    by_contra! hb
    exact ha ⟨d * n, Nat.mul_pos hd (by omega), by simpa using hq, u, hb⟩
  rw [Nat.cast_mul] at he
  calc
    _ ≤ (d : ℝ) * n * (arcScale X / (X : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hn')
        (by unfold arcScale; positivity)
    _ < (d : ℝ) * n * |a - (u : ℝ) / ((d : ℝ) * n)| := mul_lt_mul_of_pos_left he hq'
    _ = |(d : ℝ) * n * (a - (u : ℝ) / ((d : ℝ) * n))| := by
      rw [abs_mul, abs_of_pos hq']
    _ = _ := by rw [mul_sub, mul_div_cancel₀ _ hq'.ne']

private theorem ma_nowrap (y w : ℝ) (hw : w ≤ |y|) (hs : 2 * |y| < 1) (z : ℤ) :
    w ≤ |y - z| := by
  by_cases hz : z = 0
  · simpa [hz] using hw
  have hz' : (1 : ℝ) ≤ |(z : ℝ)| := by
    have : 1 ≤ |z| := by
      rcases lt_or_gt_of_ne hz with h | h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    exact_mod_cast this
  have he : |(z : ℝ)| ≤ |y| + |y - z| := by
    have ht := abs_sub_le (z : ℝ) y 0
    rw [sub_zero, sub_zero, abs_sub_comm (z : ℝ), add_comm] at ht
    exact ht
  linarith

set_option maxHeartbeats 1000000 in
private theorem ma_stride (n X : ℕ) (hn : 13 ≤ n) (hX : 1 ≤ X)
    (a B P w : ℝ) (ha : ¬ Major n X a) (hnB : (n : ℝ) ≤ B)
    (hr : B ^ 2 = arcScale X) (hrx : B ^ 2 ≤ (X : ℝ))
    (hp : 20 * (X : ℝ) ≤ B * P) (hw : w = (X : ℝ) / (X : ℝ) ^ n)
    (hs : 4 * B * w < 1) :
    ∃ D : ℕ, 10 * B * D ≤ P ∧
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ B → ∀ z : ℤ, w ≤ |(k : ℝ) * D * n * a - z| := by
  have hB : 0 < B := lt_of_lt_of_le (by exact_mod_cast (show 0 < n by omega)) hnB
  have hx0 : 0 < X := hX
  have hw' : 0 < w := by rw [hw]; positivity
  have hdP (D : ℕ) (hd : (D : ℝ) * arcScale X ≤ 2 * (X : ℝ)) : 10 * B * D ≤ P := by
    apply le_of_mul_le_mul_left _ hB
    calc
      _ = 10 * (D * arcScale X) := by rw [← hr]; ring
      _ ≤ 10 * (2 * (X : ℝ)) := mul_le_mul_of_nonneg_left hd (by norm_num)
      _ ≤ B * P := by linarith
  by_cases hh : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ B → ∀ u : ℤ, w ≤ |(d : ℝ) * n * a - u|
  · refine ⟨1, hdP 1 ?_, ?_⟩
    · rw [← hr, Nat.cast_one, one_mul]
      linarith
    · simpa using hh
  push Not at hh
  obtain ⟨d, hd, hdB, u, hu⟩ := hh
  have hq : (d : ℝ) * n ≤ arcScale X := by
    rw [← hr, pow_two]
    exact mul_le_mul hdB hnB (by positivity) hB.le
  let e := (d : ℝ) * n * a - u
  have hlo : (d : ℝ) * (arcScale X / (X : ℝ) ^ n) < |e| :=
    ma_minor_lower n X d hn hd a u ha hq
  have he : 0 < |e| := lt_of_le_of_lt (by unfold arcScale; positivity) hlo
  let m := ⌈w / |e|⌉₊
  have hm : w ≤ (m : ℝ) * |e| := (div_le_iff₀ he).mp (Nat.le_ceil _)
  have hm' : (m : ℝ) * |e| ≤ 2 * w := by
    have h : (m : ℝ) < w / |e| + 1 := Nat.ceil_lt_add_one (by positivity)
    have h' := mul_lt_mul_of_pos_right h he
    rw [add_mul, div_mul_cancel₀ _ he.ne', one_mul] at h'
    change |e| < w at hu
    linarith
  refine ⟨m * d, hdP _ ?_, ?_⟩
  · have h := (mul_le_mul_of_nonneg_left hlo.le (by positivity : (0 : ℝ) ≤ m)).trans hm'
    rw [hw] at h
    apply (div_le_div_iff_of_pos_right (by positivity : 0 < (X : ℝ) ^ n)).mp
    rw [Nat.cast_mul]
    convert h using 1 <;> ring
  intro k hk hkB z
  let y := (k : ℝ) * (m : ℝ) * e
  have hy : |y| = (k : ℝ) * ((m : ℝ) * |e|) := by
    unfold y
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) * m), mul_assoc]
  have hl : w ≤ |y| := by
    rw [hy]
    exact hm.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hk))
  have hsmall : 2 * |y| < 1 := by
    rw [hy]
    have h := mul_le_mul hkB hm' (by positivity) hB.le
    linarith
  have hid : (k : ℝ) * ((m * d : ℕ) : ℝ) * n * a - z =
      y - ((z - (k : ℤ) * m * u : ℤ) : ℝ) := by
    unfold y e
    push_cast
    ring
  rw [hid]
  exact ma_nowrap y w hl hsmall _

private theorem ma_sep (n D : ℕ) (a B w : ℝ)
    (hD : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ B → ∀ z : ℤ, w ≤ |(k : ℝ) * D * n * a - z|)
    (i j : ℕ) (hij : i < j) (hj : (j : ℝ) ≤ B) :
    w ≤ |Int.fract (((j * D : ℕ) : ℝ) * n * a) -
      Int.fract (((i * D : ℕ) : ℝ) * n * a)| := by
  let u : ℤ := ⌊((j * D : ℕ) : ℝ) * n * a⌋
  let v : ℤ := ⌊((i * D : ℕ) : ℝ) * n * a⌋
  have hk : ((j - i : ℕ) : ℝ) ≤ B :=
    le_trans (by exact_mod_cast Nat.sub_le j i) hj
  refine (hD (j - i) (by omega) hk (u - v)).trans_eq ?_
  change _ = |(((j * D : ℕ) : ℝ) * n * a - (u : ℝ)) -
    (((i * D : ℕ) : ℝ) * n * a - (v : ℝ))|
  rw [Int.cast_sub, Nat.cast_sub hij.le, Nat.cast_mul, Nat.cast_mul]
  congr 1
  ring

private theorem ma_lip (x y : ℝ) (hs : 8 * |x - y| ≤ 1) :
    ‖charOne x - charOne y‖ ≤ 16 * |x - y| := by
  have he : charOne x - charOne y = (charOne (x - y) - 1) * charOne y := by
    rw [sub_mul, one_mul, ← ma_add, sub_add_cancel]
  rw [he, norm_mul, ma_norm, mul_one]
  let z := (↑(2 * Real.pi * (x - y)) : ℂ) * Complex.I
  have hz : ‖z‖ ≤ 8 * |x - y| := by
    unfold z
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)
  have hz' : ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := by
    apply Complex.norm_exp_sub_one_le
    exact hz.trans hs
  exact hz'.trans (by linarith)

private noncomputable def ma_rad (n X : ℕ) (U : ℝ) (j : Fin n) : ℝ :=
  U / (X : ℝ) ^ (j.val + 1)

private noncomputable def ma_left (n X : ℕ) (U : ℝ) (b : Fin n → ℝ) (j : Fin n) : ℝ :=
  max 0 (b j - ma_rad n X U j)

private noncomputable def ma_box (n X : ℕ) (U : ℝ) (b : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  Set.Icc (ma_left n X U b) (ma_left n X U b + ma_rad n X U)

private theorem ma_inbox (n X : ℕ) (U : ℝ) (hU : 0 ≤ U) (b y : Fin n → ℝ)
    (hb : b ∈ Set.Icc (0 : Fin n → ℝ) 1) (hy : y ∈ ma_box n X U b) (j : Fin n) :
    |b j - y j| ≤ ma_rad n X U j := by
  have hl := hy.1 j
  have hr := hy.2 j
  have hj : (0 : ℝ) ≤ b j := hb.1 j
  change max 0 (b j - ma_rad n X U j) ≤ y j at hl
  change y j ≤ max 0 (b j - ma_rad n X U j) + ma_rad n X U j at hr
  have hm : max 0 (b j - ma_rad n X U j) ≤ b j :=
    max_le hj (sub_le_self _ (by unfold ma_rad; positivity))
  exact abs_le.mpr ⟨by linarith, by linarith [(le_max_right _ _).trans hl]⟩

private theorem ma_subset (n X : ℕ) (hX : 1 ≤ X) (U : ℝ) (hU : U ≤ 1)
    (b : Fin n → ℝ) (hb : b ∈ Set.Icc (0 : Fin n → ℝ) 1) :
    ma_box n X U b ⊆ Set.Icc (0 : Fin n → ℝ) 1 := by
  intro y hy
  constructor
  · intro j
    exact (le_max_left _ _).trans (hy.1 j)
  intro j
  refine (hy.2 j).trans ?_
  change max 0 (b j - ma_rad n X U j) + ma_rad n X U j ≤ 1
  have hj : b j ≤ (1 : ℝ) := hb.2 j
  have hr : ma_rad n X U j ≤ 1 := by
    unfold ma_rad
    exact div_le_one_of_le₀ (hU.trans (one_le_pow₀ (by exact_mod_cast hX))) (by positivity)
  apply (le_sub_iff_add_le).mp
  exact max_le (by linarith) (by linarith)

set_option maxHeartbeats 1000000 in
private theorem ma_close (n X : ℕ) (hX : 1 ≤ X) (U : ℝ) (hU : 0 ≤ U)
    (hs : 8 * ((n : ℝ) * U) ≤ 1) (b y : Fin n → ℝ)
    (hb : b ∈ Set.Icc (0 : Fin n → ℝ) 1) (hy : y ∈ ma_box n X U b) :
    ‖polySum n X b - polySum n X y‖ ≤ (X : ℝ) * (16 * (n * U)) := by
  have hx0 : 0 < X := hX
  unfold polySum
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _x ∈ Icc 1 X, (16 * ((n : ℝ) * U)) := by
      refine sum_le_sum ?_
      intro x hx
      have hxy : |(∑ j, b j * (x : ℝ) ^ (j.val + 1)) -
          ∑ j, y j * (x : ℝ) ^ (j.val + 1)| ≤ (n : ℝ) * U := by
        rw [← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ _j : Fin n, U := by
            refine sum_le_sum ?_
            intro j _
            rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (x : ℝ) ^ (j.val + 1))]
            calc
              _ ≤ ma_rad n X U j * (X : ℝ) ^ (j.val + 1) := by
                have hr := ma_inbox n X U hU b y hb hy j
                have hxx : (x : ℝ) ≤ X := by exact_mod_cast (mem_Icc.mp hx).2
                exact mul_le_mul hr (pow_le_pow_left₀ (by positivity) hxx _) (by positivity)
                  ((abs_nonneg _).trans hr)
              _ = U := by unfold ma_rad; rw [div_mul_cancel₀ _ (by positivity)]
          _ = _ := by simp
      exact (ma_lip _ _ ((mul_le_mul_of_nonneg_left hxy (by norm_num : (0 : ℝ) ≤ 8)).trans hs)).trans
        (mul_le_mul_of_nonneg_left hxy (by norm_num))
    _ = _ := by simp [Nat.card_Icc]

set_option maxHeartbeats 1000000 in
private theorem ma_box_disj (n X : ℕ) (hn : 13 ≤ n) (hX : 1 ≤ X)
    (a t B w U : ℝ) (hw : w = (X : ℝ) / (X : ℝ) ^ n)
    (hU : 0 ≤ U) (hU' : 2 * U < 1) (D : ℕ)
    (hD : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ B → ∀ z : ℤ, w ≤ |(k : ℝ) * D * n * a - z|)
    (i j : ℕ) (hij : i < j) (hj : (j : ℝ) ≤ B) :
    Disjoint (ma_box n X U (ma_ctr n (i * D) a t)) (ma_box n X U (ma_ctr n (j * D) a t)) := by
  have hx0 : 0 < X := hX
  let r : Fin n := ⟨n - 2, by omega⟩
  have hsmall : 2 * ma_rad n X U r < w := by
    rw [hw, ma_rad, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    have he : (X : ℝ) ^ n = (X : ℝ) ^ (r.val + 1) * X := by
      rw [← pow_succ]
      exact congrArg (fun k : ℕ => (X : ℝ) ^ k) (by change n = n - 2 + 1 + 1; omega)
    rw [he]
    exact (mul_lt_mul_of_pos_right hU' (by positivity : 0 < (X : ℝ) ^ (r.val + 1) * X)).trans_eq
      (by ring)
  have hc (h : ℕ) : ma_ctr n h a t ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
    ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩
  refine Set.disjoint_left.mpr ?_
  intro y hy hz
  have hi' := ma_inbox _ _ _ hU _ _ (hc _) hy r
  have hj' := ma_inbox _ _ _ hU _ _ (hc _) hz r
  rw [ma_special n (i * D) hn a t r rfl] at hi'
  rw [ma_special n (j * D) hn a t r rfl] at hj'
  have hle := ma_sep n D a B w hD i j hij hj
  have hab := abs_sub_le (Int.fract (((j * D : ℕ) : ℝ) * n * a)) (y r)
    (Int.fract (((i * D : ℕ) : ℝ) * n * a))
  rw [abs_sub_comm (y r)] at hab
  linarith

private theorem ma_degrees (n : ℕ) :
    (∑ j : Fin n, (j.val + 1)) = weightSum n := by
  have h (m : ℕ) : 2 * (∑ j : Fin m, (j.val + 1)) = m * (m + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      ring
  unfold weightSum
  have hh := h n
  omega

set_option maxHeartbeats 1000000 in
private theorem ma_vol (n X : ℕ) (U : ℝ) (hU : 0 ≤ U) (b : Fin n → ℝ) :
    (volume (ma_box n X U b)).toReal = U ^ n / (X : ℝ) ^ weightSum n := by
  let L := ma_left n X U b
  let R := ma_rad n X U
  have he : ma_box n X U b = Set.pi Set.univ (fun j => Set.Icc (L j) (L j + R j)) := by
    ext y
    change ((∀ j, L j ≤ y j) ∧ (∀ j, y j ≤ L j + R j)) ↔
      ∀ j ∈ Set.univ, L j ≤ y j ∧ y j ≤ L j + R j
    simp [forall_and]
  rw [he, volume_pi_pi, ENNReal.toReal_prod]
  calc
    _ = ∏ j, R j := by
      apply prod_congr rfl
      intro j _
      have h : 0 ≤ R j := by unfold R ma_rad; positivity
      rw [Real.volume_Icc, add_sub_cancel_left, ENNReal.toReal_ofReal h]
    _ = _ := by
      unfold R ma_rad
      rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum, ma_degrees]

private theorem ma_cont (n X s : ℕ) :
    Continuous (fun b => ‖polySum n X b‖ ^ (2 * s)) := by
  unfold polySum charOne
  fun_prop

set_option maxHeartbeats 1000000 in
private theorem ma_pack (n : ℕ) (S : Finset ℕ) (A : ℕ → Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) (K V : ℝ) (hf : Continuous f) (hf' : ∀ x, 0 ≤ f x)
    (hm : ∀ i, MeasurableSet (A i))
    (hv : ∀ i, (volume (A i)).toReal = V)
    (hsub : ∀ i, A i ⊆ Set.Icc (0 : Fin n → ℝ) 1)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i < j → Disjoint (A i) (A j))
    (hl : ∀ i ∈ S, ∀ x ∈ A i, K ≤ f x) :
    (S.card : ℝ) * (V * K) ≤ ∫ x in Set.Icc (0 : Fin n → ℝ) 1, f x := by
  classical
  let Q := Set.Icc (0 : Fin n → ℝ) 1
  let g : ℕ → (Fin n → ℝ) → ℝ := fun i => (A i).indicator (fun _ => K)
  have hg (i : ℕ) : Integrable (g i) := by
    have hk : IntegrableOn (fun _ : Fin n → ℝ => K) (Set.Icc (0 : Fin n → ℝ) 1) :=
      continuous_const.integrableOn_Icc
    exact (integrable_indicator_iff (hm i)).mpr (hk.mono_set (hsub i))
  have hval (i : ℕ) : (∫ x, g i x) = V * K := by
    unfold g
    rw [integral_indicator (hm i), setIntegral_const, smul_eq_mul, ← hv i] <;> rfl
  have hsum (x : Fin n → ℝ) : (∑ i ∈ S, g i x) ≤ Q.indicator f x := by
    by_cases hx : ∃ i ∈ S, x ∈ A i
    · obtain ⟨i,hi,hi'⟩ := hx
      rw [sum_eq_single_of_mem i hi]
      · unfold g
        rw [Set.indicator_of_mem hi', Set.indicator_of_mem (show x ∈ Q from hsub i hi')]
        exact hl i hi x hi'
      intro j hj hne
      have hnot : x ∉ A j := by
        intro hj'
        rcases lt_or_gt_of_ne hne with h | h
        · exact Set.disjoint_left.mp (hd j hj i hi h) hj' hi'
        · exact Set.disjoint_left.mp (hd i hi j hj h) hi' hj'
      exact Set.indicator_of_notMem hnot (fun _ => K)
    · push Not at hx
      have he : ∀ i ∈ S, g i x = 0 := fun i hi => Set.indicator_of_notMem (hx i hi) (fun _ => K)
      rw [sum_eq_zero he]
      by_cases h : x ∈ Q
      · rw [Set.indicator_of_mem h]
        exact hf' x
      · rw [Set.indicator_of_notMem h]
  have hQ : MeasurableSet Q := measurableSet_Icc
  have hfi : Integrable (Q.indicator f) :=
    (integrable_indicator_iff hQ).mpr (hf.integrableOn_Icc)
  calc
    _ = ∑ i ∈ S, ∫ x, g i x := by simp only [hval, sum_const, nsmul_eq_mul]
    _ = ∫ x, ∑ i ∈ S, g i x := (integral_finsetSum _ (fun i _ => hg i)).symm
    _ ≤ ∫ x, Q.indicator f x :=
      integral_mono (integrable_finsetSum _ (fun i _ => hg i)) hfi hsum
    _ = _ := integral_indicator hQ

set_option maxHeartbeats 1000000 in
private theorem ma_lower (n X : ℕ) (hn : 13 ≤ n) (hX : 1 ≤ X)
    (a t B P w U : ℝ) (ha : ¬ Major n X a)
    (hnB : (n : ℝ) ≤ B) (hr : B ^ 2 = arcScale X) (hrx : B ^ 2 ≤ (X : ℝ))
    (hp : 20 * (X : ℝ) ≤ B * P) (hw : w = (X : ℝ) / (X : ℝ) ^ n)
    (hs : 4 * B * w < 1) (hU : 0 ≤ U) (hU' : 2 * U < 1)
    (hsmall : 8 * ((n : ℝ) * U) ≤ 1) (htiny : (X : ℝ) * (16 * (n * U)) ≤ P / 4)
    (hbad : P < ‖twistSum n X a t‖) :
    B * (U ^ n / (X : ℝ) ^ weightSum n * (P / 2) ^ (2 * momentIndex n)) ≤
      ∫ y in Set.Icc (0 : Fin n → ℝ) 1, ‖polySum n X y‖ ^ (2 * momentIndex n) := by
  obtain ⟨D,hDP,hD⟩ := ma_stride n X hn hX a B P w ha hnB hr hrx hp hw hs
  let S := range (⌊B⌋₊ + 1)
  let b := fun i => ma_ctr n (i * D) a t
  have hiB (i : ℕ) (hi : i ∈ S) : (i : ℝ) ≤ B := by
    have h : i < ⌊B⌋₊ + 1 := mem_range.mp hi
    exact le_trans (by exact_mod_cast (show i ≤ ⌊B⌋₊ by omega))
      (Nat.floor_le (le_trans (by positivity) hnB))
  have hb (i : ℕ) : b i ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
    ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩
  have hB := (Nat.cast_nonneg (α := ℝ) n).trans hnB
  have hP : 0 ≤ P := le_trans (by positivity) hDP
  have hc : B ≤ (S.card : ℝ) := by
    unfold S
    rw [card_range, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ U ^ n / (X : ℝ) ^ weightSum n *
    (P / 2) ^ (2 * momentIndex n))).trans
  refine ma_pack n S (fun i => ma_box n X U (b i))
    (fun y => ‖polySum n X y‖ ^ (2 * momentIndex n))
    ((P / 2) ^ (2 * momentIndex n)) (U ^ n / (X : ℝ) ^ weightSum n)
    (ma_cont n X (momentIndex n))
    (fun _ => by positivity) (fun _ => measurableSet_Icc) (fun i => ma_vol _ _ _ hU (b i))
    (fun i => ma_subset _ _ hX _ (by linarith) _ (hb i)) ?_ ?_
  · intro i _ j hj hij
    exact ma_box_disj n X hn hX a t B w U hw hU hU' D hD i j hij (hiB j hj)
  intro i hi y hy
  apply pow_le_pow_left₀ (by positivity)
  have hclose := ma_close n X hX U hU hsmall (b i) y (hb i) hy
  have htri := norm_sub_norm_le (polySum n X (b i)) (polySum n X y)
  have htrans := ma_translate n X (i * D) (by omega) a t
  change ‖twistSum n X a t‖ ≤ ‖polySum n X (b i)‖ + 2 * ((i * D : ℕ) : ℝ) at htrans
  rw [Nat.cast_mul] at htrans
  have hshift := mul_le_mul_of_nonneg_right (hiB i hi) (by positivity : (0 : ℝ) ≤ D)
  linarith

set_option maxHeartbeats 1000000 in
private theorem ma_cost (n s K : ℕ) (hn : 0 < n) (hns : n ≤ s)
    (x C d : ℝ) (hx : 1 ≤ x) (hd : d = 1 / (100 * (s : ℝ)))
    (hbig : C * ((100 * (n : ℝ)) ^ n * 2 ^ (2 * s)) < x ^ (1 / 32 : ℝ)) :
    C * x ^ ((2 * (s : ℝ) - K) + 1 / 1000) <
      x ^ (1 / 16 : ℝ) * (((x ^ (-d : ℝ) / (100 * (n : ℝ))) ^ n / x ^ K) *
        (x ^ (1 - d : ℝ) / 2) ^ (2 * s)) := by
  have hx' : 0 < x := by linarith
  have hs : (0 : ℝ) < s := by exact_mod_cast hn.trans_le hns
  have hd0 : 0 < d := by rw [hd]; positivity
  have hsd : (s : ℝ) * d = 1 / 100 := by rw [hd]; field_simp
  have hnd : (n : ℝ) * d ≤ 1 / 100 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hns : (n : ℝ) ≤ s) hd0.le).trans_eq hsd
  let E : ℝ := 1 / 16 + ((-d * n - K) + (1 - d) * ((2 * s : ℕ) : ℝ))
  have hE : 1 / 32 + ((2 * (s : ℝ) - K) + 1 / 1000) ≤ E := by
    unfold E
    push_cast
    linarith
  have heq : x ^ E / ((100 * (n : ℝ)) ^ n * 2 ^ (2 * s)) =
      x ^ (1 / 16 : ℝ) * (((x ^ (-d : ℝ) / (100 * (n : ℝ))) ^ n / x ^ K) *
        (x ^ (1 - d : ℝ) / 2) ^ (2 * s)) := by
    unfold E
    rw [Real.rpow_add hx', Real.rpow_add hx', Real.rpow_sub hx',
      Real.rpow_mul_natCast hx'.le, Real.rpow_natCast, Real.rpow_mul_natCast hx'.le,
      div_pow, div_pow]
    ring
  rw [← heq, lt_div_iff₀ (by positivity)]
  calc
    _ = C * ((100 * (n : ℝ)) ^ n * 2 ^ (2 * s)) *
        x ^ ((2 * (s : ℝ) - K) + 1 / 1000) := by ring
    _ < x ^ (1 / 32 : ℝ) * x ^ ((2 * (s : ℝ) - K) + 1 / 1000) :=
      mul_lt_mul_of_pos_right hbig (by positivity)
    _ ≤ x ^ E := by rw [← Real.rpow_add hx']; exact Real.rpow_le_rpow_of_exponent_le hx hE

set_option maxHeartbeats 1000000 in
private theorem ma_scales (n X : ℕ) (hn : 13 ≤ n) (hX : 1 ≤ X)
    (B P w U d : ℝ) (hd : 0 < d) (hd' : d ≤ 1 / 32)
    (hb : B = (X : ℝ) ^ (1 / 16 : ℝ))
    (hp : P = (X : ℝ) ^ (1 - d : ℝ)) (hw : w = (X : ℝ) / (X : ℝ) ^ n)
    (hu : U = (X : ℝ) ^ (-d : ℝ) / (100 * (n : ℝ)))
    (hbig : 20 + (n : ℝ) < (X : ℝ) ^ (1 / 32 : ℝ)) :
    (n : ℝ) ≤ B ∧ B ^ 2 = arcScale X ∧ B ^ 2 ≤ (X : ℝ) ∧ 20 * (X : ℝ) ≤ B * P ∧
    4 * B * w < 1 ∧ 0 ≤ U ∧ 2 * U < 1 ∧ 8 * ((n : ℝ) * U) ≤ 1 ∧
      (X : ℝ) * (16 * (n * U)) ≤ P / 4 := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx' : (0 : ℝ) < X := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hB : B ^ 2 = arcScale X := by
    unfold arcScale
    rw [hb, ← Real.rpow_mul_natCast hx'.le]
    congr 1
    norm_num
  have hU : 0 ≤ U := by rw [hu]; positivity
  have hnU : (n : ℝ) * U = (X : ℝ) ^ (-d : ℝ) / 100 := by rw [hu]; field_simp
  have hU1 : (X : ℝ) ^ (-d : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  refine ⟨?_, hB, ?_, ?_, ?_, hU, ?_, ?_, ?_⟩
  · rw [hb]
    exact le_trans (by linarith : (n : ℝ) ≤ (X : ℝ) ^ (1 / 32 : ℝ))
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  · rw [hB, arcScale]
    exact Real.rpow_le_self_of_one_le hx (by norm_num)
  · rw [hb, hp, ← Real.rpow_add hx']
    calc
      _ ≤ (X : ℝ) ^ (1 / 32 : ℝ) * X :=
        mul_le_mul_of_nonneg_right (by linarith) hx'.le
      _ = (X : ℝ) ^ (1 / 32 + 1 : ℝ) := by rw [Real.rpow_add hx', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  · have h4 : 4 * B < (X : ℝ) := by
      rw [hb]
      calc
        _ < (X : ℝ) ^ (1 / 32 : ℝ) * (X : ℝ) ^ (1 / 16 : ℝ) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ ≤ (X : ℝ) := by
          rw [← Real.rpow_add hx']
          exact Real.rpow_le_self_of_one_le hx (by norm_num)
    rw [hw, ← mul_div_assoc, div_lt_one (by positivity)]
    exact (mul_lt_mul_of_pos_right h4 hx').trans_le
      (by rw [← pow_two]; exact pow_le_pow_right₀ hx (by omega))
  · linarith [le_mul_of_one_le_left hU hn']
  · linarith
  · rw [hp, hnU, sub_eq_add_neg, Real.rpow_add hx', Real.rpow_one]
    linarith [show 0 ≤ (X : ℝ) * (X : ℝ) ^ (-d : ℝ) by positivity]

end

theorem part_minor (n : ℕ) (hn : 13 ≤ n) (hm : Moments n) : MinorBound n := by
  obtain ⟨C,hC,hmom⟩ := hm
  let s := momentIndex n
  let A := (100 * (n : ℝ)) ^ n * (2 : ℝ) ^ (2 * s)
  have hn0 : 0 < n := by omega
  have hns : n ≤ s := by
    unfold s momentIndex
    have h := Nat.pow_le_pow_right hn0 (by decide : 1 ≤ 3)
    rw [pow_one] at h
    omega
  have hA : 0 < A := by unfold A; positivity
  have ht : Filter.Tendsto (fun i : ℕ => (i : ℝ) ^ (1 / 32 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 32)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (ht.eventually
    (Filter.eventually_gt_atTop (20 + (n : ℝ) + C * A)))
  refine ⟨N + 1, ?_⟩
  intro X hX a t ha
  have hX' : 1 ≤ X := by omega
  have hbig : 20 + (n : ℝ) + C * A < (X : ℝ) ^ (1 / 32 : ℝ) := hN X (by omega)
  let d : ℝ := 1 / (100 * (s : ℝ))
  let B := (X : ℝ) ^ (1 / 16 : ℝ)
  let P := (X : ℝ) ^ (1 - d : ℝ)
  let U := (X : ℝ) ^ (-d : ℝ) / (100 * (n : ℝ))
  let w := (X : ℝ) / (X : ℝ) ^ n
  have hs : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hs0 : (0 : ℝ) < s := by linarith
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 / 32 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨hnB,hr,hrx,hp,hsmall,hU,hU',hu,hu'⟩ :=
    ma_scales n X hn hX' B P w U d hd hd' rfl rfl rfl rfl (by linarith [mul_pos hC hA])
  by_contra! hbad
  have hlo := ma_lower n X hn hX' a t B P w U ha hnB hr hrx hp rfl hsmall hU hU' hu hu' hbad
  have hcost := ma_cost n s (weightSum n) hn0 hns X C d (by exact_mod_cast hX') rfl
    (show C * A < (X : ℝ) ^ (1 / 32 : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact hcost.not_ge (hlo.trans (hmom X hX').1)

open Finset in
private noncomputable def sAv (q : ℕ) (f : ℕ → ℂ) : ℂ :=
  (∑ x ∈ range q, f x) / q

private def sPer (q : ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ ⦃x y : ℕ⦄, Nat.ModEq q x y → f x = f y

private noncomputable def sE (q x : ℕ) : ℂ := charOne ((x : ℝ) / q)

private theorem se_zero (q : ℕ) : sE q 0 = 1 := by simp [sE, charOne]

private theorem se_add (q x y : ℕ) : sE q (x+y) = sE q x * sE q y := by
  simp only [sE, charOne, Nat.cast_add, add_div, mul_add, Complex.ofReal_add, add_mul,
    Complex.exp_add]

private theorem se_norm (q x : ℕ) : ‖sE q x‖ = 1 := by
  simp [sE, charOne, Complex.norm_exp]

private theorem se_unit (q x : ℕ) : sE q x ≠ 0 := Complex.exp_ne_zero _

private theorem se_dvd {q x : ℕ} (h : q ∣ x) : sE q x = 1 := by
  rcases h with ⟨t,rfl⟩
  by_cases hq : q = 0
  · simp [hq, se_zero]
  unfold sE charOne
  rw [show ((q*t : ℕ) : ℝ) / q = t by push_cast; field_simp]
  rw [show (↑(2 * Real.pi * (t:ℝ)) : ℂ) * Complex.I =
      t * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

private theorem se_per (q : ℕ) : sPer q (sE q) := by
  have hm (x : ℕ) : sE q (x%q) = sE q x := by
    calc
      _ = sE q (x%q + q*(x/q)) := by rw [se_add, se_dvd (dvd_mul_right _ _), mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  intro x y h
  exact (hm x).symm.trans ((congrArg (sE q) (show x%q=y%q from h)).trans (hm y))

private theorem se_scale (q x d : ℕ) (hd : 0 < d) :
    sE (q*d) (x*d) = sE q x := by
  unfold sE
  push_cast
  rw [mul_div_mul_right _ _ (by positivity : (d:ℝ) ≠ 0)]

private theorem se_frac (q x : ℕ) : sE q x = 1 → q ≠ 0 → q ∣ x := by
  intro h hq
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
  have he : (↑((x:ℝ) / q) : ℂ) = k := by
    apply mul_right_cancel₀ (show 2 * (Real.pi:ℂ) * Complex.I ≠ 0 by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero)
    rw [← hk]
    push_cast
    ring
  have h' : (x:ℝ) / q = k := by exact_mod_cast he
  have h'' := (div_eq_iff (by positivity : (q:ℝ) ≠ 0)).mp h'
  rw [← Int.natCast_dvd_natCast]
  exact ⟨k, by rw [mul_comm]; exact_mod_cast h''⟩

private theorem sav_eq {q : ℕ} {f g : ℕ → ℂ} (h : ∀ x, f x = g x) :
    sAv q f = sAv q g := by rw [funext h]

private theorem sav_const {q : ℕ} (hq : 0 < q) (z : ℂ) :
    sAv q (fun _ => z) = z := by
  simp only [sAv, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast hq.ne' : (q:ℂ) ≠ 0)]

private theorem sav_mul (q : ℕ) (z : ℂ) (f : ℕ → ℂ) :
    sAv q (fun x => z * f x) = z * sAv q f := by
  unfold sAv
  rw [← Finset.mul_sum, mul_div_assoc]

private theorem sav_add (q : ℕ) (f g : ℕ → ℂ) :
    sAv q (fun x => f x + g x) = sAv q f + sAv q g := by
  unfold sAv
  rw [Finset.sum_add_distrib, add_div]

private theorem sav_comm (q d : ℕ) (f : ℕ → ℕ → ℂ) :
    sAv q (fun x => sAv d (fun y => f x y)) =
      sAv d (fun y => sAv q (fun x => f x y)) := by
  simp only [sAv, ← Finset.sum_div]
  rw [Finset.sum_comm, div_right_comm]

private theorem sav_perm {q : ℕ} (hq : 0 < q) {f : ℕ → ℂ} (hf : sPer q f)
    (g : ℕ → ℕ) (hg : ∀ x y, Nat.ModEq q (g x) (g y) → Nat.ModEq q x y) :
    sAv q (fun x => f (g x)) = sAv q f := by
  unfold sAv
  congr 1
  let u := fun x => g x % q
  have hu : ∀ x ∈ Finset.range q, u x ∈ Finset.range q :=
    fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hq)
  have hi : Set.InjOn u ↑(Finset.range q) := by
    intro x hx y hy h
    exact (hg x y h).eq_of_lt_of_lt (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
  have hh : (Finset.range q).image u = Finset.range q :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hu)
      (le_of_eq (Finset.card_image_of_injOn hi).symm)
  calc
    _ = ∑ x ∈ Finset.range q, f (u x) := Finset.sum_congr rfl fun _ _ =>
      hf (Nat.mod_modEq _ _).symm
    _ = ∑ x ∈ (Finset.range q).image u, f x := (Finset.sum_image hi).symm
    _ = _ := by rw [hh]

private theorem s_cancel_l {k q x y : ℕ} (h : k.Coprime q)
    (he : Nat.ModEq q (k*x) (k*y)) : Nat.ModEq q x y := by
  have aux (a b) (hab : a ≤ b) (ht : Nat.ModEq q (k*a) (k*b)) : Nat.ModEq q a b := by
    rw [Nat.modEq_iff_dvd' hab]
    rw [Nat.modEq_iff_dvd' (Nat.mul_le_mul_left k hab), ← Nat.mul_sub] at ht
    exact h.symm.dvd_of_dvd_mul_left ht
  rcases le_total x y with hxy|hyx
  · exact aux x y hxy he
  · exact (aux y x hyx he.symm).symm

private theorem s_cancel_r {k q x y : ℕ} (h : k.Coprime q)
    (he : Nat.ModEq q (x*k) (y*k)) : Nat.ModEq q x y := by
  rw [mul_comm x, mul_comm y] at he
  exact s_cancel_l h he

private theorem s_add_l (k : ℕ) {q x y : ℕ}
    (he : Nat.ModEq q (k+x) (k+y)) : Nat.ModEq q x y := by
  have aux (a b : ℕ) (hab : a ≤ b) (ht : Nat.ModEq q (k+a) (k+b)) : Nat.ModEq q a b := by
    rw [Nat.modEq_iff_dvd' hab]
    rw [Nat.modEq_iff_dvd' (show k+a ≤ k+b by omega),
      show k+b-(k+a) = b-a by omega] at ht
    exact ht
  rcases le_total x y with hxy|hyx
  · exact aux x y hxy he
  · exact (aux y x hyx he.symm).symm

private theorem s_add_r (k : ℕ) {q x y : ℕ}
    (he : Nat.ModEq q (x+k) (y+k)) : Nat.ModEq q x y := by
  rw [add_comm x, add_comm y] at he
  exact s_add_l k he

private theorem sav_shift {q : ℕ} (hq : 0 < q) {f : ℕ → ℂ} (hf : sPer q f) (d : ℕ) :
    sAv q (fun x => f (x+d)) = sAv q f :=
  sav_perm hq hf (·+d) fun _ _ h => s_add_r d h

private theorem sav_orth {q : ℕ} (hq : 0 < q) (x y : ℕ) :
    sAv q (fun a => sE q (a*x) / sE q (a*y)) =
      if Nat.ModEq q x y then 1 else 0 := by
  split
  next h =>
    simp only [se_per q (h.mul_left _), div_self (se_unit _ _), sav_const hq]
  next h =>
    let f := fun a => sE q (a*x) / sE q (a*y)
    have hf : sPer q f := by
      intro a b h
      exact congrArg₂ (· / ·) (se_per q (h.mul_right _)) (se_per q (h.mul_right _))
    have he : sE q x / sE q y ≠ 1 := by
      intro he
      have he' := (div_eq_one_iff_eq (se_unit _ _)).mp he
      have hu : sE q (x+(q-1)*y) = 1 := by
        rw [se_add, he', ← se_add, ← one_add_mul, show 1+(q-1)=q by omega]
        exact se_dvd (dvd_mul_right _ _)
      have hh : Nat.ModEq q (x+(q-1)*y) (y+(q-1)*y) := by
        rw [← one_add_mul, show 1+(q-1)=q by omega]
        exact (Nat.modEq_zero_iff_dvd.mpr (se_frac q _ hu hq.ne')).trans
          (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
      exact h (s_add_r _ hh)
    have ht : sE q x / sE q y * sAv q f = sAv q f := by
      rw [← sav_mul]
      refine Eq.trans ?_ (sav_shift hq hf 1)
      apply sav_eq
      intro a
      simp only [f, add_mul, one_mul, se_add, div_mul_div_comm]
      ring
    by_contra hn
    exact he (mul_right_cancel₀ (show sAv q f ≠ 0 from hn) (ht.trans (one_mul _).symm))

private theorem sav_more {q d : ℕ} (hd : 0 < d) {f : ℕ → ℂ} (hf : sPer q f) :
    sAv (q*d) f = sAv q f := by
  have hm (k : ℕ) : (∑ i ∈ Finset.range (q*k), f i) = k * (∑ i ∈ Finset.range q, f i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact hf (by simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q k)).add_right i)
  unfold sAv
  rw [hm, Nat.cast_mul, mul_comm (d:ℂ), mul_div_mul_right _ _ (by exact_mod_cast hd.ne' : (d:ℂ) ≠ 0)]

private theorem sav_pair {q d : ℕ} (hq : 0 < q) (hd : 0 < d) (hc : Nat.Coprime q d)
    {f g : ℕ → ℂ} (hf : sPer q f) (hg : sPer d g) :
    sAv (q*d) (fun x => f x * g x) = sAv q f * sAv d g := by
  let u := fun x => f x * g x
  have hu : sPer (q*d) u := by
    intro a b h
    exact congrArg₂ (· * ·) (hf (h.of_dvd (dvd_mul_right _ _)))
      (hg (h.of_dvd (dvd_mul_left _ _)))
  have ht : sAv d (fun j => sAv (q*d) (fun x => u (x+q*j))) = sAv (q*d) u := by
    simp only [sav_shift (Nat.mul_pos hq hd) hu, sav_const hd]
  change sAv (q*d) u = _
  rw [← ht, sav_comm]
  calc
    _ = sAv (q*d) (fun x => sAv d g * f x) := by
      apply sav_eq
      intro x
      have hm (j : ℕ) : f (x + q*j) = f x :=
        hf (by simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q j)).add_left x)
      have hp : sAv d (fun j => g (x+q*j)) = sAv d g := by
        apply sav_perm hd hg (fun j => x+q*j)
        intro a b h
        exact s_cancel_l hc
          (s_add_l x h)
      simp only [u, hm, sav_mul, hp]
      exact mul_comm _ _
    _ = _ := by rw [sav_mul, sav_more hd hf, mul_comm]

private def sD (s : Finset ℕ) := ∏ p ∈ s, p

private def sPr (s : Finset ℕ) : Prop := ∀ p ∈ s, Nat.Prime p

private noncomputable def sW (s : Finset ℕ) (x : ℕ) : ℂ :=
  ∏ p ∈ s, if p ∣ x then (0:ℂ) else (1-1/(p:ℂ))⁻¹

private theorem sd_pos {s : Finset ℕ} (hs : sPr s) : 0 < sD s :=
  Finset.prod_pos fun p h => (hs p h).pos

private theorem sw_per {s : Finset ℕ} : sPer (sD s) (sW s) := by
  intro x y h
  apply Finset.prod_congr rfl
  intro p hp
  have hd : p ∣ x ↔ p ∣ y := h.dvd_iff (Finset.dvd_prod_of_mem (fun l => l) hp)
  by_cases hx : p ∣ x
  · rw [if_pos hx, if_pos (hd.mp hx)]
  · rw [if_neg hx, if_neg (mt hd.mpr hx)]

private theorem sd_cop {s : Finset ℕ} {q : ℕ} (hs : sPr s)
    (h : ∀ p ∈ s, ¬ p ∣ q) : Nat.Coprime (sD s) q := by
  exact Nat.coprime_prod_left_iff.mpr (fun p hp =>
    (hs p hp).coprime_iff_not_dvd.mpr (h p hp))

private theorem sd_disj {s t : Finset ℕ} (hs : sPr s) (ht : sPr t) (hh : Disjoint s t) :
    Nat.Coprime (sD s) (sD t) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_prod_right_iff.mpr
  intro l hl
  exact (Nat.coprime_primes (hs p hp) (ht l hl)).mpr
    (fun e => Finset.disjoint_left.mp hh hp (e.symm ▸ hl))

private theorem sw_single {p : ℕ} (h : p.Prime) :
    sAv p (sW {p}) = 1 := by
  have hz (x : ℕ) (hx : x ∈ Finset.range p) : p ∣ x ↔ x = 0 := by
    rw [← Nat.modEq_zero_iff_dvd, Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hx),
      Nat.zero_mod]
  let v : ℂ := (1-1/(p:ℂ))⁻¹
  have h' : (∑ x ∈ Finset.range p, sW {p} x) =
      ∑ x ∈ Finset.range p, (v - if x=0 then v else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [sW, Finset.prod_singleton, hz x hx, v]
    split <;> simp
  have h0 : (p:ℂ) ≠ 0 := by exact_mod_cast h.ne_zero
  have h1 : (p:ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne_one)
  unfold sAv
  rw [h', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr h.pos), ← sub_one_mul]
  unfold v
  field_simp

private theorem sw_av {s : Finset ℕ} (hs : sPr s) :
    sAv (sD s) (sW s) = 1 := by
  induction s using Finset.induction_on with
  | empty => simp [sD, sW, sAv]
  | @insert p s hn ih =>
    have hp := hs p (Finset.mem_insert_self _ _)
    have ht : sPr s := fun q h => hs q (Finset.mem_insert_of_mem h)
    have h1 : sPr {p} := by simpa [sPr] using hp
    have hh : Disjoint {p} s := Finset.disjoint_singleton_left.mpr hn
    rw [← Finset.singleton_union, show sD ({p} ∪ s) = sD {p} * sD s from
      Finset.prod_union hh, show sW ({p} ∪ s) = fun x => sW {p} x * sW s x from
      funext fun x => Finset.prod_union hh, sav_pair (sd_pos h1) (sd_pos ht)
        (sd_disj h1 ht hh) sw_per sw_per, ih ht, mul_one]
    simpa [sD] using sw_single hp


private theorem sw_base (Z x : ℕ) : (sieveWt Z x : ℂ) = sW (sievePrimes Z) x := by
  have hp (p) (h : p ∈ sievePrimes Z) := (Finset.mem_filter.mp h).2
  unfold sieveWt
  split
  next hc =>
    have ht (p) (h : p ∈ sievePrimes Z) : ¬ p ∣ x :=
      (hp p h).coprime_iff_not_dvd.mp
        ((Nat.coprime_prod_right_iff.mp hc p h).symm)
    simp only [density, Complex.ofReal_inv, Complex.ofReal_prod, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p h => (if_neg (ht p h)).symm
  next hc =>
    unfold sieveMod at hc
    rw [Nat.coprime_prod_right_iff] at hc
    push Not at hc
    obtain ⟨p,hp',h⟩ := hc
    have hd : p ∣ x := by
      by_contra hn
      exact h ((hp p hp').coprime_iff_not_dvd.mpr hn).symm
    rw [Complex.ofReal_zero]
    symm
    unfold sW
    apply Finset.prod_eq_zero hp'
    exact if_pos hd

private noncomputable def sB (n : ℕ) (s : Finset ℕ) (q a : ℕ) : ℂ :=
  sAv (sD s * q) (fun x => sW s x * sE q (a * x^n))

private theorem sb_eq (n Z q a : ℕ) : complete n Z q a = sB n (sievePrimes Z) q a := by
  simp only [complete, sB, sAv, sE, sD, sieveMod, sw_base, Nat.cast_mul, Nat.cast_pow]

private theorem sb_per (n : ℕ) (s : Finset ℕ) (q : ℕ) : sPer q (sB n s q) := by
  intro a b h
  apply sav_eq
  intro x
  rw [se_per q (h.mul_right _)]

private theorem sb_one (n : ℕ) {s : Finset ℕ} (hs : sPr s) (a : ℕ) :
    sB n s 1 a = 1 := by
  simp only [sB, mul_one, se_dvd (one_dvd _), sw_av hs]

private theorem sb_join (n : ℕ) {s t : Finset ℕ} (hs : sPr s) (ht : sPr t)
    (hj : Disjoint s t) {q d : ℕ} (hq : 0 < q) (hd : 0 < d)
    (hc : Nat.Coprime (sD s * q) (sD t * d)) (a b : ℕ) :
    sB n (s ∪ t) (q*d) (a*d+b*q) = sB n s q a * sB n t d b := by
  have hp (u : Finset ℕ) (k j : ℕ) :
      sPer (sD u * k) (fun x => sW u x * sE k (j * x^n)) := by
    intro x y h
    exact congrArg₂ (· * ·) (sw_per (h.of_dvd (dvd_mul_right _ _)))
      (se_per k (((h.of_dvd (dvd_mul_left _ _)).pow n).mul_left _))
  unfold sB
  rw [← sav_pair (Nat.mul_pos (sd_pos hs) hq) (Nat.mul_pos (sd_pos ht) hd) hc
    (hp s q a) (hp t d b), show sD (s ∪ t) = sD s * sD t from Finset.prod_union hj,
    mul_mul_mul_comm (sD s)]
  apply sav_eq
  intro x
  rw [show sW (s ∪ t) x = sW s x * sW t x from Finset.prod_union hj, add_mul, se_add,
    mul_right_comm a, mul_right_comm b, se_scale _ _ _ hd,
    show sE (q*d) (b*x^n*q) = sE d (b*x^n) by rw [mul_comm q, se_scale _ _ _ hq]]
  ring

private theorem sb_drop (n : ℕ) {s t : Finset ℕ} (hs : sPr s) (ht : sPr t)
    (hj : Disjoint s t) {q : ℕ} (hq : 0 < q) (hc : Nat.Coprime (sD t) q) (a : ℕ) :
    sB n (s ∪ t) q a = sB n s q a := by
  have he := sb_join n hs ht hj hq (show 0 < 1 by decide)
    (by rw [mul_one]; exact Nat.coprime_mul_iff_left.mpr ⟨sd_disj hs ht hj,hc.symm⟩) a 0
  simpa [sb_one n ht] using he

private theorem sb_mul (n : ℕ) {s : Finset ℕ} (hs : sPr s)
    {q d : ℕ} (hq : 0 < q) (hd : 0 < d) (hc : Nat.Coprime q d) (a b : ℕ) :
    sB n s (q*d) (a*d+b*q) = sB n s q a * sB n s d b := by
  let u := s.filter (· ∣ q)
  let v := s.filter (fun p => ¬ p ∣ q)
  have hu : sPr u := fun p h => hs p (Finset.mem_filter.mp h).1
  have hv : sPr v := fun p h => hs p (Finset.mem_filter.mp h).1
  have hj : Disjoint u v := by
    apply Finset.disjoint_left.mpr
    intro p h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have he : u ∪ v = s := by
    ext p
    simp only [u,v,Finset.mem_union,Finset.mem_filter]
    tauto
  have h1 : Nat.Coprime (sD v) q := sd_cop hv (fun p h => (Finset.mem_filter.mp h).2)
  have h2 : Nat.Coprime (sD u) d := by
    apply Nat.coprime_prod_left_iff.mpr
    exact fun p h => hc.of_dvd_left (Finset.mem_filter.mp h).2
  rw [← he, sb_drop n hu hv hj hq h1, Finset.union_comm,
    sb_drop n hv hu hj.symm hd h2, Finset.union_comm]
  apply sb_join n hu hv hj hq hd
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  exact ⟨⟨sd_disj hu hv hj,h2⟩,h1.symm,hc⟩


private theorem sred_card (q : ℕ) : (reduced q).card = q.totient := by
  simp [Nat.totient, reduced, Nat.coprime_comm]

private theorem sred_mul {M : Type} [CommSemiring M] (F : ℕ → ℕ → M)
    {q d : ℕ} (hq : 0 < q) (hd : 0 < d) (hc : Nat.Coprime q d)
    (hm : ∀ a b, F (q*d) ((a*d+b*q)%(q*d)) = F q a * F d b) :
    (∑ a ∈ reduced (q*d), F (q*d) a) =
      (∑ a ∈ reduced q, F q a) * ∑ b ∈ reduced d, F d b := by
  let s := reduced q ×ˢ reduced d
  let g := fun x : ℕ × ℕ => (x.1*d+x.2*q)%(q*d)
  have hin : s.image g ⊆ reduced (q*d) := by
    apply Finset.image_subset_iff.mpr
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
    have h1 : Nat.Coprime (a*d) q :=
      Nat.coprime_mul_iff_left.mpr ⟨(Finset.mem_filter.mp ha).2,hc.symm⟩
    have h2 : Nat.Coprime (b*q) d :=
      Nat.coprime_mul_iff_left.mpr ⟨(Finset.mem_filter.mp hb).2,hc⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hq hd)), ?_⟩
    change Nat.Coprime ((a*d+b*q)%(q*d)) (q*d)
    have hm (x y : ℕ) : Nat.Coprime (x%y) y ↔ Nat.Coprime x y := by
      unfold Nat.Coprime
      rw [← Nat.gcd_rec y x, Nat.gcd_comm y x]
    rw [hm, Nat.coprime_mul_iff_right]
    constructor
    · rw [← hm, Nat.add_mul_mod_self_right, hm]
      exact h1
    · rw [add_comm, ← hm, Nat.add_mul_mod_self_right, hm]
      exact h2
  have hi : Set.InjOn g ↑s := by
    rintro ⟨a,b⟩ h ⟨c,e⟩ h' he
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
    obtain ⟨hc',he'⟩ := Finset.mem_product.mp h'
    have ht : Nat.ModEq (q*d) (a*d+b*q) (c*d+e*q) := he
    have hr (k i : ℕ) : Nat.ModEq k (i*k) 0 :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
    have h₁ : Nat.ModEq q (a*d) (c*d) := by
      simpa using (((Nat.ModEq.refl (a*d)).add (hr q b)).symm.trans
        ((ht.of_dvd (dvd_mul_right _ _)).trans ((Nat.ModEq.refl (c*d)).add (hr q e))))
    have h₂ : Nat.ModEq d (b*q) (e*q) := by
      simpa using (((hr d a).add (Nat.ModEq.refl (b*q))).symm.trans
        ((ht.of_dvd (dvd_mul_left _ _)).trans ((hr d c).add (Nat.ModEq.refl (e*q)))))
    exact Prod.ext ((s_cancel_r hc.symm h₁).eq_of_lt_of_lt
      (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hc').1))
      ((s_cancel_r hc h₂).eq_of_lt_of_lt
      (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp he').1))
  have heq : s.image g = reduced (q*d) :=
    Finset.eq_of_subset_of_card_le hin (by
      rw [Finset.card_image_of_injOn hi, Finset.card_product, sred_card, sred_card, sred_card,
        Nat.totient_mul hc])
  rw [← heq, Finset.sum_image hi, Finset.sum_product, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun b _ => hm a b)

private theorem sp_all (Z : ℕ) : sPr (sievePrimes Z) :=
  fun _ h => (Finset.mem_filter.mp h).2

private theorem sal_mul (n Z r : ℕ) {q d : ℕ} (hq : 0 < q) (hd : 0 < d)
    (hc : Nat.Coprime q d) :
    absLevel n Z r (q*d) = absLevel n Z r q * absLevel n Z r d := by
  apply sred_mul (fun k a => ‖complete n Z k a‖ ^ r) hq hd hc
  intro a b
  simp only [sb_eq, sb_per n _ _ (Nat.mod_modEq _ _), sb_mul n (sp_all Z) hq hd hc,
    norm_mul, mul_pow]

private theorem sl_eq (n Z L q : ℕ) :
    level n Z L q = ∑ a ∈ reduced q, sB n (sievePrimes Z) q a ^ arity n / sE q (a*L) := by
  simp only [level, sb_eq, sE, charOne, neg_mul, mul_neg, Complex.ofReal_neg,
    Complex.exp_neg, Nat.cast_mul, div_eq_mul_inv]

private theorem sl_mul (n Z L : ℕ) {q d : ℕ} (hq : 0 < q) (hd : 0 < d)
    (hc : Nat.Coprime q d) :
    level n Z L (q*d) = level n Z L q * level n Z L d := by
  simp only [sl_eq]
  apply sred_mul (fun k a => sB n (sievePrimes Z) k a ^ arity n / sE k (a*L)) hq hd hc
  intro a b
  rw [sb_per n _ _ (Nat.mod_modEq _ _), se_per _ ((Nat.mod_modEq _ _).mul_right L),
    sb_mul n (sp_all Z) hq hd hc, add_mul, se_add, mul_right_comm a, mul_right_comm b,
    se_scale _ _ _ hd, show sE (q*d) (b*L*q) = sE d (b*L) by
      rw [mul_comm q, se_scale _ _ _ hq], mul_pow, div_mul_div_comm]

private theorem sl_bound (n Z L q : ℕ) : ‖level n Z L q‖ ≤ absLevel n Z (arity n) q := by
  rw [sl_eq]
  apply le_trans (norm_sum_le _ _)
  simp only [absLevel, sb_eq, norm_div, norm_pow, se_norm, div_one, le_refl]


private noncomputable def sU (n p h a : ℕ) : ℂ :=
  sAv (p^h) fun x => if p ∣ x then 0 else sE (p^h) (a*x^n)

private noncomputable def sT (n p h a : ℕ) : ℂ :=
  sAv (p^h) fun x => sE (p^h) (a*x^n)

private theorem st_zero (n p a : ℕ) : sT n p 0 a = 1 := by
  simp [sT, sAv, se_dvd (one_dvd _)]

private theorem sav_mults {p : ℕ} (hp : 0 < p) (q : ℕ) (f : ℕ → ℂ) :
    sAv (p*q) (fun x => if p ∣ x then f x else 0) =
      sAv q (fun x => f (p*x)) / p := by
  have hh : ((Finset.range (p*q)).filter (p ∣ ·)) = (Finset.range q).image (p*·) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx,y,rfl⟩
      exact ⟨y,lt_of_mul_lt_mul_left hx (Nat.zero_le _),rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left hy hp,dvd_mul_right _ _⟩
  unfold sAv
  rw [← Finset.sum_filter, hh, Finset.sum_image (fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_left hp h), Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

private theorem st_rec (n p h a : ℕ) (hp : 0 < p) (hn' : 0 < n) :
    sT n p (h+1) a = sU n p (h+1) a + sT n p (h+1-n) a / p := by
  let f := fun x => sE (p^(h+1)) (a*x^n)
  have hsum : sT n p (h+1) a = sU n p (h+1) a +
      sAv (p^(h+1)) (fun x => if p ∣ x then f x else 0) := by
    unfold sT sU
    rw [← sav_add]
    apply sav_eq
    intro x
    unfold f
    split <;> simp
  rw [hsum, show sAv (p^(h+1)) (fun x => if p ∣ x then f x else 0) =
    sAv (p^h) (fun x => f (p*x)) / p by rw [pow_succ', sav_mults hp]]
  congr 2
  by_cases hn : h+1 ≤ n
  · rw [Nat.sub_eq_zero_of_le hn, st_zero, ← sav_const (pow_pos hp h) 1]
    apply sav_eq
    intro x
    apply se_dvd
    rw [mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow p hn) _) _
  · have hle : h+1-n ≤ h := by omega
    let k := h+1-n
    have hf : sPer (p^k) (fun x => sE (p^k) (a*x^n)) :=
      fun _ _ h => se_per _ ((h.pow _).mul_left _)
    unfold sT
    rw [← sav_more (pow_pos hp (h-k)) hf, ← pow_add, show k+(h-k) = h by unfold k; omega]
    apply sav_eq
    intro x
    change sE (p^(h+1)) (a*(p*x)^n) = _
    have eq : p^(h+1) = p^k * p^n := by rw [← pow_add, Nat.sub_add_cancel (by omega : n ≤ h+1)]
    rw [eq, mul_pow, show a*(p^n*x^n) = a*x^n*p^n by ring, se_scale _ _ _ (pow_pos hp n)]

private theorem sb_local (n Z p h a : ℕ) (hp : p.Prime) (hh : 0 < h) :
    sB n (sievePrimes Z) (p^h) a =
      if p ∈ sievePrimes Z then (1-1/(p:ℂ))⁻¹ * sU n p h a else sT n p h a := by
  let s := sievePrimes Z
  have hs : sPr s := sp_all Z
  have hc (t : Finset ℕ) (ht : sPr t) (hn : p ∉ t) : Nat.Coprime (sD t) (p^h) := by
    apply Nat.Coprime.pow_right
    apply Nat.coprime_prod_left_iff.mpr
    intro l hl
    exact (Nat.coprime_primes (ht l hl) hp).mpr (fun e => hn (e ▸ hl))
  split
  next hi =>
    have ht : sPr (s.erase p) := fun l hl => hs l (Finset.mem_erase.mp hl).2
    have h1 : sPr {p} := by simpa [sPr] using hp
    have hd : Disjoint {p} (s.erase p) :=
      Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)
    have he := sb_drop n h1 ht hd (pow_pos hp.pos h) (hc _ ht (Finset.notMem_erase _ _)) a
    rw [Finset.singleton_union, Finset.insert_erase hi] at he
    rw [he]
    have hper : sPer (p^h) (fun x => sW {p} x * sE (p^h) (a*x^n)) := by
      intro x y hx
      exact congrArg₂ (· * ·) (sw_per (hx.of_dvd (by
        simpa [sD] using (dvd_pow_self p hh.ne')))) (se_per _ ((hx.pow _).mul_left _))
    unfold sB sU
    rw [mul_comm (sD {p}), sav_more (sd_pos h1) hper, ← sav_mul]
    apply sav_eq
    intro x
    simp only [sW, Finset.prod_singleton]
    split <;> simp
  next hi =>
    have hx : sPr ∅ := by simp [sPr]
    have he := sb_drop n hx hs (by simp) (pow_pos hp.pos h) (hc s hs hi) a
    rw [Finset.empty_union] at he
    rw [he]
    simp [sB, sW, sD, sT]


private def sH (n p : ℕ) := 1 + n.factorization p + if p = 2 then 1 else 0

private theorem su_cancel (n p j a z c : ℕ) (hp : p.Prime) (hj : 0 < j)
    (ha : ¬p ∣ a) (hz : ¬p ∣ z) (hc : ¬p ∣ c) (he : z^n = 1 + p^j*c) :
    sU n p (j+1) a = 0 := by
  let q := p^(j+1)
  have hq : 0 < q := pow_pos hp.pos _
  let f := fun x => if p ∣ x then (0:ℂ) else sE q (a*x^n)
  have hf : sPer q f := by
    intro x y h
    unfold f
    have hd : p ∣ x ↔ p ∣ y := h.dvd_iff (dvd_pow_self p (by omega : j+1 ≠ 0))
    by_cases hx : p ∣ x
    · simp only [if_pos hx, if_pos (hd.mp hx)]
    · simp only [if_neg hx, if_neg (mt hd.mpr hx), se_per q ((h.pow n).mul_left a)]
  have hperm (t : ℕ) : sAv q (fun x => f (z^t*x)) = sAv q f := by
    apply sav_perm hq hf (fun x => z^t*x)
    exact fun _ _ h => s_cancel_l
      (((hp.coprime_iff_not_dvd.mpr hz).symm.pow_left t).pow_right _) h
  have hinc (x : ℕ) : f (z*x) = sE p (a*x^n*c) * f x := by
    unfold f
    simp only [hp.dvd_mul, or_iff_right hz]
    split
    · simp
    · have hm : a*(z*x)^n = (a*x^n*c)*p^j + a*x^n := by rw [mul_pow,he]; ring
      rw [hm, se_add, show q = p*p^j from pow_succ' p j, se_scale _ _ _ (pow_pos hp.pos _)]
  have hpow (t x : ℕ) : f (z^t*x) = sE p (t*(a*x^n*c)) * f x := by
    induction t with
    | zero => simp [se_zero]
    | succ t ih =>
      have hmod : Nat.ModEq p (a*(z^t*x)^n*c) (a*x^n*c) := by
        rw [mul_pow, ← pow_mul, mul_comm t n, pow_mul]
        have hz' : Nat.ModEq p (z^n) 1 := by
          rw [he]
          simpa using (Nat.modEq_zero_iff_dvd.mpr
            (dvd_mul_of_dvd_left (dvd_pow_self p hj.ne') c)).add_left 1
        simpa using ((((hz'.pow t).mul_right (x^n)).mul_left a).mul_right c)
      rw [pow_succ', mul_assoc z, hinc, se_per p hmod, ih, add_mul, one_mul, se_add]
      ring
  change sAv q f = 0
  have ht : sAv p (fun t => sAv q (fun x => f (z^t*x))) = sAv q f := by
    simp only [hperm, sav_const hp.pos]
  rw [← ht, sav_comm, ← sav_const hq 0]
  apply sav_eq
  intro x
  by_cases hx : p ∣ x
  · simp only [hpow, show f x = 0 from if_pos hx, mul_zero, sav_const hp.pos]
  have hn : ¬p ∣ (a*x^n*c) := by
    simp [hp.dvd_mul, ha, hc, show ¬p ∣ x^n from fun h => hx (hp.dvd_of_dvd_pow h)]
  have ho := sav_orth hp.pos (a*x^n*c) 0
  simp only [mul_zero, se_zero, div_one, Nat.modEq_zero_iff_dvd, if_neg hn] at ho
  simp only [hpow, mul_comm _ (f x), sav_mul, ho, mul_zero]


private theorem sav_norm_le {q : ℕ} (hq : 0 < q) (f : ℕ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖sAv q f‖ ≤ 1 := by
  unfold sAv
  rw [norm_div, Complex.norm_natCast, div_le_one (by positivity)]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hf i).trans_eq (by simp))

private theorem su_triv (n p h a : ℕ) (hp : 0 < p) : ‖sU n p h a‖ ≤ 1 := by
  apply sav_norm_le (pow_pos hp _)
  intro x
  split <;> simp [se_norm]

private theorem st_triv (n p h a : ℕ) (hp : 0 < p) : ‖sT n p h a‖ ≤ 1 :=
  sav_norm_le (pow_pos hp _) _ fun _ => (se_norm _ _).le

private theorem sb_norm (n Z p h a : ℕ) (hp : p.Prime) (hh : 0 < h) :
    ‖complete n Z (p^h) a‖ ≤ max (2 * ‖sU n p h a‖) ‖sT n p h a‖ := by
  rw [sb_eq, sb_local n Z p h a hp hh]
  split
  · apply le_max_of_le_left
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have h1 : 1/2 ≤ 1-1/(p:ℝ) := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) h2]
    rw [norm_inv, show (1-1/(p:ℂ)) = ↑(1-1/(p:ℝ)) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1-1/(p:ℝ)),
      ← one_div, div_le_iff₀ (by linarith)]
    linarith
  · exact le_max_right _ _

private theorem s_prime_roots (n p y : ℕ) (hp : p.Prime) (hn : 0 < n) :
    ((Finset.range p).filter fun x => Nat.ModEq p (x^n) y).card ≤ n := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let P : Polynomial (ZMod p) := Polynomial.X ^ n - Polynomial.C (y : ZMod p)
  have hd : P.natDegree = n := by simp only [P, Polynomial.natDegree_X_pow_sub_C]
  have hP : P ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hd
    omega
  let f : ℕ → ZMod p := fun x => (x:ZMod p)
  have hh : Set.InjOn f ↑((Finset.range p).filter fun x => Nat.ModEq p (x^n) y) := by
    intro a ha b hb he
    exact (ZMod.natCast_eq_natCast_iff _ _ _ |>.mp he).eq_of_lt_of_lt
      (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
  rw [← Finset.card_image_of_injOn hh]
  refine (Finset.card_le_card (t := P.roots.toFinset) ?_).trans
    ((Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans_eq hd))
  rintro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot]
  have he : ((x^n:ℕ) : ZMod p) = (y:ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Finset.mem_filter.mp hx).2
  rw [Nat.cast_pow] at he
  simp [P, f, he]


private theorem st_first (n p a : ℕ) :
    sT n p 1 a = sAv p (fun x => sE p (a*x^n)) := by simp [sT]

private theorem sav_conj (q : ℕ) (f : ℕ → ℂ) :
    (starRingEnd ℂ) (sAv q f) = sAv q (fun x => (starRingEnd ℂ) (f x)) := by
  simp [sAv]

private theorem sav_times (q : ℕ) (f : ℕ → ℂ) (z : ℂ) :
    sAv q f * z = sAv q (fun x => f x * z) := by
  unfold sAv
  rw [← Finset.sum_mul, div_mul_eq_mul_div]

private theorem st_moment (n p : ℕ) (hp : p.Prime) (hn : 0 < n) :
    ∑ a ∈ Finset.range p, ‖sT n p 1 a‖^2 ≤ (n:ℝ) := by
  let r := fun y => ((Finset.range p).filter fun x => Nat.ModEq p (x^n) y).card
  have he (a : ℕ) : (↑(‖sT n p 1 a‖^2) : ℂ) =
      sAv p (fun x => sAv p (fun y => sE p (a*x^n) / sE p (a*y^n))) := by
    have hinv (z : ℂ) (hz : ‖z‖ = 1) : (starRingEnd ℂ) z = z⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      simp
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, st_first, sav_conj, sav_times]
    simp only [hinv _ (se_norm _ _), div_eq_mul_inv, sav_mul]
  have hh : (↑(∑ a ∈ Finset.range p, ‖sT n p 1 a‖^2) : ℂ) =
      (∑ y ∈ Finset.range p, (r (y^n):ℂ)) / p := by
    have heq : sAv p (fun a => ↑(‖sT n p 1 a‖^2)) =
        sAv p (fun y => (r (y^n):ℂ) / p) := by
      simp only [he]
      have hm (x : ℕ) := sav_comm p p (fun a y => sE p (a*x^n) / sE p (a*y^n))
      rw [sav_comm]
      simp only [hm]
      rw [sav_comm]
      apply sav_eq
      intro y
      simp only [sav_orth hp.pos]
      simp only [sAv, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, mul_one, r]
    unfold sAv at heq
    rw [← Finset.sum_div] at heq
    rw [Complex.ofReal_sum]
    exact mul_right_cancel₀ (inv_ne_zero (by exact_mod_cast hp.ne_zero : (p:ℂ) ≠ 0))
      (by simpa only [div_eq_mul_inv] using heq)
  have hreal : (∑ a ∈ Finset.range p, ‖sT n p 1 a‖^2) =
      (∑ y ∈ Finset.range p, (r (y^n):ℝ)) / p := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum] using hh
  rw [hreal, div_le_iff₀ (by exact_mod_cast hp.pos : (0:ℝ)<p)]
  refine (Finset.sum_le_sum (s := Finset.range p) (g := fun _ => (n:ℝ)) ?_).trans_eq ?_
  · intro y _
    exact_mod_cast s_prime_roots n p (y^n) hp hn
  · simp [mul_comm]


private theorem st_orbit (n p a x : ℕ) (hp : p.Prime) (hx : ¬ p ∣ x) :
    sT n p 1 ((a*x^n)%p) = sT n p 1 a := by
  have hf : sPer p (fun y => sE p (a*y^n)) := by
    intro i j h
    exact se_per _ ((h.pow _).mul_left _)
  rw [st_first, st_first]
  refine Eq.trans ?_ (sav_perm hp.pos hf (x*·) (fun i j h =>
    s_cancel_l (hp.coprime_iff_not_dvd.mpr hx).symm h))
  apply sav_eq
  intro y
  rw [se_per _ ((Nat.mod_modEq _ _).mul_right _), mul_pow, mul_assoc]

private theorem st_small (n p a : ℕ) (hp : p.Prime) (hn : 0 < n) (ha : ¬p ∣ a) :
    (p:ℝ) * ‖sT n p 1 a‖ ^ 2 ≤ 2 * (n:ℝ)^2 := by
  let s := (Finset.range p).erase 0
  let f := fun x => (a*x^n)%p
  let g := fun y => ‖sT n p 1 y‖^2
  have hf (x) : f x ∈ Finset.range p := Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
  have hc (y) : (s.filter (fun x => f x = y)).card ≤ n := by
    by_cases h : ∃ z ∈ s, f z = y
    · obtain ⟨z,hz,rfl⟩ := h
      apply le_trans _ (s_prime_roots n p (z^n) hp hn)
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hx',he⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hx').2,
        s_cancel_l (hp.coprime_iff_not_dvd.mpr ha).symm he⟩
    · have heq : s.filter (fun x => f x = y) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        exact fun h' => h ⟨x,h'⟩
      simp [heq]
  have hle : (s.card:ℝ) * g a ≤ (n:ℝ)^2 := by
    calc
      _ = ∑ x ∈ s, g (f x) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_congr rfl
        intro x hx
        obtain ⟨h1,h2⟩ := Finset.mem_erase.mp hx
        have hx' : ¬p ∣ x := fun h =>
          (Finset.mem_range.mp h2).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h1) h)
        unfold g f
        rw [st_orbit _ _ _ _ hp hx']
      _ = ∑ x ∈ s, ∑ y ∈ Finset.range p, if f x = y then g y else 0 := by
        simp [hf]
      _ = ∑ y ∈ Finset.range p, ((s.filter fun x => f x = y).card:ℝ) * g y := by
        rw [Finset.sum_comm]
        simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ Finset.range p, (n:ℝ)*g y := by
        apply Finset.sum_le_sum
        intro y _
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc y) (sq_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum, sq]
        exact mul_le_mul_of_nonneg_left (st_moment n p hp hn) (by positivity)
  have hcard : p ≤ 2*s.card := by
    rw [show s.card = p-1 by unfold s; rw [Finset.card_erase_of_mem
      (Finset.mem_range.mpr hp.pos), Finset.card_range]]
    have := hp.two_le
    omega
  change (p:ℝ) * g a ≤ _
  nlinarith [mul_le_mul_of_nonneg_right (show (p:ℝ) ≤ 2*(s.card:ℝ) by exact_mod_cast hcard)
    (show 0 ≤ g a from sq_nonneg _)]

private theorem sb_first (n Z p a : ℕ) (hp : p.Prime) (hn : 13 ≤ n) (ha : ¬p ∣ a)
    (hbig : arity n < p) :
    ‖complete n Z (p^1) a‖^8 * p ≤ 1 := by
  unfold arity at hbig
  have h100 : 100 ≤ p := by nlinarith [Nat.pow_le_pow_left hn 3]
  have hp0 : (100:ℝ) ≤ p := by exact_mod_cast h100
  have hp1 : (0:ℝ)<p := by linarith
  have hn0 : (13:ℝ) ≤ n := by exact_mod_cast hn
  have hm := st_small n p a hp (by omega) ha
  have he : sU n p 1 a = sT n p 1 a - 1 / (p:ℂ) := by
    have h := st_rec n p 0 a hp.pos (by omega)
    rw [Nat.sub_eq_zero_of_le (by omega : 0+1 ≤ n), st_zero] at h
    exact eq_sub_of_add_eq h.symm
  have hu : ‖sU n p 1 a‖ ≤ ‖sT n p 1 a‖ + 1/(p:ℝ) := by
    rw [he]
    simpa using norm_sub_le (sT n p 1 a) (1/(p:ℂ))
  let t := ‖sT n p 1 a‖
  have hc : ‖complete n Z (p^1) a‖ ≤ (11/10)*(t+1/(p:ℝ)) := by
    rw [sb_eq, sb_local n Z p 1 a hp (by decide)]
    split
    · rw [norm_mul]
      apply mul_le_mul _ hu (norm_nonneg _) (by norm_num)
      have h1 : 99/100 ≤ 1-1/(p:ℝ) := by
        linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<100) hp0]
      rw [norm_inv, show (1-1/(p:ℂ)) = ↑(1-1/(p:ℝ)) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1-1/(p:ℝ)),
        ← one_div, div_le_iff₀ (by linarith)]
      linarith
    · unfold t; linarith [norm_nonneg (sT n p 1 a), show 0 < 1/(p:ℝ) by positivity]
  have hrec : (p:ℝ) * (1/(p:ℝ))^2 ≤ 1 := by
    field_simp
    linarith
  have hsq : ‖complete n Z (p^1) a‖^2 * (p:ℝ) ≤ (2*(n:ℝ))^2 := by
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc 2) hp1.le)
    have haux := mul_nonneg hp1.le (sq_nonneg (t-4*(1/(p:ℝ))))
    change (p:ℝ)*t^2 ≤ _ at hm
    nlinarith [sq_nonneg ((n:ℝ)-1)]
  have hpow : (2*(n:ℝ))^8 ≤ (p:ℝ)^3 := by
    have hnl : (3:ℝ)*n^3 ≤ p := by exact_mod_cast hbig.le
    calc
      _ ≤ (3*(n:ℝ)^3)^3 := by
        nlinarith [mul_nonneg (show (0:ℝ) ≤ 27*n-256 by linarith)
          (show (0:ℝ) ≤ (n:ℝ)^8 by positivity)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hnl _
  apply le_of_mul_le_mul_right _ (pow_pos hp1 3)
  calc
    _ = (‖complete n Z (p^1) a‖^2 * (p:ℝ))^4 := by ring
    _ ≤ ((2*(n:ℝ))^2)^4 := pow_le_pow_left₀ (by positivity) hsq _
    _ = (2*(n:ℝ))^8 := by ring
    _ ≤ 1*(p:ℝ)^3 := by rwa [one_mul]

private theorem s_bin (d k : ℕ) :
    ∃ t : ℕ, (1+d)^k = 1 + k*d + (∑ i ∈ Finset.range k, i)*d^2 + t*d^3 := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨(∑ i ∈ Finset.range k, i)+t+d*t,?_⟩
    rw [pow_succ, ht, Finset.sum_range_succ]
    ring

private theorem s_rem {p a b : ℕ} (h : p ∣ a+b) (hb : p ∣ b) : p ∣ a := by
  simpa only [Nat.add_sub_cancel] using Nat.dvd_sub h hb

private theorem s_raise (p d : ℕ) (hp : p.Prime) (hd : 0 < d)
    (hd2 : p = 2 → 2 ≤ d) (c : ℕ) (hc : ¬p ∣ c) :
    ∃ u : ℕ, (1+p^d*c)^p = 1+p^(d+1)*u ∧ ¬p ∣ u := by
  let B := ∑ i ∈ Finset.range p, i
  have hb : p ∣ B * p^(d-1) := by
    by_cases h : p = 2
    · exact dvd_mul_of_dvd_right (dvd_pow_self _ (by have := hd2 h; omega)) _
    have hsum (m : ℕ) : 2 * (∑ i ∈ Finset.range m, i) + m = m*m := by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ]; nlinarith
    have h1 : p ∣ 2*B + p := by rw [show 2*B+p = p*p from hsum p]; exact dvd_mul_right _ _
    have h2 : p ∣ 2*B := s_rem h1 (dvd_refl p)
    have h3 : ¬p ∣ 2 := by simpa [Nat.prime_dvd_prime_iff_eq hp Nat.prime_two] using h
    exact dvd_mul_of_dvd_left ((hp.dvd_mul.mp h2).resolve_left h3) _
  obtain ⟨t,ht⟩ := s_bin (p^d*c) p
  let w := B*p^(d-1)*c^2+t*p^(2*d-1)*c^3
  have hw : p ∣ w := dvd_add (dvd_mul_of_dvd_left hb _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega : 2*d-1 ≠ 0)) _) _)
  refine ⟨c+w,?_,fun h => hc (s_rem h hw)⟩
  rw [ht]
  have h2 : p^d = p*p^(d-1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
  have h3 : p^(2*d-1) = p*(p^(d-1))^2 := by
    rw [← pow_mul, ← pow_succ', show (d-1)*2+1=2*d-1 by omega]
  unfold w B
  rw [pow_succ p d,h3,h2]
  ring

private theorem s_iter (p d : ℕ) (hp : p.Prime) (hd : 0 < d) (hd2 : p = 2 → 2 ≤ d)
    (k v : ℕ) (hk : ¬p ∣ k) :
    ∃ c : ℕ, (1+p^d)^(k*p^v) = 1+p^(d+v)*c ∧ ¬p ∣ c := by
  induction v with
  | zero =>
    obtain ⟨t,ht⟩ := s_bin (p^d) k
    let b := (∑ i ∈ Finset.range k, i)*p^d+t*(p^d)^2
    have hb : p ∣ b := dvd_add (dvd_mul_of_dvd_right (dvd_pow_self p hd.ne') _)
      (dvd_mul_of_dvd_right (by rw [sq]; exact dvd_mul_of_dvd_left (dvd_pow_self p hd.ne') _) _)
    refine ⟨k+b,?_,fun h => hk (s_rem h hb)⟩
    rw [pow_zero, mul_one, ht]
    unfold b
    ring
  | succ v ih =>
    obtain ⟨c,he,hc⟩ := ih
    rw [pow_succ p v, ← mul_assoc, pow_mul _ (k*p^v), he, ← add_assoc d v]
    exact s_raise p (d+v) hp (by omega) (fun h => (hd2 h).trans (by omega)) c hc

private theorem su_vanish (n p h a : ℕ) (hp : p.Prime) (hn : 0 < n)
    (hh : sH n p < h) (ha : ¬p ∣ a) : sU n p h a = 0 := by
  cases h with
  | zero => omega
  | succ j =>
    let v := n.factorization p
    let d := j-v
    unfold sH at hh
    have hd : 0 < d := by unfold d v; omega
    have hd2 : p = 2 → 2 ≤ d := by intro he; rw [if_pos he] at hh; unfold d v; omega
    obtain ⟨k,hk⟩ : p^v ∣ n := Nat.ordProj_dvd n p
    have hn' : ¬p ∣ k := by
      intro h
      have hdv : p^(v+1) ∣ n := by
        rw [pow_succ,hk]
        exact mul_dvd_mul (dvd_refl _) h
      have := (hp.pow_dvd_iff_le_factorization hn.ne').mp hdv
      unfold v at this
      omega
    obtain ⟨c,hc,hc'⟩ := s_iter p d hp hd hd2 k v hn'
    rw [mul_comm k, ← hk, show d+v=j by unfold d; omega] at hc
    apply su_cancel n p j a (1+p^d) c hp (by omega) ha _ hc' hc
    intro h
    exact hp.not_dvd_one (s_rem h (dvd_pow_self p hd.ne'))


private noncomputable def sC (n r p : ℕ) : ℝ :=
  if arity n < p then 1 else 2^r * ((p:ℝ)^sH n p)^4

private theorem sc_ge (n r p : ℕ) (hp : p.Prime) : 1 ≤ sC n r p := by
  unfold sC
  split
  · rfl
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (one_le_pow₀ (by exact_mod_cast hp.pos)))

private theorem sh_large (n p : ℕ) (_hp : p.Prime) (hn : 13 ≤ n) (h : arity n < p) :
    sH n p = 1 := by
  unfold arity at h
  have hnp : n < p := by
    nlinarith [Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 1 ≤ 3)]
  have hd : ¬p ∣ n := fun h => hnp.not_ge (Nat.le_of_dvd (by omega) h)
  simp [sH, Nat.factorization_eq_zero_of_not_dvd hd, show p ≠ 2 by omega]

private theorem sb_base (n Z r p h a : ℕ) (hp : p.Prime) (hn : 13 ≤ n)
    (hr : 4*n ≤ r) (ha : ¬p ∣ a) (hh : 0 < h) (hh' : h ≤ sH n p) :
    ‖complete n Z (p^h) a‖ ^ r * ((p:ℝ)^h)^4 ≤ sC n r p := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
  unfold sC
  split
  next hb =>
    have he : h = 1 := by rw [sh_large _ _ hp hn hb] at hh'; omega
    subst h
    rw [pow_one (p:ℝ)]
    have h8 := sb_first n Z p a hp hn ha hb
    have h1 : ‖complete n Z (p^1) a‖ ≤ 1 := by
      by_contra! h
      have hx := one_lt_pow₀ h (by decide : (8:ℕ) ≠ 0)
      nlinarith
    have h32 := pow_le_pow_left₀ (by positivity) h8 4
    rw [mul_pow, ← pow_mul, one_pow] at h32
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) h1
      (by omega : 8*4 ≤ r)) (by positivity)).trans h32
  next =>
    have ht : ‖complete n Z (p^h) a‖ ≤ 2 := by
      apply (sb_norm n Z p h a hp hh).trans
      exact max_le (by linarith [su_triv n p h a hp.pos]) (by linarith [st_triv n p h a hp.pos])
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht _)
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hp1 hh') _)
      (by positivity) (by positivity)

private theorem sb_decay (n Z r p h a : ℕ) (hp : p.Prime) (hn : 13 ≤ n)
    (hr : 4*n ≤ r) (ha : ¬p ∣ a) :
    ‖complete n Z (p^h) a‖ ^ r * ((p:ℝ)^h)^4 ≤ sC n r p := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    cases h with
    | zero =>
      simpa [sb_eq,sb_one _ (sp_all _)] using sc_ge n r p hp
    | succ j =>
      by_cases hh : j+1 ≤ sH n p
      · exact sb_base n Z r p _ a hp hn hr ha (by omega) hh
      have he := su_vanish n p (j+1) a hp (by omega) (by omega) ha
      rw [sb_eq, sb_local n Z p (j+1) a hp (by omega)]
      split
      next hi =>
        have hx := sc_ge n r p hp
        rw [he, mul_zero, norm_zero, zero_pow (by omega : r ≠ 0), zero_mul]
        linarith
      next hi =>
        let k := j+1-n
        have ht : sT n p k a = complete n Z (p^k) a := by
          rw [sb_eq]
          by_cases hk : k = 0
          · rw [hk, st_zero, pow_zero, sb_one _ (sp_all _)]
          · rw [sb_local _ _ _ _ _ hp (by omega), if_neg hi]
        have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
        have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
        rw [st_rec _ _ _ _ hp.pos (by omega), he, zero_add, ht, norm_div,
          Complex.norm_natCast, div_pow]
        apply le_trans _ (ih k (by unfold k; omega))
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← pow_mul, ← pow_mul, ← pow_add]
        exact pow_le_pow_right₀ hp1 (by unfold k; omega)

private theorem sal_prime (n Z r p h : ℕ) (hp : p.Prime) (hn : 13 ≤ n)
    (hr : 4*n ≤ r) :
    absLevel n Z r (p^h) * ((p:ℝ)^h)^3 ≤ sC n r p := by
  cases h with
  | zero =>
    have he : reduced 1 = {0} := by decide
    simpa [absLevel, he, sb_eq, sb_one _ (sp_all _)] using sc_ge n r p hp
  | succ j =>
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
    apply le_of_mul_le_mul_right _ (pow_pos hp0 (j+1))
    rw [mul_assoc, ← pow_succ]
    unfold absLevel
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ _a ∈ reduced (p^(j+1)), sC n r p := by
        apply Finset.sum_le_sum
        intro a h
        exact sb_decay n Z r p (j+1) a hp hn hr
          (hp.coprime_iff_not_dvd.mp (((Finset.mem_filter.mp h).2.symm).of_dvd_left
            (dvd_pow_self _ (by omega : j+1 ≠ 0))))
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm (sC n r p)]
        apply mul_le_mul_of_nonneg_right _ ((show (0:ℝ) ≤ 1 by norm_num).trans (sc_ge n r p hp))
        exact_mod_cast (show (reduced (p^(j+1))).card ≤ p^(j+1) by
          simpa only [reduced, Finset.card_range] using Finset.card_le_card
            (Finset.filter_subset (fun a => Nat.Coprime a (p^(j+1)))
            (Finset.range (p^(j+1)))))


private theorem s_factor {R : Type} [CommMonoid R] (f : ℕ → R) (h1 : f 1 = 1)
    (hm : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → f (a*b) = f a * f b)
    (q : ℕ) (hq : 0 < q) :
    f q = ∏ p ∈ q.primeFactors, f (p ^ q.factorization p) := by
  let g := fun p => p ^ q.factorization p
  have ht (s : Finset ℕ) (hs : s ⊆ q.primeFactors) :
      f (∏ p ∈ s, g p) = ∏ p ∈ s, f (g p) := by
    induction s using Finset.induction_on with
    | empty => simp [h1]
    | @insert p s h ih =>
      have hp := (Nat.mem_primeFactors.mp (hs (Finset.mem_insert_self _ _))).1
      have hs' : s ⊆ q.primeFactors := fun x hx => hs (Finset.mem_insert_of_mem hx)
      have hp' (x) (hx : x ∈ s) := (Nat.mem_primeFactors.mp (hs' hx)).1
      have hh : Nat.Coprime (g p) (∏ x ∈ s, g x) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro x hx
        exact (((Nat.coprime_primes hp (hp' x hx)).mpr
          (fun e => h (e.symm ▸ hx))).pow_left _).pow_right _
      rw [Finset.prod_insert h, Finset.prod_insert h, hm _ _ (pow_pos hp.pos _)
        (Finset.prod_pos fun x hx => pow_pos (hp' x hx).pos _) hh, ih hs']
  have he := ht q.primeFactors (Finset.Subset.refl _)
  have hf : (∏ p ∈ q.primeFactors, g p) = q := by
    rw [← Finset.prod_attach]
    exact (Nat.prod_primeFactors_coe_pow_factorization hq.ne').symm
  rw [hf] at he
  exact he

set_option maxHeartbeats 800000 in
private theorem s_global (n Z r : ℕ) (hn : 13 ≤ n) (hr : 4*n ≤ r) :
    Summable (fun j : ℕ => absLevel n Z r (j+1)) := by
  let C := ∏ p ∈ sievePrimes (arity n), sC n r p
  have h1 : absLevel n Z r 1 = 1 := by
    simp [absLevel, show reduced 1 = {0} by decide, sb_eq, sb_one _ (sp_all _)]
  let f := fun q : ℕ => absLevel n Z r q * (q:ℝ)^3
  have hm (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
      f (a*b) = f a * f b := by
    unfold f
    rw [sal_mul _ _ _ ha hb hc, Nat.cast_mul, mul_pow]
    ring
  have hle (q : ℕ) (hq : 0 < q) : f q ≤ C := by
    rw [s_factor f (by simp [f,h1]) hm q hq]
    calc
      _ ≤ ∏ p ∈ q.primeFactors, sC n r p := by
        apply Finset.prod_le_prod
        · intro p h
          unfold f absLevel
          positivity
        intro p h
        unfold f
        rw [Nat.cast_pow]
        exact sal_prime n Z r p _ (Nat.mem_primeFactors.mp h).1 hn hr
      _ = ∏ p ∈ q.primeFactors.filter (· ≤ arity n), sC n r p := by
        symm
        apply Finset.prod_subset (Finset.filter_subset _ _)
        intro p h hh
        exact if_pos (show arity n < p from lt_of_not_ge
          (fun he => hh (Finset.mem_filter.mpr ⟨h,he⟩)))
      _ ≤ C := by
        have hsub : q.primeFactors.filter (· ≤ arity n) ⊆ sievePrimes (arity n) := by
          intro p h
          obtain ⟨hp,hl⟩ := Finset.mem_filter.mp h
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            (Nat.mem_primeFactors.mp hp).1⟩
        unfold C
        rw [← Finset.prod_sdiff hsub]
        apply le_mul_of_one_le_left
        · apply Finset.prod_nonneg
          intro p h
          exact le_trans zero_le_one (sc_ge n r p (sp_all _ p (hsub h)))
        · apply Finset.one_le_prod
          intro p h
          exact sc_ge n r p (sp_all _ p (Finset.mem_sdiff.mp h).1)
  have ht : Summable (fun j : ℕ => 1 / ((j+1:ℕ):ℝ)^3) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3))
  apply Summable.of_nonneg_of_le _ _ (ht.mul_left C)
  · intro j; unfold absLevel; positivity
  intro j
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  exact hle _ (by omega)

private theorem s_divmul (F : ℕ → ℂ)
    (hm : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → F (a*b) = F a * F b)
    (q d : ℕ) (hq : 0 < q) (hd : 0 < d) (hc : Nat.Coprime q d) :
    (∑ a ∈ (q*d).divisors, F a) =
      (∑ a ∈ q.divisors, F a) * (∑ b ∈ d.divisors, F b) := by
  let g := fun x : ℕ × ℕ => x.1*x.2
  rw [show (∑ a ∈ q.divisors, F a) * (∑ b ∈ d.divisors, F b) =
      ∑ x ∈ q.divisors ×ˢ d.divisors, F x.1 * F x.2 by
    rw [Finset.sum_product, Finset.sum_mul]
    simp only [Finset.mul_sum]]
  symm
  apply Finset.sum_bij (fun x _ => g x)
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.mem_divisors.mp ha).1
      (Nat.mem_divisors.mp hb).1, (Nat.mul_pos hq hd).ne'⟩
  · rintro ⟨a,b⟩ h ⟨u,v⟩ h' he
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp h'
    change a*b=u*v at he
    have hv' := hc.of_dvd_right (Nat.mem_divisors.mp hv).1
    have hb' := hc.of_dvd_right (Nat.mem_divisors.mp hb).1
    have heq : a = u := by
      apply Nat.dvd_antisymm
      · exact (hv'.of_dvd_left (Nat.mem_divisors.mp ha).1).dvd_of_dvd_mul_right
          (he ▸ dvd_mul_right a b)
      · exact (hb'.of_dvd_left (Nat.mem_divisors.mp hu).1).dvd_of_dvd_mul_right
          (he.symm ▸ dvd_mul_right u v)
    subst u
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors ha) he)
  · intro x hx
    let a := x.gcd q
    have ha : a ∣ q := Nat.gcd_dvd_right _ _
    have hb : a ∣ x := Nat.gcd_dvd_left _ _
    have hpa : 0 < a := Nat.gcd_pos_of_pos_right _ hq
    have he : x/a ∣ d := by
      have hcop : (x/a).Coprime (q/a) := Nat.coprime_div_gcd_div_gcd hpa
      apply hcop.dvd_of_dvd_mul_left
      apply Nat.dvd_of_mul_dvd_mul_left hpa
      rw [Nat.mul_div_cancel' hb, ← mul_assoc, Nat.mul_div_cancel' ha]
      exact (Nat.mem_divisors.mp hx).1
    exact ⟨(a,x/a), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha,hq.ne'⟩,
      Nat.mem_divisors.mpr ⟨he,hd.ne'⟩⟩, Nat.mul_div_cancel' hb⟩
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
    exact (hm _ _ (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hb)
      ((hc.of_dvd_left (Nat.mem_divisors.mp ha).1).of_dvd_right
        (Nat.mem_divisors.mp hb).1)).symm


private noncomputable def sLocal (n p h : ℕ) (w : ℕ → ℝ) (a : ℕ) : ℂ :=
  sAv (p^h) fun x => (w x:ℂ) * sE (p^h) (a*x^n)

private noncomputable def sTotal (n p L h : ℕ) (w : ℕ → ℝ) : ℂ :=
  ∑ a ∈ Finset.range (p^h), sLocal n p h w a ^ arity n / sE (p^h) (a*L)

private noncomputable def sIndicator (p x : ℕ) : ℝ :=
  if p ∣ x then 0 else 1

private noncomputable def sSieve (Z p x : ℕ) : ℝ :=
  if p ∈ sievePrimes Z then (1 - 1/(p:ℝ))⁻¹ * sIndicator p x else 1

private theorem si_nonneg (p x : ℕ) : 0 ≤ sIndicator p x := by
  unfold sIndicator; split <;> norm_num

private theorem si_le (Z p x : ℕ) (hp : p.Prime) : sIndicator p x ≤ sSieve Z p x := by
  have hp0 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h1 : 1 ≤ (1-1/(p:ℝ))⁻¹ := by
    have h : 0 < 1-1/(p:ℝ) :=
      sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<p)).mpr hp0)
    rw [← one_div, le_div_iff₀ h]
    linarith [show (0:ℝ) ≤ 1/p by positivity]
  unfold sSieve
  split
  · exact le_mul_of_one_le_left (si_nonneg _ _) h1
  · unfold sIndicator; split <;> norm_num

private theorem si_eq (n p h a : ℕ) :
    sLocal n p h (sIndicator p) a = sU n p h a := by
  apply sav_eq
  intro x
  unfold sIndicator
  split <;> simp

private theorem ss_eq (n Z p h a : ℕ) (hp : p.Prime) (hh : 0 < h) :
    sLocal n p h (sSieve Z p) a = sB n (sievePrimes Z) (p^h) a := by
  rw [sb_local _ _ _ _ _ hp hh]
  split
  next h =>
    rw [← si_eq]
    simp only [sLocal, sSieve, if_pos h, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
      mul_assoc, sav_mul]
  next h => simp [sLocal, sSieve,h,sT]

private theorem sb_scale (n : ℕ) (s : Finset ℕ) (q a d : ℕ) (hd : 0 < d) :
    sB n s (q*d) (a*d) = sB n s q a := by
  have hf : sPer (sD s*q) (fun x => sW s x * sE q (a*x^n)) := by
    intro x y h
    exact congrArg₂ (· * ·) (sw_per (h.of_dvd (dvd_mul_right _ _)))
      (se_per _ (((h.of_dvd (dvd_mul_left _ _)).pow _).mul_left _))
  unfold sB
  rw [← mul_assoc, ← sav_more hd hf]
  apply sav_eq
  intro x
  rw [mul_right_comm a, se_scale _ _ _ hd]

private theorem s_decomp (p q : ℕ) (hp : p.Prime) (k : ℕ) (he : q = p^k)
    (f : ℕ → ℂ) :
    (∑ a ∈ Finset.range (q*p), f a) = (∑ a ∈ reduced (q*p), f a) +
      ∑ a ∈ Finset.range q, f (a*p) := by
  have hh : reduced (q*p) = (Finset.range (q*p)).filter (fun a => ¬p ∣ a) := by
    unfold reduced
    apply Finset.filter_congr
    intro a _
    rw [he, ← pow_succ, Nat.coprime_comm, Nat.coprime_pow_left_iff (by omega : 0 < k+1),
      hp.coprime_iff_not_dvd]
  have hm : (Finset.range (q*p)).filter (p ∣ ·) = (Finset.range q).image (· * p) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨ha,b,rfl⟩
      rw [mul_comm p b] at *
      exact ⟨b,lt_of_mul_lt_mul_right ha (Nat.zero_le _),rfl⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_right hb hp.pos,dvd_mul_left _ _⟩
  rw [hh, add_comm, ← Finset.sum_image (show Set.InjOn (· * p) ↑(Finset.range q) from
    fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hp.pos h), ← hm]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

private theorem s_partial (n Z p L h : ℕ) (hp : p.Prime) :
    (∑ a ∈ Finset.range (p^h), sB n (sievePrimes Z) (p^h) a ^ arity n / sE (p^h) (a*L)) =
      ∑ i ∈ Finset.range (h+1), level n Z L (p^i) := by
  induction h with
  | zero => simp [sl_eq, show reduced 1 = {0} by decide]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, sl_eq, pow_succ p k,
      s_decomp p (p^k) hp k rfl, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [sb_scale _ _ _ _ _ hp.pos, mul_right_comm a, se_scale _ _ _ hp.pos]

private theorem si_stable (n p L h : ℕ) (hp : p.Prime) (hn : 0 < n)
    (hh : sH n p ≤ h) :
    sTotal n p L h (sIndicator p) = sTotal n p L (sH n p) (sIndicator p) := by
  induction h, hh using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [← ih]
    have hk0 : 0 < k := by unfold sH at hk; omega
    unfold sTotal
    rw [show Finset.range (p^(k+1)) = Finset.range (p^k*p) by rw [pow_succ],
      s_decomp p (p^k) hp k rfl, Finset.sum_eq_zero (s := reduced (p^k*p)), zero_add]
    · apply Finset.sum_congr rfl
      intro a _
      have he : sLocal n p (k+1) (sIndicator p) (a*p) =
          sLocal n p k (sIndicator p) a := by
        have hf : sPer (p^k) (fun x => (sIndicator p x:ℂ)*sE (p^k) (a*x^n)) := by
          intro x y h
          unfold sIndicator
          have hd : p ∣ x ↔ p ∣ y := h.dvd_iff (dvd_pow_self p hk0.ne')
          by_cases hx : p ∣ x
          · simp only [if_pos hx, if_pos (hd.mp hx), se_per (p^k) ((h.pow n).mul_left a)]
          · simp only [if_neg hx, if_neg (mt hd.mpr hx), se_per (p^k) ((h.pow n).mul_left a)]
        unfold sLocal
        rw [pow_succ, ← sav_more hp.pos hf]
        apply sav_eq
        intro x
        rw [mul_right_comm a, se_scale _ _ _ hp.pos]
      rw [he, pow_succ, mul_right_comm a, se_scale _ _ _ hp.pos]
    · intro a ha
      have ht := (Finset.mem_filter.mp ha).2
      have hna := hp.coprime_iff_not_dvd.mp (ht.symm.of_dvd_left (dvd_mul_left _ _))
      rw [si_eq, su_vanish _ _ _ _ hp hn (by omega) hna,
        zero_pow (show arity n ≠ 0 by unfold arity; positivity), zero_div]


private def sBox (m q : ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset (fun _ => Finset.range q)

private noncomputable def sMass (n p L h : ℕ) (w : ℕ → ℝ) : ℝ :=
  ((p:ℝ)^h) * (∑ x ∈ sBox (arity n) (p^h),
    if Nat.ModEq (p^h) (∑ i, (x i)^n) L then ∏ i, w (x i) else 0) / ((p:ℝ)^h)^arity n

private theorem se_sum {ι : Type} (s : Finset ι) (q a : ℕ) (f : ι → ℕ) :
    (∏ i ∈ s, sE q (a*f i)) = sE q (a*∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [se_zero]
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, mul_add, se_add, ih]

private theorem s_mass_eq (n p L h : ℕ) (hp : p.Prime) (w : ℕ → ℝ) :
    sTotal n p L h w = (sMass n p L h w : ℂ) := by
  let q := p^h
  let m := arity n
  let W := fun x : Fin m → ℕ => ∏ i, (w (x i):ℂ)
  let B := fun x : Fin m → ℕ => ∑ i, (x i)^n
  have hq : 0 < q := pow_pos hp.pos _
  have hd : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hex (a : ℕ) :
      sLocal n p h w a ^ m = (∑ x ∈ sBox m q, W x * sE q (a*B x)) / (q:ℂ)^m := by
    unfold sLocal sAv
    rw [div_pow]
    congr 1
    calc
      _ = ∏ _i : Fin m, ∑ x ∈ Finset.range q, (w x:ℂ) * sE q (a*x^n) := by
        simp [q]
      _ = _ := by
        rw [Finset.prod_univ_sum (fun _ : Fin m => Finset.range q)
          (fun _ x => (w x:ℂ) * sE q (a*x^n))]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.prod_mul_distrib, se_sum Finset.univ q a (fun i => x i ^ n)]
  have ha (x : Fin m → ℕ) :
      (∑ a ∈ Finset.range q, W x * sE q (a*B x) / sE q (a*L)) =
      (q:ℂ) * (if Nat.ModEq q (B x) L then W x else 0) := by
    have ht := sav_orth hq (B x) L
    unfold sAv at ht
    simp only [mul_div_assoc]
    rw [← Finset.mul_sum, (div_eq_iff hd).mp ht]
    split <;> ring
  unfold sMass
  rw [← Nat.cast_pow]
  change (∑ a ∈ Finset.range q, sLocal n p h w a ^ m / sE q (a*L)) =
    (↑((q:ℝ) * (∑ x ∈ sBox m q, if Nat.ModEq q (B x) L then ∏ i, w (x i) else 0) /
      (q:ℝ)^m) : ℂ)
  have hex' (a : ℕ) : sLocal n p h w a ^ m / sE q (a*L) =
      (∑ x ∈ sBox m q, W x * sE q (a*B x) / sE q (a*L)) / (q:ℂ)^m := by
    rw [hex, div_right_comm, Finset.sum_div]
  simp only [hex']
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [ha, ← Finset.mul_sum, W, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_sum, apply_ite Complex.ofReal,
    Complex.ofReal_prod, Complex.ofReal_zero]

private theorem s_monotone (n p L h : ℕ) (hp : p.Prime) (Z : ℕ) :
    sMass n p L h (sIndicator p) ≤ sMass n p L h (sSieve Z p) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro x _
  split
  · exact Finset.prod_le_prod (fun i _ => si_nonneg _ _) (fun i _ => si_le _ _ _ hp)
  · rfl


private theorem s_find (n p : ℕ) (hp : p.Prime) (h : ¬ p-1 ∣ n) :
    ∃ u : ℕ, 0 < u ∧ u < p ∧ ¬Nat.ModEq p (u^n) 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let r := n%(p-1)
  have hr0 : 0 < r := Nat.pos_of_ne_zero (fun he => h (Nat.dvd_of_mod_eq_zero he))
  have hr : r < p-1 := Nat.mod_lt _ (by have := hp.one_lt; omega)
  by_contra! hbad
  have hsub : (Finset.range p).erase 0 ⊆
      (Finset.range p).filter (fun x => Nat.ModEq p (x^r) 1) := by
    intro x hx
    obtain ⟨hne,hx'⟩ := Finset.mem_erase.mp hx
    have hlt := Finset.mem_range.mp hx'
    have hx0 : (x:ZMod p) ≠ 0 := fun he =>
      hlt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hne)
        ((ZMod.natCast_eq_zero_iff x p).mp he))
    have hx1 := ZMod.pow_card_sub_one_eq_one hx0
    have he : (x:ZMod p)^n = (x:ZMod p)^r := by
      calc
        _ = (x:ZMod p)^(r+(p-1)*(n/(p-1))) := by rw [Nat.mod_add_div]
        _ = _ := by rw [pow_add, pow_mul, hx1,one_pow,mul_one]
    refine Finset.mem_filter.mpr ⟨hx', ?_⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_pow, ← he, ← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hbad x (by omega) hlt)
  have hle := (Finset.card_le_card hsub).trans (s_prime_roots r p 1 hp hr0)
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hp.pos), Finset.card_range] at hle
  omega

private theorem s_linear (q b y L : ℕ) (hq : 0 < q) (hc : Nat.Coprime b q) :
    ∃ d < q, Nat.ModEq q (y+d*b) L := by
  let g := fun x => (y+x*b)%q
  have hi : Set.InjOn g ↑(Finset.range q) := by
    intro x hx z hz he
    have he' : Nat.ModEq q (y+x*b) (y+z*b) := he
    exact (s_cancel_r hc
      (s_add_l _ he')).eq_of_lt_of_lt
        (Finset.mem_range.mp hx) (Finset.mem_range.mp hz)
  have hh : (Finset.range q).image g = Finset.range q :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr
      (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hq)))
      (Finset.card_image_of_injOn hi).symm.le
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp
    (show L%q ∈ (Finset.range q).image g by rw [hh]; exact Finset.mem_range.mpr (Nat.mod_lt _ hq))
  exact ⟨x,Finset.mem_range.mp hx,he⟩

private theorem s_solve (n p L : ℕ) (hp : p.Prime) (hn : 13 ≤ n)
    (hsmall : p ≤ arity n) (hl : admissible n L) :
    ∃ x ∈ sBox (arity n) (p^(sH n p)), (∀ i, ¬p ∣ x i) ∧
      Nat.ModEq (p^(sH n p)) (∑ i, (x i)^n) L := by
  let q := p^sH n p
  have hp1 := hp.one_lt
  have hpq : p ≤ q := by
    simpa [q] using Nat.pow_le_pow_right hp.pos (show 1 ≤ sH n p by unfold sH; omega)
  have hq : 0 < q := by omega
  by_cases h : p-1 ∣ n
  · refine ⟨fun _ => 1,?_,fun _ => hp.not_dvd_one,?_⟩
    · exact Fintype.mem_piFinset.mpr fun _ => Finset.mem_range.mpr (lt_of_lt_of_le hp1 hpq)
    · simpa [sH] using (hl p hp h).symm
  have hp2 : p ≠ 2 := by intro he; simp [he] at h
  have hqm : q ≤ arity n := by
    unfold q sH
    rw [if_neg hp2, add_zero, pow_add, pow_one]
    by_cases hd : p ∣ n
    · have hle := Nat.le_of_dvd (by omega : 0<n) hd
      have ht := Nat.le_of_dvd (by omega : 0<n) (show p^n.factorization p ∣ n from
        Nat.ordProj_dvd n p)
      apply le_trans (Nat.mul_le_mul hle ht)
      unfold arity
      nlinarith [Nat.pow_le_pow_right (by omega : 0<n) (by decide : 2 ≤ 3)]
    · simpa [Nat.factorization_eq_zero_of_not_dvd hd] using hsmall
  obtain ⟨u,hu,hu',hne⟩ := s_find n p hp h
  have hu1 : 1 ≤ u^n := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hu.ne')
  have hb : ¬p ∣ u^n - 1 := by
    intro he
    exact hne ((Nat.modEq_iff_dvd' hu1).mpr he).symm
  have hcop : Nat.Coprime (u^n-1) q := (hp.coprime_iff_not_dvd.mpr hb).symm.pow_right _
  obtain ⟨d,hd,he⟩ := s_linear q (u^n-1) (arity n) L hq hcop
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (arity n)))) (n := d) (by simp; omega)
  let x := fun i => if i ∈ s then u else 1
  refine ⟨x, Fintype.mem_piFinset.mpr (fun i => Finset.mem_range.mpr ?_), ?_, ?_⟩
  · change x i < q
    unfold x
    split <;> omega
  · intro i
    unfold x
    split
    · exact fun h => hu'.not_ge (Nat.le_of_dvd hu h)
    · exact hp.not_dvd_one
  · have hxi (i) : x i ^ n = 1 + if i ∈ s then u^n-1 else 0 := by
      unfold x
      by_cases hi : i ∈ s
      · simp only [if_pos hi]
        omega
      · simp only [if_neg hi, one_pow, add_zero]
    change Nat.ModEq q _ L
    simp only [hxi, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, ← Finset.sum_filter]
    simpa [hs] using he


private noncomputable def sLow (n p : ℕ) : ℝ :=
  ((p:ℝ)^sH n p) / ((p:ℝ)^sH n p)^arity n

private theorem s_local_low (n p L h Z : ℕ) (hp : p.Prime) (hn : 13 ≤ n)
    (hsmall : p ≤ arity n) (hl : admissible n L) (hh : sH n p ≤ h) :
    sLow n p ≤ sMass n p L h (sSieve Z p) := by
  have ht := si_stable n p L h hp (by omega) hh
  rw [s_mass_eq _ _ _ _ hp, s_mass_eq _ _ _ _ hp, Complex.ofReal_inj] at ht
  apply le_trans _ (s_monotone n p L h hp Z)
  rw [ht]
  obtain ⟨x,hx,hunit,hsum⟩ := s_solve n p L hp hn hsmall hl
  unfold sMass sLow
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_mul_of_one_le_right (by positivity)
  apply le_trans _ (Finset.single_le_sum _ hx)
  · simp [hsum,sIndicator,hunit]
  · intro y _
    split
    · exact Finset.prod_nonneg fun i _ => si_nonneg _ _
    · exact le_rfl

private theorem s_large_low (n p L h Z : ℕ) (hp : p.Prime) (hn : 13 ≤ n)
    (hbig : arity n < p) (hh : 0 < h) :
    1 - 1/(p:ℝ)^2 ≤ sMass n p L h (sSieve Z p) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr : 4*n ≤ arity n := by
    unfold arity
    nlinarith [Nat.pow_le_pow_right (by omega : 0<n) (by decide : 2 ≤ 3)]
  let F := fun i => level n Z L (p^i)
  have hv (i : ℕ) : ‖F (i+1)‖ ≤ 1/(p:ℝ)^(i+2) - 1/(p:ℝ)^(i+3) := by
    have ht := sal_prime n Z (arity n) p (i+1) hp hn hr
    rw [sC, if_pos hbig, ← pow_mul] at ht
    have he : absLevel n Z (arity n) (p^(i+1)) ≤ 1/(p:ℝ)^((i+1)*3) :=
      (le_div_iff₀ (by positivity)).mpr ht
    apply le_trans ((sl_bound _ _ _ _).trans he)
    have hge : 1 ≤ (p:ℝ) := by linarith
    apply le_trans (one_div_le_one_div_of_le (by positivity : 0 < (p:ℝ)^(i+3))
      (pow_le_pow_right₀ hge (by omega : i+3 ≤ (i+1)*3)))
    rw [pow_succ _ (i+2)]
    field_simp
    linarith
  have hb : ‖(∑ i ∈ Finset.range h, F (i+1))‖ ≤ 1/(p:ℝ)^2 := by
    apply le_trans (norm_sum_le _ _)
    apply le_trans (Finset.sum_le_sum fun i _ => hv i)
    have ht := Finset.sum_range_sub' (fun i => 1/(p:ℝ)^(i+2)) h
    change (∑ i ∈ Finset.range h, (1/(p:ℝ)^(i+2) - 1/(p:ℝ)^(i+1+2))) ≤ _
    rw [ht]
    exact sub_le_self _ (by positivity)
  have he : (sMass n p L h (sSieve Z p):ℂ) = ∑ i ∈ Finset.range (h+1), F i := by
    rw [← s_mass_eq _ _ _ _ hp]
    simp only [sTotal, ss_eq _ _ _ _ _ hp hh]
    exact s_partial _ _ _ _ _ hp
  have hzero : F 0 = 1 := by
    simp [F, sl_eq, show reduced 1 = {0} by decide, sb_one _ (sp_all _),se_dvd (one_dvd _)]
  rw [Finset.sum_range_succ', hzero] at he
  have he' := congrArg Complex.re he
  simp only [Complex.ofReal_re, Complex.add_re, Complex.one_re] at he'
  have ha := Complex.abs_re_le_norm (∑ i ∈ Finset.range h, F (i+1))
  linarith [(abs_le.mp (ha.trans hb)).1]

private theorem s_tail (s : Finset ℕ) (hs : ∀ p ∈ s, 3 ≤ p) :
    1/2 ≤ ∏ p ∈ s, (1-1/(p:ℝ)^2) := by
  have htel (k : ℕ) (hk : 2 ≤ k) :
      (∏ p ∈ Finset.Ioc 2 k, (1-1/(p:ℝ)^2)) =
        2/3 * (1 + 1/(k:ℝ)) := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have he : Finset.Ioc 2 (k+1) = insert (k+1) (Finset.Ioc 2 k) := by
        ext i; simp only [Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [he,Finset.prod_insert (by simp),ih,Nat.cast_succ]
      have h0 : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
      field_simp
      ring
  let k := s.sup id + 2
  have hk : 2 ≤ k := by unfold k; omega
  have hsub : s ⊆ Finset.Ioc 2 k := by
    intro p hp
    have ht : p ≤ s.sup id := Finset.le_sup (f := id) hp
    exact Finset.mem_Ioc.mpr ⟨hs _ hp,ht.trans (by unfold k; omega)⟩
  have hpos (p : ℕ) (h : 3 ≤ p) : 0 ≤ 1-1/(p:ℝ)^2 := by
    have ht : (3:ℝ) ≤ p := by exact_mod_cast h
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith
  apply le_trans (b := ∏ p ∈ Finset.Ioc 2 k, (1-1/(p:ℝ)^2))
  · rw [htel k hk]
    linarith [show (0:ℝ) ≤ 1/k by positivity]
  rw [← Finset.prod_sdiff hsub]
  apply mul_le_of_le_one_left (Finset.prod_nonneg fun p hp => hpos p (hs p hp))
  exact Finset.prod_le_one (fun p hp => hpos p (Finset.mem_Ioc.mp
    (Finset.mem_sdiff.mp hp).1).1) (fun _ _ => sub_le_self _ (by positivity))


private noncomputable def sConst (n : ℕ) : ℝ :=
  (∏ p ∈ sievePrimes (arity n), sLow n p) * (1/2)

private def sMod (n : ℕ) : ℕ := ∏ p ∈ sievePrimes (arity n), p^sH n p

private theorem sLow_pos (n p : ℕ) (hp : p.Prime) : 0 < sLow n p := by
  have := hp.pos
  unfold sLow
  positivity

private theorem s_dsum (n Z L D : ℕ) (hD : 0 < D) :
    (∑ a ∈ D.divisors, level n Z L a).re =
      ∏ p ∈ D.primeFactors, sMass n p L (D.factorization p) (sSieve Z p) := by
  let f := fun d : ℕ => ∑ a ∈ d.divisors, level n Z L a
  have h1 : f 1 = 1 := by
    simp [f,sl_eq,show reduced 1 = {0} by decide,sb_one _ (sp_all _),se_dvd (one_dvd _)]
  have hm := s_divmul (level n Z L) (fun a b ha hb hc => sl_mul n Z L ha hb hc)
  have he := s_factor f h1 hm D hD
  have he' : f D = ↑(∏ p ∈ D.primeFactors,
      sMass n p L (D.factorization p) (sSieve Z p)) := by
    rw [he,Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro p h
    obtain ⟨hp,hpD,_⟩ := Nat.mem_primeFactors.mp h
    have hh : 0 < D.factorization p := (hp.pow_dvd_iff_le_factorization hD.ne').mp
      (by simpa using hpD : p^1 ∣ D)
    rw [← s_mass_eq _ _ _ _ hp]
    simp only [sTotal, ss_eq _ _ _ _ _ hp hh, s_partial _ _ _ _ _ hp]
    unfold f
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    rfl
  simpa only [Complex.ofReal_re] using congrArg Complex.re he'

private theorem s_finite (n Z L D : ℕ) (hn : 13 ≤ n) (hl : admissible n L)
    (hD : 0 < D) (hdiv : sMod n ∣ D) :
    sConst n ≤ (∑ a ∈ D.divisors, level n Z L a).re := by
  let s := sievePrimes (arity n)
  have hd (p) (h : p ∈ s) : p^sH n p ∣ D :=
    dvd_trans (Finset.dvd_prod_of_mem (fun p => p^sH n p) h) hdiv
  have hs : s ⊆ D.primeFactors := by
    intro p h
    exact Nat.mem_primeFactors.mpr ⟨sp_all _ p h,
      dvd_trans (dvd_pow_self _ (show sH n p ≠ 0 by unfold sH; omega)) (hd p h), hD.ne'⟩
  let t := D.primeFactors \ s
  have ht (p) (h : p ∈ t) : p.Prime ∧ arity n < p ∧ 0 < D.factorization p := by
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp h
    obtain ⟨hp,hpD,_⟩ := Nat.mem_primeFactors.mp h1
    exact ⟨hp,lt_of_not_ge (fun he => h2 (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),hp⟩)), (hp.pow_dvd_iff_le_factorization hD.ne').mp
        (by simpa using hpD : p^1 ∣ D)⟩
  have ht3 (p) (h : p ∈ t) : 3 ≤ p := by
    have := (ht p h).2.1
    unfold arity at this
    nlinarith [Nat.pow_le_pow_left hn 3]
  have hsmall : (∏ p ∈ s, sLow n p) ≤
      ∏ p ∈ s, sMass n p L (D.factorization p) (sSieve Z p) := by
    apply Finset.prod_le_prod (fun p h => (sLow_pos n p (sp_all _ p h)).le)
    intro p h
    have hp := sp_all _ p h
    have hx := Finset.mem_range.mp (Finset.mem_filter.mp h).1
    exact s_local_low n p L _ Z hp hn (by omega) hl
      ((hp.pow_dvd_iff_le_factorization hD.ne').mp (hd p h))
  have hlarge : 1/2 ≤ ∏ p ∈ t, sMass n p L (D.factorization p) (sSieve Z p) := by
    apply (s_tail t ht3).trans
    apply Finset.prod_le_prod
    · intro p h
      have h3 : (3:ℝ) ≤ p := by exact_mod_cast ht3 p h
      rw [sub_nonneg, div_le_one (by positivity)]
      nlinarith
    intro p h
    obtain ⟨hp,hbig,hpos⟩ := ht p h
    exact s_large_low n p L _ Z hp hn hbig hpos
  rw [s_dsum _ _ _ _ hD, ← Finset.prod_sdiff hs, mul_comm]
  exact mul_le_mul hsmall hlarge (by norm_num) ((Finset.prod_nonneg
    (fun p h => (sLow_pos n p (sp_all _ p h)).le)).trans hsmall)

private theorem s_limit (n Z L : ℕ) (hn : 13 ≤ n) (hl : admissible n L)
    (hs : Summable (fun j : ℕ => absLevel n Z (arity n) (j+1))) :
    sConst n ≤ (∑' j : ℕ, level n Z L (j+1)).re := by
  let F := level n Z L
  have hzero : F 0 = 0 := by simp [F,level,reduced]
  have hsum : Summable F := (summable_nat_add_iff 1).mp
    (Summable.of_norm_bounded hs fun j => sl_bound n Z L (j+1))
  have hshift : (∑' j : ℕ, level n Z L (j+1)) = ∑' j, F j := by
    simpa [hzero] using (hsum.tsum_eq_zero_add).symm
  rw [hshift]
  let D := fun k => sMod n * Nat.factorial k
  have hpos (k : ℕ) : 0 < D k := Nat.mul_pos (Finset.prod_pos
    (fun p h => pow_pos (sp_all _ p h).pos _)) (Nat.factorial_pos _)
  let A := fun k => insert 0 (D k).divisors
  have ht : Filter.Tendsto A Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.2
    intro s
    filter_upwards [Filter.eventually_ge_atTop (s.sup id)] with k hk
    intro x hx
    by_cases hz : x = 0
    · exact Finset.mem_insert.mpr (Or.inl hz)
    have hle : x ≤ k := (Finset.le_sup (f := id) hx).trans hk
    exact Finset.mem_insert.mpr (Or.inr (Nat.mem_divisors.mpr
      ⟨dvd_mul_of_dvd_right (Nat.dvd_factorial (Nat.pos_of_ne_zero hz) hle) _, (hpos k).ne'⟩))
  have ht' : Filter.Tendsto (fun k => ∑ x ∈ A k, F x) Filter.atTop
      (nhds (∑' j, F j)) := hsum.hasSum.comp ht
  apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp ht')
  filter_upwards with k
  change sConst n ≤ (∑ x ∈ insert 0 (D k).divisors, F x).re
  rw [Finset.sum_insert (by simp), hzero,zero_add]
  exact s_finite n Z L (D k) hn hl (hpos k) (dvd_mul_right _ _)

theorem part_series (n : ℕ) (hn : 13 ≤ n) : SeriesBounds n := by
  have hr : 4*n ≤ arity n - 2 := by
    unfold arity
    have := Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 2 ≤ 3)
    nlinarith [Nat.sub_add_cancel (show 2 ≤ 3*n^3 by nlinarith)]
  have hpos : 0 < sConst n := mul_pos (Finset.prod_pos (fun p hp =>
    sLow_pos _ _ (sp_all _ p hp))) (by norm_num)
  refine ⟨sConst n, hpos, ?_⟩
  intro Z
  have hs := s_global n Z (arity n) hn (by omega)
  exact ⟨hs, s_global n Z (arity n - 2) hn hr, fun L hl => s_limit n Z L hn hl hs⟩


open MeasureTheory Set Filter Topology in
private theorem ct_ch_cont : Continuous charOne := by
  unfold charOne
  fun_prop

section CountWork
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate

private theorem ct_norm (x : ℝ) : ‖charOne x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem ct_zero : charOne 0 = 1 := by simp [charOne]

private theorem ct_add (x y : ℝ) : charOne (x + y) = charOne x * charOne y := by
  simp only [charOne, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem ct_int (k : ℤ) : charOne (k : ℝ) = 1 := by
  unfold charOne
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I k using 1
  congr 1
  ring

private theorem ct_sub (x y : ℝ) : charOne (x - y) = charOne x * conj (charOne y) := by
  have hn : charOne y ≠ 0 := norm_ne_zero_iff.mp (by rw [ct_norm]; norm_num)
  apply mul_right_cancel₀ hn
  rw [← ct_add, sub_add_cancel, mul_assoc, mul_comm (conj _), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ct_norm]
  simp

private theorem ct_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    charOne (∑ i ∈ s, f i) = ∏ i ∈ s, charOne (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ct_zero]
  | @insert i s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, ct_add, ih]

private theorem ct_orth (k : ℤ) :
    (∫ a in Icc (0 : ℝ) 1, charOne (a * k)) = if k = 0 then 1 else 0 := by
  by_cases h : k = 0
  · simp [h, ct_zero, Real.volume_real_Icc]
  rw [if_neg h]
  let c : ℂ := (2 * (Real.pi : ℂ) * k) * Complex.I
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (by exact_mod_cast h)) Complex.I_ne_zero
  have he (a : ℝ) : charOne (a * k) = Complex.exp (a * c) := by
    unfold charOne c
    push_cast
    congr 1
    ring
  have hd (a : ℝ) : HasDerivAt (fun t : ℝ => charOne (t * k)) (charOne (a * k) * c) a := by
    simp_rw [he]
    have hder : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 a := by
      rw [← Complex.ofReal_one]
      exact (hasDerivAt_id' a).ofReal_comp
    simpa using (hder.mul_const c).cexp
  apply mul_right_cancel₀ hc
  rw [zero_mul, ← integral_mul_const, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((ct_ch_cont.comp (continuous_id.mul continuous_const) |>.mul continuous_const).intervalIntegrable _ _)]
  simp [ct_int, ct_zero]

-- Finite orthogonality on the positive bases encoded by Fin X
private noncomputable def ct_F (n X : ℕ) (w : Fin X → ℂ) (a : ℝ) : ℂ :=
  ∑ x : Fin X, w x * charOne (a * (((x.val + 1) ^ n : ℕ) : ℝ))

private def ct_S {r X : ℕ} (n : ℕ) (x : Fin r → Fin X) : ℕ :=
  ∑ i, ((x i).val + 1) ^ n

private theorem ct_cont (n X : ℕ) (w : Fin X → ℂ) : Continuous (ct_F n X w) := by
  unfold ct_F
  have := ct_ch_cont
  fun_prop

private theorem ct_expand {r X : ℕ} (n : ℕ) (w : Fin r → Fin X → ℂ) (a : ℝ) :
    (∏ i, ct_F n X (w i) a) = ∑ x : Fin r → Fin X,
      (∏ i, w i (x i)) * charOne (a * ct_S n x) := by
  unfold ct_F
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib, ct_S, Nat.cast_sum, Finset.mul_sum, ct_sum]

private theorem ct_coeff {r X : ℕ} (n L : ℕ) (w : Fin r → Fin X → ℂ) :
    (∫ a in Icc (0 : ℝ) 1, (∏ i, ct_F n X (w i) a) * charOne (-a * L)) =
      ∑ x : Fin r → Fin X, if ct_S n x = L then ∏ i, w i (x i) else 0 := by
  have h (a : ℝ) :
      (∏ i, ct_F n X (w i) a) * charOne (-a * L) =
        ∑ x : Fin r → Fin X, (∏ i, w i (x i)) * charOne (a * (((ct_S n x : ℤ) - L : ℤ) : ℝ)) := by
    rw [ct_expand, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_assoc, ← ct_add]
    push_cast
    congr 2
    ring
  simp_rw [h]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro x _
    rw [integral_const_mul, ct_orth]
    by_cases he : ct_S n x = L
    · simp [he]
    · simp [he, sub_eq_zero]
  · intro i _
    have := ct_ch_cont
    exact Continuous.integrableOn_Icc (by fun_prop)

private theorem ct_range (X : ℕ) (f : ℕ → ℂ) :
    (∑ x : Fin X, f (x.val + 1)) = ∑ x ∈ Finset.Icc 1 X, f x := by
  apply Finset.sum_bij (fun (x : Fin X) _ => x.val + 1)
  · intro x _
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, x.isLt⟩
  · intro x _ y _ h
    exact Fin.ext (Nat.succ.inj h)
  · intro y hy
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hy
    exact ⟨⟨y - 1, by omega⟩, Finset.mem_univ _, by simp [Nat.sub_add_cancel h₁]⟩
  · intro x _
    rfl

private theorem ct_triv (n X : ℕ) (a : ℝ) :
    ct_F n X (fun _ => 1) a = twistSum n X a 0 := by
  unfold ct_F twistSum
  rw [← ct_range]
  simp

private theorem ct_indicate {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ x, if p x then (1 : ℂ) else 0) = ((Finset.univ.filter p).card : ℂ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem ct_boolprod {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    (∏ i, if p i then (1 : ℂ) else 0) = if ∀ i, p i then 1 else 0 := by
  classical
  by_cases h : ∀ i, p i
  · simp [h]
  rw [if_neg h]
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

-- Two prescribed coordinates, including infeasible values
set_option maxHeartbeats 900000 in
private theorem ct_pinned (n X L : ℕ) (i j : Fin (arity n)) (u v : ℕ) :
    ((fixedPair n X L i j u v).card : ℝ) ≤
      ∫ a in Icc (0 : ℝ) 1, ‖twistSum n X a 0‖ ^ (arity n - 2) := by
  classical
  by_cases hij : i = j
  · have h0 : fixedPair n X L i j u v = ∅ := by simp [fixedPair, hij]
    rw [h0, Finset.card_empty, Nat.cast_zero]
    exact integral_nonneg fun _ => by positivity
  let P (k : Fin (arity n)) (x : Fin X) :=
    (k = i → x.val + 1 = u) ∧ (k = j → x.val + 1 = v)
  let w (k : Fin (arity n)) (x : Fin X) := if P k x then (1 : ℂ) else 0
  let f (a : ℝ) := (∏ k, ct_F n X (w k) a) * charOne (-a * L)
  have hf : Continuous f := by
    unfold f
    have := ct_ch_cont
    apply Continuous.mul
    · unfold ct_F
      fun_prop
    · fun_prop
  have heq : (∫ a in Icc (0 : ℝ) 1, f a) = ((fixedPair n X L i j u v).card : ℂ) := by
    unfold f fixedPair
    rw [ct_coeff, ← ct_indicate]
    apply Finset.sum_congr rfl
    intro x _
    have he : (∀ k, P k (x k)) ↔ (x i).val + 1 = u ∧ (x j).val + 1 = v := by
      refine ⟨fun h => ⟨(h i).1 rfl, (h j).2 rfl⟩, ?_⟩
      rintro ⟨h1,h2⟩ k
      exact ⟨fun e => e.symm ▸ h1, fun e => e.symm ▸ h2⟩
    unfold w
    rw [ct_boolprod (fun k => P k (x k))]
    by_cases h : ct_S n x = L <;> unfold ct_S at h ⊢ <;> simp [h, hij, he]
  have hsingle (k : Fin (arity n)) (a : ℝ) (hk : k = i ∨ k = j) :
      ‖ct_F n X (w k) a‖ ≤ 1 := by
    by_cases h : ∃ x, P k x
    · obtain ⟨x,hx⟩ := h
      unfold ct_F
      rw [Finset.sum_eq_single x]
      · simp [w, hx, ct_norm]
      · intro y _ hy
        have hpy : ¬ P k y := by
          intro h
          apply hy
          apply Fin.ext
          rcases hk with h' | h'
          · exact Nat.succ.inj ((h.1 h').trans (hx.1 h').symm)
          · exact Nat.succ.inj ((h.2 h').trans (hx.2 h').symm)
        simp [w, hpy]
      · simp
    · push Not at h
      simp [ct_F, w, h]
  have hbound (a : ℝ) : ‖f a‖ ≤ ‖twistSum n X a 0‖ ^ (arity n - 2) := by
    let s := (Finset.univ : Finset (Fin (arity n))).erase i
    have hj : j ∈ s := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
    have hrest : (∏ k ∈ s.erase j, ‖ct_F n X (w k) a‖) =
        ‖twistSum n X a 0‖ ^ (arity n - 2) := by
      have hc : (s.erase j).card = arity n - 2 := by
        rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
        omega
      rw [← hc, ← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro k hk
      obtain ⟨h1,h2⟩ := Finset.mem_erase.mp hk
      have h3 := (Finset.mem_erase.mp h2).1
      have hw : w k = fun _ => 1 := by funext; simp [w, P, h1, h3]
      rw [hw, ct_triv]
    unfold f
    rw [norm_mul, ct_norm, mul_one, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ hj, hrest]
    calc
      _ ≤ ‖ct_F n X (w j) a‖ * ‖twistSum n X a 0‖ ^ (arity n - 2) :=
        mul_le_of_le_one_left (by positivity) (hsingle i a (.inl rfl))
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (hsingle j a (.inr rfl))
  calc
    _ = ‖∫ a in Icc (0 : ℝ) 1, f a‖ := by rw [heq, Complex.norm_natCast]
    _ ≤ ∫ a in Icc (0 : ℝ) 1, ‖f a‖ := norm_integral_le_integral_norm _
    _ ≤ _ := by
      have ht : Continuous (fun a => twistSum n X a 0) := by
        simp_rw [← ct_triv]
        exact ct_cont _ _ _
      exact integral_mono hf.norm.integrableOn_Icc (ht.norm.pow _).integrableOn_Icc hbound

private noncomputable def ct_W (Z X : ℕ) (x : Fin X) : ℂ := sieveWt Z (x.val + 1)

private theorem ct_weighted (n X L Z : ℕ) :
    (∫ a in Icc (0 : ℝ) 1, ct_F n X (ct_W Z X) a ^ arity n * charOne (-a * L)) =
    ((solutions n (arity n) X L Z).card : ℂ) * ((density Z : ℂ)⁻¹) ^ arity n := by
  let w (_ : Fin (arity n)) := ct_W Z X
  have hp (a : ℝ) : ct_F n X (ct_W Z X) a ^ arity n = ∏ i, ct_F n X (w i) a := by
    simp [w]
  simp_rw [hp]
  unfold solutions
  rw [ct_coeff, ← ct_indicate, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases he : ct_S n x = L <;> unfold ct_S at he ⊢
  · by_cases hall : ∀ i, ((x i).val + 1).Coprime (sieveMod Z)
    · have hw (i : Fin (arity n)) : w i (x i) = (density Z : ℂ)⁻¹ := by
        unfold w ct_W sieveWt
        rw [if_pos (hall i), Complex.ofReal_inv]
      rw [if_pos he, if_pos (And.intro he hall), one_mul]
      simp_rw [hw]
      simp
    · have hz : (∏ i, w i (x i)) = 0 := by
        obtain ⟨i,hi⟩ := not_forall.mp hall
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [w, ct_W, sieveWt, hi])
      simp [he, hall, hz]
  · simp [he]

private theorem ct_pow_expand (n X s : ℕ) (w : Fin X → ℂ) (a : ℝ) :
    ct_F n X w a ^ s = ∑ x : Fin s → Fin X, (∏ i, w (x i)) * charOne (a * ct_S n x) := by
  simpa using ct_expand n (fun _ : Fin s => w) a

-- The even moment counts pairs with equal sums of powers
set_option maxHeartbeats 900000 in
private theorem ct_moment_id (n X s : ℕ) (b : Fin X → ℝ) :
    (∫ a in Icc (0 : ℝ) 1, ‖ct_F n X (fun x => b x) a‖ ^ (2 * s)) =
    ∑ x : Fin s → Fin X, ∑ y : Fin s → Fin X,
      if ct_S n x = ct_S n y then (∏ i, b (x i)) * (∏ i, b (y i)) else 0 := by
  let d (x y : Fin s → Fin X) : ℤ := ct_S n x - (ct_S n y : ℤ)
  let B (x : Fin s → Fin X) := ∏ i, b (x i)
  let f (a : ℝ) (x y : Fin s → Fin X) :=
    (B x : ℂ) * B y * charOne (a * (d x y : ℝ))
  have hf (x y : Fin s → Fin X) : Continuous (fun a => f a x y) := by
    unfold f
    have := ct_ch_cont
    fun_prop
  have he (a : ℝ) : ((‖ct_F n X (fun x => b x) a‖ ^ (2 * s) : ℝ) : ℂ) =
      ∑ x, ∑ y, f a x y := by
    rw [Nat.mul_comm, pow_mul, ← norm_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      ct_pow_expand, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    unfold f B d
    push_cast
    rw [map_mul, map_prod]
    simp only [Complex.conj_ofReal, mul_sub, ct_sub]
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_finsetSum, Complex.ofReal_sum]
  · apply Finset.sum_congr rfl
    intro x _
    rw [integral_finsetSum, Complex.ofReal_sum]
    · apply Finset.sum_congr rfl
      intro y _
      unfold f
      rw [integral_const_mul, ct_orth]
      by_cases h : ct_S n x = ct_S n y <;> simp [d, B, h, sub_eq_zero]
    · exact fun y _ => (hf x y).integrableOn_Icc
  · intro x _
    apply Continuous.integrableOn_Icc
    unfold f
    have := ct_ch_cont
    fun_prop

private theorem ct_moment_le (n X s : ℕ) (b : Fin X → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ x, 0 ≤ b x ∧ b x ≤ D) :
    (∫ a in Icc (0 : ℝ) 1, ‖ct_F n X (fun x => b x) a‖ ^ (2 * s)) ≤
    D ^ (2 * s) * ∫ a in Icc (0 : ℝ) 1, ‖twistSum n X a 0‖ ^ (2 * s) := by
  have hu (a : ℝ) : twistSum n X a 0 = ct_F n X (fun _ => ((1 : ℝ) : ℂ)) a := by
    simp only [Complex.ofReal_one, ct_triv]
  simp_rw [hu]
  rw [ct_moment_id, ct_moment_id, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  by_cases he : ct_S n x = ct_S n y
  · simp only [he, if_true, Finset.prod_const_one, mul_one, two_mul, pow_add]
    have hprod (t : Fin s → Fin X) : (∏ i, b (t i)) ≤ D ^ s := by
      calc
        _ ≤ ∏ _i : Fin s, D := Finset.prod_le_prod (fun i _ => (h _).1) (fun i _ => (h _).2)
        _ = _ := by simp
    exact mul_le_mul (hprod x) (hprod y) (Finset.prod_nonneg fun _ _ => (h _).1) (by positivity)
  · simp [he]

private theorem ct_density (Z : ℕ) : 0 < density Z := by
  apply Finset.prod_pos
  intro p hp
  have h : (1 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < p)).mpr h)

private theorem ct_wt (Z x : ℕ) : 0 ≤ sieveWt Z x ∧ sieveWt Z x ≤ (density Z)⁻¹ := by
  have := ct_density Z
  unfold sieveWt
  split <;> constructor <;> first | exact le_rfl | positivity

private theorem ct_mod_pos (Z : ℕ) : 0 < sieveMod Z :=
  Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.pos

-- Finite Fourier expansion of the fixed periodic weight
private theorem ct_iff (x : ℝ) : charOne x = 1 ↔ ∃ k : ℤ, x = k := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
    refine ⟨k, Complex.ofReal_injective ?_⟩
    have hne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      exact mul_ne_zero (by exact_mod_cast (show (2 : ℝ) * Real.pi ≠ 0 by positivity))
        Complex.I_ne_zero
    apply mul_right_cancel₀ hne
    push_cast at *
    linear_combination hk
  · rintro ⟨k,rfl⟩
    exact ct_int k

private theorem ct_nsmul (k : ℕ) (x : ℝ) : charOne (k * x) = charOne x ^ k := by
  induction k with
  | zero => simp [ct_zero]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ct_add, ih, pow_succ]

private theorem ct_dft (P : ℕ) (hP : 0 < P) (x y : ℕ) :
    (∑ k ∈ Finset.range P, charOne ((k : ℝ) / P * (x - (y : ℝ)))) =
      if Nat.ModEq P x y then (P : ℂ) else 0 := by
  let z := ((x : ℝ) - y) / P
  have hp : (0 : ℝ) < P := by exact_mod_cast hP
  have hh : charOne z = 1 ↔ Nat.ModEq P x y := by
    have hc : Nat.ModEq P x y ↔ Nat.ModEq P y x := ⟨fun h => h.symm, fun h => h.symm⟩
    rw [ct_iff, hc, Nat.modEq_iff_dvd]
    constructor
    · rintro ⟨k,hk⟩
      refine ⟨k, ?_⟩
      rw [mul_comm]
      exact_mod_cast (div_eq_iff hp.ne').mp hk
    · rintro ⟨k,hk⟩
      refine ⟨k, (div_eq_iff hp.ne').mpr ?_⟩
      rw [mul_comm]
      exact_mod_cast hk
  have he (k : ℕ) : charOne ((k : ℝ) / P * (x - (y : ℝ))) = charOne z ^ k := by
    rw [← ct_nsmul]
    unfold z
    congr 1
    ring
  simp_rw [he]
  by_cases h : Nat.ModEq P x y
  · simp [hh.mpr h, h]
  rw [if_neg h]
  have hz : charOne z ^ P = 1 := by
    rw [← ct_nsmul]
    unfold z
    rw [show (P : ℝ) * (((x : ℝ) - y) / P) = x - (y : ℝ) by field_simp]
    exact (ct_iff _).mpr ⟨(x : ℤ) - y, by push_cast; rfl⟩
  apply mul_right_cancel₀ (sub_ne_zero.mpr (mt hh.mp h))
  rw [geom_sum_mul, hz, sub_self, zero_mul]

private theorem ct_wdft (Z x : ℕ) :
    (sieveWt Z x : ℂ) * (sieveMod Z : ℂ) =
    ∑ y ∈ Finset.range (sieveMod Z), ∑ k ∈ Finset.range (sieveMod Z),
      ((sieveWt Z y : ℂ) * charOne (-(k : ℝ) / sieveMod Z * y)) *
        charOne ((k : ℝ) / sieveMod Z * x) := by
  let P := sieveMod Z
  have hP : 0 < P := ct_mod_pos _
  have h (y k : ℕ) :
      ((sieveWt Z y : ℂ) * charOne (-(k : ℝ) / P * y)) * charOne ((k : ℝ) / P * x) =
      (sieveWt Z y : ℂ) * charOne ((k : ℝ) / P * (x - (y : ℝ))) := by
    rw [mul_assoc, ← ct_add]
    congr 2
    ring
  change _ = ∑ y ∈ Finset.range P, ∑ k ∈ Finset.range P,
    ((sieveWt Z y : ℂ) * charOne (-(k : ℝ) / P * y)) * charOne ((k : ℝ) / P * x)
  simp_rw [h, ← Finset.mul_sum, ct_dft P hP]
  rw [Finset.sum_eq_single (x % P)]
  · have hm : Nat.ModEq P x (x % P) := by simp [Nat.ModEq]
    have hw : sieveWt Z (x % P) = sieveWt Z x := by
      have hg : Nat.gcd (x % P) P = Nat.gcd x P := (Nat.gcd_rec P x).symm.trans (Nat.gcd_comm P x)
      have hi : (x % P).Coprime (sieveMod Z) ↔ x.Coprime (sieveMod Z) := by
        change Nat.gcd (x % P) P = 1 ↔ Nat.gcd x P = 1
        rw [hg]
      simp only [sieveWt, hi]
    rw [if_pos hm, hw]
  · intro y hy hne
    have hne' : ¬ Nat.ModEq P x y := by
      intro hm
      exact hne ((Nat.mod_eq_of_lt (Finset.mem_range.mp hy)).symm.trans hm.symm)
    simp [hne']
  · exact fun h => (h (Finset.mem_range.mpr (Nat.mod_lt _ hP))).elim

private theorem ct_twist (n X : ℕ) (a t : ℝ) :
    (∑ x : Fin X, charOne (t * ((x.val + 1 : ℕ) : ℝ)) *
      charOne (a * (((x.val + 1) ^ n : ℕ) : ℝ))) = twistSum n X a t := by
  unfold twistSum
  rw [← ct_range]
  simp [← ct_add, add_comm]

set_option maxHeartbeats 900000 in
private theorem ct_minor_sup (n X Z : ℕ) (a U : ℝ)
    (hU : 0 ≤ U) (ha : ∀ t, ‖twistSum n X a t‖ ≤ U) :
    ‖ct_F n X (ct_W Z X) a‖ ≤ (sieveMod Z : ℝ) * (density Z)⁻¹ * U := by
  let P := sieveMod Z
  have hp : (0 : ℝ) < P := by exact_mod_cast ct_mod_pos Z
  let c (y k : ℕ) := ((sieveWt Z y : ℂ) * charOne (-(k : ℝ) / P * y))
  have he : ct_F n X (ct_W Z X) a * (P : ℂ) =
      ∑ y ∈ Finset.range P, ∑ k ∈ Finset.range P, c y k * twistSum n X a (k / (P : ℝ)) := by
    unfold ct_F ct_W
    rw [Finset.sum_mul]
    simp_rw [← ct_twist, Finset.mul_sum]
    conv_rhs =>
      arg 2
      ext y
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_right_comm, ct_wdft]
    simp only [Finset.sum_mul, mul_assoc, c, P]
  apply le_of_mul_le_mul_right _ hp
  have hcalc : ‖ct_F n X (ct_W Z X) a‖ * (P : ℝ) =
      ‖ct_F n X (ct_W Z X) a * (P : ℂ)‖ := by rw [norm_mul, Complex.norm_natCast]
  rw [hcalc, he]
  calc
    _ ≤ ∑ _y ∈ Finset.range P, ∑ _k ∈ Finset.range P, (density Z)⁻¹ * U := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro y _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k _
      unfold c
      rw [norm_mul, norm_mul, ct_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (ct_wt Z y).1]
      exact mul_le_mul (ct_wt Z y).2 (ha _) (norm_nonneg _) (by have := ct_density Z; positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      unfold P
      ring

-- The minor arc bound with a power saving of one over 250
private theorem ct_gap (n r : ℕ) (hn : 13 ≤ n) (hr : arity n - 2 ≤ r) :
    n ≤ r ∧ 5 * momentIndex n ≤ 2 * r ∧ 0 < momentIndex n := by
  unfold momentIndex weightSum arity at *
  have h : 5 * (n * (n + 1)) + 8 ≤ 2 * n ^ 3 := by
    nlinarith [Nat.mul_le_mul_right (n ^ 2) hn, Nat.mul_le_mul_right n hn]
  have h' : 0 < n ^ 3 := by positivity
  have hn' : n ≤ n ^ 3 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 1 ≤ 3)
  omega

private noncomputable def ct_e (s : ℕ) : ℝ := 1 - 1 / (100 * (s : ℝ))

private theorem ct_exponents (s r n X : ℕ) (hs : 0 < s) (h : 5 * s ≤ 2 * r)
    (hn : n ≤ r) (hX : 1 ≤ X) :
    ((X : ℝ) ^ ct_e s) ^ (r - 2 * s) *
        (X : ℝ) ^ ((2 * (s : ℝ) - n) + 1 / 1000) ≤
      (X : ℝ) ^ (r - n) * (X : ℝ) ^ (-(1 / 250 : ℝ)) := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hxp : (0 : ℝ) < X := by linarith
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rw [← Real.rpow_mul_natCast hxp.le, ← Real.rpow_add hxp, ← Real.rpow_natCast,
    ← Real.rpow_add hxp]
  apply Real.rpow_le_rpow_of_exponent_le hx
  rw [Nat.cast_sub (by omega : 2 * s ≤ r), Nat.cast_sub hn]
  unfold ct_e
  push_cast
  have h' : 5 * (s : ℝ) ≤ 2 * r := by exact_mod_cast h
  field_simp
  linarith

set_option maxHeartbeats 900000 in
private theorem ct_minor_est (n r Z : ℕ) (hn : 13 ≤ n) (hr : arity n - 2 ≤ r)
    (hm : Moments n) (ha : MinorBound n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ E : Set ℝ, E ⊆ Icc 0 1 →
      (∀ a ∈ E, ¬ Major n X a) → MeasurableSet E →
      (∫ a in E, ‖ct_F n X (ct_W Z X) a‖ ^ r) ≤
        C * (X : ℝ) ^ (r - n) * (X : ℝ) ^ (-(1 / 250 : ℝ)) := by
  obtain ⟨C,hC,hM⟩ := hm
  obtain ⟨X₀,hA⟩ := ha
  obtain ⟨hnr,hr',hs⟩ := ct_gap n r hn hr
  let s := momentIndex n
  let D := (density Z)⁻¹
  let B := (sieveMod Z : ℝ) * D
  have hD : 0 < D := inv_pos.mpr (ct_density Z)
  have hB : 0 < B := mul_pos (by exact_mod_cast ct_mod_pos Z) hD
  refine ⟨B ^ (r - 2*s) * (D ^ (2*s) * C), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop 1] with X hX₀ hX
  intro E hE hminor hmeas
  let f := ct_F n X (ct_W Z X)
  have hf : Continuous f := ct_cont _ _ _
  let U := (X : ℝ) ^ ct_e s
  have hsup (a : ℝ) (ha : a ∈ E) : ‖f a‖ ≤ B * U :=
    ct_minor_sup n X Z a U (by unfold U; positivity) (fun t => hA X hX₀ a t (hminor a ha))
  have hmoment : (∫ a in E, ‖f a‖ ^ (2 * s)) ≤
      D ^ (2 * s) * (C * (X : ℝ) ^ ((2 * (s : ℝ) - n) + 1 / 1000)) := by
    calc
      _ ≤ ∫ a in Icc (0 : ℝ) 1, ‖f a‖ ^ (2*s) := by
        apply setIntegral_mono_set (hf.norm.pow _).integrableOn_Icc _ (Eventually.of_forall hE)
        exact Eventually.of_forall (fun a => pow_nonneg (norm_nonneg (f a)) (2*s))
      _ ≤ _ := (ct_moment_le n X s (fun x => sieveWt Z (x.val + 1)) D hD.le
        (fun _ => ct_wt _ _)).trans (mul_le_mul_of_nonneg_left (hM X hX).2 (by positivity))
  calc
    _ ≤ ∫ a in E, (B * U) ^ (r - 2*s) * ‖f a‖ ^ (2*s) := by
      apply setIntegral_mono_on ((hf.norm.pow _).integrableOn_Icc.mono_set hE)
        (((hf.norm.pow _).integrableOn_Icc.mono_set hE).const_mul _) hmeas
      intro a ha
      have hr2 : 2*s ≤ r := by unfold s; omega
      change ‖f a‖ ^ r ≤ _
      conv_lhs => rw [← Nat.sub_add_cancel hr2, pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hsup a ha) _)
        (by positivity)
    _ = (B * U) ^ (r - 2*s) * ∫ a in E, ‖f a‖ ^ (2*s) := integral_const_mul _ _
    _ ≤ _ := by
      have hu : 0 ≤ U := by unfold U; positivity
      apply le_trans (mul_le_mul_of_nonneg_left hmoment
        (by positivity : 0 ≤ (B * U) ^ (r - 2*s)))
      rw [mul_pow]
      have hex := mul_le_mul_of_nonneg_left (ct_exponents s r n X hs hr' hnr hX)
        (by positivity : 0 ≤ B ^ (r - 2*s) * (D ^ (2*s) * C))
      unfold U
      convert hex using 1 <;> ring

-- Uniform truncation in the target at fixed sieve cutoff
private theorem ct_abs_nn (n Z r q : ℕ) : 0 ≤ absLevel n Z r q :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem ct_level_le (n Z L q : ℕ) : ‖level n Z L q‖ ≤ absLevel n Z (arity n) q := by
  unfold level absLevel
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun a _ => by rw [norm_mul, ct_norm, mul_one, norm_pow]

private noncomputable def ct_A (n Z L Q : ℕ) :=
  ∑ j ∈ Finset.range Q, level n Z L (j+1)

set_option maxHeartbeats 900000 in
private theorem ct_series_lower (n Z : ℕ) (c : ℝ) (hc : 0 < c)
    (hs : Summable (fun j : ℕ => absLevel n Z (arity n) (j + 1)))
    (hlo : ∀ L : ℕ, admissible n L → c ≤ (∑' j : ℕ, level n Z L (j + 1)).re) :
    ∀ᶠ Q : ℕ in atTop, ∀ L : ℕ, admissible n L → c / 2 ≤ (ct_A n Z L Q).re := by
  let b (j : ℕ) := absLevel n Z (arity n) (j + 1)
  have ht : Tendsto (fun Q => ∑' j, b (j + Q)) atTop (𝓝 0) := tendsto_sum_nat_add b
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hc))] with Q hQ
  intro L hL
  let f (j : ℕ) := level n Z L (j + 1)
  have hf : Summable f := hs.of_norm_bounded fun j => ct_level_le n Z L _
  have htail : ‖∑' j, f (j + Q)‖ ≤ ∑' j, b (j + Q) := by
    have hb : Summable (fun j => b (j + Q)) := (summable_nat_add_iff Q).mpr hs
    have hshift : Summable (fun j => f (j + Q)) := (summable_nat_add_iff Q).mpr hf
    have hfn : Summable (fun j => ‖f (j + Q)‖) := hshift.norm
    exact (norm_tsum_le_tsum_norm hfn).trans
      (hfn.tsum_le_tsum (fun j => ct_level_le _ _ _ _) hb)
  have hle := (Complex.re_le_norm (∑' j, f (j + Q))).trans htail
  have h : c ≤ (∑' j, f j).re := hlo L hL
  rw [← hf.sum_add_tsum_nat_add Q, Complex.add_re] at h
  change (∑' j, b (j + Q)) < c / 2 at hQ
  change c / 2 ≤ (∑ j ∈ Finset.range Q, f j).re
  linarith

private noncomputable def ct_Q (X : ℕ) : ℕ := ⌊arcScale X⌋₊

private theorem ct_Q_tendsto : Tendsto ct_Q atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
    tendsto_natCast_atTop_atTop)

private def ct_M (n X : ℕ) := Icc (0 : ℝ) 1 ∩ {a | Major n X a}

private theorem ct_meas_all (n X : ℕ) : MeasurableSet {a | Major n X a} := by
  let S (q : ℕ) (u : ℤ) :=
    {a : ℝ | |a - (u : ℝ) / q| ≤ arcScale X / (X : ℝ) ^ n}
  have he : {a | Major n X a} =
      ⋃ q : ℕ, ⋃ (_ : 1 ≤ q), ⋃ (_ : (q : ℝ) ≤ arcScale X), ⋃ u : ℤ, S q u := by
    ext a
    simp only [Major, S, mem_setOf_eq, mem_iUnion]
    constructor <;> rintro ⟨q,hq,hq',u,hu⟩ <;> exact ⟨q,hq,hq',u,hu⟩
  rw [he]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun u =>
      measurableSet_le (by fun_prop) (by fun_prop)

private theorem ct_M_meas (n X : ℕ) : MeasurableSet (ct_M n X) :=
  measurableSet_Icc.inter (ct_meas_all n X)

private theorem ct_split {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n X : ℕ) (f : ℝ → E) (hf : Continuous f) :
    (∫ a in Icc (0 : ℝ) 1, f a) =
      (∫ a in ct_M n X, f a) + ∫ a in Icc (0 : ℝ) 1 \ ct_M n X, f a := by
  have hM : ct_M n X ⊆ Icc (0 : ℝ) 1 := inter_subset_left
  have h : IntegrableOn f (Icc (0 : ℝ) 1) := hf.integrableOn_Icc
  have hd : Disjoint (ct_M n X) (Icc (0 : ℝ) 1 \ ct_M n X) :=
    Set.disjoint_left.mpr fun _ ha hb => hb.2 ha
  have he : ct_M n X ∪ (Icc (0 : ℝ) 1 \ ct_M n X) = Icc (0 : ℝ) 1 := by
    ext a
    exact ⟨fun ha => ha.elim (fun h => hM h) (fun h => h.1),
      fun ha => or_iff_not_imp_left.mpr (fun h => ⟨ha,h⟩)⟩
  rw [← setIntegral_union hd (measurableSet_Icc.diff (ct_M_meas n X))
    (h.mono_set hM) (h.mono_set sdiff_subset), he]

private theorem ct_minor_small (n r Z : ℕ) (hn : 13 ≤ n) (hr : arity n - 2 ≤ r)
    (hm : Moments n) (ha : MinorBound n) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
    (∫ a in Icc (0 : ℝ) 1 \ ct_M n X, ‖ct_F n X (ct_W Z X) a‖ ^ r) ≤
      ε * (X : ℝ) ^ (r - n) := by
  obtain ⟨C,_,hC⟩ := ct_minor_est n r Z hn hr hm ha
  have ht : Tendsto (fun X : ℕ => C * (X : ℝ) ^ (-(1 / 250 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 250)).comp
      tendsto_natCast_atTop_atTop).const_mul C
  filter_upwards [hC, ht.eventually (gt_mem_nhds he)] with X hX hX'
  apply (hX (Icc 0 1 \ ct_M n X) sdiff_subset (fun a ha h => ha.2 ⟨ha.1,h⟩)
    (measurableSet_Icc.diff (ct_M_meas n X))).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_of_lt hX') (by positivity)

-- Continuous factors and the two major arc inequalities
private noncomputable def ct_V (n : ℕ) (t : ℝ) : ℂ :=
  ∫ u in Icc (0 : ℝ) 1, charOne (t * u ^ n)

private noncomputable def ct_H (n r : ℕ) (X : ℕ) : ℝ :=
  ∫ t in Icc (-(arcScale X)) (arcScale X), ‖ct_V n t‖ ^ r

private noncomputable def ct_J (n X : ℕ) : ℝ :=
  (∫ t in Icc (-(arcScale X)) (arcScale X), ct_V n t ^ arity n * charOne (-t)).re

private noncomputable def ct_R (n Z X L : ℕ) (a : ℝ) :=
  ct_F n X (ct_W Z X) a ^ arity n * charOne (-a * L)

private noncomputable def ct_root (n L : ℕ) : ℕ := ⌊(L : ℝ) ^ ((n : ℝ)⁻¹)⌋₊

private def ct_Arch (n : ℕ) : Prop :=
  (∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop, ct_H n (arity n - 2) X ≤ B) ∧
  (∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℕ in atTop, b ≤ ct_J n X)

private def ct_MajUpper (n : ℕ) : Prop :=
  ∀ᶠ X : ℕ in atTop,
    (∫ a in ct_M n X, ‖twistSum n X a 0‖ ^ (arity n - 2)) ≤
      (1 + (∑ j ∈ Finset.range (ct_Q X), absLevel n 0 (arity n - 2) (j + 1)) *
        ct_H n (arity n - 2) X) * (X : ℝ) ^ (arity n - 2 - n)

private def ct_MajLower (n : ℕ) : Prop :=
  ∀ Z : ℕ, 3 ≤ Z → ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop,
    let X := ct_root n L
    ((ct_A n Z L (ct_Q X)).re * ct_J n X - ε) * (X : ℝ) ^ (arity n - n) ≤
      (∫ a in ct_M n X, ct_R n Z X L a).re

private theorem ct_empty (X : ℕ) : ct_W 0 X = fun _ => 1 := by
  have hs : sievePrimes 0 = ∅ := by
    ext p
    simp only [sievePrimes, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
    rintro ⟨h,hp⟩
    have := hp.two_le
    omega
  funext x
  simp [ct_W, sieveWt, density, sieveMod, hs]

-- Assembly of the count bounds from the analytic estimates
private theorem ct_upper (n : ℕ) (hn : 13 ≤ n) (hm : Moments n) (ha : MinorBound n)
    (hs : SeriesBounds n) (harch : ct_Arch n) (hmajor : ct_MajUpper n) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ∀ L : ℕ, ∀ i j : Fin (arity n), ∀ u v : ℕ,
      ((fixedPair n X L i j u v).card : ℝ) ≤ C * (X : ℝ) ^ (arity n - 2 - n) := by
  obtain ⟨_,_,hs⟩ := hs
  obtain ⟨B,hB,hH⟩ := harch.1
  let r := arity n - 2
  let A := ∑' j : ℕ, absLevel n 0 r (j+1)
  have hA : 0 ≤ A := tsum_nonneg fun _ => ct_abs_nn _ _ _ _
  have hmin := ct_minor_small n r 0 hn le_rfl hm ha 1 (by norm_num)
  have hlarge : ∀ᶠ X : ℕ in atTop,
      (∫ a in Icc (0 : ℝ) 1, ‖twistSum n X a 0‖ ^ r) ≤ (2 + A * B) * (X : ℝ) ^ (r - n) := by
    filter_upwards [hmin, hmajor, hH] with X hminX hmajX hHX
    simp_rw [ct_empty, ct_triv] at hminX
    have ht : Continuous (fun a => twistSum n X a 0) := by
      simp_rw [← ct_triv]
      exact ct_cont _ _ _
    rw [ct_split n X (fun a => ‖twistSum n X a 0‖ ^ r) (ht.norm.pow r)]
    apply (add_le_add hmajX hminX).trans
    have hsum : (∑ j ∈ Finset.range (ct_Q X), absLevel n 0 r (j+1)) ≤ A :=
      (hs 0).2.1.sum_le_tsum _ (fun _ _ => ct_abs_nn _ _ _ _)
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hu := mul_le_mul hsum hHX (show 0 ≤ ct_H n r X from
      integral_nonneg fun _ => by positivity) hA
    unfold r at *
    linarith
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.1 hlarge
  let C := 2 + A * B + (X₀ : ℝ) ^ arity n
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro X hX L i j u v
  by_cases hg : X₀ ≤ X
  · exact (ct_pinned n X L i j u v).trans ((hX₀ X hg).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)))
  calc
    _ ≤ (X : ℝ) ^ arity n := by
      have ht := Finset.card_le_univ (fixedPair n X L i j u v)
      simp only [Fintype.card_fun, Fintype.card_fin] at ht
      exact_mod_cast ht
    _ ≤ (X₀ : ℝ) ^ arity n := by gcongr <;> omega
    _ ≤ C := le_add_of_nonneg_left (by positivity)
    _ ≤ _ := le_mul_of_one_le_right (by unfold C; positivity)
      (one_le_pow₀ (by exact_mod_cast hX))

set_option maxHeartbeats 900000 in
private theorem ct_lower (n : ℕ) (hn : 13 ≤ n) (hm : Moments n) (ha : MinorBound n)
    (hs : SeriesBounds n) (harch : ct_Arch n) (hmajor : ct_MajLower n) :
    ∃ c : ℝ, 0 < c ∧ ∀ Z : ℕ, 3 ≤ Z → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    admissible n L → ∃ X : ℕ, 1 ≤ X ∧
      c * density Z ^ arity n * (X : ℝ) ^ (arity n - n) ≤
        ((solutions n (arity n) X L Z).card : ℝ) := by
  obtain ⟨c,hc,hs⟩ := hs
  obtain ⟨b,hb,hJ⟩ := harch.2
  let ε := c*b/8
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨c*b/4, by positivity, ?_⟩
  intro Z hZ
  have hmin := ct_minor_small n (arity n) Z hn (by omega) hm ha ε he
  have hser := ct_series_lower n Z c hc (hs Z).1 (hs Z).2.2
  have hr : Tendsto (ct_root n) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop
      (by positivity : 0 < (n : ℝ)⁻¹)).comp tendsto_natCast_atTop_atTop)
  apply eventually_atTop.1
  filter_upwards [hr.eventually (eventually_ge_atTop 1), hr.eventually hJ,
    hr.eventually hmin, (ct_Q_tendsto.comp hr).eventually hser, hmajor Z hZ ε he]
      with L hX hJX hminX hserX hmaj
  intro hadm
  let X := ct_root n L
  let T := (X : ℝ) ^ (arity n - n)
  refine ⟨X,hX,?_⟩
  have hT : 0 ≤ T := by unfold T; positivity
  have hmaj' : (c / 2 * b - ε) * T ≤ (∫ a in ct_M n X, ct_R n Z X L a).re := by
    have hu : c / 2 ≤ (ct_A n Z L (ct_Q X)).re := hserX L hadm
    exact (mul_le_mul_of_nonneg_right
      (sub_le_sub (mul_le_mul hu hJX hb.le ((half_pos hc).le.trans hu)) (le_refl ε)) hT).trans hmaj
  have hrest : -(ε * T) ≤ (∫ a in Icc (0 : ℝ) 1 \ ct_M n X, ct_R n Z X L a).re := by
    apply neg_le.mp
    apply (neg_le_abs _).trans
    apply (Complex.abs_re_le_norm _).trans
    apply (norm_integral_le_integral_norm _).trans
    simp only [ct_R, norm_mul, ct_norm, mul_one, norm_pow]
    exact hminX
  have htot : c*b/4 * T ≤ (∫ a in Icc (0 : ℝ) 1, ct_R n Z X L a).re := by
    have hct : Continuous (ct_R n Z X L) := by
      unfold ct_R
      have := ct_ch_cont
      exact ((ct_cont _ _ _).pow _).mul (by fun_prop)
    rw [ct_split n X _ hct, Complex.add_re]
    apply le_trans _ (add_le_add hmaj' hrest)
    unfold ε
    exact le_of_eq (by ring)
  unfold ct_R at htot
  rw [ct_weighted, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re, inv_pow,
    ← div_eq_mul_inv] at htot
  rw [mul_right_comm]
  exact (le_div_iff₀ (pow_pos (ct_density Z) _)).mp htot

private theorem ct_finish (n : ℕ) (hn : 13 ≤ n) (hm : Moments n)
    (ha : MinorBound n) (hs : SeriesBounds n)
    (harch : ct_Arch n) (hu : ct_MajUpper n) (hl : ct_MajLower n) : CountBounds n :=
  ⟨ct_upper n hn hm ha hs harch hu, ct_lower n hn hm ha hs harch hl⟩

-- Comparison to one full period by telescoping shifts
private theorem ct_shift1 (w f : ℕ → ℂ) (D : ℝ) (v : ℕ → ℝ)
    (hw : ∀ x, ‖w x‖ ≤ D) (hf : ∀ x, ‖f x‖ = 1)
    (hv : ∀ j, ‖f (j+1) - f j‖ ≤ v (j+1) - v j)
    (X h : ℕ) :
    ‖(∑ j ∈ Finset.range X, w (j+1+(h+1)) * f (j+1)) -
      ∑ j ∈ Finset.range X, w (j+1+h) * f (j+1)‖ ≤ D * (2 + v X - v 0) := by
  have hD : 0 ≤ D := (norm_nonneg _).trans (hw 0)
  let g (j : ℕ) := w (j+1+h) * f j
  have htel : (∑ j ∈ Finset.range X, w (j+1+(h+1)) * f (j+1)) -
      ∑ j ∈ Finset.range X, w (j+1+h) * f (j+1) =
      (g X - g 0) - ∑ j ∈ Finset.range X, w (j+1+h) * (f (j+1) - f j) := by
    rw [← Finset.sum_range_sub g X, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold g
    rw [show j+1+(h+1) = j+1+1+h by omega]
    ring
  have hg (j : ℕ) : ‖g j‖ ≤ D := by
    unfold g
    rw [norm_mul, hf, mul_one]
    exact hw _
  rw [htel]
  apply (norm_sub_le _ _).trans
  calc
    _ ≤ (D + D) + ∑ j ∈ Finset.range X, D * (v (j+1) - v j) := by
      apply add_le_add ((norm_sub_le _ _).trans (add_le_add (hg _) (hg _)))
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul (hw _) (hv _) (norm_nonneg _) hD
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub]; ring

set_option maxHeartbeats 900000 in
private theorem ct_av (w f : ℕ → ℂ) (D : ℝ) (v : ℕ → ℝ)
    (hw : ∀ x, ‖w x‖ ≤ D) (hf : ∀ x, ‖f x‖ = 1)
    (hv : ∀ j, ‖f (j+1) - f j‖ ≤ v (j+1) - v j)
    (X P : ℕ) (hp : 0 < P) (hper : ∀ j, w (j+P) = w j) :
    ‖(∑ j ∈ Finset.range X, w (j+1) * f (j+1)) -
      ((∑ h ∈ Finset.range P, w h) / (P : ℂ)) * (∑ j ∈ Finset.range X, f (j+1))‖ ≤
        (P : ℝ) * (D * (2 + v X - v 0)) := by
  let g (h : ℕ) := ∑ j ∈ Finset.range X, w (j+1+h) * f (j+1)
  let K := D * (2 + v X - v 0)
  have hk : 0 ≤ K := (norm_nonneg _).trans (ct_shift1 w f D v hw hf hv X 0)
  have htel (h : ℕ) : ‖g 0 - g h‖ ≤ (h : ℝ) * K := by
    induction h with
    | zero => simp
    | succ h ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub (g 0) (g h) (g (h+1))).trans
        (add_le_add ih (by rw [norm_sub_rev]; exact ct_shift1 w f D v hw hf hv X h))
  have hsum (j : ℕ) : (∑ h ∈ Finset.range P, w (j+h)) = ∑ h ∈ Finset.range P, w h := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := Finset.sum_range_succ' (fun h => w (j+h)) P
      rw [Finset.sum_range_succ, hper] at h
      rw [← ih]
      simp only [Nat.add_succ, Nat.succ_add] at h ⊢
      exact add_right_cancel h.symm
  have hmean : (∑ h ∈ Finset.range P, g h) =
      (∑ h ∈ Finset.range P, w h) * (∑ j ∈ Finset.range X, f (j+1)) := by
    unfold g
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, hsum]
  have hp' : (0 : ℝ) < P := by exact_mod_cast hp
  have hp'' : (P : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  change ‖g 0 - _‖ ≤ (P : ℝ) * K
  apply le_of_mul_le_mul_left _ hp'
  have he : (P : ℂ) * (g 0 - ((∑ h ∈ Finset.range P, w h) / (P : ℂ)) *
      (∑ j ∈ Finset.range X, f (j+1))) = ∑ h ∈ Finset.range P, (g 0 - g h) := by
    rw [Finset.sum_sub_distrib, hmean, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  conv_lhs => lhs; rw [← Complex.norm_natCast P]
  rw [← norm_mul, he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _h ∈ Finset.range P, (P : ℝ) * K := by
      apply Finset.sum_le_sum
      intro h hh
      exact (htel h).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.mem_range.mp hh).le) hk)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

-- Periodicity and the integral approximation on an individual arc
private noncomputable def ct_b (n Z q a x : ℕ) : ℂ :=
  (sieveWt Z x : ℂ) * charOne ((a : ℝ) * (x : ℝ) ^ n / q)

private theorem ct_b_le (n Z q a x : ℕ) :
    ‖ct_b n Z q a x‖ ≤ (density Z)⁻¹ := by
  rw [ct_b, norm_mul, ct_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (ct_wt Z x).1]
  exact (ct_wt Z x).2

private theorem ct_per (n Z q a x : ℕ) (hq : 0 < q) :
    ct_b n Z q a (x + sieveMod Z * q) = ct_b n Z q a x := by
  let P := sieveMod Z
  have hw : sieveWt Z (x + P*q) = sieveWt Z x := by
    have hg : Nat.gcd (x + P*q) P = Nat.gcd x P := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.add_mul_mod_self_left,
        ← Nat.gcd_rec, Nat.gcd_comm]
    have hi : (x + P*q).Coprime (sieveMod Z) ↔ x.Coprime (sieveMod Z) := by
      change Nat.gcd (x + P*q) P = 1 ↔ Nat.gcd x P = 1
      rw [hg]
    simp only [sieveWt, hi]
  have hmod : Nat.ModEq q x (x + P*q) := by simp [Nat.ModEq]
  obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp (hmod.pow n)
  have hreal : ((x+P*q : ℕ) : ℝ) ^ n - (x : ℝ) ^ n = q * (k : ℝ) := by
    exact_mod_cast hk
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have he : (a : ℝ) * ((x+P*q : ℕ) : ℝ) ^ n / q =
      (a : ℝ) * (x : ℝ) ^ n / q + (((a : ℤ) * k : ℤ) : ℝ) := by
    rw [sub_eq_iff_eq_add.mp hreal, Int.cast_mul, Int.cast_natCast]
    field_simp
    ring
  unfold ct_b
  rw [hw, he, ct_add, ct_int, mul_one]

private theorem ct_ch_lip (x y : ℝ) :
    ‖charOne x - charOne y‖ ≤ 2 * Real.pi * |x-y| := by
  let c : ℂ := (2 * (Real.pi : ℂ)) * Complex.I
  have he (a : ℝ) : charOne a = Complex.exp ((a : ℂ) * c) := by
    unfold charOne c
    push_cast
    congr 1
    ring
  have hd (a : ℝ) : HasDerivAt charOne (charOne a * c) a := by
    have hder : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 a := by
      rw [← Complex.ofReal_one]
      exact (hasDerivAt_id' a).ofReal_comp
    rw [show charOne = (fun t : ℝ => Complex.exp (t * c)) from funext he]
    simpa using (hder.mul_const c).cexp
  have hint : IntervalIntegrable (fun t => charOne t * c) volume y x :=
    (ct_ch_cont.mul continuous_const).intervalIntegrable _ _
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hd a) hint]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t _
  rw [norm_mul, ct_norm, one_mul]
  simp [c, abs_of_pos Real.pi_pos]

private theorem ct_inc (n : ℕ) (γ x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖charOne (γ * y ^ n) - charOne (γ * x ^ n)‖ ≤
      2 * Real.pi * |γ| * y ^ n - 2 * Real.pi * |γ| * x ^ n := by
  apply (ct_ch_lip _ _).trans
  rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy n))]
  exact le_of_eq (by ring)

private theorem ct_grid (n X : ℕ) (γ : ℝ) :
    ‖(∑ j ∈ Finset.range X, charOne (γ * ((j : ℝ) + 1)^n)) -
      ∫ u in (0 : ℝ)..X, charOne (γ * u^n)‖ ≤
      2 * Real.pi * |γ| * (X : ℝ)^n := by
  let f (x : ℝ) := charOne (γ*x^n)
  have hf : Continuous f := ct_ch_cont.comp (by fun_prop : Continuous fun x : ℝ => γ * x ^ n)
  let v (x : ℝ) := 2 * Real.pi * |γ| * x^n
  induction X with
  | zero => simp; positivity
  | succ X ih =>
    let Y : ℝ := X
    have hy : 0 ≤ Y := by unfold Y; positivity
    have hh : ‖f (Y+1) - ∫ u in Y..Y+1, f u‖ ≤ v (Y+1) - v Y := by
      have hconst : (∫ _u in Y..Y+1, f (Y+1)) = f (Y+1) := by
        rw [intervalIntegral.integral_const, add_sub_cancel_left, one_smul]
      rw [← hconst, ← intervalIntegral.integral_sub (intervalIntegrable_const)
        (hf.intervalIntegrable _ _)]
      have he : ‖∫ u in Y..Y+1, f (Y+1) - f u‖ ≤ (v (Y+1) - v Y) * |Y+1-Y| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro u hu
        rw [Set.uIoc_of_le (by linarith : Y ≤ Y+1)] at hu
        exact (ct_inc n γ u (Y+1) (hy.trans hu.1.le) hu.2).trans
          (sub_le_sub_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hy hu.1.le n) (by positivity)) _)
      simpa using he
    rw [Finset.sum_range_succ, Nat.cast_succ,
      ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 Y)
        (hf.intervalIntegrable Y (Y+1)), add_sub_add_comm]
    apply (norm_add_le _ _).trans
    exact (add_le_add ih hh).trans_eq (by change v Y + (v (Y+1) - v Y) = v (Y+1); ring)

private theorem ct_complete_le (n Z q a : ℕ) (hq : 0 < q) :
    ‖complete n Z q a‖ ≤ (density Z)⁻¹ := by
  let P := sieveMod Z * q
  have hp : 0 < P := Nat.mul_pos (ct_mod_pos Z) hq
  have hp' : (0 : ℝ) < P := by exact_mod_cast hp
  unfold complete
  rw [← Nat.cast_mul, norm_div, Complex.norm_natCast, div_le_iff₀ hp', mul_comm (density Z)⁻¹]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _x ∈ Finset.range P, (density Z)⁻¹ :=
      Finset.sum_le_sum fun x _ => ct_b_le n Z q a x
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

set_option maxHeartbeats 900000 in
private theorem ct_approx (n Z q a X : ℕ) (hq : 0 < q) (hX : 0 < X) (γ : ℝ) :
    ‖ct_F n X (ct_W Z X) (a / (q : ℝ) + γ) -
      complete n Z q a * ((X : ℂ) * ct_V n ((X : ℝ)^n * γ))‖ ≤
    ((sieveMod Z * q : ℕ) : ℝ) *
      ((density Z)⁻¹ * (2 + 2 * Real.pi * |γ| * (X : ℝ)^n)) +
      (density Z)⁻¹ * (2 * Real.pi * |γ| * (X : ℝ)^n) := by
  let P := sieveMod Z * q
  let v (j : ℕ) := 2 * Real.pi * |γ| * (j : ℝ)^n
  let f (j : ℕ) := charOne (γ * (j : ℝ)^n)
  let S := ∑ j ∈ Finset.range X, f (j+1)
  have hp : 0 < P := Nat.mul_pos (ct_mod_pos Z) hq
  have hw := ct_av (ct_b n Z q a) f (density Z)⁻¹ v (ct_b_le n Z q a)
    (fun j => ct_norm _) (fun j => ct_inc n γ j ((j+1 : ℕ) : ℝ) (by positivity)
      (by exact_mod_cast Nat.le_succ j)) X P hp (ct_per n Z q a · hq)
  have hb : complete n Z q a = (∑ h ∈ Finset.range P, ct_b n Z q a h) / (P : ℂ) := by
    unfold P
    rw [Nat.cast_mul]
    rfl
  have hF : ct_F n X (ct_W Z X) (a / (q : ℝ) + γ) =
      ∑ j ∈ Finset.range X, ct_b n Z q a (j+1) * f (j+1) := by
    unfold ct_F ct_W
    apply Finset.sum_bij (fun (j : Fin X) _ => j.val)
    · intro j _
      exact Finset.mem_range.mpr j.isLt
    · intro j _ k _ h
      exact Fin.ext h
    · intro k hk
      exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
    intro j _
    unfold ct_b f
    rw [mul_assoc, ← ct_add, Nat.cast_pow]
    congr 2
    ring
  have hcomp : ‖ct_F n X (ct_W Z X) (a / (q : ℝ) + γ) - complete n Z q a * S‖ ≤
      (P : ℝ) * ((density Z)⁻¹ * (2 + v X)) := by
    rw [hF,hb]
    exact hw.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_self _ (by unfold v; positivity))
        (inv_pos.mpr (ct_density Z)).le) (by positivity))
  have hgrid : ‖S - (X : ℂ) * ct_V n ((X : ℝ)^n * γ)‖ ≤ v X := by
    have he : (X : ℂ) * ct_V n ((X : ℝ)^n * γ) =
        (∫ u in (0 : ℝ)..X, charOne (γ * u^n)) := by
      have hx : (X : ℝ) ≠ 0 := by positivity
      unfold ct_V
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have heq (u : ℝ) : charOne ((X : ℝ)^n * γ * u^n) = charOne (γ * ((X : ℝ)*u)^n) := by
        rw [mul_pow]
        congr 1
        ring
      simp_rw [heq]
      rw [intervalIntegral.integral_comp_mul_left (fun u => charOne (γ*u^n)) hx,
        mul_zero, mul_one, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
        mul_inv_cancel_left₀ (by exact_mod_cast hX.ne' : (X : ℂ) ≠ 0)]
    rw [he]
    simpa only [S, f, Nat.cast_succ] using ct_grid n X γ
  apply (norm_sub_le_norm_sub_add_norm_sub _ (complete n Z q a * S) _).trans
  apply add_le_add hcomp
  rw [← mul_sub, norm_mul]
  exact mul_le_mul (ct_complete_le n Z q a hq) hgrid (norm_nonneg _)
    (inv_pos.mpr (ct_density Z)).le

-- Summing the individual errors over reduced fractions
private theorem ct_arc_count (X : ℕ) :
    (∑ j ∈ Finset.range (ct_Q X), ((reduced (j+1)).card : ℝ)) ≤ (arcScale X)^2 := by
  let Q := ct_Q X
  have hQ : (Q : ℝ) ≤ arcScale X := Nat.floor_le (by unfold arcScale; positivity)
  calc
    _ ≤ ∑ _j ∈ Finset.range Q, (Q : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have hc : (reduced (j+1)).card ≤ j+1 := by
        unfold reduced
        exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
      exact_mod_cast hc.trans (Finset.mem_range.mp hj)
    _ = (Q : ℝ)^2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hQ _

private theorem ct_error (D : ℝ) :
    Tendsto (fun X : ℕ => (arcScale X)^2 * (D * (arcScale X)^3 / X)) atTop (𝓝 0) := by
  have ht : Tendsto (fun X : ℕ => D * (X : ℝ) ^ (-(3 / 8 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp
      tendsto_natCast_atTop_atTop).const_mul D
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  change D * (X : ℝ) ^ (-(3/8 : ℝ)) = _
  rw [show -(3/8 : ℝ) = (1/8 : ℝ) * (5 : ℕ) - 1 by norm_num, Real.rpow_sub hx,
    Real.rpow_one, Real.rpow_mul_natCast hx.le]
  unfold arcScale
  ring

private noncomputable def ct_sumArcs (X : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (ct_Q X), ∑ a ∈ reduced (j+1), f (j+1) a

private theorem ct_sum_error (D : ℝ) (hD : 0 ≤ D) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ f g : ℕ → ℕ → ℝ,
      (∀ q : ℕ, 1 ≤ q → q ≤ ct_Q X → ∀ a ∈ reduced q,
        f q a ≤ g q a + D * (arcScale X)^3 / X) →
      ct_sumArcs X f ≤ ct_sumArcs X g + ε := by
  filter_upwards [(ct_error D).eventually (gt_mem_nhds he)] with X hX
  intro f g h
  let E := D * (arcScale X)^3 / X
  have hE : 0 ≤ E := by unfold E arcScale; positivity
  unfold ct_sumArcs
  calc
    _ ≤ ∑ j ∈ Finset.range (ct_Q X), ∑ a ∈ reduced (j+1), (g (j+1) a + E) := by
      apply Finset.sum_le_sum
      intro j hj
      exact Finset.sum_le_sum (h (j+1) (by omega) (Finset.mem_range.mp hj))
    _ = (∑ j ∈ Finset.range (ct_Q X), ∑ a ∈ reduced (j+1), g (j+1) a) +
        (∑ j ∈ Finset.range (ct_Q X), ((reduced (j+1)).card : ℝ)) * E := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
    _ ≤ _ := add_le_add le_rfl
      ((mul_le_mul_of_nonneg_right (ct_arc_count X) hE).trans (le_of_lt hX))

private noncomputable def ct_normArc (n X q a : ℕ) : ℝ :=
  ∫ t in Icc (-(arcScale X)) (arcScale X),
    ‖twistSum n X ((a : ℝ)/q + t / (X : ℝ)^n) 0 / (X : ℂ)‖ ^ (arity n - 2)

private noncomputable def ct_realArc (n Z X L q a : ℕ) : ℝ :=
  (∫ t in Icc (-(arcScale X)) (arcScale X),
    ct_R n Z X L ((a : ℝ)/q + t / (X : ℝ)^n) / (X : ℂ)^arity n).re

private noncomputable def ct_normModel (n X q a : ℕ) : ℝ :=
  ‖complete n 0 q a‖ ^ (arity n - 2) * ct_H n (arity n - 2) X

private noncomputable def ct_realModel (n Z X L q a : ℕ) : ℝ :=
  (complete n Z q a ^ arity n * charOne (-(a : ℝ) * L / q)).re * ct_J n X

private def ct_Partition (n : ℕ) : Prop :=
  ∀ᶠ X : ℕ in atTop,
    (∫ a in ct_M n X, ‖twistSum n X a 0‖ ^ (arity n - 2)) =
      ct_sumArcs X (ct_normArc n X) * (X : ℝ) ^ (arity n - 2 - n) ∧
    ∀ Z L : ℕ, (∫ a in ct_M n X, ct_R n Z X L a).re =
      ct_sumArcs X (ct_realArc n Z X L) * (X : ℝ) ^ (arity n - n)

private def ct_LocalUpper (n : ℕ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ q : ℕ, 1 ≤ q → q ≤ ct_Q X → ∀ a ∈ reduced q,
      ct_normArc n X q a ≤ ct_normModel n X q a + D * (arcScale X)^3 / X

private def ct_LocalLower (n : ℕ) : Prop :=
  ∀ Z : ℕ, 3 ≤ Z → ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ L : ℕ in atTop,
    let X := ct_root n L
    ∀ q : ℕ, 1 ≤ q → q ≤ ct_Q X → ∀ a ∈ reduced q,
      ct_realModel n Z X L q a ≤ ct_realArc n Z X L q a + D * (arcScale X)^3 / X

private theorem ct_major_upper (n : ℕ) (hp : ct_Partition n) (hu : ct_LocalUpper n) :
    ct_MajUpper n := by
  obtain ⟨D,hD,hu⟩ := hu
  unfold ct_MajUpper
  filter_upwards [hp, hu, ct_sum_error D hD 1 (by norm_num)] with X hpart huX herr
  have hh : ct_sumArcs X (ct_normModel n X) =
      (∑ j ∈ Finset.range (ct_Q X), absLevel n 0 (arity n - 2) (j+1)) *
        ct_H n (arity n - 2) X := by
    simp only [ct_sumArcs, ct_normModel, absLevel, Finset.sum_mul]
  rw [hpart.1, ← hh, add_comm 1]
  exact mul_le_mul_of_nonneg_right (herr _ _ huX) (by positivity)

private theorem ct_major_lower (n : ℕ) (hn : 13 ≤ n) (hp : ct_Partition n)
    (hl : ct_LocalLower n) : ct_MajLower n := by
  intro Z hZ ε he
  obtain ⟨D,hD,hlo⟩ := hl Z hZ
  have hr : Tendsto (ct_root n) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop
      (by positivity : 0 < (n : ℝ)⁻¹)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hr.eventually hp, hlo, hr.eventually (ct_sum_error D hD ε he)]
    with L hpart hL herr
  let X := ct_root n L
  have hh : ct_sumArcs X (ct_realModel n Z X L) = (ct_A n Z L (ct_Q X)).re * ct_J n X := by
    simp only [ct_sumArcs, ct_realModel, ct_A, level, Complex.re_sum, Finset.sum_mul]
  change ((ct_A n Z L (ct_Q X)).re * ct_J n X - ε) * (X : ℝ) ^ (arity n - n) ≤
    (∫ a in ct_M n X, ct_R n Z X L a).re
  rw [hpart.2 Z L, ← hh]
  exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr
    (herr (ct_realModel n Z X L) (ct_realArc n Z X L) hL)) (by positivity)

-- Uniform approximation after scaling the sums by X
private theorem ct_Rge (X : ℕ) (hX : 1 ≤ X) : 1 ≤ arcScale X :=
  Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)

private theorem ct_normV (n : ℕ) (t : ℝ) : ‖ct_V n t‖ ≤ 1 := by
  unfold ct_V
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have h : ‖∫ u in (0 : ℝ)..1, charOne (t * u ^ n)‖ ≤ (1 : ℝ) * |1 - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun _ _ => (ct_norm _).le)
  simpa using h

private theorem ct_v_cont (n : ℕ) : Continuous (ct_V n) := by
  have hl (x y : ℝ) : ‖ct_V n x - ct_V n y‖ ≤ 2 * Real.pi * |x-y| := by
    have hc (t : ℝ) : Continuous (fun u : ℝ => charOne (t*u^n)) :=
      ct_ch_cont.comp (by fun_prop : Continuous fun u : ℝ => t*u^n)
    unfold ct_V
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← intervalIntegral.integral_sub ((hc x).intervalIntegrable _ _)
        ((hc y).intervalIntegrable _ _)]
    have h : ‖∫ u in (0 : ℝ)..1, charOne (x*u^n) - charOne (y*u^n)‖ ≤
        (2 * Real.pi * |x-y|) * |1 - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro u hu
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      apply (ct_ch_lip _ _).trans
      rw [← sub_mul, abs_mul, abs_of_nonneg (pow_nonneg hu.1.le n), ← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hu.1.le hu.2)
    simpa using h
  apply Metric.continuous_iff.mpr
  intro x ε hε
  refine ⟨ε / (2 * Real.pi), by positivity, ?_⟩
  intro y hy
  rw [Real.dist_eq] at hy
  rw [dist_eq_norm]
  exact (hl y x).trans_lt ((mul_comm _ _).trans_lt ((lt_div_iff₀ (by positivity :
    0 < 2 * Real.pi)).mp hy))

private noncomputable def ct_scaled (n Z X q a : ℕ) (t : ℝ) : ℂ :=
  ct_F n X (ct_W Z X) ((a : ℝ) / q + t / (X : ℝ)^n) / (X : ℂ)

private theorem ct_scaled_cont (n Z X q a : ℕ) : Continuous (ct_scaled n Z X q a) := by
  unfold ct_scaled
  exact ((ct_cont n X (ct_W Z X)).comp
    (by fun_prop : Continuous fun t : ℝ => (a : ℝ) / q + t / (X : ℝ)^n)).div_const _

private theorem ct_scaled_le (n Z X q a : ℕ) (hX : 1 ≤ X) (t : ℝ) :
    ‖ct_scaled n Z X q a t‖ ≤ (density Z)⁻¹ := by
  unfold ct_scaled ct_F
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast hX : (0 : ℝ) < X)]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _x : Fin X, (density Z)⁻¹ := by
      apply Finset.sum_le_sum
      intro x _
      rw [norm_mul, ct_norm, mul_one, ct_W, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (ct_wt Z _).1]
      exact (ct_wt Z _).2
    _ = _ := by simp [mul_comm]

private theorem ct_powe (A : ℝ) (hA : 0 ≤ A) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z w : ℂ, ‖z‖ ≤ A → ‖w‖ ≤ A →
      ‖z^r - w^r‖ ≤ C * ‖z - w‖ := by
  induction r with
  | zero => exact ⟨1, one_pos, fun z w _ _ => by simp⟩
  | succ r ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨A^r + C*A + 1, by positivity, ?_⟩
    intro z w hz hw
    rw [show z^(r+1)-w^(r+1) = z^r*(z-w) + (z^r-w^r)*w by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, norm_pow]
    calc
      _ ≤ A^r * ‖z-w‖ + C * ‖z-w‖ * A := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz r) (norm_nonneg _))
          (mul_le_mul (h z w hz hw) hw (norm_nonneg _) (by positivity))
      _ ≤ _ := by nlinarith [norm_nonneg (z-w)]

set_option maxHeartbeats 900000 in
private theorem ct_scaled_close (n Z : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X → ∀ q : ℕ, 1 ≤ q → q ≤ ct_Q X →
    ∀ a : ℕ, ∀ t : ℝ, |t| ≤ arcScale X →
      ‖ct_scaled n Z X q a t - complete n Z q a * ct_V n t‖ ≤ K * (arcScale X)^2 / X := by
  let P := (sieveMod Z : ℝ)
  let D := (density Z)⁻¹
  have hP : 0 < P := by unfold P; exact_mod_cast ct_mod_pos Z
  have hD : 0 < D := inv_pos.mpr (ct_density Z)
  refine ⟨P * (D * (2 + 2*Real.pi)) + D * (2*Real.pi), by positivity, ?_⟩
  intro X hX q hq hq' a t ht
  let R := arcScale X
  have hR : 1 ≤ R := ct_Rge X hX
  have hRp : 0 < R := by linarith
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  have hx' : (X : ℂ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
  have hqr : (q : ℝ) ≤ R := (Nat.cast_le.mpr hq').trans
    (Nat.floor_le hRp.le)
  let γ := t / (X : ℝ)^n
  have he : (X : ℝ)^n * γ = t := by unfold γ; field_simp
  have he' : 2 * Real.pi * |γ| * (X : ℝ)^n = 2 * Real.pi * |t| := by
    rw [mul_assoc, ← abs_of_pos (pow_pos hx n), ← abs_mul, mul_comm γ, he]
  have ha := ct_approx n Z q a X hq hX γ
  rw [he, he', Nat.cast_mul] at ha
  unfold ct_scaled
  rw [show ∀ z w : ℂ, z / (X : ℂ) - w = (z - (X : ℂ)*w) / X from
    fun z w => by field_simp, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ hx.le
  rw [show (X : ℂ) * (complete n Z q a * ct_V n t) =
      complete n Z q a * ((X : ℂ) * ct_V n t) by ring]
  apply ha.trans
  calc
    _ ≤ P * R * (D * ((2 + 2*Real.pi)*R)) + D * (2*Real.pi*R^2) := by
      apply add_le_add
      · apply mul_le_mul _ _ (by positivity) (by positivity)
        · exact mul_le_mul_of_nonneg_left hqr hP.le
        · apply mul_le_mul_of_nonneg_left _ hD.le
          rw [add_mul]
          exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left ht (by positivity))
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (ht.trans (by change R ≤ R^2; nlinarith)) (by positivity)) hD.le
    _ = _ := by unfold R; ring

private theorem ct_pow_close (n Z r : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X → ∀ q : ℕ, 1 ≤ q → q ≤ ct_Q X →
    ∀ a : ℕ, ∀ t : ℝ, |t| ≤ arcScale X →
      ‖ct_scaled n Z X q a t ^ r - (complete n Z q a * ct_V n t)^r‖ ≤
        K * (arcScale X)^2 / X := by
  obtain ⟨K,hK,hk⟩ := ct_scaled_close n Z
  obtain ⟨C,hC,hc⟩ := ct_powe _ (inv_pos.mpr (ct_density Z)).le r
  refine ⟨C*K, by positivity, ?_⟩
  intro X hX q hq hq' a t ht
  apply (hc _ _ (ct_scaled_le n Z X q a hX t) (by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ct_normV n t)).trans
      (ct_complete_le n Z q a hq))).trans
  exact (mul_le_mul_of_nonneg_left (hk X hX q hq hq' a t ht) hC.le).trans_eq (by ring)

-- Integration on a single rescaled arc
private theorem ct_window {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (X : ℕ) (f g : ℝ → E) (hf : Continuous f) (hg : Continuous g) (K : ℝ)
    (h : ∀ t : ℝ, |t| ≤ arcScale X → ‖f t - g t‖ ≤ K * (arcScale X)^2 / X) :
    ‖(∫ t in Icc (-(arcScale X)) (arcScale X), f t) -
      ∫ t in Icc (-(arcScale X)) (arcScale X), g t‖ ≤
        (2*K) * (arcScale X)^3 / X := by
  let R := arcScale X
  have hr : 0 ≤ R := by unfold R arcScale; positivity
  rw [← integral_sub hf.integrableOn_Icc hg.integrableOn_Icc,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show -R ≤ R by linarith)]
  have hb : ‖∫ t in (-R)..R, f t - g t‖ ≤ (K * R^2 / X) * |R - -R| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le (show -R ≤ R by linarith)] at ht
    exact h t (abs_le.mpr ⟨ht.1.le,ht.2⟩)
  apply hb.trans_eq
  rw [abs_of_nonneg (by linarith : 0 ≤ R - -R)]
  unfold R
  ring

private theorem ct_local_upper (n : ℕ) : ct_LocalUpper n := by
  let r := arity n - 2
  obtain ⟨K,hK,hk⟩ := ct_pow_close n 0 r
  refine ⟨2*K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with X hX
  intro q hq hq' a _
  let f (t : ℝ) := ‖ct_scaled n 0 X q a t ^ r‖
  let g (t : ℝ) := ‖(complete n 0 q a * ct_V n t)^r‖
  have hf : Continuous f := ((ct_scaled_cont n 0 X q a).pow r).norm
  have hg : Continuous g := ((continuous_const.mul (ct_v_cont n)).pow r).norm
  have hb := ct_window X f g hf hg K (fun t ht =>
    (by rw [Real.norm_eq_abs]; exact (abs_norm_sub_norm_le _ _).trans (hk X hX q hq hq' a t ht)))
  have he : (∫ t in Icc (-(arcScale X)) (arcScale X), f t) = ct_normArc n X q a := by
    simp only [f, ct_scaled, norm_pow, ct_empty, ct_triv, ct_normArc, r]
  have he' : (∫ t in Icc (-(arcScale X)) (arcScale X), g t) = ct_normModel n X q a := by
    simp only [g, norm_pow, norm_mul, mul_pow, integral_const_mul, ct_normModel, ct_H, r]
  rw [he, he', Real.norm_eq_abs] at hb
  rw [add_comm]
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans hb)

private theorem ct_root_tendsto (n : ℕ) (hn : 0 < n) : Tendsto (ct_root n) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop
    (by positivity : 0 < (n : ℝ)⁻¹)).comp tendsto_natCast_atTop_atTop)

private theorem ct_root_close (n : ℕ) (hn : 0 < n) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, 1 ≤ ct_root n L →
      |(L : ℝ) / (ct_root n L : ℝ)^n - 1| ≤ K / (ct_root n L : ℝ) := by
  obtain ⟨K,hK,hk⟩ := ct_powe 2 (by norm_num) n
  refine ⟨K,hK,?_⟩
  intro L hX
  let X := ct_root n L
  let Y := (L : ℝ) ^ ((n : ℝ)⁻¹)
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hx' : 0 < (X : ℝ) := by linarith
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hxy : (X : ℝ) ≤ Y := Nat.floor_le hy
  have hyx : Y < (X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm : 1 ≤ Y / X := (one_le_div hx').mpr hxy
  have hm' : Y / X ≤ 2 := (div_le_iff₀ hx').mpr (by linarith)
  have he : Y^n = (L : ℝ) := by
    unfold Y
    rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ L),
      inv_mul_cancel₀ (by positivity : (n : ℝ) ≠ 0), Real.rpow_one]
  have h' := hk ((Y / X : ℝ) : ℂ) 1
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; exact hm')
    (by simp)
  rw [one_pow, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
    Real.norm_eq_abs, div_pow, he, abs_of_nonneg (sub_nonneg.mpr hm)] at h'
  apply h'.trans
  rw [div_eq_mul_inv K]
  apply mul_le_mul_of_nonneg_left _ hK.le
  rw [sub_le_iff_le_add, div_le_iff₀ hx', add_mul, inv_mul_cancel₀ hx'.ne', one_mul]
  linarith

private theorem ct_char_neg (x : ℝ) : charOne (-x) = conj (charOne x) := by
  simpa only [zero_sub, ct_zero, one_mul] using ct_sub 0 x

private theorem ct_conjV (n : ℕ) (t : ℝ) : ct_V n (-t) = conj (ct_V n t) := by
  unfold ct_V
  simp only [neg_mul, ct_char_neg, integral_conj]

private theorem ct_J_real (n X : ℕ) :
    (∫ t in Icc (-(arcScale X)) (arcScale X), ct_V n t ^ arity n * charOne (-t)) =
      (ct_J n X : ℂ) := by
  let f (t : ℝ) := ct_V n t ^ arity n * charOne (-t)
  let R := arcScale X
  have hf (t : ℝ) : conj (f t) = f (-t) := by
    unfold f
    rw [map_mul, map_pow, ← ct_conjV, ← ct_char_neg]
  let z := ∫ t in Icc (-R) R, f t
  have he : conj z = z := by
    unfold z
    rw [← integral_conj]
    simp_rw [hf]
    have hR : 0 ≤ R := by unfold R arcScale; positivity
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show -R ≤ R by linarith),
      ← intervalIntegral.integral_of_le (show -R ≤ R by linarith),
      intervalIntegral.integral_comp_neg]
    simp
  change z = (z.re : ℂ)
  apply Complex.ext
  · simp
  · have hi := congrArg Complex.im he
    rw [Complex.conj_im] at hi
    rw [Complex.ofReal_im]
    linarith

private noncomputable def ct_factor (n Z L q a : ℕ) : ℂ :=
  complete n Z q a ^ arity n * charOne (-(a : ℝ) * L / q)

private noncomputable def ct_target (n Z L q a : ℕ) (t : ℝ) : ℂ :=
  ct_factor n Z L q a * (ct_V n t ^ arity n * charOne (-t))

private noncomputable def ct_actual (n Z X L q a : ℕ) (t : ℝ) : ℂ :=
  ct_R n Z X L ((a : ℝ)/q + t / (X : ℝ)^n) / (X : ℂ)^arity n

private theorem ct_formula (n Z X L q a : ℕ) (t : ℝ) :
    ct_actual n Z X L q a t = (ct_scaled n Z X q a t ^ arity n *
      charOne (-(t * ((L : ℝ) / (X : ℝ)^n)))) * charOne (-(a : ℝ) * L / q) := by
  unfold ct_actual ct_R ct_scaled
  rw [show -((a : ℝ)/q + t / (X : ℝ)^n) * L =
    -(t * ((L : ℝ) / (X : ℝ)^n)) + -(a : ℝ) * L / q by ring, ct_add, div_pow]
  ring

private theorem ct_target_formula (n Z L q a : ℕ) (t : ℝ) :
    ct_target n Z L q a t = ((complete n Z q a * ct_V n t)^arity n *
      charOne (-t)) * charOne (-(a : ℝ) * L / q) := by
  unfold ct_target ct_factor
  rw [mul_pow]
  ring

set_option maxHeartbeats 900000 in
private theorem ct_real_close (n Z : ℕ) (hn : 0 < n) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, 1 ≤ ct_root n L →
    let X := ct_root n L
    ∀ q : ℕ, 1 ≤ q → q ≤ ct_Q X → ∀ a : ℕ, ∀ t : ℝ, |t| ≤ arcScale X →
      ‖ct_actual n Z X L q a t - ct_target n Z L q a t‖ ≤ K * (arcScale X)^2 / X := by
  obtain ⟨K,hK,hk⟩ := ct_pow_close n Z (arity n)
  obtain ⟨B,hB,hb⟩ := ct_root_close n hn
  let M := (density Z)⁻¹ ^ arity n
  have hm : 0 < M := pow_pos (inv_pos.mpr (ct_density _)) _
  refine ⟨K + M * (2 * Real.pi * B), by positivity, ?_⟩
  intro L hL
  let X := ct_root n L
  dsimp only
  intro q hq hq' a t ht
  let R := arcScale X
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hL
  have hr : 1 ≤ R := ct_Rge X hL
  have ht' : |t| ≤ R^2 := ht.trans (by change R ≤ R^2; nlinarith)
  let p := charOne (-(t * ((L : ℝ) / (X : ℝ)^n)))
  have he : ‖p - charOne (-t)‖ ≤ (2 * Real.pi * B) * R^2 / X := by
    unfold p
    apply (ct_ch_lip _ _).trans
    rw [show -(t * ((L : ℝ) / (X : ℝ)^n)) - -t =
      -t * ((L : ℝ) / (X : ℝ)^n - 1) by ring, abs_mul, abs_neg]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul ht' (hb L hL) (abs_nonneg _) (sq_nonneg _))
      (by positivity : 0 ≤ 2 * Real.pi)).trans_eq (by unfold X; ring)
  let z := (complete n Z q a * ct_V n t)^arity n
  have hz : ‖z‖ ≤ M := by
    unfold z
    rw [norm_pow, norm_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_of_le_one_right (norm_nonneg _) (ct_normV n t)).trans (ct_complete_le n Z q a hq)) _
  rw [ct_formula, ct_target_formula, ← sub_mul, norm_mul, ct_norm, mul_one]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (z * p) _).trans
  change ‖ct_scaled n Z X q a t ^ arity n * p - z * p‖ + ‖z * p - z * charOne (-t)‖ ≤ _
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, show ‖p‖ = 1 from ct_norm _, mul_one]
  exact (add_le_add (hk X hL q hq hq' a t ht)
    (mul_le_mul hz he (norm_nonneg _) hm.le)).trans_eq (by unfold R X; ring)

private theorem ct_local_lower (n : ℕ) (hn : 0 < n) : ct_LocalLower n := by
  intro Z _
  obtain ⟨K,hK,hk⟩ := ct_real_close n Z hn
  refine ⟨2*K, by positivity, ?_⟩
  filter_upwards [(ct_root_tendsto n hn).eventually (eventually_ge_atTop 1)] with L hL
  let X := ct_root n L
  dsimp only
  intro q hq hq' a _
  have hf : Continuous (ct_actual n Z X L q a) := by
    have h₁ := ct_scaled_cont n Z X q a
    have h₂ := ct_ch_cont
    rw [funext (ct_formula n Z X L q a)]
    fun_prop
  have hg : Continuous (ct_target n Z L q a) := by
    have h₁ := ct_v_cont n
    have h₂ := ct_ch_cont
    unfold ct_target
    fun_prop
  have hw := ct_window X _ _ hf hg K (hk L hL q hq hq' a)
  rw [norm_sub_rev] at hw
  have hu := (Complex.re_le_norm _).trans hw
  rw [Complex.sub_re, sub_le_iff_le_add, add_comm] at hu
  unfold ct_target at hu
  rw [integral_const_mul, ct_J_real, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at hu
  exact hu

-- Reduced centers on a shifted fundamental interval
private noncomputable def ct_width (n X : ℕ) := arcScale X / (X : ℝ)^n

private def ct_piece (n X q a : ℕ) :=
  Icc ((a : ℝ)/q - ct_width n X) ((a : ℝ)/q + ct_width n X)

private def ct_block (n X j : ℕ) := ⋃ a ∈ reduced (j+1), ct_piece n X (j+1) a

private theorem ct_thin (n X : ℕ) (hn : 13 ≤ n) (hx : 4 ≤ X) :
    3 * (arcScale X)^2 * ct_width n X < 1 := by
  have h : (4 : ℝ) ≤ X := by exact_mod_cast hx
  have h1 : (1 : ℝ) ≤ X := by linarith
  have h0 : (0 : ℝ) < X := by linarith
  have hc : (arcScale X)^3 ≤ (X : ℝ) := by
    unfold arcScale
    rw [← Real.rpow_mul_natCast h0.le]
    exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num :
      (1/8 : ℝ) * ((3 : ℕ) : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  unfold ct_width
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul, mul_assoc, ← pow_succ]
  exact lt_of_lt_of_le (show 3 * (arcScale X)^3 < (X : ℝ)^2 by nlinarith)
    (pow_le_pow_right₀ h1 (by omega))

private theorem ct_inpiece (n X q a : ℕ) (t : ℝ) :
    t ∈ ct_piece n X q a ↔ |t - (a : ℝ) / q| ≤ ct_width n X := by
  rw [ct_piece, Set.mem_Icc, abs_le]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

private theorem ct_sc (X q : ℕ) (h : q ≤ ct_Q X) : (q : ℝ) ≤ arcScale X :=
  (Nat.cast_le.mpr h).trans (Nat.floor_le (by unfold arcScale; positivity))

private theorem ct_eq_frac (n X q r a b : ℕ) (hX : 4 ≤ X) (hn : 13 ≤ n)
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hq' : q ≤ ct_Q X) (hr' : r ≤ ct_Q X)
    (ha : a ∈ reduced q) (hb : b ∈ reduced r)
    (t : ℝ) (ht : t ∈ ct_piece n X q a) (hu : t ∈ ct_piece n X r b) :
    q = r ∧ a = b := by
  let W := ct_width n X
  let R := arcScale X
  have hw : 0 ≤ W := by unfold W ct_width arcScale; positivity
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hh : |(a : ℝ)/q - (b : ℝ)/r| ≤ 2*W := by
    rw [two_mul]
    apply (abs_sub_le _ t _).trans
    rw [abs_sub_comm _ t]
    exact add_le_add ((ct_inpiece _ _ _ _ _).mp ht) ((ct_inpiece _ _ _ _ _).mp hu)
  have hc : |(a : ℝ)*r - (b : ℝ)*q| < 1 := by
    calc
      _ = |(a : ℝ)/q - (b : ℝ)/r| * ((q : ℝ)*r) := by
        rw [← abs_of_pos (mul_pos hq0 hr0), ← abs_mul]
        congr 1
        field_simp
      _ ≤ 2*W * (R*R) := mul_le_mul hh
        (mul_le_mul (ct_sc X q hq') (ct_sc X r hr') hr0.le (hr0.le.trans (ct_sc X r hr')))
        (by positivity) (by positivity)
      _ ≤ 3*R^2 * W := by
        rw [show 2*W*(R*R) = 2*(R^2*W) by ring, mul_assoc 3]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ < _ := ct_thin n X hn hX
  have he : a*r = b*q := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hc
    have h₃ : a*r < b*q + 1 := by exact_mod_cast (show (a : ℝ)*r < (b : ℝ)*q + 1 by linarith)
    have h₄ : b*q < a*r + 1 := by exact_mod_cast (show (b : ℝ)*q < (a : ℝ)*r + 1 by linarith)
    omega
  have hd : q ∣ r := (Finset.mem_filter.mp ha).2.symm.dvd_of_dvd_mul_left
    (show q ∣ a*r by rw [he]; exact dvd_mul_left _ _)
  have hd' : r ∣ q := (Finset.mem_filter.mp hb).2.symm.dvd_of_dvd_mul_left
    (show r ∣ b*q by rw [← he]; exact dvd_mul_left _ _)
  have eq := Nat.dvd_antisymm hd hd'
  subst r
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq he⟩

private theorem ct_reduce_frac (q a : ℕ) (hq : 1 ≤ q) (ha : a < q) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ q ∧ ∃ b ∈ reduced r, (b : ℝ) / r = (a : ℝ) / q := by
  let g := Nat.gcd a q
  let b := a/g
  let r := q/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a hq
  have hb : b*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hr : r*g = q := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hbr : b < r := lt_of_not_ge (fun h => by
    have hh := Nat.mul_le_mul_right g h
    rw [hr,hb] at hh
    omega)
  refine ⟨r,(Nat.zero_le b).trans_lt hbr,Nat.div_le_self _ _,b,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hbr,Nat.coprime_div_gcd_div_gcd hg⟩,?_⟩
  have hr' : (0 : ℝ) < r := by exact_mod_cast ((Nat.zero_le b).trans_lt hbr)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  apply (div_eq_div_iff hr'.ne' hq'.ne').mpr
  exact_mod_cast (show b*q = a*r by rw [← hb, ← hr]; ring)

set_option maxHeartbeats 900000 in
private theorem ct_cover (n X : ℕ) (hn : 13 ≤ n) (hx : 4 ≤ X) :
    Icc (-(2 * ct_width n X)) (-(2 * ct_width n X)+1) ∩ {t | Major n X t} =
      ⋃ j ∈ Finset.range (ct_Q X), ct_block n X j := by
  let W := ct_width n X
  let R := arcScale X
  have hw : 0 ≤ W := by unfold W ct_width arcScale; positivity
  have hR : 1 ≤ R := ct_Rge X (by omega)
  have hw' : 0 < W := by
    unfold W ct_width arcScale
    positivity
  have hsmall (q : ℕ) (hq : q ≤ ct_Q X) : 3*W*q < 1 := by
    have h : (q : ℝ) ≤ R^2 := (ct_sc X q hq).trans (by change R ≤ R^2; nlinarith)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 3*W))
      ((show 3*W*R^2 = 3*R^2*W by ring).trans_lt (ct_thin n X hn hx))
  ext t
  constructor
  · rintro ⟨⟨hl,hu⟩,q,hq,hqR,u,hu'⟩
    change - (2*W) ≤ t at hl
    change t ≤ -(2*W)+1 at hu
    have hq' : q ≤ ct_Q X := Nat.le_floor hqR
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    obtain ⟨h₁,h₂⟩ := abs_le.mp (show |t - (u : ℝ)/q| ≤ W from hu')
    have hu0 : (-1 : ℤ) < u := by
      have h₃ := (le_div_iff₀ hq0).mp (show -(3*W) ≤ (u : ℝ)/q by linarith)
      exact_mod_cast (show (-1 : ℝ) < u by linarith [hsmall q hq'])
    have huq : u < (q : ℤ) := by
      have h₃ := (div_lt_iff₀ hq0).mp (show (u : ℝ)/q < 1 by linarith)
      exact_mod_cast (show (u : ℝ) < q by linarith)
    obtain ⟨r,hr,hrq,b,hb,he⟩ := ct_reduce_frac q u.toNat hq (by omega)
    have hj : r-1 ∈ Finset.range (ct_Q X) := Finset.mem_range.mpr (by omega)
    refine mem_iUnion₂.mpr ⟨r-1,hj,mem_iUnion₂.mpr ⟨b,?_,?_⟩⟩
    · rwa [Nat.sub_add_cancel hr]
    · rw [Nat.sub_add_cancel hr, ct_inpiece, he,
        show (u.toNat : ℝ) = (u : ℝ) by exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ u by omega))]
      exact hu'
  · intro ht
    obtain ⟨j,hj,ht⟩ := mem_iUnion₂.mp ht
    obtain ⟨a,ha,ht⟩ := mem_iUnion₂.mp ht
    let q := j+1
    have hq : q ≤ ct_Q X := Finset.mem_range.mp hj
    have hq0 : (0 : ℝ) < q := by unfold q; positivity
    have hat : |t - (a : ℝ)/q| ≤ W := (ct_inpiece _ _ _ _ _).mp ht
    have ha' : (a : ℝ)+1 ≤ q := by
      exact_mod_cast (show a + 1 ≤ q from Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
    have hup : (a : ℝ)/q ≤ 1-3*W := (div_le_iff₀ hq0).mpr (by linarith [hsmall q hq])
    refine ⟨?_,q,Nat.succ_pos j,ct_sc X q hq,(a : ℤ),?_⟩
    · obtain ⟨h₁,h₂⟩ := abs_le.mp hat
      have hlow : 0 ≤ (a : ℝ)/q := by positivity
      change -(2*W) ≤ t ∧ t ≤ -(2*W)+1
      constructor <;> linarith
    · rw [Int.cast_natCast]
      exact hat

-- Integration over the disjoint arcs
private theorem ct_disj (n X : ℕ) (hn : 13 ≤ n) (hx : 4 ≤ X)
    (j k a b : ℕ) (hj : j ∈ Finset.range (ct_Q X)) (hk : k ∈ Finset.range (ct_Q X))
    (ha : a ∈ reduced (j+1)) (hb : b ∈ reduced (k+1)) (hne : j ≠ k ∨ a ≠ b) :
    Disjoint (ct_piece n X (j+1) a) (ct_piece n X (k+1) b) := by
  apply Set.disjoint_left.mpr
  intro t ht hu
  obtain ⟨he,he'⟩ := ct_eq_frac n X _ _ _ _ hx hn (Nat.succ_pos j) (Nat.succ_pos k)
    (Finset.mem_range.mp hj) (Finset.mem_range.mp hk) ha hb t ht hu
  exact hne.elim (fun h => h (Nat.succ.inj he)) (fun h => h he')

private theorem ct_compact (s : Finset ℕ) (A : ℕ → Set ℝ)
    (hc : ∀ j ∈ s, IsCompact (A j)) : IsCompact (⋃ j ∈ s, A j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have he : (⋃ k ∈ insert j s, A k) = A j ∪ ⋃ k ∈ s, A k := by ext; simp
    rw [he]
    exact (hc _ (Finset.mem_insert_self _ _)).union
      (ih fun k h => hc k (Finset.mem_insert_of_mem h))

private theorem ct_integral_union {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) (hf : Continuous f) (s : Finset ℕ) (A : ℕ → Set ℝ)
    (hc : ∀ j ∈ s, IsCompact (A j))
    (hd : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → Disjoint (A j) (A k)) :
    (∫ t in ⋃ j ∈ s, A j, f t) = ∑ j ∈ s, ∫ t in A j, f t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hc' (k) (hk : k ∈ s) := hc k (Finset.mem_insert_of_mem hk)
    have hcs : IsCompact (⋃ k ∈ s, A k) := by
      exact ct_compact s A hc'
    have hcj := hc _ (Finset.mem_insert_self _ _)
    have hdis : Disjoint (A j) (⋃ k ∈ s, A k) := by
      apply Set.disjoint_left.mpr
      intro t ht hu
      obtain ⟨k,hk,hkt⟩ := mem_iUnion₂.mp hu
      have hne : j ≠ k := by rintro rfl; exact hj hk
      exact Set.disjoint_left.mp
        (hd _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem hk) hne) ht hkt
    have he : (⋃ k ∈ insert j s, A k) = A j ∪ ⋃ k ∈ s, A k := by ext; simp
    rw [he, setIntegral_union hdis hcs.measurableSet (hf.continuousOn.integrableOn_compact hcj)
      (hf.continuousOn.integrableOn_compact hcs), Finset.sum_insert hj, ih hc']
    exact fun k hk l hl => hd k (Finset.mem_insert_of_mem hk) l (Finset.mem_insert_of_mem hl)

private theorem ct_period_set (n X : ℕ) (a : ℝ) : Major n X (a + 1) ↔ Major n X a := by
  constructor
  · rintro ⟨q,hq,hq',u,h⟩
    refine ⟨q,hq,hq',u-q,?_⟩
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    rw [show a - (((u - q : ℤ) : ℝ) / q) = a + 1 - (u : ℝ)/q by
      push_cast; field_simp; ring]
    exact h
  · rintro ⟨q,hq,hq',u,h⟩
    refine ⟨q,hq,hq',u+q,?_⟩
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    rw [show a+1 - (((u + q : ℤ) : ℝ) / q) = a - (u : ℝ)/q by
      push_cast; field_simp; ring]
    exact h

private theorem ct_shifted {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n X : ℕ) (f : ℝ → E) (hp : Function.Periodic f 1) (b : ℝ) :
    (∫ t in ct_M n X, f t) = ∫ t in Icc b (b+1) ∩ {t | Major n X t}, f t := by
  classical
  let M := {t | Major n X t}
  have hm : MeasurableSet M := ct_meas_all n X
  have hper : Function.Periodic (M.indicator f) 1 := by
    intro x
    have h : x + 1 ∈ M ↔ x ∈ M := ct_period_set n X x
    simp only [Set.indicator, h, hp x]
  have he := hper.intervalIntegral_add_eq 0 b
  rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 0 + 1),
    intervalIntegral.integral_of_le (by linarith : b ≤ b + 1),
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator hm, setIntegral_indicator hm, zero_add] at he
  exact he

private theorem ct_decomp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n X : ℕ) (hn : 13 ≤ n) (hx : 4 ≤ X)
    (f : ℝ → E) (hf : Continuous f) (hp : Function.Periodic f 1) :
    (∫ t in ct_M n X, f t) =
      ∑ j ∈ Finset.range (ct_Q X), ∑ a ∈ reduced (j+1),
        ∫ t in ct_piece n X (j+1) a, f t := by
  rw [ct_shifted n X f hp (-(2 * ct_width n X)), ct_cover n X hn hx]
  have hc (j : ℕ) (_ : j ∈ Finset.range (ct_Q X)) : IsCompact (ct_block n X j) := by
    unfold ct_block
    exact ct_compact _ (ct_piece n X (j+1)) (fun _ _ => isCompact_Icc)
  have hd (j) (hj : j ∈ Finset.range (ct_Q X)) (k) (hk : k ∈ Finset.range (ct_Q X))
      (hne : j ≠ k) : Disjoint (ct_block n X j) (ct_block n X k) := by
    apply Set.disjoint_left.mpr
    intro t ht hu
    obtain ⟨a,ha,hta⟩ := mem_iUnion₂.mp ht
    obtain ⟨b,hb,htb⟩ := mem_iUnion₂.mp hu
    exact Set.disjoint_left.mp (ct_disj n X hn hx j k a b hj hk ha hb (.inl hne)) hta htb
  rw [ct_integral_union f hf _ _ hc hd]
  apply Finset.sum_congr rfl
  intro j hj
  exact ct_integral_union f hf (reduced (j+1)) (ct_piece n X (j+1))
    (fun a _ => isCompact_Icc)
    (fun a ha b hb hne => ct_disj n X hn hx j j a b hj hj ha hb (.inr hne))

private theorem ct_rescale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n X q a : ℕ) (hX : 1 ≤ X) (f : ℝ → E) :
    (∫ t in ct_piece n X q a, f t) = ((X : ℝ)^n)⁻¹ •
      ∫ u in Icc (-(arcScale X)) (arcScale X), f ((a : ℝ)/q + u/(X : ℝ)^n) := by
  let c := (a : ℝ)/q
  let T := (X : ℝ)^n
  let R := arcScale X
  let W := ct_width n X
  have ht : 0 < T := by unfold T; positivity
  have hr : 0 ≤ R := by unfold R arcScale; positivity
  have hw : 0 ≤ W := div_nonneg hr ht.le
  let g (u : ℝ) := f (c + u/T)
  have h (y : ℝ) : f (c + y) = g (T*y) := by
    unfold g
    rw [show T*y/T = y by field_simp]
  change (∫ t in Icc (c-W) (c+W), f t) = T⁻¹ • ∫ u in Icc (-R) R, g u
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : c-W ≤ c+W),
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    sub_eq_add_neg, ← intervalIntegral.integral_comp_add_left f c]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_mul_left g ht.ne', mul_neg,
    show T*W = R by change T*(R/T) = R; field_simp]

private theorem ct_periodF (n X : ℕ) (w : Fin X → ℂ) : Function.Periodic (ct_F n X w) 1 := by
  intro t
  unfold ct_F
  apply Finset.sum_congr rfl
  intro i _
  rw [add_mul, one_mul, ct_add, (ct_iff ((((i.val+1)^n : ℕ) : ℝ))).mpr ⟨((i.val+1)^n : ℕ), by push_cast; rfl⟩,
    mul_one]

set_option maxHeartbeats 900000 in
private theorem ct_partition (n : ℕ) (hn : 13 ≤ n) : ct_Partition n := by
  unfold ct_Partition
  filter_upwards [eventually_ge_atTop 4] with X hx
  have hX : 1 ≤ X := by omega
  have hpos : 0 < (X : ℝ) := by exact_mod_cast hX
  have hr := (ct_gap n (arity n - 2) hn le_rfl).1
  have he (r : ℕ) (h : n ≤ r) : (X : ℝ) ^ r = (X : ℝ)^n * (X : ℝ)^(r-n) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  constructor
  · let f (t : ℝ) := ‖twistSum n X t 0‖ ^ (arity n - 2)
    have hf : Continuous f := by
      unfold f
      simp_rw [← ct_triv]
      exact (ct_cont _ _ _).norm.pow _
    have hp : Function.Periodic f 1 := by
      intro t
      unfold f
      rw [← ct_triv, ← ct_triv, ct_periodF n X _ t]
    rw [ct_decomp n X hn hx f hf hp, ct_sumArcs, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [ct_rescale _ _ _ _ hX, ct_normArc, smul_eq_mul]
    simp only [f, norm_div, Complex.norm_natCast, div_pow, integral_div]
    rw [he _ hr]
    field_simp
  · intro Z L
    have hf : Continuous (ct_R n Z X L) := by
      unfold ct_R
      have := ct_ch_cont
      exact ((ct_cont _ _ _).pow _).mul (by fun_prop)
    have hp : Function.Periodic (ct_R n Z X L) 1 := by
      intro t
      unfold ct_R
      rw [ct_periodF _ _ _ t, neg_add, add_mul, ct_add,
        (ct_iff (-(1 : ℝ) * L)).mpr ⟨-(L : ℤ), by push_cast; ring⟩, mul_one]
    rw [ct_decomp n X hn hx _ hf hp, ct_sumArcs, Complex.re_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.re_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [ct_rescale _ _ _ _ hX, ct_realArc, integral_div, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.div_ofReal_re,
      he (arity n) (by omega)]
    field_simp

-- Decay of the continuous factor by integration by parts
private theorem ct_dphase (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun u : ℝ => charOne (t*u^n))
      (charOne (t*x^n) * ((2 * (Real.pi : ℂ) * t * n * Complex.I) * (x : ℂ)^(n-1))) x := by
  have h : HasDerivAt (fun u : ℝ => 2 * Real.pi * (t * u^n))
      (2 * Real.pi * (t * ((n : ℝ) * x^(n-1) * 1))) x :=
    (((hasDerivAt_id' x).pow n).const_mul t).const_mul (2 * Real.pi)
  have he : (2 * (Real.pi : ℂ) * t * n * Complex.I) * (x : ℂ)^(n-1) =
      ((2 * Real.pi * (t * ((n : ℝ) * x^(n-1) * 1)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he]
  exact (h.ofReal_comp.mul_const Complex.I).cexp

set_option maxHeartbeats 900000 in
private theorem ct_tail (n : ℕ) (hn : 13 ≤ n) (t b : ℝ) (hb : 0 < b) (hb' : b ≤ 1) :
    ‖∫ u in b..1, charOne (t*u^n)‖ * |t| ≤ 2 * (b^(n-1))⁻¹ := by
  let f (u : ℝ) := charOne (t*u^n)
  let c : ℂ := 2 * (Real.pi : ℂ) * t * n * Complex.I
  let h (u : ℝ) := (u^(n-1))⁻¹
  let d (u : ℝ) := -(((n-1 : ℕ) : ℝ) * u^(n-1-1))/(u^(n-1))^2
  let F (u : ℝ) := f u * ((h u : ℝ) : ℂ)
  have hpos (u : ℝ) (hu : u ∈ (Set.uIcc b (1 : ℝ))) : 0 < u := by
    rw [uIcc_of_le hb'] at hu
    exact hb.trans_le hu.1
  have hd (u : ℝ) (hu : u ∈ (Set.uIcc b (1 : ℝ))) : HasDerivAt h (d u) u := by
    have hu' := hpos u hu
    have hp : HasDerivAt (fun x : ℝ => x^(n-1))
        (((n-1 : ℕ) : ℝ) * u^(n-1-1) * 1) u := (hasDerivAt_id' u).pow (n-1)
    have hinv := hp.inv (pow_pos hu' (n-1)).ne'
    rw [mul_one] at hinv
    exact hinv
  have hf : Continuous f := ct_ch_cont.comp (by fun_prop : Continuous fun u : ℝ => t*u^n)
  have hc : ContinuousOn d (Set.uIcc b (1 : ℝ)) := by
    unfold d
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    have := hpos x hx
    positivity
  have hneg (u : ℝ) (hu : u ∈ (Set.uIcc b (1 : ℝ))) : d u ≤ 0 := by
    have := hpos u hu
    unfold d
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have hF (u : ℝ) (hu : u ∈ (Set.uIcc b (1 : ℝ))) :
      HasDerivAt F (f u * c + f u * (d u : ℂ)) u := by
    have hu' := hpos u hu
    have hh : HasDerivAt (fun y => ((h y : ℝ) : ℂ)) (d u : ℂ) u := by
      simpa using (hd u hu).ofReal_comp
    have he : ((u : ℂ)^(n-1)) * (h u : ℂ) = 1 := by
      unfold h
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity),
        Complex.ofReal_one]
    have hdf : HasDerivAt f (f u * (c * (u : ℂ)^(n-1))) u := ct_dphase n t u
    have hmul : f u * c + f u * (d u : ℂ) =
        (f u * (c * (u : ℂ)^(n-1))) * (h u : ℂ) + f u * (d u : ℂ) := by
      rw [mul_assoc (f u) _ (h u : ℂ), mul_assoc c, he, mul_one]
    rw [hmul]
    first | exact hdf.mul hh | rw [add_comm]; exact hdf.mul hh
  have hi : IntervalIntegrable (fun u => f u * (d u : ℂ)) volume b 1 :=
    (hf.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hc)).intervalIntegrable
  have hfc : IntervalIntegrable (fun u => f u * c) volume b 1 :=
    (hf.mul continuous_const).intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hfc.add hi)
  rw [intervalIntegral.integral_add hfc hi, intervalIntegral.integral_mul_const] at he
  have herr : ‖∫ u in b..1, f u * (d u : ℂ)‖ ≤ h b - h 1 := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    rw [← neg_sub, ← hh, ← intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_of_le hb', intervalIntegral.integral_of_le hb']
    apply (norm_integral_le_integral_norm _).trans
    have heq (u : ℝ) (hu : u ∈ Ioc b 1) : ‖f u * (d u : ℂ)‖ = - d u := by
      have hmem : u ∈ (Set.uIcc b (1 : ℝ)) := by
        rw [uIcc_of_le hb']
        exact ⟨hu.1.le,hu.2⟩
      rw [norm_mul, show ‖f u‖ = 1 from ct_norm _, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (hneg u hmem)]
    exact le_of_eq (setIntegral_congr_fun measurableSet_Ioc heq)
  have hFc (u : ℝ) (hu : 0 < u) : ‖F u‖ = h u := by
    rw [show F u = f u * (h u : ℂ) from rfl, norm_mul, show ‖f u‖ = 1 from ct_norm _,
      one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold h; positivity)]
  have hcc : |t| ≤ ‖c‖ := by
    have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    simp only [c, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_natCast, Complex.norm_ofNat]
    exact (le_mul_of_one_le_left (abs_nonneg t) hπ).trans
      (le_mul_of_one_le_right (by positivity) hn')
  calc
    _ ≤ ‖(∫ u in b..1, f u) * c‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hcc (norm_nonneg _)
    _ ≤ ‖F 1 - F b‖ + ‖∫ u in b..1, f u * (d u : ℂ)‖ := by
      rw [eq_sub_of_add_eq he]
      exact norm_sub_le _ _
    _ ≤ (h 1 + h b) + (h b - h 1) := by
      apply add_le_add _ herr
      apply (norm_sub_le _ _).trans
      rw [hFc 1 one_pos, hFc b hb]
    _ = _ := by change _ = 2 * h b; ring

private theorem ct_decay (n : ℕ) (hn : 13 ≤ n) (t : ℝ) (ht : 1 ≤ |t|) :
    ‖ct_V n t‖ ^ (2*n) * t^2 ≤ (3 : ℝ) ^ (2*n) := by
  let b := (|t|⁻¹) ^ ((n : ℝ)⁻¹)
  have ht' : 0 < |t| := by linarith
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := Real.rpow_le_one (by positivity)
    (inv_le_one_of_one_le₀ ht) (by positivity)
  have he : b^n * |t| = 1 := by
    unfold b
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ |t|⁻¹), inv_mul_cancel₀
      (by positivity : (n : ℝ) ≠ 0), Real.rpow_one, inv_mul_cancel₀ ht'.ne']
  have hu : ‖∫ u in b..1, charOne (t*u^n)‖ ≤ 2*b := by
    apply le_of_mul_le_mul_right _ ht'
    apply (ct_tail n hn t b hb hb').trans_eq
    have hpow : b^(n-1) * b = b^n := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    field_simp
    nlinarith [show b^(n-1) * b * |t| = 1 by rw [hpow, he]]
  have hl : ‖∫ u in (0 : ℝ)..b, charOne (t*u^n)‖ ≤ b := by
    have h : ‖∫ u in (0 : ℝ)..b, charOne (t*u^n)‖ ≤ 1 * |b - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun _ _ => (ct_norm _).le)
    simpa [abs_of_pos hb] using h
  have hv : ‖ct_V n t‖ ≤ 3*b := by
    have hf : Continuous (fun u : ℝ => charOne (t*u^n)) :=
      ct_ch_cont.comp (by fun_prop : Continuous fun u : ℝ => t*u^n)
    unfold ct_V
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 b)
        (hf.intervalIntegrable b 1)]
    exact (norm_add_le _ _).trans ((add_le_add hl hu).trans_eq (by ring))
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hv (2*n))
    (sq_nonneg t)).trans_eq
  rw [mul_pow, mul_assoc, Nat.mul_comm 2 n, pow_mul b, ← sq_abs t, ← mul_pow, he, one_pow,
    mul_one]

private theorem ct_int_norm (n r : ℕ) (hn : 13 ≤ n) (hr : 2*n ≤ r) :
    Integrable (fun t => ‖ct_V n t‖ ^ r) := by
  let C : ℝ := 2 * (3:ℝ)^(2*n)
  have hC : 0 ≤ C := by unfold C; positivity
  have hi : Integrable (fun t : ℝ => C * (1 + t^2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul C
  apply hi.mono' ((ct_v_cont n).norm.pow r).aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  change ‖‖ct_V n t‖ ^ r‖ ≤ C * (1 + t^2)⁻¹
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg (ct_V n t)) r), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), mul_add, mul_one]
  have h1 : ‖ct_V n t‖^r ≤ 1 := pow_le_one₀ (norm_nonneg _) (ct_normV n t)
  have h2 : 1 ≤ (3:ℝ)^(2*n) := one_le_pow₀ (by norm_num)
  unfold C
  by_cases h : 1 ≤ |t|
  · have h3 := (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (norm_nonneg _) (ct_normV n t) hr) (sq_nonneg t)).trans
      (ct_decay n hn t h)
    linarith
  · have ht : t^2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (le_of_not_ge h)
    linarith [mul_le_mul h1 ht (sq_nonneg _) (by norm_num)]

-- Positivity by averaging over differences of frequencies
private noncomputable def ct_freq (n k : ℕ) (x t : ℝ) :=
  ct_V n t ^ k * charOne (-(t*x))

private noncomputable def ct_mu (U : ℝ) : Measure ℝ := volume.restrict (Icc 0 U)

private theorem ct_finite (U : ℝ) : IsFiniteMeasure (ct_mu U) := by
  unfold ct_mu
  infer_instance

local instance ct_finite_inst (U : ℝ) : IsFiniteMeasure (ct_mu U) := ct_finite U

private noncomputable def ct_shift (U : ℝ) (p : ℝ × ℝ) := p.2 - p.1*U

private noncomputable def ct_K (n k : ℕ) (U x : ℝ) : ℂ :=
  ∫ p, ct_freq n k x (ct_shift U p) ∂((ct_mu 1).prod (ct_mu U))

private theorem ct_freq_bound (n k : ℕ) (x t : ℝ) : ‖ct_freq n k x t‖ ≤ 1 := by
  rw [ct_freq, norm_mul, ct_norm, mul_one, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (ct_normV n t)

private theorem ct_cf (n k : ℕ) : Continuous (fun p : ℝ × ℝ => ct_freq n k p.1 p.2) := by
  unfold ct_freq
  have hv := ct_v_cont n
  have hc := ct_ch_cont
  fun_prop

private theorem ct_K_split (n k : ℕ) (U x : ℝ) :
    ct_K n k U x =
      ∫ u in Icc (0 : ℝ) 1, ∫ v in Icc (0 : ℝ) U, ct_freq n k x (v-u*U) := by
  have h : Integrable (fun p => ct_freq n k x (ct_shift U p)) ((ct_mu 1).prod (ct_mu U)) := by
    apply (integrable_const (1 : ℝ)).mono'
    · exact ((ct_cf n k).comp (by unfold ct_shift; fun_prop :
        Continuous fun p => (x,ct_shift U p))).aestronglyMeasurable
    · exact Eventually.of_forall fun _ => ct_freq_bound _ _ _ _
  exact integral_prod _ h

set_option maxHeartbeats 900000 in
private theorem ct_rec (n k : ℕ) (U x : ℝ) :
    IntegrableOn (fun u : ℝ => (ct_K n k U (x-u^n)).re) (Icc (0 : ℝ) 1) ∧
      (ct_K n (k+1) U x).re = ∫ u in Icc (0 : ℝ) 1, (ct_K n k U (x-u^n)).re := by
  let μ := (ct_mu 1).prod (ct_mu U)
  let F (u : ℝ) (p : ℝ × ℝ) := ct_freq n k (x-u^n) (ct_shift U p)
  have h : Integrable (Function.uncurry F) ((ct_mu 1).prod μ) := by
    apply (integrable_const (1 : ℝ)).mono'
    · exact ((ct_cf n k).comp (by unfold ct_shift; fun_prop :
        Continuous fun z : ℝ × ℝ × ℝ => (x-z.1^n,ct_shift U z.2))).aestronglyMeasurable
    · exact Eventually.of_forall fun _ => ct_freq_bound _ _ _ _
  have hu : Integrable (fun u : ℝ => ct_K n k U (x-u^n)) (ct_mu 1) :=
    h.integral_prod_left
  refine ⟨hu.re, ?_⟩
  have he (p : ℝ × ℝ) :
      (∫ u, F u p ∂ct_mu 1) = ct_freq n (k+1) x (ct_shift U p) := by
    let t := ct_shift U p
    have hF (u : ℝ) : F u p = ct_freq n k x t * charOne (t*u^n) := by
      change ct_V n t ^ k * charOne (-(t*(x-u^n))) =
        ct_V n t ^ k * charOne (-(t*x)) * _
      rw [mul_assoc, ← ct_add, show -(t*(x-u^n)) = -(t*x)+t*u^n by ring]
    simp_rw [hF]
    rw [integral_const_mul]
    change (ct_V n t ^ k * charOne (-(t*x))) * ct_V n t =
      ct_V n t ^ (k+1) * charOne (-(t*x))
    ring
  refine Eq.trans (b := (∫ u, ct_K n k U (x-u^n) ∂ct_mu 1).re) ?_ ?_
  · apply congrArg Complex.re
    change (∫ p, ct_freq n (k+1) x (ct_shift U p) ∂μ) =
      ∫ u, ∫ p, F u p ∂μ ∂ct_mu 1
    rw [integral_integral_swap h]
    simp_rw [he]
  · exact (integral_re hu).symm

private noncomputable def ct_box (U x : ℝ) : ℂ :=
  ∫ v in Icc (0 : ℝ) U, charOne (-(v*x))

private theorem ct_K_zero (n : ℕ) (U x : ℝ) (hu : 0 < U) :
    (ct_K n 0 U x).re = U⁻¹ * ‖ct_box U x‖ ^ 2 := by
  have hh (u v : ℝ) : ct_freq n 0 x (v-u*U) =
      conj (charOne (-(U*u*x))) * charOne (-(v*x)) := by
    rw [ct_freq, pow_zero, one_mul, ← ct_char_neg, ← ct_add]
    congr 1
    ring
  have hr : (∫ u in Icc (0 : ℝ) 1, charOne (-(U*u*x))) = U⁻¹ • ct_box U x := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_comp_mul_left (fun y => charOne (-(y*x))) hu.ne',
      mul_zero, mul_one, intervalIntegral.integral_of_le hu.le, ct_box, integral_Icc_eq_integral_Ioc]
  rw [ct_K_split]
  simp_rw [hh, integral_const_mul]
  rw [integral_mul_const, integral_conj, hr, Complex.real_smul, map_mul, Complex.conj_ofReal,
    mul_assoc]
  change ((U⁻¹ : ℝ) * (conj (ct_box U x) * ct_box U x) : ℂ).re = _
  rw [mul_comm (conj _), Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private theorem ct_K_pos (n k : ℕ) (U : ℝ) (hu : 0 < U) (x : ℝ) :
    0 ≤ (ct_K n k U x).re := by
  induction k generalizing x with
  | zero => rw [ct_K_zero n U x hu]; positivity
  | succ k ih =>
    rw [(ct_rec n k U x).2]
    exact integral_nonneg fun _ => ih _

private theorem ct_zero_large (n : ℕ) (U x : ℝ) (hu : 0 < U)
    (hx : 2 * Real.pi * U * |x| ≤ 1 / 2) : U / 4 ≤ (ct_K n 0 U x).re := by
  have hc : Continuous (fun v : ℝ => charOne (-(v*x))) := by
    have := ct_ch_cont
    fun_prop
  have he : ‖ct_box U x - (U : ℂ)‖ ≤ U/2 := by
    have hconst : (∫ _v in (0 : ℝ)..U, (1 : ℂ)) = (U : ℂ) := by
      rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    rw [ct_box, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu.le,
      ← hconst, ← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const]
    have h : ‖∫ v in (0 : ℝ)..U, charOne (-(v*x))-1‖ ≤ 1/2 * |U-0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro v hv
      rw [uIoc_of_le hu.le] at hv
      have hl := ct_ch_lip (-(v*x)) 0
      rw [ct_zero, sub_zero, abs_neg, abs_mul, abs_of_nonneg hv.1.le, ← mul_assoc] at hl
      exact hl.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv.2 (by positivity)) (abs_nonneg x)).trans hx)
    simpa [abs_of_pos hu, div_eq_mul_inv, mul_comm] using h
  have hl : U/2 ≤ ‖ct_box U x‖ := by
    have h := norm_sub_norm_le (U : ℂ) (ct_box U x)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu, norm_sub_rev] at h
    linarith
  rw [ct_K_zero n U x hu, inv_mul_eq_div, le_div_iff₀ hu]
  nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ U/2) hl 2]

private theorem ct_lower_interval (n k : ℕ) (U x a b B : ℝ) (hU : 0 < U)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (h : ∀ u ∈ Icc a b, B ≤ (ct_K n k U (x-u^n)).re) :
    (b-a)*B ≤ (ct_K n (k+1) U x).re := by
  obtain ⟨hi,he⟩ := ct_rec n k U x
  rw [he]
  have hs : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  calc
    _ = ∫ _u in Icc a b, B := by
      rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul]
    _ ≤ ∫ u in Icc a b, (ct_K n k U (x-u^n)).re :=
      setIntegral_mono_on (by exact continuous_const.integrableOn_Icc)
        (hi.mono_set hs) measurableSet_Icc h
    _ ≤ _ := setIntegral_mono_set hi
      (Eventually.of_forall (fun _ => ct_K_pos n k U hU _)) (Eventually.of_forall hs)

set_option maxHeartbeats 900000 in
private theorem ct_pos_one (n : ℕ) (hn : 0 < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : ℝ, 1 ≤ U → ∀ x : ℝ, x ∈ Icc (1/2 : ℝ) 1 →
      c ≤ (ct_K n 1 U x).re := by
  obtain ⟨A,hA,hpow⟩ := ct_powe 1 zero_le_one n
  let d := (4 * Real.pi * A + 2)⁻¹
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1/2 := by
    unfold d
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by have := Real.pi_pos; nlinarith)
  refine ⟨d/4,by positivity,?_⟩
  intro U hU x hx
  obtain ⟨hx,hx'⟩ := hx
  have hU0 : 0 < U := by linarith
  have hx0 : 0 < x := by linarith
  let y := x ^ ((n : ℝ)⁻¹)
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : y ≤ 1 := Real.rpow_le_one hx0.le hx' (by positivity)
  have hxy : y^n = x := by
    unfold y
    rw [← Real.rpow_mul_natCast hx0.le, inv_mul_cancel₀ (by positivity : (n : ℝ) ≠ 0),
      Real.rpow_one]
  have hy2 : 1/2 ≤ y := by
    have h := pow_le_pow_of_le_one hy hy' (show 1 ≤ n by omega)
    rw [pow_one, hxy] at h
    exact hx.trans h
  have ha : 0 ≤ y - d/U := sub_nonneg.mpr
    ((div_le_self hd.le hU).trans (hd'.trans hy2))
  rw [show d/4 = (y - (y - d/U)) * (U/4) by field_simp; ring]
  apply ct_lower_interval n 0 U x _ _ _ hU0 ha hy' (sub_le_self _ (by positivity))
  intro u hu
  have hu0 := ha.trans hu.1
  have hu1 := hu.2.trans hy'
  have h := hpow (y : ℂ) (u : ℂ)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy]; exact hy')
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]; exact hu1)
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
    Real.norm_eq_abs, hxy, abs_of_nonneg (sub_nonneg.mpr hu.2)] at h
  apply ct_zero_large n U _ hU0
  calc
    _ ≤ 2 * Real.pi * U * (A * (d/U)) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
        (by linarith [hu.1]) hA.le)) (by positivity)
    _ = (4 * Real.pi * A) * d / 2 := by field_simp; ring
    _ ≤ 1/2 := by
      have hle : 4 * Real.pi * A * d ≤ 1 := by
        unfold d
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        linarith
      linarith

private theorem ct_K_large (n : ℕ) (hn : 0 < n) (m : ℕ) (hm : 1 ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : ℝ, 1 ≤ U → c ≤ (ct_K n m U 1).re := by
  obtain ⟨c,hc,h⟩ := ct_pos_one n hn
  let d := 1 / (2 * (m : ℝ))
  have hd : 0 < d := by unfold d; positivity
  have hdm : (m : ℝ)*d = 1/2 := by unfold d; field_simp
  have hd1 : d ≤ 1 := by
    have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hh (k : ℕ) (U : ℝ) (hU : 1 ≤ U) (x : ℝ) (hx : 1/2 + (k : ℝ)*d ≤ x)
      (hx' : x ≤ 1) : d^k*c ≤ (ct_K n (k+1) U x).re := by
    induction k generalizing x with
    | zero =>
      simp only [pow_zero, one_mul]
      exact h U hU x ⟨by simpa using hx,hx'⟩
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      conv_lhs => lhs; rw [← sub_zero d]
      apply ct_lower_interval n (k+1) U x 0 d _ (by linarith) le_rfl hd1 hd.le
      intro u hu
      have hu1 := hu.2.trans hd1
      have hpow : u^n ≤ d := (pow_le_pow_of_le_one hu.1 hu1 hn).trans (by simpa using hu.2)
      push_cast at hx
      simpa using ih (x-u^n) (by linarith) (by have := pow_nonneg hu.1 n; linarith)
  refine ⟨d^(m-1)*c, by positivity, ?_⟩
  intro U hU
  have hle : ((m-1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
  have hi := hh (m-1) U hU 1 (by linarith [mul_le_mul_of_nonneg_right hle hd.le]) le_rfl
  rwa [Nat.sub_add_cancel hm] at hi

-- Passage from growing frequency intervals to the full integral
private theorem ct_window_limit (f : ℝ → ℂ) (hi : Integrable f) (A B : ℝ)
    (ha : 0 < A) (hb : 0 < B) :
    Tendsto (fun X : ℕ => ∫ t in Icc (-(arcScale X * A)) (arcScale X * B), f t)
      atTop (𝓝 (∫ t, f t)) := by
  classical
  let s (X : ℕ) := Icc (-(arcScale X * A)) (arcScale X * B)
  have ht : Tendsto arcScale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/8)).comp tendsto_natCast_atTop_atTop
  have he (X : ℕ) :
      (∫ t in Icc (-(arcScale X * A)) (arcScale X * B), f t) = ∫ t, (s X).indicator f t :=
    (integral_indicator (show MeasurableSet (s X) from measurableSet_Icc)).symm
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (fun t => ‖f t‖)
    (fun X => hi.aestronglyMeasurable.indicator measurableSet_Icc) hi.norm ?_ ?_
  · intro X
    apply Eventually.of_forall
    intro t
    by_cases h : t ∈ s X <;> simp [Set.indicator, h]
  · apply Eventually.of_forall
    intro t
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (eventually_ge_atTop (-t/A)),
      ht.eventually (eventually_ge_atTop (t/B))] with X hA hB
    exact (Set.indicator_of_mem (show t ∈ s X from
      ⟨by linarith [(div_le_iff₀ ha).mp hA],(div_le_iff₀ hb).mp hB⟩) f).symm

set_option maxHeartbeats 900000 in
private theorem ct_K_limit (n m : ℕ) (hi : Integrable (ct_freq n m 1)) :
    Tendsto (fun X : ℕ => ct_K n m (arcScale X) 1)
      atTop (𝓝 (∫ t, ct_freq n m 1 t)) := by
  let f := ct_freq n m 1
  let g (X : ℕ) (u : ℝ) := ∫ v in Icc (0 : ℝ) (arcScale X), f (v-u*arcScale X)
  have hg (X : ℕ) : AEStronglyMeasurable (g X) (ct_mu 1) := by
    have hi' : Integrable (fun p => f (ct_shift (arcScale X) p))
        ((ct_mu 1).prod (ct_mu (arcScale X))) := by
      apply (integrable_const (1 : ℝ)).mono'
      · exact ((ct_cf n m).comp (by unfold ct_shift; fun_prop :
          Continuous fun p => ((1 : ℝ),ct_shift (arcScale X) p))).aestronglyMeasurable
      · exact Eventually.of_forall fun _ => ct_freq_bound _ _ _ _
    exact hi'.integral_prod_left.aestronglyMeasurable
  have he (X : ℕ) (u : ℝ) : g X u =
      ∫ t in Icc (-(arcScale X*u)) (arcScale X * (1-u)), f t := by
    have hR : 0 ≤ arcScale X := by unfold arcScale; positivity
    unfold g
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hR, intervalIntegral.integral_comp_sub_right,
      intervalIntegral.integral_of_le (by linarith : 0-u*arcScale X ≤ arcScale X-u*arcScale X),
      ← integral_Icc_eq_integral_Ioc, zero_sub, mul_comm u, mul_sub, mul_one]
  have hlim : Tendsto (fun X : ℕ => ∫ u, g X u ∂ct_mu 1) atTop
      (𝓝 (∫ _u, (∫ t, f t) ∂ct_mu 1)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ∫ t, ‖f t‖) hg
      (integrable_const _) ?_ ?_
    · intro X
      apply Eventually.of_forall
      intro u
      rw [he]
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono_measure Measure.restrict_le_self
          (Eventually.of_forall (fun _ => norm_nonneg _)) hi.norm)
    · unfold ct_mu
      rw [ae_restrict_iff' measurableSet_Icc]
      have hne (a : ℝ) : ∀ᵐ u : ℝ, u ≠ a := by
        rw [ae_iff]
        simp
      filter_upwards [hne 0, hne 1]
        with u h0 h1
      intro hu
      have hlow := lt_of_le_of_ne hu.1 (Ne.symm h0)
      have hhi := lt_of_le_of_ne hu.2 h1
      simp_rw [he]
      exact ct_window_limit f hi u (1-u) hlow (sub_pos.mpr hhi)
  have hc : (∫ _u, (∫ t, f t) ∂ct_mu 1) = ∫ t, f t := by
    unfold ct_mu
    simp [Real.volume_real_Icc]
  rw [hc] at hlim
  apply hlim.congr'
  exact Eventually.of_forall fun X => (ct_K_split n m (arcScale X) 1).symm

private theorem ct_arch (n : ℕ) (hn : 13 ≤ n) : ct_Arch n := by
  let m := arity n
  have hm : 2*n ≤ m-2 := by
    have hpow : n ≤ n^3 := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 1 ≤ 3)
    unfold m arity
    omega
  have hm' : 1 ≤ m := by omega
  constructor
  · have hi := ct_int_norm n (m-2) hn hm
    let A := ∫ t, ‖ct_V n t‖ ^ (m-2)
    have ha : 0 ≤ A := integral_nonneg fun _ => by positivity
    refine ⟨A+1, by positivity, Eventually.of_forall fun X => ?_⟩
    exact (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall (fun _ => by positivity)) hi).trans (le_add_of_nonneg_right zero_le_one)
  · have hi : Integrable (ct_freq n m 1) := by
      apply (ct_int_norm n m hn (by omega)).mono'
      · exact ((ct_cf n m).comp (by fun_prop :
          Continuous fun t : ℝ => ((1 : ℝ),t))).aestronglyMeasurable
      · exact Eventually.of_forall fun t => by rw [ct_freq, norm_mul, ct_norm, mul_one, norm_pow]
    obtain ⟨c,hc,hK⟩ := ct_K_large n (by omega) m hm'
    have ht := Complex.continuous_re.continuousAt.tendsto.comp (ct_K_limit n m hi)
    have hlo : c ≤ (∫ t, ct_freq n m 1 t).re := by
      apply ge_of_tendsto ht
      filter_upwards [eventually_ge_atTop 1] with X hx
      exact hK _ (ct_Rge X hx)
    have hJ : Tendsto (ct_J n) atTop (𝓝 (∫ t, ct_freq n m 1 t).re) := by
      have h := ct_window_limit _ hi 1 1 one_pos one_pos
      apply (Complex.continuous_re.continuousAt.tendsto.comp h).congr'
      exact Eventually.of_forall fun X => by simp [Function.comp, ct_J, ct_freq, m]
    exact ⟨c/2, half_pos hc, (hJ.eventually (lt_mem_nhds ((half_lt_self hc).trans_le hlo))).mono
      fun _ h => le_of_lt h⟩


end CountWork

theorem part_count (n : ℕ) (hn : 13 ≤ n) (hm : Moments n)
    (ha : MinorBound n) (hs : SeriesBounds n) : CountBounds n := by
  have hp := ct_partition n hn
  exact ct_finish n hn hm ha hs (ct_arch n hn)
    (ct_major_upper n hp (ct_local_upper n))
    (ct_major_lower n hn hp (ct_local_lower n (by omega)))

private noncomputable def frac (j : ℕ) : ℝ := 1 - 1 / (j : ℝ)

private theorem frac_pos {j : ℕ} (hj : 2 ≤ j) : 0 < frac j := by
  have hj' : (1 : ℝ) < j := by exact_mod_cast (show 1 < j by omega)
  exact sub_pos.mpr ((div_lt_one (by linarith : 0 < (j : ℝ))).mpr hj')

private theorem harmonic (s : ℕ) :
    (s : ℝ) / 2 ≤ ∑ i ∈ Finset.range (2 ^ s), 1 / ((i : ℝ) + 1) := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add, Nat.cast_succ]
    have hhalf : 1 / 2 ≤ ∑ i ∈ Finset.range (2 ^ s),
        1 / (((2 ^ s + i : ℕ) : ℝ) + 1) := by
      calc
        (1 : ℝ) / 2 = ∑ _i ∈ Finset.range (2 ^ s), 1 / ((2 : ℝ) ^ s * 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          field_simp
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i hi
          have h := Finset.mem_range.mp hi
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast (show 2 ^ s + i + 1 ≤ 2 ^ s * 2 by omega)
    linarith

private theorem block_le (p k r : ℕ) (hp : 2 ≤ p)
    (hk : 4 * (r : ℝ) ≤ ∑ i ∈ Finset.range k, 1 / ((i : ℝ) + 1)) :
    (∏ i ∈ Finset.range k, frac (p * (i + 1))) ≤ frac p ^ (2 * r) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpos : (0 : ℝ) < p := by linarith
  have hex : Real.exp (-(2 / (p : ℝ))) ≤ frac p := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    calc
      (1 : ℝ) ≤ frac p * (2 / (p : ℝ) + 1) := by
        unfold frac
        field_simp
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (frac_pos hp).le
  calc
    _ ≤ ∏ i ∈ Finset.range k, Real.exp (-(1 / (p : ℝ)) * (1 / ((i : ℝ) + 1))) := by
      apply Finset.prod_le_prod
      · intro i _
        exact (frac_pos (hp.trans (Nat.le_mul_of_pos_right _ (by omega)))).le
      intro i _
      apply le_trans _ (Real.add_one_le_exp _)
      unfold frac
      push_cast
      rw [neg_mul, div_mul_div_comm]
      exact le_of_eq (by ring)
    _ = Real.exp (-(1 / (p : ℝ)) * ∑ i ∈ Finset.range k, 1 / ((i : ℝ) + 1)) := by
      rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ Real.exp (((2 * r : ℕ) : ℝ) * -(2 / (p : ℝ))) := by
      apply Real.exp_le_exp.mpr
      push_cast
      have h := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 1 / (p : ℝ))
      rw [neg_mul]
      exact (neg_le_neg h).trans_eq (by simp only [div_eq_mul_inv]; ring)
    _ = Real.exp (-(2 / (p : ℝ))) ^ (2 * r) := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hex _

private theorem teles (m : ℕ) (hm : 1 ≤ m) :
    (∏ j ∈ Finset.Ioc 1 m, frac j) = 1 / (m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have he : Finset.Ioc 1 (m + 1) = insert (m + 1) (Finset.Ioc 1 m) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_Ioc]
      omega
    rw [he, Finset.prod_insert (by simp), ih]
    have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m from hm)
    unfold frac
    push_cast
    field_simp
    ring

private theorem sieve_spec (p Z : ℕ) : p ∈ sievePrimes Z ↔ p.Prime ∧ p ≤ Z := by
  simp [sievePrimes, and_comm]

private theorem density_pos (Z : ℕ) : 0 < density Z := by
  exact Finset.prod_pos fun p hp => frac_pos ((sieve_spec p Z).mp hp).1.two_le

private theorem density_bound (r k Z : ℕ) (hk : 3 ≤ k) (hz : k ≤ Z)
    (hh : 4 * (r : ℝ) ≤ ∑ i ∈ Finset.range k, 1 / ((i : ℝ) + 1)) :
    density k ^ (2 * r) * (1 / ((Z : ℝ) * k)) ≤ density Z ^ (2 * r) := by
  let s := sievePrimes Z \ sievePrimes k
  have hs : ∀ p ∈ s, p.Prime ∧ k < p ∧ p ≤ Z := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨h3, h4⟩ := (sieve_spec p Z).mp h1
    exact ⟨h3, lt_of_not_ge (fun h => h2 ((sieve_spec p k).mpr ⟨h3, h⟩)), h4⟩
  let pairs := s ×ˢ Finset.range k
  let f : ℕ × ℕ → ℕ := fun u => u.1 * (u.2 + 1)
  have hinj : Set.InjOn f ↑pairs := by
    rintro ⟨p,i⟩ hpi ⟨q,j⟩ hqj he
    obtain ⟨hp,hi⟩ := Finset.mem_product.mp hpi
    obtain ⟨hq,hj⟩ := Finset.mem_product.mp hqj
    obtain ⟨pp,hpk,_⟩ := hs p hp
    obtain ⟨pq,_,_⟩ := hs q hq
    change p * (i + 1) = q * (j + 1) at he
    have hjk : j < k := Finset.mem_range.mp hj
    have hd : p ∣ q * (j + 1) := ⟨i + 1, he.symm⟩
    have heq : p = q := by
      rcases pp.dvd_mul.mp hd with h | h
      · exact (Nat.prime_dvd_prime_iff_eq pp pq).mp h
      · have := Nat.le_of_dvd (by omega : 0 < j + 1) h
        omega
    subst q
    have := Nat.eq_of_mul_eq_mul_left pp.pos he
    simp [show i = j by omega]
  have hsub : pairs.image f ⊆ Finset.Ioc 1 (Z * k) := by
    intro x hx
    obtain ⟨⟨p,i⟩, h, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hp,hi⟩ := Finset.mem_product.mp h
    have hip : i < k := Finset.mem_range.mp hi
    obtain ⟨pp,_,hpz⟩ := hs p hp
    exact Finset.mem_Ioc.mpr ⟨pp.one_lt.trans_le (Nat.le_mul_of_pos_right _ (by omega)),
      Nat.mul_le_mul hpz hip⟩
  have hprod : 1 / ((Z : ℝ) * k) ≤ (∏ p ∈ s, frac p) ^ (2 * r) := by
    calc
      _ = ∏ j ∈ Finset.Ioc 1 (Z * k), frac j := by
        have hk' : 0 < k := by omega
        have hz' : 0 < Z := by omega
        rw [teles _ (Nat.mul_pos hz' hk'), Nat.cast_mul]
      _ ≤ ∏ j ∈ pairs.image f, frac j := by
        rw [← Finset.prod_sdiff hsub]
        apply mul_le_of_le_one_left
        · exact (Finset.prod_pos fun j hj => frac_pos (Finset.mem_Ioc.mp (hsub hj)).1).le
        · apply Finset.prod_le_one
          · intro j hj
            exact (frac_pos (Finset.mem_Ioc.mp (Finset.mem_sdiff.mp hj).1).1).le
          · intro j _
            exact sub_le_self _ (by positivity)
      _ = ∏ p ∈ s, ∏ i ∈ Finset.range k, frac (p * (i + 1)) := by
        rw [Finset.prod_image hinj]
        exact Finset.prod_product _ _ _
      _ ≤ ∏ p ∈ s, frac p ^ (2 * r) := by
        apply Finset.prod_le_prod
        · intro p hp
          apply Finset.prod_nonneg
          intro i _
          exact (frac_pos ((hs p hp).1.two_le.trans (Nat.le_mul_of_pos_right _ (by omega)))).le
        · exact fun p hp => block_le p k r (hs p hp).1.two_le hh
      _ = _ := by rw [Finset.prod_pow]
  have hsub' : sievePrimes k ⊆ sievePrimes Z := by
    intro p hp
    obtain ⟨h1,h2⟩ := (sieve_spec p k).mp hp
    exact (sieve_spec p Z).mpr ⟨h1, h2.trans hz⟩
  have he : density Z = density k * ∏ p ∈ s, frac p := by
    rw [mul_comm]
    exact (Finset.prod_sdiff hsub').symm
  rw [he, mul_pow]
  exact mul_le_mul_of_nonneg_left hprod (pow_nonneg (density_pos _).le _)

private theorem cutoff (r : ℕ) (A c : ℝ) (hc : 0 < c) :
    ∃ Z : ℕ, 3 ≤ Z ∧ A / Z < c * density Z ^ r := by
  let k : ℕ := 2 ^ (8 * r + 2)
  have hk : 3 ≤ k := by
    exact le_trans (by decide : 3 ≤ (2 : ℕ) ^ 2)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hh : 4 * (r : ℝ) ≤ ∑ i ∈ Finset.range k, 1 / ((i : ℝ) + 1) := by
    apply le_trans _ (harmonic (8 * r + 2))
    push_cast
    linarith
  obtain ⟨z,hz⟩ := exists_nat_gt (A ^ 2 * k / (c ^ 2 * density k ^ (2 * r)))
  let Z := z + k
  have hZ : k ≤ Z := by unfold Z; omega
  have hz' : (0 : ℝ) < Z := hk'.trans_le (by exact_mod_cast hZ)
  refine ⟨Z, hk.trans hZ, ?_⟩
  have hdk := density_pos k
  have hdZ := density_pos Z
  have h1 : A ^ 2 * k < (Z : ℝ) * (c ^ 2 * density k ^ (2 * r)) := by
    apply (div_lt_iff₀ (by positivity : 0 < c ^ 2 * density k ^ (2 * r))).mp
    exact hz.trans_le (by exact_mod_cast (show z ≤ Z by unfold Z; omega))
  have h2 : (A / Z) ^ 2 < (c * density Z ^ r) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm r 2]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (density_bound r k Z hk hZ hh)
      (sq_nonneg c))
    field_simp
    linarith
  nlinarith [show 0 < c * density Z ^ r by positivity]

private def badAt (n X L p : ℕ) : Finset (Fin (arity n) → Fin X) :=
  Finset.univ.biUnion fun ij : Fin (arity n) × Fin (arity n) =>
    (Finset.Icc 1 (X / p) ×ˢ Finset.Icc 1 (X / p)).biUnion fun uv =>
      fixedPair n X L ij.1 ij.2 (uv.1 * p) (uv.2 * p)

private theorem union_le {ι α : Type} [DecidableEq α] (s : Finset ι) (f : ι → Finset α)
    (b : ι → ℝ) (h : ∀ i ∈ s, ((f i).card : ℝ) ≤ b i) :
    ((s.biUnion f).card : ℝ) ≤ ∑ i ∈ s, b i := by
  calc
    _ ≤ ((∑ i ∈ s, (f i).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ _ := by rw [Nat.cast_sum]; exact Finset.sum_le_sum h

private theorem badAt_le (n X L p : ℕ) (hn : 13 ≤ n) (hp : 0 < p) (C : ℝ) (hC : 0 < C)
    (hfix : ∀ i j : Fin (arity n), ∀ u v : ℕ,
      ((fixedPair n X L i j u v).card : ℝ) ≤ C * (X : ℝ) ^ (arity n - 2 - n)) :
    ((badAt n X L p).card : ℝ) ≤
      ((arity n : ℝ) ^ 2 * C * (X : ℝ) ^ (arity n - n)) * (1 / (p : ℝ) ^ 2) := by
  let B := C * (X : ℝ) ^ (arity n - 2 - n)
  have hm : n + 2 ≤ arity n := by
    unfold arity
    nlinarith [Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 1 ≤ 3)]
  have hd : ((X / p : ℕ) : ℝ) ≤ (X : ℝ) / p := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < p)).mpr
    exact_mod_cast Nat.div_mul_le_self X p
  have h1 : ((badAt n X L p).card : ℝ) ≤
      ∑ _ij : Fin (arity n) × Fin (arity n), ((X / p : ℕ) : ℝ) ^ 2 * B := by
    unfold badAt
    apply union_le
    intro ij _
    calc
      _ ≤ ∑ _uv ∈ Finset.Icc 1 (X / p) ×ˢ Finset.Icc 1 (X / p), B :=
        union_le _ _ _ fun _ _ => hfix _ _ _ _
      _ = _ := by simp [Finset.card_product, Nat.card_Icc, pow_two]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul] at h1
  refine h1.trans ?_
  calc
    _ ≤ ((arity n : ℝ) * arity n) * (((X : ℝ) / p) ^ 2 * B) := by
      have hB : 0 ≤ B := by unfold B; positivity
      gcongr
    _ = _ := by
      unfold B
      rw [show arity n - n = arity n - 2 - n + 2 by omega, pow_add]
      ring

private theorem tail_le (Z X : ℕ) (hZ : 0 < Z) :
    ∑ p ∈ Finset.Ioc Z X, 1 / (p : ℝ) ^ 2 ≤ 1 / (Z : ℝ) := by
  by_cases h : Z ≤ X
  · suffices hs : ∑ p ∈ Finset.Ioc Z X, 1 / (p : ℝ) ^ 2 ≤ 1 / (Z : ℝ) - 1 / (X : ℝ) from
      hs.trans (sub_le_self _ (by positivity))
    induction X, h using Nat.le_induction with
    | base => simp
    | succ X h ih =>
      have he : Finset.Ioc Z (X + 1) = insert (X + 1) (Finset.Ioc Z X) := by
        ext p
        simp only [Finset.mem_insert, Finset.mem_Ioc]
        omega
      rw [he, Finset.sum_insert (by simp), Nat.cast_add, Nat.cast_one]
      have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
      have hdiff : 1 / ((X : ℝ) + 1) ^ 2 ≤ 1 / (X : ℝ) - 1 / ((X : ℝ) + 1) := by
        field_simp
        linarith
      linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity

private theorem remaining (n X L Z : ℕ) (x : Fin (arity n) → Fin X)
    (hx : x ∈ solutions n (arity n) X L Z)
    (hgood : x ∉ (Finset.Ioc Z X).biUnion (badAt n X L)) :
    Pairwise (fun i j => ((x i).val + 1).Coprime ((x j).val + 1)) := by
  obtain ⟨hs,hu⟩ := (Finset.mem_filter.mp hx).2
  intro i j hij
  by_contra h
  obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd
    (show Nat.gcd ((x i).val + 1) ((x j).val + 1) ≠ 1 from h)
  have hi := hg.trans (Nat.gcd_dvd_left _ _)
  have hj := hg.trans (Nat.gcd_dvd_right _ _)
  have hpz : Z < p := by
    by_contra! hle
    have hd : p ∣ sieveMod Z :=
      Finset.dvd_prod_of_mem _ ((sieve_spec p Z).mpr ⟨hp,hle⟩)
    exact hp.not_dvd_one (by simpa [(hu i).gcd_eq_one] using Nat.dvd_gcd hi hd)
  have hix : (x i).val < X := (x i).isLt
  have hpx : p ≤ X := (Nat.le_of_dvd (by omega) hi).trans hix
  have hmul : ∀ a : ℕ, 0 < a → a ≤ X → p ∣ a → a / p ∈ Finset.Icc 1 (X / p) := by
    intro a ha hax hd
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha hd) hp.pos,
      Nat.div_le_div_right hax⟩
  apply hgood
  refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_Ioc.mpr ⟨hpz,hpx⟩, ?_⟩
  refine Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_univ _, ?_⟩
  refine Finset.mem_biUnion.mpr ⟨(((x i).val + 1) / p, ((x j).val + 1) / p),
    Finset.mem_product.mpr ⟨hmul _ (by omega) (x i).isLt hi,
      hmul _ (by omega) (x j).isLt hj⟩, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hs,
    (Nat.div_mul_cancel hi).symm, (Nat.div_mul_cancel hj).symm⟩

theorem part_sieve (n : ℕ) (hn : 13 ≤ n) (hc : CountBounds n) : Progression n := by
  obtain ⟨⟨C,hC,hfix⟩,⟨c,hc',hcount⟩⟩ := hc
  let A := (arity n : ℝ) ^ 2 * C
  obtain ⟨Z,hZ,hcut⟩ := cutoff (arity n) A c hc'
  obtain ⟨L₀,hL⟩ := hcount Z hZ
  refine ⟨L₀, ?_⟩
  intro L hbig hadm
  obtain ⟨X,hX,hcount'⟩ := hL L hbig hadm
  let B := (Finset.Ioc Z X).biUnion (badAt n X L)
  have hbad : (B.card : ℝ) ≤ A / Z * (X : ℝ) ^ (arity n - n) := by
    calc
      _ ≤ ∑ p ∈ Finset.Ioc Z X, (A * (X : ℝ) ^ (arity n - n)) * (1 / (p : ℝ) ^ 2) := by
        apply union_le
        intro p hp
        have := (Finset.mem_Ioc.mp hp).1
        exact badAt_le n X L p hn (by omega) C hC (hfix X hX L)
      _ = A * (X : ℝ) ^ (arity n - n) * ∑ p ∈ Finset.Ioc Z X, 1 / (p : ℝ) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ A * (X : ℝ) ^ (arity n - n) * (1 / (Z : ℝ)) :=
        mul_le_mul_of_nonneg_left (tail_le Z X (by omega)) (by unfold A; positivity)
      _ = _ := by ring
  have hlt : (B.card : ℝ) < ((solutions n (arity n) X L Z).card : ℝ) :=
    hbad.trans_lt ((mul_lt_mul_of_pos_right hcut (by positivity :
      0 < (X : ℝ) ^ (arity n - n))).trans_le hcount')
  have hsub : ¬ solutions n (arity n) X L Z ⊆ B := by
    intro h
    exact hlt.not_ge (by exact_mod_cast Finset.card_le_card h)
  obtain ⟨x,hx,hgood⟩ := Finset.not_subset.mp hsub
  exact ⟨fun i => (x i).val + 1, fun _ => Nat.succ_pos _, remaining n X L Z x hx hgood,
    (Finset.mem_filter.mp hx).2.1⟩

private def stepSize (n : ℕ) : ℕ :=
  2 * n * ∏ d ∈ Finset.range (n.sqrt + 1), (d + 1) * (n / d + 1)

private theorem step_pos (n : ℕ) (hn : 0 < n) : 0 < stepSize n := by
  unfold stepSize
  exact Nat.mul_pos (by omega) (Finset.prod_pos fun _ _ => by positivity)

private theorem step_local (n p : ℕ) (hn : 0 < n) (hp : p.Prime) (hd : p - 1 ∣ n) :
    p ^ (1 + n.factorization p + if p = 2 then 1 else 0) ∣ stepSize n := by
  have htwo : p ^ (if p = 2 then 1 else 0) ∣ 2 := by
    by_cases h : p = 2 <;> simp [h]
  have hval : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have hprod : p ∣ ∏ d ∈ Finset.range (n.sqrt + 1), (d + 1) * (n / d + 1) := by
    have hpred := hp.one_lt
    obtain ⟨e, he⟩ := hd
    have hepos : 0 < e := by
      by_contra! h
      have he0 : e = 0 := by omega
      simp [he0] at he
      omega
    have hsmall : p - 1 ≤ n.sqrt ∨ e ≤ n.sqrt := by
      by_contra! h
      have hle := Nat.mul_le_mul (show n.sqrt + 1 ≤ p - 1 by omega)
        (show n.sqrt + 1 ≤ e by omega)
      rw [← he] at hle
      exact (Nat.not_le_of_gt (Nat.lt_succ_sqrt n)) hle
    rcases hsmall with h | h
    · have hmem : p - 1 ∈ Finset.range (n.sqrt + 1) := Finset.mem_range.mpr (by omega)
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
      exact dvd_mul_right _ _
    · have hmem : e ∈ Finset.range (n.sqrt + 1) := Finset.mem_range.mpr (by omega)
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
      rw [he, Nat.mul_div_cancel _ hepos, Nat.sub_add_cancel (by omega : 1 ≤ p)]
      exact dvd_mul_left _ _
  unfold stepSize
  rw [pow_add, pow_add, pow_one, mul_comm p (p ^ n.factorization p),
    mul_comm (p ^ n.factorization p * p), ← mul_assoc]
  exact mul_dvd_mul (mul_dvd_mul htwo hval) hprod

private theorem eighth_power (t : ℕ) (ht : 64 ≤ t) : (t + 1) ^ 8 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (16 : ℕ) ^ 8 by norm_num)
    calc
      16 ^ 8 * (t + 1 + 1) ^ 8 = (16 * (t + 1 + 1)) ^ 8 := (mul_pow ..).symm
      _ ≤ (17 * (t + 1)) ^ 8 := Nat.pow_le_pow_left (by omega) _
      _ = 17 ^ 8 * (t + 1) ^ 8 := mul_pow ..
      _ ≤ (16 ^ 8 * 2) * 2 ^ t := Nat.mul_le_mul (by norm_num) ih
      _ = 16 ^ 8 * 2 ^ (t + 1) := by ring

private theorem budget (n : ℕ) (hn : 4096 ≤ n) : arity n + stepSize n ≤ 2 ^ n := by
  let t := n.sqrt
  let b := (t + 1) ^ 2
  have ht : 64 ≤ t := by
    by_contra! h
    have hle := Nat.mul_le_mul (show n.sqrt + 1 ≤ 64 by omega)
      (show n.sqrt + 1 ≤ 64 by omega)
    exact (Nat.not_le_of_gt (Nat.lt_succ_sqrt n)) (hle.trans hn)
  have htn : t ≤ n := Nat.sqrt_le_self n
  have hb : n + 1 ≤ b := by
    unfold b t
    rw [pow_two]
    exact Nat.lt_succ_sqrt n
  have hprod : (∏ d ∈ Finset.range (t + 1), (d + 1) * (n / d + 1)) ≤
      (b ^ 2) ^ (t + 1) := by
    calc
      _ ≤ ∏ _d ∈ Finset.range (t + 1), b ^ 2 := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro d hd
        have := Finset.mem_range.mp hd
        have := Nat.div_le_self n d
        rw [pow_two]
        exact Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by simp
  have hD : stepSize n ≤ (b ^ 2) ^ (t + 2) := by
    unfold stepSize
    rw [pow_succ' (b ^ 2) (t + 1)]
    exact Nat.mul_le_mul (by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)) hprod
  have hm : arity n ≤ (b ^ 2) ^ (t + 2) := by
    calc
      arity n ≤ b * b ^ 3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
      _ = (b ^ 2) ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by omega)
  calc
    arity n + stepSize n ≤ 2 * (b ^ 2) ^ (t + 2) := by omega
    _ ≤ b * (b ^ 2) ^ (t + 2) := Nat.mul_le_mul_right _ (by omega)
    _ = (t + 1) ^ (2 + 2 * 2 * (t + 2)) := by
      unfold b
      rw [pow_add (t + 1) 2 (2 * 2 * (t + 2)), pow_mul (t + 1) (2 * 2),
        pow_mul (t + 1) 2 2]
    _ ≤ (t + 1) ^ (8 * t) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = ((t + 1) ^ 8) ^ t := pow_mul _ _ _
    _ ≤ (2 ^ t) ^ t := Nat.pow_le_pow_left (eighth_power t ht) _
    _ = 2 ^ (t * t) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sqrt_le n)

private theorem pad (n k L b : ℕ) (a : Fin k → ℕ) (ha : ∀ i, 0 < a i)
    (hc : Pairwise (fun i j => (a i).Coprime (a j))) (hs : (∑ i, a i ^ n) = L) :
    ∃ f : Fin (k + b) → ℕ, (∀ i, 0 < f i) ∧
      Pairwise (fun i j => (f i).Coprime (f j)) ∧ (∑ i, f i ^ n) = L + b := by
  induction b with
  | zero => exact ⟨a, ha, hc, hs⟩
  | succ b ih =>
    obtain ⟨f, hf, hg, he⟩ := ih
    refine ⟨Fin.cons 1 f, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simp
      | succ i => simpa using hf i
    · intro i j hij
      cases i using Fin.cases with
      | zero => simp
      | succ i =>
        cases j using Fin.cases with
        | zero => simp
        | succ j =>
          have hne : i ≠ j := fun h => hij (congrArg Fin.succ h)
          simpa using hg hne
    · change (∑ i : Fin (k + b + 1), (Fin.cons (α := fun _ => ℕ) 1 f i) ^ n) = L + (b + 1)
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, one_pow, he]
      omega

theorem part_reduce (n : ℕ) (hn : 4096 ≤ n) (hA : Progression n) :
    {N : ℕ | 0 < N ∧ ¬ representable n N}.Finite := by
  obtain ⟨L₀, hL⟩ := hA
  apply (Set.finite_Iio (L₀ + arity n + stepSize n)).subset
  intro N hN
  change N < L₀ + arity n + stepSize n
  by_contra! hbig
  let b := (N - arity n) % stepSize n
  have hb : b < stepSize n := Nat.mod_lt _ (step_pos n (by omega))
  have hadm : admissible n (N - b) := by
    intro p hp hd
    have h : Nat.ModEq (stepSize n) (arity n) (N - b) := by
      apply (Nat.modEq_iff_dvd' (by omega : arity n ≤ N - b)).mpr
      have he := Nat.mod_add_div (N - arity n) (stepSize n)
      change b + stepSize n * ((N - arity n) / stepSize n) = N - arity n at he
      exact ⟨(N - arity n) / stepSize n, by omega⟩
    exact h.symm.of_dvd (step_local n p (by omega) hp hd)
  obtain ⟨a, ha, hc, hs⟩ := hL (N - b) (by omega) hadm
  obtain ⟨f, hf, hg, he⟩ := pad n (arity n) (N - b) b a ha hc hs
  apply hN.2
  refine ⟨arity n + b, ?_, f, hf, hg, ?_⟩
  · have := budget n hn
    omega
  · exact he.trans (Nat.sub_add_cancel (by omega))

theorem not_main : ¬ (type_of% @OMA.S_mo_378543.main) := by
  intro h
  apply h
  apply (Set.finite_Iio (4096 : ℕ)).subset
  intro n hn
  change n < 4096
  by_contra! hlarge
  have h13 : 13 ≤ n := by omega
  have hm := part_moments n h13
  have ha := part_minor n h13 hm
  have hs := part_series n h13
  have hc := part_count n h13 hm ha hs
  exact hn.2 (part_reduce n hlarge (part_sieve n h13 hc))

end OMA.S_mo_378543
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378543.main) := OMA.S_mo_378543.not_main
