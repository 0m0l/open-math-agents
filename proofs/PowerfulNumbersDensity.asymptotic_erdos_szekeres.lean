import FormalConjectures.Wikipedia.PowerfulNumbersDensity

/-! Erdos-Szekeres: Q(x) = zeta(3/2)/zeta(3) sqrt x + O(x^(1/3)).
Every powerful n is uniquely a^2 b^3 with b squarefree, so Q(x) is the sum over b <= floor(x^(1/3))
of floor(sqrt x * g b), where g b = b^(-3/2) on squarefree b and 0 otherwise; the count is done
with a Finset.sigma over b whose fibre is Icc 1 floor(sqrt x * g b). zeta(3/2) = zeta(3) * sum g by
the a^2 b decomposition, and the tail of sum g past K is at most 2/sqrt K by telescoping.
Reused from the incumbent proof (credit @Genbox): the functions f, g, h3; the lemmas sqrt_cube,
unique (factorization mod 2), powerful_decomp, powerful_of (statement), zeta_id (tsum product
bijection), the zeta-to-tsum conversions (here merged into one lemma zre), the telescoping bound
tele and its induction for the tail, the floor characterisation of each fibre, and the shape of the
final error estimate. New: sigma-type counting (no separate fiber lemma), shorter powerful_of,
card bound K+1, main merged into the final theorem. -/

namespace W4Pow

open Real Filter Asymptotics Finset

noncomputable def f (n : ℕ) : ℝ := 1 / √((n : ℝ) ^ 3)

noncomputable def g (b : ℕ) : ℝ := if Squarefree b then 1 / √((b : ℝ) ^ 3) else 0

noncomputable def h3 (n : ℕ) : ℝ := 1 / (n : ℝ) ^ 3

lemma sqrt_cube (x : ℝ) (hx : 0 ≤ x) : √(x ^ 3) = x ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  ring

lemma g_nonneg (n : ℕ) : 0 ≤ g n := by unfold g; positivity

lemma g_le_f (n : ℕ) : g n ≤ f n := by
  unfold g; split_ifs; exacts [le_rfl, by unfold f; positivity]

lemma f_summable : Summable f := by
  refine (Real.summable_nat_rpow_inv.2 (show (1 : ℝ) < 3 / 2 by norm_num)).congr (fun n => ?_)
  simp [f, sqrt_cube _ (Nat.cast_nonneg n)]

lemma g_summable : Summable g := Summable.of_nonneg_of_le g_nonneg g_le_f f_summable

lemma h3_summable : Summable h3 := Real.summable_one_div_nat_pow.2 (by norm_num)

lemma unique {a b c d : ℕ} (ha : a ≠ 0) (hc : c ≠ 0) (hb : Squarefree b) (hd : Squarefree d)
    (h : a ^ 2 * b = c ^ 2 * d) : a = c ∧ b = d := by
  have key : ∀ (a b : ℕ), a ≠ 0 → Squarefree b →
      ∀ p, b.factorization p = (a ^ 2 * b).factorization p % 2 := by
    intro a b ha hb p
    rw [Nat.factorization_mul (by positivity) hb.ne_zero, Nat.factorization_pow]
    have := hb.natFactorization_le_one p
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    omega
  obtain rfl : b = d := Nat.eq_of_factorization_eq hb.ne_zero hd.ne_zero fun p => by
    rw [key a b ha hb, key c d hc hd, h]
  exact ⟨Nat.pow_left_injective two_ne_zero
    (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hb.ne_zero) h), rfl⟩

lemma powerful_decomp {n : ℕ} (hn : 0 < n) (hp : n.Powerful) :
    ∃ a b, 0 < a ∧ Squarefree b ∧ n = a ^ 2 * b ^ 3 := by
  obtain ⟨t, s, ht0, hs0, hst, htsq⟩ := Nat.sq_mul_squarefree_of_pos hn
  obtain ⟨a, rfl⟩ : t ∣ s := by
    rw [← Nat.factorization_le_iff_dvd ht0.ne' hs0.ne']
    intro p
    have h1 := htsq.natFactorization_le_one p
    by_cases hp0 : t.factorization p = 0
    · omega
    have hpt : p ∈ t.primeFactors := Nat.support_factorization t ▸ Finsupp.mem_support_iff.2 hp0
    have h3 := ((Nat.prime_of_mem_primeFactors hpt).pow_dvd_iff_le_factorization hn.ne').1
      (hp p (Nat.primeFactors_mono (hst ▸ dvd_mul_left t _) hn.ne' hpt))
    rw [← hst, Nat.factorization_mul (by positivity) ht0.ne', Nat.factorization_pow] at h3
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h3
    omega
  exact ⟨a, t, Nat.pos_of_ne_zero (by rintro rfl; simp at hs0), htsq, by rw [← hst]; ring⟩

lemma powerful_of (a b : ℕ) : (a ^ 2 * b ^ 3).Powerful := by
  intro p hp
  exact (pow_dvd_pow_of_dvd ((Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow
    ((Nat.dvd_of_mem_primeFactors hp).trans (Dvd.intro a (by ring) : a ^ 2 * b ^ 3 ∣ (a * b) ^ 3)))
      2).trans (Dvd.intro b (by ring))

lemma zeta_id : (∑' n, f n) = (∑' n, h3 n) * (∑' n, g n) := by
  rw [tsum_mul_tsum_of_summable_norm
    (by simp [h3])
    (by simpa [Real.norm_eq_abs, abs_of_nonneg (g_nonneg _)] using g_summable)]
  have hsupp : ∀ z : ℕ × ℕ, h3 z.1 * g z.2 ≠ 0 → z.1 ≠ 0 ∧ Squarefree z.2 := by
    rintro ⟨a, b⟩ hz
    constructor
    · rintro rfl; simp [h3] at hz
    · by_contra hb; simp [g, hb] at hz
  apply tsum_eq_tsum_of_ne_zero_bij
    (fun z : Function.support (fun z : ℕ × ℕ => h3 z.1 * g z.2) => z.1.1 ^ 2 * z.1.2)
  · rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ h
    obtain ⟨ha, hb⟩ := hsupp _ hab
    obtain ⟨hc, hd⟩ := hsupp _ hcd
    obtain ⟨rfl, rfl⟩ := unique ha hc hb hd h
    rfl
  · intro n hn
    obtain ⟨t, s, ht, hs0, hst, htsq⟩ :=
      Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero (show n ≠ 0 by rintro rfl; simp [f] at hn))
    refine ⟨⟨(s, t), ?_⟩, hst⟩
    simp only [Function.mem_support, g, if_pos htsq, h3]
    positivity
  · rintro ⟨⟨a, b⟩, hab⟩
    obtain ⟨ha, hb⟩ := hsupp _ hab
    simp only [f, g, if_pos hb, h3]
    push_cast
    rw [show ((a : ℝ) ^ 2 * b) ^ 3 = ((a : ℝ) ^ 3) ^ 2 * (b : ℝ) ^ 3 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    field_simp

lemma zre (s : ℕ → ℝ) (c : ℂ) (hc : 1 < c.re) (h : ∀ n : ℕ, 1 / (n : ℂ) ^ c = s n) :
    (riemannZeta c).re = ∑' n, s n := by
  rw [zeta_eq_tsum_one_div_nat_cpow hc]
  simp_rw [h]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]

lemma tele (u : ℝ) (hu : 1 ≤ u) : 1 / √((u + 1) ^ 3) ≤ 2 / √u - 2 / √(u + 1) := by
  set s := √u
  set t := √(u + 1)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have ht0 : 0 < t := Real.sqrt_pos.2 (by linarith)
  have hss : s ^ 2 = u := Real.sq_sqrt (by linarith)
  have htt : t ^ 2 = u + 1 := Real.sq_sqrt (by linarith)
  have hst : s < t := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  rw [← htt, show (t ^ 2) ^ 3 = (t ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity),
    show 2 / s - 2 / t = 2 * (t - s) / (s * t) by field_simp,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc 1 * (s * t) = s * t * ((t - s) * (t + s)) := by
        rw [show (t - s) * (t + s) = 1 by nlinarith]; ring
    _ ≤ 2 * (t - s) * t ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg ht0.le (sub_nonneg.2 hst.le))
        (sub_nonneg.2 hst.le)) (by positivity : (0 : ℝ) ≤ 2 * t + s)]

lemma tail (K : ℕ) (hK : 1 ≤ K) : ∑' i, g (i + (K + 1)) ≤ 2 / √(K : ℝ) := by
  refine ((summable_nat_add_iff (K + 1)).2 g_summable).tsum_le_of_sum_range_le fun n => ?_
  have : ∀ n : ℕ, ∑ i ∈ range n, f (i + (K + 1)) ≤ 2 / √(K : ℝ) - 2 / √((n : ℝ) + K) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := tele (n + K) (by linarith [n.cast_nonneg (α := ℝ), (by exact_mod_cast hK : (1 : ℝ) ≤ K)])
      rw [sum_range_succ, show f (n + (K + 1)) = 1 / √(((n : ℝ) + K + 1) ^ 3) by
        unfold f; push_cast; ring_nf]
      push_cast
      rw [show (n : ℝ) + 1 + K = n + K + 1 by ring]
      linarith
  exact (sum_le_sum fun i _ => g_le_f _).trans ((this n).trans (sub_le_self _ (by positivity)))

lemma count (x : ℝ) (hx : 0 ≤ x) (K : ℕ) (hK : ∀ b : ℕ, ((b ^ 3 : ℕ) : ℝ) ≤ x → b ≤ K) :
    (({n : ℕ | 0 < n ∧ n.Powerful ∧ (n : ℝ) ≤ x}.ncard : ℕ) : ℝ) =
      ∑ b ∈ range (K + 1), (⌊√x * g b⌋₊ : ℝ) := by
  have key : ∀ a b : ℕ, Squarefree b → (a ≤ ⌊√x * g b⌋₊ ↔ ((a ^ 2 * b ^ 3 : ℕ) : ℝ) ≤ x) := by
    intro a b hb
    have : 0 < b := Nat.pos_of_ne_zero hb.ne_zero
    rw [g, if_pos hb, mul_one_div, ← Real.sqrt_div hx, Nat.le_floor_iff (Real.sqrt_nonneg _),
      Real.le_sqrt (Nat.cast_nonneg _) (by positivity), le_div_iff₀ (by positivity)]
    push_cast
    rfl
  have hsq : ∀ a b : ℕ, 1 ≤ a → a ≤ ⌊√x * g b⌋₊ → Squarefree b := fun a b ha h => by
    by_contra hb
    simp [g, hb] at h
    omega
  have hset : {n : ℕ | 0 < n ∧ n.Powerful ∧ (n : ℝ) ≤ x} =
      ↑(((range (K + 1)).sigma fun b => Icc 1 ⌊√x * g b⌋₊).image
        fun z : (_ : ℕ) × ℕ => z.2 ^ 2 * z.1 ^ 3) := by
    ext n
    simp only [Set.mem_setOf_eq, coe_image, Set.mem_image, mem_coe, mem_sigma, mem_range, mem_Icc]
    constructor
    · rintro ⟨hn, hp, hx⟩
      obtain ⟨a, b, ha, hb, rfl⟩ := powerful_decomp hn hp
      exact ⟨⟨b, a⟩, ⟨Nat.lt_succ_of_le (hK b ((Nat.cast_le.2
        (Nat.le_mul_of_pos_left _ (by positivity))).trans hx)), ha, (key a b hb).2 hx⟩, rfl⟩
    · rintro ⟨⟨b, a⟩, ⟨-, ha, h⟩, rfl⟩
      have hb := hsq a b ha h
      have := Nat.pos_of_ne_zero hb.ne_zero
      exact ⟨by positivity, powerful_of a b, (key a b hb).1 h⟩
  have hinj : Set.InjOn (fun z : (_ : ℕ) × ℕ => z.2 ^ 2 * z.1 ^ 3)
      ↑((range (K + 1)).sigma fun b => Icc 1 ⌊√x * g b⌋₊) := by
    rintro ⟨b, a⟩ h1 ⟨d, c⟩ h2 h
    simp only [mem_coe, mem_sigma, mem_Icc] at h1 h2
    have hb := hsq a b h1.2.1 h1.2.2
    have hd := hsq c d h2.2.1 h2.2.2
    have h' : (a * b) ^ 2 * b = (c * d) ^ 2 * d := by grind
    obtain ⟨h3, rfl⟩ := unique (mul_ne_zero (by omega) hb.ne_zero)
      (mul_ne_zero (by omega) hd.ne_zero) hb hd h'
    obtain rfl := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hb.ne_zero) h3
    rfl
  rw [hset, Set.ncard_coe_finset, card_image_of_injOn hinj, card_sigma, Nat.cast_sum]
  simp

end W4Pow

open W4Pow Finset in
theorem OMA.solution : type_of% @PowerfulNumbersDensity.asymptotic_erdos_szekeres := by
  apply Asymptotics.IsBigO.of_bound 5
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
    PowerfulNumbersDensity.A, zre f (3 / 2) (by norm_num) fun n => by
      unfold f
      rw [sqrt_cube _ (Nat.cast_nonneg _), Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_cpow (Nat.cast_nonneg n)]
      simp,
    zre h3 3 (by norm_num) fun n => by simp [h3], zeta_id, mul_div_cancel_left₀ _
      (h3_summable.tsum_pos (fun n => by unfold h3; positivity) 1 (by simp [h3])).ne',
    ← Real.sqrt_eq_rpow]
  set r := x ^ ((1 : ℝ) / 3) with hr
  have hr3 : r ^ 3 = x := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hr1 : 1 ≤ r := Real.one_le_rpow hx (by norm_num)
  set K := ⌊r⌋₊
  have hK1 : 1 ≤ K := Nat.le_floor (by exact_mod_cast hr1)
  have hKr : (K : ℝ) ≤ r := Nat.floor_le (by linarith)
  have hrK : r < K + 1 := Nat.lt_floor_add_one r
  rw [count x (by linarith) K fun b hb => Nat.le_floor ((pow_le_pow_iff_left₀ (Nat.cast_nonneg _)
    (by linarith) three_ne_zero).1 (by push_cast at hb; linarith)),
    ← g_summable.sum_add_tsum_nat_add (K + 1)]
  have hsx : √x = r * √r := by
    rw [← hr3, show r ^ 3 = r ^ 2 * r by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by linarith)]
  have hk : 0 < √(K : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hτ0 : 0 ≤ ∑' i, g (i + (K + 1)) := tsum_nonneg fun i => g_nonneg _
  have h2 : 2 * √r ≤ 3 * √K := (pow_le_pow_iff_left₀ (by positivity) (by positivity)
    two_ne_zero).1 (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith),
      Real.sq_sqrt (Nat.cast_nonneg _)]; linarith [(by exact_mod_cast hK1 : (1 : ℝ) ≤ K)])
  have h4 : √x * ∑' i, g (i + (K + 1)) ≤ 3 * r := by
    rw [hsx]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r) (mul_nonneg (sub_nonneg.2 h2) hτ0),
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hk).1 (tail K hK1)) (by linarith : (0 : ℝ) ≤ r)]
  have hN1 : ∑ b ∈ range (K + 1), (⌊√x * g b⌋₊ : ℝ) ≤ √x * ∑ b ∈ range (K + 1), g b := by
    rw [mul_sum]
    exact sum_le_sum fun b _ => Nat.floor_le (mul_nonneg (Real.sqrt_nonneg _) (g_nonneg b))
  have hN2 : √x * ∑ b ∈ range (K + 1), g b ≤ ∑ b ∈ range (K + 1), (⌊√x * g b⌋₊ : ℝ) + (K + 1) := by
    rw [mul_sum]
    simpa [sum_add_distrib] using
      sum_le_sum fun b (_ : b ∈ range (K + 1)) => (Nat.lt_floor_add_one (√x * g b)).le
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (Real.sqrt_nonneg x) hτ0]
