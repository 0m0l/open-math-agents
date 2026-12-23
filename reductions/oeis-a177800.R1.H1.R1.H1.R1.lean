import OMAReductions.R_oeis_a177800_R1_H1_R1
import Mathlib

-- Reduction oeis-a177800.R1.H1.R1.H1.R1 of step oeis-a177800.R1.H1.R1.H1
-- Credit: @GTXFerrari

/-!
# A short cutoff for the binary digit sum on prime powers

Martin, Mauduit and Rivat, Acta Arith. 165 (2014), Sections 6–8,
https://doi.org/10.4064/aa165-1-2, apply Vaughan's identity to digital
twists. Here the cutoff is only X^(1/32). This lets the ordinary
unweighted Fourier estimate deal with both short sums. The remaining
analytic input is a bilinear estimate away from the axes.
-/

namespace OMA.R_oeis_a177800_R1_H1_R1_H1_R1
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- A Gelfond estimate for the ordinary binary Thue–Morse polynomial.
The exponent 7/8 leaves room for both short factors and a logarithm. -/
def H1 : Prop := ∃ A : ℝ, 0 < A ∧ ∀ (Y : ℕ) (z : ℂ), ‖z‖ = 1 →
  ‖∑ n ∈ Icc 1 Y, (-1 : ℂ) ^ (Nat.digits 2 n).sum * z^n‖ ≤ A * (Y : ℝ)^(7/8 : ℝ)

/-- A Type II estimate on the hyperbola, with bounded first coefficients
and logarithmically bounded second coefficients. Both vanish at and below the cutoff. -/
def H2 : Prop := ∃ η : ℝ, 0 < η ∧ ∃ B : ℝ, 0 < B ∧
  ∀ (X : ℕ) (z : ℂ), 2 ≤ X → ‖z‖ = 1 →
  ∀ a b : ℕ → ℝ, (∀ m, |a m| ≤ 1) → (∀ n, |b n| ≤ Real.log n) →
  (∀ k : ℕ, k ≤ ⌊(X : ℝ)^(1/32 : ℝ)⌋₊ → a k = 0 ∧ b k = 0) →
  ‖∑ m ∈ Icc 1 X, (a m : ℂ) * ∑ n ∈ Icc 1 (X/m), (b n : ℂ) *
      ((-1 : ℂ) ^ (Nat.digits 2 (m*n)).sum * z^(m*n))‖ ≤ B * (X : ℝ)^(1-η)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c8f0c13590b76206e55405f7cc6cb0f58766b4e8/proofs/oeis-a284049.lean#L3517-L3577 (via LTS Wiki)
-- The rearrangement works with any weight on the product.
theorem twisted_convolution (T : ℕ) (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 T, ((f * g) n : ℂ) * w n) =
      ∑ d ∈ Finset.Icc 1 T, (f d : ℂ) *
        ∑ e ∈ Finset.Icc 1 (T / d), (g e : ℂ) * w (d * e) := by
  let S := (Finset.Icc 1 T).sigma (fun n => n.divisorsAntidiagonal)
  let R := (Finset.Icc 1 T).sigma (fun d => Finset.Icc 1 (T / d))
  let φ (p : Σ _ : ℕ, ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨p.2.1, p.2.2⟩
  have hS (p : Σ _ : ℕ, ℕ × ℕ) (hp : p ∈ S) :
      0 < p.1 ∧ p.1 ≤ T ∧ p.2.1 * p.2.2 = p.1 := by
    obtain ⟨hn, hp⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
    exact ⟨hl, hu, (Nat.mem_divisorsAntidiagonal.mp hp).1⟩
  calc
    _ = ∑ p ∈ S, ((f p.2.1 : ℂ) * (g p.2.2 : ℂ)) * w p.1 := by
      dsimp only [S]
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro n _
      simp only [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    _ = ∑ p ∈ R, ((f p.1 : ℂ) * (g p.2 : ℂ)) * w (p.1 * p.2) := by
      refine Finset.sum_bij (fun p _ => φ p) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hn, hT, heq⟩ := hS p hp
        have hprod : 0 < p.2.1 * p.2.2 := by rwa [heq]
        have hd := Nat.pos_of_mul_pos_right hprod
        have he := Nat.pos_of_mul_pos_left hprod
        have hdT : p.2.1 ≤ T := (Nat.le_mul_of_pos_right _ he).trans (heq ▸ hT)
        apply Finset.mem_sigma.mpr
        refine ⟨Finset.mem_Icc.mpr ⟨hd, hdT⟩, Finset.mem_Icc.mpr ⟨he, ?_⟩⟩
        apply (Nat.le_div_iff_mul_le hd).2
        change p.2.2 * p.2.1 ≤ T
        simpa only [mul_comm p.2.2 p.2.1, heq] using hT
      · intro p hp z hz he
        have hpair₁ := congrArg (fun s : Σ _ : ℕ, ℕ => s.1) he
        have hpair₂ := congrArg (fun s : Σ _ : ℕ, ℕ => s.2) he
        change p.2.1 = z.2.1 at hpair₁
        change p.2.2 = z.2.2 at hpair₂
        have hfirst : p.1 = z.1 := by
          rw [← (hS p hp).2.2, ← (hS z hz).2.2, hpair₁, hpair₂]
        exact Sigma.ext hfirst (heq_of_eq (Prod.ext hpair₁ hpair₂))
      · intro p hp
        obtain ⟨hd, he⟩ := Finset.mem_sigma.mp hp
        have hd₀ := (Finset.mem_Icc.mp hd).1
        obtain ⟨he₀, heT⟩ := Finset.mem_Icc.mp he
        have hprod : 0 < p.1 * p.2 := Nat.mul_pos hd₀ he₀
        have hT : p.1 * p.2 ≤ T := by
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le hd₀).mp heT
        refine ⟨⟨p.1 * p.2, p.1, p.2⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
        · exact Finset.mem_Icc.mpr ⟨hprod, hT⟩
        · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hprod.ne'⟩
      · intro p hp
        dsimp only [φ]
        rw [(hS p hp).2.2]
    _ = _ := by
      dsimp only [R]
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _


/-- Projection to multiples by a complete set of additive characters. -/
lemma project (m N : ℕ) (hm : 0 < m) (f : ℕ → ℂ) (B : ℝ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ k ∈ Icc 1 (m*N), f k * z^k‖ ≤ B) :
    ‖∑ n ∈ Icc 1 N, f (m*n)‖ ≤ B := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let χ : ZMod m → ℂ := fun a => ZMod.stdAddChar a
  have hχ (a : ZMod m) : ‖χ a‖ = 1 := by simp [χ,ZMod.stdAddChar_apply,Circle.norm_coe]
  have ortho (k : ℕ) : ∑ a : ZMod m, χ a ^ k = if m ∣ k then (m : ℂ) else 0 := by
    have H := AddChar.sum_mulShift (k : ZMod m) (ZMod.isPrimitive_stdAddChar m)
    simpa only [χ, mul_comm _ (k : ZMod m), ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow,
      ZMod.natCast_eq_zero_iff, ZMod.card, Nat.cast_ite, Nat.cast_zero] using H
  have muls : ∑ k ∈ Icc 1 (m*N) with m ∣ k, f k = ∑ n ∈ Icc 1 N, f (m*n) := by
    symm
    refine sum_bij (fun n _ => m*n) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro n hn
      obtain ⟨a,b⟩ := mem_Icc.mp hn
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hm a,Nat.mul_le_mul_left m b⟩,dvd_mul_right _ _⟩
    · intro a _ b _ e
      exact Nat.eq_of_mul_eq_mul_left hm e
    · intro k hk
      obtain ⟨c,n,rfl⟩ := mem_filter.mp hk
      obtain ⟨p,q⟩ := mem_Icc.mp c
      exact ⟨n,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left p,Nat.le_of_mul_le_mul_left q hm⟩,rfl⟩
  have eq : ∑ a : ZMod m, ∑ k ∈ Icc 1 (m*N), f k * χ a ^ k =
      (∑ n ∈ Icc 1 N, f (m*n)) * (m : ℂ) := by
    rw [sum_comm, ← muls, sum_mul, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum,ortho]
    split <;> simp
  have bd := (norm_sum_le _ _).trans (sum_le_sum (s := (univ : Finset (ZMod m)))
    fun a _ => h (χ a) (hχ a))
  rw [eq,norm_mul,Complex.norm_natCast,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    mul_comm (m:ℝ) B] at bd
  exact le_of_mul_le_mul_right bd (by exact_mod_cast hm : (0:ℝ) < m)

lemma log_order {m n : ℕ} (h : m ≤ n) : Real.log m ≤ Real.log n := by
  rcases m.eq_zero_or_pos with e|p
  · simpa [e] using Real.log_natCast_nonneg n
  exact Real.log_le_log (by exact_mod_cast p) (by exact_mod_cast h)

/-- Discrete summation by parts in a form that includes the empty prefix. -/
lemma log_sum (f : ℕ → ℂ) (N : ℕ) (B : ℝ)
    (hp : ∀ k ≤ N, ‖∑ n ∈ Icc 1 k, f n‖ ≤ B) :
    ‖∑ n ∈ Icc 1 N, (Real.log n : ℂ) * f n‖ ≤ 2 * Real.log N * B := by
  let S := fun k => ∑ n ∈ Icc 1 k, f n
  let T := fun k : ℕ => ∑ n ∈ Icc 1 k, (Real.log n : ℂ) * f n
  have aux (k : ℕ) (hk : k ≤ N) : ‖T k - (Real.log k : ℂ) * S k‖ ≤ Real.log k * B := by
    induction k with
    | zero => simp [T,S]
    | succ k ih =>
      have step : T (k+1) - (Real.log (↑(k+1 : ℕ)) : ℂ) * S (k+1) =
          T k - (Real.log k : ℂ) * S k -
            ((Real.log (↑(k+1 : ℕ)) - Real.log k : ℝ) : ℂ) * S k := by
        dsimp only [S,T]
        rw [sum_Icc_succ_top (a := 1) (b := k) (by omega),sum_Icc_succ_top (a := 1) (b := k) (by omega),Complex.ofReal_sub]
        ring
      rw [step]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (log_order (Nat.le_succ k)))]
      exact (add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_left (hp k (by omega))
        (sub_nonneg.mpr (log_order (Nat.le_succ k))))).trans_eq (by ring)
  change ‖T N‖ ≤ _
  have h := norm_add_le (T N - (Real.log N : ℂ) * S N) ((Real.log N : ℂ) * S N)
  rw [sub_add_cancel,norm_mul,Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg N)] at h
  exact h.trans ((add_le_add (aux N le_rfl) (mul_le_mul_of_nonneg_left (hp N le_rfl)
    (Real.log_natCast_nonneg N))).trans_eq (by ring))


lemma on_multiples {A : ℝ} (ha : 0 < A)
    (fourier : ∀ (Y : ℕ) (z : ℂ), ‖z‖ = 1 →
      ‖∑ n ∈ Icc 1 Y, (-1 : ℂ) ^ (Nat.digits 2 n).sum * z^n‖ ≤ A * (Y:ℝ)^(7/8 : ℝ))
    {X m : ℕ} (hm : 0 < m) {z : ℂ} (hz : ‖z‖ = 1) (N : ℕ) (hn : N ≤ X/m) :
    ‖∑ n ∈ Icc 1 N, (-1 : ℂ) ^ (Nat.digits 2 (m*n)).sum * z^(m*n)‖ ≤
      A * (X:ℝ)^(7/8 : ℝ) := by
  apply project m N hm (fun k => (-1 : ℂ) ^ (Nat.digits 2 k).sum * z^k)
  intro y hy
  have e : m * N ≤ X := (Nat.mul_le_mul_left m hn).trans (Nat.mul_div_le X m)
  simp_rw [mul_assoc, ← mul_pow]
  exact (fourier (m*N) (z*y) (by rw [norm_mul,hz,hy,one_mul])).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast e) (by norm_num)) ha.le)


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c8f0c13590b76206e55405f7cc6cb0f58766b4e8/proofs/oeis-a284049.lean#L1039-L1050 (via LTS Wiki)
-- Any two truncations give the ring identity. The cutoff enters only in estimates.
lemma vaughan (u v : ArithmeticFunction ℝ) :
    vonMangoldt = v + u * ArithmeticFunction.log - u * v * ζ + (μ - u) * ((vonMangoldt - v) * ζ) := by
  rw [← vonMangoldt_mul_zeta]
  calc
    vonMangoldt = v + ((μ : ArithmeticFunction ℝ) * ζ) * (vonMangoldt - v) := by
      rw [coe_moebius_mul_coe_zeta, one_mul]
      ring
    _ = _ := by ring

lemma expand (X : ℕ) (w : ℕ → ℂ) (u v : ArithmeticFunction ℝ) :
    let S := fun f : ArithmeticFunction ℝ => ∑ n ∈ Icc 1 X, (f n : ℂ) * w n
    S vonMangoldt = S v + S (u * ArithmeticFunction.log) - S (u * v * ζ) +
      S ((μ - u) * ((vonMangoldt - v) * ζ)) := by
  intro S
  have add (f g : ArithmeticFunction ℝ) : S (f+g) = S f + S g := by
    simp only [S,ArithmeticFunction.add_apply,Complex.ofReal_add,add_mul,sum_add_distrib]
  have sub (f g : ArithmeticFunction ℝ) : S (f-g) = S f - S g := by
    have e (n : ℕ) : (f-g) n = f n - g n := rfl
    simp only [S,e,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
  exact (congrArg S (vaughan u v)).trans (by rw [add,sub,add])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c8f0c13590b76206e55405f7cc6cb0f58766b4e8/proofs/oeis-a284049.lean#L4540-L4611 (via LTS Wiki)
-- Coefficient estimates formulated using pointwise hypotheses on the two tails.
lemma moebius_one (n : ℕ) : |(μ : ArithmeticFunction ℝ) n| ≤ 1 := by
  rw [ArithmeticFunction.intCoe_apply]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

lemma short_product {u v : ArithmeticFunction ℝ} {U : ℕ}
    (hu : ∀ n, |u n| ≤ 1) (hv : ∀ n, 0 ≤ v n ∧ v n ≤ vonMangoldt n)
    (support : ∀ n, U < n → u n = 0 ∧ v n = 0) (m : ℕ) :
    |(u*v) m| ≤ Real.log m ∧ (U*U < m → (u*v) m = 0) := by
  rw [ArithmeticFunction.mul_apply]
  constructor
  · rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∑ p ∈ m.divisorsAntidiagonal, ‖u p.1 * v p.2‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ m.divisorsAntidiagonal, vonMangoldt p.2 := by
        refine sum_le_sum fun p _ => ?_
        rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hv p.2).1]
        simpa only [one_mul] using mul_le_mul (hu p.1) (hv p.2).2 (hv p.2).1 zero_le_one
      _ = Real.log m := by
        rw [Nat.sum_divisorsAntidiagonal' (fun _ d => vonMangoldt d), vonMangoldt_sum]
  · intro big
    refine sum_eq_zero fun p hp => ?_
    have eq := (Nat.mem_divisorsAntidiagonal.mp hp).1
    rcases le_or_gt p.1 U with a|a
    · have h : U < p.2 := by
        by_contra! b
        have := Nat.mul_le_mul a b
        omega
      rw [(support _ h).2,mul_zero]
    · rw [(support _ a).1,zero_mul]

lemma long_product {v : ArithmeticFunction ℝ} {U : ℕ}
    (hv : ∀ n, 0 ≤ v n ∧ v n ≤ vonMangoldt n)
    (small : ∀ n, n ≤ U → v n = vonMangoldt n) (m : ℕ) :
    |((vonMangoldt-v)*ζ) m| ≤ Real.log m ∧ (m ≤ U → ((vonMangoldt-v)*ζ) m = 0) := by
  rw [ArithmeticFunction.coe_mul_zeta_apply,← vonMangoldt_sum]
  have e (n : ℕ) : (vonMangoldt-v) n = vonMangoldt n - v n := rfl
  rw [abs_of_nonneg (sum_nonneg (fun n _ => by rw [e];exact sub_nonneg.mpr (hv n).2))]
  constructor
  · exact sum_le_sum fun n _ => by rw [e]; exact sub_le_self _ (hv n).1
  · intro h
    refine sum_eq_zero fun n hn => ?_
    obtain ⟨d,p⟩ := Nat.mem_divisors.mp hn
    rw [e,small n ((Nat.le_of_dvd (Nat.pos_of_ne_zero p) d).trans h),sub_self]

lemma short_sum {X U : ℕ} {f : ℕ → ℂ} {K : ℝ} (hk : 0 ≤ K)
    (zero : ∀ m, U < m → f m = 0)
    (bd : ∀ m ∈ Icc 1 X, ‖f m‖ ≤ K) :
    ‖∑ m ∈ Icc 1 X, f m‖ ≤ (U:ℝ) * K := by
  let D := (Icc 1 X).filter (· ≤ U)
  have sub : D ⊆ Icc 1 U := by
    intro m hm
    obtain ⟨a,b⟩ := mem_filter.mp hm
    exact mem_Icc.mpr ⟨(mem_Icc.mp a).1,b⟩
  have size := card_le_card sub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at size
  have h : (∑ m ∈ D, f m) = ∑ m ∈ Icc 1 X, f m :=
    sum_subset (filter_subset _ _) fun m hm nd =>
      zero m (lt_of_not_ge fun p => nd (mem_filter.mpr ⟨hm,p⟩))
  rw [← h]
  have b := (norm_sum_le D f).trans (sum_le_sum (fun m hm => bd m (mem_filter.mp hm).1))
  rw [sum_const,nsmul_eq_mul] at b
  exact b.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast size) hk)


/-- The short cutoff version works for any weight of norm one. -/
lemma vaughan_estimate {X U : ℕ} (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = 1)
    {B T : ℝ} (hb : 0 ≤ B)
    (prefixes : ∀ m : ℕ, 0 < m → ∀ k ≤ X/m, ‖∑ n ∈ Icc 1 k, w (m*n)‖ ≤ B)
    (bilinear : ∀ a b : ℕ → ℝ, (∀ m, |a m| ≤ 1) → (∀ n, |b n| ≤ Real.log n) →
      (∀ k : ℕ, k ≤ U → a k = 0 ∧ b k = 0) →
      ‖∑ m ∈ Icc 1 X, (a m : ℂ) * ∑ n ∈ Icc 1 (X/m), (b n : ℂ) * w (m*n)‖ ≤ T) :
    ‖∑ n ∈ Icc 1 X, (vonMangoldt n : ℂ) * w n‖ ≤
      (U:ℝ)^2 + 3 * (U:ℝ)^2 * Real.log X * B + T := by
  let u : ArithmeticFunction ℝ :=
    ⟨fun n => if n ≤ U then (μ : ArithmeticFunction ℝ) n else 0, by simp⟩
  let v : ArithmeticFunction ℝ :=
    ⟨fun n => if n ≤ U then vonMangoldt n else 0, by simp⟩
  let S := fun f : ArithmeticFunction ℝ => ∑ n ∈ Icc 1 X, (f n : ℂ) * w n
  have eu (n : ℕ) : u n = if n ≤ U then (μ : ArithmeticFunction ℝ) n else 0 := rfl
  have ev (n : ℕ) : v n = if n ≤ U then vonMangoldt n else 0 := rfl
  have hu (n : ℕ) : |u n| ≤ 1 := by
    rw [eu]; split
    · exact moebius_one n
    · simp
  have hv (n : ℕ) : 0 ≤ v n ∧ v n ≤ vonMangoldt n := by
    rw [ev]; split <;> simp [vonMangoldt_nonneg]
  have small (n : ℕ) (h : n ≤ U) : v n = vonMangoldt n := by rw [ev,if_pos h]
  have stop (n : ℕ) (h : U < n) : u n = 0 ∧ v n = 0 := by simp [eu,ev,h.not_ge]
  have p := short_product hu hv stop
  have q := long_product hv small
  have logX := Real.log_natCast_nonneg X
  have hu2 : (U : ℝ) ≤ (U : ℝ)^2 := by
    exact_mod_cast (show U ≤ U^2 by nlinarith)
  have s₀ : ‖S v‖ ≤ (U:ℝ)^2 := by
    unfold S
    rw [sq]
    apply short_sum (by positivity)
    · intro m hm
      rw [(stop m hm).2,Complex.ofReal_zero,zero_mul]
    · intro m _
      rw [norm_mul,hw, mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hv m).1]
      rcases le_or_gt m U with h|h
      · exact (hv m).2.trans (vonMangoldt_le_log.trans
          ((log_order h).trans (Real.log_le_self (by positivity))))
      · rw [(stop m h).2]; positivity
  have s₁ : ‖S (u * ArithmeticFunction.log)‖ ≤ (U:ℝ) * (2 * Real.log X * B) := by
    unfold S
    rw [twisted_convolution]
    apply short_sum (by positivity)
    · intro m hm
      rw [(stop m hm).1,Complex.ofReal_zero,zero_mul]
    · intro m hm
      have i := (mem_Icc.mp hm).1
      have a := log_sum (fun n => w (m*n)) (X/m) B (prefixes m i)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      simp only [ArithmeticFunction.log_apply]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hu m)).trans
        (a.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (log_order (Nat.div_le_self X m)) (by norm_num)) hb))
  have s₂ : ‖S (u*v*ζ)‖ ≤ ((U*U:ℕ):ℝ) * (Real.log X * B) := by
    unfold S
    rw [twisted_convolution]
    apply short_sum (by positivity)
    · intro m hm
      rw [(p m).2 hm,Complex.ofReal_zero,zero_mul]
    · intro m hm
      obtain ⟨a,b⟩ := mem_Icc.mp hm
      have e : ∑ n ∈ Icc 1 (X/m), ((ζ : ArithmeticFunction ℝ) n : ℂ) * w (m*n) =
          ∑ n ∈ Icc 1 (X/m), w (m*n) := by
        refine sum_congr rfl fun n hn => ?_
        have pos := (mem_Icc.mp hn).1
        simp [natCoe_apply,zeta_apply_ne (show n ≠ 0 by omega)]
      rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul ((p m).1.trans (log_order b)) (prefixes m a _ le_rfl) (norm_nonneg _) logX
  have s₃ : ‖S ((μ-u)*((vonMangoldt-v)*ζ))‖ ≤ T := by
    unfold S
    rw [twisted_convolution]
    have e (n : ℕ) : ((μ : ArithmeticFunction ℝ)-u) n = (μ : ArithmeticFunction ℝ) n - u n := rfl
    apply bilinear (fun n => ((μ : ArithmeticFunction ℝ)-u) n)
      (fun n => ((vonMangoldt-v)*ζ) n) _ (fun n => (q n).1)
    · intro k hk
      exact ⟨by rw [e,eu,if_pos hk,sub_self],(q k).2 hk⟩
    · intro n
      rw [e,eu];split
      · simp
      · rw [sub_zero];exact moebius_one n
  change ‖S vonMangoldt‖ ≤ _
  have eq : S vonMangoldt = S v + S (u*ArithmeticFunction.log) - S (u*v*ζ) +
      S ((μ-u)*((vonMangoldt-v)*ζ)) := expand X w u v
  rw [eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ s₃)
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add s₀ s₁)) s₂).trans ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hu2 (show 0 ≤ Real.log X * B by positivity)]


lemma combine {x A B η : ℝ} (hx : 1 ≤ x) (ha : 0 < A) (hb : 0 < B)
    (U : ℕ) (hu : (U:ℝ) ≤ x^(1/32 : ℝ)) :
    (U:ℝ)^2 + 3 * (U:ℝ)^2 * Real.log x * (A * x^(7/8 : ℝ)) + B * x^(1-η) ≤
      (1 + 96*A + B) * x^(1-min (1/32 : ℝ) η) := by
  have x0 : 0 ≤ x := by linarith
  have xp : 0 < x := by linarith
  have sqU : (U:ℝ)^2 ≤ x^(1/16 : ℝ) := by
    calc
      _ ≤ (x^(1/32 : ℝ))^2 := by gcongr
      _ = _ := by rw [← Real.rpow_mul_natCast x0]; norm_num
  have hl : Real.log x ≤ 32 * x^(1/32 : ℝ) := by
    have := Real.log_le_rpow_div x0 (by norm_num : (0:ℝ) < 1/32)
    linarith
  have mainTerm : 3 * (U:ℝ)^2 * Real.log x * (A * x^(7/8 : ℝ)) ≤
      96 * A * x^(31/32 : ℝ) := by
    calc
      _ ≤ 3 * x^(1/16 : ℝ) * (32 * x^(1/32 : ℝ)) * (A * x^(7/8 : ℝ)) := by
        have := Real.log_nonneg hx
        gcongr
      _ = 96 * A * (x^(1/16 : ℝ) * x^(1/32 : ℝ) * x^(7/8 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add xp, ← Real.rpow_add xp];norm_num
  have lo := min_le_left (1/32 : ℝ) η
  have hi := min_le_right (1/32 : ℝ) η
  rw [add_mul, add_mul, one_mul]
  refine add_le_add (add_le_add (sqU.trans ?_) (mainTerm.trans ?_)) ?_
  · exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
      (by positivity)
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hb.le

theorem main : H1 → H2 → OMA.R_oeis_a177800_R1_H1_R1.H1 := by
  rintro ⟨A,ha,hA⟩ ⟨η,hη,B,hb,hB⟩
  refine ⟨min (1/32 : ℝ) η, lt_min (by norm_num) hη, 1 + 96*A + B, by positivity, ?_⟩
  intro X β hX
  let z := Complex.exp (2 * Real.pi * Complex.I * β)
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  let w : ℕ → ℂ := fun n => (-1 : ℂ) ^ (Nat.digits 2 n).sum * z^n
  have hw (n) : ‖w n‖ = 1 := by simp [w,norm_pow,hz]
  have eq (n : ℕ) : (vonMangoldt n : ℝ) * ((-1:ℂ)^(Nat.digits 2 n).sum) *
      Complex.exp (2 * Real.pi * Complex.I * β * n) = (vonMangoldt n : ℂ) * w n := by
    dsimp only [w,z]
    rw [← Complex.exp_nat_mul,mul_comm (n:ℂ),mul_assoc]
  simp_rw [eq]
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  let U := ⌊(X:ℝ)^(1/32 : ℝ)⌋₊
  have h₁ (m : ℕ) (hm : 0 < m) (k : ℕ) (hk : k ≤ X/m) :
      ‖∑ n ∈ Icc 1 k, w (m*n)‖ ≤ A*(X:ℝ)^(7/8 : ℝ) :=
    on_multiples ha hA hm hz k hk
  exact (vaughan_estimate (U := U) w hw (by positivity : 0 ≤ A*(X:ℝ)^(7/8 : ℝ))
    h₁ (hB X z hX hz)).trans (combine hx ha hb U (Nat.floor_le (by positivity)))

end OMA.R_oeis_a177800_R1_H1_R1_H1_R1
