import OMAReductions.R_oeis_a159825_R1

-- Step oeis-a159825.R1.H2: hypothesis H2 of reduction oeis-a159825.R1
-- Credit: @minimumnz
-- H2 := ∀ x : ℝ, Transcendental ℚ x →     ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n →       (GenContFract.of x).partDens.get? (n + p) = (GenContFract.of x).partDens.get? n

namespace QuotientCF
open GenContFract Polynomial
noncomputable def q (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => (Int.fract (q x n))⁻¹

variable {x : ℝ} (hx : Transcendental ℚ x)
include hx

lemma tr (i : ℕ) : Transcendental ℚ (q x i) := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    intro h
    rw [q] at h
    have hh := h.inv
    rw [inv_inv] at hh
    apply ih
    simpa only [Int.floor_add_fract] using (isAlgebraic_intCast ⌊q x i⌋).add hh

lemma fp (i : ℕ) : 0 < Int.fract (q x i) := by
  apply Int.fract_pos.mpr
  intro h
  apply tr hx i
  rw [h]
  exact isAlgebraic_intCast _

lemma large (i : ℕ) : 1 < q x (i+1) := by
  rw [q]
  exact (one_lt_inv₀ (fp hx i)).mpr (Int.fract_lt_one _)

lemma stream (i : ℕ) : IntFractPair.stream x i = some (IntFractPair.of (q x i)) := by
  induction i with
  | zero => exact IntFractPair.stream_zero x
  | succ i ih => exact IntFractPair.stream_succ_of_some ih (fp hx i).ne'

lemma digit (i : ℕ) :
    (GenContFract.of x).partDens.get? i = some (⌊q x (i+1)⌋ : ℝ) := by
  rw [partDens,Stream'.Seq.map_get?,get?_of_eq_some_of_succ_get?_intFractPair_stream (stream hx i.succ)]
  rfl

lemma step (i : ℕ) : (q x i - ⌊q x i⌋) * q x (i+1) = 1 := by
  rw [q]
  exact mul_inv_cancel₀ (fp hx i).ne'

lemma prod (i : ℕ) : 2 ≤ q x (i+1)*q x (i+2) := by
  have h : (1:ℝ) ≤ ⌊q x (i+1)⌋ := by exact_mod_cast Int.floor_pos.mpr (large hx i).le
  have ht := large hx (i+1)
  nlinarith only [step hx (i+1),ht,mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ q x (i+2))]

lemma growth (i j : ℕ) (h : ⌊q x i⌋ = ⌊q x j⌋) :
    |q x (i+1)-q x (j+1)| = |q x i-q x j| * (q x (i+1)*q x (j+1)) := by
  have eq : q x (i+1)-q x (j+1) =
      (q x j-q x i)*(q x (i+1)*q x (j+1)) := by
    have hi := step hx i
    rw [h] at hi
    linear_combination q x (j+1)*hi - q x (i+1)*step hx j
  rw [eq,abs_mul,abs_sub_comm (q x j),abs_of_pos (mul_pos
    (zero_lt_one.trans (large hx i)) (zero_lt_one.trans (large hx j)))]

lemma unique (i j : ℕ) (h : ∀ n, ⌊q x (i+n)⌋ = ⌊q x (j+n)⌋) : q x i = q x j := by
  have amp (n : ℕ) : 4^n * |q x i-q x j| ≤ |q x (i+2*n)-q x (j+2*n)| := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc j]
      rw [growth hx (i+2*n+1) (j+2*n+1) (by simpa [Nat.add_assoc] using h (2*n+1)),
        growth hx _ _ (h (2*n))]
      have hp := mul_le_mul (prod hx (i+2*n)) (prod hx (j+2*n)) (by norm_num) (by
        have := prod hx (i+2*n); linarith)
      rw [pow_succ]
      convert mul_le_mul ih hp (by norm_num) (abs_nonneg _) using 1 <;> first | rfl | ring1
  by_contra hn
  have hd := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1 / |q x i-q x j|) (by norm_num : (1:ℝ) < 4)
  have ha := ((div_lt_iff₀ hd).mp hn).trans_le (amp n)
  have hh : (⌊q x (i+2*n)⌋ : ℝ) = ⌊q x (j+2*n)⌋ := by rw [h]
  have bound (t : ℕ) : q x t < ⌊q x t⌋ + (1:ℝ) := Int.lt_floor_add_one _
  have hu : |q x (i+2*n)-q x (j+2*n)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [bound (i+2*n),bound (j+2*n),Int.floor_le (q x (i+2*n)),Int.floor_le (q x (j+2*n))]
  exact (lt_asymm ha hu)

/-- Clearing denominators in a nonempty string of digits. After the first digit
the partial denominators are positive, hence the bottom left entry stays positive. -/
lemma matrix (i p : ℕ) (hp : 1 ≤ p) :
    ∃ a b c d : ℤ, 0 < c ∧ 0 ≤ d ∧
      q x i * (c * q x (i+p) + d) = a * q x (i+p) + b := by
  induction p,hp using Nat.le_induction with
  | base =>
    refine ⟨⌊q x i⌋,1,1,0,by decide,by decide,?_⟩
    push_cast
    linear_combination step hx i
  | succ k hk ih =>
    obtain ⟨a,b,c,d,hc,hd,he⟩ := ih
    let t := ⌊q x (i+k)⌋
    have ht : 0 < t := by
      apply Int.floor_pos.mpr
      rw [show i+k=i+(k-1)+1 by omega]
      exact (large hx _).le
    refine ⟨a*t+b,a,c*t+d,c,by positivity,hc.le,?_⟩
    rw [← Nat.add_assoc]
    push_cast
    dsimp [t]
    linear_combination q x (i+k+1)*he - (q x i * c - a) * step hx (i+k)

lemma no_return (i p : ℕ) (hp : 0 < p) : q x (i+p) ≠ q x i := by
  intro eq
  obtain ⟨a,b,c,d,hc,_,he⟩ := matrix hx i p hp
  rw [eq] at he
  apply tr hx i
  refine ⟨C (c:ℚ)*X^2 + C ((d:ℚ)-a)*X - C (b:ℚ),?_,?_⟩
  · intro hz
    have hf := congrArg (fun P : ℚ[X] => P.coeff 2) hz
    simp only [coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at hf
    norm_num at hf
    exact hc.ne' hf
  · simp
    linear_combination he

end QuotientCF

open QuotientCF

theorem OMA.solution : OMA.R_oeis_a159825_R1.H2 := by
  rintro x hx ⟨N,p,hp,h⟩
  apply no_return hx (N+1) p hp
  apply QuotientCF.unique hx
  intro k
  have hh := h (N+k) (by omega)
  rw [digit hx,digit hx,Option.some.injEq,Int.cast_inj] at hh
  rwa [show N+1+p+k = N+k+p+1 by omega,show N+1+k = N+k+1 by omega]
