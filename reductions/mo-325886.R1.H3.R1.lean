import OMAReductions.R_mo_325886_R1

/-!
# Hucht's Euler product, degree by degree

The fourth power of the generating function of the Cauchy minors has integral
coefficients: the coefficient of degree n is the number of ordinary partitions
of n. H2 isolates this finite algebraic identity. One obtains it on paper by
expanding exp(-∑ p_m²/(2m)) in Schur functions, evaluating its Hall norm and
splitting its Frobenius hook determinants by parity. H1 is Euler's ordinary
partition product evaluated inside the disk. Nonnegative summation and extraction
of the unique nonnegative fourth root give the original unconditional sum.
-/

namespace OMA.R_mo_325886_R1_H3_R1
open scoped ENNReal

/-- The usual generating series of ordinary integer partitions at a real interior point. -/
def H1 : Prop :=
  ∀ T : ℝ, 0 < T → T < 1 →
    HasSum (fun n : ℕ => (Fintype.card (Nat.Partition n) : ℝ)*T^n)
      ((∏' k : ℕ, (1-T^(k+1)))⁻¹)

/-- The fourth convolution of the rational minor weights counts ordinary partitions. -/
def H2 : Prop :=
  let w (n : ℕ) : ℚ := ∏ k ∈ Finset.range n, (2*(k : ℚ)+1)/(2*(k+1))
  let u (i : ℕ) : ℚ := i + 1/4
  let v (j : ℕ) : ℚ := j + 3/4
  let row (i : ℕ) := w i * u i
  let col (j : ℕ) := (2*j+1 : ℚ) * w j
  let vand (f : ℕ → ℚ) (s : Finset ℕ) := ∏ i ∈ s, ∏ j ∈ s.filter (i < ·), (f j - f i)
  let weight (r c : Finset ℕ) : ℚ := if r.card = c.card then
    ((∏ i ∈ r, row i) * (∏ j ∈ c, col j) *
      vand (fun i => u i ^ 2) r * vand (fun j => v j ^ 2) c /
      (∏ i ∈ r, ∏ j ∈ c, (u i ^ 2 - v j ^ 2))) ^ 2 else 0
  let I := Finset ℕ × Finset ℕ
  let D (s : I) := s.1.card + s.1.sum id + s.2.sum id
  let W (s : I) := ENNReal.ofReal (weight s.1 s.2 : ℝ)
  ∀ n : ℕ, (∑' z : {z : (I×I)×(I×I) // (D z.1.1+D z.1.2)+(D z.2.1+D z.2.2)=n},
    (W z.val.1.1*W z.val.1.2)*(W z.val.2.1*W z.val.2.2)) = Fintype.card (Nat.Partition n)


open MeasureTheory Set
open scoped ENNReal
namespace HuchtQuartic

lemma pair_sum {α β : Type*} (a : α → ℝ≥0∞) (b : β → ℝ≥0∞) :
    (∑' x : α×β, a x.1*b x.2) = (∑' i, a i)*(∑' j,b j) := by
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]

/-- Regroup four copies of a positive series by the sum of their integer degrees. -/
lemma quartic_evaluate {ι : Type*} (w : ι → ℝ≥0∞) (d : ι → ℕ) (x : ℝ≥0∞) (p : ℕ → ℝ≥0∞)
    (coeff : ∀ n : ℕ, (∑' z : {z : (ι×ι)×(ι×ι) // (d z.1.1+d z.1.2)+(d z.2.1+d z.2.2)=n},
      (w z.val.1.1*w z.val.1.2)*(w z.val.2.1*w z.val.2.2)) = p n) :
    (∑' i, w i*x^(d i))^4 = ∑' n, p n*x^n := by
  let f := fun i => w i*x^(d i)
  let v := fun j : ι×ι => f j.1*f j.2
  let deg := fun z : (ι×ι)×(ι×ι) => (d z.1.1+d z.1.2)+(d z.2.1+d z.2.2)
  let weight := fun z : (ι×ι)×(ι×ι) => (w z.1.1*w z.1.2)*(w z.2.1*w z.2.2)
  have mul (z : (ι×ι)×(ι×ι)) : v z.1*v z.2 = weight z*x^(deg z) := by
    simp only [v,f,weight,deg,pow_add]
    ring
  calc
    _ = (∑' j, v j)*(∑' j,v j) := by
      dsimp only [v]
      rw [pair_sum f f]
      dsimp only [f]
      ring
    _ = ∑' z : (ι×ι)×(ι×ι), v z.1*v z.2 := (pair_sum v v).symm
    _ = ∑' z, weight z*x^(deg z) := tsum_congr mul
    _ = ∑' n, ∑' z : deg ⁻¹' {n}, weight z.val*x^(deg z.val) :=
      (ENNReal.tsum_fiberwise _ deg).symm
    _ = _ := by
      apply tsum_congr
      intro n
      have e (z : deg ⁻¹' {n}) : deg z.val = n := z.property
      simp_rw [e]
      rw [ENNReal.tsum_mul_right]
      exact congrArg (· * x^n) (coeff n)

/-- A fourth-power identity for nonnegative coefficients yields a genuine
unconditional sum after evaluation, including summability of its terms. -/
lemma hasSum_of_quartic {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0≤w i) (d : ι → ℕ)
    {x P : ℝ} (hx : 0≤x) (hP : 0≤P)
    (part : HasSum (fun n : ℕ => (Fintype.card (Nat.Partition n):ℝ)*x^n) P⁻¹)
    (coeff : ∀ n : ℕ, (∑' z : {z : (ι×ι)×(ι×ι) // (d z.1.1+d z.1.2)+(d z.2.1+d z.2.2)=n},
      (ENNReal.ofReal (w z.val.1.1)*ENNReal.ofReal (w z.val.1.2))*
      (ENNReal.ofReal (w z.val.2.1)*ENNReal.ofReal (w z.val.2.2))) = Fintype.card (Nat.Partition n)) :
    HasSum (fun i => w i*x^(d i)) (P^(-(1/4 : ℝ))) := by
  let a (i : ι) := ENNReal.ofReal (w i*x^(d i))
  have terms (i : ι) : a i = ENNReal.ofReal (w i)*(ENNReal.ofReal x)^(d i) := by
    simp [a,ENNReal.ofReal_mul (hw i),ENNReal.ofReal_pow hx]
  have part' := congrArg ENNReal.ofReal part.tsum_eq
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) part.summable] at part'
  have hfour : (∑' i,a i)^4=ENNReal.ofReal P⁻¹ := by
    rw [tsum_congr terms]
    apply (quartic_evaluate _ d _ _ coeff).trans
    convert part' using 1
    apply tsum_congr
    intro n
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow hx]
    simp
  have finite : (∑' i,a i) ≠ ∞ := by
    intro top
    rw [top] at hfour
    simp at hfour
  have realSum := ENNReal.hasSum_toReal finite
  have hpow := congrArg ENNReal.toReal hfour
  rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal (inv_nonneg.mpr hP)] at hpow
  have root : (∑' i,a i).toReal = P^(-(1/4 : ℝ)) := by
    apply (pow_left_inj₀ ENNReal.toReal_nonneg (Real.rpow_nonneg hP _) (by decide : 4≠0)).mp
    rw [hpow,← Real.rpow_mul_natCast hP]
    norm_num [Real.rpow_neg_one]
  rw [← ENNReal.tsum_toReal_eq (fun i => ENNReal.ne_top_of_tsum_ne_top finite i),root] at realSum
  simpa only [a,ENNReal.toReal_ofReal (mul_nonneg (hw _) (pow_nonneg hx _))] using realSum

end HuchtQuartic

theorem main : H1 → H2 → OMA.R_mo_325886_R1.H3 := by
  intro h₁ h₂ q hq hq1
  let w (n : ℕ) : ℚ := ∏ k ∈ Finset.range n, (2*(k : ℚ)+1)/(2*(k+1))
  let u (i : ℕ) : ℚ := i + 1/4
  let v (j : ℕ) : ℚ := j + 3/4
  let row (i : ℕ) := w i * u i
  let col (j : ℕ) := (2*j+1 : ℚ) * w j
  let vand (f : ℕ → ℚ) (s : Finset ℕ) := ∏ i ∈ s, ∏ j ∈ s.filter (i < ·), (f j - f i)
  let weight (r c : Finset ℕ) : ℚ := if r.card = c.card then
    ((∏ i ∈ r, row i) * (∏ j ∈ c, col j) *
      vand (fun i => u i ^ 2) r * vand (fun j => v j ^ 2) c /
      (∏ i ∈ r, ∏ j ∈ c, (u i ^ 2 - v j ^ 2))) ^ 2 else 0
  let d (s : Finset ℕ × Finset ℕ) := s.1.card + s.1.sum id + s.2.sum id
  let W (s : Finset ℕ × Finset ℕ) := (weight s.1 s.2 : ℝ)
  have pos (s) : 0 ≤ W s := by
    dsimp only [W,weight]
    split_ifs <;> positivity
  have hq2 : q^2 < 1 := by nlinarith [sq_nonneg (1-q),mul_pos (sub_pos.mpr hq1) (by linarith : 0<1+q)]
  have hp : 0 ≤ ∏' k : ℕ, (1-(q^2)^(k+1)) :=
    tprod_nonneg (fun k => sub_nonneg.mpr (pow_le_one₀ (sq_nonneg q) hq2.le))
  have hs := HuchtQuartic.hasSum_of_quartic W pos d (sq_nonneg q) hp (h₁ (q^2) (sq_pos_of_pos hq) hq2) h₂
  simpa only [← pow_mul] using hs

end OMA.R_mo_325886_R1_H3_R1
