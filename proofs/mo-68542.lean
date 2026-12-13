import OMAStatements.S_mo_68542

-- Problem: maximization of a quadratic function with a quadratic constraint
-- Statement: statements/mo-68542.lean
-- Credit: @mjkang-estrella

namespace OMA.S_mo_68542

open scoped BigOperators
open Set

private def coordSq {ι : Type*} [Fintype ι] (x : ι → ℂ) : ℝ :=
  ∑ i, Complex.normSq (x i)

private def coordValue {ι : Type*} [Fintype ι] (d : ι → ℝ) (c x : ι → ℂ) : ℝ :=
  ∑ i, (d i * Complex.normSq (x i) + 2 * (star (c i) * x i).re)

private def Certificate {ι : Type*} [Fintype ι]
    (d : ι → ℝ) (c x : ι → ℂ) (r μ : ℝ) : Prop :=
  0 ≤ μ ∧ (∀ i, d i ≤ μ) ∧
    (∀ i, ((μ - d i : ℝ) : ℂ) * x i = c i) ∧ μ * (coordSq x - r) = 0

private theorem coordSq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    0 ≤ coordSq x :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (x i)

private theorem coordSq_eq_zero {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    coordSq x = 0 ↔ x = 0 := by
  rw [coordSq, Fintype.sum_eq_zero_iff_of_nonneg (fun i => Complex.normSq_nonneg (x i))]
  exact ⟨fun h => funext fun i => Complex.normSq_eq_zero.mp (congrFun h i),
    fun h => by rw [h]; exact funext fun _ => Complex.normSq_zero⟩

private theorem scalar_gap (d μ : ℝ) (c x y : ℂ)
    (h : ((μ - d : ℝ) : ℂ) * x = c) :
    (d * Complex.normSq x + 2 * (star c * x).re) -
      (d * Complex.normSq y + 2 * (star c * y).re) =
      μ * (Complex.normSq x - Complex.normSq y) + (μ - d) * Complex.normSq (x - y) := by
  rw [← h]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

private theorem coord_gap {ι : Type*} [Fintype ι] {d : ι → ℝ} {c x : ι → ℂ}
    {r μ : ℝ} (h : Certificate d c x r μ) (y : ι → ℂ) :
    coordValue d c x - coordValue d c y =
      μ * (coordSq x - coordSq y) +
        ∑ i, (μ - d i) * Complex.normSq (x i - y i) := by
  unfold coordValue coordSq
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => scalar_gap (d i) μ (c i) (x i) (y i) (h.2.2.1 i)

private theorem slack_gap {ι : Type*} [Fintype ι] {d : ι → ℝ} {c x y : ι → ℂ}
    {r μ : ℝ} (h : Certificate d c x r μ) (hy : coordSq y ≤ r) :
    0 ≤ μ * (coordSq x - coordSq y) := by
  calc
    0 ≤ μ * (r - coordSq y) := mul_nonneg h.1 (sub_nonneg.mpr hy)
    _ = μ * (coordSq x - coordSq y) := by linarith only [h.2.2.2]

private theorem shift_nonneg {ι : Type*} {d : ι → ℝ} {x y : ι → ℂ} {μ : ℝ}
    (hd : ∀ i, d i ≤ μ) (i : ι) :
    0 ≤ (μ - d i) * Complex.normSq (x i - y i) :=
  mul_nonneg (sub_nonneg.mpr (hd i)) (Complex.normSq_nonneg _)

private theorem certificate_optimal {ι : Type*} [Fintype ι] {d : ι → ℝ} {c x y : ι → ℂ}
    {r μ : ℝ} (h : Certificate d c x r μ) (hy : coordSq y ≤ r) :
    coordValue d c y ≤ coordValue d c x := by
  apply sub_nonneg.mp
  rw [coord_gap h y]
  exact add_nonneg (slack_gap h hy) (Finset.sum_nonneg fun i _ => shift_nonneg h.2.1 i)

private theorem certificate_of_eq {ι : Type*} [Fintype ι] {d : ι → ℝ} {c x y : ι → ℂ}
    {r μ : ℝ} (h : Certificate d c x r μ) (hy : coordSq y ≤ r)
    (heq : coordValue d c x = coordValue d c y) : Certificate d c y r μ := by
  have hg := coord_gap h y
  rw [heq, sub_self] at hg
  have ht : ∀ i, 0 ≤ (μ - d i) * Complex.normSq (x i - y i) := shift_nonneg h.2.1
  have hs : 0 ≤ ∑ i, (μ - d i) * Complex.normSq (x i - y i) :=
    Finset.sum_nonneg fun i _ => ht i
  have hz : (∑ i, (μ - d i) * Complex.normSq (x i - y i)) = 0 := by
    linarith only [hg, slack_gap h hy, hs]
  have hterm := (Fintype.sum_eq_zero_iff_of_nonneg ht).mp hz
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · intro i
    rcases mul_eq_zero.mp (congrFun hterm i) with hshift | hi
    · have hc : c i = 0 := by simpa [hshift] using (h.2.2.1 i).symm
      simp [hshift, hc]
    · rw [← sub_eq_zero.mp (Complex.normSq_eq_zero.mp hi)]
      exact h.2.2.1 i
  · linarith only [h.2.2.2, hg, hz]

private noncomputable def quotient {ι : Type*} (d : ι → ℝ) (c : ι → ℂ) (t : ℝ) (i : ι) : ℂ :=
  c i / ((t - d i : ℝ) : ℂ)

private theorem quotientSq {ι : Type*} [Fintype ι] (d : ι → ℝ) (c : ι → ℂ) (t : ℝ) :
    coordSq (quotient d c t) = ∑ i, Complex.normSq (c i) / (t - d i)^2 := by
  simp only [coordSq, quotient, Complex.normSq_div, Complex.normSq_ofReal, pow_two]

private theorem quotient_solves {ι : Type*} {d : ι → ℝ} {c : ι → ℂ} {t : ℝ}
    (h : ∀ i, t = d i → c i = 0) (i : ι) :
    ((t - d i : ℝ) : ℂ) * quotient d c t i = c i := by
  by_cases hi : t = d i
  · simp [quotient, hi, h i hi]
  · have hden : ((t - d i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hi
    rw [quotient, mul_div_cancel₀ _ hden]

private theorem quotient_continuous {ι : Type*} [Fintype ι] {d : ι → ℝ} {c : ι → ℂ}
    {s : Set ℝ} (h : ∀ t ∈ s, ∀ i, t = d i → c i = 0) :
    ContinuousOn (fun t => coordSq (quotient d c t)) s := by
  simp_rw [quotientSq]
  apply continuousOn_finsetSum
  intro i _
  by_cases hi : c i = 0
  · simp [hi, continuousOn_const]
  · exact continuousOn_const.div
      (((continuous_id.sub continuous_const).pow 2).continuousOn) fun t ht =>
        pow_ne_zero _ (sub_ne_zero.mpr fun he => hi (h t ht i he))

private theorem quotient_small {ι : Type*} [Fintype ι] {d : ι → ℝ} (c : ι → ℂ)
    {L r : ℝ} (hd : ∀ i, d i ≤ L) (hr : 0 < r) :
    ∃ t, L < t ∧ coordSq (quotient d c t) < r := by
  let k : ℝ := 1 + coordSq c / r
  have hk : 1 ≤ k := le_add_of_nonneg_right (div_nonneg (coordSq_nonneg c) hr.le)
  have hk0 : 0 < k := by linarith
  refine ⟨L + k, lt_add_of_pos_right _ hk0, ?_⟩
  rw [quotientSq]
  calc
    (∑ i, Complex.normSq (c i) / (L + k - d i)^2) ≤
        ∑ i, Complex.normSq (c i) / k := by
      apply Finset.sum_le_sum
      intro i _
      have hi : k ≤ L + k - d i := by linarith [hd i]
      exact div_le_div_of_nonneg_left (Complex.normSq_nonneg _) hk0 (by nlinarith)
    _ = coordSq c / k := by rw [coordSq, Finset.sum_div]
    _ < r := by
      apply (div_lt_iff₀ hk0).mpr
      have h : coordSq c / r * r = coordSq c := div_mul_cancel₀ _ hr.ne'
      dsimp [k]
      nlinarith

private theorem certificate_exists {ι : Type*} [Fintype ι] (d : ι → ℝ) (c : ι → ℂ)
    {r : ℝ} (hr : 0 < r) :
    ∃ x μ, coordSq x ≤ r ∧ Certificate d c x r μ := by
  classical
  let weights : Finset ℝ := insert 0 (Finset.univ.image d)
  let hweights : weights.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let L : ℝ := weights.max' hweights
  have hL : 0 ≤ L := weights.le_max' 0 (Finset.mem_insert_self _ _)
  have hd : ∀ i, d i ≤ L := fun i =>
    weights.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem d (Finset.mem_univ i)))
  have htop : 0 < L → ∃ i, d i = L := by
    intro hpos
    have hm := weights.max'_mem hweights
    rcases Finset.mem_insert.mp hm with hzero | himage
    · exact (hpos.ne' hzero).elim
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp himage
      exact ⟨i, hi⟩
  -- A quotient with large norm and no pole gives a root by continuity.
  have root (a : ℝ) (ha : L ≤ a) (hlarge : r ≤ coordSq (quotient d c a))
      (hzero : ∀ i, a = d i → c i = 0) :
      ∃ x μ, coordSq x ≤ r ∧ Certificate d c x r μ := by
    obtain ⟨b, hb, hbsmall⟩ := quotient_small (L := a) c (fun i => (hd i).trans ha) hr
    have hden : ∀ t ∈ Icc a b, ∀ i, t = d i → c i = 0 := by
      intro t ht i hi
      exact hzero i (le_antisymm (hi ▸ ht.1) ((hd i).trans ha))
    obtain ⟨μ, hμ, hnorm⟩ :=
      intermediate_value_Icc' hb.le (quotient_continuous hden) ⟨hbsmall.le, hlarge⟩
    change coordSq (quotient d c μ) = r at hnorm
    have hLa := ha.trans hμ.1
    exact ⟨quotient d c μ, μ, hnorm.le, hL.trans hLa, fun i => (hd i).trans hLa,
      quotient_solves (hden μ hμ), by rw [hnorm, sub_self, mul_zero]⟩
  by_cases htopzero : ∀ i, d i = L → c i = 0
  · have hz : ∀ i, L = d i → c i = 0 := fun i hi => htopzero i hi.symm
    by_cases hn : r ≤ coordSq (quotient d c L)
    · exact root L le_rfl hn hz
    · have hfeas : coordSq (quotient d c L) ≤ r := (lt_of_not_ge hn).le
      by_cases hLzero : L = 0
      · exact ⟨quotient d c L, L, hfeas, hL, hd, quotient_solves hz, by simp [hLzero]⟩
      · -- A top-weight coordinate can absorb the unused norm.
        obtain ⟨j, hj⟩ := htop (lt_of_le_of_ne hL (Ne.symm hLzero))
        let z := quotient d c L
        let δ : ℝ := r - coordSq z
        let x := Function.update z j (Real.sqrt δ : ℂ)
        have hjzero : c j = 0 := htopzero j hj
        have hnorm : coordSq x = r := by
          have hzj : z j = 0 := by simp [z, quotient, hjzero]
          have hδ : 0 ≤ δ := sub_nonneg.mpr hfeas
          unfold coordSq x
          have hup : (fun i => Complex.normSq (Function.update z j (Real.sqrt δ : ℂ) i)) =
              Function.update (fun i => Complex.normSq (z i)) j δ := by
            funext i
            by_cases hi : i = j
            · subst i
              simp [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt hδ]
            · simp [Function.update_of_ne hi]
          rw [hup, Finset.sum_update_of_mem (Finset.mem_univ j)]
          have hsplit := Finset.sum_sdiff (f := fun i => Complex.normSq (z i))
            (Finset.singleton_subset_iff.mpr (Finset.mem_univ j))
          rw [Finset.sum_singleton, hzj, Complex.normSq_zero, add_zero] at hsplit
          rw [hsplit]
          change δ + coordSq z = r
          dsimp [δ]
          ring
        refine ⟨x, L, hnorm.le, hL, hd, ?_, by rw [hnorm, sub_self, mul_zero]⟩
        intro i
        by_cases hi : i = j
        · subst i
          simp [hj, hjzero]
        · simpa [x, Function.update_of_ne hi] using quotient_solves hz i
  · -- A nonzero top-weight coordinate gives large norm just above the endpoint.
    push Not at htopzero
    obtain ⟨j, hj, hcj⟩ := htopzero
    let δ : ℝ := Complex.normSq (c j) / (r + 1)
    have hδ : 0 < δ := div_pos (Complex.normSq_pos.mpr hcj) (by positivity)
    let a : ℝ := L + Real.sqrt δ
    have ha : L < a := lt_add_of_pos_right _ (Real.sqrt_pos_of_pos hδ)
    have hlarge : r ≤ coordSq (quotient d c a) := by
      rw [quotientSq]
      have hterm : Complex.normSq (c j) / (a - d j)^2 = r + 1 := by
        rw [hj, show a - L = Real.sqrt δ by dsimp [a]; ring, Real.sq_sqrt hδ.le]
        apply (div_eq_iff hδ.ne').mpr
        dsimp [δ]
        rw [mul_comm, div_mul_cancel₀ _ (by positivity : (r + 1 : ℝ) ≠ 0)]
      have hsingle := Finset.single_le_sum
        (f := fun i => Complex.normSq (c i) / (a - d i)^2)
        (fun i _ => div_nonneg (Complex.normSq_nonneg (c i)) (sq_nonneg _))
        (Finset.mem_univ j)
      linarith only [hterm, hsingle]
    exact root a ha.le hlarge fun i hi => ((hd i).not_gt (hi ▸ ha)).elim

private theorem coord_characterization {ι : Type*} [Fintype ι]
    (d : ι → ℝ) (c : ι → ℂ) (r : ℝ) (hr : 0 < r) :
    (∃ x μ, coordSq x ≤ r ∧ Certificate d c x r μ) ∧
    ∀ x, (coordSq x ≤ r ∧ ∀ y, coordSq y ≤ r → coordValue d c y ≤ coordValue d c x) ↔
      (coordSq x ≤ r ∧ ∃ μ, Certificate d c x r μ) := by
  obtain ⟨z, μ, hz, hcert⟩ := certificate_exists d c hr
  refine ⟨⟨z, μ, hz, hcert⟩, fun x => ?_⟩
  constructor
  · rintro ⟨hx, hopt⟩
    exact ⟨hx, μ, certificate_of_eq hcert hx
      (le_antisymm (hopt z hz) (certificate_optimal hcert hx))⟩
  · rintro ⟨hx, μ', hxcert⟩
    exact ⟨hx, fun _ hy => certificate_optimal hxcert hy⟩

open Matrix
open scoped Matrix ComplexOrder

private def entries {m n : Type*} (Z : Matrix m n ℂ) : m × n → ℂ :=
  fun i => Z i.1 i.2

private def tracePair {m n : Type*} [Fintype m] [Fintype n] (Z W : Matrix m n ℂ) : ℝ :=
  (trace (Z * Wᴴ)).re

private theorem tracePair_entries {m n : Type*} [Fintype m] [Fintype n] (Z W : Matrix m n ℂ) :
    tracePair Z W = ∑ i, (entries Z i * star (entries W i)).re := by
  simp only [tracePair, trace, diag_apply, Matrix.mul_apply, Complex.re_sum,
    conjTranspose_apply, Fintype.sum_prod_type, entries]

private theorem frobSq_entries {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℂ) :
    frobSq Z = coordSq (entries Z) := by
  change tracePair Z Z = _
  rw [tracePair_entries, coordSq]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.mul_re, Complex.normSq_apply]

private theorem objective_pair {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ)
    (X : Matrix (Fin m) (Fin n) ℂ) :
    objective A B C X = tracePair (A * X * B) X + 2 * tracePair X Cᴴ := by
  have h : Cᴴ * Xᴴ = (X * C)ᴴ := (conjTranspose_mul X C).symm
  rw [objective, tracePair, tracePair, conjTranspose_conjTranspose, trace_mul_comm C X,
    h, trace_conjTranspose]
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

private theorem unitary_left {m : Type*} [Fintype m] [DecidableEq m]
    (P : unitaryGroup m ℂ) : (P : Matrix m m ℂ)ᴴ * (P : Matrix m m ℂ) = 1 :=
  Unitary.coe_star_mul_self P

private theorem unitary_right {m : Type*} [Fintype m] [DecidableEq m]
    (P : unitaryGroup m ℂ) : (P : Matrix m m ℂ) * (P : Matrix m m ℂ)ᴴ = 1 :=
  Unitary.coe_mul_star_self P

private def world {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (P : unitaryGroup m ℂ) (Q : unitaryGroup n ℂ) (Z : Matrix m n ℂ) : Matrix m n ℂ :=
  (P : Matrix m m ℂ) * Z * (Q : Matrix n n ℂ)ᴴ

private theorem world_inverse {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (P : unitaryGroup m ℂ) (Q : unitaryGroup n ℂ) (Z : Matrix m n ℂ) :
    world (star P) (star Q) (world P Q Z) = Z := by
  change (P : Matrix m m ℂ)ᴴ * ((P : Matrix m m ℂ) * Z * (Q : Matrix n n ℂ)ᴴ) *
    ((Q : Matrix n n ℂ)ᴴ)ᴴ = Z
  rw [conjTranspose_conjTranspose]
  calc
    _ = (((P : Matrix m m ℂ)ᴴ * (P : Matrix m m ℂ)) * Z) *
        ((Q : Matrix n n ℂ)ᴴ * (Q : Matrix n n ℂ)) := by simp only [Matrix.mul_assoc]
    _ = Z := by rw [unitary_left, unitary_left, Matrix.one_mul, Matrix.mul_one]

private theorem world_sub_smul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (P : unitaryGroup m ℂ) (Q : unitaryGroup n ℂ) (Z W : Matrix m n ℂ) (μ : ℂ) :
    world P Q (μ • Z - W) = μ • world P Q Z - world P Q W := by
  simp only [world, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

private theorem tracePair_world {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (P : unitaryGroup m ℂ) (Q : unitaryGroup n ℂ) (Z W : Matrix m n ℂ) :
    tracePair (world P Q Z) (world P Q W) = tracePair Z W := by
  unfold tracePair world
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  congr 1
  calc
    _ = trace ((P : Matrix m m ℂ) *
        (Z * (((Q : Matrix n n ℂ)ᴴ * (Q : Matrix n n ℂ)) *
          (Wᴴ * (P : Matrix m m ℂ)ᴴ)))) := by simp only [Matrix.mul_assoc]
    _ = trace ((Z * Wᴴ) * ((P : Matrix m m ℂ)ᴴ * (P : Matrix m m ℂ))) := by
      rw [unitary_left, Matrix.one_mul, trace_mul_comm (P : Matrix m m ℂ)]
      simp only [Matrix.mul_assoc]
    _ = trace (Z * Wᴴ) := by rw [unitary_left, Matrix.mul_one]

private theorem spectral_world {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) :
    A = world hA.eigenvectorUnitary hA.eigenvectorUnitary
      (diagonal fun i => (hA.eigenvalues i : ℂ)) := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

private theorem mul_world {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (P : unitaryGroup m ℂ) (Q : unitaryGroup n ℂ)
    (a : Matrix m m ℂ) (b : Matrix n n ℂ) (Z : Matrix m n ℂ) :
    world P P a * world P Q Z * world Q Q b = world P Q (a * Z * b) := by
  unfold world
  calc
    _ = (P : Matrix m m ℂ) * (a * (((P : Matrix m m ℂ)ᴴ * (P : Matrix m m ℂ)) *
          (Z * (((Q : Matrix n n ℂ)ᴴ * (Q : Matrix n n ℂ)) *
            (b * (Q : Matrix n n ℂ)ᴴ))))) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [unitary_left, unitary_left, Matrix.one_mul, Matrix.one_mul]
      simp only [Matrix.mul_assoc]

private theorem diagonal_weight {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (a : m → ℝ) (b : n → ℝ) (Z : Matrix m n ℂ) (i : m) (j : n) :
    (diagonal (fun i => (a i : ℂ)) * Z * diagonal (fun j => (b j : ℂ))) i j =
      ((a i * b j : ℝ) : ℂ) * Z i j := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Complex.ofReal_mul]
  ring

private theorem quadratic_entries {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (a : m → ℝ) (b : n → ℝ) (Z D : Matrix m n ℂ) :
    tracePair (diagonal (fun i => (a i : ℂ)) * Z * diagonal (fun j => (b j : ℂ))) Z +
      2 * tracePair Z D =
      coordValue (fun i => a i.1 * b i.2) (entries D) (entries Z) := by
  rw [tracePair_entries, tracePair_entries, coordValue, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [entries, diagonal_weight]
  congr 1
  · simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
    ring
  · rw [mul_comm (Z i.1 i.2)]

private theorem world_shift {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (P : unitaryGroup m ℂ) (Q : unitaryGroup n ℂ)
    (a : m → ℝ) (b : n → ℝ) (Z D : Matrix m n ℂ) (μ : ℝ) :
    ((μ : ℂ) • world P Q Z -
        world P Q (diagonal (fun i => (a i : ℂ)) * Z * diagonal (fun j => (b j : ℂ))) =
      world P Q D) ↔
      ∀ i : m × n, ((μ - a i.1 * b i.2 : ℝ) : ℂ) * entries Z i = entries D i := by
  rw [← world_sub_smul]
  have hinv : Function.LeftInverse (world (star P) (star Q)) (world P Q) := world_inverse P Q
  rw [hinv.injective.eq_iff]
  constructor
  · intro h i
    have hi := congrArg (fun M : Matrix m n ℂ => M i.1 i.2) h
    simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, diagonal_weight, entries,
      Complex.ofReal_sub, sub_mul] using hi
  · intro h
    ext i j
    simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, diagonal_weight, entries,
      Complex.ofReal_sub, sub_mul] using h (i, j)

private theorem matrix_positive {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (C : Matrix (Fin n) (Fin m) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (r : ℝ) (hr : 0 < r) :
    (∃ X, maximizes A B C r X) ∧
    ∀ X, maximizes A B C r X ↔
      frobSq X ≤ r ∧ ∃ μ : ℝ, 0 ≤ μ ∧
        (∀ i j, hA.eigenvalues i * hB.eigenvalues j ≤ μ) ∧
        ((μ : ℂ) • X - A * X * B = Cᴴ) ∧ μ * (frobSq X - r) = 0 := by
  let P := hA.eigenvectorUnitary
  let Q := hB.eigenvectorUnitary
  let a := hA.eigenvalues
  let b := hB.eigenvalues
  let d : Fin m × Fin n → ℝ := fun i => a i.1 * b i.2
  let D := world (star P) (star Q) Cᴴ
  have hD : world P Q D = Cᴴ := by
    simpa only [D, star_star] using world_inverse (star P) (star Q) Cᴴ
  have hAQ (Z : Matrix (Fin m) (Fin n) ℂ) :
      A * world P Q Z * B =
        world P Q (diagonal (fun i => (a i : ℂ)) * Z * diagonal (fun j => (b j : ℂ))) := by
    conv_lhs => rw [spectral_world hA, spectral_world hB]
    exact mul_world P Q _ _ Z
  have hw : Function.Surjective (world P Q) := by
    intro X
    exact ⟨world (star P) (star Q) X, by
      simpa only [star_star] using world_inverse (star P) (star Q) X⟩
  have he : Function.Surjective (entries (m := Fin m) (n := Fin n)) :=
    fun z => ⟨Matrix.of (fun i j => z (i, j)), funext fun ⟨_, _⟩ => rfl⟩
  have hnorm (Z : Matrix (Fin m) (Fin n) ℂ) :
      frobSq (world P Q Z) = coordSq (entries Z) := by
    change tracePair (world P Q Z) (world P Q Z) = _
    rw [tracePair_world]
    exact frobSq_entries Z
  have hvalue (Z : Matrix (Fin m) (Fin n) ℂ) :
      objective A B C (world P Q Z) = coordValue d (entries D) (entries Z) := by
    rw [objective_pair, hAQ, ← hD, tracePair_world, tracePair_world]
    exact quadratic_entries a b Z D
  have hmax (Z : Matrix (Fin m) (Fin n) ℂ) :
      maximizes A B C r (world P Q Z) ↔
        coordSq (entries Z) ≤ r ∧ ∀ y, coordSq y ≤ r →
          coordValue d (entries D) y ≤ coordValue d (entries D) (entries Z) := by
    rw [maximizes, hnorm, hvalue]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h y hy
      obtain ⟨Y, rfl⟩ := he y
      rw [← hvalue]
      exact h (world P Q Y) (by rwa [hnorm])
    · intro h Y hy
      obtain ⟨W, rfl⟩ := hw Y
      rw [hvalue]
      exact h (entries W) (by rwa [hnorm] at hy)
  obtain ⟨⟨z, μ, hz, hc⟩, hcoord⟩ := coord_characterization d (entries D) r hr
  constructor
  · obtain ⟨Z, rfl⟩ := he z
    exact ⟨world P Q Z, (hmax Z).mpr ((hcoord (entries Z)).mpr ⟨hz, μ, hc⟩)⟩
  · intro X
    obtain ⟨Z, rfl⟩ := hw X
    rw [hmax, hcoord, hnorm, hAQ, ← hD]
    simp only [Certificate, Prod.forall, d, world_shift P Q a b Z D, a, b]

private theorem answer {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (C : Matrix (Fin n) (Fin m) ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) (r : ℝ) :
    ((∃ X, maximizes A B C r X) ↔ 0 ≤ r) ∧
    ∀ X, maximizes A B C r X ↔
      (r = 0 ∧ X = 0) ∨
      (0 < r ∧ frobSq X ≤ r ∧
        ∃ μ : ℝ, 0 ≤ μ ∧
          (∀ i j, hA.isHermitian.eigenvalues i * hB.isHermitian.eigenvalues j ≤ μ) ∧
          ((μ : ℂ) • X - A * X * B = Cᴴ) ∧ μ * (frobSq X - r) = 0) := by
  have hnonneg (X : Matrix (Fin m) (Fin n) ℂ) : 0 ≤ frobSq X := by
    rw [frobSq_entries]
    exact coordSq_nonneg _
  have hzero (X : Matrix (Fin m) (Fin n) ℂ) : frobSq X = 0 ↔ X = 0 := by
    rw [frobSq_entries, coordSq_eq_zero]
    constructor
    · intro h
      exact Matrix.ext fun i j => congrFun h (i, j)
    · rintro rfl
      rfl
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hn (X : Matrix (Fin m) (Fin n) ℂ) : ¬ maximizes A B C r X :=
      fun h => hr.not_ge ((hnonneg X).trans h.1)
    simp only [show ¬ 0 ≤ r from hr.not_ge, hr.ne, show ¬ 0 < r from hr.asymm,
      false_and, or_self, iff_false, not_exists]
    exact ⟨hn, hn⟩
  · have hopt (X : Matrix (Fin m) (Fin n) ℂ) : maximizes A B C 0 X ↔ X = 0 := by
      constructor
      · intro h
        exact (hzero X).mp (le_antisymm h.1 (hnonneg X))
      · rintro rfl
        refine ⟨((hzero 0).mpr rfl).le, fun Y hY => ?_⟩
        rw [(hzero Y).mp (le_antisymm hY (hnonneg Y))]
    simp only [le_refl, iff_true, lt_self_iff_false, false_and, true_and, or_false]
    exact ⟨⟨0, (hopt 0).mpr rfl⟩, hopt⟩
  · obtain ⟨hex, hopt⟩ := matrix_positive A B C hA.isHermitian hB.isHermitian r hr
    simpa only [hr.le, hr, hr.ne', iff_true, false_and, true_and, false_or] using
      (show (∃ X, maximizes A B C r X) ∧ _ from ⟨hex, hopt⟩)

end OMA.S_mo_68542

theorem OMA.solution : type_of% @OMA.S_mo_68542.main := @OMA.S_mo_68542.answer
