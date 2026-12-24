import OMAReductions.R_oeis_a338122_R1_H2_R1

/-!
# Exact +120 growth of triple interior ray crossings for OEIS A338122

We prove `OMA.R_oeis_a338122_R1_H2_R1.H3`: for every `n ≥ 3`,
`(tripleCrossings (n + 120) : ℤ) - (tripleCrossings n : ℤ) = tripleStep (n % 12)`.

The proof has four self-contained parts:
1. Trigonometric concurrence: three open rays from the cube roots of unity `1, ω, ω²`
   with local angles `θ_i = 2π j_i / n` meet at a point `z` only if
   `sin(θ₀ + θ₁ - θ₂) + sin(θ₁ + θ₂ - θ₀) + sin(θ₂ + θ₀ - θ₁) = 0`.
2. Mann's theorem for minimal vanishing sums of at most 6 roots of unity, proved
   purely via `Polynomial.cyclotomic.irreducible_rat`, Galois conjugation of
   primitive roots of unity, and `Polynomial.card_roots'`.
3. Classification of all triple crossings outside the fixed 120-grid
   `D(n) = {f | ∀ i, n ∣ 120 * (f i).val}` into 10 pairwise-disjoint 1-parameter
   families (the 3 radial axes outward and inward, the 3 circles `|z - v_k| = √3`
   major and minor arcs, and the 3 open arcs of the circumcircle `|z| = 1`),
   with explicit closed-form intersection points proving both necessity and sufficiency.
4. Counting: `|D(n + 120)| = |D(n)|` by an exact angle-preserving bijection, while
   each 1-parameter family outside `D(n)` corresponds to an open rational interval
   `(p/120, q/120)` minus `D(n)`, whose cardinality increases by `q - p` under
   `n ↦ n + 120`. Summing the 10 increments yields `tripleStep (n % 12)`.
-/

namespace OMA.OeisA338122H3

open OMA.S_oeis_a338122

private def onOpenClippedRay (n : ℕ) (i : Fin 3) (j : Fin n) (z : ℂ) : Prop :=
  ∃ t : ℝ, 0 < t ∧
    z = rootPoint 3 i.val + (t : ℂ) * (rootPoint 3 i.val * rootPoint n j.val) ∧
    ∀ k : Fin 3, k ≠ i → ∀ u : ℝ, 0 ≤ u →
      rootPoint 3 k.val =
        rootPoint 3 i.val + (u : ℂ) * (rootPoint 3 i.val * rootPoint n j.val) → t < u

private def IsTriple (n : ℕ) (f : Fin 3 → Fin n) : Prop :=
  (∀ i : Fin 3, 12 * (f i).val ≠ 7 * n) ∧ ∃ z : ℂ, ∀ i : Fin 3, onOpenClippedRay n i (f i) z

private def InD (n : ℕ) (f : Fin 3 → Fin n) : Prop :=
  ∀ i : Fin 3, n ∣ 120 * (f i).val

private noncomputable def ang (n j : ℕ) : ℝ :=
  2 * Real.pi * (j : ℝ) / (n : ℝ)

private noncomputable def eI (x : ℝ) : ℂ :=
  Complex.exp ((x : ℂ) * Complex.I)

/- Part 1: Complex exponentials, trig helpers, and concurrency determinant -/

private lemma rootPoint_eq_eI (m i : ℕ) :
    rootPoint m i = eI (2 * Real.pi * (i : ℝ) / (m : ℝ)) := by
  unfold rootPoint eI
  push_cast
  rfl

private lemma eI_add (x y : ℝ) : eI (x + y) = eI x * eI y := by
  unfold eI
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma eI_sub (x y : ℝ) : eI (x - y) = eI x / eI y := by
  unfold eI
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]

private lemma eI_neg (x : ℝ) : eI (-x) = (eI x)⁻¹ := by
  unfold eI
  rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg]

private lemma eI_ne_zero (x : ℝ) : eI x ≠ 0 :=
  Complex.exp_ne_zero _

private lemma eI_zero : eI 0 = 1 := by
  simp [eI]

private lemma eI_pi : eI Real.pi = -1 := by
  simp [eI]

private lemma eI_two_pi : eI (2 * Real.pi) = 1 := by
  simp [eI]

private lemma eI_int_mul_two_pi (k : ℤ) : eI (k * (2 * Real.pi)) = 1 := by
  unfold eI
  have h : ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = k * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma eI_add_int_mul_two_pi (x : ℝ) (k : ℤ) :
    eI (x + k * (2 * Real.pi)) = eI x := by
  rw [eI_add, eI_int_mul_two_pi, mul_one]

private lemma eI_re (x : ℝ) : (eI x).re = Real.cos x := by
  simp [eI]

private lemma eI_im (x : ℝ) : (eI x).im = Real.sin x := by
  simp [eI]

private lemma eI_eq_iff (x y : ℝ) :
    eI x = eI y ↔ ∃ k : ℤ, x - y = k * (2 * Real.pi) := by
  unfold eI
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : (((x - y : ℝ) : ℂ) - ((k * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I = 0 := by
      push_cast; linear_combination hk
    have h2 : ((x - y : ℝ) : ℂ) = ((k * (2 * Real.pi) : ℝ) : ℂ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right Complex.I_ne_zero)
    exact Complex.ofReal_injective h2
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : (x : ℂ) = (k : ℂ) * (2 * Real.pi) + (y : ℂ) := by
      exact_mod_cast eq_add_of_sub_eq hk
    rw [h1]; ring

private lemma eI_eq_one_iff (x : ℝ) :
    eI x = 1 ↔ ∃ k : ℤ, x = k * (2 * Real.pi) := by
  simpa [eI_zero, sub_zero] using eI_eq_iff x 0

private lemma eI_eq_neg_one_iff (x : ℝ) :
    eI x = -1 ↔ ∃ k : ℤ, x - Real.pi = k * (2 * Real.pi) := by
  simpa [eI_pi] using eI_eq_iff x Real.pi

private lemma eI_sub_eI (α β : ℝ) :
    eI α - eI β = (2 * Real.sin ((α - β) / 2) : ℝ) * eI ((α + β) / 2 + Real.pi / 2) := by
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, eI_re, Real.cos_add_pi_div_two]
    have h := Real.cos_sub_cos α β
    linarith [show (α + β) / 2 = (α + β) / 2 from rfl]
  · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, eI_im, Real.sin_add_pi_div_two]
    have h := Real.sin_sub_sin α β
    ring_nf at h ⊢
    linarith

private lemma eI_add_eI (α β : ℝ) :
    eI α + eI β = (2 * Real.cos ((α - β) / 2) : ℝ) * eI ((α + β) / 2) := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, eI_re]
    have h := Real.cos_add_cos α β
    linarith
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, eI_im]
    have h := Real.sin_add_sin α β
    linarith

private lemma real_mul_eI_eq_iff {s t : ℝ} {α β : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    (s : ℂ) * eI α = (t : ℂ) * eI β ↔
      (s = t ∧ eI α = eI β) ∨ (s = -t ∧ eI α = -eI β) := by
  constructor
  · intro h
    have hrat : eI (α - β) = ((t / s : ℝ) : ℂ) := by
      rw [eI_sub, div_eq_iff (eI_ne_zero β)]
      calc eI α = ((s : ℂ)⁻¹ * (s : ℂ)) * eI α := by
            rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs), one_mul]
        _ = (s : ℂ)⁻¹ * ((t : ℂ) * eI β) := by rw [mul_assoc, h]
        _ = ((t / s : ℝ) : ℂ) * eI β := by push_cast; ring
    have him : Real.sin (α - β) = 0 := by
      have := congrArg Complex.im hrat
      simpa [eI_im] using this
    have hcos : Real.cos (α - β) = 1 ∨ Real.cos (α - β) = -1 := by
      have hsq : Real.cos (α - β) ^ 2 = 1 := by
        have := Real.sin_sq_add_cos_sq (α - β)
        rw [him] at this; linarith
      exact sq_eq_one_iff.mp hsq
    have hre : Real.cos (α - β) = t / s := by
      have := congrArg Complex.re hrat
      simpa [eI_re] using this
    rcases hcos with hc | hc
    · left
      have hst : s = t := by
        have : t / s = 1 := hre.symm.trans hc
        exact ((div_eq_one_iff_eq hs).mp this).symm
      refine ⟨hst, ?_⟩
      rw [hst] at h
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ht) h
    · right
      have hst : s = -t := by
        have : t / s = -1 := hre.symm.trans hc
        field_simp [hs] at this
        linarith
      refine ⟨hst, ?_⟩
      rw [hst] at h
      have h' : (t : ℂ) * (-eI α) = (t : ℂ) * eI β := by
        push_cast at h; linear_combination h
      have h'' := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ht) h'
      linear_combination -h''
  · rintro (⟨rfl, he⟩ | ⟨rfl, he⟩)
    · rw [he]
    · push_cast; rw [he]; ring

private lemma pos_mul_eI_eq_iff {s t : ℝ} {α β : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (s : ℂ) * eI α = (t : ℂ) * eI β ↔ s = t ∧ eI α = eI β := by
  rw [real_mul_eI_eq_iff hs.ne' ht.ne']
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h
    · linarith
  · exact Or.inl

private lemma rootPoint3_val (i : Fin 3) :
    rootPoint 3 i.val = eI (2 * Real.pi * (i.val : ℝ) / 3) := by
  simpa using rootPoint_eq_eI 3 i.val

private lemma rootPoint_n_val (n : ℕ) (j : Fin n) :
    rootPoint n j.val = eI (ang n j.val) := by
  simpa [ang] using rootPoint_eq_eI n j.val

private lemma rootPoint3_sub_self_one :
    rootPoint 3 1 - rootPoint 3 0 = (Real.sqrt 3 : ℂ) * eI (5 * Real.pi / 6) := by
  rw [rootPoint_eq_eI, rootPoint_eq_eI]
  have h0 : 2 * Real.pi * (0 : ℕ) / (3 : ℕ) = 0 := by simp
  have h1 : 2 * Real.pi * (1 : ℕ) / (3 : ℕ) = 2 * Real.pi / 3 := by push_cast; ring
  rw [h0, h1, eI_sub_eI]
  have ha : (2 * Real.pi / 3 - 0) / 2 = Real.pi / 3 := by ring
  have hb : (2 * Real.pi / 3 + 0) / 2 + Real.pi / 2 = 5 * Real.pi / 6 := by ring
  rw [ha, hb, Real.sin_pi_div_three]
  push_cast; ring

private lemma rootPoint3_sub_self_two :
    rootPoint 3 2 - rootPoint 3 0 = (Real.sqrt 3 : ℂ) * eI (7 * Real.pi / 6) := by
  rw [rootPoint_eq_eI, rootPoint_eq_eI]
  have h0 : 2 * Real.pi * (0 : ℕ) / (3 : ℕ) = 0 := by simp
  have h2 : 2 * Real.pi * (2 : ℕ) / (3 : ℕ) = 4 * Real.pi / 3 := by push_cast; ring
  rw [h0, h2, eI_sub_eI]
  have ha : (4 * Real.pi / 3 - 0) / 2 = 2 * Real.pi / 3 := by ring
  have hb : (4 * Real.pi / 3 + 0) / 2 + Real.pi / 2 = 7 * Real.pi / 6 := by ring
  rw [ha, hb, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.sin_pi_sub, Real.sin_pi_div_three]
  push_cast; ring

private lemma rootPoint3_rot (i : Fin 3) :
    rootPoint 3 1 * rootPoint 3 i.val = rootPoint 3 ((i + 1 : Fin 3).val) := by
  rw [rootPoint_eq_eI, rootPoint_eq_eI, rootPoint_eq_eI, ← eI_add]
  fin_cases i
  · change eI (2 * Real.pi * (1 : ℕ) / (3 : ℕ) + 2 * Real.pi * (0 : ℕ) / (3 : ℕ)) =
      eI (2 * Real.pi * (1 : ℕ) / (3 : ℕ))
    congr 1; push_cast; ring
  · change eI (2 * Real.pi * (1 : ℕ) / (3 : ℕ) + 2 * Real.pi * (1 : ℕ) / (3 : ℕ)) =
      eI (2 * Real.pi * (2 : ℕ) / (3 : ℕ))
    congr 1; push_cast; ring
  · change eI (2 * Real.pi * (1 : ℕ) / (3 : ℕ) + 2 * Real.pi * (2 : ℕ) / (3 : ℕ)) =
      eI (2 * Real.pi * (0 : ℕ) / (3 : ℕ))
    rw [show 2 * Real.pi * (1 : ℕ) / (3 : ℕ) + 2 * Real.pi * (2 : ℕ) / (3 : ℕ) = 2 * Real.pi by
      push_cast; ring]
    rw [show 2 * Real.pi * (0 : ℕ) / (3 : ℕ) = 0 by simp, eI_two_pi, eI_zero]

private lemma onOpenClippedRay_rot (n : ℕ) (i : Fin 3) (j : Fin n) (z : ℂ) :
    onOpenClippedRay n (i + 1) j (rootPoint 3 1 * z) ↔ onOpenClippedRay n i j z := by
  have hne : rootPoint 3 1 ≠ 0 := by rw [rootPoint_eq_eI]; exact eI_ne_zero _
  constructor
  · rintro ⟨t, ht, hz, hclip⟩
    refine ⟨t, ht, ?_, ?_⟩
    · apply mul_left_cancel₀ hne
      rw [hz, mul_add, rootPoint3_rot i]
      have : rootPoint 3 1 * ((t : ℂ) * (rootPoint 3 i.val * rootPoint n j.val)) =
          (t : ℂ) * (rootPoint 3 (i + 1).val * rootPoint n j.val) := by
        rw [← rootPoint3_rot i]; ring
      rw [this]
    · intro k hki u hu hk
      apply hclip (k + 1) (fun h => hki (by exact add_right_cancel h)) u hu
      rw [← rootPoint3_rot k, hk, mul_add, rootPoint3_rot i]
      have : rootPoint 3 1 * ((u : ℂ) * (rootPoint 3 i.val * rootPoint n j.val)) =
          (u : ℂ) * (rootPoint 3 (i + 1).val * rootPoint n j.val) := by
        rw [← rootPoint3_rot i]; ring
      rw [this]
  · rintro ⟨t, ht, hz, hclip⟩
    refine ⟨t, ht, ?_, ?_⟩
    · rw [hz, mul_add, rootPoint3_rot i]
      have : rootPoint 3 1 * ((t : ℂ) * (rootPoint 3 i.val * rootPoint n j.val)) =
          (t : ℂ) * (rootPoint 3 (i + 1).val * rootPoint n j.val) := by
        rw [← rootPoint3_rot i]; ring
      rw [this]
    · intro k hki u hu hk
      have hkm : k - 1 ≠ i := fun h => hki (by rw [← h, sub_add_cancel])
      apply hclip (k - 1) hkm u hu
      apply mul_left_cancel₀ hne
      have hk1 : (k - 1) + 1 = k := sub_add_cancel k 1
      rw [rootPoint3_rot (k - 1), hk1, hk, mul_add, rootPoint3_rot i]
      have : rootPoint 3 1 * ((u : ℂ) * (rootPoint 3 i.val * rootPoint n j.val)) =
          (u : ℂ) * (rootPoint 3 (i + 1).val * rootPoint n j.val) := by
        rw [← rootPoint3_rot i]; ring
      rw [this]

private lemma rootPoint_eq_eI_frac {n : ℕ} (hn : 0 < n) (j : Fin n) {a b : ℕ}
    (hb : 0 < b) (hab : a < b) :
    eI (ang n j.val) = eI (2 * Real.pi * (a : ℝ) / (b : ℝ)) ↔ b * j.val = a * n := by
  rw [eI_eq_iff]
  unfold ang
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  constructor
  · rintro ⟨k, hk⟩
    have h1 : ((j.val : ℝ) / n - (a : ℝ) / b) = (k : ℝ) := by
      have : ((j.val : ℝ) / n - (a : ℝ) / b) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) := by
        calc ((j.val : ℝ) / n - (a : ℝ) / b) * (2 * Real.pi)
            = 2 * Real.pi * (j.val : ℝ) / n - 2 * Real.pi * (a : ℝ) / b := by ring
          _ = (k : ℝ) * (2 * Real.pi) := hk
      exact mul_right_cancel₀ hpi this
    have hlt1 : (j.val : ℝ) / n < 1 := (div_lt_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_lt.mpr j.isLt)
    have hlt2 : (a : ℝ) / b < 1 := (div_lt_one (Nat.cast_pos.mpr hb)).mpr (Nat.cast_lt.mpr hab)
    have hnn1 : 0 ≤ (j.val : ℝ) / n := by positivity
    have hnn2 : 0 ≤ (a : ℝ) / b := by positivity
    have hk0 : k = 0 := by
      have hgt : (-1 : ℝ) < (k : ℝ) := by linarith
      have hlt : (k : ℝ) < 1 := by linarith
      have h1' : (-1 : ℤ) < k := by exact_mod_cast hgt
      have h2' : k < (1 : ℤ) := by exact_mod_cast hlt
      omega
    subst hk0
    simp only [Int.cast_zero] at h1
    have h2 : (j.val : ℝ) / n = (a : ℝ) / b := sub_eq_zero.mp h1
    have h3 : (b : ℝ) * (j.val : ℝ) = (a : ℝ) * (n : ℝ) := by
      have := (div_eq_div_iff hn' hb').mp h2
      linarith
    exact_mod_cast h3
  · intro heq
    refine ⟨0, ?_⟩
    simp only [Int.cast_zero, zero_mul, sub_eq_zero]
    have h1 : (b : ℝ) * (j.val : ℝ) = (a : ℝ) * (n : ℝ) := by exact_mod_cast heq
    field_simp [hn', hb']
    linarith

private lemma ray_hits_vertex_iff {n : ℕ} (hn : 0 < n) (i : Fin 3) (j : Fin n) :
    (∃ k : Fin 3, k ≠ i ∧ ∃ u : ℝ, 0 ≤ u ∧
      rootPoint 3 k.val = rootPoint 3 i.val + (u : ℂ) * (rootPoint 3 i.val * rootPoint n j.val)) ↔
      12 * j.val = 5 * n ∨ 12 * j.val = 7 * n := by
  -- Reduce to i = 0 by multiplying by (rootPoint 3 i.val)⁻¹
  have hred : ∀ (i : Fin 3),
      (∃ k : Fin 3, k ≠ i ∧ ∃ u : ℝ, 0 ≤ u ∧
        rootPoint 3 k.val = rootPoint 3 i.val + (u : ℂ) * (rootPoint 3 i.val * rootPoint n j.val)) ↔
      (∃ k : Fin 3, k ≠ 0 ∧ ∃ u : ℝ, 0 ≤ u ∧
        rootPoint 3 k.val = rootPoint 3 0 + (u : ℂ) * (rootPoint 3 0 * rootPoint n j.val)) := by
    intro i
    have hstep : ∀ (a : Fin 3),
        (∃ k : Fin 3, k ≠ a + 1 ∧ ∃ u : ℝ, 0 ≤ u ∧
          rootPoint 3 k.val = rootPoint 3 (a + 1).val + (u : ℂ) * (rootPoint 3 (a + 1).val * rootPoint n j.val)) ↔
        (∃ k : Fin 3, k ≠ a ∧ ∃ u : ℝ, 0 ≤ u ∧
          rootPoint 3 k.val = rootPoint 3 a.val + (u : ℂ) * (rootPoint 3 a.val * rootPoint n j.val)) := by
      intro a
      have hne : rootPoint 3 1 ≠ 0 := by rw [rootPoint_eq_eI]; exact eI_ne_zero _
      constructor
      · rintro ⟨k, hka, u, hu, heq⟩
        refine ⟨k - 1, fun h => hka (by rw [← h, sub_add_cancel]), u, hu, ?_⟩
        apply mul_left_cancel₀ hne
        rw [rootPoint3_rot (k - 1), sub_add_cancel, heq, mul_add, rootPoint3_rot a]
        have : rootPoint 3 1 * ((u : ℂ) * (rootPoint 3 a.val * rootPoint n j.val)) =
            (u : ℂ) * (rootPoint 3 (a + 1).val * rootPoint n j.val) := by
          rw [← rootPoint3_rot a]; ring
        rw [this]
      · rintro ⟨k, hka, u, hu, heq⟩
        refine ⟨k + 1, fun h => hka (add_right_cancel h), u, hu, ?_⟩
        rw [← rootPoint3_rot k, heq, mul_add, rootPoint3_rot a]
        have : rootPoint 3 1 * ((u : ℂ) * (rootPoint 3 a.val * rootPoint n j.val)) =
            (u : ℂ) * (rootPoint 3 (a + 1).val * rootPoint n j.val) := by
          rw [← rootPoint3_rot a]; ring
        rw [this]
    fin_cases i
    · rfl
    · exact hstep 0
    · exact (hstep 1).trans (hstep 0)
  rw [hred i]
  have hr0 : rootPoint 3 0 = 1 := by rw [rootPoint_eq_eI]; simp [eI_zero]
  have hrt3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : (∃ u : ℝ, 0 ≤ u ∧
      rootPoint 3 1 = rootPoint 3 0 + (u : ℂ) * (rootPoint 3 0 * rootPoint n j.val)) ↔
      12 * j.val = 5 * n := by
    constructor
    · rintro ⟨u, hu, heq⟩
      have hsub : (u : ℂ) * eI (ang n j.val) = (Real.sqrt 3 : ℂ) * eI (5 * Real.pi / 6) := by
        rw [← rootPoint3_sub_self_one, heq, hr0, one_mul, rootPoint_n_val]; ring
      have hu_pos : 0 < u := by
        rcases hu.eq_or_lt with rfl | hpos
        · simp only [Complex.ofReal_zero, zero_mul] at hsub
          exact absurd hsub.symm (mul_ne_zero (Complex.ofReal_ne_zero.mpr hrt3.ne') (eI_ne_zero _))
        · exact hpos
      have he := ((pos_mul_eI_eq_iff hu_pos hrt3).mp hsub).2
      rw [show 5 * Real.pi / 6 = 2 * Real.pi * (5 : ℕ) / (12 : ℕ) by push_cast; ring] at he
      exact (rootPoint_eq_eI_frac hn j (by norm_num : 0 < 12) (by norm_num : 5 < 12)).mp he
    · intro h12
      refine ⟨Real.sqrt 3, hrt3.le, ?_⟩
      have he : eI (ang n j.val) = eI (5 * Real.pi / 6) := by
        rw [show 5 * Real.pi / 6 = 2 * Real.pi * (5 : ℕ) / (12 : ℕ) by push_cast; ring]
        exact (rootPoint_eq_eI_frac hn j (by norm_num : 0 < 12) (by norm_num : 5 < 12)).mpr h12
      rw [rootPoint_n_val, he, hr0, one_mul]
      have := rootPoint3_sub_self_one
      rw [hr0] at this
      linear_combination this
  have h2 : (∃ u : ℝ, 0 ≤ u ∧
      rootPoint 3 2 = rootPoint 3 0 + (u : ℂ) * (rootPoint 3 0 * rootPoint n j.val)) ↔
      12 * j.val = 7 * n := by
    constructor
    · rintro ⟨u, hu, heq⟩
      have hsub : (u : ℂ) * eI (ang n j.val) = (Real.sqrt 3 : ℂ) * eI (7 * Real.pi / 6) := by
        rw [← rootPoint3_sub_self_two, heq, hr0, one_mul, rootPoint_n_val]; ring
      have hu_pos : 0 < u := by
        rcases hu.eq_or_lt with rfl | hpos
        · simp only [Complex.ofReal_zero, zero_mul] at hsub
          exact absurd hsub.symm (mul_ne_zero (Complex.ofReal_ne_zero.mpr hrt3.ne') (eI_ne_zero _))
        · exact hpos
      have he := ((pos_mul_eI_eq_iff hu_pos hrt3).mp hsub).2
      rw [show 7 * Real.pi / 6 = 2 * Real.pi * (7 : ℕ) / (12 : ℕ) by push_cast; ring] at he
      exact (rootPoint_eq_eI_frac hn j (by norm_num : 0 < 12) (by norm_num : 7 < 12)).mp he
    · intro h12
      refine ⟨Real.sqrt 3, hrt3.le, ?_⟩
      have he : eI (ang n j.val) = eI (7 * Real.pi / 6) := by
        rw [show 7 * Real.pi / 6 = 2 * Real.pi * (7 : ℕ) / (12 : ℕ) by push_cast; ring]
        exact (rootPoint_eq_eI_frac hn j (by norm_num : 0 < 12) (by norm_num : 7 < 12)).mpr h12
      rw [rootPoint_n_val, he, hr0, one_mul]
      have := rootPoint3_sub_self_two
      rw [hr0] at this
      linear_combination this
  constructor
  · rintro ⟨k, hk0, h⟩
    fin_cases k
    · exact absurd rfl hk0
    · exact Or.inl (h1.mp h)
    · exact Or.inr (h2.mp h)
  · rintro (h | h)
    · exact ⟨1, by decide, h1.mpr h⟩
    · exact ⟨2, by decide, h2.mpr h⟩

private lemma onOpenClippedRay_of_no_vertex {n : ℕ} (hn : 0 < n) (i : Fin 3) (j : Fin n) (z : ℂ)
    (h5 : 12 * j.val ≠ 5 * n) (h7 : 12 * j.val ≠ 7 * n)
    (hz : ∃ t : ℝ, 0 < t ∧ z = rootPoint 3 i.val + (t : ℂ) * (rootPoint 3 i.val * rootPoint n j.val)) :
    onOpenClippedRay n i j z := by
  obtain ⟨t, ht, hzt⟩ := hz
  refine ⟨t, ht, hzt, fun k hki u hu hku => ?_⟩
  exfalso
  have h := (ray_hits_vertex_iff hn i j).mp ⟨k, hki, u, hu, hku⟩
  rcases h with h | h
  · exact h5 h
  · exact h7 h

private lemma on_ray_line_eq {n : ℕ} (i : Fin 3) (j : Fin n) {z : ℂ} {t : ℝ}
    (hz : z = rootPoint 3 i.val + (t : ℂ) * (rootPoint 3 i.val * rootPoint n j.val)) :
    z.re * Real.sin (2 * Real.pi * (i.val : ℝ) / 3 + ang n j.val) -
      z.im * Real.cos (2 * Real.pi * (i.val : ℝ) / 3 + ang n j.val) =
      Real.sin (ang n j.val) := by
  have h1 : z * eI (-(2 * Real.pi * (i.val : ℝ) / 3 + ang n j.val)) =
      eI (-ang n j.val) + (t : ℂ) := by
    rw [hz, rootPoint3_val, rootPoint_n_val, add_mul, ← eI_add, mul_assoc (t : ℂ), ← eI_add, ← eI_add]
    have ha : 2 * Real.pi * (i.val : ℝ) / 3 + -(2 * Real.pi * (i.val : ℝ) / 3 + ang n j.val) = -ang n j.val := by ring
    have hb : 2 * Real.pi * (i.val : ℝ) / 3 + ang n j.val + -(2 * Real.pi * (i.val : ℝ) / 3 + ang n j.val) = 0 := by ring
    rw [ha, hb, eI_zero, mul_one]
  have him := congrArg Complex.im h1
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_im, add_zero, eI_re, eI_im,
    Real.cos_neg, Real.sin_neg] at him
  linarith

private lemma concurrent_imp_sin_sum_zero {n : ℕ} {f : Fin 3 → Fin n}
    (h : ∃ z : ℂ, ∀ i : Fin 3, onOpenClippedRay n i (f i) z) :
    let θ := fun i : Fin 3 => ang n (f i).val
    Real.sin (θ 0 + θ 1 - θ 2) + Real.sin (θ 1 + θ 2 - θ 0) + Real.sin (θ 2 + θ 0 - θ 1) = 0 := by
  intro θ
  obtain ⟨z, hz⟩ := h
  obtain ⟨t0, _, hz0, _⟩ := hz 0
  obtain ⟨t1, _, hz1, _⟩ := hz 1
  obtain ⟨t2, _, hz2, _⟩ := hz 2
  let φ0 : ℝ := 2 * Real.pi * ((0 : Fin 3).val : ℝ) / 3 + θ 0
  let φ1 : ℝ := 2 * Real.pi * ((1 : Fin 3).val : ℝ) / 3 + θ 1
  let φ2 : ℝ := 2 * Real.pi * ((2 : Fin 3).val : ℝ) / 3 + θ 2
  have eq0 : z.re * Real.sin φ0 - z.im * Real.cos φ0 = Real.sin (θ 0) := on_ray_line_eq 0 (f 0) hz0
  have eq1 : z.re * Real.sin φ1 - z.im * Real.cos φ1 = Real.sin (θ 1) := on_ray_line_eq 1 (f 1) hz1
  have eq2 : z.re * Real.sin φ2 - z.im * Real.cos φ2 = Real.sin (θ 2) := on_ray_line_eq 2 (f 2) hz2
  have hdet : Real.sin (θ 0) * Real.sin (φ2 - φ1) + Real.sin (θ 1) * Real.sin (φ0 - φ2) +
      Real.sin (θ 2) * Real.sin (φ1 - φ0) = 0 := by
    rw [← eq0, ← eq1, ← eq2, Real.sin_sub, Real.sin_sub, Real.sin_sub]
    ring
  have hd21 : Real.sin (φ2 - φ1) = Real.sin (θ 2 - θ 1 + 2 * Real.pi / 3) := by
    congr 1; dsimp [φ2, φ1]; push_cast; ring
  have hd02 : Real.sin (φ0 - φ2) = Real.sin (θ 0 - θ 2 + 2 * Real.pi / 3) := by
    have : φ0 - φ2 = (θ 0 - θ 2 + 2 * Real.pi / 3) - 2 * Real.pi := by dsimp [φ0, φ2]; push_cast; ring
    rw [this, Real.sin_sub_two_pi]
  have hd10 : Real.sin (φ1 - φ0) = Real.sin (θ 1 - θ 0 + 2 * Real.pi / 3) := by
    congr 1; dsimp [φ1, φ0]; push_cast; ring
  rw [hd21, hd02, hd10] at hdet
  have hprod : ∀ a b : ℝ, 2 * Real.sin a * Real.sin b = Real.cos (a - b) - Real.cos (a + b) := by
    intro a b; rw [Real.cos_sub, Real.cos_add]; ring
  let A : ℝ := θ 0 + θ 1 - θ 2
  let B : ℝ := θ 1 + θ 2 - θ 0
  let C : ℝ := θ 2 + θ 0 - θ 1
  have h1 : 2 * Real.sin (θ 0) * Real.sin (θ 2 - θ 1 + 2 * Real.pi / 3) =
      Real.cos (A - 2 * Real.pi / 3) - Real.cos (C + 2 * Real.pi / 3) := by
    rw [hprod]; congr 2 <;> dsimp [A, C] <;> ring
  have h2 : 2 * Real.sin (θ 1) * Real.sin (θ 0 - θ 2 + 2 * Real.pi / 3) =
      Real.cos (B - 2 * Real.pi / 3) - Real.cos (A + 2 * Real.pi / 3) := by
    rw [hprod]; congr 2 <;> dsimp [A, B] <;> ring
  have h3 : 2 * Real.sin (θ 2) * Real.sin (θ 1 - θ 0 + 2 * Real.pi / 3) =
      Real.cos (C - 2 * Real.pi / 3) - Real.cos (B + 2 * Real.pi / 3) := by
    rw [hprod]; congr 2 <;> dsimp [B, C] <;> ring
  have hcdiff : ∀ X : ℝ, Real.cos (X - 2 * Real.pi / 3) - Real.cos (X + 2 * Real.pi / 3) =
      2 * Real.sin (2 * Real.pi / 3) * Real.sin X := by
    intro X; rw [Real.cos_sub, Real.cos_add]; ring
  have hsum : 2 * Real.sin (2 * Real.pi / 3) * (Real.sin A + Real.sin B + Real.sin C) = 0 := by
    have h4 : (Real.cos (A - 2 * Real.pi / 3) - Real.cos (A + 2 * Real.pi / 3)) +
        (Real.cos (B - 2 * Real.pi / 3) - Real.cos (B + 2 * Real.pi / 3)) +
        (Real.cos (C - 2 * Real.pi / 3) - Real.cos (C + 2 * Real.pi / 3)) = 0 := by
      linarith
    rw [hcdiff A, hcdiff B, hcdiff C] at h4
    linarith
  have hsin_pos : Real.sin (2 * Real.pi / 3) ≠ 0 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    positivity
  exact (mul_eq_zero.mp hsum).resolve_left (mul_ne_zero two_ne_zero hsin_pos)

/- Part 2: Mann's Theorem 1 for minimal vanishing sums of at most 6 roots of unity -/

private lemma aeval_pow_eq_zero_of_aeval_eq_zero {M t : ℕ} (hM : 0 < M)
    (ht : Nat.Coprime t M) (P : Polynomial ℚ)
    (h0 : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / M)) P = 0) :
    Polynomial.aeval ((Complex.exp (2 * Real.pi * Complex.I / M)) ^ t) P = 0 := by
  have : NeZero (M : ℚ) := ⟨Nat.cast_ne_zero.mpr hM.ne'⟩
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / M)) M :=
    Complex.isPrimitiveRoot_exp M hM.ne'
  have hζt : IsPrimitiveRoot ((Complex.exp (2 * Real.pi * Complex.I / M)) ^ t) M :=
    hζ.pow_of_coprime t ht
  have hmin : Polynomial.cyclotomic M ℚ = minpoly ℚ (Complex.exp (2 * Real.pi * Complex.I / M)) :=
    hζ.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hM)
  have hdvd : Polynomial.cyclotomic M ℚ ∣ P := hmin ▸ minpoly.dvd ℚ _ h0
  obtain ⟨Q, rfl⟩ := hdvd
  rw [map_mul]
  have hcyc : Polynomial.aeval ((Complex.exp (2 * Real.pi * Complex.I / M)) ^ t) (Polynomial.cyclotomic M ℚ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hζt.isRoot_cyclotomic hM
  rw [hcyc, zero_mul]

private lemma poly_eq_zero_of_roots_ge {H : Polynomial ℂ} {d : ℕ}
    (hdeg : ∀ m, d ≤ m → H.coeff m = 0)
    (S : Finset ℂ) (hcard : d ≤ S.card) (hroots : ∀ x ∈ S, H.eval x = 0) :
    H = 0 := by
  by_contra hne
  have hnat : H.natDegree < d := by
    by_contra! hge
    exact Polynomial.leadingCoeff_ne_zero.mpr hne (hdeg H.natDegree hge)
  have hsub : S ⊆ H.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact hroots x hx
  have h1 : S.card ≤ H.roots.toFinset.card := Finset.card_le_card hsub
  have h2 : H.roots.toFinset.card ≤ H.roots.card := Multiset.toFinset_card_le _
  have h3 : H.roots.card ≤ H.natDegree := Polynomial.card_roots' H
  omega

private lemma dvd_30_of_squarefree_lt7 {M : ℕ} (hM : 0 < M)
    (hsq : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ M) (hlt : ∀ p : ℕ, p.Prime → p ∣ M → p < 7) :
    M ∣ 30 := by
  rw [← Nat.factorization_le_iff_dvd hM.ne' (by norm_num)]
  intro p
  by_cases hp : p.Prime
  · by_cases hd : p ∣ M
    · have hle1 : M.factorization p ≤ 1 := by
        by_contra! hgt
        exact hsq p hp ((hp.pow_dvd_iff_le_factorization hM.ne').mpr hgt)
      have hplt : p < 7 := hlt p hp hd
      have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 := by
        interval_cases p <;> norm_num at hp <;> simp
      have h1 : p ^ 1 ∣ 30 := by rcases hp_cases with rfl | rfl | rfl <;> norm_num
      exact le_trans hle1 ((hp.pow_dvd_iff_le_factorization (by norm_num)).mp h1)
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime M hp]; exact Nat.zero_le _

private lemma pow_mod_eq {ζ : ℂ} {M : ℕ} (h : ζ ^ M = 1) (k : ℕ) :
    ζ ^ (k % M) = ζ ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k M, pow_add, pow_mul, h, one_pow, one_mul]

private lemma mann_minimal_order_dvd_30 :
    ∀ M : ℕ, 0 < M →
    ∀ (S : Finset ℕ) (c : ℕ → ℚ) (e : ℕ → ℕ),
      S.card ≤ 6 →
      (∀ i ∈ S, c i ≠ 0) →
      (∑ i ∈ S, (c i : ℂ) * (Complex.exp (2 * Real.pi * Complex.I / M)) ^ (e i) = 0) →
      (∀ T ⊆ S, T.Nonempty → T ≠ S →
        ∑ i ∈ T, (c i : ℂ) * (Complex.exp (2 * Real.pi * Complex.I / M)) ^ (e i) ≠ 0) →
      ∀ i ∈ S, ∀ j ∈ S,
        ((Complex.exp (2 * Real.pi * Complex.I / M)) ^ (e i)) ^ 30 =
          ((Complex.exp (2 * Real.pi * Complex.I / M)) ^ (e j)) ^ 30 := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
  intro hM S c e hcard hc hsum hmin
  by_cases hS : S.Nonempty
  swap
  · intro i hi; exact absurd ⟨i, hi⟩ hS
  obtain ⟨i₀, hi₀⟩ := hS
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / M)
  have hζ : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M hM.ne'
  have hζM : ζ ^ M = 1 := hζ.pow_eq_one
  have hζne : ζ ≠ 0 := Complex.exp_ne_zero _
  -- Shift exponents so e' i₀ = 0
  let sh : ℕ := M - e i₀ % M
  let e' : ℕ → ℕ := fun i => (e i + sh) % M
  have he'pow : ∀ i, ζ ^ (e' i) = ζ ^ (e i) * ζ ^ sh := fun i => by
    dsimp [e']; rw [pow_mod_eq hζM, pow_add]
  have he'0 : e' i₀ = 0 := by
    dsimp [e', sh]
    have hlt : e i₀ % M < M := Nat.mod_lt _ hM
    have h1 : e i₀ + (M - e i₀ % M) = (e i₀ / M + 1) * M := by
      have hdiv := Nat.div_add_mod (e i₀) M
      calc e i₀ + (M - e i₀ % M)
          = M * (e i₀ / M) + e i₀ % M + (M - e i₀ % M) := by rw [hdiv]
        _ = M * (e i₀ / M) + (e i₀ % M + (M - e i₀ % M)) := by ring
        _ = M * (e i₀ / M) + M := by rw [Nat.add_sub_cancel' hlt.le]
        _ = (e i₀ / M + 1) * M := by ring
    rw [h1, Nat.mul_mod_left]
  have hsum' : ∑ i ∈ S, (c i : ℂ) * ζ ^ (e' i) = 0 := by
    have h1 : ∑ i ∈ S, (c i : ℂ) * ζ ^ (e' i) =
        (∑ i ∈ S, (c i : ℂ) * ζ ^ (e i)) * ζ ^ sh := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_; rw [he'pow]; ring
    rw [h1, hsum, zero_mul]
  have hmin' : ∀ T ⊆ S, T.Nonempty → T ≠ S → ∑ i ∈ T, (c i : ℂ) * ζ ^ (e' i) ≠ 0 := by
    intro T hTS hTne hTneq h0
    apply hmin T hTS hTne hTneq
    have h1 : (∑ i ∈ T, (c i : ℂ) * ζ ^ (e i)) * ζ ^ sh = 0 := by
      rw [Finset.sum_mul]
      have h2 : ∑ i ∈ T, (c i : ℂ) * ζ ^ (e i) * ζ ^ sh =
          ∑ i ∈ T, (c i : ℂ) * ζ ^ (e' i) :=
        Finset.sum_congr rfl fun i _ => by rw [he'pow]; ring
      rw [h2, h0]
    exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero sh hζne)
  suffices hsuff : ∀ i ∈ S, ∀ j ∈ S, (ζ ^ (e' i)) ^ 30 = (ζ ^ (e' j)) ^ 30 by
    intro i hi j hj
    have h := hsuff i hi j hj
    rw [he'pow i, he'pow j, mul_pow, mul_pow] at h
    exact mul_right_cancel₀ (pow_ne_zero 30 (pow_ne_zero sh hζne)) h
  -- Factor out g = gcd(M, S.gcd e')
  set g : ℕ := Nat.gcd M (S.gcd e')
  have hg_dvd_M : g ∣ M := Nat.gcd_dvd_left _ _
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_M hM
  by_cases hg1 : 1 < g
  · let M' : ℕ := M / g
    have hM'mul : g * M' = M := Nat.mul_div_cancel' hg_dvd_M
    have hM'pos : 0 < M' := by
      rcases Nat.eq_zero_or_pos M' with h0 | hp
      · rw [h0, mul_zero] at hM'mul; omega
      · exact hp
    have hM'lt : M' < M := Nat.div_lt_self hM hg1
    have hζg : ζ ^ g = Complex.exp (2 * Real.pi * Complex.I / M') := by
      dsimp [ζ]; rw [← Complex.exp_nat_mul]
      congr 1
      have hgne : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      have hM'ne : (M' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM'pos.ne'
      have hMc : (M : ℂ) = (g : ℂ) * (M' : ℂ) := by exact_mod_cast hM'mul.symm
      rw [hMc]; field_simp [hgne, hM'ne]
    have hpow : ∀ i ∈ S, ζ ^ (e' i) = (Complex.exp (2 * Real.pi * Complex.I / M')) ^ (e' i / g) := by
      intro i hi
      have hgi : g ∣ e' i := dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd hi)
      rw [← hζg, ← pow_mul, Nat.mul_div_cancel' hgi]
    have hres := ih M' hM'lt hM'pos S c (fun i => e' i / g) hcard hc
      (by convert hsum' using 1; exact Finset.sum_congr rfl fun i hi => by rw [hpow i hi])
      (fun T hTS hTne hTneq => by
        convert hmin' T hTS hTne hTneq using 1
        exact Finset.sum_congr rfl fun i hi => by rw [hpow i (hTS hi)])
    intro i hi j hj
    rw [hpow i hi, hpow j hj]
    exact hres i hi j hj
  · have hg_eq : g = 1 := by omega
    suffices hM30 : M ∣ 30 by
      obtain ⟨k, hk⟩ := hM30
      intro i _ j _
      have h30 : ζ ^ 30 = 1 := by rw [hk, pow_mul, hζM, one_pow]
      rw [← pow_mul, mul_comm, pow_mul, h30, one_pow, ← pow_mul, mul_comm, pow_mul, h30, one_pow]
    let P : Polynomial ℚ := ∑ i ∈ S, Polynomial.C (c i) * Polynomial.X ^ (e' i)
    have hP0 : Polynomial.aeval ζ P = 0 := by
      simp only [P, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, eq_ratCast]
      exact hsum'
    have hPconj : ∀ t : ℕ, Nat.Coprime t M →
        ∑ i ∈ S, (c i : ℂ) * ζ ^ (t * e' i) = 0 := by
      intro t ht
      have h0 := aeval_pow_eq_zero_of_aeval_eq_zero hM ht P hP0
      simp only [P, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, eq_ratCast,
        ← pow_mul] at h0
      exact h0
    have hex_ndvd : ∀ p : ℕ, p.Prime → p ∣ M → ∃ i₁ ∈ S, ¬ p ∣ e' i₁ := by
      intro p hp hpM
      by_contra hall
      push Not at hall
      have hpd : p ∣ S.gcd e' := Finset.dvd_gcd hall
      have hpg : p ∣ g := Nat.dvd_gcd hpM hpd
      rw [hg_eq] at hpg
      exact hp.not_dvd_one hpg
    have hsq : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ M := by
      -- Case 1: squarefree (no p^2 ∣ M)
      intro p hp hp2
      obtain ⟨i₁, hi₁, hndvd1⟩ := hex_ndvd p hp (dvd_trans (dvd_pow_self p two_ne_zero) hp2)
      let M' : ℕ := M / p
      have hMp : p * M' = M := Nat.mul_div_cancel' (dvd_trans (dvd_pow_self p two_ne_zero) hp2)
      have hpM' : p ∣ M' := by
        obtain ⟨k, hk⟩ := hp2
        refine ⟨k, ?_⟩
        have : p * M' = p * (p * k) := by rw [hMp, hk]; ring
        exact mul_left_cancel₀ hp.ne_zero this
      have hM'pos : 0 < M' := Nat.pos_of_dvd_of_pos ⟨p, by rw [mul_comm, hMp]⟩ hM
      set ξ : ℂ := ζ ^ M'
      have hξp : ξ ^ p = 1 := by dsimp [ξ]; rw [← pow_mul, mul_comm, hMp, hζM]
      let H : Polynomial ℂ :=
        ∑ s ∈ Finset.range p,
          Polynomial.C (∑ i ∈ S.filter (fun i => e' i % p = s), (c i : ℂ) * ζ ^ (e' i)) *
            Polynomial.X ^ s
      have hH0 : H = 0 := by
        apply poly_eq_zero_of_roots_ge (d := p) (S := (Finset.range p).image (fun j => ξ ^ j))
        · intro m hm
          simp only [H, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          apply Finset.sum_eq_zero
          intro s hs
          rw [Finset.mem_range] at hs
          rw [if_neg (by omega)]
        · rw [Finset.card_image_of_injOn]
          · rw [Finset.card_range]
          · intro a ha b hb hab
            rw [Finset.mem_coe, Finset.mem_range] at ha hb
            dsimp [ξ] at hab
            rw [← pow_mul, ← pow_mul] at hab
            have hlt_a : M' * a < M := by nlinarith
            have hlt_b : M' * b < M := by nlinarith
            have heq := hζ.pow_inj hlt_a hlt_b hab
            exact mul_left_cancel₀ hM'pos.ne' heq
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          have htcop : Nat.Coprime (1 + j * M') M := by
            rw [Nat.coprime_iff_gcd_eq_one]
            by_contra hne
            obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
            have hqt : q ∣ 1 + j * M' := dvd_trans hqd (Nat.gcd_dvd_left _ _)
            have hqM : q ∣ M := dvd_trans hqd (Nat.gcd_dvd_right _ _)
            have hqM' : q ∣ M' := by
              rw [← hMp] at hqM
              rcases hq.dvd_mul.mp hqM with hqp | hqM'
              · exact dvd_trans hqp hpM'
              · exact hqM'
            have hq1 : q ∣ 1 := (Nat.dvd_add_left (dvd_mul_of_dvd_right hqM' j)).mp hqt
            exact hq.not_dvd_one hq1
          have hev : H.eval (ξ ^ j) = ∑ i ∈ S, (c i : ℂ) * ζ ^ ((1 + j * M') * e' i) := by
            simp only [H, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
            have h1 : ∀ s ∈ Finset.range p,
                ∑ i ∈ S.filter (fun i => e' i % p = s), (c i : ℂ) * ζ ^ (e' i) * (ξ ^ j) ^ s =
                ∑ i ∈ S.filter (fun i => e' i % p = s), (c i : ℂ) * ζ ^ ((1 + j * M') * e' i) := by
              intro s _
              refine Finset.sum_congr rfl fun i hi => ?_
              have hmod : e' i % p = s := (Finset.mem_filter.mp hi).2
              rw [← hmod, ← pow_mul, mul_comm j (e' i % p), pow_mul, pow_mod_eq hξp,
                ← pow_mul, mul_comm (e' i) j]
              dsimp [ξ]
              rw [← pow_mul, mul_assoc, ← pow_add, show e' i + M' * (j * e' i) = (1 + j * M') * e' i by ring]
            rw [Finset.sum_congr rfl h1]
            exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)) _
          rw [hev]
          exact hPconj (1 + j * M') htcop
      have hc0 : H.coeff 0 = 0 := by rw [hH0, Polynomial.coeff_zero]
      simp only [H, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hc0
      rw [Finset.sum_eq_single 0] at hc0
      · simp only [↓reduceIte] at hc0
        exact hmin' (S.filter (fun i => e' i % p = 0)) (Finset.filter_subset _ S)
          ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, by rw [he'0, Nat.zero_mod]⟩⟩
          (fun hEq => by
            rw [← hEq] at hi₁
            exact hndvd1 (Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp hi₁).2))
          hc0
      · intro s _ hs0; rw [if_neg hs0.symm]
      · intro h0; exact absurd (Finset.mem_range.mpr hp.pos) h0
    apply dvd_30_of_squarefree_lt7 hM hsq
    -- Case 2: every prime p ∣ M satisfies p < 7
    intro p hp hpM
    by_contra! hp7
    have hp2 : ¬ p ^ 2 ∣ M := hsq p hp
    obtain ⟨i₁, hi₁, hndvd1⟩ := hex_ndvd p hp hpM
    let M' : ℕ := M / p
    have hMp : p * M' = M := Nat.mul_div_cancel' hpM
    have hM'pos : 0 < M' := by
      rcases Nat.eq_zero_or_pos M' with h0 | hpos
      · rw [h0, mul_zero] at hMp; omega
      · exact hpos
    have hndvdM' : ¬ p ∣ M' := fun h => hp2 (by rw [sq, ← hMp]; exact mul_dvd_mul_left p h)
    have hcop : Nat.Coprime p M' := hp.coprime_iff_not_dvd.mpr hndvdM'
    let a : ℤ := Nat.gcdA p M'
    let b : ℤ := Nat.gcdB p M'
    have hab : (p : ℤ) * a + (M' : ℤ) * b = 1 := by
      have h := Nat.gcd_eq_gcd_ab p M'
      rw [hcop.gcd_eq_one] at h
      exact_mod_cast h.symm
    have hMc : (M : ℤ) = (p : ℤ) * (M' : ℤ) := by exact_mod_cast hMp.symm
    have hcrt : ∀ d : ℤ, (p : ℤ) ∣ d → (M' : ℤ) ∣ d → (M : ℤ) ∣ d := by
      rintro d ⟨x, hx⟩ ⟨y, hy⟩
      refine ⟨a * y + b * x, ?_⟩
      rw [hMc]
      linear_combination d * hab.symm + (p : ℤ) * a * hy + (M' : ℤ) * b * hx
    have hpow_z : ∀ k l : ℕ, (M : ℤ) ∣ (k : ℤ) - (l : ℤ) → ζ ^ k = ζ ^ l := by
      intro k l hd
      have hmod : (k : ℤ) % (M : ℤ) = (l : ℤ) % (M : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
      have hnat : k % M = l % M := by exact_mod_cast hmod
      rw [← pow_mod_eq hζM k, ← pow_mod_eq hζM l, hnat]
    have hMz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    let r : ℕ → ℕ := fun i => Int.toNat ((b * (e' i : ℤ)) % (p : ℤ))
    let u : ℕ → ℕ := fun i => Int.toNat (((p : ℤ) * a * (e' i : ℤ)) % (M : ℤ))
    have hr_cast : ∀ i, (r i : ℤ) = (b * (e' i : ℤ)) % (p : ℤ) := fun i =>
      Int.toNat_of_nonneg (Int.emod_nonneg _ hpz)
    have hr_lt : ∀ i, r i < p := fun i => by
      have : (r i : ℤ) < (p : ℤ) := by rw [hr_cast]; exact Int.emod_lt_of_pos _ (by exact_mod_cast hp.pos)
      exact_mod_cast this
    have hu_cast : ∀ i, (u i : ℤ) = ((p : ℤ) * a * (e' i : ℤ)) % (M : ℤ) := fun i =>
      Int.toNat_of_nonneg (Int.emod_nonneg _ hMz)
    have hr_dvd : ∀ i, (p : ℤ) ∣ (r i : ℤ) - b * (e' i : ℤ) := fun i => by
      rw [hr_cast, Int.dvd_iff_emod_eq_zero, Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]
    have hu_dvd : ∀ i, (M : ℤ) ∣ (u i : ℤ) - (p : ℤ) * a * (e' i : ℤ) := fun i => by
      rw [hu_cast, Int.dvd_iff_emod_eq_zero, Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]
    set ξ : ℂ := ζ ^ M'
    have hξp : ξ ^ p = 1 := by dsimp [ξ]; rw [← pow_mul, mul_comm, hMp, hζM]
    let w : ℕ → ℂ := fun i => ζ ^ (u i)
    let H : Polynomial ℂ :=
      ∑ s ∈ Finset.range p,
        Polynomial.C (∑ i ∈ S.filter (fun i => r i = s), (c i : ℂ) * w i) * Polynomial.X ^ s
    have hHeval : ∀ j ∈ Finset.Ico 1 p, H.eval (ξ ^ j) = 0 := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      let tz : ℤ := (p : ℤ) * a + (M' : ℤ) * b * (j : ℤ)
      let t : ℕ := Int.toNat (tz % (M : ℤ))
      have ht_cast : (t : ℤ) = tz % (M : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hMz)
      have ht_dvd : (M : ℤ) ∣ (t : ℤ) - tz := by
        rw [ht_cast, Int.dvd_iff_emod_eq_zero, Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]
      have htcop : Nat.Coprime t M := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
        have hqt : (q : ℤ) ∣ (t : ℤ) := by exact_mod_cast dvd_trans hqd (Nat.gcd_dvd_left _ _)
        have hqM : q ∣ M := dvd_trans hqd (Nat.gcd_dvd_right _ _)
        rw [← hMp] at hqM
        rcases hq.dvd_mul.mp hqM with hqp | hqM'
        · have hqp' : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
          subst hqp'
          have h1 : (q : ℤ) ∣ (t : ℤ) - tz := dvd_trans ⟨(M' : ℤ), by rw [hMc]⟩ ht_dvd
          have h2 : (q : ℤ) ∣ tz := (dvd_sub_right hqt).mp h1
          have h3 : (q : ℤ) ∣ (j : ℤ) := by
            have h4 : (j : ℤ) = tz + (q : ℤ) * (a * ((j : ℤ) - 1)) := by
              dsimp [tz]; linear_combination (j : ℤ) * hab.symm
            rw [h4]; exact dvd_add h2 (dvd_mul_right _ _)
          have h3n : q ∣ j := by exact_mod_cast h3
          exact absurd (Nat.le_of_dvd (by omega) h3n) (by omega)
        · have hqM'z : (q : ℤ) ∣ (M' : ℤ) := by exact_mod_cast hqM'
          have h1 : (q : ℤ) ∣ (t : ℤ) - tz := dvd_trans (dvd_trans hqM'z ⟨(p : ℤ), by rw [hMc]; ring⟩) ht_dvd
          have h2 : (q : ℤ) ∣ tz := (dvd_sub_right hqt).mp h1
          have h3 : (q : ℤ) ∣ 1 := by
            have h4 : (1 : ℤ) = tz + (M' : ℤ) * (b * (1 - (j : ℤ))) := by
              dsimp [tz]; linear_combination hab.symm
            rw [h4]; exact dvd_add h2 (dvd_mul_of_dvd_left hqM'z _)
          have h3n : q ∣ 1 := by exact_mod_cast h3
          exact hq.not_dvd_one h3n
      have hterm : ∀ i, w i * (ξ ^ j) ^ (r i) = ζ ^ (t * e' i) := by
        intro i
        dsimp [w, ξ]
        rw [← pow_mul, ← pow_mul, ← pow_add]
        apply hpow_z
        have hd : ((u i + M' * (j * r i) : ℕ) : ℤ) - ((t * e' i : ℕ) : ℤ) =
            ((u i : ℤ) - (p : ℤ) * a * (e' i : ℤ)) - ((t : ℤ) - tz) * (e' i : ℤ) +
              (M' : ℤ) * (j : ℤ) * ((r i : ℤ) - b * (e' i : ℤ)) := by
          dsimp [tz]; ring
        rw [hd]
        apply hcrt
        · refine dvd_add (dvd_sub ?_ ?_) ?_
          · exact dvd_trans ⟨(M' : ℤ), hMc⟩ (hu_dvd i)
          · exact dvd_mul_of_dvd_left (dvd_trans ⟨(M' : ℤ), hMc⟩ ht_dvd) _
          · exact dvd_mul_of_dvd_right (hr_dvd i) _
        · refine dvd_add (dvd_sub ?_ ?_) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
          · exact dvd_trans ⟨(p : ℤ), by rw [hMc]; ring⟩ (hu_dvd i)
          · exact dvd_mul_of_dvd_left (dvd_trans ⟨(p : ℤ), by rw [hMc]; ring⟩ ht_dvd) _
      have hev : H.eval (ξ ^ j) = ∑ i ∈ S, (c i : ℂ) * ζ ^ (t * e' i) := by
        simp only [H, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
        have h1 : ∀ s ∈ Finset.range p,
            ∑ i ∈ S.filter (fun i => r i = s), (c i : ℂ) * w i * (ξ ^ j) ^ s =
            ∑ i ∈ S.filter (fun i => r i = s), (c i : ℂ) * ζ ^ (t * e' i) := by
          intro s _
          refine Finset.sum_congr rfl fun i hi => ?_
          have hrs : r i = s := (Finset.mem_filter.mp hi).2
          rw [← hrs, mul_assoc, hterm i]
        rw [Finset.sum_congr rfl h1]
        exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_range.mpr (hr_lt i)) _
      rw [hev]
      exact hPconj t htcop
    let G : Polynomial ℂ :=
      H - Polynomial.C (H.coeff (p - 1)) * (∑ s ∈ Finset.range p, Polynomial.X ^ s)
    have hG0 : G = 0 := by
      apply poly_eq_zero_of_roots_ge (d := p - 1) (S := (Finset.Ico 1 p).image (fun j => ξ ^ j))
      · intro m hm
        simp only [G, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
          Polynomial.coeff_X_pow]
        by_cases hmp : m < p
        · have hmeq : m = p - 1 := by omega
          subst hmeq
          rw [Finset.sum_eq_single (p - 1)]
          · simp only [↓reduceIte, mul_one, sub_self]
          · intro s _ hs; rw [if_neg hs.symm]
          · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
        · have hHm : H.coeff m = 0 := by
            simp only [H, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
            apply Finset.sum_eq_zero
            intro s hs; rw [Finset.mem_range] at hs; rw [if_neg (by omega)]
          have hSm : (∑ s ∈ Finset.range p, if m = s then (1 : ℂ) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro s hs; rw [Finset.mem_range] at hs; rw [if_neg (by omega)]
          rw [hHm, hSm, mul_zero, sub_zero]
      · rw [Finset.card_image_of_injOn]
        · rw [Nat.card_Ico]
        · intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
          dsimp [ξ] at hab
          rw [← pow_mul, ← pow_mul] at hab
          have hlt_a : M' * a < M := by nlinarith
          have hlt_b : M' * b < M := by nlinarith
          exact mul_left_cancel₀ hM'pos.ne' (hζ.pow_inj hlt_a hlt_b hab)
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        rw [Finset.mem_Ico] at hj
        simp only [G, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
        rw [hHeval j (Finset.mem_Ico.mpr hj)]
        have hgeom : ∑ s ∈ Finset.range p, (ξ ^ j) ^ s = 0 := by
          have hmul : (∑ s ∈ Finset.range p, (ξ ^ j) ^ s) * (ξ ^ j - 1) = 0 := by
            rw [geom_sum_mul, ← pow_mul, mul_comm j p, pow_mul, hξp, one_pow, sub_self]
          have hne1 : ξ ^ j - 1 ≠ 0 := by
            intro h0
            have heq : ζ ^ (M' * j) = ζ ^ 0 := by
              rw [pow_zero]; dsimp [ξ] at h0; rw [← pow_mul] at h0; exact sub_eq_zero.mp h0
            have h0j := hζ.pow_inj (by nlinarith) hM heq
            nlinarith
          exact (mul_eq_zero.mp hmul).resolve_right hne1
        rw [hgeom, mul_zero, sub_zero]
    have hex_s0 : ∃ s₀ ∈ Finset.range p, s₀ ∉ S.image r := by
      by_contra hall
      push Not at hall
      have hsub : Finset.range p ⊆ S.image r := hall
      have h1 : p ≤ (S.image r).card := by simpa [Finset.card_range] using Finset.card_le_card hsub
      have h2 : (S.image r).card ≤ S.card := Finset.card_image_le
      omega
    obtain ⟨s₀, hs₀, hs₀_not⟩ := hex_s0
    have hHs₀ : H.coeff s₀ = 0 := by
      simp only [H, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single s₀]
      · simp only [↓reduceIte]
        apply Finset.sum_eq_zero
        intro i hi
        exfalso
        exact hs₀_not (Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩)
      · intro s _ hs; rw [if_neg hs.symm]
      · intro h; exact absurd hs₀ h
    have hHtop : H.coeff (p - 1) = 0 := by
      have hc := congrArg (fun Q : Polynomial ℂ => Q.coeff s₀) hG0
      simp only [G, Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, hHs₀, zero_sub] at hc
      rw [Finset.sum_eq_single s₀] at hc
      · simp only [↓reduceIte, mul_one, neg_eq_zero] at hc; exact hc
      · intro s _ hs; rw [if_neg hs.symm]
      · intro h; exact absurd hs₀ h
    have hH0 : H = 0 := by
      have h1 : G = H := by simp only [G, hHtop, map_zero, zero_mul, sub_zero]
      exact h1.symm.trans hG0
    have hr0_iff : ∀ i, r i = 0 ↔ p ∣ e' i := by
      intro i
      constructor
      · intro h0
        have h1 : (p : ℤ) ∣ b * (e' i : ℤ) := by
          have := hr_dvd i; rw [h0, Nat.cast_zero, zero_sub, dvd_neg] at this; exact this
        have h2 : (p : ℤ) ∣ (e' i : ℤ) := by
          have h3 : (e' i : ℤ) = (p : ℤ) * (a * (e' i : ℤ)) + (M' : ℤ) * (b * (e' i : ℤ)) := by
            linear_combination (e' i : ℤ) * hab.symm
          rw [h3]; exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right h1 _)
        exact_mod_cast h2
      · rintro ⟨k, hk⟩
        have h1 : (p : ℤ) ∣ b * (e' i : ℤ) := ⟨b * (k : ℤ), by push_cast [hk]; ring⟩
        have h2 : (b * (e' i : ℤ)) % (p : ℤ) = 0 := Int.emod_eq_zero_of_dvd h1
        have h3 : (r i : ℤ) = 0 := by rw [hr_cast, h2]
        exact_mod_cast h3
    have hw_eq : ∀ i, r i = 0 → w i = ζ ^ (e' i) := by
      intro i h0
      have hpe : (p : ℤ) ∣ (e' i : ℤ) := by exact_mod_cast (hr0_iff i).mp h0
      dsimp [w]
      apply hpow_z
      apply hcrt
      · have h1 : (p : ℤ) ∣ (u i : ℤ) - (p : ℤ) * a * (e' i : ℤ) := dvd_trans ⟨(M' : ℤ), hMc⟩ (hu_dvd i)
        have h2 : (p : ℤ) ∣ (u i : ℤ) := (dvd_sub_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mp h1
        exact dvd_sub h2 hpe
      · have h1 : (M' : ℤ) ∣ (u i : ℤ) - (p : ℤ) * a * (e' i : ℤ) :=
          dvd_trans ⟨(p : ℤ), by rw [hMc]; ring⟩ (hu_dvd i)
        have h2 : (u i : ℤ) - (e' i : ℤ) =
            ((u i : ℤ) - (p : ℤ) * a * (e' i : ℤ)) - (M' : ℤ) * (b * (e' i : ℤ)) := by
          linear_combination (e' i : ℤ) * hab
        rw [h2]; exact dvd_sub h1 (dvd_mul_right _ _)
    have hc0 : H.coeff 0 = 0 := by rw [hH0, Polynomial.coeff_zero]
    simp only [H, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hc0
    rw [Finset.sum_eq_single 0] at hc0
    · simp only [↓reduceIte] at hc0
      have hsumT : ∑ i ∈ S.filter (fun i => r i = 0), (c i : ℂ) * ζ ^ (e' i) = 0 := by
        rw [← hc0]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hw_eq i (Finset.mem_filter.mp hi).2]
      exact hmin' (S.filter (fun i => r i = 0)) (Finset.filter_subset _ S)
        ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, (hr0_iff i₀).mpr (by rw [he'0]; exact dvd_zero p)⟩⟩
        (fun hEq => by
          rw [← hEq] at hi₁
          exact hndvd1 ((hr0_iff i₁).mp (Finset.mem_filter.mp hi₁).2))
        hsumT
    · intro s _ hs0; rw [if_neg hs0.symm]
    · intro h0; exact absurd (Finset.mem_range.mpr hp.pos) h0

private lemma eI_sub_inv (x : ℝ) :
    eI x - (eI x)⁻¹ = ((2 * Real.sin x : ℝ) : ℂ) * Complex.I := by
  rw [← eI_neg]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, eI_re, Real.cos_neg]; ring
  · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, eI_im, Real.sin_neg]; ring

private lemma eI_nat_mul_ang_eq_one_iff {n : ℕ} (hn : 0 < n) (m j : ℕ) :
    eI ((m : ℝ) * ang n j) = 1 ↔ n ∣ m * j := by
  rw [eI_eq_one_iff]
  unfold ang
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  constructor
  · rintro ⟨k, hk⟩
    have h1 : ((m * j : ℕ) : ℝ) / (n : ℝ) = (k : ℝ) := by
      apply mul_right_cancel₀ hpi
      calc ((m * j : ℕ) : ℝ) / (n : ℝ) * (2 * Real.pi)
          = (m : ℝ) * (2 * Real.pi * (j : ℝ) / (n : ℝ)) := by push_cast; ring
        _ = (k : ℝ) * (2 * Real.pi) := hk
    have h2 : ((m * j : ℕ) : ℝ) = (n : ℝ) * (k : ℝ) := by
      have := (div_eq_iff hn').mp h1; linarith
    have h3 : ((m * j : ℕ) : ℤ) = (n : ℤ) * k := by exact_mod_cast h2
    have hkn : 0 ≤ k := by nlinarith [Nat.cast_nonneg (α := ℤ) (m * j), (Nat.cast_pos (α := ℤ)).mpr hn]
    refine ⟨Int.toNat k, ?_⟩
    have hk' : (Int.toNat k : ℤ) = k := Int.toNat_of_nonneg hkn
    have h4 : ((m * j : ℕ) : ℤ) = ((n * Int.toNat k : ℕ) : ℤ) := by push_cast; rw [hk']; exact h3
    exact_mod_cast h4
  · rintro ⟨k, hk⟩
    refine ⟨(k : ℤ), ?_⟩
    have h1 : ((m * j : ℕ) : ℝ) = (n : ℝ) * (k : ℝ) := by exact_mod_cast hk
    rw [show (m : ℝ) * (2 * Real.pi * (j : ℝ) / (n : ℝ)) =
      2 * Real.pi * ((m * j : ℕ) : ℝ) / (n : ℝ) by push_cast; ring, h1]
    field_simp [hn']; simp

private lemma exists_minimal_vanishing_partition_aux (v : Fin 6 → ℂ) :
    ∀ k : ℕ, ∀ U : Finset (Fin 6), U.card = k → ∑ i ∈ U, v i = 0 →
      ∃ P : Finset (Finset (Fin 6)),
        (∀ B ∈ P, B.Nonempty) ∧
        (∀ B ∈ P, ∑ i ∈ B, v i = 0) ∧
        (∀ B ∈ P, ∀ T ⊆ B, T.Nonempty → T ≠ B → ∑ i ∈ T, v i ≠ 0) ∧
        (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
        P.biUnion id = U := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
  intro U hk hsum
  by_cases hU : U.Nonempty
  swap
  · refine ⟨∅, by simp, by simp, by simp, by simp, ?_⟩
    simp [Finset.not_nonempty_iff_eq_empty.mp hU]
  by_cases hmin : ∀ T ⊆ U, T.Nonempty → T ≠ U → ∑ i ∈ T, v i ≠ 0
  · refine ⟨{U}, by simpa using hU, by simpa using hsum, by simpa using hmin, ?_, by simp⟩
    intro B₁ h1 B₂ h2 hne
    simp only [Finset.mem_singleton] at h1 h2
    exact absurd (h1.trans h2.symm) hne
  · push Not at hmin
    obtain ⟨T, hTU, hTne, hTneq, hTsum⟩ := hmin
    have hTlt : T.card < k := by
      rw [← hk]
      exact Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hTU, hTneq⟩)
    have hSlt : (U \ T).card < k := by
      have h1 := Finset.card_sdiff_add_card_eq_card hTU
      have h2 := hTne.card_pos
      omega
    have hSsum : ∑ i ∈ U \ T, v i = 0 := by
      have h := Finset.sum_sdiff hTU (f := v)
      rw [hTsum, add_zero] at h
      exact h.trans hsum
    obtain ⟨P₁, h1ne, h1sum, h1min, h1disj, h1u⟩ := ih T.card hTlt T rfl hTsum
    obtain ⟨P₂, h2ne, h2sum, h2min, h2disj, h2u⟩ := ih (U \ T).card hSlt (U \ T) rfl hSsum
    have hsub1 : ∀ B ∈ P₁, B ⊆ T := fun B hB x hx => h1u ▸ Finset.mem_biUnion.mpr ⟨B, hB, hx⟩
    have hsub2 : ∀ B ∈ P₂, B ⊆ U \ T := fun B hB x hx => h2u ▸ Finset.mem_biUnion.mpr ⟨B, hB, hx⟩
    have hdisj12 : ∀ B₁ ∈ P₁, ∀ B₂ ∈ P₂, Disjoint B₁ B₂ := fun B₁ h1 B₂ h2 =>
      Disjoint.mono (hsub1 B₁ h1) (hsub2 B₂ h2) disjoint_sdiff_self_right
    refine ⟨P₁ ∪ P₂, ?_, ?_, ?_, ?_, ?_⟩
    · intro B hB; rcases Finset.mem_union.mp hB with h | h; exact h1ne B h; exact h2ne B h
    · intro B hB; rcases Finset.mem_union.mp hB with h | h; exact h1sum B h; exact h2sum B h
    · intro B hB; rcases Finset.mem_union.mp hB with h | h; exact h1min B h; exact h2min B h
    · intro B₁ h1 B₂ h2 hne
      rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
      · exact h1disj B₁ h1 B₂ h2 hne
      · exact hdisj12 B₁ h1 B₂ h2
      · exact (hdisj12 B₂ h2 B₁ h1).symm
      · exact h2disj B₁ h1 B₂ h2 hne
    · rw [Finset.union_biUnion, h1u, h2u]
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (hx | ⟨hx, _⟩); exact hTU hx; exact hx
      · intro hx; by_cases h : x ∈ T; exact Or.inl h; exact Or.inr ⟨hx, h⟩

private lemma pairing_no_conj_fourth_roots
    (σ : Fin 6 → Fin 6) (hσne : ∀ x, σ x ≠ x) (hσinv : ∀ x, σ (σ x) = x)
    (hconj : ∀ x, σ x ≠ (![3, 4, 5, 0, 1, 2] : Fin 6 → Fin 6) x)
    (q0 q1 q2 : ℂ) (hq0 : q0 ≠ 0)
    (hsq : ∀ x : Fin 6,
      (![q0, q1, q2, q0⁻¹, q1⁻¹, q2⁻¹] : Fin 6 → ℂ) x =
      (![q0, q1, q2, q0⁻¹, q1⁻¹, q2⁻¹] : Fin 6 → ℂ) (σ x)) :
    q0 ^ 2 = 1 ∧ q1 ^ 2 = 1 ∧ q2 ^ 2 = 1 := by
  have hσ_inj : Function.Injective σ := Function.LeftInverse.injective hσinv
  have hqsq : ∀ x y : ℂ, x ≠ 0 → x = y → x = y⁻¹ → x ^ 2 = 1 ∧ y ^ 2 = 1 := by
    intro x y hx hxy hxyi
    have hx2 : x ^ 2 = 1 := by
      rw [sq]; calc x * x = x * y⁻¹ := by rw [← hxyi]
        _ = x * x⁻¹ := by rw [← hxy]
        _ = 1 := mul_inv_cancel₀ hx
    exact ⟨hx2, hxy ▸ hx2⟩
  have hfin6 : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by decide
  have h0_cases : σ 0 = 1 ∨ σ 0 = 2 ∨ σ 0 = 4 ∨ σ 0 = 5 := by
    rcases hfin6 (σ 0) with h | h | h | h | h | h
    · exact absurd h (hσne 0)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd h (hconj 0)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  rcases h0_cases with h01 | h02 | h04 | h05
  · have h10 : σ 1 = 0 := by rw [← h01, hσinv]
    have h2_cases : σ 2 = 3 ∨ σ 2 = 4 := by
      rcases hfin6 (σ 2) with h | h | h | h | h | h
      · exact absurd (hσ_inj (h.trans h10.symm)) (by decide)
      · exact absurd (hσ_inj (h.trans h01.symm)) (by decide)
      · exact absurd h (hσne 2)
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h (hconj 2)
    rcases h2_cases with h23 | h24
    · have h32 : σ 3 = 2 := by rw [← h23, hσinv]
      have h45 : σ 4 = 5 := by
        rcases hfin6 (σ 4) with h | h | h | h | h | h
        · exact absurd (hσ_inj (h.trans h10.symm)) (by decide)
        · exact absurd h (hconj 4)
        · exact absurd (hσ_inj (h.trans h32.symm)) (by decide)
        · exact absurd (hσ_inj (h.trans h23.symm)) (by decide)
        · exact absurd h (hσne 4)
        · exact h
      have e1 : q0 = q1 := by simpa [h01] using hsq 0
      have e2 : q2 = q0⁻¹ := by simpa [h23] using hsq 2
      have e3 : q1⁻¹ = q2⁻¹ := by simpa [h45] using hsq 4
      have ⟨h0sq, h2sq⟩ := hqsq q0 q2 hq0 (e1.trans (inv_injective e3)) (by rw [e2, inv_inv])
      exact ⟨h0sq, e1 ▸ h0sq, h2sq⟩
    · have h42 : σ 4 = 2 := by rw [← h24, hσinv]
      have h35 : σ 3 = 5 := by
        rcases hfin6 (σ 3) with h | h | h | h | h | h
        · exact absurd h (hconj 3)
        · exact absurd (hσ_inj (h.trans h01.symm)) (by decide)
        · exact absurd (hσ_inj (h.trans h42.symm)) (by decide)
        · exact absurd h (hσne 3)
        · exact absurd (hσ_inj (h.trans h24.symm)) (by decide)
        · exact h
      have e1 : q0 = q1 := by simpa [h01] using hsq 0
      have e2 : q2 = q1⁻¹ := by simpa [h24] using hsq 2
      have e3 : q0⁻¹ = q2⁻¹ := by simpa [h35] using hsq 3
      have ⟨h0sq, h2sq⟩ := hqsq q0 q2 hq0 (inv_injective e3) (by rw [e2, inv_inv, e1])
      exact ⟨h0sq, e1 ▸ h0sq, h2sq⟩
  · have h20 : σ 2 = 0 := by rw [← h02, hσinv]
    have h1_cases : σ 1 = 3 ∨ σ 1 = 5 := by
      rcases hfin6 (σ 1) with h | h | h | h | h | h
      · exact absurd (hσ_inj (h.trans h20.symm)) (by decide)
      · exact absurd h (hσne 1)
      · exact absurd (hσ_inj (h.trans h02.symm)) (by decide)
      · exact Or.inl h
      · exact absurd h (hconj 1)
      · exact Or.inr h
    rcases h1_cases with h13 | h15
    · have h31 : σ 3 = 1 := by rw [← h13, hσinv]
      have h45 : σ 4 = 5 := by
        rcases hfin6 (σ 4) with h | h | h | h | h | h
        · exact absurd (hσ_inj (h.trans h20.symm)) (by decide)
        · exact absurd h (hconj 4)
        · exact absurd (hσ_inj (h.trans h02.symm)) (by decide)
        · exact absurd (hσ_inj (h.trans h13.symm)) (by decide)
        · exact absurd h (hσne 4)
        · exact h
      have e1 : q0 = q2 := by simpa [h02] using hsq 0
      have e2 : q1 = q0⁻¹ := by simpa [h13] using hsq 1
      have e3 : q1⁻¹ = q2⁻¹ := by simpa [h45] using hsq 4
      have ⟨h0sq, h1sq⟩ := hqsq q0 q1 hq0 (e1.trans (inv_injective e3).symm) (by rw [e2, inv_inv])
      exact ⟨h0sq, h1sq, e1 ▸ h0sq⟩
    · have h51 : σ 5 = 1 := by rw [← h15, hσinv]
      have h34 : σ 3 = 4 := by
        rcases hfin6 (σ 3) with h | h | h | h | h | h
        · exact absurd h (hconj 3)
        · exact absurd (hσ_inj (h.trans h51.symm)) (by decide)
        · exact absurd (hσ_inj (h.trans h02.symm)) (by decide)
        · exact absurd h (hσne 3)
        · exact h
        · exact absurd (hσ_inj (h.trans h15.symm)) (by decide)
      have e1 : q0 = q2 := by simpa [h02] using hsq 0
      have e2 : q1 = q2⁻¹ := by simpa [h15] using hsq 1
      have e3 : q0⁻¹ = q1⁻¹ := by simpa [h34] using hsq 3
      have ⟨h0sq, h1sq⟩ := hqsq q0 q1 hq0 (inv_injective e3) (by rw [e2, inv_inv, e1])
      exact ⟨h0sq, h1sq, e1 ▸ h0sq⟩
  · have h40 : σ 4 = 0 := by rw [← h04, hσinv]
    have h1_cases : σ 1 = 2 ∨ σ 1 = 5 := by
      rcases hfin6 (σ 1) with h | h | h | h | h | h
      · exact absurd (hσ_inj (h.trans h40.symm)) (by decide)
      · exact absurd h (hσne 1)
      · exact Or.inl h
      · have h31 : σ 3 = 1 := by rw [← h, hσinv]
        exfalso; apply hconj 2
        rcases hfin6 (σ 2) with h2 | h2 | h2 | h2 | h2 | h2
        · exact absurd (hσ_inj (h2.trans h40.symm)) (by decide)
        · exact absurd (hσ_inj (h2.trans h31.symm)) (by decide)
        · exact absurd h2 (hσne 2)
        · exact absurd (hσ_inj (h2.trans h.symm)) (by decide)
        · exact absurd (hσ_inj (h2.trans h04.symm)) (by decide)
        · exact h2
      · exact absurd h (hconj 1)
      · exact Or.inr h
    rcases h1_cases with h12 | h15
    · have h21 : σ 2 = 1 := by rw [← h12, hσinv]
      have h35 : σ 3 = 5 := by
        rcases hfin6 (σ 3) with h | h | h | h | h | h
        · exact absurd h (hconj 3)
        · exact absurd (hσ_inj (h.trans h21.symm)) (by decide)
        · exact absurd (hσ_inj (h.trans h12.symm)) (by decide)
        · exact absurd h (hσne 3)
        · exact absurd (hσ_inj (h.trans h04.symm)) (by decide)
        · exact h
      have e1 : q0 = q1⁻¹ := by simpa [h04] using hsq 0
      have e2 : q1 = q2 := by simpa [h12] using hsq 1
      have e3 : q0⁻¹ = q2⁻¹ := by simpa [h35] using hsq 3
      have ⟨h0sq, h1sq⟩ := hqsq q0 q1 hq0 ((inv_injective e3).trans e2.symm) e1
      exact ⟨h0sq, h1sq, e2 ▸ h1sq⟩
    · have h51 : σ 5 = 1 := by rw [← h15, hσinv]
      have h23 : σ 2 = 3 := by
        rcases hfin6 (σ 2) with h | h | h | h | h | h
        · exact absurd (hσ_inj (h.trans h40.symm)) (by decide)
        · exact absurd (hσ_inj (h.trans h51.symm)) (by decide)
        · exact absurd h (hσne 2)
        · exact h
        · exact absurd (hσ_inj (h.trans h04.symm)) (by decide)
        · exact absurd h (hconj 2)
      have e1 : q0 = q1⁻¹ := by simpa [h04] using hsq 0
      have e2 : q1 = q2⁻¹ := by simpa [h15] using hsq 1
      have e3 : q2 = q0⁻¹ := by simpa [h23] using hsq 2
      have h02 : q0 = q2 := by rw [e1, e2, inv_inv]
      have ⟨h0sq, h2sq⟩ := hqsq q0 q2 hq0 h02 (by rw [e3, inv_inv])
      exact ⟨h0sq, by rw [e2, inv_pow, h2sq, inv_one], h2sq⟩
  · have h50 : σ 5 = 0 := by rw [← h05, hσinv]
    have h1_cases : σ 1 = 2 ∨ σ 1 = 3 := by
      rcases hfin6 (σ 1) with h | h | h | h | h | h
      · exact absurd (hσ_inj (h.trans h50.symm)) (by decide)
      · exact absurd h (hσne 1)
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h (hconj 1)
      · exact absurd (hσ_inj (h.trans h05.symm)) (by decide)
    rcases h1_cases with h12 | h13
    · have h21 : σ 2 = 1 := by rw [← h12, hσinv]
      have h34 : σ 3 = 4 := by
        rcases hfin6 (σ 3) with h | h | h | h | h | h
        · exact absurd h (hconj 3)
        · exact absurd (hσ_inj (h.trans h21.symm)) (by decide)
        · exact absurd (hσ_inj (h.trans h12.symm)) (by decide)
        · exact absurd h (hσne 3)
        · exact h
        · exact absurd (hσ_inj (h.trans h05.symm)) (by decide)
      have e1 : q0 = q2⁻¹ := by simpa [h05] using hsq 0
      have e2 : q1 = q2 := by simpa [h12] using hsq 1
      have e3 : q0⁻¹ = q1⁻¹ := by simpa [h34] using hsq 3
      have ⟨h0sq, h2sq⟩ := hqsq q0 q2 hq0 ((inv_injective e3).trans e2) e1
      exact ⟨h0sq, (inv_injective e3) ▸ h0sq, h2sq⟩
    · have h31 : σ 3 = 1 := by rw [← h13, hσinv]
      have h24 : σ 2 = 4 := by
        rcases hfin6 (σ 2) with h | h | h | h | h | h
        · exact absurd (hσ_inj (h.trans h50.symm)) (by decide)
        · exact absurd (hσ_inj (h.trans h31.symm)) (by decide)
        · exact absurd h (hσne 2)
        · exact absurd (hσ_inj (h.trans h13.symm)) (by decide)
        · exact h
        · exact absurd h (hconj 2)
      have e1 : q0 = q2⁻¹ := by simpa [h05] using hsq 0
      have e2 : q1 = q0⁻¹ := by simpa [h13] using hsq 1
      have e3 : q2 = q1⁻¹ := by simpa [h24] using hsq 2
      have h01 : q0 = q1 := by rw [e1, e3, inv_inv]
      have ⟨h0sq, h1sq⟩ := hqsq q0 q1 hq0 h01 (by rw [e2, inv_inv])
      exact ⟨h0sq, h1sq, by rw [e3, inv_pow, h1sq, inv_one]⟩

private lemma sin_sum_classification {n : ℕ} (hn : 0 < n) (f : Fin 3 → Fin n)
    (hsin : let θ := fun i : Fin 3 => ang n (f i).val;
      Real.sin (θ 0 + θ 1 - θ 2) + Real.sin (θ 1 + θ 2 - θ 0) + Real.sin (θ 2 + θ 0 - θ 1) = 0) :
    InD n f ∨
    (let θ := fun i : Fin 3 => ang n (f i).val;
      Real.sin (θ 0 + θ 1 - θ 2) = 0 ∨
      Real.sin (θ 1 + θ 2 - θ 0) = 0 ∨
      Real.sin (θ 2 + θ 0 - θ 1) = 0 ∨
      eI (θ 0 + θ 1 - θ 2) + eI (θ 1 + θ 2 - θ 0) + eI (θ 2 + θ 0 - θ 1) = 0 ∨
      eI (θ 0 + θ 1 - θ 2) + eI (θ 1 + θ 2 - θ 0) - (eI (θ 2 + θ 0 - θ 1))⁻¹ = 0 ∨
      eI (θ 1 + θ 2 - θ 0) + eI (θ 2 + θ 0 - θ 1) - (eI (θ 0 + θ 1 - θ 2))⁻¹ = 0 ∨
      eI (θ 2 + θ 0 - θ 1) + eI (θ 0 + θ 1 - θ 2) - (eI (θ 1 + θ 2 - θ 0))⁻¹ = 0) := by
  dsimp only at hsin ⊢
  set θ : Fin 3 → ℝ := fun i => ang n (f i).val
  set A : ℝ := θ 0 + θ 1 - θ 2
  set B : ℝ := θ 1 + θ 2 - θ 0
  set C : ℝ := θ 2 + θ 0 - θ 1
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζpow : ∀ m : ℕ, ζ ^ m = eI (ang n m) := fun m => by
    dsimp [ζ, eI, ang]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have h0lt := (f 0).isLt
  have h1lt := (f 1).isLt
  have h2lt := (f 2).isLt
  let e : Fin 6 → ℕ := ![
    (f 0).val + (f 1).val + n - (f 2).val,
    (f 1).val + (f 2).val + n - (f 0).val,
    (f 2).val + (f 0).val + n - (f 1).val,
    2 * n + (f 2).val - (f 0).val - (f 1).val,
    2 * n + (f 0).val - (f 1).val - (f 2).val,
    2 * n + (f 1).val - (f 2).val - (f 0).val]
  let c : Fin 6 → ℚ := ![1, 1, 1, -1, -1, -1]
  let u : Fin 6 → ℂ := fun k => ζ ^ (e k)
  let v : Fin 6 → ℂ := fun k => (c k : ℂ) * u k
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hu0 : u 0 = eI A := by
    dsimp [u, e]; rw [hζpow]
    have h1 : ang n ((f 0).val + (f 1).val + n - (f 2).val) = A + (1 : ℤ) * (2 * Real.pi) := by
      dsimp [A, θ, ang]
      rw [Nat.cast_sub (by omega)]; push_cast; field_simp [hn']; ring
    rw [h1, eI_add_int_mul_two_pi]
  have hu1 : u 1 = eI B := by
    dsimp [u, e]; rw [hζpow]
    have h1 : ang n ((f 1).val + (f 2).val + n - (f 0).val) = B + (1 : ℤ) * (2 * Real.pi) := by
      dsimp [B, θ, ang]
      rw [Nat.cast_sub (by omega)]; push_cast; field_simp [hn']; ring
    rw [h1, eI_add_int_mul_two_pi]
  have hu2 : u 2 = eI C := by
    dsimp [u, e]; rw [hζpow]
    have h1 : ang n ((f 2).val + (f 0).val + n - (f 1).val) = C + (1 : ℤ) * (2 * Real.pi) := by
      dsimp [C, θ, ang]
      rw [Nat.cast_sub (by omega)]; push_cast; field_simp [hn']; ring
    rw [h1, eI_add_int_mul_two_pi]
  have hu3 : u 3 = (eI A)⁻¹ := by
    dsimp [u, e]; rw [hζpow, ← eI_neg]
    have h1 : ang n (2 * n + (f 2).val - (f 0).val - (f 1).val) = -A + (2 : ℤ) * (2 * Real.pi) := by
      dsimp [A, θ, ang]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; field_simp [hn']; ring
    rw [h1, eI_add_int_mul_two_pi]
  have hu4 : u 4 = (eI B)⁻¹ := by
    dsimp [u, e]; rw [hζpow, ← eI_neg]
    have h1 : ang n (2 * n + (f 0).val - (f 1).val - (f 2).val) = -B + (2 : ℤ) * (2 * Real.pi) := by
      dsimp [B, θ, ang]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; field_simp [hn']; ring
    rw [h1, eI_add_int_mul_two_pi]
  have hu5 : u 5 = (eI C)⁻¹ := by
    dsimp [u, e]; rw [hζpow, ← eI_neg]
    have h1 : ang n (2 * n + (f 1).val - (f 2).val - (f 0).val) = -C + (2 : ℤ) * (2 * Real.pi) := by
      dsimp [C, θ, ang]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; field_simp [hn']; ring
    rw [h1, eI_add_int_mul_two_pi]
  have hune : ∀ k : Fin 6, u k ≠ 0 := fun k => pow_ne_zero _ (Complex.exp_ne_zero _)
  have hvne : ∀ k : Fin 6, v k ≠ 0 := fun k => by
    dsimp [v]
    refine mul_ne_zero ?_ (hune k)
    fin_cases k <;> norm_num [c]
  have hvsum : ∑ k : Fin 6, v k = 0 := by
    rw [Fin.sum_univ_six]
    dsimp [v, c]
    simp only [Rat.cast_one, one_mul, Rat.cast_neg, neg_mul, hu0, hu1, hu2, hu3, hu4, hu5]
    have h1 : eI A + eI B + eI C + -(eI A)⁻¹ + -(eI B)⁻¹ + -(eI C)⁻¹ =
        (eI A - (eI A)⁻¹) + (eI B - (eI B)⁻¹) + (eI C - (eI C)⁻¹) := by ring
    rw [h1, eI_sub_inv, eI_sub_inv, eI_sub_inv]
    have h2 : ((Real.sin A + Real.sin B + Real.sin C : ℝ) : ℂ) = 0 := by exact_mod_cast hsin
    push_cast at h2 ⊢
    linear_combination 2 * Complex.I * h2
  obtain ⟨P, hPne, hPsum, hPmin, hPdisj, hPu⟩ :=
    exists_minimal_vanishing_partition_aux v 6 Finset.univ (by simp) hvsum
  let conj : Fin 6 → Fin 6 := ![3, 4, 5, 0, 1, 2]
  have hconj_inv : ∀ k : Fin 6, u (conj k) = (u k)⁻¹ := fun k => by
    fin_cases k <;> simp [conj, hu0, hu1, hu2, hu3, hu4, hu5]
  have hB30 : ∀ K ∈ P, ∀ a ∈ K, ∀ b ∈ K, (u a) ^ 30 = (u b) ^ 30 := by
    intro K hK a ha b hb
    let S_K : Finset ℕ := K.image Fin.val
    let cn : ℕ → ℚ := fun m => if hm : m < 6 then c ⟨m, hm⟩ else 1
    let en : ℕ → ℕ := fun m => if hm : m < 6 then e ⟨m, hm⟩ else 0
    have hinj : Set.InjOn Fin.val (K : Set (Fin 6)) := fun x _ y _ h => Fin.ext h
    have hcardK : S_K.card ≤ 6 := by
      calc S_K.card = K.card := Finset.card_image_of_injOn hinj
        _ ≤ Fintype.card (Fin 6) := Finset.card_le_univ K
        _ = 6 := by simp
    have hres := mann_minimal_order_dvd_30 n hn S_K cn en hcardK
      (by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨k, _, rfl⟩
        dsimp [cn]; rw [if_pos k.isLt]; fin_cases k <;> norm_num [c])
      (by
        dsimp [S_K]
        rw [Finset.sum_image hinj]
        convert hPsum K hK using 2 with k
        dsimp [cn, en, v, u]; rw [if_pos k.isLt, if_pos k.isLt])
      (by
        intro T hTS hTne hTneq hT0
        let T' : Finset (Fin 6) := K.filter (fun k => k.val ∈ T)
        have hT'sub : T' ⊆ K := Finset.filter_subset _ K
        have hT'im : T'.image Fin.val = T := by
          ext m; simp only [Finset.mem_image, T', Finset.mem_filter]
          constructor
          · rintro ⟨k, ⟨_, hkT⟩, rfl⟩; exact hkT
          · intro hm
            rcases Finset.mem_image.mp (hTS hm) with ⟨k, hkK, rfl⟩
            exact ⟨k, ⟨hkK, hm⟩, rfl⟩
        have hT'ne : T'.Nonempty := by
          obtain ⟨m, hm⟩ := hTne
          rw [← hT'im] at hm
          rcases Finset.mem_image.mp hm with ⟨k, hk, _⟩
          exact ⟨k, hk⟩
        have hT'neq : T' ≠ K := fun hEq => hTneq (by rw [← hT'im, hEq])
        apply hPmin K hK T' hT'sub hT'ne hT'neq
        rw [← hT0, ← hT'im, Finset.sum_image (hinj.mono hT'sub)]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [cn, en, v, u]; rw [if_pos k.isLt, if_pos k.isLt])
      a.val (Finset.mem_image_of_mem Fin.val ha) b.val (Finset.mem_image_of_mem Fin.val hb)
    dsimp [en, u] at hres ⊢
    rw [if_pos a.isLt, if_pos b.isLt] at hres
    exact hres
  have hpair60 : ∀ K ∈ P, ∀ k ∈ K, conj k ∈ K → ∀ a ∈ K, (u a) ^ 60 = 1 := by
    intro K hK k hk hck a ha
    have h1 : (u k) ^ 30 = ((u k) ^ 30)⁻¹ := by
      have := hB30 K hK k hk (conj k) hck
      rw [hconj_inv, inv_pow] at this; exact this
    have hk60 : (u k) ^ 60 = 1 := by
      have hne30 : (u k) ^ 30 ≠ 0 := pow_ne_zero 30 (hune k)
      calc (u k) ^ 60 = (u k) ^ 30 * (u k) ^ 30 := by ring
        _ = (u k) ^ 30 * ((u k) ^ 30)⁻¹ := by conv_rhs => rw [← h1]
        _ = 1 := mul_inv_cancel₀ hne30
    have ha30 := hB30 K hK a ha k hk
    calc (u a) ^ 60 = ((u a) ^ 30) ^ 2 := by ring
      _ = ((u k) ^ 30) ^ 2 := by rw [ha30]
      _ = (u k) ^ 60 := by ring
      _ = 1 := hk60
  have hall60_D : (∀ k : Fin 6, (u k) ^ 60 = 1) → InD n f := by
    intro hall i
    rw [← eI_nat_mul_ang_eq_one_iff hn 120 (f i).val]
    have hpow60 : ∀ x : ℝ, (eI x) ^ 60 = eI (60 * x) := fun x => by
      dsimp [eI]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    fin_cases i
    · have h0 : eI (((120 : ℕ) : ℝ) * ang n (f 0).val) = (u 0) ^ 60 * (u 2) ^ 60 := by
        rw [hu0, hu2, hpow60, hpow60, ← eI_add]
        congr 1; dsimp [A, C, θ]; ring
      simpa [h0, hall 0, hall 2] using h0.trans (by rw [hall 0, hall 2, mul_one])
    · have h1 : eI (((120 : ℕ) : ℝ) * ang n (f 1).val) = (u 0) ^ 60 * (u 1) ^ 60 := by
        rw [hu0, hu1, hpow60, hpow60, ← eI_add]
        congr 1; dsimp [A, B, θ]; ring
      simpa [h1, hall 0, hall 1] using h1.trans (by rw [hall 0, hall 1, mul_one])
    · have h2 : eI (((120 : ℕ) : ℝ) * ang n (f 2).val) = (u 1) ^ 60 * (u 2) ^ 60 := by
        rw [hu1, hu2, hpow60, hpow60, ← eI_add]
        congr 1; dsimp [B, C, θ]; ring
      simpa [h2, hall 1, hall 2] using h2.trans (by rw [hall 1, hall 2, mul_one])
  have hcard_ge2 : ∀ K ∈ P, 2 ≤ K.card := by
    intro K hK
    by_contra! hlt
    have h1 : K.card = 1 := by have := (hPne K hK).card_pos; omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    have := hPsum {a} hK
    simp only [Finset.sum_singleton] at this
    exact hvne a this
  have hcover : ∀ x : Fin 6, ∃ K ∈ P, x ∈ K := fun x => by
    have : x ∈ P.biUnion id := hPu.symm ▸ Finset.mem_univ x
    rcases Finset.mem_biUnion.mp this with ⟨K, hK, hx⟩
    exact ⟨K, hK, hx⟩
  have hpair_le1 : ∀ (X : Finset (Fin 6)) (a b : Fin 6), (a ∈ X → b ∉ X) →
      (if a ∈ X then 1 else 0) + (if b ∈ X then 1 else 0) ≤ 1 := fun X a b h => by
    by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> simp_all
  have hpair_of_card_ge4 : ∀ K : Finset (Fin 6), 4 ≤ K.card → ∃ k ∈ K, conj k ∈ K := by
    intro K hK
    by_contra hall
    push Not at hall
    have hle : K.card ≤ 3 := by
      have hsum3 : K.card =
          (if (0 : Fin 6) ∈ K then 1 else 0) + (if (3 : Fin 6) ∈ K then 1 else 0) +
          (if (1 : Fin 6) ∈ K then 1 else 0) + (if (4 : Fin 6) ∈ K then 1 else 0) +
          (if (2 : Fin 6) ∈ K then 1 else 0) + (if (5 : Fin 6) ∈ K then 1 else 0) := by
        have : K.card = ∑ x : Fin 6, if x ∈ K then 1 else 0 := by
          rw [← Finset.card_filter]; congr 1; ext x; simp
        rw [this, Fin.sum_univ_six]; omega
      have p0 := hpair_le1 K 0 3 (hall 0)
      have p1 := hpair_le1 K 1 4 (hall 1)
      have p2 := hpair_le1 K 2 5 (hall 2)
      omega
    omega
  by_cases hge4 : ∃ K ∈ P, 4 ≤ K.card
  · left
    apply hall60_D
    obtain ⟨K, hK, hK4⟩ := hge4
    obtain ⟨k0, hk0, hck0⟩ := hpair_of_card_ge4 K hK4
    have hK60 : ∀ a ∈ K, (u a) ^ 60 = 1 := hpair60 K hK k0 hk0 hck0
    intro x
    by_cases hxK : x ∈ K
    · exact hK60 x hxK
    · by_cases hcxK : conj x ∈ K
      · have := hK60 (conj x) hcxK
        rw [hconj_inv, inv_pow, inv_eq_one] at this; exact this
      · obtain ⟨K', hK', hxK'⟩ := hcover x
        have hKK' : K' ≠ K := fun hEq => hxK (hEq ▸ hxK')
        have hdisj : Disjoint K' K := hPdisj K' hK' K hK hKK'
        have hsub : K' ⊆ ({x, conj x} : Finset (Fin 6)) := by
          have hcomp : K.card + ({x, conj x} : Finset (Fin 6)).card ≤ 6 := by
            have hd : Disjoint K {x, conj x} := by
              rw [Finset.disjoint_right]; intro y hy
              rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact hxK
              · rw [Finset.mem_singleton.mp hy']; exact hcxK
            have := Finset.card_le_univ (K ∪ {x, conj x})
            rw [Finset.card_union_of_disjoint hd] at this
            simpa using this
          have hxcx : x ≠ conj x := by fin_cases x <;> decide
          have hpair2 : ({x, conj x} : Finset (Fin 6)).card = 2 := Finset.card_pair hxcx
          have hKeq : K.card = 4 := by omega
          have huniv : K ∪ {x, conj x} = Finset.univ := by
            apply Finset.eq_univ_of_card
            have hd : Disjoint K {x, conj x} := by
              rw [Finset.disjoint_right]; intro y hy
              rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact hxK
              · rw [Finset.mem_singleton.mp hy']; exact hcxK
            rw [Finset.card_union_of_disjoint hd, hKeq, hpair2]; rfl
          intro y hy
          have hyu : y ∈ K ∪ {x, conj x} := huniv.symm ▸ Finset.mem_univ y
          rcases Finset.mem_union.mp hyu with hyK | hyP
          · exact absurd hyK (Finset.disjoint_left.mp hdisj hy)
          · exact hyP
        have hK'eq : K' = {x, conj x} := by
          apply Finset.eq_of_subset_of_card_le hsub
          have hxcx : x ≠ conj x := by fin_cases x <;> decide
          rw [Finset.card_pair hxcx]; exact hcard_ge2 K' hK'
        exact hpair60 K' hK' x hxK' (hK'eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) x hxK'
  · push Not at hge4
    by_cases h3 : ∃ K ∈ P, K.card = 3
    · obtain ⟨K, hK, hK3⟩ := h3
      have hKcomp_mem : Kᶜ ∈ P := by
        have hKc_ne : Kᶜ.Nonempty := by
          rw [← Finset.card_pos, Finset.card_compl, hK3]; decide
        obtain ⟨y, hy⟩ := hKc_ne
        obtain ⟨K', hK', hyK'⟩ := hcover y
        have hKK' : K' ≠ K := fun hEq => (Finset.mem_compl.mp hy) (hEq ▸ hyK')
        have hsub : K' ⊆ Kᶜ := fun z hz => Finset.mem_compl.mpr (Finset.disjoint_left.mp (hPdisj K' hK' K hK hKK') hz)
        by_cases hEq : K' = Kᶜ
        · exact hEq ▸ hK'
        · exfalso
          have hlt : K'.card < Kᶜ.card := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hEq⟩)
          have hKc3 : Kᶜ.card = 3 := by rw [Finset.card_compl, hK3]; decide
          have hK'2 : K'.card = 2 := by have := hcard_ge2 K' hK'; omega
          have hrem : (Kᶜ \ K').card = 1 := by
            have := Finset.card_sdiff_add_card_eq_card hsub; omega
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrem
          have hwmem : w ∈ Kᶜ \ K' := hw ▸ Finset.mem_singleton_self w
          obtain ⟨K'', hK'', hwK''⟩ := hcover w
          have hK''K : K'' ≠ K := fun h => (Finset.mem_compl.mp (Finset.mem_sdiff.mp hwmem).1) (h ▸ hwK'')
          have hK''K' : K'' ≠ K' := fun h => (Finset.mem_sdiff.mp hwmem).2 (h ▸ hwK'')
          have hsub'' : K'' ⊆ {w} := by
            intro z hz
            rw [← hw, Finset.mem_sdiff]
            exact ⟨Finset.mem_compl.mpr (Finset.disjoint_left.mp (hPdisj K'' hK'' K hK hK''K) hz),
              Finset.disjoint_left.mp (hPdisj K'' hK'' K' hK' hK''K') hz⟩
          have hle1 : K''.card ≤ 1 := by simpa using Finset.card_le_card hsub''
          have := hcard_ge2 K'' hK''; omega
      by_cases hKpair : ∃ k ∈ K, conj k ∈ K
      · left
        apply hall60_D
        obtain ⟨k0, hk0, hck0⟩ := hKpair
        have hK60 : ∀ a ∈ K, (u a) ^ 60 = 1 := hpair60 K hK k0 hk0 hck0
        have hKcpair : ∃ m ∈ Kᶜ, conj m ∈ Kᶜ := by
          by_contra hall
          push Not at hall
          -- Every pair {j, j+3} has at most 1 element in Kᶜ, wait: K contains k0 and conj k0, so {k0, conj k0} ∩ Kᶜ = ∅!
          -- Hence Kᶜ has at most 2 elements (one from each of the other 2 pairs), contradicting Kᶜ.card = 3!
          have hKc3 : Kᶜ.card = 3 := by rw [Finset.card_compl, hK3]; decide
          have hsum3 : Kᶜ.card =
              (if (0 : Fin 6) ∈ Kᶜ then 1 else 0) + (if (3 : Fin 6) ∈ Kᶜ then 1 else 0) +
              (if (1 : Fin 6) ∈ Kᶜ then 1 else 0) + (if (4 : Fin 6) ∈ Kᶜ then 1 else 0) +
              (if (2 : Fin 6) ∈ Kᶜ then 1 else 0) + (if (5 : Fin 6) ∈ Kᶜ then 1 else 0) := by
            have : Kᶜ.card = ∑ x : Fin 6, if x ∈ Kᶜ then 1 else 0 := by
              rw [← Finset.card_filter]; congr 1; ext x; simp
            rw [this, Fin.sum_univ_six]; omega
          have p0 := hpair_le1 Kᶜ 0 3 (hall 0)
          have p1 := hpair_le1 Kᶜ 1 4 (hall 1)
          have p2 := hpair_le1 Kᶜ 2 5 (hall 2)
          have hk0' : k0 ∉ Kᶜ := fun h => (Finset.mem_compl.mp h) hk0
          have hck0' : conj k0 ∉ Kᶜ := fun h => (Finset.mem_compl.mp h) hck0
          fin_cases k0 <;> dsimp [conj] at hk0' hck0' <;>
            simp only [hk0', hck0', ↓reduceIte] at hsum3 <;> omega
        obtain ⟨m0, hm0, hcm0⟩ := hKcpair
        have hKc60 : ∀ a ∈ Kᶜ, (u a) ^ 60 = 1 := hpair60 Kᶜ hKcomp_mem m0 hm0 hcm0
        intro x
        by_cases hx : x ∈ K
        · exact hK60 x hx
        · exact hKc60 x (Finset.mem_compl.mpr hx)
      · right
        push Not at hKpair
        have hsumK : ∑ i ∈ K, v i = 0 := hPsum K hK
        have hsumKc : ∑ i ∈ Kᶜ, v i = 0 := hPsum Kᶜ hKcomp_mem
        have hKchar : (∀ j : Fin 6, j ∈ K ∨ conj j ∈ K) := by
          have hsum3 : K.card =
              (if (0 : Fin 6) ∈ K then 1 else 0) + (if (3 : Fin 6) ∈ K then 1 else 0) +
              (if (1 : Fin 6) ∈ K then 1 else 0) + (if (4 : Fin 6) ∈ K then 1 else 0) +
              (if (2 : Fin 6) ∈ K then 1 else 0) + (if (5 : Fin 6) ∈ K then 1 else 0) := by
            have : K.card = ∑ x : Fin 6, if x ∈ K then 1 else 0 := by
              rw [← Finset.card_filter]; congr 1; ext x; simp
            rw [this, Fin.sum_univ_six]; omega
          have p0 := hpair_le1 K 0 3 (hKpair 0)
          have p1 := hpair_le1 K 1 4 (hKpair 1)
          have p2 := hpair_le1 K 2 5 (hKpair 2)
          intro j
          fin_cases j <;> dsimp [conj] <;> by_contra h <;> push Not at h <;>
            simp [h.1, h.2] at hsum3 <;> omega
        have h_eq : ∀ (a b d : Fin 6), a ≠ b → a ≠ d → b ≠ d →
            a ∈ K → b ∈ K → d ∈ K → v a + v b + v d = 0 := by
          intro a b d hab had hbd ha hb hd
          have hsub : ({a, b, d} : Finset (Fin 6)) ⊆ K := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hcard3 : ({a, b, d} : Finset (Fin 6)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hbd]
            simp [hab, had]
          have hKeq : K = {a, b, d} := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          rw [hKeq, Finset.sum_insert, Finset.sum_pair hbd] at hsumK
          · linear_combination hsumK
          · simp [hab, had]
        have h_eqc : ∀ (a b d : Fin 6), a ≠ b → a ≠ d → b ≠ d →
            a ∉ K → b ∉ K → d ∉ K → v a + v b + v d = 0 := by
          intro a b d hab had hbd ha hb hd
          have hsub : ({a, b, d} : Finset (Fin 6)) ⊆ Kᶜ := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> exact Finset.mem_compl.mpr ‹_›
          have hcard3 : ({a, b, d} : Finset (Fin 6)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hbd]
            simp [hab, had]
          have hKc3 : Kᶜ.card = 3 := by rw [Finset.card_compl, hK3]; decide
          have hKeq : Kᶜ = {a, b, d} := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          rw [hKeq, Finset.sum_insert, Finset.sum_pair hbd] at hsumKc
          · linear_combination hsumKc
          · simp [hab, had]
        rcases hKchar 0 with h0 | h3' <;> rcases hKchar 1 with h1 | h4' <;> rcases hKchar 2 with h2 | h5'
        · right; right; right; left
          have h := h_eq 0 1 2 (by decide) (by decide) (by decide) h0 h1 h2
          dsimp [v, c] at h; simp only [Rat.cast_one, one_mul, hu0, hu1, hu2] at h; exact h
        · right; right; right; right; left
          have h := h_eq 0 1 5 (by decide) (by decide) (by decide) h0 h1 h5'
          dsimp [v, c] at h; simp only [Rat.cast_one, one_mul, Rat.cast_neg, neg_mul, hu0, hu1, hu5] at h
          linear_combination h
        · right; right; right; right; right; right
          have h := h_eq 2 0 4 (by decide) (by decide) (by decide) h2 h0 h4'
          dsimp [v, c] at h; simp only [Rat.cast_one, one_mul, Rat.cast_neg, neg_mul, hu2, hu0, hu4] at h
          linear_combination h
        · right; right; right; right; right; left
          have h := h_eqc 1 2 3 (by decide) (by decide) (by decide)
            (fun h => hKpair 1 h h4') (fun h => hKpair 2 h h5') (fun h => hKpair 0 h0 h)
          dsimp [v, c] at h; simp only [Rat.cast_one, one_mul, Rat.cast_neg, neg_mul, hu1, hu2, hu3] at h
          linear_combination h
        · right; right; right; right; right; left
          have h := h_eq 1 2 3 (by decide) (by decide) (by decide) h1 h2 h3'
          dsimp [v, c] at h; simp only [Rat.cast_one, one_mul, Rat.cast_neg, neg_mul, hu1, hu2, hu3] at h
          linear_combination h
        · right; right; right; right; right; right
          have h := h_eqc 2 0 4 (by decide) (by decide) (by decide)
            (fun h => hKpair 2 h h5') (fun h => hKpair 0 h h3') (fun h => hKpair 1 h1 h)
          dsimp [v, c] at h; simp only [Rat.cast_one, one_mul, Rat.cast_neg, neg_mul, hu2, hu0, hu4] at h
          linear_combination h
        · right; right; right; right; left
          have h := h_eqc 0 1 5 (by decide) (by decide) (by decide)
            (fun h => hKpair 0 h h3') (fun h => hKpair 1 h h4') (fun h => hKpair 2 h2 h)
          dsimp [v, c] at h; simp only [Rat.cast_one, one_mul, Rat.cast_neg, neg_mul, hu0, hu1, hu5] at h
          linear_combination h
        · right; right; right; left
          have h := h_eqc 0 1 2 (by decide) (by decide) (by decide)
            (fun h => hKpair 0 h h3') (fun h => hKpair 1 h h4') (fun h => hKpair 2 h h5')
          dsimp [v, c] at h; simp only [Rat.cast_one, one_mul, hu0, hu1, hu2] at h; exact h
    · -- Case C: every block has cardinality 2
      push Not at h3
      have hcard2 : ∀ K ∈ P, K.card = 2 := fun K hK => by
        have h1 := hcard_ge2 K hK
        have h2 := hge4 K hK
        have h3' := h3 K hK
        omega
      have hex_mate : ∀ x : Fin 6, ∃ y : Fin 6, y ≠ x ∧ ({x, y} : Finset (Fin 6)) ∈ P := by
        intro x
        obtain ⟨K, hK, hxK⟩ := hcover x
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hcard2 K hK)
        rcases Finset.mem_insert.mp hxK with rfl | hx'
        · exact ⟨b, hab.symm, hK⟩
        · rw [Finset.mem_singleton.mp hx']
          exact ⟨a, hab, by rwa [Finset.pair_comm]⟩
      choose σ hσne hσmem using hex_mate
      have hσinv : ∀ x : Fin 6, σ (σ x) = x := by
        intro x
        have h1 : ({x, σ x} : Finset (Fin 6)) ∈ P := hσmem x
        have h2 : ({σ x, σ (σ x)} : Finset (Fin 6)) ∈ P := hσmem (σ x)
        have hEq : ({x, σ x} : Finset (Fin 6)) = {σ x, σ (σ x)} := by
          by_contra hne
          exact Finset.disjoint_left.mp (hPdisj _ h1 _ h2 hne)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            (Finset.mem_insert_self _ _)
        have hmem : σ (σ x) ∈ ({x, σ x} : Finset (Fin 6)) :=
          hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rcases Finset.mem_insert.mp hmem with h | h
        · exact h
        · exact absurd (Finset.mem_singleton.mp h) (hσne (σ x))
      have hσsum : ∀ x : Fin 6, v x + v (σ x) = 0 := fun x => by
        have h := hPsum {x, σ x} (hσmem x)
        rwa [Finset.sum_pair (hσne x).symm] at h
      by_cases hconj_ex : ∃ x : Fin 6, σ x = conj x
      · right
        obtain ⟨x, hx⟩ := hconj_ex
        have h0 := hσsum x
        rw [hx] at h0
        have hsin0 : ∀ y : ℝ, eI y - (eI y)⁻¹ = 0 → Real.sin y = 0 := fun y hy => by
          rw [eI_sub_inv] at hy
          have h1 : ((2 * Real.sin y : ℝ) : ℂ) = 0 :=
            (mul_eq_zero.mp hy).resolve_right Complex.I_ne_zero
          have h2 : 2 * Real.sin y = 0 := Complex.ofReal_eq_zero.mp h1
          linarith
        fin_cases x <;> dsimp [conj, v, c] at h0 <;>
          simp only [Rat.cast_one, one_mul, Rat.cast_neg, neg_mul, hu0, hu1, hu2, hu3, hu4, hu5] at h0
        · left; exact hsin0 A (by linear_combination h0)
        · right; left; exact hsin0 B (by linear_combination h0)
        · right; right; left; exact hsin0 C (by linear_combination h0)
        · left; exact hsin0 A (by linear_combination h0)
        · right; left; exact hsin0 B (by linear_combination h0)
        · right; right; left; exact hsin0 C (by linear_combination h0)
      · left
        push Not at hconj_ex
        have hsq : ∀ x : Fin 6, (u x) ^ 2 = (u (σ x)) ^ 2 := fun x => by
          have h0 := hσsum x
          dsimp [v] at h0
          have hc2 : ∀ k : Fin 6, ((c k : ℂ)) ^ 2 = 1 := fun k => by fin_cases k <;> norm_num [c]
          have h1 : ((c x : ℂ) * u x) ^ 2 = (-(c (σ x) : ℂ) * u (σ x)) ^ 2 := by
            congr 1; linear_combination h0
          rw [mul_pow, mul_pow, hc2 x, one_mul, neg_sq, hc2 (σ x), one_mul] at h1
          exact h1
        set q0 : ℂ := (u 0) ^ 2
        set q1 : ℂ := (u 1) ^ 2
        set q2 : ℂ := (u 2) ^ 2
        have hqvec : ∀ x : Fin 6, (![q0, q1, q2, q0⁻¹, q1⁻¹, q2⁻¹] : Fin 6 → ℂ) x = (u x) ^ 2 := by
          intro x; fin_cases x
          · rfl
          · rfl
          · rfl
          · change q0⁻¹ = (u (conj 0)) ^ 2; rw [hconj_inv, inv_pow]
          · change q1⁻¹ = (u (conj 1)) ^ 2; rw [hconj_inv, inv_pow]
          · change q2⁻¹ = (u (conj 2)) ^ 2; rw [hconj_inv, inv_pow]
        have hq4th : q0 ^ 2 = 1 ∧ q1 ^ 2 = 1 ∧ q2 ^ 2 = 1 :=
          pairing_no_conj_fourth_roots σ hσne hσinv hconj_ex q0 q1 q2 (pow_ne_zero 2 (hune 0))
            (fun x => by rw [hqvec x, hqvec (σ x)]; exact hsq x)
        apply hall60_D
        intro k
        have hpow : ∀ z : ℂ, (z ^ 2) ^ 2 = 1 → z ^ 60 = 1 := fun z hz => by
          calc z ^ 60 = ((z ^ 2) ^ 2) ^ 15 := by ring
            _ = 1 ^ 15 := by rw [hz]
            _ = 1 := one_pow 15
        fin_cases k
        · exact hpow (u 0) hq4th.1
        · exact hpow (u 1) hq4th.2.1
        · exact hpow (u 2) hq4th.2.2
        · change (u (conj 0)) ^ 60 = 1; rw [hconj_inv, inv_pow, hpow (u 0) hq4th.1, inv_one]
        · change (u (conj 1)) ^ 60 = 1; rw [hconj_inv, inv_pow, hpow (u 1) hq4th.2.1, inv_one]
        · change (u (conj 2)) ^ 60 = 1; rw [hconj_inv, inv_pow, hpow (u 2) hq4th.2.2, inv_one]

/- Part 3: Geometric classification of all triple crossings outside D(n) -/

private def rotF {n : ℕ} (f : Fin 3 → Fin n) : Fin 3 → Fin n :=
  fun i => f (i - 1)

private lemma isTriple_rotF {n : ℕ} (f : Fin 3 → Fin n) :
    IsTriple n (rotF f) ↔ IsTriple n f := by
  have hrot_inv : ∀ i : Fin 3, (i - 1) + 1 = i := fun i => sub_add_cancel i 1
  have hne : rootPoint 3 1 ≠ 0 := by rw [rootPoint_eq_eI]; exact eI_ne_zero _
  constructor
  · rintro ⟨h7, z, hz⟩
    refine ⟨fun i => by simpa [rotF] using h7 (i + 1), (rootPoint 3 1)⁻¹ * z, fun i => ?_⟩
    rw [← onOpenClippedRay_rot, mul_inv_cancel_left₀ hne]
    simpa [rotF] using hz (i + 1)
  · rintro ⟨h7, z, hz⟩
    refine ⟨fun i => h7 (i - 1), rootPoint 3 1 * z, fun i => ?_⟩
    have hi := hz (i - 1)
    rw [← onOpenClippedRay_rot, hrot_inv] at hi
    exact hi

private lemma inD_rotF {n : ℕ} (f : Fin 3 → Fin n) :
    InD n (rotF f) ↔ InD n f := by
  constructor
  · intro h i; simpa [rotF] using h (i + 1)
  · intro h i; exact h (i - 1)

private lemma line_unique_inter {φ1 φ2 r1 r2 : ℝ} {z z' : ℂ}
    (hsin : Real.sin (φ1 - φ2) ≠ 0)
    (h1 : z.re * Real.sin φ1 - z.im * Real.cos φ1 = r1)
    (h2 : z.re * Real.sin φ2 - z.im * Real.cos φ2 = r2)
    (h1' : z'.re * Real.sin φ1 - z'.im * Real.cos φ1 = r1)
    (h2' : z'.re * Real.sin φ2 - z'.im * Real.cos φ2 = r2) :
    z = z' := by
  have hd1 : (z.re - z'.re) * Real.sin φ1 - (z.im - z'.im) * Real.cos φ1 = 0 := by linarith
  have hd2 : (z.re - z'.re) * Real.sin φ2 - (z.im - z'.im) * Real.cos φ2 = 0 := by linarith
  have hre : (z.re - z'.re) * Real.sin (φ1 - φ2) = 0 := by
    rw [Real.sin_sub]; linear_combination Real.cos φ2 * hd1 - Real.cos φ1 * hd2
  have him : (z.im - z'.im) * Real.sin (φ1 - φ2) = 0 := by
    rw [Real.sin_sub]; linear_combination Real.sin φ2 * hd1 - Real.sin φ1 * hd2
  apply Complex.ext
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hre).resolve_right hsin)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp him).resolve_right hsin)

private lemma sum_three_unit_eq_zero {x y z : ℝ} (h : eI x + eI y + eI z = 0) :
    (eI (y - x) = eI (2 * Real.pi / 3) ∧ eI (z - x) = eI (4 * Real.pi / 3)) ∨
    (eI (y - x) = eI (4 * Real.pi / 3) ∧ eI (z - x) = eI (2 * Real.pi / 3)) := by
  have h0 : 1 + eI (y - x) + eI (z - x) = 0 := by
    have h1 : (eI x + eI y + eI z) / eI x = 0 := by rw [h, zero_div]
    rw [add_div, add_div, div_self (eI_ne_zero x), ← eI_sub, ← eI_sub] at h1
    exact h1
  have hre : 1 + Real.cos (y - x) + Real.cos (z - x) = 0 := by
    simpa [eI_re] using congrArg Complex.re h0
  have him : Real.sin (y - x) + Real.sin (z - x) = 0 := by
    simpa [eI_im] using congrArg Complex.im h0
  have hcy : Real.cos (y - x) = -1 / 2 := by
    have h1 := Real.sin_sq_add_cos_sq (y - x)
    have h2 := Real.sin_sq_add_cos_sq (z - x)
    have h3 : Real.sin (z - x) = -Real.sin (y - x) := by linarith
    have h4 : Real.cos (z - x) = -1 - Real.cos (y - x) := by linarith
    rw [h3, h4] at h2
    linarith
  have hcz : Real.cos (z - x) = -1 / 2 := by linarith
  have hsy2 : Real.sin (y - x) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (y - x)
    rw [hcy] at h1
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    linarith
  have hc23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hs23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hc43 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]; ring
  have hs43 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsy2 with hsy | hsy
  · left; constructor
    · apply Complex.ext <;> simp [eI_re, eI_im, hcy, hsy, hc23, hs23]
    · apply Complex.ext
      · simp [eI_re, hcz, hc43]
      · simp [eI_im, hs43]; linarith
  · right; constructor
    · apply Complex.ext <;> simp [eI_re, eI_im, hcy, hsy, hc43, hs43]
    · apply Complex.ext
      · simp [eI_re, hcz, hc23]
      · simp [eI_im, hs23]; linarith

private lemma cos_lt_zero_ang_iff {n : ℕ} (hn : 0 < n) (j : Fin n) :
    Real.cos (ang n j.val) < 0 ↔ 30 * n < 120 * j.val ∧ 120 * j.val < 90 * n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have hj0 : 0 ≤ ang n j.val := by unfold ang; positivity
  have hj2 : ang n j.val < 2 * Real.pi := by
    unfold ang; rw [div_lt_iff₀ hn']; nlinarith [show (j.val : ℝ) < n from Nat.cast_lt.mpr j.isLt]
  have hlo : Real.pi / 2 < ang n j.val ↔ 30 * n < 120 * j.val := by
    unfold ang; rw [lt_div_iff₀ hn']
    constructor
    · intro h; have : (n : ℝ) < 4 * (j.val : ℝ) := by nlinarith
      have : n < 4 * j.val := by exact_mod_cast this
      omega
    · intro h; have : (n : ℝ) < 4 * (j.val : ℝ) := by exact_mod_cast (by omega : n < 4 * j.val)
      nlinarith
  have hhi : ang n j.val < 3 * Real.pi / 2 ↔ 120 * j.val < 90 * n := by
    unfold ang; rw [div_lt_iff₀ hn']
    constructor
    · intro h; have : 4 * (j.val : ℝ) < 3 * (n : ℝ) := by nlinarith
      have : 4 * j.val < 3 * n := by exact_mod_cast this
      omega
    · intro h; have : 4 * (j.val : ℝ) < 3 * (n : ℝ) := by exact_mod_cast (by omega : 4 * j.val < 3 * n)
      nlinarith
  rw [← hlo, ← hhi]
  constructor
  · intro hneg
    constructor
    · by_contra! hle
      have : 0 ≤ Real.cos (ang n j.val) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩
      linarith
    · by_contra! hge
      have h1 : Real.cos (ang n j.val) = Real.cos (2 * Real.pi - ang n j.val) := by
        rw [Real.cos_two_pi_sub]
      have : 0 ≤ Real.cos (2 * Real.pi - ang n j.val) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      linarith
  · rintro ⟨h1, h2⟩
    exact Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith)

private lemma eI_two_mul_ang_eq_iff {n : ℕ} (hn : 0 < n) {a b : ℕ} (ha : a < n) (hb : b < n) {p q : ℕ}
    (hq : 0 < q) (hpq : p < q) :
    eI (2 * (ang n a - ang n b)) = eI (2 * Real.pi * (p : ℝ) / (q : ℝ)) ↔
      (2 * q : ℤ) * ((a : ℤ) - (b : ℤ)) = (p : ℤ) * (n : ℤ) ∨
      (2 * q : ℤ) * ((a : ℤ) - (b : ℤ)) = ((p : ℤ) + (q : ℤ)) * (n : ℤ) ∨
      (2 * q : ℤ) * ((a : ℤ) - (b : ℤ)) = ((p : ℤ) - (q : ℤ)) * (n : ℤ) ∨
      (2 * q : ℤ) * ((a : ℤ) - (b : ℤ)) = ((p : ℤ) - 2 * (q : ℤ)) * (n : ℤ) := by
  rw [eI_eq_iff]
  unfold ang
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  constructor
  · rintro ⟨k, hk⟩
    have h1 : (2 * ((a : ℝ) - (b : ℝ)) / (n : ℝ) - (p : ℝ) / (q : ℝ)) = (k : ℝ) := by
      apply mul_right_cancel₀ hpi
      calc (2 * ((a : ℝ) - (b : ℝ)) / (n : ℝ) - (p : ℝ) / (q : ℝ)) * (2 * Real.pi)
          = 2 * (2 * Real.pi * (a : ℝ) / (n : ℝ) - 2 * Real.pi * (b : ℝ) / (n : ℝ)) -
              2 * Real.pi * (p : ℝ) / (q : ℝ) := by ring
        _ = (k : ℝ) * (2 * Real.pi) := hk
    have h2 : (2 * (q : ℝ)) * ((a : ℝ) - (b : ℝ)) = ((p : ℝ) + (k : ℝ) * (q : ℝ)) * (n : ℝ) := by
      field_simp [hn', hq'] at h1; linarith
    have h2z : (2 * (q : ℤ)) * ((a : ℤ) - (b : ℤ)) = ((p : ℤ) + k * (q : ℤ)) * (n : ℤ) := by
      exact_mod_cast h2
    have hk_cases : k = 0 ∨ k = 1 ∨ k = -1 ∨ k = -2 := by
      have hlo : -2 * (q : ℤ) * (n : ℤ) < ((p : ℤ) + k * (q : ℤ)) * (n : ℤ) := by nlinarith
      have hhi : ((p : ℤ) + k * (q : ℤ)) * (n : ℤ) < 2 * (q : ℤ) * (n : ℤ) := by nlinarith
      have hlo' : -2 * (q : ℤ) < (p : ℤ) + k * (q : ℤ) := by nlinarith
      have hhi' : (p : ℤ) + k * (q : ℤ) < 2 * (q : ℤ) := by nlinarith
      have hk_lo : -2 ≤ k := by nlinarith
      have hk_hi : k ≤ 1 := by nlinarith
      omega
    rcases hk_cases with rfl | rfl | rfl | rfl
    · left; linarith
    · right; left; linarith
    · right; right; left; linarith
    · right; right; right; linarith
  · intro h
    have hex : ∃ k : ℤ, (2 * (q : ℤ)) * ((a : ℤ) - (b : ℤ)) = ((p : ℤ) + k * (q : ℤ)) * (n : ℤ) := by
      rcases h with h | h | h | h
      · exact ⟨0, by linarith⟩
      · exact ⟨1, by linarith⟩
      · exact ⟨-1, by linarith⟩
      · exact ⟨-2, by linarith⟩
    obtain ⟨k, hk⟩ := hex
    refine ⟨k, ?_⟩
    have hkr : (2 * (q : ℝ)) * ((a : ℝ) - (b : ℝ)) = ((p : ℝ) + (k : ℝ) * (q : ℝ)) * (n : ℝ) := by
      exact_mod_cast hk
    have h1 : 2 * ((a : ℝ) - (b : ℝ)) / (n : ℝ) - (p : ℝ) / (q : ℝ) = (k : ℝ) := by
      field_simp [hn', hq']; linarith
    calc 2 * (2 * Real.pi * (a : ℝ) / (n : ℝ) - 2 * Real.pi * (b : ℝ) / (n : ℝ)) -
          2 * Real.pi * (p : ℝ) / (q : ℝ)
        = (2 * ((a : ℝ) - (b : ℝ)) / (n : ℝ) - (p : ℝ) / (q : ℝ)) * (2 * Real.pi) := by ring
      _ = (k : ℝ) * (2 * Real.pi) := by rw [h1]

private lemma subcase3c_impossible {n : ℕ} (hn : 0 < n) (f : Fin 3 → Fin n)
    (hT : IsTriple n f)
    (heq : let θ := fun i : Fin 3 => ang n (f i).val;
      eI (θ 1 + θ 2 - θ 0) + eI (θ 2 + θ 0 - θ 1) - (eI (θ 0 + θ 1 - θ 2))⁻¹ = 0) :
    False := by
  dsimp only at heq
  set θ : Fin 3 → ℝ := fun i => ang n (f i).val
  have hsum3 : eI (Real.pi - (θ 0 + θ 1 - θ 2)) + eI (θ 1 + θ 2 - θ 0) + eI (θ 2 + θ 0 - θ 1) = 0 := by
    rw [eI_sub, eI_pi]
    linear_combination heq
  rcases sum_three_unit_eq_zero hsum3 with ⟨h1, h0⟩ | ⟨h1, h0⟩
  · -- Possibility 1: 2*θ₁ ≡ 5π/3 (wait: (θ₁+θ₂-θ₀)-(π-(θ₀+θ₁-θ₂)) = 2θ₁-π ≡ 2π/3 ⇒ 2θ₁ ≡ 5π/3) and 2θ₀ ≡ π/3
    -- Wait: B - (π - A) = 2θ₁ - π = 2π/3 ⇒ 2θ₁ ≡ 5π/3; C - (π - A) = 2θ₀ - π = 4π/3 ⇒ 2θ₀ ≡ π/3!
    -- Line L₀ is v₀v₂ (φ₀ ≡ π/6 mod π) and Line L₁ is v₁v₂ (φ₁ ≡ π/2 mod π); unique inter is z = v₂!
    obtain ⟨_, z, hz⟩ := hT
    obtain ⟨t0, _, hz0, _⟩ := hz 0
    obtain ⟨t1, _, hz1, _⟩ := hz 1
    obtain ⟨t2, ht2, hz2, _⟩ := hz 2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hz0 hz1 hz2
    have he0 : eI (2 * θ 0) = eI (Real.pi / 3) := by
      have h' : eI (2 * θ 0 - Real.pi) = eI (4 * Real.pi / 3) := by
        convert h0 using 2; ring
      rw [eI_sub, eI_pi] at h'
      calc eI (2 * θ 0) = -eI (4 * Real.pi / 3) := by linear_combination -h'
        _ = eI (4 * Real.pi / 3 - Real.pi) := by rw [eI_sub, eI_pi]; ring
        _ = eI (Real.pi / 3) := by congr 1; ring
    have he1 : eI (2 * θ 1) = eI (5 * Real.pi / 3) := by
      have h' : eI (2 * θ 1 - Real.pi) = eI (2 * Real.pi / 3) := by
        convert h1 using 2; ring
      rw [eI_sub, eI_pi] at h'
      calc eI (2 * θ 1) = -eI (2 * Real.pi / 3) := by linear_combination -h'
        _ = eI (2 * Real.pi / 3 + Real.pi) := by rw [eI_add, eI_pi]; ring
        _ = eI (5 * Real.pi / 3) := by congr 1; ring
    let φ0 : ℝ := 2 * Real.pi * ((0 : Fin 3).val : ℝ) / 3 + θ 0
    let φ1 : ℝ := 2 * Real.pi * ((1 : Fin 3).val : ℝ) / 3 + θ 1
    have hsin_ne : Real.sin (φ0 - φ1) ≠ 0 := by
      intro h0s
      have hsq : Real.cos (2 * (φ0 - φ1)) = 1 := by
        rw [Real.cos_two_mul, show Real.cos (φ0 - φ1) ^ 2 = 1 - Real.sin (φ0 - φ1) ^ 2 by
          linarith [Real.sin_sq_add_cos_sq (φ0 - φ1)], h0s]; ring
      have he : eI (2 * (φ0 - φ1)) = eI (4 * Real.pi / 3) := by
        have hdiff : 2 * (φ0 - φ1) = 2 * θ 0 - 2 * θ 1 - 4 * Real.pi / 3 := by dsimp [φ0, φ1]; push_cast; ring
        rw [hdiff, eI_sub, eI_sub, he0, he1, ← eI_sub, ← eI_sub]
        have : Real.pi / 3 - 5 * Real.pi / 3 - 4 * Real.pi / 3 = 4 * Real.pi / 3 + (-2 : ℤ) * (2 * Real.pi) := by
          push_cast; ring
        rw [this, eI_add_int_mul_two_pi]
      have hc : Real.cos (2 * (φ0 - φ1)) = -1 / 2 := by
        have := congrArg Complex.re he
        rw [eI_re, eI_re, show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
          Real.cos_pi_div_three] at this
        linarith
      linarith
    have hv2_L0 : ∃ s : ℝ, rootPoint 3 2 = rootPoint 3 0 + (s : ℂ) * (rootPoint 3 0 * rootPoint n (f 0).val) := by
      have hsq : (eI (θ 0 - 7 * Real.pi / 6)) ^ 2 = 1 := by
        rw [sq, ← eI_add, show (θ 0 - 7 * Real.pi / 6) + (θ 0 - 7 * Real.pi / 6) =
          2 * θ 0 - Real.pi / 3 + (-1 : ℤ) * (2 * Real.pi) by push_cast; ring,
          eI_add_int_mul_two_pi, eI_sub, he0, div_self (eI_ne_zero _)]
      rcases sq_eq_one_iff.mp hsq with hpos | hneg
      · refine ⟨Real.sqrt 3, ?_⟩
        have hθ : eI (θ 0) = eI (7 * Real.pi / 6) := by
          rw [eI_sub, div_eq_one_iff_eq (eI_ne_zero _)] at hpos; exact hpos
        rw [rootPoint_n_val, hθ, show rootPoint 3 0 = 1 by rw [rootPoint_eq_eI]; simp [eI_zero], one_mul]
        have := rootPoint3_sub_self_two
        rw [show rootPoint 3 0 = 1 by rw [rootPoint_eq_eI]; simp [eI_zero]] at this
        linear_combination this
      · refine ⟨-Real.sqrt 3, ?_⟩
        have hθ : eI (θ 0) = -eI (7 * Real.pi / 6) := by
          rw [eI_sub, div_eq_iff (eI_ne_zero _)] at hneg; linear_combination hneg
        rw [rootPoint_n_val, hθ, show rootPoint 3 0 = 1 by rw [rootPoint_eq_eI]; simp [eI_zero], one_mul]
        have := rootPoint3_sub_self_two
        rw [show rootPoint 3 0 = 1 by rw [rootPoint_eq_eI]; simp [eI_zero]] at this
        push_cast; linear_combination this
    have hv2_L1 : ∃ s : ℝ, rootPoint 3 2 = rootPoint 3 1 + (s : ℂ) * (rootPoint 3 1 * rootPoint n (f 1).val) := by
      have hsq : (eI (θ 1 - 5 * Real.pi / 6)) ^ 2 = 1 := by
        rw [sq, ← eI_add, show (θ 1 - 5 * Real.pi / 6) + (θ 1 - 5 * Real.pi / 6) =
          2 * θ 1 - 5 * Real.pi / 3 by ring, eI_sub, he1, div_self (eI_ne_zero _)]
      have hv21 : rootPoint 3 2 - rootPoint 3 1 = (Real.sqrt 3 : ℂ) * (rootPoint 3 1 * eI (5 * Real.pi / 6)) := by
        have h := congrArg (fun w => rootPoint 3 1 * w) rootPoint3_sub_self_one
        have hr11 : rootPoint 3 1 * rootPoint 3 1 = rootPoint 3 2 := by simpa using rootPoint3_rot 1
        have hr10 : rootPoint 3 1 * rootPoint 3 0 = rootPoint 3 1 := by simpa using rootPoint3_rot 0
        rw [mul_sub, hr11, hr10] at h
        simpa [mul_left_comm, mul_assoc] using h
      rcases sq_eq_one_iff.mp hsq with hpos | hneg
      · refine ⟨Real.sqrt 3, ?_⟩
        have hθ : eI (θ 1) = eI (5 * Real.pi / 6) := by
          rw [eI_sub, div_eq_one_iff_eq (eI_ne_zero _)] at hpos; exact hpos
        rw [rootPoint_n_val, hθ]; linear_combination hv21
      · refine ⟨-Real.sqrt 3, ?_⟩
        have hθ : eI (θ 1) = -eI (5 * Real.pi / 6) := by
          rw [eI_sub, div_eq_iff (eI_ne_zero _)] at hneg; linear_combination hneg
        rw [rootPoint_n_val, hθ]; push_cast; linear_combination hv21
    obtain ⟨s0, hs0⟩ := hv2_L0
    obtain ⟨s1, hs1⟩ := hv2_L1
    have hzv2 : z = rootPoint 3 2 :=
      line_unique_inter hsin_ne (on_ray_line_eq 0 (f 0) hz0) (on_ray_line_eq 1 (f 1) hz1)
        (on_ray_line_eq 0 (f 0) hs0) (on_ray_line_eq 1 (f 1) hs1)
    rw [hzv2] at hz2
    have h0' : (t2 : ℂ) * (rootPoint 3 2 * rootPoint n (f 2).val) = 0 := by linear_combination -hz2
    have hne : rootPoint 3 2 * rootPoint n (f 2).val ≠ 0 := by
      rw [rootPoint_eq_eI, rootPoint_n_val]; exact mul_ne_zero (eI_ne_zero _) (eI_ne_zero _)
    have ht0 : (t2 : ℂ) = 0 := (mul_eq_zero.mp h0').resolve_right hne
    exact ht2.ne' (Complex.ofReal_eq_zero.mp ht0)
  · -- Possibility 2: 2θ₁ ≡ π/3 and 2θ₀ ≡ 5π/3 (both rays lie on line v₀v₁!)
    obtain ⟨h7, z, hz⟩ := hT
    obtain ⟨t0, ht0, hz0, hclip0⟩ := hz 0
    obtain ⟨t1, ht1, hz1, _⟩ := hz 1
    simp only [Fin.val_zero, Fin.val_one] at hz0 hz1
    have he0 : eI (2 * θ 0) = eI (5 * Real.pi / 3) := by
      have h' : eI (2 * θ 0 - Real.pi) = eI (2 * Real.pi / 3) := by convert h0 using 2; ring
      rw [eI_sub, eI_pi] at h'
      calc eI (2 * θ 0) = -eI (2 * Real.pi / 3) := by linear_combination -h'
        _ = eI (2 * Real.pi / 3 + Real.pi) := by rw [eI_add, eI_pi]; ring
        _ = eI (5 * Real.pi / 3) := by congr 1; ring
    have he1 : eI (2 * θ 1) = eI (Real.pi / 3) := by
      have h' : eI (2 * θ 1 - Real.pi) = eI (4 * Real.pi / 3) := by convert h1 using 2; ring
      rw [eI_sub, eI_pi] at h'
      calc eI (2 * θ 1) = -eI (4 * Real.pi / 3) := by linear_combination -h'
        _ = eI (4 * Real.pi / 3 - Real.pi) := by rw [eI_sub, eI_pi]; ring
        _ = eI (Real.pi / 3) := by congr 1; ring
    have hsq1 : (eI (θ 1 - 7 * Real.pi / 6)) ^ 2 = 1 := by
      rw [sq, ← eI_add, show (θ 1 - 7 * Real.pi / 6) + (θ 1 - 7 * Real.pi / 6) =
        2 * θ 1 - Real.pi / 3 + (-1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        eI_add_int_mul_two_pi, eI_sub, he1, div_self (eI_ne_zero _)]
    have hθ1 : eI (θ 1) = eI (Real.pi / 6) := by
      rcases sq_eq_one_iff.mp hsq1 with h7pi | hpi6
      · exfalso
        have he : eI (ang n (f 1).val) = eI (2 * Real.pi * (7 : ℕ) / (12 : ℕ)) := by
          rw [eI_sub, div_eq_one_iff_eq (eI_ne_zero _)] at h7pi
          convert h7pi using 2; push_cast; ring
        exact h7 1 ((rootPoint_eq_eI_frac hn (f 1) (by norm_num) (by norm_num)).mp he)
      · rw [eI_sub, div_eq_iff (eI_ne_zero _)] at hpi6
        calc eI (θ 1) = -eI (7 * Real.pi / 6) := by linear_combination hpi6
          _ = eI (7 * Real.pi / 6 - Real.pi) := by rw [eI_sub, eI_pi]; ring
          _ = eI (Real.pi / 6) := by congr 1; ring
    have hsq0 : (eI (θ 0 - 5 * Real.pi / 6)) ^ 2 = 1 := by
      rw [sq, ← eI_add, show (θ 0 - 5 * Real.pi / 6) + (θ 0 - 5 * Real.pi / 6) =
        2 * θ 0 - 5 * Real.pi / 3 by ring, eI_sub, he0, div_self (eI_ne_zero _)]
    have hr0 : rootPoint 3 0 = 1 := by rw [rootPoint_eq_eI]; simp [eI_zero]
    have hdir1 : rootPoint 3 1 * rootPoint n (f 1).val = eI (5 * Real.pi / 6) := by
      rw [rootPoint_eq_eI, rootPoint_n_val, hθ1, ← eI_add]
      congr 1; push_cast; ring
    have hz_v0 : z - rootPoint 3 0 = ((Real.sqrt 3 + t1 : ℝ) : ℂ) * eI (5 * Real.pi / 6) := by
      have hsub := rootPoint3_sub_self_one
      rw [hz1, hdir1]; push_cast; linear_combination hsub
    have hrt3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rcases sq_eq_one_iff.mp hsq0 with h5 | h11
    · have hθ0 : eI (θ 0) = eI (5 * Real.pi / 6) := by
        rw [eI_sub, div_eq_one_iff_eq (eI_ne_zero _)] at h5; exact h5
      have hz0' : z - rootPoint 3 0 = (t0 : ℂ) * eI (5 * Real.pi / 6) := by
        rw [hz0, hr0, one_mul, rootPoint_n_val, hθ0]; ring
      have ht_eq : t0 = Real.sqrt 3 + t1 := by
        have h := hz0'.symm.trans hz_v0
        exact ((pos_mul_eI_eq_iff ht0 (by linarith)).mp h).1
      have hhit : rootPoint 3 1 = rootPoint 3 0 + (Real.sqrt 3 : ℂ) * (rootPoint 3 0 * rootPoint n (f 0).val) := by
        rw [hr0, one_mul, rootPoint_n_val, hθ0]
        have := rootPoint3_sub_self_one; rw [hr0] at this; linear_combination this
      have hlt := hclip0 1 (by decide) (Real.sqrt 3) hrt3.le hhit
      linarith
    · have hθ0 : eI (θ 0) = -eI (5 * Real.pi / 6) := by
        rw [eI_sub, div_eq_iff (eI_ne_zero _)] at h11; linear_combination h11
      have hz0' : z - rootPoint 3 0 = ((-t0 : ℝ) : ℂ) * eI (5 * Real.pi / 6) := by
        rw [hz0, hr0, one_mul, rootPoint_n_val, hθ0]; push_cast; ring
      have h := hz0'.symm.trans hz_v0
      have h1' : ((t0 + Real.sqrt 3 + t1 : ℝ) : ℂ) * eI (5 * Real.pi / 6) = 0 := by
        push_cast at h ⊢; linear_combination -h
      have h2' : t0 + Real.sqrt 3 + t1 = 0 :=
        Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h1').resolve_right (eI_ne_zero _))
      linarith

private def IsRadOut0 (n : ℕ) (f : Fin 3 → Fin n) : Prop :=
  (f 0).val = 0 ∧ (f 1).val + (f 2).val = n ∧
    70 * n < 120 * (f 1).val ∧ 120 * (f 1).val < 80 * n ∧ ¬ n ∣ 120 * (f 1).val

private def IsRadIn0 (n : ℕ) (f : Fin 3 → Fin n) : Prop :=
  2 * (f 0).val = n ∧ (f 1).val + (f 2).val = n ∧
    20 * n < 120 * (f 1).val ∧ 120 * (f 1).val < 70 * n ∧ ¬ n ∣ 120 * (f 1).val

private def IsOrthA0 (n : ℕ) (f : Fin 3 → Fin n) : Prop :=
  4 ∣ n ∧ 50 * n < 120 * (f 1).val ∧ 120 * (f 1).val < 100 * n ∧ ¬ n ∣ 120 * (f 1).val ∧
    (f 2).val = (f 1).val - n / 4 ∧ (f 0).val = (2 * (f 1).val - n / 4) % n

private def IsOrthB0 (n : ℕ) (f : Fin 3 → Fin n) : Prop :=
  4 ∣ n ∧ 40 * n < 120 * (f 1).val ∧ 120 * (f 1).val < 50 * n ∧ ¬ n ∣ 120 * (f 1).val ∧
    (f 2).val = (f 1).val + n / 4 ∧ (f 0).val = 2 * (f 1).val - n / 4

private def IsCirc1 (n : ℕ) (f : Fin 3 → Fin n) : Prop :=
  6 ∣ n ∧ 30 * n < 120 * (f 0).val ∧ 120 * (f 0).val < 50 * n ∧ ¬ n ∣ 120 * (f 0).val ∧
    (f 1).val = (f 0).val + n / 3 ∧ (f 2).val = (f 0).val + n / 6

private def IsCirc2 (n : ℕ) (f : Fin 3 → Fin n) : Prop :=
  6 ∣ n ∧ 50 * n < 120 * (f 0).val ∧ 120 * (f 0).val < 70 * n ∧ ¬ n ∣ 120 * (f 0).val ∧
    (f 1).val = (f 0).val - n / 6 ∧ (f 2).val = (f 0).val + n / 6

private def IsCirc3 (n : ℕ) (f : Fin 3 → Fin n) : Prop :=
  6 ∣ n ∧ 70 * n < 120 * (f 0).val ∧ 120 * (f 0).val < 90 * n ∧ ¬ n ∣ 120 * (f 0).val ∧
    (f 1).val = (f 0).val - n / 6 ∧ (f 2).val = (f 0).val - n / 3

private lemma circ_necessary {n : ℕ} (hn : 0 < n) (f : Fin 3 → Fin n)
    (hT : IsTriple n f) (hnd : ¬ InD n f)
    (heq : let θ := fun i : Fin 3 => ang n (f i).val;
      eI (θ 0 + θ 1 - θ 2) + eI (θ 1 + θ 2 - θ 0) + eI (θ 2 + θ 0 - θ 1) = 0) :
    IsCirc1 n f ∨ IsCirc2 n f ∨ IsCirc3 n f := by
  dsimp only at heq
  set θ : Fin 3 → ℝ := fun i => ang n (f i).val
  obtain ⟨_, z, hz⟩ := hT
  obtain ⟨t0, ht0, hz0, _⟩ := hz 0
  obtain ⟨t1, ht1, hz1, _⟩ := hz 1
  obtain ⟨t2, ht2, hz2, _⟩ := hz 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hz0 hz1 hz2
  rcases sum_three_unit_eq_zero heq with ⟨hBA, hCA⟩ | ⟨hBA, hCA⟩
  · -- Branch 1: B - A = 2(θ₂ - θ₀) ≡ 2π/3, C - A = 2(θ₂ - θ₁) ≡ 4π/3 ⇒ 2(θ₁ - θ₀) ≡ 4π/3
    have hd20 : eI (2 * (θ 2 - θ 0)) = eI (2 * Real.pi / 3) := by
      convert hBA using 2; ring
    have hd10 : eI (2 * (θ 1 - θ 0)) = eI (4 * Real.pi / 3) := by
      have h1 : eI (2 * (θ 2 - θ 1)) = eI (4 * Real.pi / 3) := by convert hCA using 2; ring
      have h2 : eI (2 * (θ 1 - θ 0)) = eI (2 * (θ 2 - θ 0)) / eI (2 * (θ 2 - θ 1)) := by
        rw [← eI_sub]; congr 1; ring
      rw [h2, hd20, h1, ← eI_sub]
      have : 2 * Real.pi / 3 - 4 * Real.pi / 3 = 4 * Real.pi / 3 + (-1 : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [this, eI_add_int_mul_two_pi]
    -- Check unique intersection z = -eI (2 * θ 0)
    let z0 : ℂ := -eI (2 * θ 0)
    have hL0 : z0 = rootPoint 3 0 + ((-2 * Real.cos (θ 0) : ℝ) : ℂ) * (rootPoint 3 0 * rootPoint n (f 0).val) := by
      rw [show rootPoint 3 0 = 1 by rw [rootPoint_eq_eI]; simp [eI_zero], one_mul, rootPoint_n_val]
      have h1 := eI_add_eI (2 * θ 0) 0
      rw [eI_zero, show (2 * θ 0 - 0) / 2 = θ 0 by ring, show (2 * θ 0 + 0) / 2 = θ 0 by ring] at h1
      dsimp [z0]; push_cast at h1 ⊢; linear_combination -h1
    have hL1 : z0 = rootPoint 3 1 + ((-2 * Real.cos (θ 1) : ℝ) : ℂ) * (rootPoint 3 1 * rootPoint n (f 1).val) := by
      have h2t : eI (2 * θ 0) = eI (2 * θ 1 + 2 * Real.pi / 3) := by
        have : eI (2 * θ 0) = eI (2 * θ 1) / eI (2 * (θ 1 - θ 0)) := by rw [← eI_sub]; congr 1; ring
        rw [this, hd10, ← eI_sub]
        have h' : 2 * θ 1 - 4 * Real.pi / 3 = (2 * θ 1 + 2 * Real.pi / 3) + (-1 : ℤ) * (2 * Real.pi) := by
          push_cast; ring
        rw [h', eI_add_int_mul_two_pi]
      have h1 := eI_add_eI (2 * θ 1 + 2 * Real.pi / 3) (2 * Real.pi / 3)
      rw [show (2 * θ 1 + 2 * Real.pi / 3 - 2 * Real.pi / 3) / 2 = θ 1 by ring,
        show (2 * θ 1 + 2 * Real.pi / 3 + 2 * Real.pi / 3) / 2 = 2 * Real.pi / 3 + θ 1 by ring] at h1
      have hr1 : rootPoint 3 1 = eI (2 * Real.pi / 3) := by rw [rootPoint_eq_eI]; congr 1; push_cast; ring
      dsimp [z0]; rw [h2t, hr1, rootPoint_n_val, ← eI_add]; push_cast at h1 ⊢; linear_combination -h1
    have hL2 : z0 = rootPoint 3 2 + ((-2 * Real.cos (θ 2) : ℝ) : ℂ) * (rootPoint 3 2 * rootPoint n (f 2).val) := by
      have h2t : eI (2 * θ 0) = eI (2 * θ 2 + 4 * Real.pi / 3) := by
        have : eI (2 * θ 0) = eI (2 * θ 2) / eI (2 * (θ 2 - θ 0)) := by rw [← eI_sub]; congr 1; ring
        rw [this, hd20, ← eI_sub]
        have h' : 2 * θ 2 - 2 * Real.pi / 3 = (2 * θ 2 + 4 * Real.pi / 3) + (-1 : ℤ) * (2 * Real.pi) := by
          push_cast; ring
        rw [h', eI_add_int_mul_two_pi]
      have h1 := eI_add_eI (2 * θ 2 + 4 * Real.pi / 3) (4 * Real.pi / 3)
      rw [show (2 * θ 2 + 4 * Real.pi / 3 - 4 * Real.pi / 3) / 2 = θ 2 by ring,
        show (2 * θ 2 + 4 * Real.pi / 3 + 4 * Real.pi / 3) / 2 = 4 * Real.pi / 3 + θ 2 by ring] at h1
      have hr2 : rootPoint 3 2 = eI (4 * Real.pi / 3) := by rw [rootPoint_eq_eI]; congr 1; push_cast; ring
      dsimp [z0]; rw [h2t, hr2, rootPoint_n_val, ← eI_add]; push_cast at h1 ⊢; linear_combination -h1
    let φ0 : ℝ := 2 * Real.pi * ((0 : Fin 3).val : ℝ) / 3 + θ 0
    let φ1 : ℝ := 2 * Real.pi * ((1 : Fin 3).val : ℝ) / 3 + θ 1
    have hsin_ne : Real.sin (φ0 - φ1) ≠ 0 := by
      intro h0s
      have hsq : Real.cos (2 * (φ0 - φ1)) = 1 := by
        rw [Real.cos_two_mul, show Real.cos (φ0 - φ1) ^ 2 = 1 - Real.sin (φ0 - φ1) ^ 2 by
          linarith [Real.sin_sq_add_cos_sq (φ0 - φ1)], h0s]; ring
      have he : eI (2 * (φ0 - φ1)) = eI (4 * Real.pi / 3) := by
        have hdiff : 2 * (φ0 - φ1) = -(2 * (θ 1 - θ 0)) - 4 * Real.pi / 3 := by dsimp [φ0, φ1]; push_cast; ring
        rw [hdiff, eI_sub, eI_neg, hd10, ← eI_neg, ← eI_sub]
        have : -(4 * Real.pi / 3) - 4 * Real.pi / 3 = 4 * Real.pi / 3 + (-2 : ℤ) * (2 * Real.pi) := by
          push_cast; ring
        rw [this, eI_add_int_mul_two_pi]
      have hc : Real.cos (2 * (φ0 - φ1)) = -1 / 2 := by
        have := congrArg Complex.re he
        rw [eI_re, eI_re, show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
          Real.cos_pi_div_three] at this
        linarith
      linarith
    have hzz0 : z = z0 :=
      line_unique_inter hsin_ne (on_ray_line_eq 0 (f 0) hz0) (on_ray_line_eq 1 (f 1) hz1)
        (on_ray_line_eq 0 (f 0) hL0) (on_ray_line_eq 1 (f 1) hL1)
    have hcos_neg : ∀ i : Fin 3, Real.cos (θ i) < 0 := by
      have hget : ∀ (i : Fin 3) (t : ℝ), 0 < t →
          z0 = rootPoint 3 i.val + (t : ℂ) * (rootPoint 3 i.val * rootPoint n (f i).val) →
          z0 = rootPoint 3 i.val + ((-2 * Real.cos (θ i) : ℝ) : ℂ) * (rootPoint 3 i.val * rootPoint n (f i).val) →
          Real.cos (θ i) < 0 := by
        intro i t ht ha hb
        have hdiff : ((t - (-2 * Real.cos (θ i)) : ℝ) : ℂ) * (rootPoint 3 i.val * rootPoint n (f i).val) = 0 := by
          push_cast at ha hb ⊢; linear_combination hb - ha
        have hne : rootPoint 3 i.val * rootPoint n (f i).val ≠ 0 := by
          rw [rootPoint_eq_eI, rootPoint_n_val]; exact mul_ne_zero (eI_ne_zero _) (eI_ne_zero _)
        have ht_eq : t = -2 * Real.cos (θ i) :=
          sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne))
        linarith
      intro i; fin_cases i
      · exact hget 0 t0 ht0 (hzz0 ▸ hz0) hL0
      · exact hget 1 t1 ht1 (hzz0 ▸ hz1) hL1
      · exact hget 2 t2 ht2 (hzz0 ▸ hz2) hL2
    have hbd0 := (cos_lt_zero_ang_iff hn (f 0)).mp (hcos_neg 0)
    have hbd1 := (cos_lt_zero_ang_iff hn (f 1)).mp (hcos_neg 1)
    have hbd2 := (cos_lt_zero_ang_iff hn (f 2)).mp (hcos_neg 2)
    have h10_z := (eI_two_mul_ang_eq_iff hn (f 1).isLt (f 0).isLt (by norm_num : 0 < 3) (by norm_num : 2 < 3)).mp
      (by convert hd10 using 2; push_cast; ring)
    have h20_z := (eI_two_mul_ang_eq_iff hn (f 2).isLt (f 0).isLt (by norm_num : 0 < 3) (by norm_num : 1 < 3)).mp
      (by convert hd20 using 2; push_cast; ring)
    have h6n : 6 ∣ n := by
      have h6z : (6 : ℤ) ∣ (n : ℤ) := by
        rcases h10_z with h1 | h1 | h1 | h1 <;> rcases h20_z with h2 | h2 | h2 | h2
        · exact ⟨((f 2).val : ℤ) - ((f 0).val : ℤ), by omega⟩
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · exact ⟨((f 0).val : ℤ) - ((f 1).val : ℤ), by omega⟩
        · omega
        · exact ⟨((f 0).val : ℤ) - ((f 1).val : ℤ), by omega⟩
        · omega
        · omega
        · omega
        · omega
        · omega
      exact_mod_cast h6z
    have hnd0 : ¬ n ∣ 120 * (f 0).val := by
      intro hd0
      apply hnd
      intro i
      fin_cases i
      · exact hd0
      · rcases hd0 with ⟨k, hk⟩
        have h6diff : (n : ℤ) ∣ 6 * (((f 1).val : ℤ) - ((f 0).val : ℤ)) := by
          rcases h10_z with h | h | h | h
          · exact ⟨2, by omega⟩
          · exact ⟨5, by omega⟩
          · exact ⟨-1, by omega⟩
          · exact ⟨-4, by omega⟩
        have h120 : (n : ℤ) ∣ 120 * ((f 1).val : ℤ) := by
          obtain ⟨q, hq⟩ := h6diff
          have hk' : (120 : ℤ) * ((f 0).val : ℤ) = (n : ℤ) * (k : ℤ) := by exact_mod_cast hk
          exact ⟨20 * q + (k : ℤ), by linarith⟩
        exact_mod_cast h120
      · rcases hd0 with ⟨k, hk⟩
        have h6diff : (n : ℤ) ∣ 6 * (((f 2).val : ℤ) - ((f 0).val : ℤ)) := by
          rcases h20_z with h | h | h | h
          · exact ⟨1, by omega⟩
          · exact ⟨4, by omega⟩
          · exact ⟨-2, by omega⟩
          · exact ⟨-5, by omega⟩
        have h120 : (n : ℤ) ∣ 120 * ((f 2).val : ℤ) := by
          obtain ⟨q, hq⟩ := h6diff
          have hk' : (120 : ℤ) * ((f 0).val : ℤ) = (n : ℤ) * (k : ℤ) := by exact_mod_cast hk
          exact ⟨20 * q + (k : ℤ), by linarith⟩
        exact_mod_cast h120
    have h50 : 120 * (f 0).val ≠ 50 * n := fun h => hnd0 ⟨50, by omega⟩
    have h70 : 120 * (f 0).val ≠ 70 * n := fun h => hnd0 ⟨70, by omega⟩
    obtain ⟨m, rfl⟩ := h6n
    have hdiv3 : 6 * m / 3 = 2 * m := by omega
    have hdiv6 : 6 * m / 6 = m := by omega
    rcases lt_or_gt_of_ne h50 with hlt50 | hgt50
    · left
      refine ⟨⟨m, rfl⟩, hbd0.1, hlt50, hnd0, ?_, ?_⟩
      · rw [hdiv3]; rcases h10_z with h1 | h1 | h1 | h1 <;> omega
      · rw [hdiv6]; rcases h20_z with h2 | h2 | h2 | h2 <;> omega
    · rcases lt_or_gt_of_ne h70 with hlt70 | hgt70
      · right; left
        refine ⟨⟨m, rfl⟩, hgt50, hlt70, hnd0, ?_, ?_⟩
        · rw [hdiv6]; rcases h10_z with h1 | h1 | h1 | h1 <;> omega
        · rw [hdiv6]; rcases h20_z with h2 | h2 | h2 | h2 <;> omega
      · right; right
        refine ⟨⟨m, rfl⟩, hgt70, hbd0.2, hnd0, ?_, ?_⟩
        · rw [hdiv6]; rcases h10_z with h1 | h1 | h1 | h1 <;> omega
        · rw [hdiv3]; rcases h20_z with h2 | h2 | h2 | h2 <;> omega
  · -- Branch 2: B - A = 2(θ₂ - θ₀) ≡ 4π/3, C - A = 2(θ₂ - θ₁) ≡ 2π/3 ⇒ all three rays parallel!
    exfalso
    have hd20 : eI (2 * (θ 2 - θ 0)) = eI (4 * Real.pi / 3) := by convert hBA using 2; ring
    have hd10 : eI (2 * (θ 1 - θ 0)) = eI (2 * Real.pi / 3) := by
      have h1 : eI (2 * (θ 2 - θ 1)) = eI (2 * Real.pi / 3) := by convert hCA using 2; ring
      have h2 : eI (2 * (θ 1 - θ 0)) = eI (2 * (θ 2 - θ 0)) / eI (2 * (θ 2 - θ 1)) := by
        rw [← eI_sub]; congr 1; ring
      rw [h2, hd20, h1, ← eI_sub]; congr 1; ring
    have hpar1 : (eI (2 * Real.pi / 3 + θ 1 - θ 0)) ^ 2 = 1 := by
      rw [sq, ← eI_add, show (2 * Real.pi / 3 + θ 1 - θ 0) + (2 * Real.pi / 3 + θ 1 - θ 0) =
        2 * (θ 1 - θ 0) + 4 * Real.pi / 3 by ring, eI_add, hd10, ← eI_add,
        show 2 * Real.pi / 3 + 4 * Real.pi / 3 = 2 * Real.pi by ring, eI_two_pi]
    have hpar2 : (eI (4 * Real.pi / 3 + θ 2 - θ 0)) ^ 2 = 1 := by
      rw [sq, ← eI_add, show (4 * Real.pi / 3 + θ 2 - θ 0) + (4 * Real.pi / 3 + θ 2 - θ 0) =
        2 * (θ 2 - θ 0) + 8 * Real.pi / 3 by ring, eI_add, hd20, ← eI_add,
        show 4 * Real.pi / 3 + 8 * Real.pi / 3 = (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
        eI_int_mul_two_pi]
    have him1 : ((rootPoint 3 1 - rootPoint 3 0) * eI (-θ 0)).im = 0 := by
      have hsub : rootPoint 3 1 - rootPoint 3 0 =
          (t0 : ℂ) * eI (θ 0) - (t1 : ℂ) * eI (2 * Real.pi / 3 + θ 1) := by
        have hr0 : rootPoint 3 0 = 1 := by rw [rootPoint_eq_eI]; simp [eI_zero]
        have hr1 : rootPoint 3 1 = eI (2 * Real.pi / 3) := by rw [rootPoint_eq_eI]; congr 1; push_cast; ring
        rw [hr0, one_mul, rootPoint_n_val] at hz0
        rw [hr1, rootPoint_n_val, ← eI_add] at hz1
        rw [hr0, hr1]; linear_combination hz0 - hz1
      rw [hsub, sub_mul, mul_assoc, ← eI_add, mul_assoc, ← eI_add, add_neg_cancel, eI_zero, mul_one]
      have harg : 2 * Real.pi / 3 + θ 1 + -θ 0 = 2 * Real.pi / 3 + θ 1 - θ 0 := by ring
      rw [harg]
      rcases sq_eq_one_iff.mp hpar1 with h | h <;> rw [h] <;> simp
    have him2 : ((rootPoint 3 2 - rootPoint 3 0) * eI (-θ 0)).im = 0 := by
      have hsub : rootPoint 3 2 - rootPoint 3 0 =
          (t0 : ℂ) * eI (θ 0) - (t2 : ℂ) * eI (4 * Real.pi / 3 + θ 2) := by
        have hr0 : rootPoint 3 0 = 1 := by rw [rootPoint_eq_eI]; simp [eI_zero]
        have hr2 : rootPoint 3 2 = eI (4 * Real.pi / 3) := by rw [rootPoint_eq_eI]; congr 1; push_cast; ring
        rw [hr0, one_mul, rootPoint_n_val] at hz0
        rw [hr2, rootPoint_n_val, ← eI_add] at hz2
        rw [hr0, hr2]; linear_combination hz0 - hz2
      rw [hsub, sub_mul, mul_assoc, ← eI_add, mul_assoc, ← eI_add, add_neg_cancel, eI_zero, mul_one]
      have harg : 4 * Real.pi / 3 + θ 2 + -θ 0 = 4 * Real.pi / 3 + θ 2 - θ 0 := by ring
      rw [harg]
      rcases sq_eq_one_iff.mp hpar2 with h | h <;> rw [h] <;> simp
    rw [rootPoint3_sub_self_one, mul_assoc, ← eI_add] at him1
    rw [rootPoint3_sub_self_two, mul_assoc, ← eI_add] at him2
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, eI_im] at him1 him2
    have hrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs1 : Real.sin (5 * Real.pi / 6 + -θ 0) = 0 := (mul_eq_zero.mp him1).resolve_left hrt3
    have hs2 : Real.sin (7 * Real.pi / 6 + -θ 0) = 0 := (mul_eq_zero.mp him2).resolve_left hrt3
    have hdiff : Real.sin (Real.pi / 3) = 0 := by
      have : Real.pi / 3 = (7 * Real.pi / 6 + -θ 0) - (5 * Real.pi / 6 + -θ 0) := by ring
      rw [this, Real.sin_sub, hs1, hs2]; ring
    rw [Real.sin_pi_div_three] at hdiff
    have : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    linarith

private lemma circ_sufficient {n : ℕ} (hn : 0 < n) (f : Fin 3 → Fin n)
    (h : IsCirc1 n f ∨ IsCirc2 n f ∨ IsCirc3 n f) :
    IsTriple n f ∧ ¬ InD n f := by
  set θ : Fin 3 → ℝ := fun i => ang n (f i).val
  have hnd0 : ¬ n ∣ 120 * (f 0).val := by rcases h with h | h | h <;> exact h.2.2.2.1
  have hnd : ¬ InD n f := fun hD => hnd0 (hD 0)
  have h6n : 6 ∣ n := by rcases h with h | h | h <;> exact h.1
  obtain ⟨m, rfl⟩ := h6n
  have hm_pos : 0 < m := by omega
  have hrel : eI (2 * (θ 1 - θ 0)) = eI (4 * Real.pi / 3) ∧
      eI (2 * (θ 2 - θ 0)) = eI (2 * Real.pi / 3) ∧
      (30 * (6 * m) < 120 * (f 0).val ∧ 120 * (f 0).val < 90 * (6 * m)) ∧
      (30 * (6 * m) < 120 * (f 1).val ∧ 120 * (f 1).val < 90 * (6 * m)) ∧
      (30 * (6 * m) < 120 * (f 2).val ∧ 120 * (f 2).val < 90 * (6 * m)) := by
    have hdiv3 : 6 * m / 3 = 2 * m := by omega
    have hdiv6 : 6 * m / 6 = m := by omega
    have hconv1 : ∀ a b : ℕ, a < 6 * m → b < 6 * m →
        ((a : ℤ) - (b : ℤ) = 2 * m ∨ (a : ℤ) - (b : ℤ) = -m) →
        eI (2 * (ang (6 * m) a - ang (6 * m) b)) = eI (4 * Real.pi / 3) := fun a b ha hb hd => by
      have harg : (2 * (3 : ℕ) : ℤ) * ((a : ℤ) - (b : ℤ)) = (2 : ℕ) * ((6 * m : ℕ) : ℤ) ∨
          (2 * (3 : ℕ) : ℤ) * ((a : ℤ) - (b : ℤ)) = ((2 : ℕ) + (3 : ℕ)) * ((6 * m : ℕ) : ℤ) ∨
          (2 * (3 : ℕ) : ℤ) * ((a : ℤ) - (b : ℤ)) = ((2 : ℕ) - (3 : ℕ)) * ((6 * m : ℕ) : ℤ) ∨
          (2 * (3 : ℕ) : ℤ) * ((a : ℤ) - (b : ℤ)) = ((2 : ℕ) - 2 * (3 : ℕ)) * ((6 * m : ℕ) : ℤ) := by
        rcases hd with h1 | h1
        · left; omega
        · right; right; left; omega
      have := (eI_two_mul_ang_eq_iff hn ha hb (by norm_num : 0 < 3) (by norm_num : 2 < 3)).mpr harg
      convert this using 2; push_cast; ring
    have hconv2 : ∀ a b : ℕ, a < 6 * m → b < 6 * m →
        ((a : ℤ) - (b : ℤ) = m ∨ (a : ℤ) - (b : ℤ) = -2 * m) →
        eI (2 * (ang (6 * m) a - ang (6 * m) b)) = eI (2 * Real.pi / 3) := fun a b ha hb hd => by
      have harg : (2 * (3 : ℕ) : ℤ) * ((a : ℤ) - (b : ℤ)) = (1 : ℕ) * ((6 * m : ℕ) : ℤ) ∨
          (2 * (3 : ℕ) : ℤ) * ((a : ℤ) - (b : ℤ)) = ((1 : ℕ) + (3 : ℕ)) * ((6 * m : ℕ) : ℤ) ∨
          (2 * (3 : ℕ) : ℤ) * ((a : ℤ) - (b : ℤ)) = ((1 : ℕ) - (3 : ℕ)) * ((6 * m : ℕ) : ℤ) ∨
          (2 * (3 : ℕ) : ℤ) * ((a : ℤ) - (b : ℤ)) = ((1 : ℕ) - 2 * (3 : ℕ)) * ((6 * m : ℕ) : ℤ) := by
        rcases hd with h1 | h1
        · left; omega
        · right; right; left; omega
      have := (eI_two_mul_ang_eq_iff hn ha hb (by norm_num : 0 < 3) (by norm_num : 1 < 3)).mpr harg
      convert this using 2; push_cast; ring
    rcases h with ⟨_, hlo, hhi, _, hf1, hf2⟩ | ⟨_, hlo, hhi, _, hf1, hf2⟩ | ⟨_, hlo, hhi, _, hf1, hf2⟩
    · rw [hdiv3] at hf1; rw [hdiv6] at hf2
      exact ⟨hconv1 _ _ (f 1).isLt (f 0).isLt (Or.inl (by omega)),
        hconv2 _ _ (f 2).isLt (f 0).isLt (Or.inl (by omega)),
        ⟨hlo, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · rw [hdiv6] at hf1 hf2
      exact ⟨hconv1 _ _ (f 1).isLt (f 0).isLt (Or.inr (by omega)),
        hconv2 _ _ (f 2).isLt (f 0).isLt (Or.inl (by omega)),
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · rw [hdiv6] at hf1; rw [hdiv3] at hf2
      exact ⟨hconv1 _ _ (f 1).isLt (f 0).isLt (Or.inr (by omega)),
        hconv2 _ _ (f 2).isLt (f 0).isLt (Or.inr (by omega)),
        ⟨by omega, hhi⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  obtain ⟨hd10, hd20, hb0, hb1, hb2⟩ := hrel
  have hnd_all : ∀ i : Fin 3, ¬ 6 * m ∣ 120 * (f i).val := by
    intro i hd
    apply hnd0
    have hdiv3 : 6 * m / 3 = 2 * m := by omega
    have hdiv6 : 6 * m / 6 = m := by omega
    obtain ⟨k, hk⟩ := hd
    fin_cases i
    · exact ⟨k, hk⟩
    · dsimp only at hk; change 120 * (f 1).val = 6 * m * k at hk
      rcases h with ⟨_, _, _, _, hf1, _⟩ | ⟨_, _, _, _, hf1, _⟩ | ⟨_, _, _, _, hf1, _⟩
      · rw [hdiv3] at hf1
        have hk40 : 40 ≤ k := by nlinarith
        exact ⟨k - 40, by zify [hk40] at hk hf1 ⊢; linarith⟩
      · rw [hdiv6] at hf1
        have hle : m ≤ (f 0).val := by omega
        exact ⟨k + 20, by zify [hle] at hk hf1 ⊢; linarith⟩
      · rw [hdiv6] at hf1
        have hle : m ≤ (f 0).val := by omega
        exact ⟨k + 20, by zify [hle] at hk hf1 ⊢; linarith⟩
    · dsimp only at hk; change 120 * (f 2).val = 6 * m * k at hk
      rcases h with ⟨_, _, _, _, _, hf2⟩ | ⟨_, _, _, _, _, hf2⟩ | ⟨_, _, _, _, _, hf2⟩
      · rw [hdiv6] at hf2
        have hk20 : 20 ≤ k := by nlinarith
        exact ⟨k - 20, by zify [hk20] at hk hf2 ⊢; linarith⟩
      · rw [hdiv6] at hf2
        have hk20 : 20 ≤ k := by nlinarith
        exact ⟨k - 20, by zify [hk20] at hk hf2 ⊢; linarith⟩
      · rw [hdiv3] at hf2
        have hle : 2 * m ≤ (f 0).val := by omega
        exact ⟨k + 40, by zify [hle] at hk hf2 ⊢; linarith⟩
  have h57 : ∀ i : Fin 3, 12 * (f i).val ≠ 5 * (6 * m) ∧ 12 * (f i).val ≠ 7 * (6 * m) := fun i =>
    ⟨fun h5 => hnd_all i ⟨50, by omega⟩, fun h7 => hnd_all i ⟨70, by omega⟩⟩
  refine ⟨⟨fun i => (h57 i).2, -eI (2 * θ 0), fun i => ?_⟩, hnd⟩
  apply onOpenClippedRay_of_no_vertex hn i (f i) _ (h57 i).1 (h57 i).2
  fin_cases i
  · refine ⟨-2 * Real.cos (θ 0), by linarith [(cos_lt_zero_ang_iff hn (f 0)).mpr hb0], ?_⟩
    rw [show rootPoint 3 0 = 1 by rw [rootPoint_eq_eI]; simp [eI_zero], one_mul, rootPoint_n_val]
    have h1 := eI_add_eI (2 * θ 0) 0
    rw [eI_zero, show (2 * θ 0 - 0) / 2 = θ 0 by ring, show (2 * θ 0 + 0) / 2 = θ 0 by ring] at h1
    push_cast at h1 ⊢; linear_combination -h1
  · refine ⟨-2 * Real.cos (θ 1), by linarith [(cos_lt_zero_ang_iff hn (f 1)).mpr hb1], ?_⟩
    have h2t : eI (2 * θ 0) = eI (2 * θ 1 + 2 * Real.pi / 3) := by
      have : eI (2 * θ 0) = eI (2 * θ 1) / eI (2 * (θ 1 - θ 0)) := by rw [← eI_sub]; congr 1; ring
      rw [this, hd10, ← eI_sub]
      have h' : 2 * θ 1 - 4 * Real.pi / 3 = (2 * θ 1 + 2 * Real.pi / 3) + (-1 : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [h', eI_add_int_mul_two_pi]
    have h1 := eI_add_eI (2 * θ 1 + 2 * Real.pi / 3) (2 * Real.pi / 3)
    rw [show (2 * θ 1 + 2 * Real.pi / 3 - 2 * Real.pi / 3) / 2 = θ 1 by ring,
      show (2 * θ 1 + 2 * Real.pi / 3 + 2 * Real.pi / 3) / 2 = 2 * Real.pi / 3 + θ 1 by ring] at h1
    have hr1 : rootPoint 3 1 = eI (2 * Real.pi / 3) := by rw [rootPoint_eq_eI]; congr 1; push_cast; ring
    rw [h2t, hr1, rootPoint_n_val, ← eI_add]; push_cast at h1 ⊢; linear_combination -h1
  · refine ⟨-2 * Real.cos (θ 2), by linarith [(cos_lt_zero_ang_iff hn (f 2)).mpr hb2], ?_⟩
    have h2t : eI (2 * θ 0) = eI (2 * θ 2 + 4 * Real.pi / 3) := by
      have : eI (2 * θ 0) = eI (2 * θ 2) / eI (2 * (θ 2 - θ 0)) := by rw [← eI_sub]; congr 1; ring
      rw [this, hd20, ← eI_sub]
      have h' : 2 * θ 2 - 2 * Real.pi / 3 = (2 * θ 2 + 4 * Real.pi / 3) + (-1 : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [h', eI_add_int_mul_two_pi]
    have h1 := eI_add_eI (2 * θ 2 + 4 * Real.pi / 3) (4 * Real.pi / 3)
    rw [show (2 * θ 2 + 4 * Real.pi / 3 - 4 * Real.pi / 3) / 2 = θ 2 by ring,
      show (2 * θ 2 + 4 * Real.pi / 3 + 4 * Real.pi / 3) / 2 = 4 * Real.pi / 3 + θ 2 by ring] at h1
    have hr2 : rootPoint 3 2 = eI (4 * Real.pi / 3) := by rw [rootPoint_eq_eI]; congr 1; push_cast; ring
    rw [h2t, hr2, rootPoint_n_val, ← eI_add]; push_cast at h1 ⊢; linear_combination -h1

private lemma sin_add_2pi3_lt_zero_ang_iff {n : ℕ} (hn : 0 < n) (j : Fin n) :
    Real.sin (2 * Real.pi / 3 + ang n j.val) < 0 ↔ 20 * n < 120 * j.val ∧ 120 * j.val < 80 * n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have hj0 : 0 ≤ ang n j.val := by unfold ang; positivity
  have hj2 : ang n j.val < 2 * Real.pi := by
    unfold ang; rw [div_lt_iff₀ hn']; nlinarith [show (j.val : ℝ) < n from Nat.cast_lt.mpr j.isLt]
  have hlo : Real.pi < 2 * Real.pi / 3 + ang n j.val ↔ 20 * n < 120 * j.val := by
    unfold ang
    constructor
    · intro h
      have h1 : Real.pi / 3 < 2 * Real.pi * (j.val : ℝ) / (n : ℝ) := by linarith
      rw [lt_div_iff₀ hn'] at h1
      have h2 : (n : ℝ) < 6 * (j.val : ℝ) := by nlinarith
      have h3 : n < 6 * j.val := by exact_mod_cast h2
      omega
    · intro h
      have h1 : (n : ℝ) < 6 * (j.val : ℝ) := by exact_mod_cast (by omega : n < 6 * j.val)
      have h2 : Real.pi / 3 < 2 * Real.pi * (j.val : ℝ) / (n : ℝ) := by rw [lt_div_iff₀ hn']; nlinarith
      linarith
  have hhi : 2 * Real.pi / 3 + ang n j.val < 2 * Real.pi ↔ 120 * j.val < 80 * n := by
    unfold ang
    constructor
    · intro h
      have h1 : 2 * Real.pi * (j.val : ℝ) / (n : ℝ) < 4 * Real.pi / 3 := by linarith
      rw [div_lt_iff₀ hn'] at h1
      have h2 : 3 * (j.val : ℝ) < 2 * (n : ℝ) := by nlinarith
      have h3 : 3 * j.val < 2 * n := by exact_mod_cast h2
      omega
    · intro h
      have h1 : 3 * (j.val : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (by omega : 3 * j.val < 2 * n)
      have h2 : 2 * Real.pi * (j.val : ℝ) / (n : ℝ) < 4 * Real.pi / 3 := by rw [div_lt_iff₀ hn']; nlinarith
      linarith
  rw [← hlo, ← hhi]
  constructor
  · intro hneg
    constructor
    · by_contra! hle
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * Real.pi / 3 + ang n j.val) (by linarith) hle
      linarith
    · by_contra! hge
      have h1 : Real.sin (2 * Real.pi / 3 + ang n j.val) =
          Real.sin (2 * Real.pi / 3 + ang n j.val - 2 * Real.pi) := (Real.sin_sub_two_pi _).symm
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * Real.pi / 3 + ang n j.val - 2 * Real.pi)
        (by linarith) (by linarith)
      linarith
  · rintro ⟨h1, h2⟩
    have hs : Real.sin (2 * Real.pi / 3 + ang n j.val) =
        -Real.sin (2 * Real.pi / 3 + ang n j.val - Real.pi) := by
      rw [Real.sin_sub_pi, neg_neg]
    have hp := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi / 3 + ang n j.val - Real.pi)
      (by linarith) (by linarith)
    linarith

private lemma sin_sub_pi6_sign_of_mem {n : ℕ} (hn : 0 < n) (j : Fin n)
    (hlo : 20 * n < 120 * j.val) (hhi : 120 * j.val < 80 * n) :
    (0 < Real.sin (ang n j.val - Real.pi / 6) ↔ 120 * j.val < 70 * n) ∧
    (Real.sin (ang n j.val - Real.pi / 6) < 0 ↔ 70 * n < 120 * j.val) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : Real.pi / 3 < ang n j.val := by
    unfold ang; rw [lt_div_iff₀ hn']
    have : (n : ℝ) < 6 * (j.val : ℝ) := by exact_mod_cast (by omega : n < 6 * j.val)
    nlinarith
  have h2 : ang n j.val < 4 * Real.pi / 3 := by
    unfold ang; rw [div_lt_iff₀ hn']
    have : 3 * (j.val : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (by omega : 3 * j.val < 2 * n)
    nlinarith
  have hcmp_lt : ang n j.val - Real.pi / 6 < Real.pi ↔ 120 * j.val < 70 * n := by
    unfold ang
    constructor
    · intro h
      have h' : 2 * Real.pi * (j.val : ℝ) / (n : ℝ) < 7 * Real.pi / 6 := by linarith
      rw [div_lt_iff₀ hn'] at h'
      have : 12 * (j.val : ℝ) < 7 * (n : ℝ) := by nlinarith
      have : 12 * j.val < 7 * n := by exact_mod_cast this
      omega
    · intro h
      have : 12 * (j.val : ℝ) < 7 * (n : ℝ) := by exact_mod_cast (by omega : 12 * j.val < 7 * n)
      have h' : 2 * Real.pi * (j.val : ℝ) / (n : ℝ) < 7 * Real.pi / 6 := by rw [div_lt_iff₀ hn']; nlinarith
      linarith
  have hcmp_gt : Real.pi < ang n j.val - Real.pi / 6 ↔ 70 * n < 120 * j.val := by
    unfold ang
    constructor
    · intro h
      have h' : 7 * Real.pi / 6 < 2 * Real.pi * (j.val : ℝ) / (n : ℝ) := by linarith
      rw [lt_div_iff₀ hn'] at h'
      have : 7 * (n : ℝ) < 12 * (j.val : ℝ) := by nlinarith
      have : 7 * n < 12 * j.val := by exact_mod_cast this
      omega
    · intro h
      have : 7 * (n : ℝ) < 12 * (j.val : ℝ) := by exact_mod_cast (by omega : 7 * n < 12 * j.val)
      have h' : 7 * Real.pi / 6 < 2 * Real.pi * (j.val : ℝ) / (n : ℝ) := by rw [lt_div_iff₀ hn']; nlinarith
      linarith
  have hpos_iff : 0 < Real.sin (ang n j.val - Real.pi / 6) ↔ ang n j.val - Real.pi / 6 < Real.pi := by
    constructor
    · intro hpos
      by_contra! hge
      have hs : Real.sin (ang n j.val - Real.pi / 6) = -Real.sin (ang n j.val - Real.pi / 6 - Real.pi) := by
        rw [Real.sin_sub_pi, neg_neg]
      have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := ang n j.val - Real.pi / 6 - Real.pi)
        (by linarith) (by linarith)
      linarith
    · intro hlt; exact Real.sin_pos_of_pos_of_lt_pi (x := ang n j.val - Real.pi / 6) (by linarith) hlt
  have hneg_iff : Real.sin (ang n j.val - Real.pi / 6) < 0 ↔ Real.pi < ang n j.val - Real.pi / 6 := by
    constructor
    · intro hneg
      by_contra! hle
      have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := ang n j.val - Real.pi / 6)
        (by linarith) hle
      linarith
    · intro hgt
      have hs : Real.sin (ang n j.val - Real.pi / 6) = -Real.sin (ang n j.val - Real.pi / 6 - Real.pi) := by
        rw [Real.sin_sub_pi, neg_neg]
      have hp := Real.sin_pos_of_pos_of_lt_pi (x := ang n j.val - Real.pi / 6 - Real.pi)
        (by linarith) (by linarith)
      linarith
  exact ⟨hpos_iff.trans hcmp_lt, hneg_iff.trans hcmp_gt⟩

private lemma rad_point_ident (α : ℝ) (hs : Real.sin (2 * Real.pi / 3 + α) ≠ 0) :
    let s := Real.sin (2 * Real.pi / 3 + α)
    let t := -Real.sqrt 3 / (2 * s)
    let z : ℂ := ((1 + Real.sqrt 3 * Real.sin (α - Real.pi / 6) / s : ℝ) : ℂ)
    z = rootPoint 3 1 + (t : ℂ) * (rootPoint 3 1 * eI α) ∧
    z = rootPoint 3 2 + (t : ℂ) * (rootPoint 3 2 * eI (-α)) := by
  intro s t z
  have hr1 : rootPoint 3 1 = eI (2 * Real.pi / 3) := by rw [rootPoint_eq_eI]; congr 1; push_cast; ring
  have hr2 : rootPoint 3 2 = eI (4 * Real.pi / 3) := by rw [rootPoint_eq_eI]; congr 1; push_cast; ring
  have hc23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hs23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hc43 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]; ring
  have hs43 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  have htrig : 3 * Real.sin (2 * Real.pi / 3 + α) + Real.sqrt 3 * Real.cos (2 * Real.pi / 3 + α) +
      2 * Real.sqrt 3 * Real.sin (α - Real.pi / 6) = 0 := by
    rw [Real.sin_add, Real.cos_add, Real.sin_sub, hc23, hs23, Real.cos_pi_div_six, Real.sin_pi_div_six]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linear_combination (Real.sin α / 2) * hsq3
  have hre : 1 + Real.sqrt 3 * Real.sin (α - Real.pi / 6) / s =
      -1 / 2 + t * Real.cos (2 * Real.pi / 3 + α) := by
    have h2s : 2 * s ≠ 0 := mul_ne_zero two_ne_zero hs
    apply mul_left_cancel₀ h2s
    have h1 : 2 * s * (1 + Real.sqrt 3 * Real.sin (α - Real.pi / 6) / s) =
        2 * s + 2 * Real.sqrt 3 * Real.sin (α - Real.pi / 6) := by
      have hs0 : s ≠ 0 := hs
      rw [mul_add, mul_one,
        show 2 * s * (Real.sqrt 3 * Real.sin (α - Real.pi / 6) / s) =
          2 * Real.sqrt 3 * Real.sin (α - Real.pi / 6) * (s / s) by ring,
        div_self hs0, mul_one]
    have h2 : 2 * s * (-1 / 2 + t * Real.cos (2 * Real.pi / 3 + α)) =
        -s - Real.sqrt 3 * Real.cos (2 * Real.pi / 3 + α) := by
      dsimp only [t]
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h2s]; ring
    rw [h1, h2]; dsimp only [s]; linarith [htrig]
  have hcs4 : Real.cos (4 * Real.pi / 3 + -α) = Real.cos (2 * Real.pi / 3 + α) := by
    rw [show 4 * Real.pi / 3 + -α = 2 * Real.pi - (2 * Real.pi / 3 + α) by ring, Real.cos_two_pi_sub]
  have hsn4 : Real.sin (4 * Real.pi / 3 + -α) = -Real.sin (2 * Real.pi / 3 + α) := by
    rw [show 4 * Real.pi / 3 + -α = 2 * Real.pi - (2 * Real.pi / 3 + α) by ring, Real.sin_two_pi_sub]
  have hts : t * s = -(Real.sqrt 3 / 2) := by
    have hs0 : s ≠ 0 := hs
    dsimp only [t]
    rw [div_mul_eq_mul_div, mul_comm (-Real.sqrt 3) s, mul_comm 2 s,
      mul_div_mul_left _ _ hs0]; ring
  constructor
  · rw [hr1, ← eI_add]
    apply Complex.ext
    · simp only [z, Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
        sub_zero, eI_re, hc23]
      exact hre
    · simp only [z, Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
        add_zero, eI_im, hs23]
      change 0 = Real.sqrt 3 / 2 + t * s
      rw [hts]; ring
  · rw [hr2, ← eI_add]
    apply Complex.ext
    · simp only [z, Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
        sub_zero, eI_re, hc43, hcs4]
      exact hre
    · simp only [z, Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
        add_zero, eI_im, hs43, hsn4]
      change 0 = -(Real.sqrt 3 / 2) + t * -s
      rw [mul_neg, hts]; ring

private lemma rad0_necessary {n : ℕ} (hn : 0 < n) (f : Fin 3 → Fin n)
    (hT : IsTriple n f) (hnd : ¬ InD n f)
    (hsinB : Real.sin (ang n (f 1).val + ang n (f 2).val - ang n (f 0).val) = 0)
    (hsin0 : Real.sin (ang n (f 0).val) = 0) :
    IsRadOut0 n f ∨ IsRadIn0 n f := by
  set θ : Fin 3 → ℝ := fun i => ang n (f i).val
  have h0_cases : (f 0).val = 0 ∨ 2 * (f 0).val = n := by
    have hsq : Real.cos (θ 0) = 1 ∨ Real.cos (θ 0) = -1 := by
      have := Real.sin_sq_add_cos_sq (θ 0); rw [hsin0] at this; exact sq_eq_one_iff.mp (by linarith)
    rcases hsq with hc | hc
    · left
      dsimp [θ] at hc
      have he : eI (ang n (f 0).val) = eI (2 * Real.pi * (0 : ℕ) / (1 : ℕ)) := by
        rw [show 2 * Real.pi * (0 : ℕ) / (1 : ℕ) = 0 by simp, eI_zero]
        apply Complex.ext <;> simp [eI_re, eI_im, hc, hsin0]
      have := (rootPoint_eq_eI_frac hn (f 0) (by norm_num) (by norm_num)).mp he
      omega
    · right
      dsimp [θ] at hc
      have he : eI (ang n (f 0).val) = eI (2 * Real.pi * (1 : ℕ) / (2 : ℕ)) := by
        rw [show 2 * Real.pi * (1 : ℕ) / (2 : ℕ) = Real.pi by push_cast; ring, eI_pi]
        apply Complex.ext <;> simp [eI_re, eI_im, hc, hsin0]
      simpa using (rootPoint_eq_eI_frac hn (f 0) (by norm_num) (by norm_num)).mp he
  obtain ⟨_, z, hz⟩ := hT
  obtain ⟨t0, ht0, hz0, _⟩ := hz 0
  obtain ⟨t1, ht1, hz1, _⟩ := hz 1
  obtain ⟨t2, ht2, hz2, _⟩ := hz 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hz0 hz1 hz2
  have hzim : z.im = 0 := by
    have h := congrArg Complex.im hz0
    rw [show rootPoint 3 0 = 1 by rw [rootPoint_eq_eI]; simp [eI_zero], one_mul, rootPoint_n_val] at h
    simp [eI_im, hsin0] at h; exact h
  have hs1 : t1 * Real.sin (2 * Real.pi / 3 + θ 1) = -(Real.sqrt 3 / 2) := by
    have h := congrArg Complex.im hz1
    have hr1 : rootPoint 3 1 = eI (2 * Real.pi / 3) := by rw [rootPoint_eq_eI]; congr 1; push_cast; ring
    rw [hr1, rootPoint_n_val, ← eI_add] at h
    have hs23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    simp only [hzim, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, eI_im, hs23] at h
    linarith
  have hs2 : t2 * Real.sin (4 * Real.pi / 3 + θ 2) = Real.sqrt 3 / 2 := by
    have h := congrArg Complex.im hz2
    have hr2 : rootPoint 3 2 = eI (4 * Real.pi / 3) := by rw [rootPoint_eq_eI]; congr 1; push_cast; ring
    rw [hr2, rootPoint_n_val, ← eI_add] at h
    have hs43 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]
    simp only [hzim, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, eI_im, hs43] at h
    linarith
  have hsin12 : Real.sin (θ 1 + θ 2) = 0 := by
    have hcos0 : Real.cos (θ 0) = 1 ∨ Real.cos (θ 0) = -1 := by
      have := Real.sin_sq_add_cos_sq (θ 0); rw [hsin0] at this; exact sq_eq_one_iff.mp (by linarith)
    rw [Real.sin_sub, hsin0, mul_zero, sub_zero] at hsinB
    rcases hcos0 with hc | hc <;> rw [hc] at hsinB <;> linarith
  have hcos12 : Real.cos (θ 1 + θ 2) = 1 := by
    have hsq : Real.cos (θ 1 + θ 2) = 1 ∨ Real.cos (θ 1 + θ 2) = -1 := by
      have := Real.sin_sq_add_cos_sq (θ 1 + θ 2); rw [hsin12] at this; exact sq_eq_one_iff.mp (by linarith)
    rcases hsq with hc | hc
    · exact hc
    · exfalso
      have hsame : Real.sin (4 * Real.pi / 3 + θ 2) = Real.sin (2 * Real.pi / 3 + θ 1) := by
        have h1 : Real.sin ((2 * Real.pi / 3 + θ 1) + (4 * Real.pi / 3 + θ 2)) = 0 := by
          rw [show (2 * Real.pi / 3 + θ 1) + (4 * Real.pi / 3 + θ 2) = (θ 1 + θ 2) + 2 * Real.pi by ring,
            Real.sin_add_two_pi, hsin12]
        have h2 : Real.cos ((2 * Real.pi / 3 + θ 1) + (4 * Real.pi / 3 + θ 2)) = -1 := by
          rw [show (2 * Real.pi / 3 + θ 1) + (4 * Real.pi / 3 + θ 2) = (θ 1 + θ 2) + 2 * Real.pi by ring,
            Real.cos_add_two_pi, hc]
        have hsum : Real.sin (4 * Real.pi / 3 + θ 2) =
            Real.sin (((2 * Real.pi / 3 + θ 1) + (4 * Real.pi / 3 + θ 2)) - (2 * Real.pi / 3 + θ 1)) := by
          congr 1; ring
        rw [hsum, Real.sin_sub, h1, h2]; ring
      rw [hsame] at hs2
      have hrt3 : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
      nlinarith
  have hsum_n : (f 1).val + (f 2).val = n := by
    have he : eI (θ 1 + θ 2) = 1 := by apply Complex.ext <;> simp [eI_re, eI_im, hcos12, hsin12]
    obtain ⟨k, hk⟩ := (eI_eq_one_iff _).mp he
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h1 : (((f 1).val + (f 2).val : ℕ) : ℝ) / (n : ℝ) = (k : ℝ) := by
      apply mul_right_cancel₀ hpi
      calc (((f 1).val + (f 2).val : ℕ) : ℝ) / (n : ℝ) * (2 * Real.pi)
          = θ 1 + θ 2 := by dsimp [θ, ang]; push_cast; ring
        _ = (k : ℝ) * (2 * Real.pi) := hk
    have h2 : (((f 1).val + (f 2).val : ℕ) : ℝ) = (k : ℝ) * (n : ℝ) := by
      field_simp [hn'] at h1; linarith
    have h2z : ((f 1).val : ℤ) + ((f 2).val : ℤ) = k * (n : ℤ) := by
      have : (((f 1).val + (f 2).val : ℕ) : ℤ) = k * (n : ℤ) := by exact_mod_cast h2
      push_cast at this; exact this
    have h1lt : ((f 1).val : ℤ) < (n : ℤ) := Nat.cast_lt.mpr (f 1).isLt
    have h2lt : ((f 2).val : ℤ) < (n : ℤ) := Nat.cast_lt.mpr (f 2).isLt
    have hnz : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn
    have hk_cases : k = 0 ∨ k = 1 := by
      have : 0 ≤ k := by nlinarith
      have : k < 2 := by nlinarith
      omega
    rcases hk_cases with rfl | rfl
    · exfalso
      have hf10 : (f 1).val = 0 := by omega
      rw [show θ 1 = 0 by dsimp [θ, ang]; rw [hf10]; simp, add_zero] at hs1
      have hs23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
      rw [hs23] at hs1
      have hrt3 : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
      nlinarith
    · omega
  have hs_neg : Real.sin (2 * Real.pi / 3 + θ 1) < 0 := by
    have hrt3 : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    nlinarith
  have hbd := (sin_add_2pi3_lt_zero_ang_iff hn (f 1)).mp hs_neg
  have hnd1 : ¬ n ∣ 120 * (f 1).val := by
    intro hd1; apply hnd; intro i; fin_cases i
    · change n ∣ 120 * (f 0).val
      rcases h0_cases with h | h
      · rw [h]; simp
      · exact ⟨60, by omega⟩
    · exact hd1
    · change n ∣ 120 * (f 2).val
      rcases hd1 with ⟨k, hk⟩
      have hk120 : k ≤ 120 := by nlinarith [(f 1).isLt]
      exact ⟨120 - k, by zify [hk120] at hk hsum_n ⊢; linarith⟩
  have hident := rad_point_ident (θ 1) hs_neg.ne
  dsimp only at hident
  have hzre : z.re = 1 + Real.sqrt 3 * Real.sin (θ 1 - Real.pi / 6) / Real.sin (2 * Real.pi / 3 + θ 1) := by
    have ht1_eq : t1 = -Real.sqrt 3 / (2 * Real.sin (2 * Real.pi / 3 + θ 1)) := by
      have h2s : 2 * Real.sin (2 * Real.pi / 3 + θ 1) ≠ 0 := mul_ne_zero two_ne_zero hs_neg.ne
      rw [eq_div_iff h2s]; linear_combination 2 * hs1
    have hz_eq : z = ((1 + Real.sqrt 3 * Real.sin (θ 1 - Real.pi / 6) / Real.sin (2 * Real.pi / 3 + θ 1) : ℝ) : ℂ) := by
      rw [hz1, ht1_eq, rootPoint_n_val]; exact hident.1.symm
    rw [hz_eq]; exact Complex.ofReal_re _
  have hzre0 := congrArg Complex.re hz0
  rw [show rootPoint 3 0 = 1 by rw [rootPoint_eq_eI]; simp [eI_zero], one_mul, rootPoint_n_val] at hzre0
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, eI_re] at hzre0
  have hsign := sin_sub_pi6_sign_of_mem hn (f 1) hbd.1 hbd.2
  have hrt3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rcases h0_cases with hf0 | hf0
  · left
    have hc0 : Real.cos (θ 0) = 1 := by dsimp [θ, ang]; rw [hf0]; simp
    rw [hc0, mul_one, hzre] at hzre0
    have hsin_neg : Real.sin (θ 1 - Real.pi / 6) < 0 := by
      have hdiv : 0 < Real.sqrt 3 * Real.sin (θ 1 - Real.pi / 6) / Real.sin (2 * Real.pi / 3 + θ 1) := by linarith
      have hnum : Real.sqrt 3 * Real.sin (θ 1 - Real.pi / 6) < 0 := by
        by_contra! hge
        have := div_nonpos_of_nonneg_of_nonpos hge hs_neg.le
        linarith
      nlinarith
    exact ⟨hf0, hsum_n, hsign.2.mp hsin_neg, hbd.2, hnd1⟩
  · right
    have hc0 : Real.cos (θ 0) = -1 := by
      have : θ 0 = Real.pi := by
        dsimp [θ, ang]
        have h1 : 2 * ((f 0).val : ℝ) = (n : ℝ) := by exact_mod_cast hf0
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp [hn']; linarith
      rw [this, Real.cos_pi]
    rw [hc0, hzre] at hzre0
    have hsin_pos : 0 < Real.sin (θ 1 - Real.pi / 6) := by
      have hdiv : Real.sqrt 3 * Real.sin (θ 1 - Real.pi / 6) / Real.sin (2 * Real.pi / 3 + θ 1) < 0 := by linarith
      have hnum : 0 < Real.sqrt 3 * Real.sin (θ 1 - Real.pi / 6) := by
        by_contra! hle
        have := div_nonneg_of_nonpos hle hs_neg.le
        linarith
      nlinarith
    exact ⟨hf0, hsum_n, hbd.1, hsign.1.mp hsin_pos, hnd1⟩

private lemma rad0_sufficient {n : ℕ} (hn : 0 < n) (f : Fin 3 → Fin n)
    (h : IsRadOut0 n f ∨ IsRadIn0 n f) :
    IsTriple n f ∧ ¬ InD n f := by
  set θ : Fin 3 → ℝ := fun i => ang n (f i).val
  have hsum_n : (f 1).val + (f 2).val = n := by rcases h with h | h <;> exact h.2.1
  have hbd : 20 * n < 120 * (f 1).val ∧ 120 * (f 1).val < 80 * n := by
    rcases h with ⟨_, _, hlo, hhi, _⟩ | ⟨_, _, hlo, hhi, _⟩ <;> exact ⟨by omega, by omega⟩
  have hnd1 : ¬ n ∣ 120 * (f 1).val := by rcases h with h | h <;> exact h.2.2.2.2
  have hnd : ¬ InD n f := fun hD => hnd1 (hD 1)
  have hnd2 : ¬ n ∣ 120 * (f 2).val := by
    intro ⟨k, hk⟩; apply hnd1
    have hk120 : k ≤ 120 := by nlinarith [(f 2).isLt]
    exact ⟨120 - k, by zify [hk120] at hk hsum_n ⊢; linarith⟩
  have h57 : ∀ i : Fin 3, 12 * (f i).val ≠ 5 * n ∧ 12 * (f i).val ≠ 7 * n := by
    intro i; fin_cases i
    · change 12 * (f 0).val ≠ 5 * n ∧ 12 * (f 0).val ≠ 7 * n
      rcases h with ⟨hf0, _⟩ | ⟨hf0, _⟩ <;> exact ⟨by omega, by omega⟩
    · change 12 * (f 1).val ≠ 5 * n ∧ 12 * (f 1).val ≠ 7 * n
      exact ⟨fun h5 => hnd1 ⟨50, by omega⟩, fun h7 => hnd1 ⟨70, by omega⟩⟩
    · change 12 * (f 2).val ≠ 5 * n ∧ 12 * (f 2).val ≠ 7 * n
      exact ⟨fun h5 => hnd2 ⟨50, by omega⟩, fun h7 => hnd2 ⟨70, by omega⟩⟩
  have hs_neg : Real.sin (2 * Real.pi / 3 + θ 1) < 0 := (sin_add_2pi3_lt_zero_ang_iff hn (f 1)).mpr hbd
  have hident := rad_point_ident (θ 1) hs_neg.ne
  dsimp only at hident
  set s := Real.sin (2 * Real.pi / 3 + θ 1)
  set t12 := -Real.sqrt 3 / (2 * s)
  set z : ℂ := ((1 + Real.sqrt 3 * Real.sin (θ 1 - Real.pi / 6) / s : ℝ) : ℂ)
  have ht12_pos : 0 < t12 := by
    dsimp [t12]
    have hrt3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have he2 : eI (θ 2) = eI (-θ 1) := by
    have h1 : θ 2 = -θ 1 + (1 : ℤ) * (2 * Real.pi) := by
      dsimp [θ, ang]
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hsn : ((f 1).val : ℝ) + ((f 2).val : ℝ) = (n : ℝ) := by exact_mod_cast hsum_n
      have h2 : 2 * Real.pi * ((f 2).val : ℝ) / (n : ℝ) + 2 * Real.pi * ((f 1).val : ℝ) / (n : ℝ) =
          2 * Real.pi := by
        rw [← add_div, ← mul_add, add_comm, hsn, mul_div_cancel_right₀ _ hn']
      push_cast; linarith
    rw [h1, eI_add_int_mul_two_pi]
  have hsign := sin_sub_pi6_sign_of_mem hn (f 1) hbd.1 hbd.2
  have hrt3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨⟨fun i => (h57 i).2, z, fun i => ?_⟩, hnd⟩
  apply onOpenClippedRay_of_no_vertex hn i (f i) z (h57 i).1 (h57 i).2
  fin_cases i
  · change ∃ t : ℝ, 0 < t ∧ z = rootPoint 3 0 + (t : ℂ) * (rootPoint 3 0 * rootPoint n (f 0).val)
    rcases h with ⟨hf0, _, h70, _, _⟩ | ⟨hf0, _, _, h70, _⟩
    · have hsn : Real.sin (θ 1 - Real.pi / 6) < 0 := hsign.2.mpr h70
      refine ⟨Real.sqrt 3 * Real.sin (θ 1 - Real.pi / 6) / s,
        div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hrt3 hsn) hs_neg, ?_⟩
      have hr0 : rootPoint 3 0 = 1 := by rw [rootPoint_eq_eI]; simp [eI_zero]
      have hf0e : rootPoint n (f 0).val = 1 := by rw [rootPoint_n_val]; dsimp [ang]; rw [hf0]; simp [eI_zero]
      rw [hr0, hf0e]; simp [z]
    · have hsp : 0 < Real.sin (θ 1 - Real.pi / 6) := hsign.1.mpr h70
      refine ⟨-(Real.sqrt 3 * Real.sin (θ 1 - Real.pi / 6) / s), ?_, ?_⟩
      · have : Real.sqrt 3 * Real.sin (θ 1 - Real.pi / 6) / s < 0 :=
          div_neg_of_pos_of_neg (mul_pos hrt3 hsp) hs_neg
        linarith
      · have hr0 : rootPoint 3 0 = 1 := by rw [rootPoint_eq_eI]; simp [eI_zero]
        have hf0e : rootPoint n (f 0).val = -1 := by
          rw [rootPoint_n_val]
          have : ang n (f 0).val = Real.pi := by
            dsimp [ang]
            have h1 : 2 * ((f 0).val : ℝ) = (n : ℝ) := by exact_mod_cast hf0
            have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
            field_simp [hn']; linarith
          rw [this, eI_pi]
        rw [hr0, hf0e]; simp [z]
  · exact ⟨t12, ht12_pos, by change z = rootPoint 3 1 + (t12 : ℂ) * (rootPoint 3 1 * rootPoint n (f 1).val); rw [rootPoint_n_val]; exact hident.1⟩
  · exact ⟨t12, ht12_pos, by change z = rootPoint 3 2 + (t12 : ℂ) * (rootPoint 3 2 * rootPoint n (f 2).val); rw [rootPoint_n_val, he2]; exact hident.2⟩

private lemma cos_sub_pi6_lt_zero_ang_iff {n : ℕ} (hn : 0 < n) (j : Fin n) :
    Real.cos (ang n j.val - Real.pi / 6) < 0 ↔ 40 * n < 120 * j.val ∧ 120 * j.val < 100 * n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have hj0 : 0 ≤ ang n j.val := by unfold ang; positivity
  have hj2 : ang n j.val < 2 * Real.pi := by
    unfold ang; rw [div_lt_iff₀ hn']; nlinarith [show (j.val : ℝ) < n from Nat.cast_lt.mpr j.isLt]
  have hlo : Real.pi / 2 < ang n j.val - Real.pi / 6 ↔ 40 * n < 120 * j.val := by
    unfold ang
    constructor
    · intro h
      have h1 : 2 * Real.pi / 3 < 2 * Real.pi * (j.val : ℝ) / (n : ℝ) := by linarith
      rw [lt_div_iff₀ hn'] at h1
      have : (n : ℝ) < 3 * (j.val : ℝ) := by nlinarith
      have : n < 3 * j.val := by exact_mod_cast this
      omega
    · intro h
      have : (n : ℝ) < 3 * (j.val : ℝ) := by exact_mod_cast (by omega : n < 3 * j.val)
      have h1 : 2 * Real.pi / 3 < 2 * Real.pi * (j.val : ℝ) / (n : ℝ) := by rw [lt_div_iff₀ hn']; nlinarith
      linarith
  have hhi : ang n j.val - Real.pi / 6 < 3 * Real.pi / 2 ↔ 120 * j.val < 100 * n := by
    unfold ang
    constructor
    · intro h
      have h1 : 2 * Real.pi * (j.val : ℝ) / (n : ℝ) < 5 * Real.pi / 3 := by linarith
      rw [div_lt_iff₀ hn'] at h1
      have : 6 * (j.val : ℝ) < 5 * (n : ℝ) := by nlinarith
      have : 6 * j.val < 5 * n := by exact_mod_cast this
      omega
    · intro h
      have : 6 * (j.val : ℝ) < 5 * (n : ℝ) := by exact_mod_cast (by omega : 6 * j.val < 5 * n)
      have h1 : 2 * Real.pi * (j.val : ℝ) / (n : ℝ) < 5 * Real.pi / 3 := by rw [div_lt_iff₀ hn']; nlinarith
      linarith
  rw [← hlo, ← hhi]
  constructor
  · intro hneg
    constructor
    · by_contra! hle
      have := Real.cos_nonneg_of_mem_Icc (x := ang n j.val - Real.pi / 6) ⟨by linarith, hle⟩
      linarith
    · by_contra! hge
      have h1 : Real.cos (ang n j.val - Real.pi / 6) =
          Real.cos (2 * Real.pi - (ang n j.val - Real.pi / 6)) := (Real.cos_two_pi_sub _).symm
      have := Real.cos_nonneg_of_mem_Icc (x := 2 * Real.pi - (ang n j.val - Real.pi / 6))
        ⟨by linarith, by linarith⟩
      linarith
  · rintro ⟨h1, h2⟩
    exact Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith)

private lemma cos_sub_pi3_sign_of_mem {n : ℕ} (hn : 0 < n) (j : Fin n)
    (hlo : 40 * n < 120 * j.val) (hhi : 120 * j.val < 100 * n) :
    (0 < Real.cos (ang n j.val - Real.pi / 3) ↔ 120 * j.val < 50 * n) ∧
    (Real.cos (ang n j.val - Real.pi / 3) < 0 ↔ 50 * n < 120 * j.val) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 2 * Real.pi / 3 < ang n j.val := by
    unfold ang; rw [lt_div_iff₀ hn']
    have : (n : ℝ) < 3 * (j.val : ℝ) := by exact_mod_cast (by omega : n < 3 * j.val)
    nlinarith
  have h2 : ang n j.val < 5 * Real.pi / 3 := by
    unfold ang; rw [div_lt_iff₀ hn']
    have : 6 * (j.val : ℝ) < 5 * (n : ℝ) := by exact_mod_cast (by omega : 6 * j.val < 5 * n)
    nlinarith
  have hcmp_lt : ang n j.val - Real.pi / 3 < Real.pi / 2 ↔ 120 * j.val < 50 * n := by
    unfold ang
    constructor
    · intro h
      have h' : 2 * Real.pi * (j.val : ℝ) / (n : ℝ) < 5 * Real.pi / 6 := by linarith
      rw [div_lt_iff₀ hn'] at h'
      have : 12 * (j.val : ℝ) < 5 * (n : ℝ) := by nlinarith
      have : 12 * j.val < 5 * n := by exact_mod_cast this
      omega
    · intro h
      have : 12 * (j.val : ℝ) < 5 * (n : ℝ) := by exact_mod_cast (by omega : 12 * j.val < 5 * n)
      have h' : 2 * Real.pi * (j.val : ℝ) / (n : ℝ) < 5 * Real.pi / 6 := by rw [div_lt_iff₀ hn']; nlinarith
      linarith
  have hcmp_gt : Real.pi / 2 < ang n j.val - Real.pi / 3 ↔ 50 * n < 120 * j.val := by
    unfold ang
    constructor
    · intro h
      have h' : 5 * Real.pi / 6 < 2 * Real.pi * (j.val : ℝ) / (n : ℝ) := by linarith
      rw [lt_div_iff₀ hn'] at h'
      have : 5 * (n : ℝ) < 12 * (j.val : ℝ) := by nlinarith
      have : 5 * n < 12 * j.val := by exact_mod_cast this
      omega
    · intro h
      have : 5 * (n : ℝ) < 12 * (j.val : ℝ) := by exact_mod_cast (by omega : 5 * n < 12 * j.val)
      have h' : 5 * Real.pi / 6 < 2 * Real.pi * (j.val : ℝ) / (n : ℝ) := by rw [lt_div_iff₀ hn']; nlinarith
      linarith
  have hpos_iff : 0 < Real.cos (ang n j.val - Real.pi / 3) ↔ ang n j.val - Real.pi / 3 < Real.pi / 2 := by
    constructor
    · intro hpos
      by_contra! hge
      have hle : Real.cos (ang n j.val - Real.pi / 3) ≤ 0 := by
        rcases hge.eq_or_lt with heq | hlt
        · rw [← heq, Real.cos_pi_div_two]
        · exact (Real.cos_neg_of_pi_div_two_lt_of_lt hlt (by linarith)).le
      linarith
    · intro hlt; exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
  have hneg_iff : Real.cos (ang n j.val - Real.pi / 3) < 0 ↔ Real.pi / 2 < ang n j.val - Real.pi / 3 := by
    constructor
    · intro hneg
      by_contra! hle
      have hnn := Real.cos_nonneg_of_mem_Icc (x := ang n j.val - Real.pi / 3) ⟨by linarith, hle⟩
      linarith
    · intro hgt; exact Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith)
  exact ⟨hpos_iff.trans hcmp_lt, hneg_iff.trans hcmp_gt⟩

private lemma orth_point_ident (α : ℝ) :
    let z : ℂ := 1 + (Real.sqrt 3 : ℂ) * eI (2 * α - Real.pi / 2)
    z = rootPoint 3 0 + (Real.sqrt 3 : ℂ) * (rootPoint 3 0 * eI (2 * α - Real.pi / 2)) ∧
    z = rootPoint 3 1 + ((-2 * Real.sqrt 3 * Real.cos (α - Real.pi / 6) : ℝ) : ℂ) * (rootPoint 3 1 * eI α) ∧
    z = rootPoint 3 2 + ((-2 * Real.sqrt 3 * Real.cos (α - Real.pi / 3) : ℝ) : ℂ) * (rootPoint 3 2 * eI (α - Real.pi / 2)) ∧
    z = rootPoint 3 2 + ((2 * Real.sqrt 3 * Real.cos (α - Real.pi / 3) : ℝ) : ℂ) * (rootPoint 3 2 * eI (α + Real.pi / 2)) := by
  intro z
  have hr0 : rootPoint 3 0 = 1 := by rw [rootPoint_eq_eI]; simp [eI_zero]
  have hr1 : rootPoint 3 1 = eI (2 * Real.pi / 3) := by rw [rootPoint_eq_eI]; congr 1; push_cast; ring
  have hr2 : rootPoint 3 2 = eI (4 * Real.pi / 3) := by rw [rootPoint_eq_eI]; congr 1; push_cast; ring
  have h1 : z = rootPoint 3 0 + (Real.sqrt 3 : ℂ) * (rootPoint 3 0 * eI (2 * α - Real.pi / 2)) := by
    rw [hr0, one_mul]
  have h2 : z = rootPoint 3 1 + ((-2 * Real.sqrt 3 * Real.cos (α - Real.pi / 6) : ℝ) : ℂ) * (rootPoint 3 1 * eI α) := by
    have hsub := rootPoint3_sub_self_one
    rw [hr0] at hsub
    have he56 : -eI (5 * Real.pi / 6) = eI (-Real.pi / 6) := by
      rw [show -Real.pi / 6 = 5 * Real.pi / 6 - Real.pi by ring, eI_sub, eI_pi]; ring
    have hsum := eI_add_eI (2 * α - Real.pi / 2) (-Real.pi / 6)
    rw [show (2 * α - Real.pi / 2 - -Real.pi / 6) / 2 = α - Real.pi / 6 by ring,
      show (2 * α - Real.pi / 2 + -Real.pi / 6) / 2 = α - Real.pi / 3 by ring] at hsum
    have hneg : eI (α - Real.pi / 3) = -eI (2 * Real.pi / 3 + α) := by
      rw [show α - Real.pi / 3 = (2 * Real.pi / 3 + α) - Real.pi by ring, eI_sub, eI_pi]; ring
    rw [hneg] at hsum
    rw [hr1, ← eI_add]
    rw [hr1] at hsub
    dsimp [z]; push_cast at hsum ⊢
    linear_combination -hsub + (Real.sqrt 3 : ℂ) * he56 + (Real.sqrt 3 : ℂ) * hsum
  have h3 : z = rootPoint 3 2 + ((-2 * Real.sqrt 3 * Real.cos (α - Real.pi / 3) : ℝ) : ℂ) * (rootPoint 3 2 * eI (α - Real.pi / 2)) := by
    have hsub := rootPoint3_sub_self_two
    rw [hr0] at hsub
    have he76 : -eI (7 * Real.pi / 6) = eI (Real.pi / 6) := by
      rw [show Real.pi / 6 = 7 * Real.pi / 6 - Real.pi by ring, eI_sub, eI_pi]; ring
    have hsum := eI_add_eI (2 * α - Real.pi / 2) (Real.pi / 6)
    rw [show (2 * α - Real.pi / 2 - Real.pi / 6) / 2 = α - Real.pi / 3 by ring,
      show (2 * α - Real.pi / 2 + Real.pi / 6) / 2 = α - Real.pi / 6 by ring] at hsum
    have hneg : eI (α - Real.pi / 6) = -eI (4 * Real.pi / 3 + (α - Real.pi / 2)) := by
      rw [show α - Real.pi / 6 = (4 * Real.pi / 3 + (α - Real.pi / 2)) - Real.pi by ring, eI_sub, eI_pi]; ring
    rw [hneg] at hsum
    rw [hr2, ← eI_add]
    rw [hr2] at hsub
    dsimp [z]; push_cast at hsum ⊢
    linear_combination -hsub + (Real.sqrt 3 : ℂ) * he76 + (Real.sqrt 3 : ℂ) * hsum
  have h4 : z = rootPoint 3 2 + ((2 * Real.sqrt 3 * Real.cos (α - Real.pi / 3) : ℝ) : ℂ) * (rootPoint 3 2 * eI (α + Real.pi / 2)) := by
    have hpi : eI (α + Real.pi / 2) = -eI (α - Real.pi / 2) := by
      rw [show α + Real.pi / 2 = (α - Real.pi / 2) + Real.pi by ring, eI_add, eI_pi]; ring
    rw [hpi]; push_cast at h3 ⊢; linear_combination h3
  exact ⟨h1, h2, h3, h4⟩

private lemma orth0_necessary {n : ℕ} (hn : 0 < n) (f : Fin 3 → Fin n)
    (hT : IsTriple n f) (hnd : ¬ InD n f)
    (hcos12 : Real.cos (ang n (f 1).val - ang n (f 2).val) = 0) :
    IsOrthA0 n f ∨ IsOrthB0 n f := by
  set θ : Fin 3 → ℝ := fun i => ang n (f i).val
  have hcos12' : Real.cos (θ 1 - θ 2) = 0 := hcos12
  have hsin12 : Real.sin (θ 1 - θ 2) = 1 ∨ Real.sin (θ 1 - θ 2) = -1 := by
    have := Real.sin_sq_add_cos_sq (θ 1 - θ 2)
    rw [hcos12'] at this
    exact sq_eq_one_iff.mp (by linarith)
  have he2_cases : eI (θ 2) = eI (θ 1 - Real.pi / 2) ∨ eI (θ 2) = eI (θ 1 + Real.pi / 2) := by
    rcases hsin12 with hs | hs
    · left
      have hd : eI (θ 1 - θ 2) = eI (Real.pi / 2) := by
        apply Complex.ext <;> simp [eI_re, eI_im, hs, hcos12']
      rw [eI_sub, div_eq_iff (eI_ne_zero _)] at hd
      rw [eI_sub, eq_div_iff (eI_ne_zero _)]
      linear_combination hd.symm
    · right
      have hd : eI (θ 1 - θ 2) = eI (-Real.pi / 2) := by
        apply Complex.ext
        · simp [eI_re, hcos12', show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.cos_neg]
        · simp [eI_im, hs, show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.sin_neg]
      rw [eI_sub, div_eq_iff (eI_ne_zero _)] at hd
      rw [eI_add]
      have hinv : eI (-Real.pi / 2) * eI (Real.pi / 2) = 1 := by
        rw [← eI_add, show -Real.pi / 2 + Real.pi / 2 = 0 by ring, eI_zero]
      linear_combination -eI (Real.pi / 2) * hd - eI (θ 2) * hinv
  obtain ⟨_, z, hz⟩ := hT
  obtain ⟨t0, ht0, hz0, _⟩ := hz 0
  obtain ⟨t1, ht1, hz1, _⟩ := hz 1
  obtain ⟨t2, ht2, hz2, _⟩ := hz 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hz0 hz1 hz2
  let φ1 : ℝ := 2 * Real.pi * ((1 : Fin 3).val : ℝ) / 3 + θ 1
  let φ2 : ℝ := 2 * Real.pi * ((2 : Fin 3).val : ℝ) / 3 + θ 2
  have hsin_ne : Real.sin (φ1 - φ2) ≠ 0 := by
    have hdiff : φ1 - φ2 = (θ 1 - θ 2) - 2 * Real.pi / 3 := by dsimp [φ1, φ2]; push_cast; ring
    rw [hdiff, Real.sin_sub, show θ 1 - θ 2 = ang n (f 1).val - ang n (f 2).val from rfl, hcos12,
      show Real.cos (2 * Real.pi / 3) = -1 / 2 by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring]
    rcases hsin12 with hs | hs <;> rw [hs] <;> norm_num
  have hident := orth_point_ident (θ 1)
  dsimp only at hident
  set z0 : ℂ := 1 + (Real.sqrt 3 : ℂ) * eI (2 * θ 1 - Real.pi / 2)
  have hL1 : z0 = rootPoint 3 1 + ((-2 * Real.sqrt 3 * Real.cos (θ 1 - Real.pi / 6) : ℝ) : ℂ) *
      (rootPoint 3 1 * rootPoint n (f 1).val) := by
    rw [rootPoint_n_val]; exact hident.2.1
  have hL2 : ∃ s2 : ℝ, z0 = rootPoint 3 2 + (s2 : ℂ) * (rootPoint 3 2 * rootPoint n (f 2).val) := by
    rcases he2_cases with h | h
    · exact ⟨-2 * Real.sqrt 3 * Real.cos (θ 1 - Real.pi / 3), by rw [rootPoint_n_val, h]; exact hident.2.2.1⟩
    · exact ⟨2 * Real.sqrt 3 * Real.cos (θ 1 - Real.pi / 3), by rw [rootPoint_n_val, h]; exact hident.2.2.2⟩
  obtain ⟨s2, hs2⟩ := hL2
  have hzz0 : z = z0 :=
    line_unique_inter hsin_ne (on_ray_line_eq 1 (f 1) hz1) (on_ray_line_eq 2 (f 2) hz2)
      (on_ray_line_eq 1 (f 1) hL1) (on_ray_line_eq 2 (f 2) hs2)
  have hr0 : rootPoint 3 0 = 1 := by rw [rootPoint_eq_eI]; simp [eI_zero]
  have hrt3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have he0 : eI (θ 0) = eI (2 * θ 1 - Real.pi / 2) := by
    have h0eq : (t0 : ℂ) * eI (θ 0) = (Real.sqrt 3 : ℂ) * eI (2 * θ 1 - Real.pi / 2) := by
      rw [hzz0, hr0, one_mul, rootPoint_n_val] at hz0
      dsimp [z0] at hz0; linear_combination -hz0
    exact ((pos_mul_eI_eq_iff ht0 hrt3).mp h0eq).2
  have hcos16 : Real.cos (θ 1 - Real.pi / 6) < 0 := by
    have hdiff : ((t1 - (-2 * Real.sqrt 3 * Real.cos (θ 1 - Real.pi / 6)) : ℝ) : ℂ) *
        (rootPoint 3 1 * rootPoint n (f 1).val) = 0 := by
      rw [hzz0] at hz1; push_cast at hz1 hL1 ⊢; linear_combination hL1 - hz1
    have hne : rootPoint 3 1 * rootPoint n (f 1).val ≠ 0 := by
      rw [rootPoint_eq_eI, rootPoint_n_val]; exact mul_ne_zero (eI_ne_zero _) (eI_ne_zero _)
    have ht1_eq : t1 = -2 * Real.sqrt 3 * Real.cos (θ 1 - Real.pi / 6) :=
      sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne))
    nlinarith
  have hbd1 := (cos_sub_pi6_lt_zero_ang_iff hn (f 1)).mp hcos16
  have hsign3 := cos_sub_pi3_sign_of_mem hn (f 1) hbd1.1 hbd1.2
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  -- Extract 4 ∣ n and integer congruences for f 0 and f 2
  have h0_mod : (4 : ℤ) * ((f 0).val : ℤ) - 8 * ((f 1).val : ℤ) + (n : ℤ) = 0 ∨
      (4 : ℤ) * ((f 0).val : ℤ) - 8 * ((f 1).val : ℤ) + (n : ℤ) = -4 * (n : ℤ) := by
    obtain ⟨k, hk⟩ := (eI_eq_iff _ _).mp he0
    have h1 : (((f 0).val : ℝ) - 2 * ((f 1).val : ℝ)) / (n : ℝ) + 1 / 4 = (k : ℝ) := by
      apply mul_right_cancel₀ hpi
      calc ((((f 0).val : ℝ) - 2 * ((f 1).val : ℝ)) / (n : ℝ) + 1 / 4) * (2 * Real.pi)
          = θ 0 - (2 * θ 1 - Real.pi / 2) := by dsimp [θ, ang]; ring
        _ = (k : ℝ) * (2 * Real.pi) := hk
    have h2 : 4 * ((f 0).val : ℝ) - 8 * ((f 1).val : ℝ) + (n : ℝ) = 4 * (k : ℝ) * (n : ℝ) := by
      field_simp [hn'] at h1; linarith
    have h2z : 4 * ((f 0).val : ℤ) - 8 * ((f 1).val : ℤ) + (n : ℤ) = 4 * k * (n : ℤ) := by exact_mod_cast h2
    have h0lt : ((f 0).val : ℤ) < (n : ℤ) := Nat.cast_lt.mpr (f 0).isLt
    have h1lo : 40 * (n : ℤ) < 120 * ((f 1).val : ℤ) := by exact_mod_cast hbd1.1
    have h1hi : 120 * ((f 1).val : ℤ) < 100 * (n : ℤ) := by exact_mod_cast hbd1.2
    have hnz : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn
    have hk_cases : k = 0 ∨ k = -1 := by
      have : -2 < k := by nlinarith
      have : k < 1 := by nlinarith
      omega
    rcases hk_cases with rfl | rfl
    · left; linarith
    · right; linarith
  have h4n : 4 ∣ n := by
    have h4z : (4 : ℤ) ∣ (n : ℤ) := by
      rcases h0_mod with h | h
      · exact ⟨2 * ((f 1).val : ℤ) - ((f 0).val : ℤ), by linarith⟩
      · have : 5 * (n : ℤ) = 4 * (2 * ((f 1).val : ℤ) - ((f 0).val : ℤ)) := by linarith
        omega
    exact_mod_cast h4z
  obtain ⟨m, rfl⟩ := h4n
  have hdiv4 : 4 * m / 4 = m := by omega
  have hnd1 : ¬ 4 * m ∣ 120 * (f 1).val := by
    intro ⟨k, hk⟩
    apply hnd
    intro i; fin_cases i
    · change 4 * m ∣ 120 * (f 0).val
      have h120 : (4 * m : ℤ) ∣ 120 * ((f 0).val : ℤ) := by
        have hk' : (120 : ℤ) * ((f 1).val : ℤ) = (4 * m : ℤ) * (k : ℤ) := by exact_mod_cast hk
        rcases h0_mod with h | h
        · exact ⟨2 * (k : ℤ) - 30, by push_cast at h; linarith⟩
        · exact ⟨2 * (k : ℤ) - 150, by push_cast at h; linarith⟩
      exact_mod_cast h120
    · exact ⟨k, hk⟩
    · change 4 * m ∣ 120 * (f 2).val
      have h4diff : (4 * m : ℤ) ∣ 4 * (((f 1).val : ℤ) - ((f 2).val : ℤ)) - (4 * m : ℤ) := by
        have hsq : (eI (2 * (θ 1 - θ 2))) = -1 := by
          rw [show 2 * (θ 1 - θ 2) = (θ 1 - θ 2) + (θ 1 - θ 2) by ring, eI_add]
          rcases hsin12 with hs | hs
          · have : eI (θ 1 - θ 2) = Complex.I := by apply Complex.ext <;> simp [eI_re, eI_im, hs, hcos12']
            rw [this, Complex.I_mul_I]
          · have : eI (θ 1 - θ 2) = -Complex.I := by apply Complex.ext <;> simp [eI_re, eI_im, hs, hcos12']
            rw [this]; simp [Complex.I_mul_I]
        obtain ⟨r, hr⟩ := (eI_eq_neg_one_iff _).mp hsq
        have h1 : (2 * (((f 1).val : ℝ) - ((f 2).val : ℝ)) / (4 * m : ℝ) - 1 / 2) = (r : ℝ) := by
          apply mul_right_cancel₀ hpi
          calc (2 * (((f 1).val : ℝ) - ((f 2).val : ℝ)) / (4 * m : ℝ) - 1 / 2) * (2 * Real.pi)
              = 2 * (θ 1 - θ 2) - Real.pi := by dsimp [θ, ang]; push_cast; ring
            _ = (r : ℝ) * (2 * Real.pi) := hr
        have h2 : 4 * (((f 1).val : ℝ) - ((f 2).val : ℝ)) - (4 * m : ℝ) = 2 * (r : ℝ) * (4 * m : ℝ) := by
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hm0] at h1; linarith
        have h2z : 4 * (((f 1).val : ℤ) - ((f 2).val : ℤ)) - (4 * m : ℤ) = 2 * r * (4 * m : ℤ) := by exact_mod_cast h2
        exact ⟨2 * r, by linarith⟩
      obtain ⟨q, hq⟩ := h4diff
      have h120 : (4 * m : ℤ) ∣ 120 * ((f 2).val : ℤ) := by
        have hk' : (120 : ℤ) * ((f 1).val : ℤ) = (4 * m : ℤ) * (k : ℤ) := by exact_mod_cast hk
        exact ⟨(k : ℤ) - 30 * q - 30, by linarith⟩
      exact_mod_cast h120
  rcases he2_cases with h2a | h2b
  · left
    have hcos13 : Real.cos (θ 1 - Real.pi / 3) < 0 := by
      have hL2a : z0 = rootPoint 3 2 + ((-2 * Real.sqrt 3 * Real.cos (θ 1 - Real.pi / 3) : ℝ) : ℂ) *
          (rootPoint 3 2 * rootPoint (4 * m) (f 2).val) := by
        rw [rootPoint_n_val, h2a]; exact hident.2.2.1
      have hdiff : ((t2 - (-2 * Real.sqrt 3 * Real.cos (θ 1 - Real.pi / 3)) : ℝ) : ℂ) *
          (rootPoint 3 2 * rootPoint (4 * m) (f 2).val) = 0 := by
        rw [hzz0] at hz2; push_cast at hz2 hL2a ⊢; linear_combination hL2a - hz2
      have hne : rootPoint 3 2 * rootPoint (4 * m) (f 2).val ≠ 0 := by
        rw [rootPoint_eq_eI, rootPoint_n_val]; exact mul_ne_zero (eI_ne_zero _) (eI_ne_zero _)
      have ht2_eq : t2 = -2 * Real.sqrt 3 * Real.cos (θ 1 - Real.pi / 3) :=
        sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne))
      nlinarith
    have h50 := hsign3.2.mp hcos13
    have hf2_eq : (f 2).val = (f 1).val - m := by
      obtain ⟨k, hk⟩ := (eI_eq_iff _ _).mp h2a
      have h1 : (((f 2).val : ℝ) - ((f 1).val : ℝ)) / (4 * m : ℝ) + 1 / 4 = (k : ℝ) := by
        apply mul_right_cancel₀ hpi
        calc ((((f 2).val : ℝ) - ((f 1).val : ℝ)) / (4 * m : ℝ) + 1 / 4) * (2 * Real.pi)
            = θ 2 - (θ 1 - Real.pi / 2) := by dsimp [θ, ang]; push_cast; ring
          _ = (k : ℝ) * (2 * Real.pi) := hk
      have h2 : ((f 2).val : ℝ) - ((f 1).val : ℝ) + (m : ℝ) = 4 * (k : ℝ) * (m : ℝ) := by
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hm0] at h1; linarith
      have h2z : ((f 2).val : ℤ) - ((f 1).val : ℤ) + (m : ℤ) = 4 * k * (m : ℤ) := by exact_mod_cast h2
      have h1lt : ((f 1).val : ℤ) < 4 * (m : ℤ) := by exact_mod_cast (f 1).isLt
      have h2lt : ((f 2).val : ℤ) < 4 * (m : ℤ) := by exact_mod_cast (f 2).isLt
      have hk0 : k = 0 := by
        have hm0 : (0 : ℤ) < (m : ℤ) := by omega
        have : -1 < k := by nlinarith
        have : k < 1 := by nlinarith
        omega
      rw [hk0] at h2z; omega
    have hf0_eq : (f 0).val = (2 * (f 1).val - m) % (4 * m) := by
      have h0lt := (f 0).isLt
      rcases h0_mod with h | h <;> push_cast at h
      · have h1 : 2 * (f 1).val - m = (f 0).val := by omega
        rw [h1, Nat.mod_eq_of_lt h0lt]
      · have h1 : 2 * (f 1).val - m = (f 0).val + 4 * m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h0lt]
    exact ⟨⟨m, rfl⟩, h50, hbd1.2, hnd1, by rw [hdiv4]; exact hf2_eq, by rw [hdiv4]; exact hf0_eq⟩
  · right
    have hcos13 : 0 < Real.cos (θ 1 - Real.pi / 3) := by
      have hL2b : z0 = rootPoint 3 2 + ((2 * Real.sqrt 3 * Real.cos (θ 1 - Real.pi / 3) : ℝ) : ℂ) *
          (rootPoint 3 2 * rootPoint (4 * m) (f 2).val) := by
        rw [rootPoint_n_val, h2b]; exact hident.2.2.2
      have hdiff : ((t2 - (2 * Real.sqrt 3 * Real.cos (θ 1 - Real.pi / 3)) : ℝ) : ℂ) *
          (rootPoint 3 2 * rootPoint (4 * m) (f 2).val) = 0 := by
        rw [hzz0] at hz2; push_cast at hz2 hL2b ⊢; linear_combination hL2b - hz2
      have hne : rootPoint 3 2 * rootPoint (4 * m) (f 2).val ≠ 0 := by
        rw [rootPoint_eq_eI, rootPoint_n_val]; exact mul_ne_zero (eI_ne_zero _) (eI_ne_zero _)
      have ht2_eq : t2 = 2 * Real.sqrt 3 * Real.cos (θ 1 - Real.pi / 3) :=
        sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne))
      nlinarith
    have h50 := hsign3.1.mp hcos13
    have hf2_eq : (f 2).val = (f 1).val + m := by
      obtain ⟨k, hk⟩ := (eI_eq_iff _ _).mp h2b
      have h1 : (((f 2).val : ℝ) - ((f 1).val : ℝ)) / (4 * m : ℝ) - 1 / 4 = (k : ℝ) := by
        apply mul_right_cancel₀ hpi
        calc ((((f 2).val : ℝ) - ((f 1).val : ℝ)) / (4 * m : ℝ) - 1 / 4) * (2 * Real.pi)
            = θ 2 - (θ 1 + Real.pi / 2) := by dsimp [θ, ang]; push_cast; ring
          _ = (k : ℝ) * (2 * Real.pi) := hk
      have h2 : ((f 2).val : ℝ) - ((f 1).val : ℝ) - (m : ℝ) = 4 * (k : ℝ) * (m : ℝ) := by
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hm0] at h1; linarith
      have h2z : ((f 2).val : ℤ) - ((f 1).val : ℤ) - (m : ℤ) = 4 * k * (m : ℤ) := by exact_mod_cast h2
      have h1lt : ((f 1).val : ℤ) < 4 * (m : ℤ) := by exact_mod_cast (f 1).isLt
      have h2lt : ((f 2).val : ℤ) < 4 * (m : ℤ) := by exact_mod_cast (f 2).isLt
      have hk0 : k = 0 := by
        have hm0 : (0 : ℤ) < (m : ℤ) := by omega
        have : -1 < k := by nlinarith
        have : k < 1 := by nlinarith
        omega
      rw [hk0] at h2z; omega
    have hf0_eq : (f 0).val = 2 * (f 1).val - m := by
      have h0lt := (f 0).isLt
      rcases h0_mod with h | h <;> push_cast at h <;> omega
    exact ⟨⟨m, rfl⟩, hbd1.1, h50, hnd1, by rw [hdiv4]; exact hf2_eq, by rw [hdiv4]; exact hf0_eq⟩

private lemma orth0_sufficient {n : ℕ} (hn : 0 < n) (f : Fin 3 → Fin n)
    (h : IsOrthA0 n f ∨ IsOrthB0 n f) :
    IsTriple n f ∧ ¬ InD n f := by
  set θ : Fin 3 → ℝ := fun i => ang n (f i).val
  have h4n : 4 ∣ n := by rcases h with h | h <;> exact h.1
  have hnd1 : ¬ n ∣ 120 * (f 1).val := by rcases h with h | h <;> exact h.2.2.2.1
  have hnd : ¬ InD n f := fun hD => hnd1 (hD 1)
  obtain ⟨m, rfl⟩ := h4n
  have hm_pos : 0 < m := by omega
  have hdiv4 : 4 * m / 4 = m := by omega
  have hbd1 : 40 * (4 * m) < 120 * (f 1).val ∧ 120 * (f 1).val < 100 * (4 * m) := by
    rcases h with ⟨_, hlo, hhi, _⟩ | ⟨_, hlo, hhi, _⟩ <;> exact ⟨by omega, by omega⟩
  have hnd2 : ¬ 4 * m ∣ 120 * (f 2).val := by
    intro ⟨k, hk⟩; apply hnd1
    rcases h with ⟨_, _, _, _, hf2, _⟩ | ⟨_, _, _, _, hf2, _⟩
    · rw [hdiv4] at hf2
      have hle : m ≤ (f 1).val := by omega
      exact ⟨k + 30, by zify [hle] at hk hf2 ⊢; linarith⟩
    · rw [hdiv4] at hf2
      have hk30 : 30 ≤ k := by nlinarith
      exact ⟨k - 30, by zify [hk30] at hk hf2 ⊢; linarith⟩
  have hnd0_12 : 12 * (f 0).val ≠ 5 * (4 * m) ∧ 12 * (f 0).val ≠ 7 * (4 * m) := by
    -- If 12 * f0 ∈ {20m, 28m}, then 120 * f0 ∈ {200m, 280m}, wait: 120 * f0 = 240 * f1 - 120m (mod 480m),
    -- so 240 * f1 ≡ 320m or 400m (mod 480m) ⇒ 2 * 120 * f1 ≡ 80*(4m) or 100*(4m) (mod 120*(4m)),
    -- wait: 120 * f0 = 200m ⇒ 60 * f0 = 100m ⇒ 3 * f0 = 5m, and 2*f1 - m = f0 or f0 + 4m ⇒ 6*f1 = 8m or 20m ⇒ 120*f1 = 160m = 40*(4m) or 400m = 100*(4m), contradicting hbd1!
    -- Similarly 12 * f0 = 28m ⇒ 3*f0 = 7m ⇒ 6*f1 = 10m or 22m ⇒ 120*f1 = 200m = 50*(4m) or 440m = 110*(4m), contradicting ¬ 4m ∣ 120*f1!
    rcases h with ⟨_, _, _, _, _, hf0⟩ | ⟨_, _, _, _, _, hf0⟩
    · rw [hdiv4] at hf0
      have hcase : (f 0).val = 2 * (f 1).val - m ∨ (f 0).val + 4 * m = 2 * (f 1).val - m := by
        have hlt : 2 * (f 1).val - m < 2 * (4 * m) := by omega
        by_cases hlt1 : 2 * (f 1).val - m < 4 * m
        · left; rw [hf0, Nat.mod_eq_of_lt hlt1]
        · right
          have hsub : (2 * (f 1).val - m) % (4 * m) = 2 * (f 1).val - m - 4 * m := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hf0, hsub]; omega
      constructor <;> intro heq <;> rcases hcase with hc | hc <;> omega
    · rw [hdiv4] at hf0
      constructor <;> intro heq <;> omega
  have h57 : ∀ i : Fin 3, 12 * (f i).val ≠ 5 * (4 * m) ∧ 12 * (f i).val ≠ 7 * (4 * m) := by
    intro i; fin_cases i
    · exact hnd0_12
    · change 12 * (f 1).val ≠ 5 * (4 * m) ∧ 12 * (f 1).val ≠ 7 * (4 * m)
      exact ⟨fun h5 => hnd1 ⟨50, by omega⟩, fun h7 => hnd1 ⟨70, by omega⟩⟩
    · change 12 * (f 2).val ≠ 5 * (4 * m) ∧ 12 * (f 2).val ≠ 7 * (4 * m)
      exact ⟨fun h5 => hnd2 ⟨50, by omega⟩, fun h7 => hnd2 ⟨70, by omega⟩⟩
  have hcos16 : Real.cos (θ 1 - Real.pi / 6) < 0 := (cos_sub_pi6_lt_zero_ang_iff hn (f 1)).mpr hbd1
  have hsign3 := cos_sub_pi3_sign_of_mem hn (f 1) hbd1.1 hbd1.2
  have hident := orth_point_ident (θ 1)
  dsimp only at hident
  set z : ℂ := 1 + (Real.sqrt 3 : ℂ) * eI (2 * θ 1 - Real.pi / 2)
  have hrt3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have he0 : eI (θ 0) = eI (2 * θ 1 - Real.pi / 2) := by
    have hcase : ((f 0).val : ℤ) = 2 * ((f 1).val : ℤ) - (m : ℤ) ∨
        ((f 0).val : ℤ) = 2 * ((f 1).val : ℤ) - (m : ℤ) - 4 * (m : ℤ) := by
      rcases h with ⟨_, _, _, _, _, hf0⟩ | ⟨_, _, _, _, _, hf0⟩
      · rw [hdiv4] at hf0
        by_cases hlt1 : 2 * (f 1).val - m < 4 * m
        · left; rw [hf0, Nat.mod_eq_of_lt hlt1]; omega
        · right
          have hsub : (2 * (f 1).val - m) % (4 * m) = 2 * (f 1).val - m - 4 * m := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hf0, hsub]; omega
      · rw [hdiv4] at hf0; left; omega
    rcases hcase with hc | hc
    · congr 1; dsimp [θ, ang]
      have hcr : ((f 0).val : ℝ) = 2 * ((f 1).val : ℝ) - (m : ℝ) := by exact_mod_cast hc
      rw [hcr]; push_cast; field_simp [hm0]; ring
    · have h1 : θ 0 = (2 * θ 1 - Real.pi / 2) + (-1 : ℤ) * (2 * Real.pi) := by
        dsimp [θ, ang]
        have hcr : ((f 0).val : ℝ) = 2 * ((f 1).val : ℝ) - (m : ℝ) - 4 * (m : ℝ) := by exact_mod_cast hc
        rw [hcr]; push_cast; field_simp [hm0]; ring
      rw [h1, eI_add_int_mul_two_pi]
  refine ⟨⟨fun i => (h57 i).2, z, fun i => ?_⟩, hnd⟩
  apply onOpenClippedRay_of_no_vertex hn i (f i) z (h57 i).1 (h57 i).2
  fin_cases i
  · refine ⟨Real.sqrt 3, hrt3, ?_⟩
    change z = rootPoint 3 0 + (Real.sqrt 3 : ℂ) * (rootPoint 3 0 * rootPoint (4 * m) (f 0).val)
    rw [rootPoint_n_val, he0]; exact hident.1
  · refine ⟨-2 * Real.sqrt 3 * Real.cos (θ 1 - Real.pi / 6), by nlinarith, ?_⟩
    change z = rootPoint 3 1 + ((-2 * Real.sqrt 3 * Real.cos (θ 1 - Real.pi / 6) : ℝ) : ℂ) *
      (rootPoint 3 1 * rootPoint (4 * m) (f 1).val)
    rw [rootPoint_n_val]; exact hident.2.1
  · rcases h with ⟨_, h50, _, _, hf2, _⟩ | ⟨_, _, h50, _, hf2, _⟩
    · rw [hdiv4] at hf2
      have hcos13 : Real.cos (θ 1 - Real.pi / 3) < 0 := hsign3.2.mpr h50
      have he2 : eI (θ 2) = eI (θ 1 - Real.pi / 2) := by
        congr 1; dsimp [θ, ang]
        have hcr : ((f 2).val : ℝ) = ((f 1).val : ℝ) - (m : ℝ) := by
          have hle : m ≤ (f 1).val := by omega
          have : ((f 2).val : ℤ) = ((f 1).val : ℤ) - (m : ℤ) := by omega
          exact_mod_cast this
        rw [hcr]; push_cast; field_simp [hm0]; ring
      refine ⟨-2 * Real.sqrt 3 * Real.cos (θ 1 - Real.pi / 3), by nlinarith, ?_⟩
      change z = rootPoint 3 2 + ((-2 * Real.sqrt 3 * Real.cos (θ 1 - Real.pi / 3) : ℝ) : ℂ) *
        (rootPoint 3 2 * rootPoint (4 * m) (f 2).val)
      rw [rootPoint_n_val, he2]; exact hident.2.2.1
    · rw [hdiv4] at hf2
      have hcos13 : 0 < Real.cos (θ 1 - Real.pi / 3) := hsign3.1.mpr h50
      have he2 : eI (θ 2) = eI (θ 1 + Real.pi / 2) := by
        congr 1; dsimp [θ, ang]
        have hcr : ((f 2).val : ℝ) = ((f 1).val : ℝ) + (m : ℝ) := by exact_mod_cast hf2
        rw [hcr]; push_cast; field_simp [hm0]; ring
      refine ⟨2 * Real.sqrt 3 * Real.cos (θ 1 - Real.pi / 3), by nlinarith, ?_⟩
      change z = rootPoint 3 2 + ((2 * Real.sqrt 3 * Real.cos (θ 1 - Real.pi / 3) : ℝ) : ℂ) *
        (rootPoint 3 2 * rootPoint (4 * m) (f 2).val)
      rw [rootPoint_n_val, he2]; exact hident.2.2.2

private def InFam (idx : Fin 15) (n : ℕ) (f : Fin 3 → Fin n) : Prop :=
  match idx.val with
  | 0 => IsRadOut0 n f
  | 1 => IsRadOut0 n (rotF f)
  | 2 => IsRadOut0 n (rotF (rotF f))
  | 3 => IsRadIn0 n f
  | 4 => IsRadIn0 n (rotF f)
  | 5 => IsRadIn0 n (rotF (rotF f))
  | 6 => IsOrthA0 n f
  | 7 => IsOrthA0 n (rotF f)
  | 8 => IsOrthA0 n (rotF (rotF f))
  | 9 => IsOrthB0 n f
  | 10 => IsOrthB0 n (rotF f)
  | 11 => IsOrthB0 n (rotF (rotF f))
  | 12 => IsCirc1 n f
  | 13 => IsCirc2 n f
  | _ => IsCirc3 n f

private lemma classify_nonD {n : ℕ} (hn : 0 < n) (f : Fin 3 → Fin n) :
    (IsTriple n f ∧ ¬ InD n f) ↔ ∃ idx : Fin 15, InFam idx n f := by
  have hsinB_case : ∀ g : Fin 3 → Fin n, IsTriple n g → ¬ InD n g →
      Real.sin (ang n (g 1).val + ang n (g 2).val - ang n (g 0).val) = 0 →
      IsRadOut0 n g ∨ IsRadIn0 n g ∨ IsOrthA0 n g ∨ IsOrthB0 n g := by
    intro g hTg hndg hsinB
    have hsum := concurrent_imp_sin_sum_zero hTg.2
    dsimp only at hsum
    have hAC : Real.sin (ang n (g 0).val + ang n (g 1).val - ang n (g 2).val) +
        Real.sin (ang n (g 2).val + ang n (g 0).val - ang n (g 1).val) = 0 := by linarith
    have hfac : 2 * Real.sin (ang n (g 0).val) * Real.cos (ang n (g 1).val - ang n (g 2).val) = 0 := by
      have h := Real.sin_add_sin (ang n (g 0).val + ang n (g 1).val - ang n (g 2).val)
        (ang n (g 2).val + ang n (g 0).val - ang n (g 1).val)
      rw [hAC] at h
      have ha : (ang n (g 0).val + ang n (g 1).val - ang n (g 2).val +
          (ang n (g 2).val + ang n (g 0).val - ang n (g 1).val)) / 2 = ang n (g 0).val := by ring
      have hb : (ang n (g 0).val + ang n (g 1).val - ang n (g 2).val -
          (ang n (g 2).val + ang n (g 0).val - ang n (g 1).val)) / 2 =
          ang n (g 1).val - ang n (g 2).val := by ring
      rw [ha, hb] at h; linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hs0 : Real.sin (ang n (g 0).val) = 0 := (mul_eq_zero.mp h1).resolve_left two_ne_zero
      rcases rad0_necessary hn g hTg hndg hsinB hs0 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases orth0_necessary hn g hTg hndg h2 with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  constructor
  · rintro ⟨hT, hnd⟩
    have hsum := concurrent_imp_sin_sum_zero hT.2
    rcases sin_sum_classification hn f hsum with hD | hcases
    · exact absurd hD hnd
    · dsimp only at hcases
      have hT1 : IsTriple n (rotF f) := (isTriple_rotF f).mpr hT
      have hnd1 : ¬ InD n (rotF f) := mt (inD_rotF f).mp hnd
      have hT2 : IsTriple n (rotF (rotF f)) := (isTriple_rotF (rotF f)).mpr hT1
      have hnd2 : ¬ InD n (rotF (rotF f)) := mt (inD_rotF (rotF f)).mp hnd1
      have hr10 : rotF f 0 = f 2 := rfl
      have hr11 : rotF f 1 = f 0 := rfl
      have hr12 : rotF f 2 = f 1 := rfl
      have hr20 : rotF (rotF f) 0 = f 1 := rfl
      have hr21 : rotF (rotF f) 1 = f 2 := rfl
      have hr22 : rotF (rotF f) 2 = f 0 := rfl
      rcases hcases with hA | hB | hC | hCirc | h3c1 | h3c2 | h3c3
      · rcases hsinB_case (rotF f) hT1 hnd1 (by rw [hr10, hr11, hr12]; exact hA) with h | h | h | h
        · refine ⟨⟨1, by decide⟩, ?_⟩; exact h
        · refine ⟨⟨4, by decide⟩, ?_⟩; exact h
        · refine ⟨⟨7, by decide⟩, ?_⟩; exact h
        · refine ⟨⟨10, by decide⟩, ?_⟩; exact h
      · rcases hsinB_case f hT hnd hB with h | h | h | h
        · refine ⟨⟨0, by decide⟩, ?_⟩; exact h
        · refine ⟨⟨3, by decide⟩, ?_⟩; exact h
        · refine ⟨⟨6, by decide⟩, ?_⟩; exact h
        · refine ⟨⟨9, by decide⟩, ?_⟩; exact h
      · rcases hsinB_case (rotF (rotF f)) hT2 hnd2 (by rw [hr20, hr21, hr22]; exact hC) with h | h | h | h
        · refine ⟨⟨2, by decide⟩, ?_⟩; exact h
        · refine ⟨⟨5, by decide⟩, ?_⟩; exact h
        · refine ⟨⟨8, by decide⟩, ?_⟩; exact h
        · refine ⟨⟨11, by decide⟩, ?_⟩; exact h
      · rcases circ_necessary hn f hT hnd hCirc with h | h | h
        · refine ⟨⟨12, by decide⟩, ?_⟩; exact h
        · refine ⟨⟨13, by decide⟩, ?_⟩; exact h
        · refine ⟨⟨14, by decide⟩, ?_⟩; exact h
      · exfalso; exact subcase3c_impossible hn (rotF f) hT1 (by
          dsimp only; rw [hr10, hr11, hr12]; linear_combination h3c1)
      · exfalso; exact subcase3c_impossible hn f hT h3c2
      · exfalso; exact subcase3c_impossible hn (rotF (rotF f)) hT2 (by
          dsimp only; rw [hr20, hr21, hr22]; linear_combination h3c3)
  · rintro ⟨idx, hidx⟩
    fin_cases idx <;> dsimp [InFam] at hidx
    · exact rad0_sufficient hn f (Or.inl hidx)
    · have h := rad0_sufficient hn (rotF f) (Or.inl hidx)
      exact ⟨(isTriple_rotF f).mp h.1, mt (inD_rotF f).mpr h.2⟩
    · have h := rad0_sufficient hn (rotF (rotF f)) (Or.inl hidx)
      exact ⟨(isTriple_rotF f).mp ((isTriple_rotF (rotF f)).mp h.1),
        mt (inD_rotF f).mpr (mt (inD_rotF (rotF f)).mpr h.2)⟩
    · exact rad0_sufficient hn f (Or.inr hidx)
    · have h := rad0_sufficient hn (rotF f) (Or.inr hidx)
      exact ⟨(isTriple_rotF f).mp h.1, mt (inD_rotF f).mpr h.2⟩
    · have h := rad0_sufficient hn (rotF (rotF f)) (Or.inr hidx)
      exact ⟨(isTriple_rotF f).mp ((isTriple_rotF (rotF f)).mp h.1),
        mt (inD_rotF f).mpr (mt (inD_rotF (rotF f)).mpr h.2)⟩
    · exact orth0_sufficient hn f (Or.inl hidx)
    · have h := orth0_sufficient hn (rotF f) (Or.inl hidx)
      exact ⟨(isTriple_rotF f).mp h.1, mt (inD_rotF f).mpr h.2⟩
    · have h := orth0_sufficient hn (rotF (rotF f)) (Or.inl hidx)
      exact ⟨(isTriple_rotF f).mp ((isTriple_rotF (rotF f)).mp h.1),
        mt (inD_rotF f).mpr (mt (inD_rotF (rotF f)).mpr h.2)⟩
    · exact orth0_sufficient hn f (Or.inr hidx)
    · have h := orth0_sufficient hn (rotF f) (Or.inr hidx)
      exact ⟨(isTriple_rotF f).mp h.1, mt (inD_rotF f).mpr h.2⟩
    · have h := orth0_sufficient hn (rotF (rotF f)) (Or.inr hidx)
      exact ⟨(isTriple_rotF f).mp ((isTriple_rotF (rotF f)).mp h.1),
        mt (inD_rotF f).mpr (mt (inD_rotF (rotF f)).mpr h.2)⟩
    · exact circ_sufficient hn f (Or.inl hidx)
    · exact circ_sufficient hn f (Or.inr (Or.inl hidx))
    · exact circ_sufficient hn f (Or.inr (Or.inr hidx))

/- Part 4: Disjointness, D(n) invariance, open-interval increments, and main theorem -/

private lemma inFam_disjoint {n : ℕ} (hn : 0 < n) (f : Fin 3 → Fin n)
    {i j : Fin 15} (hi : InFam i n f) (hj : InFam j n f) : i = j := by
  have hrad_sig : ∀ g : Fin 3 → Fin n, (IsRadOut0 n g ∨ IsRadIn0 n g) →
      ((g 0).val = 0 ∨ 2 * (g 0).val = n) ∧ ¬ n ∣ 120 * (g 1).val ∧ ¬ n ∣ 120 * (g 2).val := by
    intro g hg
    have hsum : (g 1).val + (g 2).val = n := by rcases hg with h | h <;> exact h.2.1
    have hnd1 : ¬ n ∣ 120 * (g 1).val := by rcases hg with h | h <;> exact h.2.2.2.2
    have hnd2 : ¬ n ∣ 120 * (g 2).val := by
      intro ⟨k, hk⟩; apply hnd1
      have hk120 : k ≤ 120 := by nlinarith [(g 2).isLt]
      exact ⟨120 - k, by zify [hk120] at hk hsum ⊢; linarith⟩
    refine ⟨?_, hnd1, hnd2⟩
    rcases hg with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have horth_sig : ∀ g : Fin 3 → Fin n, (IsOrthA0 n g ∨ IsOrthB0 n g) →
      (∀ k : Fin 3, (g k).val ≠ 0 ∧ 2 * (g k).val ≠ n) ∧
      (∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (4 : ℤ) * (((g 1).val : ℤ) - ((g 2).val : ℤ)) = s * (n : ℤ)) ∧
      ((4 : ℤ) * (((g 0).val : ℤ) - 2 * ((g 1).val : ℤ)) = -(n : ℤ) ∨
        (4 : ℤ) * (((g 0).val : ℤ) - 2 * ((g 1).val : ℤ)) = -5 * (n : ℤ)) ∧
      ¬ n ∣ 120 * (g 1).val := by
    intro g hg
    have h4n : 4 ∣ n := by rcases hg with h | h <;> exact h.1
    obtain ⟨m, rfl⟩ := h4n
    have hdiv4 : 4 * m / 4 = m := by omega
    have hnd1 : ¬ 4 * m ∣ 120 * (g 1).val := by rcases hg with h | h <;> exact h.2.2.2.1
    have hbd1 : 40 * (4 * m) < 120 * (g 1).val ∧ 120 * (g 1).val < 100 * (4 * m) := by
      rcases hg with ⟨_, hlo, hhi, _⟩ | ⟨_, hlo, hhi, _⟩ <;> exact ⟨by omega, by omega⟩
    have hdiff : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (4 : ℤ) * (((g 1).val : ℤ) - ((g 2).val : ℤ)) = s * ((4 * m : ℕ) : ℤ) := by
      rcases hg with ⟨_, _, _, _, hg2, _⟩ | ⟨_, _, _, _, hg2, _⟩
      · rw [hdiv4] at hg2; exact ⟨1, Or.inl rfl, by omega⟩
      · rw [hdiv4] at hg2; exact ⟨-1, Or.inr rfl, by omega⟩
    have h0eq : (4 : ℤ) * (((g 0).val : ℤ) - 2 * ((g 1).val : ℤ)) = -((4 * m : ℕ) : ℤ) ∨
        (4 : ℤ) * (((g 0).val : ℤ) - 2 * ((g 1).val : ℤ)) = -5 * ((4 * m : ℕ) : ℤ) := by
      rcases hg with ⟨_, _, _, _, _, hg0⟩ | ⟨_, _, _, _, _, hg0⟩
      · rw [hdiv4] at hg0
        by_cases hlt1 : 2 * (g 1).val - m < 4 * m
        · left; rw [hg0, Nat.mod_eq_of_lt hlt1]; omega
        · right
          have hsub : (2 * (g 1).val - m) % (4 * m) = 2 * (g 1).val - m - 4 * m := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hg0, hsub]; omega
      · rw [hdiv4] at hg0; left; omega
    have hno02 : ∀ k : Fin 3, (g k).val ≠ 0 ∧ 2 * (g k).val ≠ 4 * m := by
      intro k; fin_cases k
      · change (g 0).val ≠ 0 ∧ 2 * (g 0).val ≠ 4 * m
        constructor <;> intro h0 <;> rcases h0eq with he | he
        · exact hnd1 ⟨15, by omega⟩
        · exact hnd1 ⟨75, by omega⟩
        · exact hnd1 ⟨45, by omega⟩
        · exact hnd1 ⟨105, by omega⟩
      · change (g 1).val ≠ 0 ∧ 2 * (g 1).val ≠ 4 * m
        exact ⟨by omega, fun h => hnd1 ⟨60, by omega⟩⟩
      · change (g 2).val ≠ 0 ∧ 2 * (g 2).val ≠ 4 * m
        rcases hdiff with ⟨s, hs, hsd⟩
        rcases hs with rfl | rfl
        · exact ⟨fun h => hnd1 ⟨30, by omega⟩, fun h => hnd1 ⟨90, by omega⟩⟩
        · exact ⟨by omega, fun h => hnd1 ⟨30, by omega⟩⟩
    exact ⟨hno02, hdiff, h0eq, hnd1⟩
  have hcirc_sig : ∀ g : Fin 3 → Fin n, (IsCirc1 n g ∨ IsCirc2 n g ∨ IsCirc3 n g) →
      (∀ k : Fin 3, (g k).val ≠ 0 ∧ 2 * (g k).val ≠ n) ∧
      (∀ k : Fin 3, (6 : ℤ) * (((g (k + 1)).val : ℤ) - ((g k).val : ℤ)) = 2 * (n : ℤ) ∨
        (6 : ℤ) * (((g (k + 1)).val : ℤ) - ((g k).val : ℤ)) = -(n : ℤ)) := by
    intro g hg
    have h6n : 6 ∣ n := by rcases hg with h | h | h <;> exact h.1
    obtain ⟨m, rfl⟩ := h6n
    have hdiv3 : 6 * m / 3 = 2 * m := by omega
    have hdiv6 : 6 * m / 6 = m := by omega
    have hnd0 : ¬ 6 * m ∣ 120 * (g 0).val := by rcases hg with h | h | h <;> exact h.2.2.2.1
    constructor
    · intro k; fin_cases k
      · change (g 0).val ≠ 0 ∧ 2 * (g 0).val ≠ 6 * m
        exact ⟨fun h => hnd0 ⟨0, by omega⟩, fun h => hnd0 ⟨60, by omega⟩⟩
      · change (g 1).val ≠ 0 ∧ 2 * (g 1).val ≠ 6 * m
        rcases hg with ⟨_, hlo, hhi, _, hg1, _⟩ | ⟨_, hlo, hhi, _, hg1, _⟩ | ⟨_, hlo, hhi, _, hg1, _⟩
        · rw [hdiv3] at hg1; exact ⟨by omega, fun h => hnd0 ⟨20, by omega⟩⟩
        · rw [hdiv6] at hg1; exact ⟨by omega, fun h => hnd0 ⟨80, by omega⟩⟩
        · rw [hdiv6] at hg1; exact ⟨by omega, fun h => hnd0 ⟨80, by omega⟩⟩
      · change (g 2).val ≠ 0 ∧ 2 * (g 2).val ≠ 6 * m
        rcases hg with ⟨_, hlo, hhi, _, _, hg2⟩ | ⟨_, hlo, hhi, _, _, hg2⟩ | ⟨_, hlo, hhi, _, _, hg2⟩
        · rw [hdiv6] at hg2; exact ⟨by omega, fun h => hnd0 ⟨40, by omega⟩⟩
        · rw [hdiv6] at hg2; exact ⟨by omega, fun h => hnd0 ⟨40, by omega⟩⟩
        · rw [hdiv3] at hg2; exact ⟨by omega, fun h => hnd0 ⟨100, by omega⟩⟩
    · intro k; fin_cases k
      · change (6 : ℤ) * (((g 1).val : ℤ) - ((g 0).val : ℤ)) = 2 * ((6 * m : ℕ) : ℤ) ∨
          (6 : ℤ) * (((g 1).val : ℤ) - ((g 0).val : ℤ)) = -((6 * m : ℕ) : ℤ)
        rcases hg with ⟨_, _, _, _, hg1, _⟩ | ⟨_, _, _, _, hg1, _⟩ | ⟨_, _, _, _, hg1, _⟩
        · rw [hdiv3] at hg1; left; omega
        · rw [hdiv6] at hg1; right; omega
        · rw [hdiv6] at hg1; right; omega
      · change (6 : ℤ) * (((g 2).val : ℤ) - ((g 1).val : ℤ)) = 2 * ((6 * m : ℕ) : ℤ) ∨
          (6 : ℤ) * (((g 2).val : ℤ) - ((g 1).val : ℤ)) = -((6 * m : ℕ) : ℤ)
        rcases hg with ⟨_, _, _, _, hg1, hg2⟩ | ⟨_, _, _, _, hg1, hg2⟩ | ⟨_, _, _, _, hg1, hg2⟩
        · rw [hdiv3] at hg1; rw [hdiv6] at hg2; right; omega
        · rw [hdiv6] at hg1 hg2; left; omega
        · rw [hdiv6] at hg1; rw [hdiv3] at hg2; right; omega
      · change (6 : ℤ) * (((g 0).val : ℤ) - ((g 2).val : ℤ)) = 2 * ((6 * m : ℕ) : ℤ) ∨
          (6 : ℤ) * (((g 0).val : ℤ) - ((g 2).val : ℤ)) = -((6 * m : ℕ) : ℤ)
        rcases hg with ⟨_, _, _, _, _, hg2⟩ | ⟨_, _, _, _, _, hg2⟩ | ⟨_, _, _, _, _, hg2⟩
        · rw [hdiv6] at hg2; right; omega
        · rw [hdiv6] at hg2; right; omega
        · rw [hdiv3] at hg2; left; omega
  have horth_rot_disj : ∀ g : Fin 3 → Fin n,
      (IsOrthA0 n g ∨ IsOrthB0 n g) → (IsOrthA0 n (rotF g) ∨ IsOrthB0 n (rotF g)) → False := by
    intro g hg1 hg2
    obtain ⟨_, _, h0eq, hnd1⟩ := horth_sig g hg1
    obtain ⟨_, ⟨s, hs, hsd⟩, _, _⟩ := horth_sig (rotF g) hg2
    change (4 : ℤ) * (((g 0).val : ℤ) - ((g 1).val : ℤ)) = s * (n : ℤ) at hsd
    have h4g1 : (4 : ℤ) * ((g 1).val : ℤ) = (s + 1) * (n : ℤ) ∨
        (4 : ℤ) * ((g 1).val : ℤ) = (s + 5) * (n : ℤ) := by
      rcases h0eq with h | h
      · left; linarith
      · right; linarith
    rcases hs with rfl | rfl <;> rcases h4g1 with h | h
    · exact hnd1 ⟨60, by omega⟩
    · exact hnd1 ⟨180, by omega⟩
    · exact hnd1 ⟨0, by omega⟩
    · exact hnd1 ⟨120, by omega⟩
  have horth_circ_disj : ∀ g : Fin 3 → Fin n,
      (IsOrthA0 n g ∨ IsOrthB0 n g) → (IsCirc1 n g ∨ IsCirc2 n g ∨ IsCirc3 n g) → False := by
    intro g hg hc
    obtain ⟨_, ⟨s, hs, hsd⟩, _, _⟩ := horth_sig g hg
    obtain ⟨_, hcd⟩ := hcirc_sig g hc
    have hc1 := hcd 1
    change (6 : ℤ) * (((g 2).val : ℤ) - ((g 1).val : ℤ)) = 2 * (n : ℤ) ∨
      (6 : ℤ) * (((g 2).val : ℤ) - ((g 1).val : ℤ)) = -(n : ℤ) at hc1
    rcases hs with rfl | rfl <;> rcases hc1 with h | h <;> omega
  have hcirc_rot : ∀ g : Fin 3 → Fin n, (IsCirc1 n g ∨ IsCirc2 n g ∨ IsCirc3 n g) →
      ∀ k : Fin 3, (6 : ℤ) * (((g (k + 1)).val : ℤ) - ((g k).val : ℤ)) = 2 * (n : ℤ) ∨
        (6 : ℤ) * (((g (k + 1)).val : ℤ) - ((g k).val : ℤ)) = -(n : ℤ) :=
    fun g hg => (hcirc_sig g hg).2
  have hrot_cancel : ∀ g : Fin 3 → Fin n, rotF (rotF (rotF g)) = g := fun g => by
    ext k; fin_cases k <;> rfl
  have hrad_no_orth : ∀ g : Fin 3 → Fin n, (IsRadOut0 n g ∨ IsRadIn0 n g) →
      (∀ k : Fin 3, (g k).val ≠ 0 ∧ 2 * (g k).val ≠ n) → False := by
    intro g hr hno
    rcases (hrad_sig g hr).1 with h0 | h2
    · exact (hno 0).1 h0
    · exact (hno 0).2 h2
  have hrad_diff_rot : ∀ g : Fin 3 → Fin n,
      (IsRadOut0 n g ∨ IsRadIn0 n g) → (IsRadOut0 n (rotF g) ∨ IsRadIn0 n (rotF g)) → False := by
    intro g h1 h2
    have s1 := hrad_sig g h1
    have s2 := hrad_sig (rotF g) h2
    rcases s2.1 with h0 | h0
    · exact s1.2.2 ⟨0, by change (g 2).val = 0 at h0; omega⟩
    · exact s1.2.2 ⟨60, by change 2 * (g 2).val = n at h0; omega⟩
  -- Now finish all pairs (i, j) cleanly by group!
  let grp : Fin 15 → Fin 3 := fun x =>
    if x.val < 6 then 0 else if x.val < 12 then 1 else 2
  have hgrp_eq : grp i = grp j := by
    have hno_O : ∀ x : Fin 15, grp x = 1 → InFam x n f → ∀ k : Fin 3, (f k).val ≠ 0 ∧ 2 * (f k).val ≠ n := by
      intro x hx hfx
      have hcases : x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 := by
        fin_cases x <;> simp [grp] at hx ⊢
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (horth_sig f (Or.inl hfx)).1
      · intro k; simpa [rotF] using (horth_sig (rotF f) (Or.inl hfx)).1 (k + 1)
      · intro k
        have hk2 : (k + 2 : Fin 3) - 1 - 1 = k := by fin_cases k <;> decide
        simpa [rotF, hk2] using (horth_sig (rotF (rotF f)) (Or.inl hfx)).1 (k + 2)
      · exact (horth_sig f (Or.inr hfx)).1
      · intro k; simpa [rotF] using (horth_sig (rotF f) (Or.inr hfx)).1 (k + 1)
      · intro k
        have hk2 : (k + 2 : Fin 3) - 1 - 1 = k := by fin_cases k <;> decide
        simpa [rotF, hk2] using (horth_sig (rotF (rotF f)) (Or.inr hfx)).1 (k + 2)
    have hno_C : ∀ x : Fin 15, grp x = 2 → InFam x n f →
        (∀ k : Fin 3, (f k).val ≠ 0 ∧ 2 * (f k).val ≠ n) ∧
        (IsCirc1 n f ∨ IsCirc2 n f ∨ IsCirc3 n f) := by
      intro x hx hfx
      have hcases : x = 12 ∨ x = 13 ∨ x = 14 := by fin_cases x <;> simp [grp] at hx ⊢
      rcases hcases with rfl | rfl | rfl
      · exact ⟨(hcirc_sig f (Or.inl hfx)).1, Or.inl hfx⟩
      · exact ⟨(hcirc_sig f (Or.inr (Or.inl hfx))).1, Or.inr (Or.inl hfx)⟩
      · exact ⟨(hcirc_sig f (Or.inr (Or.inr hfx))).1, Or.inr (Or.inr hfx)⟩
    have hR_vs_no : ∀ x : Fin 15, grp x = 0 → InFam x n f →
        (∀ k : Fin 3, (f k).val ≠ 0 ∧ 2 * (f k).val ≠ n) → False := by
      intro x hx hfx hno
      have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
        fin_cases x <;> simp [grp] at hx ⊢
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hrad_no_orth f (Or.inl hfx) hno
      · exact hrad_no_orth (rotF f) (Or.inl hfx) (fun k => hno (k - 1))
      · exact hrad_no_orth (rotF (rotF f)) (Or.inl hfx) (fun k => hno (k - 1 - 1))
      · exact hrad_no_orth f (Or.inr hfx) hno
      · exact hrad_no_orth (rotF f) (Or.inr hfx) (fun k => hno (k - 1))
      · exact hrad_no_orth (rotF (rotF f)) (Or.inr hfx) (fun k => hno (k - 1 - 1))
    have hO_vs_C : ∀ x : Fin 15, grp x = 1 → InFam x n f →
        (IsCirc1 n f ∨ IsCirc2 n f ∨ IsCirc3 n f) → False := by
      intro x hx hfx hc
      have hcases : x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 := by
        fin_cases x <;> simp [grp] at hx ⊢
      have hcd := hcirc_rot f hc
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact horth_circ_disj f (Or.inl hfx) hc
      · obtain ⟨_, ⟨s, hs, hsd⟩, _, _⟩ := horth_sig (rotF f) (Or.inl hfx)
        change (4 : ℤ) * (((f 0).val : ℤ) - ((f 1).val : ℤ)) = s * (n : ℤ) at hsd
        have h0 := hcd 0
        change (6 : ℤ) * (((f 1).val : ℤ) - ((f 0).val : ℤ)) = 2 * (n : ℤ) ∨
          (6 : ℤ) * (((f 1).val : ℤ) - ((f 0).val : ℤ)) = -(n : ℤ) at h0
        rcases hs with rfl | rfl <;> rcases h0 with h | h <;> omega
      · obtain ⟨_, ⟨s, hs, hsd⟩, _, _⟩ := horth_sig (rotF (rotF f)) (Or.inl hfx)
        change (4 : ℤ) * (((f 2).val : ℤ) - ((f 0).val : ℤ)) = s * (n : ℤ) at hsd
        have h2 := hcd 2
        change (6 : ℤ) * (((f 0).val : ℤ) - ((f 2).val : ℤ)) = 2 * (n : ℤ) ∨
          (6 : ℤ) * (((f 0).val : ℤ) - ((f 2).val : ℤ)) = -(n : ℤ) at h2
        rcases hs with rfl | rfl <;> rcases h2 with h | h <;> omega
      · exact horth_circ_disj f (Or.inr hfx) hc
      · obtain ⟨_, ⟨s, hs, hsd⟩, _, _⟩ := horth_sig (rotF f) (Or.inr hfx)
        change (4 : ℤ) * (((f 0).val : ℤ) - ((f 1).val : ℤ)) = s * (n : ℤ) at hsd
        have h0 := hcd 0
        change (6 : ℤ) * (((f 1).val : ℤ) - ((f 0).val : ℤ)) = 2 * (n : ℤ) ∨
          (6 : ℤ) * (((f 1).val : ℤ) - ((f 0).val : ℤ)) = -(n : ℤ) at h0
        rcases hs with rfl | rfl <;> rcases h0 with h | h <;> omega
      · obtain ⟨_, ⟨s, hs, hsd⟩, _, _⟩ := horth_sig (rotF (rotF f)) (Or.inr hfx)
        change (4 : ℤ) * (((f 2).val : ℤ) - ((f 0).val : ℤ)) = s * (n : ℤ) at hsd
        have h2 := hcd 2
        change (6 : ℤ) * (((f 0).val : ℤ) - ((f 2).val : ℤ)) = 2 * (n : ℤ) ∨
          (6 : ℤ) * (((f 0).val : ℤ) - ((f 2).val : ℤ)) = -(n : ℤ) at h2
        rcases hs with rfl | rfl <;> rcases h2 with h | h <;> omega
    by_contra hne
    have hg3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    rcases hg3 (grp i) with hgi | hgi | hgi <;> rcases hg3 (grp j) with hgj | hgj | hgj
    · exact hne (hgi.trans hgj.symm)
    · exact hR_vs_no i hgi hi (hno_O j hgj hj)
    · exact hR_vs_no i hgi hi (hno_C j hgj hj).1
    · exact hR_vs_no j hgj hj (hno_O i hgi hi)
    · exact hne (hgi.trans hgj.symm)
    · exact hO_vs_C i hgi hi (hno_C j hgj hj).2
    · exact hR_vs_no j hgj hj (hno_C i hgi hi).1
    · exact hO_vs_C j hgj hj (hno_C i hgi hi).2
    · exact hne (hgi.trans hgj.symm)
  -- Same group: check within Group 0 (Rad), Group 1 (Orth), Group 2 (Circ)
  have hg3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  have hfin3_step : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1 := by decide
  let rotPow : Fin 3 → (Fin 3 → Fin n) → (Fin 3 → Fin n) := fun r g =>
    match r.val with
    | 0 => g
    | 1 => rotF g
    | _ => rotF (rotF g)
  have hrot_step : ∀ r : Fin 3, rotF (rotPow r f) = rotPow (r + 1) f := by
    intro r; fin_cases r
    · rfl
    · rfl
    · exact hrot_cancel f
  rcases hg3 (grp i) with hgi | hgi | hgi
  · have hgj : grp j = 0 := hgrp_eq.symm.trans hgi
    have hi6 : i.val < 6 := by
      dsimp [grp] at hgi; split_ifs at hgi with h1 h2
      · exact h1
      · simp at hgi
      · simp at hgi
    have hj6 : j.val < 6 := by
      dsimp [grp] at hgj; split_ifs at hgj with h1 h2
      · exact h1
      · simp at hgj
      · simp at hgj
    have hrad_of : ∀ x : Fin 15, x.val < 6 → InFam x n f →
        (IsRadOut0 n (rotPow ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩ f) ∨
          IsRadIn0 n (rotPow ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩ f)) ∧
        (x.val < 3 → IsRadOut0 n (rotPow ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩ f)) ∧
        (3 ≤ x.val → IsRadIn0 n (rotPow ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩ f)) := by
      intro x hx hfx
      fin_cases x
      · exact ⟨Or.inl hfx, fun _ => hfx, fun h => absurd h (by decide)⟩
      · exact ⟨Or.inl hfx, fun _ => hfx, fun h => absurd h (by decide)⟩
      · exact ⟨Or.inl hfx, fun _ => hfx, fun h => absurd h (by decide)⟩
      · exact ⟨Or.inr hfx, fun h => absurd h (by decide), fun _ => hfx⟩
      · exact ⟨Or.inr hfx, fun h => absurd h (by decide), fun _ => hfx⟩
      · exact ⟨Or.inr hfx, fun h => absurd h (by decide), fun _ => hfx⟩
      all_goals exact absurd hx (by decide)
    let ri : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
    let rj : Fin 3 := ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩
    have hri : (IsRadOut0 n (rotPow ri f) ∨ IsRadIn0 n (rotPow ri f)) ∧
        (i.val < 3 → IsRadOut0 n (rotPow ri f)) ∧ (3 ≤ i.val → IsRadIn0 n (rotPow ri f)) :=
      hrad_of i hi6 hi
    have hrj : (IsRadOut0 n (rotPow rj f) ∨ IsRadIn0 n (rotPow rj f)) ∧
        (j.val < 3 → IsRadOut0 n (rotPow rj f)) ∧ (3 ≤ j.val → IsRadIn0 n (rotPow rj f)) :=
      hrad_of j hj6 hj
    by_cases hreq : ri = rj
    · have hmod : i.val % 3 = j.val % 3 := congrArg Fin.val hreq
      by_cases hij : (i.val < 3 ∧ j.val < 3) ∨ (3 ≤ i.val ∧ 3 ≤ j.val)
      · apply Fin.ext; omega
      · exfalso
        rw [hreq] at hri
        rcases lt_or_ge i.val 3 with hi3 | hi3
        · have hj3 : 3 ≤ j.val := by omega
          have ho := hri.2.1 hi3; have hn' := hrj.2.2 hj3
          dsimp [IsRadOut0, IsRadIn0] at ho hn'; omega
        · have hj3 : j.val < 3 := by omega
          have hn' := hri.2.2 hi3; have ho := hrj.2.1 hj3
          dsimp [IsRadOut0, IsRadIn0] at ho hn'; omega
    · exfalso
      rcases hfin3_step ri rj hreq with hstep | hstep
      · exact hrad_diff_rot (rotPow ri f) hri.1 (by rw [hrot_step, ← hstep]; exact hrj.1)
      · exact hrad_diff_rot (rotPow rj f) hrj.1 (by rw [hrot_step, ← hstep]; exact hri.1)
  · have hgj : grp j = 1 := hgrp_eq.symm.trans hgi
    have hi6 : 6 ≤ i.val ∧ i.val < 12 := by
      dsimp [grp] at hgi; split_ifs at hgi with h1 h2
      · simp at hgi
      · exact ⟨by omega, h2⟩
      · simp at hgi
    have hj6 : 6 ≤ j.val ∧ j.val < 12 := by
      dsimp [grp] at hgj; split_ifs at hgj with h1 h2
      · simp at hgj
      · exact ⟨by omega, h2⟩
      · simp at hgj
    have horth_of : ∀ x : Fin 15, 6 ≤ x.val → x.val < 12 → InFam x n f →
        (IsOrthA0 n (rotPow ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩ f) ∨
          IsOrthB0 n (rotPow ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩ f)) ∧
        (x.val < 9 → IsOrthA0 n (rotPow ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩ f)) ∧
        (9 ≤ x.val → IsOrthB0 n (rotPow ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩ f)) := by
      intro x hx1 hx2 hfx
      fin_cases x
      · exact absurd hx1 (by decide)
      · exact absurd hx1 (by decide)
      · exact absurd hx1 (by decide)
      · exact absurd hx1 (by decide)
      · exact absurd hx1 (by decide)
      · exact absurd hx1 (by decide)
      · exact ⟨Or.inl hfx, fun _ => hfx, fun h => absurd h (by decide)⟩
      · exact ⟨Or.inl hfx, fun _ => hfx, fun h => absurd h (by decide)⟩
      · exact ⟨Or.inl hfx, fun _ => hfx, fun h => absurd h (by decide)⟩
      · exact ⟨Or.inr hfx, fun h => absurd h (by decide), fun _ => hfx⟩
      · exact ⟨Or.inr hfx, fun h => absurd h (by decide), fun _ => hfx⟩
      · exact ⟨Or.inr hfx, fun h => absurd h (by decide), fun _ => hfx⟩
      · exact absurd hx2 (by decide)
      · exact absurd hx2 (by decide)
      · exact absurd hx2 (by decide)
    let ri : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
    let rj : Fin 3 := ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩
    have hri : (IsOrthA0 n (rotPow ri f) ∨ IsOrthB0 n (rotPow ri f)) ∧
        (i.val < 9 → IsOrthA0 n (rotPow ri f)) ∧ (9 ≤ i.val → IsOrthB0 n (rotPow ri f)) :=
      horth_of i hi6.1 hi6.2 hi
    have hrj : (IsOrthA0 n (rotPow rj f) ∨ IsOrthB0 n (rotPow rj f)) ∧
        (j.val < 9 → IsOrthA0 n (rotPow rj f)) ∧ (9 ≤ j.val → IsOrthB0 n (rotPow rj f)) :=
      horth_of j hj6.1 hj6.2 hj
    by_cases hreq : ri = rj
    · have hmod : i.val % 3 = j.val % 3 := congrArg Fin.val hreq
      by_cases hij : (i.val < 9 ∧ j.val < 9) ∨ (9 ≤ i.val ∧ 9 ≤ j.val)
      · apply Fin.ext; omega
      · exfalso
        rw [hreq] at hri
        rcases lt_or_ge i.val 9 with hi9 | hi9
        · have hj9 : 9 ≤ j.val := by omega
          have ha := hri.2.1 hi9; have hb := hrj.2.2 hj9
          dsimp [IsOrthA0, IsOrthB0] at ha hb; omega
        · have hj9 : j.val < 9 := by omega
          have hb := hri.2.2 hi9; have ha := hrj.2.1 hj9
          dsimp [IsOrthA0, IsOrthB0] at ha hb; omega
    · exfalso
      rcases hfin3_step ri rj hreq with hstep | hstep
      · exact horth_rot_disj (rotPow ri f) hri.1 (by rw [hrot_step, ← hstep]; exact hrj.1)
      · exact horth_rot_disj (rotPow rj f) hrj.1 (by rw [hrot_step, ← hstep]; exact hri.1)
  · have hgj : grp j = 2 := hgrp_eq.symm.trans hgi
    have hi_c : i = 12 ∨ i = 13 ∨ i = 14 := by
      have hi12 : 12 ≤ i.val := by
        dsimp [grp] at hgi; split_ifs at hgi with h1 h2
        · simp at hgi
        · simp at hgi
        · omega
      have hvals : i.val = 12 ∨ i.val = 13 ∨ i.val = 14 := by omega
      rcases hvals with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    have hj_c : j = 12 ∨ j = 13 ∨ j = 14 := by
      have hj12 : 12 ≤ j.val := by
        dsimp [grp] at hgj; split_ifs at hgj with h1 h2
        · simp at hgj
        · simp at hgj
        · omega
      have hvals : j.val = 12 ∨ j.val = 13 ∨ j.val = 14 := by omega
      rcases hvals with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases hi_c with rfl | rfl | rfl <;> rcases hj_c with rfl | rfl | rfl
    · rfl
    · exfalso; change IsCirc1 n f at hi; change IsCirc2 n f at hj; dsimp [IsCirc1, IsCirc2] at hi hj; omega
    · exfalso; change IsCirc1 n f at hi; change IsCirc3 n f at hj; dsimp [IsCirc1, IsCirc3] at hi hj; omega
    · exfalso; change IsCirc2 n f at hi; change IsCirc1 n f at hj; dsimp [IsCirc2, IsCirc1] at hi hj; omega
    · rfl
    · exfalso; change IsCirc2 n f at hi; change IsCirc3 n f at hj; dsimp [IsCirc2, IsCirc3] at hi hj; omega
    · exfalso; change IsCirc3 n f at hi; change IsCirc1 n f at hj; dsimp [IsCirc3, IsCirc1] at hi hj; omega
    · exfalso; change IsCirc3 n f at hi; change IsCirc2 n f at hj; dsimp [IsCirc3, IsCirc2] at hi hj; omega
    · rfl

private lemma card_D_shift {n : ℕ} (hn : 0 < n) :
    Nat.card {f : Fin 3 → Fin (n + 120) // IsTriple (n + 120) f ∧ InD (n + 120) f} =
      Nat.card {f : Fin 3 → Fin n // IsTriple n f ∧ InD n f} := by
  symm
  have hangle : ∀ (m₁ m₂ j₁ j₂ : ℕ), 0 < m₁ → 0 < m₂ → j₁ * m₂ = j₂ * m₁ →
      rootPoint m₁ j₁ = rootPoint m₂ j₂ := by
    intro m₁ m₂ j₁ j₂ hm1 hm2 hmul
    rw [rootPoint_eq_eI, rootPoint_eq_eI]; congr 1
    have h1 : (j₁ : ℝ) * (m₂ : ℝ) = (j₂ : ℝ) * (m₁ : ℝ) := by exact_mod_cast hmul
    have hm1' : (m₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm1.ne'
    have hm2' : (m₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm2.ne'
    rw [div_eq_div_iff hm1' hm2']; linear_combination 2 * Real.pi * h1
  let toFun : {f : Fin 3 → Fin n // IsTriple n f ∧ InD n f} →
      {f : Fin 3 → Fin (n + 120) // IsTriple (n + 120) f ∧ InD (n + 120) f} := fun ⟨f, hT, hD⟩ =>
    ⟨fun i => ⟨(f i).val + 120 * (f i).val / n, by
        have hlt := (f i).isLt
        have hklt : 120 * (f i).val / n < 120 := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
        omega⟩,
      by
        have hmul : ∀ i : Fin 3, ((f i).val + 120 * (f i).val / n) * n = (f i).val * (n + 120) := fun i => by
          have hd := Nat.mul_div_cancel' (hD i)
          have h1 : 120 * (f i).val = n * (120 * (f i).val / n) := hd.symm
          linarith
        have hdiv : ∀ i : Fin 3, 120 * ((f i).val + 120 * (f i).val / n) =
            (n + 120) * (120 * (f i).val / n) := fun i => by
          have hd := Nat.mul_div_cancel' (hD i)
          linarith
        refine ⟨⟨fun i h7 => hT.1 i (by
            have hm := hmul i; nlinarith), ?_⟩, fun i => ⟨120 * (f i).val / n, hdiv i⟩⟩
        obtain ⟨z, hz⟩ := hT.2
        refine ⟨z, fun i => ?_⟩
        have hrp : rootPoint (n + 120) ((f i).val + 120 * (f i).val / n) = rootPoint n (f i).val :=
          hangle (n + 120) n _ _ (by omega) hn (hmul i)
        obtain ⟨t, ht, hzt, hclip⟩ := hz i
        exact ⟨t, ht, by simpa [hrp] using hzt, fun k hki u hu hku => hclip k hki u hu (by simpa [hrp] using hku)⟩⟩
  let invFun : {f : Fin 3 → Fin (n + 120) // IsTriple (n + 120) f ∧ InD (n + 120) f} →
      {f : Fin 3 → Fin n // IsTriple n f ∧ InD n f} := fun ⟨g, hT, hD⟩ =>
    ⟨fun i => ⟨(g i).val - 120 * (g i).val / (n + 120), by
        have hd := Nat.mul_div_cancel' (hD i)
        have hlt := (g i).isLt
        have hklt : 120 * (g i).val / (n + 120) < 120 :=
          (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
        have hle : 120 * (g i).val / (n + 120) ≤ (g i).val := by nlinarith
        have h120 : 120 * ((g i).val - 120 * (g i).val / (n + 120)) = n * (120 * (g i).val / (n + 120)) := by
          zify [hle]; linarith
        nlinarith⟩,
      by
        have hle : ∀ i : Fin 3, 120 * (g i).val / (n + 120) ≤ (g i).val := fun i => by
          have hd := Nat.mul_div_cancel' (hD i); nlinarith
        have hdiv : ∀ i : Fin 3, 120 * ((g i).val - 120 * (g i).val / (n + 120)) =
            n * (120 * (g i).val / (n + 120)) := fun i => by
          have hd := Nat.mul_div_cancel' (hD i); zify [hle i]; linarith
        have hmul : ∀ i : Fin 3, ((g i).val - 120 * (g i).val / (n + 120)) * (n + 120) = (g i).val * n := fun i => by
          have hd := Nat.mul_div_cancel' (hD i); zify [hle i]; linarith
        refine ⟨⟨fun i h7 => hT.1 i (by have hm := hmul i; nlinarith), ?_⟩,
          fun i => ⟨120 * (g i).val / (n + 120), hdiv i⟩⟩
        obtain ⟨z, hz⟩ := hT.2
        refine ⟨z, fun i => ?_⟩
        have hrp : rootPoint n ((g i).val - 120 * (g i).val / (n + 120)) = rootPoint (n + 120) (g i).val :=
          hangle n (n + 120) _ _ hn (by omega) (hmul i)
        obtain ⟨t, ht, hzt, hclip⟩ := hz i
        exact ⟨t, ht, by simpa [hrp] using hzt, fun k hki u hu hku => hclip k hki u hu (by simpa [hrp] using hku)⟩⟩
  apply Nat.card_congr
  refine ⟨toFun, invFun, ?_, ?_⟩
  · rintro ⟨f, hT, hD⟩
    apply Subtype.ext; ext i
    dsimp [toFun, invFun]
    have hdiv : 120 * ((f i).val + 120 * (f i).val / n) = (n + 120) * (120 * (f i).val / n) := by
      have hd := Nat.mul_div_cancel' (hD i); linarith
    rw [hdiv, Nat.mul_div_cancel_left _ (by omega)]
    omega
  · rintro ⟨g, hT, hD⟩
    apply Subtype.ext; ext i
    dsimp [toFun, invFun]
    have hle : 120 * (g i).val / (n + 120) ≤ (g i).val := by
      have hd := Nat.mul_div_cancel' (hD i); nlinarith
    have hdiv : 120 * ((g i).val - 120 * (g i).val / (n + 120)) = n * (120 * (g i).val / (n + 120)) := by
      have hd := Nat.mul_div_cancel' (hD i); zify [hle]; linarith
    rw [hdiv, Nat.mul_div_cancel_left _ hn]
    omega

private lemma card_open_interval_ndiv_shift {n p q : ℕ} (hn : 0 < n) (hpq : p < q) (hq : q ≤ 120) :
    Nat.card {j : Fin (n + 120) // p * (n + 120) < 120 * j.val ∧ 120 * j.val < q * (n + 120) ∧ ¬ (n + 120) ∣ 120 * j.val} =
      Nat.card {j : Fin n // p * n < 120 * j.val ∧ 120 * j.val < q * n ∧ ¬ n ∣ 120 * j.val} + (q - p) := by
  have hcard_eq : ∀ m : ℕ, 0 < m →
      Nat.card {j : Fin m // p * m < 120 * j.val ∧ 120 * j.val < q * m ∧ ¬ m ∣ 120 * j.val} +
        ((Finset.Ioo p q).filter (fun k => 120 ∣ m * k)).card =
        (q * m - 1) / 120 + 1 - ((p * m) / 120 + 1) := by
    intro m hm
    let allS : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => p * m < 120 * j.val ∧ 120 * j.val < q * m)
    let ndivS : Finset (Fin m) := allS.filter (fun j : Fin m => ¬ m ∣ 120 * j.val)
    let divS : Finset (Fin m) := allS.filter (fun j : Fin m => m ∣ 120 * j.val)
    have hndiv_card : Nat.card {j : Fin m // p * m < 120 * j.val ∧ 120 * j.val < q * m ∧ ¬ m ∣ 120 * j.val} = ndivS.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext j; simp [ndivS, allS, and_assoc]
    have hsplit : divS.card + ndivS.card = allS.card := by
      have hdisj : Disjoint divS ndivS := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [divS, ndivS, Finset.mem_filter] at h1 h2
        exact h2.2 h1.2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext j
      simp only [Finset.mem_union, divS, ndivS, Finset.mem_filter]
      tauto
    have hdiv_card : divS.card = ((Finset.Ioo p q).filter (fun k => 120 ∣ m * k)).card := by
      refine Finset.card_bij (fun j _ => 120 * j.val / m) ?_ ?_ ?_
      · intro j hj
        simp only [divS, allS, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rcases hj with ⟨⟨hlo, hhi⟩, hd⟩
        have hmul := Nat.mul_div_cancel' hd
        rw [Finset.mem_filter, Finset.mem_Ioo]
        exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨j.val, by linarith⟩⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [divS, allS, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        have h1 := Nat.mul_div_cancel' hj₁.2
        have h2 := Nat.mul_div_cancel' hj₂.2
        apply Fin.ext; nlinarith
      · intro k hk
        rw [Finset.mem_filter, Finset.mem_Ioo] at hk
        rcases hk with ⟨⟨hpk, hkq⟩, ⟨j, hj⟩⟩
        have hjlt : j < m := by nlinarith
        refine ⟨⟨j, hjlt⟩, ?_, ?_⟩
        · simp only [divS, allS, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨k, by linarith⟩⟩
        · have : 120 * j = m * k := hj.symm
          rw [this, Nat.mul_div_cancel_left _ hm]
    have hall_card : allS.card = (q * m - 1) / 120 + 1 - ((p * m) / 120 + 1) := by
      have him : allS.image Fin.val = Finset.Icc ((p * m) / 120 + 1) ((q * m - 1) / 120) := by
        ext x
        simp only [Finset.mem_image, allS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
        constructor
        · rintro ⟨j, ⟨hlo, hhi⟩, rfl⟩
          have h1 : p * m / 120 < j.val := (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by omega)
          have h2 : j.val ≤ (q * m - 1) / 120 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by
            have hqm : 1 ≤ q * m := by nlinarith
            omega)
          omega
        · rintro ⟨hlo, hhi⟩
          have hqm : 1 ≤ q * m := by nlinarith
          have h1 : p * m < 120 * x := by
            have := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 120)).mp (by omega : p * m / 120 < x)
            omega
          have h2 : 120 * x < q * m := by
            have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 120)).mp hhi
            omega
          have hxm : x < m := by nlinarith
          exact ⟨⟨x, hxm⟩, ⟨h1, h2⟩, rfl⟩
      have hinj : Set.InjOn Fin.val (allS : Set (Fin m)) := fun a _ b _ h => Fin.ext h
      rw [← Finset.card_image_of_injOn hinj, him, Nat.card_Icc]
    rw [hndiv_card, ← hdiv_card, add_comm, hsplit, hall_card]
  have h1 := hcard_eq n hn
  have h2 := hcard_eq (n + 120) (by omega)
  have hdiv_eq : ((Finset.Ioo p q).filter (fun k => 120 ∣ (n + 120) * k)).card =
      ((Finset.Ioo p q).filter (fun k => 120 ∣ n * k)).card := by
    congr 1; ext k; simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    rw [add_mul, Nat.dvd_add_left ⟨k, by ring⟩]
  have hlo_shift : p * (n + 120) / 120 = p * n / 120 + p := by
    rw [mul_add, Nat.add_mul_div_right _ _ (by norm_num : 0 < 120)]
  have hhi_shift : (q * (n + 120) - 1) / 120 = (q * n - 1) / 120 + q := by
    have hqm : 1 ≤ q * n := by nlinarith
    have hqm' : 1 ≤ q * (n + 120) := by nlinarith
    have hsub : q * (n + 120) - 1 = (q * n - 1) + q * 120 := by zify [hqm, hqm']; ring
    rw [hsub, Nat.add_mul_div_right _ _ (by norm_num : 0 < 120)]
  have hle : p * n / 120 ≤ (q * n - 1) / 120 := by
    apply Nat.div_le_div_right
    have hqm : 1 ≤ q * n := by nlinarith
    have : p + 1 ≤ q := hpq
    zify [hqm]; nlinarith
  rw [hdiv_eq, hlo_shift, hhi_shift] at h2
  omega

private abbrev OpenIntNDiv (n p q : ℕ) :=
  {j : Fin n // p * n < 120 * j.val ∧ 120 * j.val < q * n ∧ ¬ n ∣ 120 * j.val}

private lemma card_rotF_pred {n : ℕ} (P : (Fin 3 → Fin n) → Prop) :
    Nat.card {f : Fin 3 → Fin n // P (rotF f)} = Nat.card {f : Fin 3 → Fin n // P f} := by
  have hrot3 : ∀ f : Fin 3 → Fin n, rotF (rotF (rotF f)) = f := fun f => by
    ext i; fin_cases i <;> rfl
  apply Nat.card_congr
  refine ⟨fun ⟨f, hf⟩ => ⟨rotF f, hf⟩, fun ⟨g, hg⟩ => ⟨rotF (rotF g), by rw [hrot3]; exact hg⟩, ?_, ?_⟩
  · rintro ⟨f, _⟩; apply Subtype.ext; exact hrot3 f
  · rintro ⟨g, _⟩; apply Subtype.ext; exact hrot3 g

private def mk3 {α : Type*} (a b c : α) : Fin 3 → α := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | _ => c

private lemma mk3_0 {α : Type*} (a b c : α) : mk3 a b c 0 = a := rfl
private lemma mk3_1 {α : Type*} (a b c : α) : mk3 a b c 1 = b := rfl
private lemma mk3_2 {α : Type*} (a b c : α) : mk3 a b c 2 = c := rfl

private lemma card_radOut0 {n : ℕ} (hn : 0 < n) :
    Nat.card {f : Fin 3 → Fin n // IsRadOut0 n f} = Nat.card (OpenIntNDiv n 70 80) := by
  apply Nat.card_congr
  refine ⟨fun ⟨f, hf⟩ => ⟨f 1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2⟩,
    fun ⟨j, hlo, hhi, hnd⟩ => ⟨mk3 ⟨0, hn⟩ j ⟨n - j.val, by omega⟩,
      ⟨rfl, by have := j.isLt; rw [mk3_1, mk3_2]; dsimp; omega, hlo, hhi, hnd⟩⟩, ?_, ?_⟩
  · rintro ⟨f, hf0, hsum, _, _, _⟩
    apply Subtype.ext; funext i; fin_cases i <;> apply Fin.ext
    · change 0 = (f 0).val; exact hf0.symm
    · rfl
    · change n - (f 1).val = (f 2).val; omega
  · rintro ⟨j, _, _, _⟩; rfl

private lemma card_radIn0 {n : ℕ} (hn : 0 < n) :
    Nat.card {f : Fin 3 → Fin n // IsRadIn0 n f} =
      if 2 ∣ n then Nat.card (OpenIntNDiv n 20 70) else 0 := by
  split_ifs with h2
  · obtain ⟨m, rfl⟩ := h2
    apply Nat.card_congr
    refine ⟨fun ⟨f, hf⟩ => ⟨f 1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2⟩,
      fun ⟨j, hlo, hhi, hnd⟩ => ⟨mk3 ⟨m, by omega⟩ j ⟨2 * m - j.val, by omega⟩,
        ⟨rfl, by have := j.isLt; rw [mk3_1, mk3_2]; dsimp; omega, hlo, hhi, hnd⟩⟩, ?_, ?_⟩
    · rintro ⟨f, hf0, hsum, _, _, _⟩
      apply Subtype.ext; funext i; fin_cases i <;> apply Fin.ext
      · change m = (f 0).val; omega
      · rfl
      · change 2 * m - (f 1).val = (f 2).val; omega
    · rintro ⟨j, _, _, _⟩; rfl
  · classical
    have : IsEmpty {f : Fin 3 → Fin n // IsRadIn0 n f} :=
      ⟨fun ⟨f, hf0, _⟩ => h2 ⟨(f 0).val, hf0.symm⟩⟩
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero

private lemma card_orthA0 {n : ℕ} (hn : 0 < n) :
    Nat.card {f : Fin 3 → Fin n // IsOrthA0 n f} =
      if 4 ∣ n then Nat.card (OpenIntNDiv n 50 100) else 0 := by
  split_ifs with h4
  · obtain ⟨m, rfl⟩ := h4
    have hdiv4 : 4 * m / 4 = m := by omega
    apply Nat.card_congr
    refine ⟨fun ⟨f, hf⟩ => ⟨f 1, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩,
      fun ⟨j, hlo, hhi, hnd⟩ =>
        ⟨mk3 ⟨(2 * j.val - m) % (4 * m), Nat.mod_lt _ hn⟩ j ⟨j.val - m, by have := j.isLt; omega⟩,
          ⟨⟨m, rfl⟩, hlo, hhi, hnd, by rw [mk3_2, mk3_1, hdiv4], by rw [mk3_0, mk3_1, hdiv4]⟩⟩, ?_, ?_⟩
    · rintro ⟨f, _, _, _, _, hf2, hf0⟩
      rw [hdiv4] at hf2 hf0
      apply Subtype.ext; funext i; fin_cases i <;> apply Fin.ext <;> dsimp [mk3]
      · exact hf0.symm
      · rfl
      · exact hf2.symm
    · rintro ⟨j, _, _, _⟩; rfl
  · classical
    have : IsEmpty {f : Fin 3 → Fin n // IsOrthA0 n f} := ⟨fun ⟨_, h, _⟩ => h4 h⟩
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero

private lemma card_orthB0 {n : ℕ} (hn : 0 < n) :
    Nat.card {f : Fin 3 → Fin n // IsOrthB0 n f} =
      if 4 ∣ n then Nat.card (OpenIntNDiv n 40 50) else 0 := by
  split_ifs with h4
  · obtain ⟨m, rfl⟩ := h4
    have hdiv4 : 4 * m / 4 = m := by omega
    apply Nat.card_congr
    refine ⟨fun ⟨f, hf⟩ => ⟨f 1, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩,
      fun ⟨j, hlo, hhi, hnd⟩ =>
        ⟨mk3 ⟨2 * j.val - m, by omega⟩ j ⟨j.val + m, by omega⟩,
          ⟨⟨m, rfl⟩, hlo, hhi, hnd, by rw [mk3_2, mk3_1, hdiv4], by rw [mk3_0, mk3_1, hdiv4]⟩⟩, ?_, ?_⟩
    · rintro ⟨f, _, _, _, _, hf2, hf0⟩
      rw [hdiv4] at hf2 hf0
      apply Subtype.ext; funext i; fin_cases i <;> apply Fin.ext <;> dsimp [mk3]
      · exact hf0.symm
      · rfl
      · exact hf2.symm
    · rintro ⟨j, _, _, _⟩; rfl
  · classical
    have : IsEmpty {f : Fin 3 → Fin n // IsOrthB0 n f} := ⟨fun ⟨_, h, _⟩ => h4 h⟩
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero

private lemma card_circ1 {n : ℕ} (hn : 0 < n) :
    Nat.card {f : Fin 3 → Fin n // IsCirc1 n f} =
      if 6 ∣ n then Nat.card (OpenIntNDiv n 30 50) else 0 := by
  split_ifs with h6
  · obtain ⟨m, rfl⟩ := h6
    have hdiv3 : 6 * m / 3 = 2 * m := by omega
    have hdiv6 : 6 * m / 6 = m := by omega
    apply Nat.card_congr
    refine ⟨fun ⟨f, hf⟩ => ⟨f 0, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩,
      fun ⟨j, hlo, hhi, hnd⟩ =>
        ⟨mk3 j ⟨j.val + 2 * m, by omega⟩ ⟨j.val + m, by omega⟩,
          ⟨⟨m, rfl⟩, hlo, hhi, hnd, by rw [mk3_1, mk3_0, hdiv3], by rw [mk3_2, mk3_0, hdiv6]⟩⟩, ?_, ?_⟩
    · rintro ⟨f, _, _, _, _, hf1, hf2⟩
      rw [hdiv3] at hf1; rw [hdiv6] at hf2
      apply Subtype.ext; funext i; fin_cases i <;> apply Fin.ext <;> dsimp [mk3]
      · rfl
      · exact hf1.symm
      · exact hf2.symm
    · rintro ⟨j, _, _, _⟩; rfl
  · classical
    have : IsEmpty {f : Fin 3 → Fin n // IsCirc1 n f} := ⟨fun ⟨_, h, _⟩ => h6 h⟩
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero

private lemma card_circ2 {n : ℕ} (hn : 0 < n) :
    Nat.card {f : Fin 3 → Fin n // IsCirc2 n f} =
      if 6 ∣ n then Nat.card (OpenIntNDiv n 50 70) else 0 := by
  split_ifs with h6
  · obtain ⟨m, rfl⟩ := h6
    have hdiv6 : 6 * m / 6 = m := by omega
    apply Nat.card_congr
    refine ⟨fun ⟨f, hf⟩ => ⟨f 0, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩,
      fun ⟨j, hlo, hhi, hnd⟩ =>
        ⟨mk3 j ⟨j.val - m, by have := j.isLt; omega⟩ ⟨j.val + m, by omega⟩,
          ⟨⟨m, rfl⟩, hlo, hhi, hnd, by rw [mk3_1, mk3_0, hdiv6], by rw [mk3_2, mk3_0, hdiv6]⟩⟩, ?_, ?_⟩
    · rintro ⟨f, _, _, _, _, hf1, hf2⟩
      rw [hdiv6] at hf1 hf2
      apply Subtype.ext; funext i; fin_cases i <;> apply Fin.ext <;> dsimp [mk3]
      · rfl
      · exact hf1.symm
      · exact hf2.symm
    · rintro ⟨j, _, _, _⟩; rfl
  · classical
    have : IsEmpty {f : Fin 3 → Fin n // IsCirc2 n f} := ⟨fun ⟨_, h, _⟩ => h6 h⟩
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero

private lemma card_circ3 {n : ℕ} (hn : 0 < n) :
    Nat.card {f : Fin 3 → Fin n // IsCirc3 n f} =
      if 6 ∣ n then Nat.card (OpenIntNDiv n 70 90) else 0 := by
  split_ifs with h6
  · obtain ⟨m, rfl⟩ := h6
    have hdiv3 : 6 * m / 3 = 2 * m := by omega
    have hdiv6 : 6 * m / 6 = m := by omega
    apply Nat.card_congr
    refine ⟨fun ⟨f, hf⟩ => ⟨f 0, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩,
      fun ⟨j, hlo, hhi, hnd⟩ =>
        ⟨mk3 j ⟨j.val - m, by have := j.isLt; omega⟩ ⟨j.val - 2 * m, by have := j.isLt; omega⟩,
          ⟨⟨m, rfl⟩, hlo, hhi, hnd, by rw [mk3_1, mk3_0, hdiv6], by rw [mk3_2, mk3_0, hdiv3]⟩⟩, ?_, ?_⟩
    · rintro ⟨f, _, _, _, _, hf1, hf2⟩
      rw [hdiv6] at hf1; rw [hdiv3] at hf2
      apply Subtype.ext; funext i; fin_cases i <;> apply Fin.ext <;> dsimp [mk3]
      · rfl
      · exact hf1.symm
      · exact hf2.symm
    · rintro ⟨j, _, _, _⟩; rfl
  · classical
    have : IsEmpty {f : Fin 3 → Fin n // IsCirc3 n f} := ⟨fun ⟨_, h, _⟩ => h6 h⟩
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero

private lemma card_triple_decomp {n : ℕ} (hn : 0 < n) :
    Nat.card {f : Fin 3 → Fin n // IsTriple n f} =
      Nat.card {f : Fin 3 → Fin n // IsTriple n f ∧ InD n f} +
        ∑ idx : Fin 15, Nat.card {f : Fin 3 → Fin n // InFam idx n f} := by
  classical
  have hsplit : {f : Fin 3 → Fin n // IsTriple n f} ≃
      {f : Fin 3 → Fin n // IsTriple n f ∧ InD n f} ⊕
      {f : Fin 3 → Fin n // IsTriple n f ∧ ¬ InD n f} :=
    { toFun := fun ⟨f, hf⟩ => if hD : InD n f then Sum.inl ⟨f, hf, hD⟩ else Sum.inr ⟨f, hf, hD⟩
      invFun := fun s => match s with
        | Sum.inl ⟨f, hf, _⟩ => ⟨f, hf⟩
        | Sum.inr ⟨f, hf, _⟩ => ⟨f, hf⟩
      left_inv := fun ⟨f, hf⟩ => by by_cases hD : InD n f <;> simp [hD]
      right_inv := fun s => by
        rcases s with ⟨f, hf, hD⟩ | ⟨f, hf, hD⟩ <;> simp [hD] }
  have hsig : ∀ (a b : Fin 15) (f : Fin 3 → Fin n) (ha : InFam a n f) (hb : InFam b n f),
      a = b → (⟨a, ⟨f, ha⟩⟩ : Σ idx : Fin 15, {f // InFam idx n f}) = ⟨b, ⟨f, hb⟩⟩ := by
    rintro a _ f ha hb rfl; rfl
  have hnonD : {f : Fin 3 → Fin n // IsTriple n f ∧ ¬ InD n f} ≃
      Σ idx : Fin 15, {f : Fin 3 → Fin n // InFam idx n f} :=
    { toFun := fun ⟨f, hf⟩ =>
        let idx := Classical.choose ((classify_nonD hn f).mp hf)
        ⟨idx, ⟨f, Classical.choose_spec ((classify_nonD hn f).mp hf)⟩⟩
      invFun := fun ⟨idx, ⟨f, hidx⟩⟩ => ⟨f, (classify_nonD hn f).mpr ⟨idx, hidx⟩⟩
      left_inv := fun ⟨f, hf⟩ => rfl
      right_inv := fun ⟨idx, ⟨f, hidx⟩⟩ => by
        dsimp only
        exact hsig _ idx f _ hidx
          (inFam_disjoint hn f
            (Classical.choose_spec ((classify_nonD hn f).mp ((classify_nonD hn f).mpr ⟨idx, hidx⟩)))
            hidx) }
  rw [Nat.card_congr hsplit, Nat.card_sum, Nat.card_congr hnonD]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun idx _ => ?_
  exact (Nat.card_eq_fintype_card).symm

private lemma sum_fin15 (g : Fin 15 → ℕ) :
    ∑ idx : Fin 15, g idx =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 + g 12 + g 13 + g 14 := by
  have huniv : (Finset.univ : Finset (Fin 15)) =
      ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} : Finset (Fin 15)) := by decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  omega

private lemma card_inFam_sum {n : ℕ} (hn : 0 < n) :
    ∑ idx : Fin 15, Nat.card {f : Fin 3 → Fin n // InFam idx n f} =
      3 * Nat.card (OpenIntNDiv n 70 80) +
      (if 2 ∣ n then 3 * Nat.card (OpenIntNDiv n 20 70) else 0) +
      (if 4 ∣ n then 3 * Nat.card (OpenIntNDiv n 50 100) + 3 * Nat.card (OpenIntNDiv n 40 50) else 0) +
      (if 6 ∣ n then Nat.card (OpenIntNDiv n 30 50) + Nat.card (OpenIntNDiv n 50 70) +
          Nat.card (OpenIntNDiv n 70 90) else 0) := by
  rw [sum_fin15]
  have h0 : Nat.card {f : Fin 3 → Fin n // InFam 0 n f} = Nat.card (OpenIntNDiv n 70 80) :=
    card_radOut0 hn
  have h1 : Nat.card {f : Fin 3 → Fin n // InFam 1 n f} = Nat.card (OpenIntNDiv n 70 80) :=
    (card_rotF_pred (IsRadOut0 n)).trans (card_radOut0 hn)
  have h2 : Nat.card {f : Fin 3 → Fin n // InFam 2 n f} = Nat.card (OpenIntNDiv n 70 80) :=
    (card_rotF_pred (fun f => IsRadOut0 n (rotF f))).trans ((card_rotF_pred (IsRadOut0 n)).trans (card_radOut0 hn))
  have h3 : Nat.card {f : Fin 3 → Fin n // InFam 3 n f} = if 2 ∣ n then Nat.card (OpenIntNDiv n 20 70) else 0 :=
    card_radIn0 hn
  have h4 : Nat.card {f : Fin 3 → Fin n // InFam 4 n f} = if 2 ∣ n then Nat.card (OpenIntNDiv n 20 70) else 0 :=
    (card_rotF_pred (IsRadIn0 n)).trans (card_radIn0 hn)
  have h5 : Nat.card {f : Fin 3 → Fin n // InFam 5 n f} = if 2 ∣ n then Nat.card (OpenIntNDiv n 20 70) else 0 :=
    (card_rotF_pred (fun f => IsRadIn0 n (rotF f))).trans ((card_rotF_pred (IsRadIn0 n)).trans (card_radIn0 hn))
  have h6 : Nat.card {f : Fin 3 → Fin n // InFam 6 n f} = if 4 ∣ n then Nat.card (OpenIntNDiv n 50 100) else 0 :=
    card_orthA0 hn
  have h7 : Nat.card {f : Fin 3 → Fin n // InFam 7 n f} = if 4 ∣ n then Nat.card (OpenIntNDiv n 50 100) else 0 :=
    (card_rotF_pred (IsOrthA0 n)).trans (card_orthA0 hn)
  have h8 : Nat.card {f : Fin 3 → Fin n // InFam 8 n f} = if 4 ∣ n then Nat.card (OpenIntNDiv n 50 100) else 0 :=
    (card_rotF_pred (fun f => IsOrthA0 n (rotF f))).trans ((card_rotF_pred (IsOrthA0 n)).trans (card_orthA0 hn))
  have h9 : Nat.card {f : Fin 3 → Fin n // InFam 9 n f} = if 4 ∣ n then Nat.card (OpenIntNDiv n 40 50) else 0 :=
    card_orthB0 hn
  have h10 : Nat.card {f : Fin 3 → Fin n // InFam 10 n f} = if 4 ∣ n then Nat.card (OpenIntNDiv n 40 50) else 0 :=
    (card_rotF_pred (IsOrthB0 n)).trans (card_orthB0 hn)
  have h11 : Nat.card {f : Fin 3 → Fin n // InFam 11 n f} = if 4 ∣ n then Nat.card (OpenIntNDiv n 40 50) else 0 :=
    (card_rotF_pred (fun f => IsOrthB0 n (rotF f))).trans ((card_rotF_pred (IsOrthB0 n)).trans (card_orthB0 hn))
  have h12 : Nat.card {f : Fin 3 → Fin n // InFam 12 n f} = if 6 ∣ n then Nat.card (OpenIntNDiv n 30 50) else 0 :=
    card_circ1 hn
  have h13 : Nat.card {f : Fin 3 → Fin n // InFam 13 n f} = if 6 ∣ n then Nat.card (OpenIntNDiv n 50 70) else 0 :=
    card_circ2 hn
  have h14 : Nat.card {f : Fin 3 → Fin n // InFam 14 n f} = if 6 ∣ n then Nat.card (OpenIntNDiv n 70 90) else 0 :=
    card_circ3 hn
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
  split_ifs <;> omega

end OMA.OeisA338122H3

theorem OMA.solution : OMA.R_oeis_a338122_R1_H2_R1.H3 := by
  intro n hn
  have hpos : 0 < n := by omega
  have hpos' : 0 < n + 120 := by omega
  dsimp only
  change (Nat.card {f : Fin 3 → Fin (n + 120) // OMA.OeisA338122H3.IsTriple (n + 120) f} : ℤ) -
      (Nat.card {f : Fin 3 → Fin n // OMA.OeisA338122H3.IsTriple n f} : ℤ) =
    if n % 12 % 12 = 0 then 420 else if n % 12 % 12 = 6 then 240 else
      if n % 12 % 4 = 0 then 360 else if n % 12 % 2 = 0 then 180 else 30
  rw [OMA.OeisA338122H3.card_triple_decomp hpos', OMA.OeisA338122H3.card_triple_decomp hpos,
    OMA.OeisA338122H3.card_D_shift hpos,
    OMA.OeisA338122H3.card_inFam_sum hpos', OMA.OeisA338122H3.card_inFam_sum hpos]
  dsimp only [OMA.OeisA338122H3.OpenIntNDiv]
  rw [OMA.OeisA338122H3.card_open_interval_ndiv_shift hpos (by norm_num : 70 < 80) (by norm_num),
    OMA.OeisA338122H3.card_open_interval_ndiv_shift hpos (by norm_num : 20 < 70) (by norm_num),
    OMA.OeisA338122H3.card_open_interval_ndiv_shift hpos (by norm_num : 50 < 100) (by norm_num),
    OMA.OeisA338122H3.card_open_interval_ndiv_shift hpos (by norm_num : 40 < 50) (by norm_num),
    OMA.OeisA338122H3.card_open_interval_ndiv_shift hpos (by norm_num : 30 < 50) (by norm_num),
    OMA.OeisA338122H3.card_open_interval_ndiv_shift hpos (by norm_num : 50 < 70) (by norm_num),
    OMA.OeisA338122H3.card_open_interval_ndiv_shift hpos (by norm_num : 70 < 90) (by norm_num)]
  have hd2 : 2 ∣ n + 120 ↔ 2 ∣ n := ⟨fun ⟨k, hk⟩ => ⟨k - 60, by omega⟩, fun ⟨k, hk⟩ => ⟨k + 60, by omega⟩⟩
  have hd4 : 4 ∣ n + 120 ↔ 4 ∣ n := ⟨fun ⟨k, hk⟩ => ⟨k - 30, by omega⟩, fun ⟨k, hk⟩ => ⟨k + 30, by omega⟩⟩
  have hd6 : 6 ∣ n + 120 ↔ 6 ∣ n := ⟨fun ⟨k, hk⟩ => ⟨k - 20, by omega⟩, fun ⟨k, hk⟩ => ⟨k + 20, by omega⟩⟩
  simp only [hd2, hd4, hd6, Nat.dvd_iff_mod_eq_zero,
    show (80 - 70 : ℕ) = 10 by decide, show (70 - 20 : ℕ) = 50 by decide,
    show (50 - 30 : ℕ) = 20 by decide]
  split_ifs <;> (push_cast; omega)
