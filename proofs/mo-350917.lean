import OMAStatements.S_mo_350917

open Matrix Polynomial

namespace OMA.Mo350917

open Matrix.SpecialLinearGroup

private theorem scale_transvection {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    (t u : ℝ) (hu : u ≠ 0) :
    transvection hab (t * u ^ 2) * diag2n hab u hu =
      diag2n hab u hu * transvection hab t := by
  apply Subtype.ext
  change (_ : Matrix (Fin n) (Fin n) ℝ) * _ = _ * _
  ext i j
  simp only [diag2n_coe, transvection_coe, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.add_apply]
  by_cases hij : i = j
  · subst j
    have h : ¬(a = i ∧ b = i) := fun ⟨h₁, h₂⟩ => hab (h₁.trans h₂.symm)
    simp only [Matrix.single_apply, h, if_false]
    exact mul_comm _ _
  · by_cases h : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := h
      simp [hab, hab.symm]
      field_simp
    · simp [hij, h]

private theorem continuous_transvection {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Continuous (transvection hab : ℝ → SpecialLinearGroup (Fin n) ℝ) := by
  apply Continuous.subtype_mk
  change Continuous fun x : ℝ => (1 : Matrix (Fin n) (Fin n) ℝ) + single a b x
  apply continuous_const.add
  apply continuous_matrix
  intro i j
  by_cases h : a = i ∧ b = j
  · simp only [Matrix.single_apply, h, and_self, if_true]
    exact continuous_id
  · simpa [Matrix.single_apply, h] using
      (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))

/-- Scaling a transvection by a nonzero square preserves its characteristic polynomial
in the representation. At scale zero continuity gives the characteristic polynomial of the identity. -/
private theorem transvection_nilpotent {n m : ℕ}
    (ρ : SpecialLinearGroup (Fin n) ℝ →* GL (Fin m) ℝ)
    (hρ : Continuous fun g => ((ρ g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ))
    {a b : Fin n} (hab : a ≠ b) (t : ℝ) :
    (((ρ (transvection hab t) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) - 1) ^ m = 0 := by
  let F : ℝ → Matrix (Fin m) (Fin m) ℝ := fun x => (ρ (transvection hab x)).val
  have hF : Continuous F := hρ.comp (continuous_transvection hab)
  have hz : F 0 = 1 := by simp [F]
  have hc : ∀ u : ℝ, u ≠ 0 → (F (t * u ^ 2)).charpoly = (F t).charpoly := by
    intro u hu
    let D := ρ (diag2n hab u hu)
    have h := congrArg (fun x => ρ x) (scale_transvection hab t u hu)
    simp only [map_mul] at h
    have e : ρ (transvection hab (t * u ^ 2)) =
        D * ρ (transvection hab t) * D⁻¹ := by
      exact eq_mul_inv_of_mul_eq h
    change (ρ (transvection hab (t * u ^ 2))).val.charpoly = _
    rw [e]
    change (D.val * F t * (D⁻¹).val).charpoly = _
    rw [Matrix.charpoly_mul_comm, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul]
  have he : (F t).charpoly = (1 : Matrix (Fin m) (Fin m) ℝ).charpoly := by
    apply Polynomial.funext
    intro z
    let S : Set ℝ := {u | (F (t * u ^ 2)).charpoly.eval z = (F t).charpoly.eval z}
    have hS : IsClosed S := by
      apply isClosed_eq _ continuous_const
      simp only [Matrix.eval_charpoly]
      exact (continuous_const.sub (hF.comp (continuous_const.mul (continuous_id.pow 2)))).matrix_det
    have hsub : ({0}ᶜ : Set ℝ) ⊆ S := by
      intro u hu
      change (F (t * u ^ 2)).charpoly.eval z = (F t).charpoly.eval z
      rw [hc u (by simpa using hu)]
    have hu := closure_minimal hsub hS (dense_compl_singleton (0 : ℝ) 0)
    change (F (t * (0 : ℝ) ^ 2)).charpoly.eval z = (F t).charpoly.eval z at hu
    simpa [hz] using hu.symm
  have h := Matrix.aeval_self_charpoly (F t)
  rw [he, Matrix.charpoly_one] at h
  simpa only [map_pow, map_sub, map_one, Polynomial.aeval_X, Fintype.card_fin] using h

private theorem eq_matrix_polynomial {m : ℕ}
    {P Q : Matrix (Fin m) (Fin m) (Polynomial ℝ)}
    (h : ∀ k : ℕ, P.map (Polynomial.eval (k : ℝ)) = Q.map (Polynomial.eval (k : ℝ))) :
    P = Q := by
  apply Matrix.ext
  intro i j
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
  rintro _ ⟨k, rfl⟩
  exact congrArg (fun A : Matrix (Fin m) (Fin m) ℝ => A i j) (h k)

/-- The binomial polynomial for a unipotent one-parameter subgroup agrees on integer grids,
then on rational parameters by rescaling the grids. -/
private theorem polynomial_one_parameter {m : ℕ} (F : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (hF : Continuous F) (h0 : F 0 = 1) (hadd : ∀ s t, F (s + t) = F s * F t)
    (hnil : ∀ t, (F t - 1) ^ m = 0) :
    ∃ P : Matrix (Fin m) (Fin m) (Polynomial ℝ), ∀ t, P.map (Polynomial.eval t) = F t := by
  let E := fun (t : ℝ) => (Polynomial.evalRingHom t).mapMatrix (m := Fin m)
  let P : ℝ → Matrix (Fin m) (Fin m) (Polynomial ℝ) := fun δ i j =>
    ∑ k ∈ Finset.range m,
      Polynomial.C (((F δ - 1) ^ k) i j / (k.factorial : ℝ)) * descPochhammer ℝ k
  have hnat : ∀ (δ : ℝ) (n : ℕ), F ((n : ℝ) * δ) = (F δ) ^ n := by
    intro δ n
    induction n with
    | zero => simp [h0]
    | succ n ih => simp only [Nat.cast_succ, add_mul, one_mul, hadd, ih, pow_succ]
  have hP : ∀ (δ : ℝ) (n : ℕ), E n (P δ) = F ((n : ℝ) * δ) := by
    intro δ n
    rw [hnat]
    let N := F δ - 1
    have hN : ∀ k ≥ m, N ^ k = 0 := by
      intro k hk
      rw [← Nat.sub_add_cancel hk, pow_add, hnil δ, mul_zero]
    conv_rhs => rw [show F δ = N + 1 by simp [N], (Commute.one_right N).add_pow]
    apply Matrix.ext
    intro i j
    change (∑ k ∈ Finset.range m,
      Polynomial.C ((N ^ k) i j / (k.factorial : ℝ)) * descPochhammer ℝ k).eval (n : ℝ) =
      (∑ k ∈ Finset.range (n + 1), N ^ k * 1 ^ (n - k) * (n.choose k : Matrix (Fin m) (Fin m) ℝ)) i j
    rw [Polynomial.eval_finsetSum]
    simp only [eval_mul, eval_C, one_pow, mul_one, Matrix.sum_apply]
    have hterm (k : ℕ) :
        (N ^ k) i j / (k.factorial : ℝ) * (descPochhammer ℝ k).eval (n : ℝ) =
          (n.choose k : ℝ) * (N ^ k) i j := by
      rw [Nat.cast_choose_eq_descPochhammer_div]
      ring
    simp_rw [hterm]
    have e (k : ℕ) : (N ^ k * (n.choose k : Matrix (Fin m) (Fin m) ℝ)) i j =
        (n.choose k : ℝ) * (N ^ k) i j := by
      have he : N ^ k * (n.choose k : Matrix (Fin m) (Fin m) ℝ) =
          (n.choose k : ℝ) • N ^ k := by
        rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul']
      rw [he]
      rfl
    simp_rw [e]
    by_cases hle : m ≤ n + 1
    · refine Finset.sum_subset (Finset.range_mono hle) fun k _ hk => ?_
      have hk' : m ≤ k := by simpa using hk
      simp [hN k hk']
    · symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
      have hk' : n < k := by simpa [Nat.lt_succ_iff] using hk
      simp [Nat.choose_eq_zero_of_lt hk']
  have hshift (δ : ℝ) :
      (P δ).map (fun p => p.comp (Polynomial.X + 1)) =
        P δ * (F δ).map Polynomial.C := by
    apply eq_matrix_polynomial
    intro k
    change E k ((P δ).map (fun p => p.comp (Polynomial.X + 1))) =
      E k (P δ * (F δ).map Polynomial.C)
    rw [map_mul, hP]
    have he : E k ((P δ).map (fun p => p.comp (Polynomial.X + 1))) = E (k + 1) (P δ) := by
      ext i j
      simp [E, Polynomial.eval_comp]
    have hc : E k ((F δ).map Polynomial.C) = F δ := by ext i j; simp [E]
    rw [he, hc, ← Nat.cast_succ, hP, Nat.cast_succ, add_mul, one_mul, hadd]
  have hstep (δ x : ℝ) : E (x + 1) (P δ) = E x (P δ) * F δ := by
    have e := congrArg (E x) (hshift δ)
    rw [map_mul] at e
    convert e using 1
    · ext i j
      simp [E, Polynomial.eval_comp]
    · congr 1
      ext i j
      simp [E]
  have hint (δ : ℝ) (z : ℤ) : E z (P δ) = F ((z : ℝ) * δ) := by
    induction z using Int.induction_on with
    | zero => simpa using hP δ 0
    | succ z ih =>
      simp only [Int.cast_add, Int.cast_one, Int.cast_natCast] at *
      rw [hstep, ih, add_mul, one_mul, hadd]
    | pred z ih =>
      simp only [Int.cast_sub, Int.cast_one, Int.cast_neg, Int.cast_natCast] at *
      have e := hstep δ (-(z : ℝ) - 1)
      rw [sub_add_cancel, ih] at e
      calc
        E (-(z : ℝ) - 1) (P δ) =
            (E (-(z : ℝ) - 1) (P δ) * F δ) * F (-δ) := by
          rw [mul_assoc, ← hadd, add_neg_cancel, h0, mul_one]
        _ = F ((-(z : ℝ) - 1) * δ) := by rw [← e, ← hadd]; congr 1; ring
  refine ⟨P 1, ?_⟩
  change ∀ t, E t (P 1) = F t
  refine isClosed_property (e := fun q : ℚ => (q : ℝ)) Rat.denseRange_cast
    (p := fun t => E t (P 1) = F t) ?_ ?_
  · apply isClosed_eq _ hF
    exact continuous_matrix fun i j => (P 1 i j).continuous
  · intro q
    let d : ℝ := q.den
    have hd : d ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hQ : (P d⁻¹).map (fun p => p.comp (Polynomial.C d * Polynomial.X)) = P 1 := by
      apply eq_matrix_polynomial
      intro k
      change E k ((P d⁻¹).map (fun p => p.comp (Polynomial.C d * Polynomial.X))) =
        E k (P 1)
      have e : E k ((P d⁻¹).map (fun p => p.comp (Polynomial.C d * Polynomial.X))) =
          E (↑(q.den * k : ℕ)) (P d⁻¹) := by
        ext i j
        simp [E, Polynomial.eval_comp, d]
      rw [e, hP, hP, Nat.cast_mul, mul_one]
      congr 1
      change (d * (k : ℝ)) * d⁻¹ = (k : ℝ)
      field_simp
    have eq := congrArg (E (q : ℝ)) hQ
    have e : E (q : ℝ) ((P d⁻¹).map (fun p => p.comp (Polynomial.C d * Polynomial.X))) =
        E (q.num : ℝ) (P d⁻¹) := by
      ext i j
      have he : d * (q : ℝ) = (q.num : ℝ) := by
        rw [Rat.cast_def]
        change d * ((q.num : ℝ) / d) = (q.num : ℝ)
        field_simp
      simp [E, Polynomial.eval_comp, he]
    rw [e, hint] at eq
    rw [← eq, Rat.cast_def, div_eq_mul_inv]

private abbrev SL (n : ℕ) := SpecialLinearGroup (Fin n) ℝ
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev Rep (n m : ℕ) := SL n →* GL (Fin m) ℝ

private def EntriesIn {X : Type} {n : ℕ} (A : Subalgebra ℝ (X → ℝ))
    (M : X → Mat n) : Prop :=
  ∀ i j, (fun x => M x i j) ∈ A

private theorem EntriesIn.const {X : Type} {n : ℕ} (A : Subalgebra ℝ (X → ℝ))
    (M : Mat n) : EntriesIn A (fun _ => M) :=
  fun i j => A.algebraMap_mem (M i j)

private theorem EntriesIn.mul {X : Type} {n : ℕ} {A : Subalgebra ℝ (X → ℝ)}
    {M N : X → Mat n} (hM : EntriesIn A M) (hN : EntriesIn A N) :
    EntriesIn A (fun x => M x * N x) := by
  intro i j
  have h := A.sum_mem (t := Finset.univ) (fun k _ => A.mul_mem (hM i k) (hN k j))
  convert h using 1
  funext x
  simp [Matrix.mul_apply, Finset.sum_apply]

private theorem eval_mem {X : Type} {A : Subalgebra ℝ (X → ℝ)} {f : X → ℝ}
    (hf : f ∈ A) (p : Polynomial ℝ) : (fun x => p.eval (f x)) ∈ A := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact A.add_mem hp hq
  | monomial n a =>
    simp only [eval_monomial]
    exact A.mul_mem (A.algebraMap_mem a) (A.pow_mem hf n)

private def RootPolynomials {n m : ℕ} (ρ : Rep n m) : Prop :=
  ∀ (i j : Fin n) (h : i ≠ j) (u v : Fin m), ∃ p : Polynomial ℝ,
      ∀ t : ℝ, p.eval t = (ρ (transvection h t)).val u v

private def WordIn {X : Type} {n m : ℕ} (A : Subalgebra ℝ (X → ℝ))
    (ρ : Rep n m) (g : X → SL n) : Prop :=
  EntriesIn A (fun x => (g x).val) ∧ EntriesIn A (fun x => (ρ (g x)).val) ∧
    EntriesIn A (fun x => (ρ (g x)⁻¹).val)

private theorem WordIn.const {X : Type} {n m : ℕ} (A : Subalgebra ℝ (X → ℝ))
    (ρ : Rep n m) (g : SL n) : WordIn A ρ (fun _ => g) :=
  ⟨EntriesIn.const A _, EntriesIn.const A _, EntriesIn.const A _⟩

private theorem WordIn.mul {X : Type} {n m : ℕ} {A : Subalgebra ℝ (X → ℝ)}
    {ρ : Rep n m} {g h : X → SL n} (hg : WordIn A ρ g) (hh : WordIn A ρ h) :
    WordIn A ρ (fun x => g x * h x) := by
  refine ⟨hg.1.mul hh.1, ?_, ?_⟩
  · simpa only [map_mul, Units.val_mul] using hg.2.1.mul hh.2.1
  · simpa only [_root_.mul_inv_rev, map_mul, Units.val_mul] using hh.2.2.mul hg.2.2

private theorem WordIn.transvection {X : Type} {n m : ℕ}
    {A : Subalgebra ℝ (X → ℝ)} {ρ : Rep n m} (hρ : RootPolynomials ρ)
    {i j : Fin n} (hij : i ≠ j) {f : X → ℝ} (hf : f ∈ A) :
    WordIn A ρ (fun x => transvection hij (f x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    change (fun x => (1 : Mat n) a b + (single i j (f x) : Mat n) a b) ∈ A
    apply A.add_mem (A.algebraMap_mem ((1 : Mat n) a b))
    by_cases h : i = a ∧ j = b
    · simpa [Matrix.single_apply, h] using hf
    · simp [h]
      exact A.zero_mem
  · intro u v
    obtain ⟨p, hp⟩ := hρ i j hij u v
    simpa only [hp] using eval_mem hf p
  · intro u v
    obtain ⟨p, hp⟩ := hρ i j hij u v
    have hneg : (fun x => -f x) ∈ A := A.neg_mem hf
    simpa only [transvection_inv, hp] using eval_mem hneg p

private theorem image_mul {X : Type} {n m : ℕ} {A : Subalgebra ℝ (X → ℝ)}
    {ρ : Rep n m} {g h : X → SL n} (hg : EntriesIn A (fun x => (ρ (g x)).val))
    (hh : EntriesIn A (fun x => (ρ (h x)).val)) :
    EntriesIn A (fun x => (ρ (g x * h x)).val) := by
  simpa only [map_mul, Units.val_mul] using hg.mul hh

private def extendMatrix {n : ℕ} (M : Mat n) : Mat (n + 1) :=
  Matrix.of (Fin.cases (Fin.cases 1 fun _ => 0) fun i => Fin.cases 0 (M i))

private theorem det_extendMatrix {n : ℕ} (M : Mat n) : (extendMatrix M).det = M.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have e : (extendMatrix M).submatrix Fin.succ Fin.succ = M := by
    apply Matrix.ext
    intro i j
    simp [extendMatrix]
  rw [Fin.succAbove_zero, e]
  simp [extendMatrix]

private def extendSL (n : ℕ) : SL n →* SL (n + 1) where
  toFun g := ⟨extendMatrix g.val, (det_extendMatrix g.val).trans g.property⟩
  map_one' := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
      simp [extendMatrix, Matrix.one_apply, Fin.succ_ne_zero, Ne.symm]
  map_mul' g h := by
    apply Subtype.ext
    change extendMatrix (g.val * h.val) = extendMatrix g.val * extendMatrix h.val
    apply Matrix.ext
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
      simp [extendMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem continuous_extendSL (n : ℕ) : Continuous (extendSL n) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_subtype_val.matrix_elem a b

private theorem extendSL_of_first {n : ℕ} (g : SL (n + 1))
    (h00 : g.val 0 0 = 1) (hcol : ∀ i : Fin n, g.val i.succ 0 = 0)
    (hrow : ∀ j : Fin n, g.val 0 j.succ = 0) :
    ∃ B : SL n, extendSL n B = g ∧
      ∀ i j : Fin n, B.val i j = g.val i.succ j.succ := by
  let M := g.val.submatrix Fin.succ Fin.succ
  have hM : extendMatrix M = g.val := by
    apply Matrix.ext
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · exact h00.symm
    · exact (hrow b).symm
    · exact (hcol a).symm
    · rfl
  have hd : M.det = 1 := by rw [← det_extendMatrix, hM]; exact g.property
  exact ⟨⟨M, hd⟩, Subtype.ext hM, fun _ _ => rfl⟩

private theorem row_sweep_on {X : Type} {n m : ℕ} {A : Subalgebra ℝ (X → ℝ)}
    {ρ : Rep (n + 1) m} (hρ : RootPolynomials ρ) (g : X → SL (n + 1))
    (c : X → Fin n → ℝ) (hc : ∀ i, (fun x => c x i) ∈ A)
    (s : Finset (Fin n)) :
    ∃ L : X → SL (n + 1), WordIn A ρ L ∧
      (∀ x j, (L x * g x).val 0 j = (g x).val 0 j) ∧
      ∀ x (i : Fin n) j, (L x * g x).val i.succ j =
        (g x).val i.succ j + if i ∈ s then c x i * (g x).val 0 j else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1, WordIn.const A ρ 1, by simp, by simp⟩
  | insert k s hk ih =>
    obtain ⟨L, hL, h0, htail⟩ := ih
    let T : X → SL (n + 1) := fun x => transvection (Fin.succ_ne_zero k) (c x k)
    refine ⟨fun x => T x * L x, (WordIn.transvection hρ _ (hc k)).mul hL, ?_, ?_⟩
    · intro x j
      rw [mul_assoc]
      change (Matrix.transvection k.succ 0 (c x k) * (L x * g x).val) 0 j = _
      rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (Ne.symm (Fin.succ_ne_zero k)), h0]
    · intro x i j
      rw [mul_assoc]
      change (Matrix.transvection k.succ 0 (c x k) * (L x * g x).val) i.succ j = _
      by_cases hik : i = k
      · subst i
        rw [Matrix.transvection_mul_apply_same, h0, htail]
        simp [hk]
      · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (fun h => hik (Fin.succ_injective _ h)),
          htail]
        simp [hik]

private theorem column_sweep_on {X : Type} {n m : ℕ} {A : Subalgebra ℝ (X → ℝ)}
    {ρ : Rep (n + 1) m} (hρ : RootPolynomials ρ) (g : X → SL (n + 1))
    (c : X → Fin n → ℝ) (hc : ∀ i, (fun x => c x i) ∈ A)
    (s : Finset (Fin n)) :
    ∃ U : X → SL (n + 1), WordIn A ρ U ∧
      (∀ x i, (g x * U x).val i 0 = (g x).val i 0) ∧
      ∀ x i (j : Fin n), (g x * U x).val i j.succ =
        (g x).val i j.succ + if j ∈ s then c x j * (g x).val i 0 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1, WordIn.const A ρ 1, by simp, by simp⟩
  | insert k s hk ih =>
    obtain ⟨U, hU, h0, htail⟩ := ih
    let T : X → SL (n + 1) := fun x => transvection (Fin.succ_ne_zero k).symm (c x k)
    refine ⟨fun x => U x * T x, hU.mul (WordIn.transvection hρ _ (hc k)), ?_, ?_⟩
    · intro x i
      rw [← mul_assoc]
      change ((g x * U x).val * Matrix.transvection 0 k.succ (c x k)) i 0 = _
      rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ (Ne.symm (Fin.succ_ne_zero k)), h0]
    · intro x i j
      rw [← mul_assoc]
      change ((g x * U x).val * Matrix.transvection 0 k.succ (c x k)) i j.succ = _
      by_cases hjk : j = k
      · subst j
        rw [Matrix.mul_transvection_apply_same, h0, htail]
        simp [hk]
      · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ (fun h => hjk (Fin.succ_injective _ h)),
          htail]
        simp [hjk]

private theorem put_pivot_first {n : ℕ} (k : Fin (n + 1)) :
    ∃ S : SL (n + 1), ∀ g : SL (n + 1), (S * g).val 0 0 = g.val k 0 := by
  by_cases hk : k = 0
  · subst k
    exact ⟨1, by simp⟩
  · let U : SL (n + 1) := transvection (Ne.symm hk) 1
    let V : SL (n + 1) := transvection hk (-1)
    refine ⟨U * V, fun g => ?_⟩
    rw [mul_assoc]
    change (Matrix.transvection 0 k (1 : ℝ) * (V * g).val) 0 0 = _
    rw [Matrix.transvection_mul_apply_same]
    change (Matrix.transvection k 0 (-1 : ℝ) * g.val) 0 0 + 1 *
      (Matrix.transvection k 0 (-1 : ℝ) * g.val) k 0 = _
    rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (Ne.symm hk),
      Matrix.transvection_mul_apply_same]
    ring

/-- Two row additions turn a nonzero pivot into one. Row and column additions then split off
the first coordinate. -/
private theorem eliminate_on_pivot {X : Type} {n m : ℕ} {A : Subalgebra ℝ (X → ℝ)}
    {ρ : Rep (n + 2) m} (hρ : RootPolynomials ρ) (g : X → SL (n + 2))
    (hg : EntriesIn A (fun x => (g x).val)) (hp : ∀ x, (g x).val 0 0 ≠ 0)
    (hinv : (fun x => ((g x).val 0 0)⁻¹) ∈ A)
    (hsmall : ∀ B : X → SL (n + 1), EntriesIn A (fun x => (B x).val) →
      EntriesIn A (fun x => (ρ (extendSL (n + 1) (B x))).val)) :
    EntriesIn A (fun x => (ρ (g x)).val) := by
  let k : Fin (n + 2) := (0 : Fin (n + 1)).succ
  have hk : k ≠ 0 := Fin.succ_ne_zero _
  let c : X → ℝ := fun x => (1 - (g x).val k 0) * ((g x).val 0 0)⁻¹
  have hc : c ∈ A := A.mul_mem (A.sub_mem A.one_mem (hg k 0)) hinv
  let T : X → SL (n + 2) := fun x => transvection hk (c x)
  have hT : WordIn A ρ T := WordIn.transvection hρ hk hc
  let g₁ : X → SL (n + 2) := fun x => T x * g x
  have hg₁ : EntriesIn A (fun x => (g₁ x).val) := hT.1.mul hg
  have e₁ (x : X) : (g₁ x).val k 0 = 1 := by
    change (Matrix.transvection k 0 (c x) * (g x).val) k 0 = _
    rw [Matrix.transvection_mul_apply_same]
    dsimp [c]
    rw [mul_assoc, inv_mul_cancel₀ (hp x), mul_one]
    ring
  have e₀ (x : X) : (g₁ x).val 0 0 = (g x).val 0 0 := by
    change (Matrix.transvection k 0 (c x) * (g x).val) 0 0 = _
    exact Matrix.transvection_mul_apply_of_ne k 0 0 0 hk.symm (c x) (g x).val
  let d : X → ℝ := fun x => 1 - (g x).val 0 0
  have hd : d ∈ A := A.sub_mem A.one_mem (hg 0 0)
  let W : X → SL (n + 2) := fun x => transvection hk.symm (d x)
  have hW : WordIn A ρ W := WordIn.transvection hρ hk.symm hd
  let g₂ : X → SL (n + 2) := fun x => W x * g₁ x
  have hg₂ : EntriesIn A (fun x => (g₂ x).val) := hW.1.mul hg₁
  have e₂ (x : X) : (g₂ x).val 0 0 = 1 := by
    change (Matrix.transvection 0 k (d x) * (g₁ x).val) 0 0 = _
    rw [Matrix.transvection_mul_apply_same, e₀, e₁]
    dsimp [d]
    ring
  obtain ⟨L, hL, hL₀, hLtail⟩ :=
    row_sweep_on hρ g₂ (fun x i => -(g₂ x).val i.succ 0)
      (fun i => A.neg_mem (hg₂ i.succ 0)) Finset.univ
  let g₃ : X → SL (n + 2) := fun x => L x * g₂ x
  have hg₃ : EntriesIn A (fun x => (g₃ x).val) := hL.1.mul hg₂
  have e₃ (x : X) : (g₃ x).val 0 0 = 1 := (hL₀ x 0).trans (e₂ x)
  have hcol₃ (x : X) (i : Fin (n + 1)) : (g₃ x).val i.succ 0 = 0 := by
    change (L x * g₂ x).val i.succ 0 = _
    rw [hLtail, if_pos (Finset.mem_univ _), e₂]
    ring
  obtain ⟨U, hU, hU₀, hUtail⟩ :=
    column_sweep_on hρ g₃ (fun x j => -(g₃ x).val 0 j.succ)
      (fun j => A.neg_mem (hg₃ 0 j.succ)) Finset.univ
  let g₄ : X → SL (n + 2) := fun x => g₃ x * U x
  have hg₄ : EntriesIn A (fun x => (g₄ x).val) := hg₃.mul hU.1
  have e₄ (x : X) : (g₄ x).val 0 0 = 1 := (hU₀ x 0).trans (e₃ x)
  have hcol₄ (x : X) (i : Fin (n + 1)) : (g₄ x).val i.succ 0 = 0 :=
    (hU₀ x i.succ).trans (hcol₃ x i)
  have hrow₄ (x : X) (j : Fin (n + 1)) : (g₄ x).val 0 j.succ = 0 := by
    change (g₃ x * U x).val 0 j.succ = _
    rw [hUtail, if_pos (Finset.mem_univ _), e₃]
    ring
  choose B hB hval using fun x => extendSL_of_first (g₄ x) (e₄ x) (hcol₄ x) (hrow₄ x)
  have hb : EntriesIn A (fun x => (B x).val) := by
    intro i j
    simpa only [hval] using hg₄ i.succ j.succ
  have hr₄ : EntriesIn A (fun x => (ρ (g₄ x)).val) := by
    simpa only [hB] using hsmall B hb
  have hr := image_mul hT.2.2 (image_mul hW.2.2 (image_mul hL.2.2 (image_mul hr₄ hU.2.2)))
  have e (x : X) :
      (T x)⁻¹ * ((W x)⁻¹ * ((L x)⁻¹ * (g₄ x * (U x)⁻¹))) = g x := by
    simp [g₄, g₃, g₂, g₁]
  simpa only [e] using hr

/-- Functions on the nonvanishing locus of `a` with denominators that are powers of `a`. -/
private def away {X : Type} (A : Subalgebra ℝ (X → ℝ)) (a : A) :
    Subalgebra ℝ ({x : X // a.val x ≠ 0} → ℝ) where
  carrier := {f | ∃ k : ℕ, ∃ p : A, ∀ x, (a.val x.val) ^ k * f x = p.val x.val}
  algebraMap_mem' r := by
    refine ⟨0, algebraMap ℝ A r, fun x => ?_⟩
    change a.val x.val ^ 0 * r = r
    simp
  add_mem' := by
    rintro f g ⟨k, p, hp⟩ ⟨l, q, hq⟩
    refine ⟨k + l, a ^ l * p + a ^ k * q, fun x => ?_⟩
    change a.val x.val ^ (k + l) * (f x + g x) =
      a.val x.val ^ l * p.val x.val + a.val x.val ^ k * q.val x.val
    rw [← hp x, ← hq x, pow_add]
    ring
  mul_mem' := by
    rintro f g ⟨k, p, hp⟩ ⟨l, q, hq⟩
    refine ⟨k + l, p * q, fun x => ?_⟩
    change a.val x.val ^ (k + l) * (f x * g x) = p.val x.val * q.val x.val
    rw [← hp x, ← hq x, pow_add]
    ring

private theorem restrict_mem_away {X : Type} {A : Subalgebra ℝ (X → ℝ)}
    (a p : A) : (fun x : {x : X // a.val x ≠ 0} => p.val x.val) ∈ away A a :=
  ⟨0, p, by simp⟩

private theorem inv_mem_away {X : Type} {A : Subalgebra ℝ (X → ℝ)} (a : A) :
    (fun x : {x : X // a.val x ≠ 0} => (a.val x.val)⁻¹) ∈ away A a :=
  ⟨1, 1, fun x => by
    change a.val x.val ^ 1 * (a.val x.val)⁻¹ = 1
    rw [pow_one, mul_inv_cancel₀ x.property]⟩

/-- The ideal of multipliers that clear a function contains a power of each pivot.
A linear combination of the pivots equal to one forces its radical to be the unit ideal. -/
private theorem mem_of_away_cover {X : Type} {A : Subalgebra ℝ (X → ℝ)} {ι : Type}
    [Fintype ι] (a b : ι → A) (hab : ∑ i, b i * a i = 1) {f : X → ℝ}
    (h : ∀ i, (fun x : {x : X // (a i).val x ≠ 0} => f x.val) ∈ away A (a i)) :
    f ∈ A := by
  let I : Ideal A :=
    { carrier := {p | p.val * f ∈ A}
      zero_mem' := by change (0 : X → ℝ) * f ∈ A; simp
      add_mem' := fun {p q} hp hq => by
        change (p.val + q.val) * f ∈ A
        exact (add_mul p.val q.val f).symm ▸ A.add_mem hp hq
      smul_mem' := fun p q hq => by
        change (p.val * q.val) * f ∈ A
        exact (mul_assoc p.val q.val f).symm ▸ A.mul_mem p.property hq }
  have ha (i : ι) : a i ∈ I.radical := by
    obtain ⟨k, p, hp⟩ := h i
    refine Ideal.mem_radical_iff.mpr ⟨k + 1, ?_⟩
    have e : (a i).val ^ (k + 1) * f = (a i).val * p.val := by
      funext x
      change ((a i).val x) ^ (k + 1) * f x = (a i).val x * p.val x
      by_cases hx : (a i).val x = 0
      · simp [hx]
      · rw [← hp ⟨x, hx⟩]
        change (a i).val x ^ (k + 1) * f x = (a i).val x * ((a i).val x ^ k * f x)
        rw [pow_succ]
        ring
    change (a i).val ^ (k + 1) * f ∈ A
    rw [e]
    exact A.mul_mem (a i).property p.property
  have htop : I.radical = ⊤ := by
    apply Ideal.eq_top_of_isUnit_mem _ ?_ isUnit_one
    rw [← hab]
    exact I.radical.sum_mem fun i _ => I.radical.mul_mem_left (b i) (ha i)
  have hOne : (1 : A) ∈ I := by rw [Ideal.radical_eq_top.mp htop]; trivial
  change (1 : X → ℝ) * f ∈ A at hOne
  simpa only [one_mul] using hOne

private theorem continuous_root_polynomials {n m : ℕ} (ρ : Rep n m)
    (hρ : Continuous fun g => (ρ g).val) : RootPolynomials ρ := by
  intro a b hab i j
  let F : ℝ → Mat m := fun t => (ρ (transvection hab t)).val
  have hc : Continuous F := hρ.comp (continuous_transvection hab)
  have h0 : F 0 = 1 := by simp [F]
  have hadd (s t : ℝ) : F (s + t) = F s * F t := by
    simp only [F, transvection_add, map_mul, Units.val_mul]
  obtain ⟨P, hP⟩ := polynomial_one_parameter F hc h0 hadd (transvection_nilpotent ρ hρ hab)
  exact ⟨P i j, fun t => congrArg (fun M : Mat m => M i j) (hP t)⟩

/-- A real function algebra containing the entries of a family of special linear matrices also
contains the entries of their images under a continuous representation. -/
private theorem image_entries_in (n m : ℕ) :
    ∀ (ρ : Rep n m), (Continuous fun g => (ρ g).val) →
    ∀ {X : Type} (A : Subalgebra ℝ (X → ℝ)) (g : X → SL n),
      EntriesIn A (fun x => (g x).val) → EntriesIn A (fun x => (ρ (g x)).val) := by
  induction n with
  | zero =>
    intro ρ _ X A g _
    have e (x : X) : g x = 1 := Subsingleton.elim _ _
    simpa only [e] using EntriesIn.const A (ρ 1).val
  | succ n ih =>
    cases n with
    | zero =>
      intro ρ _ X A g _
      have e (x : X) : g x = 1 := Subsingleton.elim (α := SL 1) (g x) 1
      simpa only [e] using EntriesIn.const A (ρ 1).val
    | succ n =>
      intro ρ hρ X A g hg
      let M : Matrix (Fin (n + 2)) (Fin (n + 2)) A :=
        Matrix.of fun i j => ⟨fun x => (g x).val i j, hg i j⟩
      have hM : M.det = 1 := by
        apply Subtype.ext
        funext x
        let e : A →+* ℝ := (Pi.evalRingHom (fun _ : X => ℝ) x).comp A.val.toRingHom
        change e M.det = 1
        rw [RingHom.map_det]
        exact (g x).property
      let a : Fin (n + 2) → A := fun k => M k 0
      let b : Fin (n + 2) → A := fun k => (-1) ^ k.val * (M.submatrix k.succAbove Fin.succ).det
      have hab : ∑ k, b k * a k = 1 := by
        rw [← hM, Matrix.det_succ_column_zero]
        apply Finset.sum_congr rfl
        intro k _
        dsimp only [b, a]
        ac_rfl
      have hroot := continuous_root_polynomials ρ hρ
      intro i j
      apply mem_of_away_cover a b hab
      intro k
      let Y := {x : X // (a k).val x ≠ 0}
      let B : Subalgebra ℝ (Y → ℝ) := away A (a k)
      obtain ⟨S, hS⟩ := put_pivot_first k
      let h : Y → SL (n + 2) := fun y => S * g y.val
      have hG : EntriesIn B (fun y : Y => (g y.val).val) := by
        intro u v
        exact restrict_mem_away (a k) (M u v)
      have hh : EntriesIn B (fun y => (h y).val) := (EntriesIn.const B S.val).mul hG
      have hpivot (y : Y) : (h y).val 0 0 = (a k).val y.val := hS (g y.val)
      have hp (y : Y) : (h y).val 0 0 ≠ 0 := (hpivot y).symm ▸ y.property
      have hinv : (fun y : Y => ((h y).val 0 0)⁻¹) ∈ B := by
        simp_rw [hpivot]
        exact inv_mem_away (a k)
      have hsmall (K : Y → SL (n + 1)) (hK : EntriesIn B (fun y => (K y).val)) :
          EntriesIn B (fun y => (ρ (extendSL (n + 1) (K y))).val) :=
        ih (ρ.comp (extendSL (n + 1))) (hρ.comp (continuous_extendSL (n + 1))) B K hK
      have hr := eliminate_on_pivot hroot h hh hp hinv hsmall
      have hfix := image_mul (ρ := ρ) (EntriesIn.const B (ρ S⁻¹).val) hr
      have he (y : Y) : S⁻¹ * h y = g y.val := by simp [h]
      simpa only [he] using hfix i j

end OMA.Mo350917

open OMA.Mo350917

theorem OMA.solution : type_of% @OMA.S_mo_350917.main := by
  intro n m ρ hρ i j
  let v : (Fin n × Fin n) → SL n → ℝ := fun p g => g.val p.1 p.2
  let F := MvPolynomial.aeval (R := ℝ) v
  let A := F.range
  have hcoords : EntriesIn A (fun g : SL n => g.val) := by
    intro a b
    exact ⟨MvPolynomial.X (a, b), MvPolynomial.aeval_X v (a, b)⟩
  have h := image_entries_in n m ρ hρ A id hcoords i j
  obtain ⟨P, hP⟩ := (AlgHom.mem_range F).mp h
  refine ⟨P, fun g => ?_⟩
  let e := Pi.evalAlgHom ℝ (fun _ : SL n => ℝ) g
  have he := DFunLike.congr_fun (MvPolynomial.comp_aeval v e) P
  change e (F P) = MvPolynomial.aeval (fun p => g.val p.1 p.2) P at he
  rw [hP, MvPolynomial.aeval_def, Algebra.algebraMap_self] at he
  exact he
