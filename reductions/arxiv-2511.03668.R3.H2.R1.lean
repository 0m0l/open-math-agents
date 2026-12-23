import OMAReductions.R_arxiv_2511_03668_R3

/-!
# Finite distance ratios in the open range of two-distance Borsuk

We use the Larman–Rogers–Seidel phenomenon (see H. Nozaki,
https://arxiv.org/abs/0912.2387 for the polynomial and rank approach).
The short-edge integer matrix gives algebraic integrality. Subtracting column
means gives a rational matrix with a majority eigenvalue, hence rationality.
A signed matrix and a trace estimate retain a bound depending on the size.
The two remaining coloring statements are open here.
-/

namespace OMA.R_arxiv_2511_03668_R3_H2_R1

open Matrix Polynomial

/-- Each copy of a real algebraic root costs a full minimal polynomial over ℚ. -/
lemma power_dvd {x : ℝ} (hx : IsIntegral ℚ x) (m : ℕ) (f : ℚ[X]) (hf : f ≠ 0)
    (hm : m ≤ rootMultiplicity x (f.map (algebraMap ℚ ℝ))) :
    minpoly ℚ x ^ m ∣ f := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    have hr := (rootMultiplicity_pos (map_ne_zero hf)).mp (Nat.zero_lt_succ m |>.trans_le hm)
    rw [IsRoot, eval_map_algebraMap] at hr
    obtain ⟨g, rfl⟩ := minpoly.dvd ℚ x hr
    have hne := map_ne_zero (f := algebraMap ℚ ℝ) hf
    rw [Polynomial.map_mul] at hne hm
    rw [rootMultiplicity_mul hne] at hm
    have h1 := rootMultiplicity_le_one_of_separable
      ((minpoly.irreducible hx).separable.map (f := algebraMap ℚ ℝ)) x
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih g (right_ne_zero_of_mul hf) (by omega))

variable {V : Type} [Fintype V] [DecidableEq V]

lemma mult_bound (M : Matrix V V ℝ) (x : ℝ) :
    Fintype.card V ≤ (M - x • (1 : Matrix V V ℝ)).rank +
      rootMultiplicity x M.charpoly := by
  have h := LinearMap.finrank_eigenspace_le M.toLin' x
  rw [Module.End.eigenspace_def, Matrix.charpoly_toLin'] at h
  have e := LinearMap.finrank_range_add_finrank_ker (M - x • (1 : Matrix V V ℝ)).toLin'
  rw [Module.finrank_pi] at e
  change Module.finrank ℝ (M - x • (1 : Matrix V V ℝ)).toLin'.range +
    Module.finrank ℝ (M - x • (1 : Matrix V V ℝ)).toLin'.ker = Fintype.card V at e
  refine e.ge.trans (Nat.add_le_add_left ?_ _)
  rw [map_sub, map_smul, Matrix.toLin'_one]
  exact h

lemma integer_of_rank (A : Matrix V V ℤ) (C : Matrix V V ℚ) (x : ℝ)
    (ha : (A.map (algebraMap ℤ ℝ) - x • (1 : Matrix V V ℝ)).rank < Fintype.card V)
    (hc : 2 * (C.map (algebraMap ℚ ℝ) - x • (1 : Matrix V V ℝ)).rank < Fintype.card V) :
    ∃ z : ℤ, (z : ℝ) = x := by
  have hab := mult_bound (A.map (algebraMap ℤ ℝ)) x
  rw [Matrix.charpoly_map] at hab
  have hi : IsIntegral ℤ x := by
    have hr := (rootMultiplicity_pos (A.charpoly_monic.map (algebraMap ℤ ℝ)).ne_zero
      (x := x)).mp (by omega)
    rw [IsRoot, eval_map_algebraMap] at hr
    exact ⟨_, A.charpoly_monic, hr⟩
  have hq : IsIntegral ℚ x := hi.tower_top
  have hcb := mult_bound (C.map (algebraMap ℚ ℝ)) x
  rw [Matrix.charpoly_map] at hcb
  have hd := natDegree_le_of_dvd (power_dvd hq _ C.charpoly C.charpoly_monic.ne_zero
    (le_refl _)) C.charpoly_monic.ne_zero
  rw [natDegree_pow, Matrix.charpoly_natDegree_eq_dim] at hd
  have hdeg : (minpoly ℚ x).natDegree = 1 := by
    have := minpoly.natDegree_pos hq
    by_contra! h
    have hh := Nat.mul_le_mul_left (rootMultiplicity x (C.charpoly.map (algebraMap ℚ ℝ)))
      (show 2 ≤ (minpoly ℚ x).natDegree by omega)
    omega
  obtain ⟨r, rfl⟩ := minpoly.natDegree_eq_one_iff.mp hdeg
  have hir : IsIntegral ℤ r := by
    obtain ⟨f, hm, he⟩ := hi
    refine ⟨f, hm, (algebraMap ℚ ℝ).injective ?_⟩
    change (algebraMap ℚ ℝ) (aeval r f) = _
    rw [map_zero, ← aeval_algebraMap_apply]
    exact he
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hir
  exact ⟨z, by simp⟩

/-- Trace bound via Cauchy-Schwarz on the nonzero spectrum. -/
lemma trace_bound (M : Matrix V V ℝ) (h : M.IsHermitian) :
    M.trace ^ 2 ≤ (M.rank : ℝ) * (M * M).trace := by
  classical
  have hs : (M * M).trace = ∑ i, h.eigenvalues i ^ 2 := by
    conv_lhs => rw [h.spectral_theorem, ← map_mul, Matrix.diagonal_mul_diagonal]
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
    simp [Matrix.trace_diagonal, sq]
  rw [hs, h.trace_eq_sum_eigenvalues, h.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have ht := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => if h.eigenvalues i ≠ 0 then (1 : ℝ) else 0) h.eigenvalues
  have he (i : V) :
      (if h.eigenvalues i ≠ 0 then (1 : ℝ) else 0) * h.eigenvalues i = h.eigenvalues i := by
    split <;> grind
  simp_rw [he] at ht
  simp only [ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), ← Finset.sum_filter] at ht
  simpa using ht

lemma sign_bound (M : Matrix V V ℝ) (h : M.IsHermitian) (r : ℕ) (hr : M.rank ≤ r)
    (t : ℝ) (hd : ∀ i, M i i = t) (ho : ∀ i j, i ≠ j → M i j ^ 2 = 1)
    (hn : 0 < Fintype.card V) :
    ((Fintype.card V : ℝ) - r) * t ^ 2 ≤ r * ((Fintype.card V : ℝ) - 1) := by
  have hp : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hn
  have h1 : M.trace = (Fintype.card V : ℝ) * t := by simp [Matrix.trace, hd]
  have h2 : (M * M).trace = (Fintype.card V : ℝ) * (t ^ 2 + (Fintype.card V : ℝ) - 1) := by
    have he (i j : V) : M i j * M j i = (if i = j then t ^ 2 - 1 else 0) + 1 := by
      have hij : M j i = M i j := by simpa using congrArg (fun N => N i j) h.eq
      rw [hij, ← sq]
      split
      · subst j; rw [hd]; ring
      · rw [ho i j (by assumption), zero_add]
    have he' (i : V) : (M * M) i i = t ^ 2 + (Fintype.card V : ℝ) - 1 := by
      simp [Matrix.mul_apply, he, Finset.sum_add_distrib]
      ring
    simp [Matrix.trace, he']
    ring
  have hu := trace_bound M h
  have hnn : 0 ≤ (M * M).trace := by
    rw [h2]
    have : 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    exact mul_nonneg hp.le (by nlinarith)
  have hv := hu.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) hnn)
  rw [h1, h2] at hv
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [hv]

variable {d : ℕ}

omit [DecidableEq V] in
lemma affine_rank (M : Matrix V V ℝ) (q r : V → ℝ) (u v : V → Fin d → ℝ)
    (he : ∀ i j, M i j = q i + r j + ∑ l, u i l * v j l) : M.rank ≤ d + 2 := by
  let L : Matrix V (Option (Option (Fin d))) ℝ :=
    Matrix.of fun i w => Option.elim w 1 (fun z => Option.elim z (q i) (u i))
  let R : Matrix (Option (Option (Fin d))) V ℝ :=
    Matrix.of fun z j => Option.elim z (r j) (fun w => Option.elim w 1 (v j))
  have e : M = L * R := by
    ext i j
    simp [L, R, he, Matrix.mul_apply, Fintype.sum_option, add_left_comm, add_assoc]
  rw [e]
  simpa using (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width

omit [DecidableEq V] in
lemma linear_rank (M : Matrix V V ℝ) (q : V → ℝ) (u v : V → Fin d → ℝ)
    (he : ∀ i j, M i j = q i + ∑ l, u i l * v j l) : M.rank ≤ d + 1 := by
  let L : Matrix V (Option (Fin d)) ℝ := Matrix.of fun i z => Option.elim z (q i) (u i)
  let R : Matrix (Option (Fin d)) V ℝ := Matrix.of fun z j => Option.elim z 1 (v j)
  have e : M = L * R := by
    ext i j
    simp [L, R, he, Matrix.mul_apply, Fintype.sum_option]
  rw [e]
  simpa using (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width

/-- Subtract column means from the short-edge matrix before shifting.
This saves one dimension in the rationality argument. -/
lemma center_rank (A : Matrix V V ℤ) (k : ℝ) (q r : V → ℝ) (u v : V → Fin d → ℝ)
    (hn : 0 < Fintype.card V)
    (he : ∀ i j, (A i j : ℝ) + k * (if i = j then 1 else 0) =
      q i + r j + ∑ l, u i l * v j l) :
    ∃ C : Matrix V V ℚ, (C.map (algebraMap ℚ ℝ) - (-k) • (1 : Matrix V V ℝ)).rank ≤ d + 1 := by
  let n : ℝ := Fintype.card V
  have hp : n ≠ 0 := by unfold n; positivity
  let C : Matrix V V ℚ := Matrix.of fun i j =>
    (A i j : ℚ) - (∑ z, (A z j : ℚ)) / Fintype.card V
  refine ⟨C, linear_rank _ (fun i => q i - (∑ z, q z) / n + k / n)
    (fun i l => u i l - (∑ z, u z l) / n) v ?_⟩
  intro i j
  have hcol : (∑ z, (A z j : ℝ)) + k =
      (∑ z, q z) + n * r j + ∑ l, (∑ z, u z l) * v j l := by
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun z _ => he z j)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    rw [Finset.sum_comm (f := fun z l => u z l * v j l)] at hs
    simp_rw [← Finset.sum_mul] at hs
    exact hs
  simp only [C, Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, map_div₀, map_sub, map_sum, map_intCast, map_natCast]
  simp_rw [sub_mul, div_mul_eq_mul_div, Finset.sum_sub_distrib, ← Finset.sum_div]
  change (A i j : ℝ) - (∑ z, (A z j : ℝ)) / n - -k * _ = _
  rw [show (∑ z, (A z j : ℝ)) = _ from eq_sub_of_add_eq hcol]
  have e := he i j
  field_simp
  linear_combination n * e

/- Coordinates give a row term, a column term and d products.
See also @zxcipo753's expansion in the parent reduction (PR 280379). -/
omit [Fintype V] [DecidableEq V] in
lemma distance_form (v : V → EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    ∃ (q r : V → ℝ) (u w : V → Fin d → ℝ), ∀ i j,
      s - t * dist (v i) (v j) ^ 2 = q i + r j + ∑ l, u i l * w j l := by
  refine ⟨fun i => s - t * ∑ l, (v i l) ^ 2, fun j => -t * ∑ l, (v j l) ^ 2,
    fun i l => 2 * t * v i l, fun j l => v j l, ?_⟩
  intro i j
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have e (l : Fin d) : dist (v i l) (v j l) ^ 2 =
      (v i l) ^ 2 + (v j l) ^ 2 - 2 * (v i l * v j l) := by
    rw [Real.dist_eq, sq_abs]; ring
  simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum]
  ring

lemma ratio_integer (v : V → EuclideanSpace ℝ (Fin d)) (hn : 2*d + 3 ≤ Fintype.card V)
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hd : ∀ i j, i ≠ j → dist (v i) (v j) = a ∨ dist (v i) (v j) = b) :
    ∃ z : ℤ, (z : ℝ) = b^2 / (b^2 - a^2) := by
  classical
  let k := b^2 / (b^2 - a^2)
  let A : Matrix V V ℤ :=
    Matrix.of fun i j => if i ≠ j ∧ dist (v i) (v j) = a then 1 else 0
  obtain ⟨q, r, u, w, he⟩ := distance_form v k (1 / (b^2 - a^2))
  have hg : 0 < b^2 - a^2 := by nlinarith
  have hA (i j : V) : (A i j : ℝ) + k * (if i = j then 1 else 0) =
      q i + r j + ∑ l, u i l * w j l := by
    rw [← he]
    by_cases hij : i = j
    · subst j; simp [A]
    rcases hd i j hij with e | e
    · simp [A, hij, e, k]
      field_simp
    · simp [A, hij, e, hab.ne', k]
      ring
  obtain ⟨C, hc⟩ := center_rank A k q r u w (by omega) hA
  have hr : (A.map (algebraMap ℤ ℝ) - (-k) • (1 : Matrix V V ℝ)).rank ≤ d + 2 := by
    apply affine_rank _ q r u w
    intro i j
    simpa [Matrix.one_apply] using hA i j
  obtain ⟨z, hz⟩ := integer_of_rank A C (-k) (by omega) (by omega)
  exact ⟨-z, by rw [Int.cast_neg, hz, neg_neg]⟩

omit [DecidableEq V] in
lemma ratio_bound (v : V → EuclideanSpace ℝ (Fin d)) (hn : 2*d + 3 ≤ Fintype.card V)
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hd : ∀ i j, i ≠ j → dist (v i) (v j) = a ∨ dist (v i) (v j) = b) :
    ((Fintype.card V : ℝ) - (d + 2 : ℕ)) * (2 * (b^2 / (b^2 - a^2)) - 1)^2 ≤
      ((d + 2 : ℕ) : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  classical
  let k := b^2 / (b^2 - a^2)
  let t := 2 * k - 1
  let M : Matrix V V ℝ := Matrix.of fun i j =>
    t - 2 / (b^2 - a^2) * dist (v i) (v j) ^ 2
  have hM : M.IsHermitian := by
    ext i j
    simp [M, dist_comm (v j) (v i)]
  obtain ⟨q, r, u, w, he⟩ := distance_form v t (2 / (b^2 - a^2))
  have hr : M.rank ≤ d + 2 := affine_rank M q r u w he
  refine sign_bound M hM (d + 2) hr t (by simp [M]) ?_ (by omega)
  intro i j hij
  have hg : 0 < b^2 - a^2 := by nlinarith
  rcases hd i j hij with e | e
  · have : M i j = 1 := by
      simp only [M, Matrix.of_apply, e, t, k]
      field_simp
      ring
    rw [this, one_pow]
  · have : M i j = -1 := by
      simp only [M, Matrix.of_apply, e, t, k]
      ring
    rw [this]; norm_num

lemma finite_ratios (X : Finset (EuclideanSpace ℝ (Fin d))) (hn : 2*d + 3 ≤ X.card)
    (hdim : d ≤ 63) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hd : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ 6 ∧ (k : ℝ) * a^2 + b^2 = k * b^2 ∧
      (X.card - (d + 2)) * (2*k - 1)^2 ≤ (d + 2) * (X.card - 1) := by
  classical
  have hn' : 2*d + 3 ≤ Fintype.card X := by simpa using hn
  have he (i j : X) (hne : i ≠ j) :=
    hd i i.property j j.property (fun e => hne (Subtype.ext e))
  obtain ⟨z, hz⟩ := ratio_integer (fun i : X => i.1) hn' a b ha hab he
  have hg : 0 < b^2 - a^2 := by nlinarith
  have h1 : (1 : ℝ) < z := by rw [hz, lt_div_iff₀ hg]; nlinarith
  have h2 : 1 < z := by exact_mod_cast h1
  let k := z.toNat
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hk' : (k : ℝ) = b^2 / (b^2 - a^2) := by
    rw [← hz]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ z)
  have htr := ratio_bound (fun i : X => i.1) hn' a b ha hab he
  rw [Fintype.card_coe, ← hk'] at htr
  have hs : (X.card - (d + 2)) * (2*k - 1)^2 ≤ (d + 2) * (X.card - 1) := by
    exact_mod_cast (show (((X.card - (d + 2)) * (2*k - 1)^2 : ℕ) : ℝ) ≤
      (((d + 2) * (X.card - 1) : ℕ) : ℝ) by
        push_cast [Nat.cast_sub (show d + 2 ≤ X.card by omega),
          Nat.cast_sub (show 1 ≤ 2*k by omega), Nat.cast_sub (show 1 ≤ X.card by omega)]
        push_cast at htr
        exact htr)
  refine ⟨k, hk, ?_, ?_, hs⟩
  · by_contra! h
    have hl : 169 ≤ (2*k - 1)^2 := by
      simpa using Nat.pow_le_pow_left (show 13 ≤ 2*k - 1 by omega) 2
    have hlow := Nat.mul_le_mul_left (X.card - (d + 2)) hl
    have hupp := Nat.mul_le_mul_right (X.card - 1) (show d + 2 ≤ 65 by omega)
    omega
  · have := (eq_div_iff hg.ne').mp hk'
    linarith

/-- Small sets need no arithmetic restriction on their distances. -/
def H1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → d ≤ 63 → ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
    d + 2 ≤ X.card → X.card ≤ 2*d + 2 → X.card ≤ (d + 2).choose 2 →
    ∀ a b : ℝ, 0 < a → a < b →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) →
      ∃ c : X → Fin (d + 1), ∀ x y : X, dist x.1 y.1 = b → c x ≠ c y

/-- Larger sets need only five squared distance ratios, subject to the trace bound. -/
def H2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → d ≤ 63 → ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
    2*d + 3 ≤ X.card → X.card ≤ (d + 2).choose 2 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 6 →
      (X.card - (d + 2)) * (2*k - 1)^2 ≤ (d + 2) * (X.card - 1) →
    ∀ a b : ℝ, 0 < a → a < b → (k : ℝ) * a^2 + b^2 = k * b^2 →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) →
      ∃ c : X → Fin (d + 1), ∀ x y : X, dist x.1 y.1 = b → c x ≠ c y

theorem necessary (h : OMA.R_arxiv_2511_03668_R3.H2) : H1 ∧ H2 := by
  constructor
  · intro d hd hu X hl _ hb
    exact h d hd hu X hl hb
  · intro d hd hu X hl hb k _ _ _ a b ha hab _ he
    exact h d hd hu X (by omega) hb a b ha hab he

theorem main : H1 → H2 → OMA.R_arxiv_2511_03668_R3.H2 := by
  intro h1 h2 d hd hu X hl hb a b ha hab he
  by_cases hs : X.card ≤ 2*d + 2
  · exact h1 d hd hu X hl hs hb a b ha hab he
  have hn : 2*d + 3 ≤ X.card := by omega
  obtain ⟨k, hk, hk', eq, ht⟩ := finite_ratios X hn hu a b ha hab he
  exact h2 d hd hu X hn hb k hk hk' ht a b ha hab eq he

end OMA.R_arxiv_2511_03668_R3_H2_R1

