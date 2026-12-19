import OMAStatements.S_mo_365993

/-!
Crux. For all signatures (p,q) and all Hausdorff connected smooth
three-dimensional manifolds M with metric g : PseudoRiemannianMetric
3 M p q, let W be the real span of the complete Killing fields.
Suppose evaluation of W onto T_y M is surjective for every y : M.
For any x : M, any signs s : Fin 3 → ℝ with s i * s i = 1, and any
linear isomorphism e taking the coordinate metric at x to diagonal s,
write ev for evaluation at x in these coordinates. Suppose that W
has dimension five, D : W →ₗ[ℝ] Skew s makes (D, ev) injective, and
the normalized jets of every bracket Z = [X,Y] satisfy
ev Z = D X *ᵥ ev Y - D Y *ᵥ ev X and
(D Z) i j = (D X * D Y - D Y * D X) i j +
  κ * s j * (ev Y i * ev X j - ev X i * ev Y j)
for all X Y : W and i j : Fin 3. If κ = s 0 * s 1 * s 2 * r² for
some nonzero real r, these hypotheses are contradictory.
This is curved_split_gap below. The split jets supply a complete
frame. A null pair in the complementary plane determines a smooth
field commuting with that frame, which is itself complete.
-/

open scoped Manifold ContDiff BigOperators Matrix Topology
open OMA.S_mo_365993

private abbrev Skew {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) :=
  skewAdjointMatricesLieSubalgebra (Matrix.diagonal s)

private theorem mem_skew {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℝ}
    (A : Matrix ι ι ℝ) :
    A ∈ Skew s ↔ ∀ i j, s i * A i j + s j * A j i = 0 := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change Aᵀ * Matrix.diagonal s = Matrix.diagonal s * (-A) ↔ _
  constructor
  · intro h i j
    have h' := congrArg (fun B : Matrix ι ι ℝ ↦ B i j) h
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
      Matrix.neg_apply] at h'
    linarith only [h']
  · intro h
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
      Matrix.neg_apply]
    linarith only [h i j]

private def elementary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℝ) (i j : ι) : Skew s :=
  ⟨s j • Matrix.single i j 1 - s i • Matrix.single j i 1, by
    rw [mem_skew]
    intro a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    by_cases h₁ : a = i <;> by_cases h₂ : b = j <;>
      by_cases h₃ : a = j <;> by_cases h₄ : b = i <;>
      simp_all [eq_comm] <;> ring⟩

private theorem elementary_bracket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℝ) {i j k l : ι} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) :
    ⁅elementary s i k, elementary s j l⁆ =
      if k = l then (-s k) • elementary s i j else 0 := by
  classical
  by_cases hkl : k = l
  · subst l
    simp only [if_pos rfl]
    apply Subtype.ext
    change ⁅_, _⁆ = (-s k) • ((s j • Matrix.single i j 1 -
      s i • Matrix.single j i 1) : Matrix ι ι ℝ)
    simp [elementary, LieRing.of_associative_ring_bracket, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm, hij, hik, hjk, hij.symm, hik.symm, hjk.symm,
      smul_smul]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.single_apply]
    split_ifs <;> ring
  · simp only [if_neg hkl]
    apply Subtype.ext
    change ⁅_, _⁆ = (0 : Matrix ι ι ℝ)
    simp [elementary, LieRing.of_associative_ring_bracket, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm, hij, hik, hil, hjk, hjl, hkl,
      hij.symm, hik.symm, hil.symm, hjk.symm, hjl.symm, Ne.symm hkl]

private theorem elementary_reconstruct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℝ) (hs : ∀ i, s i * s i = 1) (A : Skew s) :
    A = ∑ i, ∑ j, ((s j * (A : Matrix ι ι ℝ) i j) / 2) • elementary s i j := by
  have hA := (mem_skew (A : Matrix ι ι ℝ)).mp A.property
  apply Subtype.ext
  change (A : Matrix ι ι ℝ) = _
  let incl : Skew s →ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun := fun B ↦ B.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  change incl A = incl _
  simp only [map_sum, map_smul]
  change (A : Matrix ι ι ℝ) = ∑ i, ∑ j,
    ((s j * (A : Matrix ι ι ℝ) i j) / 2) • (elementary s i j : Matrix ι ι ℝ)
  ext a b
  simp only [elementary, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  simp_rw [mul_sub, Finset.sum_sub_distrib, Matrix.single_apply]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm, ite_and, mul_ite]
  have h := hA a b
  linear_combination ((A : Matrix ι ι ℝ) a b / 2) * (hs a).symm +
    ((A : Matrix ι ι ℝ) a b / 2) * (hs b).symm +
    s a / 2 * h

private theorem kernel_closed_forbids_diagonal {L : Type*}
    [LieRing L] [LieAlgebra ℝ L]
    (f : L →ₗ[ℝ] ℝ)
    (closed : ∀ a b, f a = 0 → f b = 0 → f ⁅a, b⁆ = 0)
    (u v : Fin 3 → L) (d : Fin 3 → ℝ)
    (pairing : ∀ i j, f ⁅u i, v j⁆ = if i = j then d i else 0)
    (nonzero : ∀ i, d i ≠ 0) : False := by
  let e := (d 0)⁻¹ • ⁅u 0, v 0⁆
  have he : f e = 1 := by simp [e, pairing, nonzero]
  let s : (Fin 3 → ℝ) →ₗ[ℝ] L :=
    ∑ i, (LinearMap.proj i).smulRight (u i)
  have hs (c : Fin 3 → ℝ) : s c = ∑ i, c i • u i := by simp [s]
  let t : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun c ↦ (f (s c), f ⁅s c, e⁆)
      map_add' := by simp [add_lie]
      map_smul' := by simp [smul_lie] }
  have hinj : Function.Injective t := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro c hc
    change t c = 0 at hc
    have hc₁ : f (s c) = 0 := congrArg Prod.fst hc
    have hc₂ : f ⁅s c, e⁆ = 0 := congrArg Prod.snd hc
    ext j
    change c j = 0
    have hv : f (v j - f (v j) • e) = 0 := by simp [he]
    have hz := closed (s c) (v j - f (v j) • e) hc₁ hv
    rw [lie_sub, lie_smul, map_sub, map_smul, hc₂, smul_zero, sub_zero] at hz
    have hpair : f ⁅s c, v j⁆ = c j * d j := by
      simp [hs, sum_lie, smul_lie, pairing, mul_ite]
    exact (mul_eq_zero.mp (hpair.symm.trans hz)).resolve_right (nonzero j)
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  simp [Module.finrank_prod, Module.finrank_pi] at h

private theorem orthogonal_no_hyperplane
    {n : ℕ} (hn : 5 ≤ n) (s : Fin n → ℝ) (hs : ∀ i, s i * s i = 1)
    (f : Skew s →ₗ[ℝ] ℝ)
    (closed : ∀ a b, f a = 0 → f b = 0 → f ⁅a, b⁆ = 0) : f = 0 := by
  classical
  by_contra hf
  obtain ⟨i, j, hij⟩ : ∃ i j, f (elementary s i j) ≠ 0 := by
    by_contra! h
    apply hf
    ext A
    rw [elementary_reconstruct s hs A]
    simp [h]
  have hne : i ≠ j := by
    intro heq
    subst j
    apply hij
    have hz : elementary s i i = 0 := Subtype.ext (by simp [elementary])
    rw [hz, map_zero]
  let t : Finset (Fin n) := (Finset.univ.erase i).erase j
  have ht : t.card = n - 1 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  let idx (k : Fin 3) : t := (Finset.equivFin t).symm (Fin.castLE (by omega) k)
  have hi (k : Fin 3) : (idx k : Fin n) ≠ i :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp (idx k).property).2).1
  have hj (k : Fin 3) : (idx k : Fin n) ≠ j :=
    (Finset.mem_erase.mp (idx k).property).1
  have hinj : Function.Injective (fun k : Fin 3 ↦ (idx k : Fin n)) := by
    intro a b hab
    exact Fin.ext (congrArg (fun z : Fin t.card ↦ z.val)
      ((Finset.equivFin t).symm.injective (Subtype.ext hab)))
  apply kernel_closed_forbids_diagonal f closed
    (fun k ↦ elementary s i (idx k)) (fun k ↦ elementary s j (idx k))
    (fun k ↦ -s (idx k) * f (elementary s i j))
  · intro a b
    rw [elementary_bracket s hne (hi a).symm (hi b).symm (hj a).symm (hj b).symm]
    by_cases hab : a = b
    · subst b
      simp
    · have hab' : (idx a : Fin n) ≠ ↑(idx b) := fun h ↦ hab (hinj h)
      rw [if_neg hab', if_neg hab, map_zero]
  · intro k
    apply mul_ne_zero _ hij
    have h := hs (idx k)
    intro hz
    rw [neg_eq_zero.mp hz, zero_mul] at h
    norm_num at h

open Set Filter

private theorem finrank_skew {ι : Type*} [Fintype ι] [LinearOrder ι]
    (s : ι → ℝ) (hs : ∀ i, s i * s i = 1) :
    Module.finrank ℝ (Skew s) = (Fintype.card ι).choose 2 := by
  let P := {ij : ι × ι // ij.1 < ij.2}
  let f : Skew s →ₗ[ℝ] (P → ℝ) :=
    { toFun := fun A ij ↦ A.val ij.val.1 ij.val.2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro A hA
    change f A = 0 at hA
    have huv := (mem_skew A.val).mp A.property
    have hu (i j : ι) (h : i < j) : A.val i j = 0 :=
      congrFun hA ⟨(i, j), h⟩
    apply Subtype.ext
    ext i j
    change A.val i j = 0
    rcases lt_trichotomy i j with h | h | h
    · exact hu i j h
    · subst j
      have h' := huv i i
      rw [← two_mul, mul_eq_zero] at h'
      have hn : s i ≠ 0 := by intro hz; simpa [hz] using hs i
      exact (mul_eq_zero.mp (h'.resolve_left two_ne_zero)).resolve_left hn
    · have h' := huv i j
      rw [hu j i h, mul_zero, add_zero, mul_eq_zero] at h'
      have hn : s i ≠ 0 := by intro hz; simpa [hz] using hs i
      exact h'.resolve_left hn
  have hsurj : Function.Surjective f := by
    intro z
    let A : Matrix ι ι ℝ := Matrix.of fun i j ↦
      if h : i < j then z ⟨(i, j), h⟩
      else if h' : j < i then -s i * s j * z ⟨(j, i), h'⟩ else 0
    have hA : A ∈ Skew s := by
      rw [mem_skew]
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · change s i * (if h : i < j then _ else _) +
          s j * (if h : j < i then _ else _) = 0
        simp only [h, h.asymm, dite_true, dite_false]
        linear_combination s i * z ⟨(i, j), h⟩ * (hs j).symm
      · subst j
        simp [A]
      · change s i * (if h : i < j then _ else _) +
          s j * (if h : j < i then _ else _) = 0
        simp only [h, h.asymm, dite_true, dite_false]
        linear_combination s j * z ⟨(j, i), h⟩ * (hs i).symm
    refine ⟨⟨A, hA⟩, ?_⟩
    funext ij
    change A ij.val.1 ij.val.2 = z ij
    simp [A, ij.property]
  have h := (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq
  rw [h, Module.finrank_pi]
  change Fintype.card {ij : ι × ι // ij.1 < ij.2} = _
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt]

private theorem quotient_line_functional {L : Type*} [AddCommGroup L] [Module ℝ L]
    (V : Submodule ℝ L) (hV : Module.finrank ℝ (L ⧸ V) = 1) :
    ∃ f : L →ₗ[ℝ] ℝ, f ≠ 0 ∧ LinearMap.ker f = V := by
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hV
  let f : L →ₗ[ℝ] ℝ := e.symm.toLinearMap.comp V.mkQ
  have hker : LinearMap.ker f = V := by
    ext x
    change e.symm (V.mkQ x) = 0 ↔ x ∈ V
    rw [map_eq_zero_iff e.symm e.symm.injective]
    exact Submodule.Quotient.mk_eq_zero V
  refine ⟨f, ?_, hker⟩
  intro hf
  obtain ⟨x, hx⟩ := V.mkQ_surjective (e 1)
  have h : f x = 1 := by change e.symm (V.mkQ x) = 1; simp [hx]
  simp [hf] at h

private theorem invariant_hyperplane_impossible
    {n : ℕ} (hn : 3 ≤ n) (s : Fin n → ℝ) (hs : ∀ i, s i * s i = 1)
    (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hf : f ≠ 0)
    (stable : ∀ (A : Skew s) (v : Fin n → ℝ), f v = 0 → f (A.val *ᵥ v) = 0) :
    False := by
  classical
  let b (i : Fin n) : Fin n → ℝ := Pi.single i 1
  obtain ⟨k, hk⟩ : ∃ k, f (b k) ≠ 0 := by
    by_contra! h
    apply hf
    apply LinearMap.ext
    intro v
    have hv : v = ∑ i, v i • b i := by
      funext i
      simp [b, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq', mul_ite]
    rw [hv]
    simp [h]
  let t : Finset (Fin n) := Finset.univ.erase k
  have ht : t.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < t.card by omega)
  have hik := (Finset.mem_erase.mp hi).1
  have hjk := (Finset.mem_erase.mp hj).1
  have hact (x y l : Fin n) :
      (elementary s x y).val *ᵥ b l =
        (if y = l then s y • b x else 0) - (if x = l then s x • b y else 0) := by
    funext a
    simp only [elementary, Matrix.mulVec_sub, Pi.sub_apply]
    simp [b, Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply,
      ite_and, ite_smul, smul_ite, mul_ite, Finset.sum_ite_eq, eq_comm]
    split_ifs <;> simp_all [Pi.single_apply, eq_comm]
  have hsz (i : Fin n) : s i ≠ 0 := by intro h; simpa [h] using hs i
  have hfzero : f (b i) = 0 := by
    let v := b j - (f (b j) / f (b k)) • b k
    have hv : f v = 0 := by simp [v, div_mul_cancel₀ _ hk]
    have hh := stable (elementary s i j) v hv
    change f ((elementary s i j).val *ᵥ (b j - (f (b j) / f (b k)) • b k)) = 0 at hh
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hact, hact] at hh
    simpa [hik, hjk, hij, hsz j] using hh
  have h := stable (elementary s i k) (b i) hfzero
  rw [hact] at h
  simp [hik.symm, hsz i, hk] at h


private theorem elementary_flip {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℝ) (i j : ι) : elementary s i j = -elementary s j i := by
  apply Subtype.ext
  change s j • Matrix.single i j 1 - s i • Matrix.single j i 1 =
    -(s i • Matrix.single j i 1 - s j • Matrix.single i j 1)
  abel

private theorem elementary_chain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℝ) {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    ⁅elementary s i j, elementary s j k⁆ = s j • elementary s i k := by
  rw [elementary_flip s j k, lie_neg,
    elementary_bracket s hki.symm hij hij hjk.symm hjk.symm, if_pos rfl,
    neg_smul, neg_neg]

private theorem kernel_closed_cyclic {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (f : L →ₗ[ℝ] ℝ)
    (closed : ∀ a b, f a = 0 → f b = 0 → f ⁅a, b⁆ = 0)
    (u v w : L) (c : ℝ) (hc : c ≠ 0)
    (huv : ⁅u, v⁆ = c • w) (hvw : ⁅v, w⁆ = c • u) (hwu : ⁅w, u⁆ = c • v) :
    f w = 0 := by
  have h := closed (f w • u - f u • w) (f w • v - f v • w)
    (by simp [mul_comm]) (by simp [mul_comm])
  have huw : ⁅u, w⁆ = -c • v := by rw [← lie_skew u w, hwu, neg_smul]
  have hwv : ⁅w, v⁆ = -c • u := by rw [← lie_skew w v, hvw, neg_smul]
  simp only [sub_lie, lie_sub, smul_lie, lie_smul, lie_self, smul_zero, sub_zero,
    huv, huw, hwv, map_smul, map_sub, smul_eq_mul] at h
  have H : c * f w * (f u ^ 2 + f v ^ 2 + f w ^ 2) = 0 := by linear_combination h
  by_contra hw
  have hsum := (mul_eq_zero.mp H).resolve_left (mul_ne_zero hc hw)
  apply hw
  nlinarith [sq_nonneg (f u), sq_nonneg (f v), sq_nonneg (f w)]

private theorem orthogonal_no_hyperplane_of_three_signs
    {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, s i * s i = 1)
    (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (hsij : s i = s j) (hsjk : s j = s k)
    (f : Skew s →ₗ[ℝ] ℝ)
    (closed : ∀ a b, f a = 0 → f b = 0 → f ⁅a, b⁆ = 0) : f = 0 := by
  classical
  by_contra hf
  have hsn (l : Fin n) : s l ≠ 0 := by
    intro h
    simpa [h] using hs l
  have huv : ⁅elementary s i j, elementary s j k⁆ = -s i • elementary s k i := by
    rw [elementary_chain s hij hjk hki, elementary_flip s i k, smul_neg, ← neg_smul, hsij]
  have hvw : ⁅elementary s j k, elementary s k i⁆ = -s i • elementary s i j := by
    rw [elementary_chain s hjk hki hij, elementary_flip s j i, smul_neg, ← neg_smul, ← hsjk, ← hsij]
  have hwu : ⁅elementary s k i, elementary s i j⁆ = -s i • elementary s j k := by
    rw [elementary_chain s hki hij hjk, elementary_flip s k j, smul_neg, ← neg_smul]
  have hij0 := kernel_closed_cyclic f closed _ _ _ _ (neg_ne_zero.mpr (hsn i)) hvw hwu huv
  obtain ⟨D, hD⟩ : ∃ D : Skew s, f D = 1 := by
    obtain ⟨D, hD⟩ : ∃ D : Skew s, f D ≠ 0 := by
      by_contra! h
      exact hf (LinearMap.ext h)
    exact ⟨(f D)⁻¹ • D, by simp [hD]⟩
  let weight := f ⁅elementary s i j, D⁆
  have hact (B : Skew s) : f ⁅elementary s i j, B⁆ = weight * f B := by
    have H := closed _ (B - f B • D) hij0 (by simp [hD])
    simp only [lie_sub, lie_smul, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at H
    simpa only [mul_comm, weight] using H
  have hzero (l : Fin n) : f (elementary s i l) = 0 := by
    by_cases hi : i = l
    · subst l
      have h : elementary s i i = 0 := Subtype.ext (by simp [elementary])
      rw [h, map_zero]
    by_cases hj : j = l
    · subst l
      exact hij0
    have h₁ := hact (elementary s j l)
    rw [elementary_chain s hij hj (Ne.symm hi), map_smul, smul_eq_mul] at h₁
    have h₂ := hact (elementary s i l)
    have he : ⁅elementary s i j, elementary s i l⁆ = -s i • elementary s j l := by
      rw [elementary_flip s i j, neg_lie, elementary_chain s hij.symm hi (Ne.symm hj), neg_smul]
    rw [he, map_smul, smul_eq_mul] at h₂
    have H : (weight * weight + s j * s i) * f (elementary s j l) = 0 := by
      linear_combination -weight * h₁ - s j * h₂
    rw [← hsij, hs] at H
    have hB := (mul_eq_zero.mp H).resolve_left (by
      intro h
      nlinarith [sq_nonneg weight])
    rw [hB, mul_zero] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left (hsn j)
  apply hf
  ext A
  rw [elementary_reconstruct s hs A]
  have hall (a b : Fin n) : f (elementary s a b) = 0 := by
    by_cases ha : a = i
    · subst a
      exact hzero b
    by_cases hb : b = i
    · subst b
      rw [elementary_flip s a i, map_neg, hzero, neg_zero]
    have hflip (c : Fin n) : f (elementary s c i) = 0 := by
      rw [elementary_flip s c i, map_neg, hzero, neg_zero]
    by_cases hab : a = b
    · subst b
      have h : elementary s a a = 0 := Subtype.ext (by simp [elementary])
      rw [h, map_zero]
    have H := closed _ _ (hflip a) (hflip b)
    rw [elementary_bracket s hab ha ha hb hb, if_pos rfl, map_smul, smul_eq_mul] at H
    exact (mul_eq_zero.mp H).resolve_left (neg_ne_zero.mpr (hsn i))
  simp [hall]

private theorem signed_no_hyperplane
    {n p q : ℕ} (h : 5 ≤ n ∨ 3 ≤ p ∨ 3 ≤ q) (hn : n = p + q)
    (s : Fin n → ℝ) (hs : ∀ i, s i * s i = 1)
    (hsign : ∀ i, s i = if i.val < p then -1 else 1)
    (f : Skew s →ₗ[ℝ] ℝ)
    (closed : ∀ a b, f a = 0 → f b = 0 → f ⁅a, b⁆ = 0) : f = 0 := by
  rcases h with h | h | h
  · exact orthogonal_no_hyperplane h s hs f closed
  · let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    let k : Fin n := ⟨2, by omega⟩
    apply orthogonal_no_hyperplane_of_three_signs s hs i j k (Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by decide))
      (Fin.ne_of_val_ne (show (1 : ℕ) ≠ 2 by decide))
      (Fin.ne_of_val_ne (show (2 : ℕ) ≠ 0 by decide)) _ _ f closed
    · simp only [hsign, i, j, if_pos (by omega : 0 < p), if_pos (by omega : 1 < p)]
    · simp only [hsign, j, k, if_pos (by omega : 1 < p), if_pos (by omega : 2 < p)]
  · let i : Fin n := ⟨p, by omega⟩
    let j : Fin n := ⟨p + 1, by omega⟩
    let k : Fin n := ⟨p + 2, by omega⟩
    apply orthogonal_no_hyperplane_of_three_signs s hs i j k _ _ _ _ _ f closed
    · intro H
      have H' : p = p + 1 := congrArg Fin.val H
      omega
    · intro H
      have H' : p + 1 = p + 2 := congrArg Fin.val H
      omega
    · intro H
      have H' : p + 2 = p := congrArg Fin.val H
      omega
    · simp only [hsign, i, j, Nat.lt_irrefl, Nat.not_lt_of_ge (by omega : p ≤ p + 1), if_false]
    · simp only [hsign, j, k, Nat.not_lt_of_ge (by omega : p ≤ p + 1),
        Nat.not_lt_of_ge (by omega : p ≤ p + 2), if_false]

private def skewIncl {n : ℕ} {s : Fin n → ℝ} : Skew s →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun A := A.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def skewTranspose {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, s i * s i = 1)
    (A : Skew s) : Skew s :=
  ⟨A.valᵀ, by
    rw [mem_skew]
    intro i j
    have h := (mem_skew A.val).mp A.prop i j
    simp only [Matrix.transpose_apply]
    linear_combination s i * s j * h - A.val i j * s j * (hs i) -
      A.val j i * s i * (hs j)⟩

private theorem trace_mul_transpose_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ≠ 0) : Matrix.trace (A * Aᵀ) ≠ 0 := by
  intro hz
  apply hA
  ext i j
  have H : ∑ a, ∑ b, (A a b) ^ 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hz
  have hrow : ∑ b, (A i b) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _).mp H
      i (Finset.mem_univ i)
  have hentry := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (A i b)).mp hrow
    j (Finset.mem_univ j)
  simpa using hentry

private def skewTraceDual {n : ℕ} {s : Fin n → ℝ} : Skew s →ₗ[ℝ] Module.Dual ℝ (Skew s) :=
  LinearMap.mk₂ ℝ (fun A B ↦ Matrix.trace (A.val * B.val))
    (by
      intro A B C
      change Matrix.trace ((A.val + B.val) * C.val) = _
      rw [Matrix.add_mul, Matrix.trace_add])
    (by intros; simp only [SetLike.val_smul, Matrix.smul_mul, Matrix.trace_smul])
    (by
      intro A B C
      change Matrix.trace (A.val * (B.val + C.val)) = _
      rw [Matrix.mul_add, Matrix.trace_add])
    (by intros; simp only [SetLike.val_smul, Matrix.mul_smul, Matrix.trace_smul])

private theorem skew_trace_dual_surjective {n : ℕ} {s : Fin n → ℝ}
    (hs : ∀ i, s i * s i = 1) : Function.Surjective (skewTraceDual (s := s)) := by
  have hI : Function.Injective (skewIncl (s := s)) := fun _ _ h ↦ Subtype.ext h
  letI : Module.Finite ℝ (Skew s) := Module.Finite.of_injective skewIncl hI
  have hi : Function.Injective (skewTraceDual (s := s)) := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro A hA
    by_contra hn
    have hz := LinearMap.congr_fun (LinearMap.mem_ker.mp hA) (skewTranspose hs A)
    exact trace_mul_transpose_ne_zero (fun h ↦ hn (Subtype.ext h)) hz
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj hi, Subspace.dual_finrank_eq]

private theorem trace_skew_bracket_self {n : ℕ} {s : Fin n → ℝ} (N A : Skew s) :
    skewTraceDual N ⁅N, A⁆ = 0 := by
  change Matrix.trace (N.val * (N.val * A.val - A.val * N.val)) = 0
  rw [Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero]
  calc
    _ = Matrix.trace ((N.val * A.val) * N.val) := Matrix.trace_mul_comm _ _
    _ = _ := by rw [Matrix.mul_assoc]

private theorem skew_trace_normal_mem {n : ℕ} (hn : 3 ≤ n) (s : Fin n → ℝ)
    (hs : ∀ i, s i * s i = 1) (N : Skew s)
    (closed : ∀ a b, skewTraceDual N a = 0 → skewTraceDual N b = 0 →
      skewTraceDual N ⁅a, b⁆ = 0) : skewTraceDual N N = 0 := by
  let f := skewTraceDual N
  change f N = 0
  by_contra hN
  have hker (A : Skew s) : f (A - (f A / f N) • N) = 0 := by
    simp [f, div_mul_cancel₀ _ hN]
  have hbr (A B : Skew s) : f ⁅A, B⁆ = 0 := by
    have H := closed _ _ (hker A) (hker B)
    have hl (C : Skew s) : f ⁅N, C⁆ = 0 := trace_skew_bracket_self N C
    have hr (C : Skew s) : f ⁅C, N⁆ = 0 := by
      rw [← lie_skew C N, map_neg, hl, neg_zero]
    change f ⁅A - (f A / f N) • N, B - (f B / f N) • N⁆ = 0 at H
    simpa [sub_lie, lie_sub, smul_lie, lie_smul, hl, hr] using H
  have hz (i j : Fin n) : f (elementary s i j) = 0 := by
    by_cases hij : i = j
    · subst j
      rw [show elementary s i i = 0 by apply Subtype.ext; simp [elementary], map_zero]
    have hji : j ≠ i := Ne.symm hij
    let t := (Finset.univ.erase i).erase j
    have ht : t.card = n - 1 - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
    have hkj := (Finset.mem_erase.mp hk).1
    have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have H := hbr (elementary s i k) (elementary s k j)
    rw [elementary_chain s hki.symm hkj hji, map_smul, smul_eq_mul, mul_eq_zero] at H
    exact H.resolve_left (fun h ↦ by simpa [h] using hs k)
  apply hN
  calc
    f N = f (∑ i, ∑ j, ((s j * N.val i j) / 2) • elementary s i j) :=
      congrArg f (elementary_reconstruct s hs N)
    _ = 0 := by simp [hz]

private theorem skew_hyperplane_invariants {n : ℕ} (hn : 3 ≤ n) (s : Fin n → ℝ)
    (hs : ∀ i, s i * s i = 1) (H : LieSubalgebra ℝ (Skew s))
    (hcodim : Module.finrank ℝ ((Skew s) ⧸ H.toSubmodule) = 1)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Skew s →ₗ[ℝ] E →ₗ[ℝ] E)
    (hbr : ∀ A B v, ρ ⁅A, B⁆ v = ρ A (ρ B v) - ρ B (ρ A v))
    (htrans : ∀ A u v, inner ℝ (ρ A u) v = inner ℝ u (ρ (skewTranspose hs A) v))
    (v : E) (hv : ∀ A ∈ H, ρ A v = 0) : ∀ A, ρ A v = 0 := by
  obtain ⟨f, hf, hker⟩ := quotient_line_functional H.toSubmodule hcodim
  obtain ⟨N, rfl⟩ := skew_trace_dual_surjective hs f
  have hmem (A : Skew s) : skewTraceDual N A = 0 ↔ A ∈ H := by
    change A ∈ LinearMap.ker (skewTraceDual N) ↔ A ∈ H.toSubmodule
    rw [hker]
  have hN : N ∈ H := (hmem N).mp (skew_trace_normal_mem hn s hs N
    fun A B ha hb ↦ (hmem _).mpr (H.lie_mem ((hmem _).mp ha) ((hmem _).mp hb)))
  have hN' : skewTraceDual N (skewTranspose hs N) ≠ 0 := by
    apply trace_mul_transpose_ne_zero
    intro h
    apply hf
    ext A
    change Matrix.trace (N.val * A.val) = 0
    simp [h]
  have hz : ρ (skewTranspose hs N) v = 0 := by
    have hb := hbr N (skewTranspose hs N) v
    rw [hv N hN, map_zero, sub_zero,
      hv _ ((hmem _).mp (trace_skew_bracket_self N _))] at hb
    have hh := htrans N (ρ (skewTranspose hs N) v) v
    rw [← hb, inner_zero_left] at hh
    exact inner_self_eq_zero.mp hh.symm
  intro A
  let r := skewTraceDual N A / skewTraceDual N (skewTranspose hs N)
  have ha : A - r • skewTranspose hs N ∈ H := (hmem _).mp (by simp [r, div_mul_cancel₀ _ hN'])
  have hh := hv _ ha
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hz, smul_zero,
    sub_zero] at hh
  exact hh

private abbrev TensorCoords (n d : ℕ) := (Fin d → Fin n) → ℝ

private def tensorSlot {n d : ℕ} (k : Fin d) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] TensorCoords n d →ₗ[ℝ] TensorCoords n d :=
  LinearMap.mk₂ ℝ (fun A u i ↦ ∑ a, A (i k) a * u (Function.update i k a))
    (by intro A B u; funext i; simp [add_mul, Finset.sum_add_distrib])
    (by intro c A u; funext i; simp [mul_assoc, ← Finset.mul_sum])
    (by intro A u v; funext i; simp [mul_add, Finset.sum_add_distrib])
    (by intro c A u; funext i; simp [mul_left_comm, ← Finset.mul_sum])

private theorem tensorSlot_apply {n d : ℕ} (k : Fin d)
    (A : Matrix (Fin n) (Fin n) ℝ) (u : TensorCoords n d) (i : Fin d → Fin n) :
    tensorSlot k A u i = ∑ a, A (i k) a * u (Function.update i k a) := rfl

private theorem tensorSlot_mul {n d : ℕ} (k : Fin d)
    (A B : Matrix (Fin n) (Fin n) ℝ) (u : TensorCoords n d) :
    tensorSlot k (A * B) u = tensorSlot k A (tensorSlot k B u) := by
  funext i
  simp only [tensorSlot_apply, Matrix.mul_apply, Function.update_self,
    Function.update_idem, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

private theorem tensorSlot_comm {n d : ℕ} {k l : Fin d} (hkl : k ≠ l)
    (A B : Matrix (Fin n) (Fin n) ℝ) (u : TensorCoords n d) :
    tensorSlot k A (tensorSlot l B u) = tensorSlot l B (tensorSlot k A u) := by
  funext i
  simp only [tensorSlot_apply, Function.update_of_ne hkl, Function.update_of_ne hkl.symm,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [Function.update_comm hkl]
  ring

private def tensorAction {n d : ℕ} :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] TensorCoords n d →ₗ[ℝ] TensorCoords n d :=
  ∑ k, tensorSlot k

private theorem tensorAction_bracket {n d : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) (u : TensorCoords n d) :
    tensorAction (A * B - B * A) u =
      tensorAction A (tensorAction B u) - tensorAction B (tensorAction A u) := by
  change _ = _
  simp only [tensorAction, LinearMap.sum_apply, LinearMap.coe_sum, Finset.sum_apply, map_sum]
  calc
    _ = ∑ k, (tensorSlot k A (tensorSlot k B u) - tensorSlot k B (tensorSlot k A u)) := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [map_sub, LinearMap.sub_apply, tensorSlot_mul]
    _ = _ := ?_
  rw [Finset.sum_comm (f := fun k l ↦ tensorSlot l A (tensorSlot k B u))]
  rw [← Finset.sum_sub_distrib]
  symm
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
  · intro l _ hne
    rw [tensorSlot_comm hne.symm, sub_self]
  · simp

private theorem tensorSlot_adjoint {n d : ℕ} (k : Fin d)
    (A : Matrix (Fin n) (Fin n) ℝ) (u v : TensorCoords n d) :
    (∑ i, tensorSlot k A u i * v i) = ∑ i, u i * tensorSlot k Aᵀ v i := by
  let swap : ((Fin d → Fin n) × Fin n) ≃ ((Fin d → Fin n) × Fin n) :=
    { toFun := fun a ↦ (Function.update a.1 k a.2, a.1 k)
      invFun := fun a ↦ (Function.update a.1 k a.2, a.1 k)
      left_inv := by rintro ⟨i, j⟩; simp [Function.update_idem, Function.update_eq_self]
      right_inv := by rintro ⟨i, j⟩; simp [Function.update_idem, Function.update_eq_self] }
  simp only [tensorSlot_apply, Finset.sum_mul, Finset.mul_sum]
  have hsum := Fintype.sum_equiv swap
    (fun a ↦ (A (a.1 k) a.2 * u (Function.update a.1 k a.2)) * v a.1)
    (fun a ↦ u a.1 * (Aᵀ (a.1 k) a.2 * v (Function.update a.1 k a.2))) ?_
  · simpa only [Fintype.sum_prod_type] using hsum
  rintro ⟨i,j⟩
  change (A (i k) j * u (Function.update i k j)) * v i =
    u (Function.update i k j) *
      (A (i k) (Function.update i k j k) *
        v (Function.update (Function.update i k j) k (i k)))
  rw [Function.update_self, Function.update_idem, Function.update_eq_self]
  ring

private theorem tensorAction_adjoint {n d : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (u v : TensorCoords n d) :
    (∑ i, tensorAction A u i * v i) = ∑ i, u i * tensorAction Aᵀ v i := by
  simp only [tensorAction, LinearMap.sum_apply, LinearMap.coe_sum, Finset.sum_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i k ↦ u i * tensorSlot k Aᵀ v i)]
  exact Finset.sum_congr rfl fun k _ ↦ tensorSlot_adjoint k A u v

private theorem skew_hyperplane_tensor_invariants {n d : ℕ} (hn : 3 ≤ n) (s : Fin n → ℝ)
    (hs : ∀ i, s i * s i = 1) (H : LieSubalgebra ℝ (Skew s))
    (hcodim : Module.finrank ℝ ((Skew s) ⧸ H.toSubmodule) = 1)
    (T : TensorCoords n d) (hT : ∀ A ∈ H, tensorAction (A : Skew s).val T = 0) :
    ∀ A : Skew s, tensorAction A.val T = 0 := by
  let e : EuclideanSpace ℝ (Fin d → Fin n) ≃ₗ[ℝ] TensorCoords n d :=
    (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d → Fin n)).toLinearEquiv
  let ρ : Skew s →ₗ[ℝ] (EuclideanSpace ℝ (Fin d → Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d → Fin n)) :=
    (e.symm.conjAlgEquiv ℝ).toLinearMap.comp (tensorAction.comp skewIncl)
  have hr (A : Skew s) (x : EuclideanSpace ℝ (Fin d → Fin n)) :
      e (ρ A x) = tensorAction A.val (e x) := by
    change e (e.symm (tensorAction A.val (e x))) = _
    exact e.apply_symm_apply _
  have hb (A B : Skew s) (x : EuclideanSpace ℝ (Fin d → Fin n)) :
      ρ ⁅A, B⁆ x = ρ A (ρ B x) - ρ B (ρ A x) := by
    apply e.injective
    simp only [map_sub, hr]
    exact tensorAction_bracket A.val B.val (e x)
  have ha (A : Skew s) (u v : EuclideanSpace ℝ (Fin d → Fin n)) :
      inner ℝ (ρ A u) v = inner ℝ u (ρ (skewTranspose hs A) v) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, conj_trivial]
    simp only [mul_comm (v.ofLp _), mul_comm ((ρ (skewTranspose hs A) v).ofLp _)]
    change (∑ i, e (ρ A u) i * e v i) = ∑ i, e u i * e (ρ (skewTranspose hs A) v) i
    rw [hr, hr]
    exact tensorAction_adjoint A.val (e u) (e v)
  have hc (A : Skew s) (hA : A ∈ H) : ρ A (e.symm T) = 0 := by
    apply e.injective
    simpa only [hr, e.apply_symm_apply, map_zero] using hT A hA
  intro A
  have h := congrArg e (skew_hyperplane_invariants hn s hs H hcodim ρ hb ha _ hc A)
  simpa only [hr, e.apply_symm_apply, map_zero] using h

private theorem skew_hyperplane_covariant_invariants {n d : ℕ} (hn : 3 ≤ n)
    (s : Fin n → ℝ) (hs : ∀ i, s i * s i = 1) (H : LieSubalgebra ℝ (Skew s))
    (hcodim : Module.finrank ℝ ((Skew s) ⧸ H.toSubmodule) = 1)
    (T : TensorCoords n d) (hT : ∀ A ∈ H, tensorAction (A : Skew s).valᵀ T = 0) :
    ∀ A : Skew s, tensorAction A.valᵀ T = 0 := by
  let e : EuclideanSpace ℝ (Fin d → Fin n) ≃ₗ[ℝ] TensorCoords n d :=
    (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d → Fin n)).toLinearEquiv
  let τ : Skew s →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun A ↦ -A.valᵀ
      map_add' := by
        intro A B
        change -(A.val + B.val)ᵀ = _
        rw [Matrix.transpose_add, neg_add]
      map_smul' := by intro c A; simp only [SetLike.val_smul, Matrix.transpose_smul,
        RingHom.id_apply, smul_neg] }
  let ρ : Skew s →ₗ[ℝ] (EuclideanSpace ℝ (Fin d → Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d → Fin n)) :=
    (e.symm.conjAlgEquiv ℝ).toLinearMap.comp (tensorAction.comp τ)
  have hr (A : Skew s) (x : EuclideanSpace ℝ (Fin d → Fin n)) :
      e (ρ A x) = tensorAction (-A.valᵀ) (e x) := by
    change e (e.symm (tensorAction (-A.valᵀ) (e x))) = _
    exact e.apply_symm_apply _
  have hb (A B : Skew s) (x : EuclideanSpace ℝ (Fin d → Fin n)) :
      ρ ⁅A, B⁆ x = ρ A (ρ B x) - ρ B (ρ A x) := by
    apply e.injective
    simp only [map_sub, hr]
    change tensorAction (-(A.val * B.val - B.val * A.val)ᵀ) (e x) = _
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, neg_sub]
    simpa only [neg_mul_neg] using tensorAction_bracket (-A.valᵀ) (-B.valᵀ) (e x)
  have ha (A : Skew s) (u v : EuclideanSpace ℝ (Fin d → Fin n)) :
      inner ℝ (ρ A u) v = inner ℝ u (ρ (skewTranspose hs A) v) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, conj_trivial]
    simp only [mul_comm (v.ofLp _), mul_comm ((ρ (skewTranspose hs A) v).ofLp _)]
    change (∑ i, e (ρ A u) i * e v i) = ∑ i, e u i * e (ρ (skewTranspose hs A) v) i
    rw [hr, hr]
    exact tensorAction_adjoint (-A.valᵀ) (e u) (e v)
  have hc (A : Skew s) (hA : A ∈ H) : ρ A (e.symm T) = 0 := by
    apply e.injective
    simpa only [hr, e.apply_symm_apply, map_zero, map_neg, LinearMap.neg_apply, neg_zero]
      using congrArg Neg.neg (hT A hA)
  intro A
  have h := congrArg e (skew_hyperplane_invariants hn s hs H hcodim ρ hb ha _ hc A)
  simpa only [hr, e.apply_symm_apply, map_zero, map_neg, LinearMap.neg_apply, neg_eq_zero] using h

private theorem curvature_pair_exchange {ι : Type*} (R : ι → ι → ι → ι → ℝ)
    (h₁ : ∀ a b c d, R a b c d = -R b a c d)
    (h₂ : ∀ a b c d, R a b c d = -R a b d c)
    (hB : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (a b c d : ι) : R a b c d = R c d a b := by
  have h₀ := hB a b c d
  have h₃ := hB a b d c
  have h₄ := hB a c d b
  have h₅ := hB b c d a
  simp only [h₁ c a, h₁ d a, h₁ d b, h₂ _ _ d c, h₂ _ _ d b, h₂ _ _ c b,
    h₂ _ _ c a, h₂ _ _ b a, h₂ b c d a] at h₀ h₃ h₄ h₅
  linear_combination (h₀ - h₃ - h₄ + h₅) / 2

private def curvatureSlot {ι : Type*} [DecidableEq ι] (s : ι → ℝ) (a b i : ι)
    (f : ι → ℝ) : ℝ :=
  (if i = b then s b * f a else 0) - (if i = a then s a * f b else 0)

private theorem curvature_components_constant {n : ℕ} (hn : 2 ≤ n)
    (s : Fin n → ℝ) (hs : ∀ i, s i * s i = 1) (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (h₁ : ∀ a b c d, R a b c d = -R b a c d)
    (h₂ : ∀ a b c d, R a b c d = -R a b d c)
    (hB : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (hinv : ∀ a b i j k l,
      curvatureSlot s a b i (fun t ↦ R t j k l) +
      curvatureSlot s a b j (fun t ↦ R i t k l) +
      curvatureSlot s a b k (fun t ↦ R i j t l) +
      curvatureSlot s a b l (fun t ↦ R i j k t) = 0) :
    ∃ κ : ℝ, ∀ i j k l, R i j k l = κ *
      ((if i = k ∧ j = l then s i * s j else 0) -
        (if i = l ∧ j = k then s i * s j else 0)) := by
  have pair := curvature_pair_exchange R h₁ h₂ hB
  have hs0 (i : Fin n) : s i ≠ 0 := fun hz ↦ by simpa [hz] using hs i
  let diag (i j : Fin n) := s i * s j * R i j i j
  have diag_swap (i j : Fin n) : diag j i = diag i j := by
    dsimp only [diag]
    rw [h₁ j i j i, h₂ i j j i]
    ring
  have diag_eq {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) : diag i j = diag i k := by
    by_cases hjk : j = k
    · rw [hjk]
    have h := hinv j k i j i k
    simp [curvatureSlot, hij, hik, hjk, (Ne.symm hjk)] at h
    dsimp only [diag]
    linear_combination s i * s j * s k * h -
      s i * s j * R i j i j * (hs k) + s i * s k * R i k i k * (hs j)
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have he := congrArg Fin.val h
    simp [a, b] at he
  let κ := diag a b
  have hdiag {i j : Fin n} (hij : i ≠ j) : diag i j = κ := by
    by_cases hia : i = a
    · subst i
      exact diag_eq hij hab
    calc
      diag i j = diag i a := diag_eq hij hia
      _ = diag a i := diag_swap a i
      _ = κ := diag_eq (Ne.symm hia) hab
  have hdiag' {i j : Fin n} (hij : i ≠ j) : R i j i j = κ * (s i * s j) := by
    have h := hdiag hij
    dsimp only [diag] at h
    linear_combination s i * s j * h -
      s j * s j * R i j i j * hs i - R i j i j * hs j
  have three {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      R i j i k = 0 := by
    have h := hinv j k i j i j
    simp only [curvatureSlot, if_neg hij, if_neg hik, if_neg hjk, if_true, zero_sub,
      sub_zero, add_zero, zero_add, pair i k i j] at h
    have hz : s j * (R i j i k + R i j i k) = 0 := by
      linear_combination -h
    exact (mul_eq_zero.mp hz).resolve_left (hs0 j) |> fun he ↦ by linarith only [he]
  have middle {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k)
      (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
      R i k j l + R i j k l = 0 := by
    have h := hinv j k i j j l
    simp [curvatureSlot, hij, hik, hjk, (Ne.symm hjl), (Ne.symm hkl)] at h
    apply (mul_eq_zero.mp (show s j * _ = 0 by linear_combination -h)).resolve_left (hs0 j)
  have four {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k)
      (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
      R i j k l = 0 := by
    have hA := middle hij hik hjk hjl hkl
    have hC := middle hjk (Ne.symm hij) (Ne.symm hik) hkl hil
    have h := hB i j k l
    rw [h₁ j i k l] at hC
    rw [h₁ k i j l] at h
    linarith only [h, hA, hC]
  refine ⟨κ, ?_⟩
  intro i j k l
  by_cases hij : i = j
  · subst j
    have h := h₁ i i k l
    have hz : R i i k l = 0 := by linarith only [h]
    simp [hz, and_comm]
  by_cases hkl : k = l
  · subst l
    have h := h₂ i j k k
    have hz : R i j k k = 0 := by linarith only [h]
    simp [hz]
  by_cases hik : i = k
  · subst k
    by_cases hjl : j = l
    · subst l
      simpa [hij] using hdiag' hij
    have hz := three hij hkl hjl
    simp [hjl, hz, hkl]
  by_cases hil : i = l
  · subst l
    by_cases hjk : j = k
    · subst k
      simpa [hij, h₂ i j j i] using congrArg Neg.neg (hdiag' hij)
    rw [h₂ i j k i, three hij hik hjk]
    simp [hik, hjk]
  by_cases hjk : j = k
  · subst k
    rw [h₁ i j j l, three (Ne.symm hij) hkl hil]
    simp [hij, hil]
  by_cases hjl : j = l
  · subst l
    rw [h₁ i j k j, h₂ j i k j, three (Ne.symm hij) (Ne.symm hkl) hik]
    simp [hik, hij]
  simp [hik, hil, hjk, hjl, four hij hik hil hjk hjl hkl]

section

variable {L J V : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing J] [LieAlgebra ℝ J]
  [AddCommGroup V] [Module ℝ V]

private theorem elementary_transpose_action {n : ℕ} (s : Fin n → ℝ) (a b i : Fin n)
    (f : Fin n → ℝ) :
    (∑ j, (elementary s a b).valᵀ i j * f j) = curvatureSlot s a b i f := by
  simp only [Matrix.transpose_apply, elementary, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.single_apply, sub_mul, Finset.sum_sub_distrib, ← mul_assoc, mul_ite, mul_one, mul_zero]
  have main (u v : Fin n) :
      (∑ j, (if u = j ∧ v = i then s v else 0) * f j) =
        if i = v then s v * f u else 0 := by
    by_cases hi : i = v <;> simp [hi, eq_comm, ite_mul, Finset.sum_ite_eq']
  rw [main a b, main b a]
  rfl

private theorem curvature_hyperplane_constant {n : ℕ} (hn : 3 ≤ n)
    (s : Fin n → ℝ) (hs : ∀ i, s i * s i = 1)
    (H : LieSubalgebra ℝ (Skew s))
    (hcodim : Module.finrank ℝ ((Skew s) ⧸ H.toSubmodule) = 1)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (h₁ : ∀ a b c d, R a b c d = -R b a c d)
    (h₂ : ∀ a b c d, R a b c d = -R a b d c)
    (hB : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (hR : ∀ A ∈ H, tensorAction A.valᵀ (fun (i : Fin 4 → Fin n) ↦ R (i 0) (i 1) (i 2) (i 3)) = 0) :
    ∃ κ : ℝ, ∀ i j k l, R i j k l = κ *
      ((if i = k ∧ j = l then s i * s j else 0) -
        (if i = l ∧ j = k then s i * s j else 0)) := by
  apply curvature_components_constant (show 2 ≤ n by omega) s hs R h₁ h₂ hB
  intro a b i j k l
  have h := congrFun
    (skew_hyperplane_covariant_invariants hn s hs H hcodim _ hR (elementary s a b)) ![i,j,k,l]
  simp only [tensorAction, LinearMap.sum_apply, Fin.sum_univ_four, LinearMap.add_apply, Pi.add_apply,
    tensorSlot_apply,
    Pi.zero_apply] at h
  rw [elementary_transpose_action, elementary_transpose_action, elementary_transpose_action,
    elementary_transpose_action] at h
  simpa (disch := decide) [Function.update, Matrix.cons_val_succ] using h

private def curvatureCoords {n : ℕ} {s : Fin n → ℝ}
    (R : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Skew s) (i j k l : Fin n) :=
  s l * (R (Pi.single i 1) (Pi.single j 1)).val l k

private theorem vector_eq_sum_columns {n : ℕ} (v : Fin n → ℝ) :
    v = ∑ j, v j • Pi.single j 1 := by
  ext i
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
    Finset.sum_ite_eq']

private theorem curvature_tensor_invariant {n : ℕ} {s : Fin n → ℝ}
    (R : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Skew s) (A : Skew s)
    (hA : ∀ u v, ⁅A, R u v⁆ =
      R (A.val *ᵥ u) v + R u (A.val *ᵥ v)) :
    tensorAction A.valᵀ (fun (i : Fin 4 → Fin n) ↦ curvatureCoords R (i 0) (i 1) (i 2) (i 3)) = 0 := by
  ext x
  let δ : Fin n → (Fin n → ℝ) := fun i ↦ Pi.single i 1
  let W := R (δ (x 0)) (δ (x 1))
  have hexpand (i : Fin n) : A.val *ᵥ δ i = ∑ j, A.val j i • δ j := by
    rw [show δ i = Pi.single i 1 by rfl, Matrix.mulVec_single_one]
    exact vector_eq_sum_columns (A.val.col i)
  have hxy := congrArg (fun B : Skew s ↦ s (x 3) * B.val (x 3) (x 2))
    (hA (δ (x 0)) (δ (x 1)))
  simp only [tensorAction, LinearMap.sum_apply, Fin.sum_univ_four, LinearMap.add_apply,
    Pi.add_apply, tensorSlot_apply, Pi.zero_apply, curvatureCoords, Matrix.transpose_apply]
  simp (disch := decide) [Function.update, δ]
  change s (x 3) * ((A.val * W.val - W.val * A.val) (x 3) (x 2)) =
    s (x 3) * (R (A.val *ᵥ δ (x 0)) (δ (x 1)) +
      R (δ (x 0)) (A.val *ᵥ δ (x 1))).val (x 3) (x 2) at hxy
  rw [hexpand, hexpand, map_sum, map_sum] at hxy
  have cadd (U V : Skew s) : (U + V).val = U.val + V.val := rfl
  have csum (f : Fin n → Skew s) : (∑ i, f i).val = ∑ i, (f i).val :=
    map_sum (skewIncl (s := s)) f _
  simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Matrix.sub_apply, Matrix.mul_apply, add_smul, smul_eq_mul, Matrix.smul_apply,
    cadd, csum, SetLike.val_smul,
    Matrix.add_apply, Matrix.sum_apply, Finset.mul_sum, mul_sub, mul_add] at hxy
  have hswap : (∑ j, s (x 3) * (A.val (x 3) j * W.val j (x 2))) =
      -(∑ j, A.val j (x 3) * (s j * W.val j (x 2))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have h := (mem_skew A.val).mp A.prop (x 3) j
    linear_combination W.val j (x 2) * h
  rw [hswap] at hxy
  have comm_sum (f v : Fin n → ℝ) (t : ℝ) :
      (∑ j, t * (f j * v j)) = ∑ j, f j * (t * v j) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [comm_sum, mul_comm (W.val (x 3) _)] at hxy
  linarith only [hxy]

private theorem curvature_basis_wedge {n : ℕ} {s : Fin n → ℝ}
    (hs : ∀ i, s i * s i = 1)
    (R : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Skew s) (κ : ℝ)
    (hκ : ∀ i j k l, curvatureCoords R i j k l = κ *
      ((if i = k ∧ j = l then s i * s j else 0) -
        (if i = l ∧ j = k then s i * s j else 0)))
    (a b : Fin n) : R (Pi.single a 1) (Pi.single b 1) = κ • elementary s b a := by
  apply Subtype.ext
  ext i j
  have hs0 : s i ≠ 0 := fun hz ↦ by simpa [hz] using hs i
  apply mul_left_cancel₀ hs0
  have h := hκ a b j i
  change s i * (R (Pi.single a 1) (Pi.single b 1)).val i j = _ at h
  rw [h]
  clear h hκ
  change _ = s i * (κ • (elementary s b a).val) i j
  simp only [elementary, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  by_cases hi : i = a <;> by_cases hi' : i = b <;>
    by_cases hj : j = a <;> by_cases hj' : j = b <;>
    simp_all only [eq_comm, ite_true, ite_false, and_true, and_false, true_and, false_and,
      mul_one, mul_zero, sub_zero, zero_sub] <;> ring

private theorem curvature_val_eq_wedge {n : ℕ} {s : Fin n → ℝ}
    (hs : ∀ i, s i * s i = 1)
    (R : Model n →ₗ[ℝ] Model n →ₗ[ℝ] Skew s) (κ : ℝ)
    (hκ : ∀ i j k l, curvatureCoords R i j k l = κ *
      ((if i = k ∧ j = l then s i * s j else 0) -
        (if i = l ∧ j = k then s i * s j else 0)))
    (u v : Model n) (i j : Fin n) :
    (R u v).val i j = κ * s j * (v i * u j - u i * v j) := by
  let L : Model n →ₗ[ℝ] Model n →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v ↦ κ * s j * (v i * u j - u i * v j))
      (by intros; simp only [Pi.add_apply]; ring)
      (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (by intros; simp only [Pi.add_apply]; ring)
      (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
  let L' : Model n →ₗ[ℝ] Model n →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v ↦ (R u v).val i j)
      (by intros; simp [Matrix.add_apply])
      (by intros; simp [Matrix.smul_apply])
      (by intros; simp [Matrix.add_apply])
      (by intros; simp [Matrix.smul_apply])
  have h : L' = L := by
    apply (Pi.basisFun ℝ (Fin n)).ext
    intro a
    apply (Pi.basisFun ℝ (Fin n)).ext
    intro b
    simp only [Pi.basisFun_apply]
    change (R (Pi.single a 1) (Pi.single b 1)).val i j =
      κ * s j * (((Pi.single b 1 : Model n) i) * (Pi.single a 1 : Model n) j -
        (Pi.single a 1 : Model n) i * (Pi.single b 1 : Model n) j)
    rw [curvature_basis_wedge hs R κ hκ]
    change (κ • (elementary s b a).val) i j = _
    clear hκ
    simp only [elementary, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
      Pi.single_apply]
    by_cases hi : i = a <;> by_cases hi' : i = b <;>
      by_cases hj : j = a <;> by_cases hj' : j = b <;>
      simp_all only [ite_true, ite_false, and_true, and_false, true_and, false_and,
        mul_one, mul_zero, sub_zero, zero_sub, eq_comm, not_true_eq_false] <;> try ring
  exact congrArg (fun f : Model n →ₗ[ℝ] Model n →ₗ[ℝ] ℝ ↦ f u v) h

private def ambientSign {n : ℕ} (s : Fin n → ℝ) (σ : ℝ) : Fin (n + 1) → ℝ :=
  Fin.lastCases σ s

private def ambientRaw {n : ℕ} (s : Fin n → ℝ) (σ r : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (u : Model n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of <| Fin.lastCases
    (Fin.lastCases 0 fun j ↦ -σ * r * s j * u j)
    (fun i ↦ Fin.lastCases (r * u i) (A i))

private theorem ambientRaw_skew {n : ℕ} (s : Fin n → ℝ) (σ r : ℝ) (hσ : σ * σ = 1)
    (A : Skew s) (u : Model n) : ambientRaw s σ r A.val u ∈ Skew (ambientSign s σ) := by
  rw [mem_skew]
  intro i j
  refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
  all_goals simp only [ambientRaw, ambientSign, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
  · ring
  · linear_combination -r * s j * u j * hσ
  · linear_combination -r * s i * u i * hσ
  · exact (mem_skew _).mp A.prop i j

private def ambientMap {n : ℕ} (s : Fin n → ℝ) (σ r : ℝ) (hσ : σ * σ = 1) :
    (Skew s × Model n) →ₗ[ℝ] Skew (ambientSign s σ) where
  toFun X := ⟨ambientRaw s σ r X.1.val X.2, ambientRaw_skew s σ r hσ X.1 X.2⟩
  map_add' X Y := by
    apply Subtype.ext
    change ambientRaw s σ r (X.1.val + Y.1.val) (X.2 + Y.2) =
      ambientRaw s σ r X.1.val X.2 + ambientRaw s σ r Y.1.val Y.2
    ext i j
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
    all_goals
      simp only [ambientRaw, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
        Matrix.add_apply, Pi.add_apply] <;> ring
  map_smul' c X := by
    apply Subtype.ext
    change ambientRaw s σ r (c • X.1.val) (c • X.2) = c • ambientRaw s σ r X.1.val X.2
    ext i j
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
    all_goals
      simp only [ambientRaw, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
        Matrix.smul_apply, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem ambientMap_injective {n : ℕ} (s : Fin n → ℝ) (σ r : ℝ)
    (hσ : σ * σ = 1) (hr : r ≠ 0) :
    Function.Injective (ambientMap s σ r hσ) := by
  intro X Y h
  apply Prod.ext
  · apply Subtype.ext
    ext i j
    have H := congrArg (fun A : Skew (ambientSign s σ) ↦ A.val i.castSucc j.castSucc) h
    simpa [ambientMap, ambientRaw] using H
  · ext i
    have H := congrArg (fun A : Skew (ambientSign s σ) ↦ A.val i.castSucc (Fin.last n)) h
    exact mul_left_cancel₀ hr (by simpa [ambientMap, ambientRaw] using H)

private theorem ambientMap_bracket {n : ℕ} (s : Fin n → ℝ) (σ r : ℝ)
    (hσ : σ * σ = 1) (A B C : Skew s) (u v : Model n)
    (hC : ∀ i j, C.val i j = (A.val * B.val - B.val * A.val) i j +
      (σ * (r * r)) * s j * (v i * u j - u i * v j)) :
    ⁅ambientMap s σ r hσ (A, u), ambientMap s σ r hσ (B, v)⁆ =
      ambientMap s σ r hσ (C, A.val *ᵥ v - B.val *ᵥ u) := by
  apply Subtype.ext
  change ambientRaw s σ r A.val u * ambientRaw s σ r B.val v -
    ambientRaw s σ r B.val v * ambientRaw s σ r A.val u =
    ambientRaw s σ r C.val (A.val *ᵥ v - B.val *ᵥ u)
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
  all_goals simp only [ambientRaw, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
    Pi.sub_apply, Matrix.mulVec, dotProduct]
  · have H : (∑ k, -σ * r * s k * u k * (r * v k)) =
        ∑ k, -σ * r * s k * v k * (r * u k) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [H]
    ring
  · simp only [zero_mul, add_zero, Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hA := (mem_skew _).mp A.prop k j
    have hB := (mem_skew _).mp B.prop k j
    linear_combination -σ * r * (u k * hB - v k * hA)
  · simp only [mul_zero, add_zero, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · rw [hC]
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    ring

private theorem ambientSign_sq {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, s i * s i = 1)
    {σ : ℝ} (hσ : σ * σ = 1) (i : Fin (n + 1)) :
    ambientSign s σ i * ambientSign s σ i = 1 := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simpa [ambientSign] using hσ
  · simpa [ambientSign] using hs i

private theorem nonzero_curvature_forbids_hyperplane {n : ℕ} (s : Fin n → ℝ)
    (hs : ∀ i, s i * s i = 1)
    (K : Submodule ℝ (Skew s × Model n))
    (hK : Module.finrank ℝ K = (n + 1).choose 2 - 1)
    (κ σ r : ℝ) (hσ : σ * σ = 1) (hr : r ≠ 0) (hκ : κ = σ * (r * r))
    (closed : ∀ A B : Skew s, ∀ u v : Model n, (A, u) ∈ K → (B, v) ∈ K →
      ∃ C : Skew s, (C, A.val *ᵥ v - B.val *ᵥ u) ∈ K ∧
        ∀ i j, C.val i j = (A.val * B.val - B.val * A.val) i j +
          κ * s j * (v i * u j - u i * v j))
    (hlarge : 4 ≤ n ∨ ∃ i j k : Fin (n + 1),
      i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
      ambientSign s σ i = ambientSign s σ j ∧ ambientSign s σ j = ambientSign s σ k) :
    False := by
  let F := ambientMap s σ r hσ
  let P := K.map F
  have hd : Module.finrank ℝ P = (n + 1).choose 2 - 1 := by
    let J := F.comp K.subtype
    have hJ : Function.Injective J := (ambientMap_injective s σ r hσ hr).comp Subtype.val_injective
    have heq : LinearMap.range J = P := by
      change LinearMap.range (F.comp K.subtype) = K.map F
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [← heq, ← (LinearEquiv.ofInjective J hJ).finrank_eq, hK]
  have htotal : Module.finrank ℝ (Skew (ambientSign s σ)) = (n + 1).choose 2 := by
    simpa only [Fintype.card_fin] using finrank_skew _ (ambientSign_sq hs hσ)
  letI : Module.Finite ℝ (Skew (ambientSign s σ)) :=
    Module.Finite.of_injective skewIncl fun _ _ h ↦ Subtype.ext h
  have hquot := P.finrank_quotient_add_finrank
  rw [hd, htotal] at hquot
  have hchoose : 0 < (n + 1).choose 2 := by
    apply Nat.choose_pos
    rcases hlarge with h | ⟨i, j, k, hij, hjk, hki, _⟩
    · omega
    · have hne := Fin.val_ne_of_ne hij
      have hi := i.isLt
      have hj := j.isLt
      omega
  have hc : Module.finrank ℝ (Skew (ambientSign s σ) ⧸ P) = 1 := by
    have H := Nat.sub_add_cancel (show 1 ≤ (n + 1).choose 2 from hchoose)
    exact Nat.add_right_cancel (hquot.trans (H.symm.trans (Nat.add_comm _ _)))
  obtain ⟨f, hf, hfker⟩ := quotient_line_functional P hc
  have hclosed (A B : Skew (ambientSign s σ)) (ha : f A = 0) (hb : f B = 0) : f ⁅A, B⁆ = 0 := by
    have hA : A ∈ P := hfker ▸ LinearMap.mem_ker.mpr ha
    have hB : B ∈ P := hfker ▸ LinearMap.mem_ker.mpr hb
    apply LinearMap.mem_ker.mp
    rw [hfker]
    obtain ⟨⟨A', u⟩, ha', rfl⟩ := hA
    obtain ⟨⟨B', v⟩, hb', rfl⟩ := hB
    obtain ⟨C, hc', hcval⟩ := closed A' B' u v ha' hb'
    refine ⟨(C, _), hc', ?_⟩
    exact (ambientMap_bracket s σ r hσ A' B' C u v (by simpa only [hκ] using hcval)).symm
  apply hf
  rcases hlarge with h | ⟨i, j, k, hij, hjk, hki, hsij, hsjk⟩
  · exact orthogonal_no_hyperplane (by simpa only [Fintype.card_fin] using (show 5 ≤ n + 1 by omega)) _ (ambientSign_sq hs hσ) f hclosed
  · exact orthogonal_no_hyperplane_of_three_signs _ (ambientSign_sq hs hσ) i j k
      hij hjk hki hsij hsjk f hclosed

private theorem bracket_curvature
    (ev : L →ₗ[ℝ] V) (he : Function.Surjective ev) (a : L →ₗ[ℝ] J)
    (act : J →ₗ[ℝ] V →ₗ[ℝ] V)
    (hact : ∀ A B u, act ⁅A, B⁆ u = act A (act B u) - act B (act A u))
    (hv : ∀ X Y, ev ⁅X, Y⁆ = act (a X) (ev Y) - act (a Y) (ev X))
    (hi : ∀ X Y, ev X = 0 → a ⁅X, Y⁆ = ⁅a X, a Y⁆) :
    ∃ R : V →ₗ[ℝ] V →ₗ[ℝ] J,
      (∀ X Y, a ⁅X, Y⁆ = ⁅a X, a Y⁆ + R (ev X) (ev Y)) ∧
      (∀ u v, R u v = -R v u) ∧
      (∀ X, ev X = 0 → ∀ u v,
        ⁅a X, R u v⁆ = R (act (a X) u) v + R u (act (a X) v)) ∧
      (∀ u v w, act (R u v) w + act (R v w) u + act (R w u) v = 0) := by
  obtain ⟨lift, hlift⟩ := ev.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr he)
  have hl (u : V) : ev (lift u) = u := DFunLike.congr_fun hlift u
  let K : L →ₗ[ℝ] L →ₗ[ℝ] J := LinearMap.mk₂ ℝ
    (fun X Y ↦ a ⁅X, Y⁆ - ⁅a X, a Y⁆)
    (by intros; simp [add_lie, sub_add_sub_comm])
    (by intros; simp [smul_sub])
    (by intros; simp [lie_add, sub_add_sub_comm])
    (by intros; simp [smul_sub])
  have heval (X Y : L) : K X Y = a ⁅X, Y⁆ - ⁅a X, a Y⁆ := rfl
  have hsk (X Y : L) : K X Y = -K Y X := by
    have h₁ : ⁅Y, X⁆ = -⁅X, Y⁆ := (lie_skew Y X).symm
    have h₂ : ⁅a Y, a X⁆ = -⁅a X, a Y⁆ := (lie_skew (a Y) (a X)).symm
    rw [heval, heval, h₁, h₂, map_neg]
    abel
  have hz (X Y : L) (hX : ev X = 0) : K X Y = 0 := by simp [heval, hi X Y hX]
  have hleft (X Y : L) : K X Y = K (lift (ev X)) Y := by
    have h := hz (X - lift (ev X)) Y (by simp [hl])
    exact sub_eq_zero.mp (by simpa only [map_sub, LinearMap.sub_apply] using h)
  have hright (X Y : L) : K X Y = K X (lift (ev Y)) := by
    rw [hsk X Y, hleft Y X, hsk (lift (ev Y)) X, neg_neg]
  let R : V →ₗ[ℝ] V →ₗ[ℝ] J := LinearMap.mk₂ ℝ (fun u v ↦ K (lift u) (lift v))
    (by intros; simp [LinearMap.add_apply])
    (by intros; simp [LinearMap.smul_apply])
    (by intros; simp)
    (by intros; simp)
  have hR (u v : V) : R u v = K (lift u) (lift v) := rfl
  have ha (X Y : L) : a ⁅X, Y⁆ = ⁅a X, a Y⁆ + R (ev X) (ev Y) := by
    rw [hR, ← hright, ← hleft, heval]
    abel
  refine ⟨R, ha, fun u v ↦ hsk (lift u) (lift v), ?_, ?_⟩
  · intro X hX u v
    let Y := lift u
    let Z := lift v
    have hY : ev Y = u := hl u
    have hZ : ev Z = v := hl v
    have h := congrArg a (leibniz_lie X Y Z)
    simp only [map_add, ha, hi X _ hX, hv, hX, hY, hZ, map_zero,
      LinearMap.zero_apply, sub_zero, zero_sub, lie_add, add_zero] at h
    have hJ := leibniz_lie (a X) (a Y) (a Z)
    rw [hJ] at h
    let C := ⁅⁅a X, a Y⁆, a Z⁆ + ⁅a Y, ⁅a X, a Z⁆⁆
    apply add_left_cancel (a := C)
    change C + ⁅a X, R u v⁆ = C + (R (act (a X) u) v + R u (act (a X) v))
    exact h.trans (by dsimp only [C]; abel)
  · intro u v w
    let X := lift u
    let Y := lift v
    let Z := lift w
    have hX : ev X = u := hl u
    have hY : ev Y = v := hl v
    have hZ : ev Z = w := hl w
    have h := congrArg ev (leibniz_lie X Y Z)
    simp only [map_add, ha, hv, hX, hY, hZ, map_sub, map_add, LinearMap.sub_apply,
      LinearMap.add_apply, hact] at h
    have hswap : act (R w u) v = -act (R u w) v := by
      rw [hR, hsk (lift w) (lift u), ← hR, map_neg, LinearMap.neg_apply]
    rw [hswap]
    convert sub_eq_zero.mpr h.symm using 1 <;> abel

end

private theorem orthogonal_near_maximal
    {n : ℕ} (hn : 3 ≤ n) (s : Fin n → ℝ) (hs : ∀ i, s i * s i = 1)
    (H : LieSubalgebra ℝ (Skew s)) (V : Submodule ℝ (Fin n → ℝ))
    (stable : ∀ A ∈ H, ∀ v ∈ V, (A : Skew s).val *ᵥ v ∈ V)
    (hsum : Module.finrank ℝ H + Module.finrank ℝ V = (n + 1).choose 2 - 1) :
    V = ⊤ ∧ Module.finrank ℝ ((Skew s) ⧸ H.toSubmodule) = 1 := by
  let W : Submodule ℝ (Skew s) := H.toSubmodule
  let incl : Skew s →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun B ↦ B.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  letI : Module.Finite ℝ (Skew s) :=
    Module.Finite.of_injective incl fun _ _ hab ↦ Subtype.ext hab
  have hsk : Module.finrank ℝ (Skew s) = n.choose 2 := by
    simpa using finrank_skew s hs
  have hv : Module.finrank ℝ (Fin n → ℝ) = n := by
    simp [Module.finrank_pi]
  have hW := W.finrank_quotient_add_finrank
  have hV := V.finrank_quotient_add_finrank
  rw [hsk] at hW
  rw [hv] at hV
  rw [show (n + 1).choose 2 = n + n.choose 2 by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]] at hsum
  change Module.finrank ℝ W + Module.finrank ℝ V = _ at hsum
  by_cases h : Module.finrank ℝ ((Skew s) ⧸ W) = 1
  · have hV0 : Module.finrank ℝ ((Fin n → ℝ) ⧸ V) = 0 := by omega
    refine ⟨?_, h⟩
    have hsub := Module.finrank_zero_iff.mp hV0
    ext v
    have hm : V.mkQ v = 0 := Subsingleton.elim _ _
    simpa [← LinearMap.mem_ker, Submodule.ker_mkQ] using hm
  · exfalso
    have hW0 : Module.finrank ℝ ((Skew s) ⧸ W) = 0 := by omega
    have htop : W = ⊤ := by
      have hz := Module.finrank_zero_iff.mp hW0
      ext a
      have hm : W.mkQ a = 0 := Subsingleton.elim _ _
      simpa [← LinearMap.mem_ker, Submodule.ker_mkQ] using hm
    have hV1 : Module.finrank ℝ ((Fin n → ℝ) ⧸ V) = 1 := by omega
    obtain ⟨f, hf, hker⟩ := quotient_line_functional V hV1
    apply invariant_hyperplane_impossible hn s hs f hf
    intro A v hfv
    change A.val *ᵥ v ∈ LinearMap.ker f
    rw [hker]
    have hA : A ∈ H := by
      change A ∈ W
      simp [htop]
    have hv' : v ∈ V := by
      rwa [← hker]
    exact stable A hA v hv'


private theorem orthogonal_dimension_gap
    {n : ℕ} (hn : 3 ≤ n) (s : Fin n → ℝ) (hs : ∀ i, s i * s i = 1)
    (noHyperplane : ∀ f : Skew s →ₗ[ℝ] ℝ,
      (∀ a b, f a = 0 → f b = 0 → f ⁅a, b⁆ = 0) → f = 0)
    (H : LieSubalgebra ℝ (Skew s)) (V : Submodule ℝ (Fin n → ℝ))
    (stable : ∀ A ∈ H, ∀ v ∈ V, (A : Skew s).val *ᵥ v ∈ V) :
    Module.finrank ℝ H + Module.finrank ℝ V ≠ (n + 1).choose 2 - 1 := by
  intro hsum
  obtain ⟨-, h⟩ := orthogonal_near_maximal hn s hs H V stable hsum
  let W : Submodule ℝ (Skew s) := H.toSubmodule
  obtain ⟨f, hf, hker⟩ := quotient_line_functional W h
  apply hf (noHyperplane f ?_)
  intro a b ha hb
  change ⁅a, b⁆ ∈ LinearMap.ker f
  rw [hker]
  apply H.lie_mem
  · change a ∈ W
    rwa [← hker]
  · change b ∈ W
    rwa [← hker]


open scoped Manifold ContDiff Topology
open OMA.S_mo_365993 Set Filter Bundle

private theorem extend_vector_field_germ
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {Y : ∀ y : M, TangentSpace 𝓘(ℝ, Model n) y}
    (hY : ContMDiffOn 𝓘(ℝ, Model n) (𝓘(ℝ, Model n).prod 𝓘(ℝ, Model n))
      ∞ (fun y ↦ Bundle.TotalSpace.mk' (Model n) y (Y y)) U) :
    ∃ Z : SmoothVectorField n M, (fun y ↦ Z y) =ᶠ[𝓝 x] Y := by
  obtain ⟨φ, -, hφU⟩ := (SmoothBumpFunction.nhds_basis_tsupport
    (I := 𝓘(ℝ, Model n)) x).mem_iff.mp (hU.mem_nhds hx)
  refine ⟨⟨fun y ↦ φ y • Y y, φ.contMDiff.contMDiffOn.smul_section_of_tsupport hU hφU hY⟩, ?_⟩
  filter_upwards [φ.eventuallyEq_one] with y hy
  change φ y • Y y = Y y
  rw [hy, Pi.one_apply, one_smul]

private theorem const_in_tangent_trivialization
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
    (x y : M) (hy : y ∈ (chartAt (Model n) x).source) (v : Model n) :
    ∃ Z : SmoothVectorField n M, (fun z ↦ Z z) =ᶠ[𝓝 y]
      fun z ↦ (trivializationAt (Model n) (TangentSpace 𝓘(ℝ, Model n)) x).symm z v := by
  let e := trivializationAt (Model n) (TangentSpace 𝓘(ℝ, Model n)) x
  have hy' : y ∈ e.baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  apply extend_vector_field_germ e.open_baseSet hy'
  rw [e.contMDiffOn_section_baseSet_iff]
  refine (contMDiffOn_const (c := v)).congr fun z hz ↦ ?_
  have hh := e.apply_mk_symm hz v
  exact congrArg Prod.snd hh

section
variable {D E F : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable local instance : NormedAddCommGroup (D →L[ℝ] E →L[ℝ] F) := inferInstance
noncomputable local instance : NormedSpace ℝ (D →L[ℝ] E →L[ℝ] F) := inferInstance

noncomputable section

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]


private abbrev coord (x : M) := extChartAt 𝓘(ℝ, Model n) x

private abbrev tangentTriv (x : M) := trivializationAt (Model n) (TangentSpace 𝓘(ℝ, Model n)) x

private def coordinateField (x : M) (X : ∀ y : M, TangentSpace 𝓘(ℝ, Model n) y)
    (z : (Model n)) : (Model n) :=
  (tangentTriv (n := n) x ⟨(coord (n := n) x).symm z, X ((coord (n := n) x).symm z)⟩).2

private def coordinateMetric (x : M) (g : PseudoRiemannianMetric n M p q)
    (z : (Model n)) : (Model n) →L[ℝ] (Model n) →L[ℝ] ℝ :=
  (trivializationAt ((Model n) →L[ℝ] (Model n) →L[ℝ] ℝ)
    (fun y : M ↦ TangentSpace 𝓘(ℝ, Model n) y →L[ℝ] TangentSpace 𝓘(ℝ, Model n) y →L[ℝ] ℝ) x
    ⟨(coord (n := n) x).symm z, g.form ((coord (n := n) x).symm z)⟩).2

private theorem coordinateField_smooth (x : M)
    {X : ∀ y : M, TangentSpace 𝓘(ℝ, Model n) y}
    (hX : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, Model n).tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, Model n) M))) :
    ContDiffOn ℝ ∞ (coordinateField x X) (coord (n := n) x).target := by
  let t := tangentTriv (n := n) x
  have ht := (t.contMDiffOn_section_baseSet_iff.mp hX.contMDiffOn)
  apply contMDiffOn_iff_contDiffOn.mp
  apply ht.comp (contMDiffOn_extChartAt_symm x)
  intro z hz
  change (coord (n := n) x).symm z ∈ t.baseSet
  simpa only [t, tangentTriv, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
    (coord (n := n) x).map_target hz

private theorem coordinateMetric_smooth (x : M) (g : PseudoRiemannianMetric n M p q) :
    ContDiffOn ℝ ∞ (coordinateMetric x g) (coord (n := n) x).target := by
  let t := trivializationAt ((Model n) →L[ℝ] (Model n) →L[ℝ] ℝ)
    (fun y : M ↦ TangentSpace 𝓘(ℝ, Model n) y →L[ℝ] TangentSpace 𝓘(ℝ, Model n) y →L[ℝ] ℝ) x
  letI : ∀ y : M, ContinuousAdd (TangentSpace 𝓘(ℝ, Model n) y →L[ℝ] ℝ) := fun _ ↦
    (inferInstance : ContinuousAdd (Model n →L[ℝ] ℝ))
  have ht := (t.contMDiffOn_section_baseSet_iff.mp g.smooth.contMDiffOn)
  apply contMDiffOn_iff_contDiffOn.mp
  apply ht.comp (contMDiffOn_extChartAt_symm x)
  intro z hz
  have h : (coord (n := n) x).symm z ∈ (tangentTriv (n := n) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    simpa only [extChartAt_source] using (coord (n := n) x).map_target hz
  change (coord (n := n) x).symm z ∈ t.baseSet
  change (coord (n := n) x).symm z ∈
    (tangentTriv (n := n) x).baseSet ∩ ((tangentTriv (n := n) x).baseSet ∩ univ)
  exact ⟨h, h, mem_univ _⟩

private theorem coordinateField_apply {x : M} {z : (Model n)} (hz : z ∈ (coord (n := n) x).target)
    (X : ∀ y : M, TangentSpace 𝓘(ℝ, Model n) y) :
    coordinateField x X z =
      mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, (Model n)) (coord (n := n) x) ((coord (n := n) x).symm z) (X ((coord (n := n) x).symm z)) := by
  have hs : (coord (n := n) x).symm z ∈ (chartAt (Model n) x).source := by
    simpa only [extChartAt_source] using (coord (n := n) x).map_target hz
  have ht : (coord (n := n) x).symm z ∈ (tangentTriv (n := n) x).baseSet := by
    simpa [tangentTriv, TangentBundle.trivializationAt_baseSet] using hs
  rw [coordinateField,
    ← (tangentTriv (n := n) x).continuousLinearMapAt_apply_of_mem (R := ℝ) ht,
    TangentBundle.continuousLinearMapAt_trivializationAt hs]
  rfl

private theorem coordinateMetric_apply {x : M} {z : (Model n)} (hz : z ∈ (coord (n := n) x).target)
    (g : PseudoRiemannianMetric n M p q) (u v : (Model n)) :
    coordinateMetric x g z u v =
      g.form ((coord (n := n) x).symm z)
        ((tangentTriv (n := n) x).symm ((coord (n := n) x).symm z) u)
        ((tangentTriv (n := n) x).symm ((coord (n := n) x).symm z) v) := by
  have h : (coord (n := n) x).symm z ∈ (tangentTriv (n := n) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    simpa only [extChartAt_source] using (coord (n := n) x).map_target hz
  unfold coordinateMetric
  rw [hom_trivializationAt_apply, inCoordinates_apply_eq₂ h h (by simp)]
  change (Bundle.Trivial.trivialization M ℝ).linearMapAt ℝ _ _ = _
  simp only [Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_apply]

private theorem coordinateField_eq_mpullback {x : M} {z : (Model n)}
    (hz : z ∈ (coord (n := n) x).target) (X : ∀ y : M, TangentSpace 𝓘(ℝ, Model n) y) :
    coordinateField x X z =
      VectorField.mpullback 𝓘(ℝ, (Model n)) 𝓘(ℝ, Model n) (coord (n := n) x).symm X z := by
  rw [coordinateField_apply hz]
  change _ = (mfderiv 𝓘(ℝ, (Model n)) 𝓘(ℝ, Model n) (coord (n := n) x).symm z).inverse (X ((coord (n := n) x).symm z))
  have h₁ := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hz
  have h₂ := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hz
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h₁ h₂
  rw [ContinuousLinearMap.inverse_eq h₂ h₁]
  rfl

private theorem coordinateBracket {x : M} {z : (Model n)} (hz : z ∈ (coord (n := n) x).target)
    (X Y : SmoothVectorField n M) :
    coordinateField x (VectorField.mlieBracket 𝓘(ℝ, Model n) X Y) z =
      VectorField.lieBracket ℝ (coordinateField x X) (coordinateField x Y) z := by
  have h₂ : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top
  letI : IsManifold 𝓘(ℝ, Model n) (minSmoothness ℝ 2) M := IsManifold.of_le h₂
  have hc : ContMDiffAt 𝓘(ℝ, (Model n)) 𝓘(ℝ, Model n) ∞ (coord (n := n) x).symm z :=
    (contMDiffOn_extChartAt_symm (n := ∞) x z hz).contMDiffAt (extChartAt_target_mem_nhds' hz)
  have hX : (fun y ↦ (coordinateField x X y : TangentSpace 𝓘(ℝ, (Model n)) y)) =ᶠ[𝓝 z]
      VectorField.mpullback 𝓘(ℝ, (Model n)) 𝓘(ℝ, Model n) (coord (n := n) x).symm X :=
    eventuallyEq_of_mem (extChartAt_target_mem_nhds' hz) fun _ hy ↦
      coordinateField_eq_mpullback hy X
  have hY : (fun y ↦ (coordinateField x Y y : TangentSpace 𝓘(ℝ, (Model n)) y)) =ᶠ[𝓝 z]
      VectorField.mpullback 𝓘(ℝ, (Model n)) 𝓘(ℝ, Model n) (coord (n := n) x).symm Y :=
    eventuallyEq_of_mem (extChartAt_target_mem_nhds' hz) fun _ hy ↦
      coordinateField_eq_mpullback hy Y
  rw [coordinateField_eq_mpullback hz,
    VectorField.mpullback_mlieBracket X.mdifferentiableAt Y.mdifferentiableAt hc h₂]
  rw [← hX.mlieBracket_vectorField_eq hY]
  calc
    _ = VectorField.lieBracketWithin ℝ (coordinateField x X) (coordinateField x Y) univ z :=
      congrFun (VectorField.mlieBracketWithin_eq_lieBracketWithin
        (V := fun y ↦ (coordinateField x X y : TangentSpace 𝓘(ℝ, Model n) y))
        (W := fun y ↦ (coordinateField x Y y : TangentSpace 𝓘(ℝ, Model n) y))
        (s := univ)) z
    _ = _ := congrFun VectorField.lieBracketWithin_univ z

private theorem coordinateMetric_contract {x : M} {z : (Model n)} (hz : z ∈ (coord (n := n) x).target)
    (g : PseudoRiemannianMetric n M p q) (Y Z : ∀ y : M, TangentSpace 𝓘(ℝ, Model n) y) :
    coordinateMetric x g z (coordinateField x Y z) (coordinateField x Z z) =
      g.form ((coord (n := n) x).symm z) (Y ((coord (n := n) x).symm z)) (Z ((coord (n := n) x).symm z)) := by
  have h : (coord (n := n) x).symm z ∈ (tangentTriv (n := n) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    simpa only [extChartAt_source] using (coord (n := n) x).map_target hz
  rw [coordinateMetric_apply hz]
  unfold coordinateField
  rw [(tangentTriv (n := n) x).symm_apply_apply_mk h, (tangentTriv (n := n) x).symm_apply_apply_mk h]

private theorem coordinate_testField {x : M} {z : (Model n)} (hz : z ∈ (coord (n := n) x).target) (u : (Model n)) :
    ∃ Y : SmoothVectorField n M, coordinateField x Y =ᶠ[𝓝 z] fun _ ↦ u := by
  have hs : (coord (n := n) x).symm z ∈ (chartAt (Model n) x).source := by
    simpa only [extChartAt_source] using (coord (n := n) x).map_target hz
  obtain ⟨Y, hY⟩ := const_in_tangent_trivialization x _ hs u
  refine ⟨Y, ?_⟩
  have hcont := ((contMDiffOn_extChartAt_symm (n := ∞) x z hz).contMDiffAt
    (extChartAt_target_mem_nhds' hz)).continuousAt
  have hY' := hY.comp_tendsto hcont
  filter_upwards [hY', extChartAt_target_mem_nhds' hz] with w hw hwt
  have h : (coord (n := n) x).symm w ∈ (tangentTriv (n := n) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    simpa only [extChartAt_source] using (coord (n := n) x).map_target hwt
  change Y ((coord (n := n) x).symm w) = (tangentTriv (n := n) x).symm ((coord (n := n) x).symm w) u at hw
  unfold coordinateField
  rw [hw]
  exact congrArg Prod.snd ((tangentTriv (n := n) x).apply_mk_symm h u)

private theorem coordinateKilling {x : M} {z : (Model n)} (hz : z ∈ (coord (n := n) x).target)
    (g : PseudoRiemannianMetric n M p q) (X : killingFields g) (u v : (Model n)) :
    let G := coordinateMetric x g
    let F := coordinateField x X.val
    fderiv ℝ G z (F z) u v + G z (fderiv ℝ F z u) v + G z u (fderiv ℝ F z v) = 0 := by
  let G := coordinateMetric x g
  let F := coordinateField x X.val
  change fderiv ℝ G z (F z) u v + G z (fderiv ℝ F z u) v + G z u (fderiv ℝ F z v) = 0
  let y := (coord (n := n) x).symm z
  have hy : y ∈ (chartAt (Model n) x).source := by
    simpa only [extChartAt_source] using (coord (n := n) x).map_target hz
  have hxy : coord (n := n) x y = z := (coord (n := n) x).right_inv hz
  obtain ⟨Y, hY⟩ := coordinate_testField hz u
  obtain ⟨Z, hZ⟩ := coordinate_testField hz v
  let f : M → ℝ := fun m ↦ g.form m (Y m) (Z m)
  let k : (Model n) → ℝ := fun w ↦ G w u v
  have hfg : (f ∘ (coord (n := n) x).symm) =ᶠ[𝓝 z] k := by
    filter_upwards [hY, hZ, extChartAt_target_mem_nhds' hz] with w hwY hwZ hw
    change coordinateField x Y w = u at hwY
    change coordinateField x Z w = v at hwZ
    simpa only [Function.comp_apply, f, k, G, hwY, hwZ] using
      (coordinateMetric_contract hw g Y Z).symm
  have h : f =ᶠ[𝓝 y] k ∘ coord (n := n) x := by
    have hc := (contMDiffAt_extChartAt' (I := 𝓘(ℝ, Model n)) (n := ∞) hy).continuousAt
    have hc' : Tendsto (coord (n := n) x) (𝓝 y) (𝓝 z) := by
      rw [← hxy]
      exact hc
    have hk := hfg.comp_tendsto hc' 
    filter_upwards [hk, (chartAt (Model n) x).open_source.mem_nhds hy] with m hm hms
    change f ((coord (n := n) x).symm (coord (n := n) x m)) = k (coord (n := n) x m) at hm
    have hms' : m ∈ (coord (n := n) x).source := by simpa only [extChartAt_source] using hms
    rw [(coord (n := n) x).left_inv hms'] at hm
    exact hm
  have hG := ((coordinateMetric_smooth x g z hz).contDiffAt
    (extChartAt_target_mem_nhds' hz)).differentiableAt (by simp)
  have hk : HasFDerivAt k (((fderiv ℝ G z).flip u).flip v) z := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      (hG.hasFDerivAt.clm_apply (hasFDerivAt_const u z)).clm_apply (hasFDerivAt_const v z)
  have ha := mfderiv_comp_apply_of_eq (x := y)
    (I := 𝓘(ℝ, Model n)) (I' := 𝓘(ℝ, Model n)) (I'' := 𝓘(ℝ, ℝ))
    hk.differentiableAt.mdifferentiableAt (mdifferentiableAt_extChartAt hy) hxy (X.val y)
  have hb := h.mfderiv_eq (I := 𝓘(ℝ, Model n)) (I' := 𝓘(ℝ, ℝ))
  have hD : NormedSpace.fromTangentSpace (𝕜 := ℝ) (f y)
      (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) f y (X.val y)) =
      fderiv ℝ G z (F z) u v := by
    change (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) f y (X.val y) : ℝ) = _
    change (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) (k ∘ coord (n := n) x) y (X.val y) : ℝ) = _
      at ha
    rw [hb]
    refine ha.trans ?_
    have he := coordinateField_apply hz X.val
    change F z = mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (extChartAt 𝓘(ℝ, Model n) x)
      y (X.val y) at he
    rw [← he]
    change (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) k z (F z) : ℝ) = _
    calc
      _ = fderiv ℝ k z (F z) := DFunLike.congr_fun mfderiv_eq_fderiv _
      _ = _ := DFunLike.congr_fun hk.fderiv _
  have hBy : coordinateField x (VectorField.mlieBracket 𝓘(ℝ, Model n) X.val Y) z =
      -(fderiv ℝ F z) u := by
    rw [coordinateBracket hz, VectorField.lieBracket, hY.fderiv_eq, hY.eq_of_nhds]
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, zero_sub, F]
  have hBz : coordinateField x (VectorField.mlieBracket 𝓘(ℝ, Model n) X.val Z) z =
      -(fderiv ℝ F z) v := by
    rw [coordinateBracket hz, VectorField.lieBracket, hZ.fderiv_eq, hZ.eq_of_nhds]
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, zero_sub, F]
  have hyz := coordinateMetric_contract hz g (VectorField.mlieBracket 𝓘(ℝ, Model n) X.val Y) Z
  have hzy := coordinateMetric_contract hz g Y (VectorField.mlieBracket 𝓘(ℝ, Model n) X.val Z)
  rw [hBy, hZ.eq_of_nhds, map_neg, ContinuousLinearMap.neg_apply] at hyz
  rw [hY.eq_of_nhds, hBz, map_neg] at hzy
  have hX := X.property Y Z y
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) (f y)
      (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) f y (X.val y)) -
    g.form y (VectorField.mlieBracket 𝓘(ℝ, Model n) X.val Y y) (Z y) -
    g.form y (Y y) (VectorField.mlieBracket 𝓘(ℝ, Model n) X.val Z y) = 0 at hX
  rw [hD, ← hyz, ← hzy] at hX
  linear_combination hX

end

end
open scoped ContDiff Topology
open Set Filter

section
variable {D E F : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable local instance : NormedAddCommGroup (D →L[ℝ] E →L[ℝ] F) := inferInstance
noncomputable local instance : NormedSpace ℝ (D →L[ℝ] E →L[ℝ] F) := inferInstance


section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem covector_second_derivative
    {S : Set E} (hS : IsOpen S)
    {a : E → E →L[ℝ] ℝ}
    {A : E → (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
    (ha : ContDiffOn ℝ 2 a S) (hA : ContDiffOn ℝ 1 A S)
    (eqn : ∀ x ∈ S, ∀ u v : E,
      fderiv ℝ a x u v + fderiv ℝ a x v u = A x (a x) u v)
    {x : E} (hx : x ∈ S) (u v w : E) :
    let Q := fun u v w ↦ A x (fderiv ℝ a x u) v w + fderiv ℝ A x u (a x) v w
    2 * fderiv ℝ (fderiv ℝ a) x u v w = Q u v w + Q v u w - Q w u v := by
  let D := fderiv ℝ (fderiv ℝ a) x
  let Q := fun u v w ↦ A x (fderiv ℝ a x u) v w + fderiv ℝ A x u (a x) v w
  change 2 * D u v w = Q u v w + Q v u w - Q w u v
  have ha' := (ha x hx).contDiffAt (hS.mem_nhds hx)
  have hA' := (hA x hx).contDiffAt (hS.mem_nhds hx)
  have hd := (ha'.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsym (u v w : E) : D u v w = D v u w := by
    exact congrArg (fun c : E →L[ℝ] ℝ ↦ c w)
      ((ha'.isSymmSndFDerivAt (by simp [minSmoothness])).eq u v)
  have hdiff (u v w : E) : D u v w + D u w v = Q u v w := by
    have hh : (fun y ↦ fderiv ℝ a y v w + fderiv ℝ a y w v) =ᶠ[𝓝 x]
        (fun y ↦ A y (a y) v w) :=
      Filter.eventually_of_mem (hS.mem_nhds hx) fun y hy ↦ eqn y hy v w
    have h₁ := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).clm_apply
      (hasFDerivAt_const w x)
    have h₂ := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).clm_apply
      (hasFDerivAt_const v x)
    have h₃ := (((hA'.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (ha'.differentiableAt (by decide)).hasFDerivAt).clm_apply
      (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
    have hh' := congrArg (fun c : E →L[ℝ] ℝ ↦ c u)
      (((h₁.add h₂).congr_of_eventuallyEq hh.symm).unique h₃)
    simpa [D, Q] using hh'
  linarith only [hdiff u v w, hdiff v u w, hdiff w u v,
    hsym u v w, hsym u w v, hsym v w u]

private theorem norm_clm_apply_three
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] F) (u v w : E) :
    ‖T u v w‖ ≤ ‖T‖ * ‖u‖ * ‖v‖ * ‖w‖ := by
  calc
    _ ≤ ‖T u v‖ * ‖w‖ := (T u v).le_opNorm w
    _ ≤ (‖T u‖ * ‖v‖) * ‖w‖ := by gcongr; exact (T u).le_opNorm v
    _ ≤ _ := by gcongr; exact T.le_opNorm u

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 250000 in
private theorem covector_second_derivative_bound
    {S : Set E} (hS : IsOpen S)
    {a : E → E →L[ℝ] ℝ}
    {A : E → (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
    (ha : ContDiffOn ℝ 2 a S) (hA : ContDiffOn ℝ 1 A S)
    (eqn : ∀ x ∈ S, ∀ u v : E,
      fderiv ℝ a x u v + fderiv ℝ a x v u = A x (a x) u v)
    {x : E} (hx : x ∈ S) :
    ‖fderiv ℝ (fderiv ℝ a) x‖ ≤
      (3 / 2) * (‖A x‖ * ‖fderiv ℝ a x‖ + ‖fderiv ℝ A x‖ * ‖a x‖) := by
  let C : ℝ := ‖A x‖ * ‖fderiv ℝ a x‖ + ‖fderiv ℝ A x‖ * ‖a x‖
  let Q := fun u v w ↦ A x (fderiv ℝ a x u) v w + fderiv ℝ A x u (a x) v w
  change _ ≤ (3 / 2) * C
  have hC : 0 ≤ C := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have hQ (u v w : E) : ‖Q u v w‖ ≤ C * ‖u‖ * ‖v‖ * ‖w‖ := by
    have hmain := (norm_clm_apply_three ((A x).comp (fderiv ℝ a x)) u v w)
    have herr := (norm_clm_apply_three ((fderiv ℝ A x).flip (a x)) u v w)
    change ‖A x (fderiv ℝ a x u) v w + fderiv ℝ A x u (a x) v w‖ ≤ _
    calc
      _ ≤ ‖A x (fderiv ℝ a x u) v w‖ + ‖fderiv ℝ A x u (a x) v w‖ := norm_add_le _ _
      _ ≤ ‖(A x).comp (fderiv ℝ a x)‖ * ‖u‖ * ‖v‖ * ‖w‖ +
          ‖(fderiv ℝ A x).flip (a x)‖ * ‖u‖ * ‖v‖ * ‖w‖ := add_le_add hmain herr
      _ ≤ (‖A x‖ * ‖fderiv ℝ a x‖) * ‖u‖ * ‖v‖ * ‖w‖ +
          (‖fderiv ℝ A x‖ * ‖a x‖) * ‖u‖ * ‖v‖ * ‖w‖ := by
        gcongr
        · exact ContinuousLinearMap.opNorm_comp_le _ _
        · simpa only [ContinuousLinearMap.opNorm_flip] using
            (fderiv ℝ A x).flip.le_opNorm (a x)
      _ = _ := by dsimp [C]; ring
  have hD : 2 * fderiv ℝ (fderiv ℝ a) x u v w =
      Q u v w + Q v u w - Q w u v := covector_second_derivative hS ha hA eqn hx u v w
  have h := congrArg (fun r : ℝ ↦ ‖r‖) hD
  rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  calc
    _ ≤ (‖Q u v w‖ + ‖Q v u w‖ + ‖Q w u v‖) / 2 := by
      have htri := (norm_sub_le (Q u v w + Q v u w) (Q w u v)).trans
        (add_le_add_left (norm_add_le (Q u v w) (Q v u w)) _)
      linarith only [h, htri]
    _ ≤ _ := by
      have hsum := add_le_add (add_le_add (hQ u v w) (hQ v u w)) (hQ w u v)
      linarith only [hsum, show
        C * ‖u‖ * ‖v‖ * ‖w‖ + C * ‖v‖ * ‖u‖ * ‖w‖ + C * ‖w‖ * ‖u‖ * ‖v‖ =
          2 * ((3 / 2) * C * ‖u‖ * ‖v‖ * ‖w‖) by ring]

end

private theorem jet_propagates_along_segment
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS : IsOpen S) {a : E → F} (ha : ContDiffOn ℝ 2 a S)
    {x v : E} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ S)
    (hinit : a x = 0) (hdinit : fderiv ℝ a x = 0)
    {K : ℝ}
    (bound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ a) (x + t • v)‖ ≤
        K * ‖(a (x + t • v), fderiv ℝ a (x + t • v))‖) :
    a (x + v) = 0 ∧ fderiv ℝ a (x + v) = 0 := by
  let line : ℝ → E := fun t ↦ x + t • v
  let jet : ℝ → F × (E →L[ℝ] F) := fun t ↦ (a (line t), fderiv ℝ a (line t))
  let D : ℝ → F × (E →L[ℝ] F) := fun t ↦
    (fderiv ℝ a (line t) v, fderiv ℝ (fderiv ℝ a) (line t) v)
  have hda := ha.fderiv_of_isOpen (m := 1) hS (by norm_num)
  have hl : ∀ t, HasDerivAt line v t := by
    intro t
    simpa [line] using (((hasDerivAt_id' t).smul_const v).const_add x)
  have hj : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt jet (D t) t := by
    intro t ht
    have ha' := (ha.contDiffAt (hS.mem_nhds (hseg t ht))).differentiableAt (by decide)
    have hda' := (hda.contDiffAt (hS.mem_nhds (hseg t ht))).differentiableAt one_ne_zero
    exact (ha'.hasFDerivAt.prodMk hda'.hasFDerivAt).comp_hasDerivAt t (hl t)
  have hjet : ∀ t ∈ Icc (0 : ℝ) 1, jet t = 0 := by
    apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f' := D) (K := max 1 K * ‖v‖)
    · exact fun t ht ↦ (hj t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hj t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt
    · simp [jet, line, hinit, hdinit]
    · intro t ht
      have h₁ := (fderiv ℝ a (line t)).le_opNorm v
      have h₂ := (fderiv ℝ (fderiv ℝ a) (line t)).le_opNorm v
      have hj' : ‖fderiv ℝ a (line t)‖ ≤ ‖jet t‖ := le_max_right _ _
      have h₁' : ‖fderiv ℝ a (line t)‖ ≤ max 1 K * ‖jet t‖ := by
        calc
          _ ≤ ‖jet t‖ := hj'
          _ = 1 * ‖jet t‖ := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      have h₂' : ‖fderiv ℝ (fderiv ℝ a) (line t)‖ ≤ max 1 K * ‖jet t‖ :=
        (bound t ⟨ht.1, ht.2.le⟩).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      change max _ _ ≤ _
      rw [mul_right_comm (max 1 K)]
      exact max_le (h₁.trans (mul_le_mul_of_nonneg_right h₁' (norm_nonneg v)))
        (h₂.trans (mul_le_mul_of_nonneg_right h₂' (norm_nonneg v)))
  have h := hjet 1 (by simp)
  simpa [jet, line, Prod.ext_iff] using h


set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 250000 in
private theorem covector_jet_uniqueness
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsOpen S)
    {a : E → E →L[ℝ] ℝ}
    {A : E → (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
    (ha : ContDiffOn ℝ 2 a S) (hA : ContDiffOn ℝ 1 A S)
    (eqn : ∀ x ∈ S, ∀ u v : E,
      fderiv ℝ a x u v + fderiv ℝ a x v u = A x (a x) u v)
    {x v : E} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ S)
    (hinit : a x = 0) (hdinit : fderiv ℝ a x = 0) :
    a (x + v) = 0 ∧ fderiv ℝ a (x + v) = 0 := by
  let c (y : E) := ‖A y‖ + ‖fderiv ℝ A y‖
  let line (t : ℝ) := x + t • v
  have hAcont : ContinuousOn A S := hA.continuousOn
  have hdAcont : ContinuousOn (fderiv ℝ A) S :=
    (hA.fderiv_of_isOpen (m := 0) hS (by norm_num)).continuousOn
  have hc : ContinuousOn c S := by
    exact (ContinuousOn.norm (f := A) hAcont).add
      (ContinuousOn.norm (f := fderiv ℝ A) hdAcont)
  have hline : ContinuousOn line (Icc 0 1) := by fun_prop
  have hcont : ContinuousOn (fun t ↦ c (line t)) (Icc 0 1) :=
    hc.comp hline hseg
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image hcont
  apply jet_propagates_along_segment hS ha hseg hinit hdinit (K := (3 / 2) * K)
  intro t ht
  have hl := covector_second_derivative_bound hS ha hA eqn (hseg t ht)
  have hbound : c (line t) ≤ K := hK (mem_image_of_mem _ ht)
  let m := ‖(a (line t), fderiv ℝ a (line t))‖
  have ha' : ‖a (line t)‖ ≤ m := le_max_left _ _
  have hd' : ‖fderiv ℝ a (line t)‖ ≤ m := le_max_right _ _
  refine hl.trans ?_
  calc
    _ ≤ (3 / 2) * (‖A (line t)‖ * m + ‖fderiv ℝ A (line t)‖ * m) := by gcongr
    _ = (3 / 2) * c (line t) * m := by dsimp [c]; ring
    _ ≤ _ := by gcongr

end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
noncomputable local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
noncomputable local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 250000 in
private theorem field_jet_uniqueness
    {S : Set E} (hS : IsOpen S)
    {F : E → E} {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hF : ContDiffOn ℝ 2 F S) (hG : ContDiffOn ℝ 2 G S)
    (hinv : ∀ x ∈ S, (G x).IsInvertible)
    (hsym : ∀ x ∈ S, ∀ u v, G x u v = G x v u)
    (hK : ∀ x ∈ S, ∀ u v,
      fderiv ℝ G x (F x) u v + G x (fderiv ℝ F x u) v + G x u (fderiv ℝ F x v) = 0)
    {x v : E} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ S)
    (h0 : F x = 0) (h1 : fderiv ℝ F x = 0) :
    F (x + v) = 0 := by
  let a (y : E) : E →L[ℝ] ℝ := G y (F y)
  let D := fderiv ℝ G
  let swap : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let C (y : E) := (D y).flip + swap.comp (D y).flip - D y
  let A (y : E) := (C y).comp (G y).inverse
  have ha : ContDiffOn ℝ 2 a S := hG.clm_apply hF
  have hd : ContDiffOn ℝ 1 D S := hG.fderiv_of_isOpen hS (by norm_num)
  let flipD := (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hflip' : ContDiff ℝ 1 flipD := flipD.contDiff
  have hflip : ContDiffOn ℝ 1 (fun y ↦ (D y).flip) S :=
    hflip'.comp_contDiffOn hd
  have hc : ContDiffOn ℝ 1 C S :=
    (hflip.add ((contDiffOn_const (c := swap)).clm_comp hflip)).sub hd
  have hi : ContDiffOn ℝ 1 (fun y ↦ (G y).inverse) S := by
    intro y hy
    exact (hinv y hy).contDiffAt_map_inverse.comp_contDiffWithinAt y
      ((hG.of_le (by norm_num)) y hy)
  have hA : ContDiffOn ℝ 1 A S := hc.clm_comp hi
  have eqn (y : E) (hy : y ∈ S) (u w : E) :
      fderiv ℝ a y u w + fderiv ℝ a y w u = A y (a y) u w := by
    have hg := (hG.contDiffAt (hS.mem_nhds hy)).differentiableAt (by decide)
    have hf := (hF.contDiffAt (hS.mem_nhds hy)).differentiableAt (by decide)
    have hda := (hg.hasFDerivAt.clm_apply hf.hasFDerivAt).fderiv
    have hi' : (G y).inverse (a y) = F y := (hinv y hy).inverse_apply_eq.mpr rfl
    rw [hda]
    simp only [A, C, ContinuousLinearMap.comp_apply, hi', ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply]
    change
      G y (fderiv ℝ F y u) w + D y u (F y) w +
        (G y (fderiv ℝ F y w) u + D y w (F y) u) =
      D y u (F y) w + D y w (F y) u - D y (F y) u w
    rw [hsym y hy (fderiv ℝ F y w) u]
    linear_combination hK y hy u w
  have hx : x ∈ S := by simpa using hseg 0 (by simp)
  have hxv : x + v ∈ S := by simpa using hseg 1 (by simp)
  have ha0 : a x = 0 := by simp [a, h0]
  have ha1 : fderiv ℝ a x = 0 := by
    have hg := (hG.contDiffAt (hS.mem_nhds hx)).differentiableAt (by decide)
    have hf := (hF.contDiffAt (hS.mem_nhds hx)).differentiableAt (by decide)
    rw [(hg.hasFDerivAt.clm_apply hf.hasFDerivAt).fderiv, h0, h1]
    ext u w
    simp
  have hz := (covector_jet_uniqueness hS ha hA eqn hseg ha0 ha1).1
  have hz' : (G (x + v)).inverse (a (x + v)) = F (x + v) :=
    (hinv (x + v) hxv).inverse_apply_eq.mpr rfl
  rw [hz, map_zero] at hz'
  exact hz'.symm

end

section

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

private theorem metric_form_symmetric (g : PseudoRiemannianMetric n M p q)
    (x : M) (u v : TangentSpace 𝓘(ℝ, Model n) x) : g.form x u v = g.form x v u := by
  obtain ⟨e, he⟩ := g.signature x
  rw [he u v, he v u]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem metric_form_injective (g : PseudoRiemannianMetric n M p q) (x : M) :
    Function.Injective (g.form x) := by
  obtain ⟨e, he⟩ := g.signature x
  apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective (g.form x).toLinearMap)
  refine LinearMap.ker_eq_bot'.mpr fun u hu ↦ ?_
  apply e.injective
  ext i
  have hu' := congrArg (fun a : TangentSpace 𝓘(ℝ, Model n) x →L[ℝ] ℝ ↦
    a (e.symm (Pi.single i 1))) hu
  change g.form x u (e.symm (Pi.single i 1)) = (0 : ℝ) at hu'
  rw [he, e.apply_symm_apply, Finset.sum_eq_single i] at hu'
  · by_cases hi : i.val < p <;> simpa [Pi.single_eq_same, hi] using hu'
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private theorem coordinateMetric_symmetric {x : M} {z : Model n}
    (hz : z ∈ (coord (n := n) x).target) (g : PseudoRiemannianMetric n M p q) (u v : Model n) :
    coordinateMetric x g z u v = coordinateMetric x g z v u := by
  rw [coordinateMetric_apply hz, coordinateMetric_apply hz]
  exact metric_form_symmetric g _ _ _

private theorem coordinateMetric_invertible {x : M} {z : Model n}
    (hz : z ∈ (coord (n := n) x).target) (g : PseudoRiemannianMetric n M p q) :
    (coordinateMetric x g z).IsInvertible := by
  let y := (coord (n := n) x).symm z
  let t := tangentTriv (n := n) x
  have hy : y ∈ t.baseSet := by
    simpa only [t, y, tangentTriv, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (coord (n := n) x).map_target hz
  have hinj : Function.Injective (coordinateMetric x g z) := by
    intro u v huv
    have he : g.form y (t.symm y u) = g.form y (t.symm y v) := by
      ext w
      let w' := (t ⟨y, w⟩).2
      have hw : t.symm y w' = w := t.symm_apply_apply_mk hy w
      rw [← hw]
      have h := congrArg (fun a : Model n →L[ℝ] ℝ ↦ a w') huv
      simpa only [coordinateMetric_apply hz] using h
    have h := metric_form_injective g y he
    have hu := congrArg Prod.snd (t.apply_mk_symm hy u)
    have hv := congrArg Prod.snd (t.apply_mk_symm hy v)
    exact hu.symm.trans ((congrArg (fun w : TangentSpace 𝓘(ℝ, Model n) y ↦ (t ⟨y, w⟩).2) h).trans hv)
  let L := (coordinateMetric x g z).toLinearMap
  let e : ((Model n) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] ((Model n) →L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap
  have hf : Module.finrank ℝ (Model n) = Module.finrank ℝ (Model n →L[ℝ] ℝ) :=
    (Module.finrank_linearMap_self (R := ℝ) (S := ℝ) (M := Model n)).symm.trans e.finrank_eq
  have hi : Function.Injective L := hinj
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).mp hi
  let B := ContinuousLinearEquiv.ofBijective (coordinateMetric x g z)
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  exact ⟨B, rfl⟩

private theorem coordinateField_eq_zero_iff {x : M} {z : Model n}
    (hz : z ∈ (coord (n := n) x).target) (X : SmoothVectorField n M) :
    coordinateField x X z = 0 ↔ X ((coord (n := n) x).symm z) = 0 := by
  rw [coordinateField_apply hz]
  have h :=
    mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hz
  have hi : Function.Injective (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (coord (n := n) x)
      ((coord (n := n) x).symm z)) := by
    intro u v huv
    have hh := congrArg (fun f ↦ f u) h
    have hh' := congrArg (fun f ↦ f v) h
    exact hh.symm.trans ((congrArg _ huv).trans hh')
  constructor
  · intro h
    exact hi (h.trans (map_zero _).symm)
  · intro h
    rw [h, map_zero]
    rfl

private theorem two_le_smooth : (2 : ℕ∞ω) ≤ ∞ := by
  change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
  exact WithTop.coe_le_coe.mpr le_top

private theorem killingField_zero_germ {x : M} {z : Model n}
    (hz : z ∈ (coord (n := n) x).target) (g : PseudoRiemannianMetric n M p q)
    (X : killingFields g)
    (h0 : coordinateField x X.val z = 0) (h1 : fderiv ℝ (coordinateField x X.val) z = 0) :
    ∀ᶠ y in 𝓝 ((coord (n := n) x).symm z), X.val y = 0 := by
  let c := coord (n := n) x
  have hS : IsOpen c.target := isOpen_extChartAt_target x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hS z hz
  have hF := (coordinateField_smooth x X.val.contMDiff).of_le (m := 2) two_le_smooth
  have hG := (coordinateMetric_smooth x g).of_le (m := 2) two_le_smooth
  have hVan (w : Model n) (hw : w ∈ Metric.ball z r) : coordinateField x X.val w = 0 := by
    have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : z + t • (w - z) ∈ c.target := by
      apply hball
      exact (convex_ball z r).add_smul_sub_mem (Metric.mem_ball_self hr) hw ht
    simpa using field_jet_uniqueness hS hF hG
      (fun _ ht ↦ coordinateMetric_invertible ht g)
      (fun _ ht ↦ coordinateMetric_symmetric ht g)
      (fun _ ht ↦ coordinateKilling ht g X) hseg h0 h1
  have hc := (continuousAt_extChartAt' (c.map_target hz)).tendsto
  have hcoord : c ((c.symm) z) = z := c.right_inv hz
  change Tendsto c (𝓝 (c.symm z)) (𝓝 (c (c.symm z))) at hc
  rw [hcoord] at hc
  filter_upwards [hc.eventually (Metric.ball_mem_nhds z hr),
    extChartAt_source_mem_nhds' (c.map_target hz)] with y hy hys
  have hs := c.map_source hys
  have h := (coordinateField_eq_zero_iff hs X.val).mp (hVan (c y) hy)
  rwa [c.left_inv hys] at h

private theorem killingField_first_jet_unique [ConnectedSpace M]
    (g : PseudoRiemannianMetric n M p q) (X : killingFields g) (x : M)
    (h0 : X.val x = 0) (h1 : fderiv ℝ (coordinateField x X.val) (coord (n := n) x x) = 0) :
    X = 0 := by
  let U : Set M := { y | ∀ᶠ w in 𝓝 y, X.val w = 0 }
  have hUopen : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ hy ↦ eventually_eventually_nhds.mpr hy
  have germ_at_center (y : M) (hy0 : coordinateField y X.val (coord (n := n) y y) = 0)
      (hy1 : fderiv ℝ (coordinateField y X.val) (coord (n := n) y y) = 0) : y ∈ U := by
    have h := killingField_zero_germ (mem_extChartAt_target (I := 𝓘(ℝ, Model n)) y) g X hy0 hy1
    simpa only [U, coord, Set.mem_setOf_eq, extChartAt_to_inv] using h
  have hUclosed : IsClosed U := by
    apply isClosed_of_closure_subset
    intro y hy
    let c := coord (n := n) y
    let F := coordinateField y X.val
    let J (w : M) := (F (c w), fderiv ℝ F (c w))
    have hcy : c y ∈ c.target := mem_extChartAt_target y
    have hd := (coordinateField_smooth y X.val.contMDiff).contDiffAt
      (extChartAt_target_mem_nhds' hcy)
    have hc : ContinuousAt c y := continuousAt_extChartAt y
    have hJ : ContinuousAt J y := (hd.continuousAt.comp hc).prodMk
      (((hd.of_le two_le_smooth).fderiv_right (m := 0) (by norm_num)).continuousAt.comp hc)
    have hJ0 : J =ᶠ[𝓝[U] y] 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (extChartAt_source_mem_nhds (I := 𝓘(ℝ, Model n)) y)] with w hw hws
      have hwt : c w ∈ c.target := c.map_source hws
      have hcont : ContinuousAt c.symm (c w) := continuousAt_extChartAt_symm'' hwt
      have hleft : c.symm (c w) = w := c.left_inv hws
      have ht : Tendsto c.symm (𝓝 (c w)) (𝓝 w) := by
        exact hcont.tendsto.trans (le_of_eq (congrArg nhds hleft))
      have hFa : F =ᶠ[𝓝 (c w)] 0 := by
        filter_upwards [ht.eventually hw, extChartAt_target_mem_nhds' hwt] with w' hw' hw't
        exact (coordinateField_eq_zero_iff hw't X.val).mpr hw'
      have hdf := hFa.fderiv_eq (𝕜 := ℝ)
      have hff := hFa.eq_of_nhds
      simp only [Pi.zero_apply, fderiv_zero] at hdf hff
      exact Prod.ext hff hdf
    letI : NeBot (𝓝[U] y) := mem_closure_iff_nhdsWithin_neBot.mp hy
    have hlim : J y = 0 := tendsto_nhds_unique_of_eventuallyEq
      hJ.continuousWithinAt tendsto_const_nhds hJ0
    exact germ_at_center y (congrArg Prod.fst hlim) (congrArg Prod.snd hlim)
  have hx : x ∈ U := by
    apply germ_at_center x _ h1
    apply (coordinateField_eq_zero_iff
      (mem_extChartAt_target (I := 𝓘(ℝ, Model n)) x) X.val).mpr
    change X.val ((coord (n := n) x).symm (coord (n := n) x x)) = 0
    rwa [(coord (n := n) x).left_inv (mem_extChartAt_source x)]
  have hU : U = univ := IsClopen.eq_univ ⟨hUclosed, hUopen⟩ ⟨x, hx⟩
  apply Subtype.ext
  apply DFunLike.ext
  intro y
  have h : y ∈ U := hU ▸ mem_univ y
  have hh := mem_of_mem_nhds h
  simpa [ContMDiffSection.coe_zero] using hh

end

noncomputable section

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

private def valueInChart (x : M) (z : Model n) (hz : z ∈ (coord (n := n) x).target) :
    SmoothVectorField n M →ₗ[ℝ] Model n where
  toFun X := coordinateField x X z
  map_add' X Y := by
    simp only [coordinateField_apply hz, ContMDiffSection.coe_add, Pi.add_apply, map_add]
    rfl
  map_smul' c X := by
    simp only [coordinateField_apply hz, ContMDiffSection.coe_smul, Pi.smul_apply, map_smul,
      RingHom.id_apply]
    rfl

private theorem coordinateField_contDiffAt {x : M} {z : Model n}
    (hz : z ∈ (coord (n := n) x).target) (X : SmoothVectorField n M) :
    ContDiffAt ℝ ∞ (coordinateField x X) z :=
  (coordinateField_smooth x X.contMDiff).contDiffAt (extChartAt_target_mem_nhds' hz)

private def derivativeInChart (x : M) (z : Model n) (hz : z ∈ (coord (n := n) x).target) :
    SmoothVectorField n M →ₗ[ℝ] (Model n →L[ℝ] Model n) where
  toFun X := fderiv ℝ (coordinateField x X) z
  map_add' X Y := by
    change fderiv ℝ (coordinateField x (X + Y : SmoothVectorField n M)) z = _
    have h : coordinateField x (X + Y : SmoothVectorField n M) =ᶠ[𝓝 z]
        coordinateField x X + coordinateField x Y := by
      filter_upwards [extChartAt_target_mem_nhds' hz] with w hw
      exact (valueInChart x w hw).map_add X Y
    rw [h.fderiv_eq]
    exact fderiv_add ((coordinateField_contDiffAt hz X).differentiableAt (by simp))
      ((coordinateField_contDiffAt hz Y).differentiableAt (by simp))
  map_smul' c X := by
    change fderiv ℝ (coordinateField x (c • X : SmoothVectorField n M)) z = _
    have h : coordinateField x (c • X : SmoothVectorField n M) =ᶠ[𝓝 z]
        c • coordinateField x X := by
      filter_upwards [extChartAt_target_mem_nhds' hz] with w hw
      exact (valueInChart x w hw).map_smul c X
    rw [h.fderiv_eq]
    exact fderiv_const_smul ((coordinateField_contDiffAt hz X).differentiableAt (by simp)) c

private abbrev centerInChart (x : M) : Model n := coord (n := n) x x

private def killingJet (g : PseudoRiemannianMetric n M p q) (x : M) :
    killingFields g →ₗ[ℝ] Model n × (Model n →L[ℝ] Model n) :=
  ((valueInChart x (centerInChart x) (mem_extChartAt_target x)).prod
    (derivativeInChart x (centerInChart x) (mem_extChartAt_target x))).comp (killingFields g).subtype

private theorem killingJet_injective (g : PseudoRiemannianMetric n M p q) (x : M) :
    Function.Injective (killingJet g x) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro X hX
  have h0 : coordinateField x X.val (centerInChart x) = 0 := congrArg Prod.fst hX
  have h1 : fderiv ℝ (coordinateField x X.val) (centerInChart x) = 0 := congrArg Prod.snd hX
  have h := (coordinateField_eq_zero_iff (mem_extChartAt_target x) X.val).mp h0
  change X.val ((coord (n := n) x).symm (coord (n := n) x x)) = 0 at h
  rw [(coord (n := n) x).left_inv (mem_extChartAt_source x)] at h
  exact killingField_first_jet_unique g X x h h1

private theorem killingFields_finite (g : PseudoRiemannianMetric n M p q) (x : M) :
    Module.Finite ℝ (killingFields g) := by
  let e : (Model n →L[ℝ] Model n) ≃ₗ[ℝ] (Model n →ₗ[ℝ] Model n) :=
    LinearMap.toContinuousLinearMap.symm
  letI : Module.Finite ℝ (Model n →L[ℝ] Model n) :=
    Module.Finite.of_injective e.toLinearMap e.injective
  exact Module.Finite.of_injective (killingJet g x) (killingJet_injective g x)

end

noncomputable section

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

private theorem center_metric_diagonal (g : PseudoRiemannianMetric n M p q) (x : M) :
    n = p + q ∧ ∃ (s : Fin n → ℝ) (e : Model n ≃ₗ[ℝ] Model n),
      (∀ i, s i * s i = 1) ∧ (∀ i, s i = if i.val < p then -1 else 1) ∧
      ∀ u v, coordinateMetric x g (centerInChart x) u v =
        ∑ i, s i * e u i * e v i := by
  obtain ⟨d, hd⟩ := g.signature x
  have hn : n = p + q := by
    have h := d.finrank_eq
    change Module.finrank ℝ (Model n) = Module.finrank ℝ (Model (p + q)) at h
    simpa [Module.finrank_pi] using h
  refine ⟨hn, ?_⟩
  subst n
  let t := tangentTriv (n := p + q) x
  have hx : x ∈ t.baseSet := by
    simpa only [t, tangentTriv, TangentBundle.trivializationAt_baseSet] using
      mem_chart_source (Model (p + q)) x
  let e := (t.continuousLinearEquivAt ℝ x hx).symm.toLinearEquiv.trans d
  refine ⟨fun i ↦ if i.val < p then -1 else 1, e, ?_, (fun _ ↦ rfl), ?_⟩
  · intro i
    by_cases hi : i.val < p <;> simp [hi]
  · intro u v
    rw [coordinateMetric_apply (mem_extChartAt_target (I := 𝓘(ℝ, Model (p + q))) x)]
    have hleft : (coord (n := p + q) x).symm (centerInChart x) = x :=
      (coord (n := p + q) x).left_inv (mem_extChartAt_source x)
    rw [hleft]
    exact hd _ _

private def centerValue (g : PseudoRiemannianMetric n M p q) (x : M) :
    killingFields g →ₗ[ℝ] Model n :=
  (valueInChart x (centerInChart x) (mem_extChartAt_target x)).comp (killingFields g).subtype

private def centerDerivative (g : PseudoRiemannianMetric n M p q) (x : M) :
    killingFields g →ₗ[ℝ] (Model n →L[ℝ] Model n) :=
  (derivativeInChart x (centerInChart x) (mem_extChartAt_target x)).comp (killingFields g).subtype

private def jetMatrix (e : Model n ≃ₗ[ℝ] Model n) :
    (Model n →L[ℝ] Model n) ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap.symm.trans ((e.conjAlgEquiv ℝ).toLinearEquiv.trans LinearMap.toMatrix')

private theorem jetMatrix_mulVec (e : Model n ≃ₗ[ℝ] Model n)
    (A : Model n →L[ℝ] Model n) (v : Model n) :
    jetMatrix e A *ᵥ v = e (A (e.symm v)) := by
  let B : Model n →ₗ[ℝ] Model n := e.conjAlgEquiv ℝ A.toLinearMap
  exact LinearMap.toMatrix'_mulVec B v

set_option synthInstance.maxHeartbeats 120000 in
private theorem center_isotropy_matrix_mem (g : PseudoRiemannianMetric n M p q) (x : M)
    (s : Fin n → ℝ) (e : Model n ≃ₗ[ℝ] Model n)
    (he : ∀ u v, coordinateMetric x g (centerInChart x) u v = ∑ i, s i * e u i * e v i)
    (X : killingFields g) (hX : centerValue g x X = 0) :
    jetMatrix e (centerDerivative g x X) ∈ Skew s := by
  rw [mem_skew]
  intro i j
  let u : Model n := e.symm (Pi.single i 1)
  let v : Model n := e.symm (Pi.single j 1)
  have h := coordinateKilling (mem_extChartAt_target (I := 𝓘(ℝ, Model n)) x) g X u v
  change coordinateField x X.val (centerInChart x) = 0 at hX
  dsimp only at h
  rw [hX, map_zero] at h
  simp only [ContinuousLinearMap.zero_apply, zero_add] at h
  rw [he, he] at h
  simp only [u, v, LinearEquiv.apply_symm_apply] at h
  rw [Finset.sum_eq_single j, Finset.sum_eq_single i] at h
  · simp only [Pi.single_eq_same, mul_one, one_mul] at h
    let A := centerDerivative g x X
    have hi := congrFun (jetMatrix_mulVec e A (Pi.single i 1)) j
    have hj := congrFun (jetMatrix_mulVec e A (Pi.single j 1)) i
    simp only [Matrix.mulVec_single_one, Matrix.col_apply] at hi hj
    change jetMatrix e A j i = e (A u) j at hi
    change jetMatrix e A i j = e (A v) i at hj
    change s j * e (A u) j + s i * e (A v) i = 0 at h
    rw [hi, hj]
    linear_combination h
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem fderiv_bracket_at_zero {F G : E → E} {z : E}
    (hF : ContDiffAt ℝ 2 F z) (hG : ContDiffAt ℝ 2 G z)
    (hF0 : F z = 0) (hG0 : G z = 0) :
    fderiv ℝ (VectorField.lieBracket ℝ F G) z =
      (fderiv ℝ G z).comp (fderiv ℝ F z) - (fderiv ℝ F z).comp (fderiv ℝ G z) := by
  have hF' := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hG' := (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hFd := hF.differentiableAt (by decide)
  have hGd := hG.differentiableAt (by decide)
  have h := ((hG'.hasFDerivAt.clm_apply hFd.hasFDerivAt).sub
    (hF'.hasFDerivAt.clm_apply hGd.hasFDerivAt)).fderiv
  change fderiv ℝ ((fun y ↦ fderiv ℝ G y (F y)) - fun y ↦ fderiv ℝ F y (G y)) z = _
  rw [h]
  ext v
  simp [hF0, hG0]

end

noncomputable section

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

private theorem bracket_value_jet (x : M) {X Y Z : SmoothVectorField n M}
    (hZ : ∀ y, Z y = VectorField.mlieBracket 𝓘(ℝ, Model n) X Y y)
    (hX0 : coordinateField x X (centerInChart x) = 0) :
    coordinateField x Z (centerInChart x) =
      -(fderiv ℝ (coordinateField x X) (centerInChart x))
        (coordinateField x Y (centerInChart x)) := by
  have hZe : (Z : ∀ y, TangentSpace 𝓘(ℝ, Model n) y) = VectorField.mlieBracket 𝓘(ℝ, Model n) X Y := funext hZ
  rw [hZe, coordinateBracket (mem_extChartAt_target x)]
  simp only [VectorField.lieBracket, hX0, map_zero, zero_sub]

private theorem bracket_derivative_jet (x : M) {X Y Z : SmoothVectorField n M}
    (hZ : ∀ y, Z y = VectorField.mlieBracket 𝓘(ℝ, Model n) X Y y)
    (hX : coordinateField x X (centerInChart x) = 0)
    (hY : coordinateField x Y (centerInChart x) = 0) :
    fderiv ℝ (coordinateField x Z) (centerInChart x) =
      (fderiv ℝ (coordinateField x Y) (centerInChart x)).comp
        (fderiv ℝ (coordinateField x X) (centerInChart x)) -
      (fderiv ℝ (coordinateField x X) (centerInChart x)).comp
        (fderiv ℝ (coordinateField x Y) (centerInChart x)) := by
  have hZe : (Z : ∀ y, TangentSpace 𝓘(ℝ, Model n) y) = VectorField.mlieBracket 𝓘(ℝ, Model n) X Y := funext hZ
  have hz : centerInChart x ∈ (coord (n := n) x).target := mem_extChartAt_target x
  have h : coordinateField x Z =ᶠ[𝓝 (centerInChart x)]
      VectorField.lieBracket ℝ (coordinateField x X) (coordinateField x Y) := by
    filter_upwards [extChartAt_target_mem_nhds' hz] with w hw
    rw [hZe, coordinateBracket hw]
  rw [h.fderiv_eq]
  exact fderiv_bracket_at_zero ((coordinateField_contDiffAt hz X).of_le two_le_smooth)
    ((coordinateField_contDiffAt hz Y).of_le two_le_smooth) hX hY

end

noncomputable section

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

private theorem jetMatrix_comp (e : Model n ≃ₗ[ℝ] Model n)
    (A B : Model n →L[ℝ] Model n) :
    jetMatrix e (A.comp B) = jetMatrix e A * jetMatrix e B := by
  let j : (Model n →ₗ[ℝ] Model n) ≃ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (e.conjAlgEquiv ℝ).trans LinearMap.toMatrixAlgEquiv'
  exact j.map_mul A.toLinearMap B.toLinearMap

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem near_maximal_center_data
    (g : PseudoRiemannianMetric n M p q) (x : M) (hn : 3 ≤ n)
    (W : Submodule ℝ (killingFields g))
    (bracket_closed : ∀ X Y : W, ∃ Z : W, ∀ y,
      Z.val.val y = VectorField.mlieBracket 𝓘(ℝ, Model n) X.val.val Y.val.val y)
    (hd : Module.finrank ℝ W = n * (n + 1) / 2 - 1) :
    ∃ (s : Fin n → ℝ) (e : Model n ≃ₗ[ℝ] Model n) (H : LieSubalgebra ℝ (Skew s)),
      n = p + q ∧ (∀ i, s i * s i = 1) ∧
      (∀ i, s i = if i.val < p then -1 else 1) ∧
      (∀ u v, coordinateMetric x g (centerInChart x) u v = ∑ i, s i * e u i * e v i) ∧
      Module.finrank ℝ ((Skew s) ⧸ H.toSubmodule) = 1 ∧
      Function.Surjective ((centerValue g x).comp W.subtype) ∧
      ∀ A : Skew s, A ∈ H ↔ ∃ X : W, centerValue g x X.val = 0 ∧
        jetMatrix e (centerDerivative g x X.val) = A.val := by
  letI := killingFields_finite g x
  obtain ⟨hnpq, s, e, hs, hsign, he⟩ := center_metric_diagonal g x
  let value : W →ₗ[ℝ] Model n := (centerValue g x).comp W.subtype
  let V := LinearMap.range (e.toLinearMap.comp value)
  let derivative : W →ₗ[ℝ] (Model n →L[ℝ] Model n) := (centerDerivative g x).comp W.subtype
  letI : LieRing (Matrix (Fin n) (Fin n) ℝ) := LieRing.ofAssociativeRing
  let j : LinearMap.ker value →ₗ[ℝ] Skew s :=
    (((jetMatrix e).toLinearMap.comp derivative).comp (LinearMap.ker value).subtype)
      |>.codRestrict (Skew s).toSubmodule fun X ↦
        center_isotropy_matrix_mem g x s e he X.val.val (LinearMap.mem_ker.mp X.prop)
  let H : LieSubalgebra ℝ (Skew s) :=
    { LinearMap.range j with
      lie_mem' := by
        rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩
        obtain ⟨Z, hZ⟩ := bracket_closed Y.val X.val
        have hX0 : coordinateField x X.val.val.val (centerInChart x) = 0 :=
          LinearMap.mem_ker.mp X.prop
        have hY0 : coordinateField x Y.val.val.val (centerInChart x) = 0 :=
          LinearMap.mem_ker.mp Y.prop
        have hZ0 : Z ∈ LinearMap.ker value := by
          apply LinearMap.mem_ker.mpr
          change coordinateField x Z.val.val (centerInChart x) = 0
          rw [bracket_value_jet x hZ hY0, hX0, map_zero, neg_zero]
        refine ⟨⟨Z, hZ0⟩, Subtype.ext ?_⟩
        change jetMatrix e (centerDerivative g x Z.val) =
          jetMatrix e (centerDerivative g x X.val.val) * jetMatrix e (centerDerivative g x Y.val.val) -
          jetMatrix e (centerDerivative g x Y.val.val) * jetMatrix e (centerDerivative g x X.val.val)
        change jetMatrix e (fderiv ℝ (coordinateField x Z.val.val) (centerInChart x)) = _
        rw [bracket_derivative_jet x hZ hY0 hX0, map_sub, jetMatrix_comp, jetMatrix_comp]
        rfl }
  have stable : ∀ A ∈ H, ∀ v ∈ V, (A : Skew s).val *ᵥ v ∈ V := by
    rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩
    obtain ⟨Z, hZ⟩ := bracket_closed Y X.val
    refine ⟨Z, ?_⟩
    have hX0 : coordinateField x X.val.val.val (centerInChart x) = 0 :=
      LinearMap.mem_ker.mp X.prop
    change e (coordinateField x Z.val.val (centerInChart x)) =
      jetMatrix e (derivative X.val) *ᵥ e (value Y)
    have hz : coordinateField x Z.val.val (centerInChart x) =
        (derivative X.val) (value Y) := by
      have hZe : (Z.val.val : ∀ y, TangentSpace 𝓘(ℝ, Model n) y) =
          VectorField.mlieBracket 𝓘(ℝ, Model n) Y.val.val X.val.val.val := funext hZ
      rw [hZe, coordinateBracket (mem_extChartAt_target x)]
      simp only [VectorField.lieBracket, hX0, map_zero, sub_zero]
      rfl
    rw [jetMatrix_mulVec, LinearEquiv.symm_apply_apply]
    exact congrArg e hz
  have hji : Function.Injective j := by
    intro X Y hXY
    apply Subtype.ext
    apply Subtype.ext
    apply killingJet_injective g x
    apply Prod.ext
    · change centerValue g x X.val.val = centerValue g x Y.val.val
      exact (LinearMap.mem_ker.mp X.prop).trans (LinearMap.mem_ker.mp Y.prop).symm
    · change centerDerivative g x X.val.val = centerDerivative g x Y.val.val
      apply (jetMatrix e).injective
      exact congrArg (fun A : Skew s ↦ A.val) hXY
  have hH : Module.finrank ℝ H = Module.finrank ℝ (LinearMap.ker value) :=
    (LinearEquiv.ofInjective j hji).finrank_eq.symm
  have hV : Module.finrank ℝ V = Module.finrank ℝ (LinearMap.range value) := by
    have hVr : V = (LinearMap.range value).map e.toLinearMap := LinearMap.range_comp _ _
    exact ((LinearEquiv.ofEq V _ hVr).trans (e.submoduleMap (LinearMap.range value)).symm).finrank_eq
  have hdim : Module.finrank ℝ H + Module.finrank ℝ V = Module.finrank ℝ W := by
    rw [hH, hV, add_comm]
    exact value.finrank_range_add_finrank_ker
  have hchoose : (n + 1).choose 2 = n * (n + 1) / 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
  have hsum : Module.finrank ℝ H + Module.finrank ℝ V = (n + 1).choose 2 - 1 := by
    rw [hdim, hchoose, hd]
  obtain ⟨hVtop, hc⟩ := orthogonal_near_maximal hn s hs H V stable hsum
  refine ⟨s, e, H, hnpq, hs, hsign, he, hc, ?_, ?_⟩
  · intro v
    have hv : e v ∈ V := by simp [hVtop]
    obtain ⟨X, hX⟩ := hv
    change e (((centerValue g x).comp W.subtype) X) = e v at hX
    exact ⟨X, e.injective hX⟩
  · intro A
    change A ∈ LinearMap.range j ↔ _
    constructor
    · rintro ⟨X, rfl⟩
      exact ⟨X.val, LinearMap.mem_ker.mp X.prop, rfl⟩
    · rintro ⟨X, hX, heq⟩
      exact ⟨⟨X, LinearMap.mem_ker.mpr hX⟩, Subtype.ext heq⟩

private theorem affine_hyperplane_contains_translations {n : ℕ} (hn : 3 ≤ n)
    (s : Fin n → ℝ) (hs : ∀ i, s i * s i = 1)
    (K : Submodule ℝ (Skew s × (Fin n → ℝ)))
    (closed : ∀ A B : Skew s, ∀ u v : Fin n → ℝ,
      (A, u) ∈ K → (B, v) ∈ K →
      (⁅A, B⁆, A.val *ᵥ v - B.val *ᵥ u) ∈ K)
    (hK : Module.finrank ℝ K = (n + 1).choose 2 - 1) :
    ∀ v : Fin n → ℝ, (0, v) ∈ K := by
  let proj : K →ₗ[ℝ] Skew s := (LinearMap.fst ℝ (Skew s) (Fin n → ℝ)).comp K.subtype
  let H : LieSubalgebra ℝ (Skew s) :=
    { LinearMap.range proj with
      lie_mem' := by
        rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩
        let Z : K := ⟨_, closed X.val.1 Y.val.1 X.val.2 Y.val.2 X.prop Y.prop⟩
        exact ⟨Z, rfl⟩ }
  let ι : (Fin n → ℝ) →ₗ[ℝ] (Skew s × (Fin n → ℝ)) :=
    LinearMap.inr ℝ (Skew s) (Fin n → ℝ)
  let V := K.comap ι
  let j : (LinearMap.ker proj) →ₗ[ℝ] V :=
    (((LinearMap.snd ℝ (Skew s) (Fin n → ℝ)).comp K.subtype).comp
        (LinearMap.ker proj).subtype).codRestrict V (by
      rintro ⟨⟨⟨A, v⟩, hK'⟩, hz⟩
      have h : A = 0 := LinearMap.mem_ker.mp hz
      subst A
      exact hK')
  have hj : Function.Bijective j := by
    constructor
    · rintro ⟨⟨⟨A, u⟩, hAu⟩, ha⟩ ⟨⟨⟨B, v⟩, hBv⟩, hb⟩ h
      have ha' : A = 0 := LinearMap.mem_ker.mp ha
      have hb' : B = 0 := LinearMap.mem_ker.mp hb
      have hc : u = v := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext (Prod.ext (ha'.trans hb'.symm) hc))
    · intro v
      refine ⟨⟨⟨(0, v.val), v.property⟩, LinearMap.mem_ker.mpr rfl⟩, ?_⟩
      exact Subtype.ext rfl
  have hsum : Module.finrank ℝ H + Module.finrank ℝ V = (n + 1).choose 2 - 1 := by
    change Module.finrank ℝ (LinearMap.range proj) + Module.finrank ℝ V = _
    rw [← (LinearEquiv.ofBijective j hj).finrank_eq, proj.finrank_range_add_finrank_ker, hK]
  have hstable : ∀ A ∈ H, ∀ v ∈ V, A.val *ᵥ v ∈ V := by
    rintro _ ⟨X, rfl⟩ v hv
    have h := closed X.val.1 0 X.val.2 v X.prop hv
    change (0, X.val.1.val *ᵥ v) ∈ K
    simpa only [lie_zero, ZeroMemClass.coe_zero, Matrix.zero_mulVec, sub_zero] using h
  obtain ⟨hV, -⟩ := orthogonal_near_maximal hn s hs H V hstable hsum
  intro v
  change v ∈ V
  simp [hV]

private theorem dimension_gap_from_bracket
    (g : PseudoRiemannianMetric n M p q) (x : M) (hn : 3 ≤ n) (h : 5 ≤ n ∨ 3 ≤ p ∨ 3 ≤ q)
    (W : Submodule ℝ (killingFields g))
    (bracket_closed : ∀ X Y : W, ∃ Z : W, ∀ y,
      Z.val.val y = VectorField.mlieBracket 𝓘(ℝ, Model n) X.val.val Y.val.val y) :
    Module.finrank ℝ W ≠ n * (n + 1) / 2 - 1 := by
  intro hd
  obtain ⟨s, e, H, hnpq, hs, hsign, _, hc, -, -⟩ :=
    near_maximal_center_data g x hn W bracket_closed hd
  obtain ⟨f, hf, hker⟩ := quotient_line_functional H.toSubmodule hc
  apply hf (signed_no_hyperplane h hnpq s hs hsign f ?_)
  intro a b ha hb
  change ⁅a, b⁆ ∈ LinearMap.ker f
  rw [hker]
  apply H.lie_mem
  · change a ∈ H.toSubmodule
    rwa [← hker]
  · change b ∈ H.toSubmodule
    rwa [← hker]

end


noncomputable section

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

private def completeSpan (g : PseudoRiemannianMetric n M p q) : Submodule ℝ (killingFields g) :=
  Submodule.span ℝ {X : killingFields g |
    ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧
      IsMIntegralCurve (I := 𝓘(ℝ, Model n)) γ (fun y ↦ X.val y)}

private theorem isometry_dimension_gap_of_bracket_closed
    (g : PseudoRiemannianMetric n M p q) (hn : 3 ≤ n)
    (h : 5 ≤ n ∨ 3 ≤ p ∨ 3 ≤ q)
    (bracket_closed : ∀ X Y : completeSpan g, ∃ Z : completeSpan g, ∀ y,
      Z.val.val y = VectorField.mlieBracket 𝓘(ℝ, Model n) X.val.val Y.val.val y) :
    isometryGroupDimension g ≠ (↑(n * (n + 1) / 2 - 1) : Cardinal) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  intro hd
  apply dimension_gap_from_bracket g x hn h (completeSpan g) bracket_closed
  apply Module.finrank_eq_of_rank_eq
  exact hd

end


section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
noncomputable local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
noncomputable local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

private noncomputable def coordinateKillingExpr (G : E → E →L[ℝ] E →L[ℝ] ℝ) (F : E → E)
    (y u v : E) : ℝ :=
  fderiv ℝ G y (F y) u v + G y (fderiv ℝ F y u) v + G y u (fderiv ℝ F y v)

private theorem derivative_coordinateKillingExpr
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {F : E → E} {x : E}
    (hG : ContDiffAt ℝ 2 G x) (hF : ContDiffAt ℝ 2 F x) (u v w : E)
    (hK : (fun y ↦ coordinateKillingExpr G F y u v) =ᶠ[𝓝 x] 0) :
    fderiv ℝ (fderiv ℝ G) x w (F x) u v + fderiv ℝ G x (fderiv ℝ F x w) u v +
      (fderiv ℝ G x w (fderiv ℝ F x u) v + G x (fderiv ℝ (fderiv ℝ F) x w u) v) +
      (fderiv ℝ G x w u (fderiv ℝ F x v) + G x u (fderiv ℝ (fderiv ℝ F) x w v)) = 0 := by
  have hDG := (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDF := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hG' := (hG.differentiableAt (by decide)).hasFDerivAt
  have hF' := (hF.differentiableAt (by decide)).hasFDerivAt
  have hA := ((hDG.hasFDerivAt.clm_apply hF').clm_apply (hasFDerivAt_const u x))
    |>.clm_apply (hasFDerivAt_const v x)
  have hB := (hG'.clm_apply (hDF.hasFDerivAt.clm_apply (hasFDerivAt_const u x)))
    |>.clm_apply (hasFDerivAt_const v x)
  have hC := (hG'.clm_apply (hasFDerivAt_const u x))
    |>.clm_apply (hDF.hasFDerivAt.clm_apply (hasFDerivAt_const v x))
  have hD := hK.fderiv_eq (𝕜 := ℝ)
  simp only [fderiv_zero, coordinateKillingExpr] at hD
  have h := congrArg (fun L : E →L[ℝ] ℝ ↦ L w) ((hA.add hB |>.add hC).fderiv.symm.trans hD)
  simp only [add_apply, map_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, Pi.zero_apply, zero_add, add_zero] at h
  linear_combination h

private theorem coordinateKillingExpr_bracket
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {F₁ F₂ : E → E} {x : E}
    (hG : ContDiffAt ℝ 2 G x) (hF₁ : ContDiffAt ℝ 2 F₁ x) (hF₂ : ContDiffAt ℝ 2 F₂ x)
    (hK₁ : ∀ u v, (fun y ↦ coordinateKillingExpr G F₁ y u v) =ᶠ[𝓝 x] 0)
    (hK₂ : ∀ u v, (fun y ↦ coordinateKillingExpr G F₂ y u v) =ᶠ[𝓝 x] 0)
    (u v : E) :
    coordinateKillingExpr G (VectorField.lieBracket ℝ F₁ F₂) x u v = 0 := by
  have hs : minSmoothness ℝ 2 ≤ 2 := by simp [minSmoothness_of_isRCLikeNormedField]
  have hDGsym := hG.isSymmSndFDerivAt hs
  have hD₁sym := hF₁.isSymmSndFDerivAt hs
  have hD₂sym := hF₂.isSymmSndFDerivAt hs
  have hD₁ := derivative_coordinateKillingExpr hG hF₁ u v (F₂ x) (hK₁ u v)
  have hD₂ := derivative_coordinateKillingExpr hG hF₂ u v (F₁ x) (hK₂ u v)
  rw [hDGsym (F₂ x) (F₁ x)] at hD₁
  rw [hD₁sym (F₂ x) u, hD₁sym (F₂ x) v] at hD₁
  rw [hD₂sym (F₁ x) u, hD₂sym (F₁ x) v] at hD₂
  have h1u := (hK₁ (fderiv ℝ F₂ x u) v).eq_of_nhds
  have h1v := (hK₁ u (fderiv ℝ F₂ x v)).eq_of_nhds
  have h2u := (hK₂ (fderiv ℝ F₁ x u) v).eq_of_nhds
  have h2v := (hK₂ u (fderiv ℝ F₁ x v)).eq_of_nhds
  simp only [coordinateKillingExpr, Pi.zero_apply] at h1u h1v h2u h2v
  have hDF₁ := (hF₁.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDF₂ := (hF₂.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hF₁' := (hF₁.differentiableAt (by decide)).hasFDerivAt
  have hF₂' := (hF₂.differentiableAt (by decide)).hasFDerivAt
  have hb := ((hDF₂.hasFDerivAt.clm_apply hF₁').sub (hDF₁.hasFDerivAt.clm_apply hF₂')).fderiv
  let B : E → E := (fun y ↦ fderiv ℝ F₂ y (F₁ y)) - fun y ↦ fderiv ℝ F₁ y (F₂ y)
  change coordinateKillingExpr G B x u v = 0
  unfold coordinateKillingExpr
  have hb' : fderiv ℝ B x = _ := hb
  rw [hb']
  simp only [B, Pi.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    add_apply, sub_apply, map_add, map_sub]
  linear_combination hD₂ - hD₁ - h1u - h1v + h2u + h2v


private theorem derivative_bilinear_symmetric
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hG : DifferentiableAt ℝ G x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ u v, G y u v = G y v u)
    (a b c : E) : fderiv ℝ G x a b c = fderiv ℝ G x a c b := by
  have h₁ := (hG.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)
  have h₂ := (hG.hasFDerivAt.clm_apply (hasFDerivAt_const c x)).clm_apply (hasFDerivAt_const b x)
  have he : (fun y ↦ G y b c) =ᶠ[𝓝 x] fun y ↦ G y c b := hsym.mono fun y hy ↦ hy b c
  have hh := congrArg (fun L : E →L[ℝ] ℝ ↦ L a) ((h₁.congr_of_eventuallyEq he.symm).unique h₂)
  simpa only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] using hh

private theorem koszul_hessian_isotropy
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {F : E → E} {x : E}
    (hG : ContDiffAt ℝ 2 G x) (hF : ContDiffAt ℝ 2 F x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ u v, G y u v = G y v u)
    (hND : Function.Injective (G x))
    (hK : ∀ u v, (fun y ↦ coordinateKillingExpr G F y u v) =ᶠ[𝓝 x] 0)
    (h0 : F x = 0) (Γ : E → E → E)
    (hΓ : ∀ a b c, 2 * G x (Γ a b) c =
      fderiv ℝ G x a b c + fderiv ℝ G x b a c - fderiv ℝ G x c a b)
    (u v : E) :
    let A := fderiv ℝ F x
    fderiv ℝ (fderiv ℝ F) x u v = A (Γ u v) - Γ (A u) v - Γ u (A v) := by
  let A := fderiv ℝ F x
  let D := fderiv ℝ (fderiv ℝ F) x
  change D u v = A (Γ u v) - Γ (A u) v - Γ u (A v)
  apply hND
  ext w
  simp only [map_sub, ContinuousLinearMap.sub_apply]
  have hsymG : ∀ u v, G x u v = G x v u := (Eventually.self_of_nhds hsym)
  have hsymD : ∀ a b c, fderiv ℝ G x a b c = fderiv ℝ G x a c b :=
    derivative_bilinear_symmetric (hG.differentiableAt (by decide)) hsym
  have hess : ∀ a b, D a b = D b a :=
    (hF.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq
  have hsk (a b : E) : G x (A a) b + G x a (A b) = 0 := by
    simpa only [coordinateKillingExpr, h0, map_zero, zero_apply, zero_add, Pi.zero_apply]
      using (hK a b).eq_of_nhds
  have hD (a b c : E) : G x (D a b) c + G x (D a c) b +
      fderiv ℝ G x (A a) b c + fderiv ℝ G x a (A b) c +
      fderiv ℝ G x a b (A c) = 0 := by
    have h := derivative_coordinateKillingExpr hG hF b c a (hK b c)
    simp only [h0, map_zero, zero_apply, zero_add,
      hsymG b (fderiv ℝ (fderiv ℝ F) x a c)] at h
    dsimp only [A, D]
    linear_combination h
  have h₁ := hD u v w
  have h₂ := hD v u w
  have h₃ := hD w u v
  rw [hess v u] at h₂
  rw [hess w u, hess w v] at h₃
  linear_combination (h₁ + h₂ - h₃ + hΓ u v (A w) + hΓ (A u) v w +
    hΓ u (A v) w - 2 * hsk (Γ u v) w) / 2

private theorem normalized_bracket_isotropy
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {F Y : E → E} {x : E}
    (hG : ContDiffAt ℝ 2 G x) (hF : ContDiffAt ℝ 2 F x) (hY : ContDiffAt ℝ 2 Y x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ u v, G y u v = G y v u)
    (hND : Function.Injective (G x))
    (hK : ∀ u v, (fun y ↦ coordinateKillingExpr G F y u v) =ᶠ[𝓝 x] 0)
    (h0 : F x = 0) (Γ : E →L[ℝ] E →L[ℝ] E)
    (hΓ : ∀ a b c, 2 * G x (Γ a b) c =
      fderiv ℝ G x a b c + fderiv ℝ G x b a c - fderiv ℝ G x c a b)
    (v : E) :
    let K := VectorField.lieBracket ℝ Y F
    let A := fderiv ℝ F x
    let B := fderiv ℝ Y x + Γ (Y x)
    fderiv ℝ K x v + Γ (K x) v = A (B v) - B (A v) := by
  let A := fderiv ℝ F x
  let D := fderiv ℝ Y x
  have hF' := (hF.differentiableAt (by decide)).hasFDerivAt
  have hY' := (hY.differentiableAt (by decide)).hasFDerivAt
  have hDF := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDY := (hY.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hb := ((hDF.hasFDerivAt.clm_apply hY').sub (hDY.hasFDerivAt.clm_apply hF')).fderiv
  have hFsym (a b : E) : fderiv ℝ (fderiv ℝ F) x a b = fderiv ℝ (fderiv ℝ F) x b a :=
    (hF.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq a b
  have hessian := koszul_hessian_isotropy hG hF hsym hND hK h0
    (fun a b ↦ Γ a b) hΓ (Y x) v
  change fderiv ℝ (VectorField.lieBracket ℝ Y F) x v +
    Γ (VectorField.lieBracket ℝ Y F x) v =
      A ((D + Γ (Y x)) v) - (D + Γ (Y x)) (A v)
  let K : E → E := (fun y ↦ fderiv ℝ F y (Y y)) - fun y ↦ fderiv ℝ Y y (F y)
  change fderiv ℝ K x v + Γ (K x) v = _
  have hb' : fderiv ℝ K x = _ := hb
  rw [hb']
  dsimp only [K, Pi.sub_apply]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.add_apply, h0, map_zero, add_zero,
    sub_zero, A, D, map_add]
  rw [hFsym v (Y x), hessian]
  abel

private theorem normalized_derivative_skew
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {Y : E → E} {x : E}
    (hG : DifferentiableAt ℝ G x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ u v, G y u v = G y v u)
    (hK : ∀ u v, coordinateKillingExpr G Y x u v = 0)
    (Γ : E →L[ℝ] E →L[ℝ] E)
    (hΓ : ∀ a b c, 2 * G x (Γ a b) c =
      fderiv ℝ G x a b c + fderiv ℝ G x b a c - fderiv ℝ G x c a b)
    (u v : E) :
    let B := fderiv ℝ Y x + Γ (Y x)
    G x (B u) v + G x u (B v) = 0 := by
  dsimp only
  simp only [ContinuousLinearMap.add_apply, map_add, (Eventually.self_of_nhds hsym : ∀ a b, G x a b = G x b a) u (Γ (Y x) v)]
  have h₁ := hΓ (Y x) u v
  have h₂ := hΓ (Y x) v u
  rw [derivative_bilinear_symmetric hG hsym (Y x) v u] at h₂
  exact (by
    have h := hK u v
    unfold coordinateKillingExpr at h
    linear_combination (h₁ + h₂ + 2 * h) / 2)

end

noncomputable section

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

private noncomputable local instance : NormedAddCommGroup
    (Model n →L[ℝ] Model n →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup

private noncomputable local instance : NormedSpace ℝ
    (Model n →L[ℝ] Model n →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem killing_of_coordinateKilling (g : PseudoRiemannianMetric n M p q)
    (X : SmoothVectorField n M)
    (hX : ∀ (x : M) (u v : Model n),
      coordinateKillingExpr (coordinateMetric x g) (coordinateField x X) (centerInChart x) u v = 0) :
    X ∈ killingFields g := by
  intro Y Z x
  let c := coord (n := n) x
  let z := centerInChart (n := n) x
  have hz : z ∈ c.target := mem_extChartAt_target x
  have hx : x ∈ c.source := mem_extChartAt_source x
  have hleft : c.symm z = x := c.left_inv hx
  let G := coordinateMetric x g
  let F := coordinateField x X
  let U := coordinateField x Y
  let V := coordinateField x Z
  let f : M → ℝ := fun y ↦ g.form y (Y y) (Z y)
  let k : Model n → ℝ := fun w ↦ G w (U w) (V w)
  have hEq : f =ᶠ[𝓝 x] k ∘ c := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, Model n)) x] with w hw
    have he := coordinateMetric_contract (c.map_source hw) g Y Z
    change k (c w) = f (c.symm (c w)) at he
    rw [c.left_inv hw] at he
    exact he.symm
  have hG := ((coordinateMetric_smooth x g).contDiffAt
    (extChartAt_target_mem_nhds' hz)).differentiableAt (by simp)
  have hU := (coordinateField_contDiffAt hz Y).differentiableAt (by simp)
  have hV := (coordinateField_contDiffAt hz Z).differentiableAt (by simp)
  have hk := (hG.hasFDerivAt.clm_apply hU.hasFDerivAt).clm_apply hV.hasFDerivAt
  have ha := mfderiv_comp_apply_of_eq (x := x)
    (I := 𝓘(ℝ, Model n)) (I' := 𝓘(ℝ, Model n)) (I'' := 𝓘(ℝ, ℝ))
    hk.differentiableAt.mdifferentiableAt
    (mdifferentiableAt_extChartAt (mem_chart_source (Model n) x)) (y := z) rfl (X x)
  have hD : NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)
      (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) f x (X x)) = fderiv ℝ k z (F z) := by
    change (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) f x (X x) : ℝ) = _
    change (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) (k ∘ c) x (X x) : ℝ) = _ at ha
    rw [hEq.mfderiv_eq (I := 𝓘(ℝ, Model n)) (I' := 𝓘(ℝ, ℝ))]
    refine ha.trans ?_
    have he := coordinateField_apply hz X
    change F z = mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) c (c.symm z) (X (c.symm z)) at he
    rw [hleft] at he
    rw [← he]
    exact DFunLike.congr_fun mfderiv_eq_fderiv _
  have hBy := coordinateMetric_contract hz g (VectorField.mlieBracket 𝓘(ℝ, Model n) X Y) Z
  have hBz := coordinateMetric_contract hz g Y (VectorField.mlieBracket 𝓘(ℝ, Model n) X Z)
  rw [coordinateBracket hz, hleft] at hBy hBz
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)
      (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) f x (X x)) -
      g.form x (VectorField.mlieBracket 𝓘(ℝ, Model n) X Y x) (Z x) -
      g.form x (Y x) (VectorField.mlieBracket 𝓘(ℝ, Model n) X Z x) = 0
  rw [hD, hk.fderiv, ← hBy, ← hBz]
  change _ - G z (VectorField.lieBracket ℝ F U z) (V z) -
      G z (U z) (VectorField.lieBracket ℝ F V z) = 0
  simp only [VectorField.lieBracket, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    add_apply, sub_apply, map_add, map_sub]
  have hK := hX x (U z) (V z)
  dsimp only [coordinateKillingExpr] at hK
  linear_combination hK

private def smoothBracket (X Y : SmoothVectorField n M) : SmoothVectorField n M := by
  have h : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact two_le_smooth
  letI : IsManifold 𝓘(ℝ, Model n) (minSmoothness ℝ 2) M := IsManifold.of_le h
  letI : IsManifold 𝓘(ℝ, Model n) ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, Model n) ∞ M)
  exact ⟨VectorField.mlieBracket 𝓘(ℝ, Model n) X Y,
    ContDiff.mlieBracket_vectorField (I := 𝓘(ℝ, Model n)) (m := ⊤) (n := ⊤)
      X.contMDiff Y.contMDiff (by simp [minSmoothness_of_isRCLikeNormedField])⟩

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem killing_bracket (g : PseudoRiemannianMetric n M p q) (X Y : killingFields g) :
    smoothBracket X.val Y.val ∈ killingFields g := by
  apply killing_of_coordinateKilling g
  intro x u v
  let z := centerInChart (n := n) x
  have hz : z ∈ (coord (n := n) x).target := mem_extChartAt_target x
  have H : coordinateField x (smoothBracket X.val Y.val) =ᶠ[𝓝 z]
      VectorField.lieBracket ℝ (coordinateField x X.val) (coordinateField x Y.val) := by
    filter_upwards [extChartAt_target_mem_nhds' hz] with w hw
    exact coordinateBracket hw X.val Y.val
  unfold coordinateKillingExpr
  rw [H.eq_of_nhds, H.fderiv_eq]
  apply coordinateKillingExpr_bracket
    (((coordinateMetric_smooth x g).contDiffAt (extChartAt_target_mem_nhds' hz)).of_le two_le_smooth)
    ((coordinateField_contDiffAt hz X.val).of_le two_le_smooth)
    ((coordinateField_contDiffAt hz Y.val).of_le two_le_smooth)
  · intro a b
    filter_upwards [extChartAt_target_mem_nhds' hz] with w hw
    exact coordinateKilling hw g X a b
  · intro a b
    filter_upwards [extChartAt_target_mem_nhds' hz] with w hw
    exact coordinateKilling hw g Y a b

end

noncomputable section

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

private theorem pointwise_limit_mem_killing_subspace
    (g : PseudoRiemannianMetric n M p q) (W : Submodule ℝ (killingFields g))
    {α : Type*} {l : Filter α} [l.NeBot]
    (X : α → W) (Y : ∀ y : M, TangentSpace 𝓘(ℝ, Model n) y)
    (hXY : ∀ y, Tendsto (fun t ↦ (X t).val.val y) l (𝓝 (Y y))) :
    ∃ Z : W, ∀ y, Z.val.val y = Y y := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  letI : Module.Finite ℝ (killingFields g) := killingFields_finite g x
  letI : ∀ y : M, T2Space (TangentSpace 𝓘(ℝ, Model n) y) := fun _ ↦
    inferInstanceAs (T2Space (Model n))
  letI : ∀ y : M, ContinuousAdd (TangentSpace 𝓘(ℝ, Model n) y) := fun _ ↦
    inferInstanceAs (ContinuousAdd (Model n))
  letI : ∀ y : M, ContinuousSMul ℝ (TangentSpace 𝓘(ℝ, Model n) y) := fun _ ↦
    inferInstanceAs (ContinuousSMul ℝ (Model n))
  let inc : W →ₗ[ℝ] (∀ y : M, TangentSpace 𝓘(ℝ, Model n) y) :=
    { toFun := fun Z y ↦ Z.val.val y
      map_add' := by
        intro Z₁ Z₂
        ext y
        rfl
      map_smul' := by
        intro c Z
        ext y
        rfl }
  have hlim : Tendsto (fun t ↦ inc (X t)) l (𝓝 Y) :=
    tendsto_pi_nhds.mpr hXY
  have hmem := (LinearMap.range inc).closed_of_finiteDimensional.mem_of_tendsto hlim
    (Eventually.of_forall fun t ↦ LinearMap.mem_range_self inc (X t))
  obtain ⟨Z, hZ⟩ := hmem
  exact ⟨Z, congrFun hZ⟩

end


open Metric Asymptotics
open scoped NNReal
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem taylor_bound_of_lipschitz_fderiv {F : E → E} {U : Set E}
    (hU : Convex ℝ U) (hF : ∀ z ∈ U, DifferentiableAt ℝ F z)
    {L : ℝ≥0} (hL : LipschitzOnWith L (fderiv ℝ F) U)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖F y - F x - fderiv ℝ F x (y - x)‖ ≤ (L : ℝ) * ‖y - x‖ ^ 2 := by
  let S := U ∩ closedBall x ‖y - x‖
  have hxS : x ∈ S := ⟨hx, mem_closedBall_self (norm_nonneg _)⟩
  have hyS : y ∈ S := ⟨hy, by rw [mem_closedBall, dist_eq_norm]⟩
  let G : E → E := fun z ↦ F z - fderiv ℝ F x z
  have hG (z : E) (hz : z ∈ S) : HasFDerivAt G (fderiv ℝ F z - fderiv ℝ F x) z :=
    (hF z hz.1).hasFDerivAt.sub (fderiv ℝ F x).hasFDerivAt
  have h := (hU.inter (convex_closedBall x _)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := G) (C := (L : ℝ) * ‖y - x‖)
    (fun z hz ↦ (hG z hz).hasFDerivWithinAt) (fun z hz ↦
      (hL.norm_sub_le hz.1 hx).trans (mul_le_mul_of_nonneg_left
        (mem_closedBall_iff_norm.mp hz.2) L.coe_nonneg)) hxS hyS
  have he : G y - G x = F y - F x - fderiv ℝ F x (y - x) := by
    dsimp [G]
    rw [map_sub]
    abel
  rw [he] at h
  convert h using 1 <;> ring

private theorem variation_on_interval {F : E → E} {U : Set E} {K L : ℝ≥0}
    (hKpos : 0 < K) (hU : Convex ℝ U) (hF : ∀ z ∈ U, DifferentiableAt ℝ F z)
    (hK : LipschitzOnWith K F U) (hL : LipschitzOnWith L (fderiv ℝ F) U)
    {b : ℝ} (hb : 0 ≤ b) {β : ℝ → ℝ → E} {w : ℝ → E}
    (hβ : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 b,
      β s t ∈ U ∧ HasDerivAt (β s) (F (β s t)) t)
    (hw : ∀ t ∈ Icc 0 b, HasDerivAt w (fderiv ℝ F (β 0 t) (w t)) t)
    (hpert : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 b, β 0 t + s • w t ∈ U)
    (hinit : HasDerivAt (fun s ↦ β s 0) (w 0) 0) :
    HasDerivAt (fun s ↦ β s b) (w b) 0 := by
  let e : ℝ → ℝ → E := fun s t ↦ β s t - (β 0 t + s • w t)
  have h0 := mem_of_mem_nhds hβ
  have hcont : ContinuousOn w (Icc 0 b) := fun t ht ↦ (hw t ht).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let C : ℝ := (L : ℝ) * B ^ 2
  have hbound : ∀ᶠ s in 𝓝 (0 : ℝ), ‖e s b‖ ≤ gronwallBound ‖e s 0‖ K (C * s^2) b := by
    filter_upwards [hβ, hpert] with s hs hs'
    let a : ℝ → E := fun t ↦ β 0 t + s • w t
    let a' : ℝ → E := fun t ↦ F (β 0 t) + s • fderiv ℝ F (β 0 t) (w t)
    have ha (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt a (a' t) t :=
      ((h0 t ht).2.add ((hw t ht).const_smul s))
    have hres (t : ℝ) (ht : t ∈ Icc 0 b) : dist (a' t) (F (a t)) ≤ C * s^2 := by
      have h := taylor_bound_of_lipschitz_fderiv hU hF hL (h0 t ht).1 (hs' t ht)
      rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
      have he : a' t - F (a t) =
          -(F (a t) - F (β 0 t) - s • fderiv ℝ F (β 0 t) (w t)) := by
        dsimp [a']
        abel
      rw [dist_eq_norm, he, norm_neg]
      refine h.trans ?_
      have hnB := (norm_nonneg (w t)).trans (hB t ht)
      calc (L : ℝ) * (s ^ 2 * ‖w t‖ ^ 2) ≤ (L : ℝ) * (s ^ 2 * B ^ 2) := by gcongr; exact hB t ht
        _ = C * s ^ 2 := by dsimp [C]; ring
    have H := dist_le_of_approx_trajectories_ODE_of_mem
      (v := fun _ ↦ F) (s := fun _ ↦ U) (f := β s) (g := a)
      (f' := fun t ↦ F (β s t)) (g' := a') (K := K) (a := 0) (b := b)
      (εf := 0) (εg := C * s ^ 2) (δ := ‖e s 0‖)
      (fun _ _ ↦ hK)
      (fun t ht ↦ (hs t ht).2.continuousAt.continuousWithinAt)
      (fun t ht ↦ (hs t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt) (fun _ _ ↦ by simp)
      (fun t ht ↦ (hs t (Ico_subset_Icc_self ht)).1)
      (fun t ht ↦ (ha t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (ha t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht ↦ hres t (Ico_subset_Icc_self ht))
      (fun t ht ↦ hs' t (Ico_subset_Icc_self ht)) (by rw [dist_eq_norm]) b (right_mem_Icc.mpr hb)
    simpa only [e, a, dist_eq_norm, zero_add, sub_zero] using H
  have hInitO : (e · 0) =o[𝓝 0] (fun s ↦ s) := by
    simpa only [e, sub_zero, sub_sub] using hinit.isLittleO
  have hsq : (fun s : ℝ ↦ s ^ 2) =o[𝓝 0] (fun s ↦ s) := by
    simpa using (isLittleO_pow_pow (𝕜 := ℝ) (m := 1) (n := 2) (by decide))
  have hmodel : (fun s ↦ gronwallBound ‖e s 0‖ K (C * s ^ 2) b) =o[𝓝 0] (fun s ↦ s) := by
    simp_rw [gronwallBound_of_K_ne_0 (ne_of_gt (show (0 : ℝ) < K from hKpos))]
    have hA := hInitO.norm_left.const_mul_left (Real.exp (K * b))
    have hB := hsq.const_mul_left (C / (K : ℝ) * (Real.exp (K * b) - 1))
    apply (hA.add hB).congr_left
    intro s
    ring
  apply hasDerivAt_iff_isLittleO.mpr
  have hfinal : (e · b) =o[𝓝 0] (fun s ↦ s) := by
    apply IsBigO.trans_isLittleO _ hmodel
    apply IsBigO.of_bound 1
    filter_upwards [hbound] with s hs
    rw [one_mul]
    exact hs.trans (le_abs_self _)
  simpa only [e, sub_zero, sub_sub] using hfinal

private theorem variation_on_uIcc {F : E → E} {U : Set E} {K L : ℝ≥0}
    (hKpos : 0 < K) (hU : Convex ℝ U) (hF : ∀ z ∈ U, DifferentiableAt ℝ F z)
    (hK : LipschitzOnWith K F U) (hL : LipschitzOnWith L (fderiv ℝ F) U)
    {b : ℝ} {β : ℝ → ℝ → E} {w : ℝ → E}
    (hβ : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ uIcc 0 b,
      β s t ∈ U ∧ HasDerivAt (β s) (F (β s t)) t)
    (hw : ∀ t ∈ uIcc 0 b, HasDerivAt w (fderiv ℝ F (β 0 t) (w t)) t)
    (hpert : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ uIcc 0 b, β 0 t + s • w t ∈ U)
    (hinit : HasDerivAt (fun s ↦ β s 0) (w 0) 0) :
    HasDerivAt (fun s ↦ β s b) (w b) 0 := by
  by_cases hb : 0 ≤ b
  · rw [uIcc_of_le hb] at hβ hw hpert
    exact variation_on_interval hKpos hU hF hK hL hb hβ hw hpert hinit
  have hbn : b ≤ 0 := le_of_not_ge hb
  rw [uIcc_comm, uIcc_of_le hbn] at hβ hw hpert
  let β' : ℝ → ℝ → E := fun s t ↦ β s (-t)
  let w' : ℝ → E := fun t ↦ w (-t)
  have hI {t : ℝ} (ht : t ∈ Icc 0 (-b)) : -t ∈ Icc b 0 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hβ' : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 (-b),
      β' s t ∈ U ∧ HasDerivAt (β' s) ((-F) (β' s t)) t := by
    filter_upwards [hβ] with s hs
    intro t ht
    refine ⟨(hs _ (hI ht)).1, ?_⟩
    simpa [β', Pi.neg_apply, Function.comp_def] using
      ((hs _ (hI ht)).2.scomp t (show HasDerivAt (fun u : ℝ ↦ -u) (-1) t from (hasDerivAt_id t).neg))
  have hw' : ∀ t ∈ Icc 0 (-b), HasDerivAt w' (fderiv ℝ (-F) (β' 0 t) (w' t)) t := by
    intro t ht
    rw [fderiv_neg]
    simpa [β', w', Function.comp_def] using ((hw _ (hI ht)).scomp t (show HasDerivAt (fun u : ℝ ↦ -u) (-1) t from (hasDerivAt_id t).neg))
  have hpert' : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 (-b), β' 0 t + s • w' t ∈ U := by
    filter_upwards [hpert] with s hs using fun t ht ↦ hs _ (hI ht)
  have hL' : LipschitzOnWith L (fderiv ℝ (-F)) U := by
    have he : fderiv ℝ (-F) = -(fderiv ℝ F) := by
      funext z
      exact fderiv_neg
    rw [he]
    exact hL.neg
  have H := variation_on_interval hKpos hU (fun z hz ↦ (hF z hz).neg) hK.neg hL'
    (neg_nonneg.mpr hbn) hβ' hw' hpert' (by simpa [β', w'] using hinit)
  simpa [β', w'] using H

private theorem variation_in_ball {F : E → E} {x : E} {r : ℝ} (hr : 0 < r)
    {K L : ℝ≥0} (hKpos : 0 < K)
    (hF : ∀ z ∈ ball x r, DifferentiableAt ℝ F z)
    (hK : LipschitzOnWith K F (ball x r))
    (hL : LipschitzOnWith L (fderiv ℝ F) (ball x r))
    {b : ℝ} {β : ℝ → ℝ → E} {w : ℝ → E}
    (hβ : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ uIcc 0 b,
      β s t ∈ ball x (r/2) ∧ HasDerivAt (β s) (F (β s t)) t)
    (hw : ∀ t ∈ uIcc 0 b, HasDerivAt w (fderiv ℝ F (β 0 t) (w t)) t)
    (hinit : HasDerivAt (fun s ↦ β s 0) (w 0) 0) :
    HasDerivAt (fun s ↦ β s b) (w b) 0 := by
  have hc : ContinuousOn w (uIcc 0 b) := fun t ht ↦ (hw t ht).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn hc
  have hB0 : 0 ≤ B := (norm_nonneg (w b)).trans (hB _ right_mem_uIcc)
  refine variation_on_uIcc hKpos (convex_ball x r) hF hK hL ?_ hw ?_ hinit
  · filter_upwards [hβ] with s hs
    exact fun t ht ↦ ⟨ball_subset_ball (by linarith) (hs t ht).1, (hs t ht).2⟩
  · have he : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < r / 2 / (B + 1) := by
      have hrad : 0 < r / 2 / (B + 1) := by positivity
      simpa [Metric.mem_ball, Real.dist_eq] using
        (show ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ ball 0 (r / 2 / (B + 1)) from ball_mem_nhds _ hrad)
    filter_upwards [he] with s hs
    intro t ht
    have hsmall : |s| * (B + 1) < r / 2 := (lt_div_iff₀ (by positivity)).mp hs
    have hnorm : ‖s • w t‖ < r / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left ((hB _ ht).trans (by linarith)) (abs_nonneg _)).trans_lt hsmall
    have hcenter := (mem_ball_iff_norm.mp (mem_of_mem_nhds hβ t ht).1)
    rw [mem_ball_iff_norm, add_sub_right_comm]
    exact (norm_add_le _ _).trans_lt (by linarith)

end

noncomputable section
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
private def IsCompleteField (X : SmoothVectorField n M) : Prop :=
  ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧
    IsMIntegralCurve (I := 𝓘(ℝ, Model n)) γ (fun y ↦ X y)

private def completeFlow {X : SmoothVectorField n M} (hX : IsCompleteField X) (t : ℝ) (x : M) : M :=
  (hX x).choose t

private theorem completeFlow_zero {X : SmoothVectorField n M} (hX : IsCompleteField X) (x : M) :
    completeFlow hX 0 x = x :=
  (hX x).choose_spec.1

private theorem completeFlow_integral {X : SmoothVectorField n M} (hX : IsCompleteField X) (x : M) :
    IsMIntegralCurve (I := 𝓘(ℝ, Model n)) (fun t ↦ completeFlow hX t x) (fun y ↦ X y) :=
  (hX x).choose_spec.2

private theorem smoothVectorField_contMDiff_one (X : SmoothVectorField n M) :
    ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, Model n).tangent 1
      (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, Model n) M)) :=
  X.contMDiff.of_le (by simp)

private theorem completeFlow_add {X : SmoothVectorField n M} (hX : IsCompleteField X)
    (s t : ℝ) (x : M) :
    completeFlow hX (s + t) x = completeFlow hX s (completeFlow hX t x) := by
  have h := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    (smoothVectorField_contMDiff_one X) ((completeFlow_integral hX x).comp_add t)
    (completeFlow_integral hX (completeFlow hX t x))
    (by simp [completeFlow_zero])
  exact congrFun h s

private theorem chart_deriv_of_curve {x : M} {γ : ℝ → M} {t : ℝ}
    {v : ∀ y : M, TangentSpace 𝓘(ℝ, Model n) y}
    (hs : γ t ∈ (coord (n := n) x).source)
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t)))) :
    HasDerivAt ((coord (n := n) x) ∘ γ) (coordinateField x v (coord (n := n) x (γ t))) t := by
  let c := coord (n := n) x
  have hchart : γ t ∈ (chartAt (Model n) x).source := by simpa only [extChartAt_source] using hs
  have h := (hasMFDerivAt_extChartAt (I := 𝓘(ℝ, Model n)) hchart).mdifferentiableAt.hasMFDerivAt.comp t hγ
  apply hasDerivAt_iff_hasFDerivAt.mpr
  apply hasMFDerivAt_iff_hasFDerivAt.mp
  apply h.congr_mfderiv
  have he := coordinateField_apply (c.map_source hs) v
  rw [c.left_inv hs] at he
  apply ContinuousLinearMap.ext_ring
  change (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) c (γ t) : Model n →L[ℝ] Model n)
      ((1 : ℝ) • (v (γ t) : Model n)) = (1 : ℝ) • coordinateField x v (c (γ t))
  rw [one_smul, one_smul]
  exact he.symm

private theorem lift_chart_deriv {x : M} {f : ℝ → Model n} {t : ℝ}
    {v : ∀ y : M, TangentSpace 𝓘(ℝ, Model n) y}
    (hs : f t ∈ (coord (n := n) x).target)
    (hf : HasDerivAt f (coordinateField x v (f t)) t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) ((coord (n := n) x).symm ∘ f) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v ((coord (n := n) x).symm (f t)))) := by
  let c := coord (n := n) x
  have hc := ((contMDiffOn_extChartAt_symm (n := ∞) (I := 𝓘(ℝ, Model n)) x) (f t) hs).contMDiffAt
    (extChartAt_target_mem_nhds' hs)
  have h := (hc.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    (hasMFDerivAt_iff_hasFDerivAt.mpr hf.hasFDerivAt)
  apply h.congr_mfderiv
  have hinv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hs
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hinv
  have he := coordinateField_apply hs v
  apply ContinuousLinearMap.ext_ring
  have H := DFunLike.congr_fun hinv (v (c.symm (f t)))
  change (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) c.symm (f t) : Model n →L[ℝ] Model n)
      ((1 : ℝ) • coordinateField x v (f t)) = (1 : ℝ) • (v (c.symm (f t)) : Model n)
  rw [one_smul, one_smul, he]
  exact H

private theorem curve_deriv_of_chart {x : M} {γ : ℝ → M} {t : ℝ}
    {v : ∀ y : M, TangentSpace 𝓘(ℝ, Model n) y}
    (hsrc : ∀ᶠ a in 𝓝 t, γ a ∈ (coord (n := n) x).source)
    (hγ : HasDerivAt ((coord (n := n) x) ∘ γ)
      (coordinateField x v (coord (n := n) x (γ t))) t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t))) := by
  let c := coord (n := n) x
  have hs := mem_of_mem_nhds hsrc
  have h := lift_chart_deriv (c.map_source hs) hγ
  have heq : γ =ᶠ[𝓝 t] c.symm ∘ (c ∘ γ) := by
    filter_upwards [hsrc] with s hs'
    exact (c.left_inv hs').symm
  apply (h.congr_of_eventuallyEq heq).congr_mfderiv
  apply congrArg (fun y : M ↦ ((1 : ℝ →L[ℝ] ℝ).smulRight (v y) : ℝ →L[ℝ] Model n))
  exact c.left_inv hs

set_option maxHeartbeats 1200000 in
private theorem local_ode_inside {F : Model n → Model n} {z : Model n} {B : Set (Model n)}
    (hf : ContDiffAt ℝ 1 F z) (hB : B ∈ 𝓝 z) :
    ∃ Q : Set (Model n), IsOpen Q ∧ z ∈ Q ∧ ∃ d > (0 : ℝ), ∃ a : Model n → ℝ → Model n,
      ∀ y ∈ Q, a y 0 = y ∧ ∀ t ∈ Ioo (-d) d,
        a y t ∈ B ∧ HasDerivAt (a y) (F (a y t)) t := by
  obtain ⟨ε, hε, a, r, L, K, hr, hp⟩ := IsPicardLindelof.of_contDiffAt_one hf
  obtain ⟨α, hα, hcont⟩ := (hp 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hr' : 0 < (r : ℝ) := hr
  let S := closedBall z (r : ℝ) ×ˢ Icc (0 - ε) (0 + ε)
  have hbase : (z, (0 : ℝ)) ∈ S :=
    ⟨mem_closedBall_self hr'.le, by constructor <;> linarith⟩
  have hprod : S ∈ 𝓝 (z, (0 : ℝ)) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (closedBall_mem_nhds _ hr') (Icc_mem_nhds (by linarith) (by linarith))
  have hcont' : Tendsto α (𝓝 (z, (0 : ℝ))) (𝓝 (α (z, 0))) :=
    (hcont _ hbase).continuousAt hprod
  have hα0 : α (z, 0) = z := (hα _ hbase.1).1
  rw [hα0] at hcont'
  have hpred := Filter.inter_mem hprod (hcont' hB)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpred
  obtain ⟨P, hP, T, hT, hPT⟩ := hpred
  obtain ⟨Q, hQP, hQo, hQz⟩ := _root_.mem_nhds_iff.mp hP
  obtain ⟨δ, hδ, hδT⟩ := Metric.mem_nhds_iff.mp hT
  let d := min δ ε
  have hd : 0 < d := lt_min hδ hε
  refine ⟨Q, hQo, hQz, d, hd, fun y t ↦ α (y, t), ?_⟩
  intro y hy
  have hy' : y ∈ closedBall z (r : ℝ) :=
    (hPT (show (y, (0 : ℝ)) ∈ P ×ˢ T from ⟨hQP hy, mem_of_mem_nhds hT⟩)).1.1
  refine ⟨(hα y hy').1, ?_⟩
  intro t ht
  have hδd : d ≤ δ := min_le_left .. 
  have hεd : d ≤ ε := min_le_right ..
  have hdb : t ∈ ball (0 : ℝ) δ := by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ht' : t ∈ Ioo (0 - ε) (0 + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨(hPT (show (y, t) ∈ P ×ˢ T from ⟨hQP hy, hδT hdb⟩)).2,
    ((hα y hy').2 t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem completeFlow_stays_in_chart {X : SmoothVectorField n M} (hX : IsCompleteField X)
    (x : M) {B : Set (Model n)} (hB : B ∈ 𝓝 (coord (n := n) x x))
    (hBT : B ⊆ (coord (n := n) x).target) :
    ∃ U ∈ 𝓝 x, IsOpen U ∧ ∃ ε > (0 : ℝ), ∀ y ∈ U, ∀ t ∈ Ioo (-ε) ε,
      completeFlow hX t y ∈ (coord (n := n) x).source ∧
      coord (n := n) x (completeFlow hX t y) ∈ B := by
  let c := coord (n := n) x
  let F := coordinateField x X
  have hx : c x ∈ c.target := mem_extChartAt_target x
  have hf : ContDiffAt ℝ 1 F (c x) := (coordinateField_contDiffAt hx X).of_le (by simp)
  obtain ⟨Q, hQo, hQx, d, hd, a, ha⟩ := local_ode_inside hf hB
  let U := c.source ∩ c ⁻¹' Q
  have hxc : ContinuousAt c x := continuousAt_extChartAt (I := 𝓘(ℝ, Model n)) x
  have hU : U ∈ 𝓝 x := Filter.inter_mem (extChartAt_source_mem_nhds (I := 𝓘(ℝ, Model n)) x)
    (hxc.preimage_mem_nhds (hQo.mem_nhds hQx))
  have hUopen : IsOpen U := (continuousOn_extChartAt (I := 𝓘(ℝ, Model n)) x).isOpen_inter_preimage
    (isOpen_extChartAt_source (I := 𝓘(ℝ, Model n)) x) hQo
  refine ⟨U, hU, hUopen, d, hd, ?_⟩
  intro y hy t ht
  have hd0 : (0 : ℝ) ∈ Ioo (-d) d := ⟨neg_neg_of_pos hd, hd⟩
  obtain ⟨hy0, hy'⟩ := ha (c y) hy.2
  let γ : ℝ → M := c.symm ∘ a (c y)
  have hγ0 : γ 0 = y := by
    change c.symm (a (c y) 0) = y
    rw [hy0, c.left_inv hy.1]
  have hγ : IsMIntegralCurveOn (I := 𝓘(ℝ, Model n)) γ (fun z ↦ X z) (Ioo (-d) d) := by
    intro w hw
    have hs : a (c y) w ∈ c.target := hBT (hy' w hw).1
    have hd' : HasDerivAt (a (c y)) (coordinateField x X (a (c y) w)) w := (hy' w hw).2
    exact (lift_chart_deriv (x := x) (f := a (c y)) (t := w)
      (v := fun z ↦ X z) hs hd').hasMFDerivWithinAt
  have hγ' : IsMIntegralCurveOn (I := 𝓘(ℝ, Model n)) (fun s ↦ completeFlow hX s y)
      (fun z ↦ X z) (Ioo (-d) d) := (completeFlow_integral hX y).isMIntegralCurveOn _
  have h0 : γ 0 = completeFlow hX 0 y := hγ0.trans (completeFlow_zero hX y).symm
  have heq : γ t = completeFlow hX t y :=
    isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (I := 𝓘(ℝ, Model n))
      hd0 (smoothVectorField_contMDiff_one X) hγ hγ' h0 ht
  have hz := hBT (hy' t ht).1
  rw [← heq]
  refine ⟨c.map_target hz, ?_⟩
  change c (c.symm (a (c y) t)) ∈ B
  rw [c.right_inv hz]
  exact (hy' t ht).1


private theorem locally_constant_predicate {P : ℝ → Prop}
    (h : ∀ t, ∀ᶠ s in 𝓝 t, P t ↔ P s) (h0 : P 0) : ∀ t, P t := by
  let S := {t | P t}
  have hopen : IsOpen S := isOpen_iff_mem_nhds.mpr fun t ht ↦
    (h t).mono fun s hs ↦ hs.mp ht
  have hclosed : IsClosed S := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun t ht ↦
    (h t).mono fun s hs hn ↦ ht (hs.mpr hn))
  have hall : S = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩
  intro t
  change t ∈ S
  rw [hall]
  trivial

private theorem completeFlow_transports_derivative {X : SmoothVectorField n M}
    (hX : IsCompleteField X) (γ : ℝ → M) (Y : ℝ → SmoothVectorField n M)
    (hvar : ∀ (x : M) (t : ℝ), completeFlow hX t (γ 0) ∈ (coord (n := n) x).source →
      let z := fun u ↦ coord (n := n) x (completeFlow hX u (γ 0))
      HasDerivAt (fun u ↦ coordinateField x (Y u) (z u))
        (fderiv ℝ (coordinateField x X) (z t) (coordinateField x (Y t) (z t))) t)
    (hinit : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) γ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Y 0 (γ 0)))) :
    ∀ t, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) (fun s ↦ completeFlow hX t (γ s)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Y t (completeFlow hX t (γ 0)))) := by
  let α : ℝ → ℝ → M := fun s t ↦ completeFlow hX t (γ s)
  let P : ℝ → Prop := fun t ↦ HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) (fun s ↦ α s t) 0
    ((1 : ℝ →L[ℝ] ℝ).smulRight (Y t (α 0 t)))
  change ∀ t, P t
  have hP0 : P 0 := by
    have hzero : (fun s ↦ α s 0) = γ := funext fun s ↦ completeFlow_zero hX (γ s)
    have hz := congrFun hzero 0
    dsimp only [P]
    rw [hzero, hz]
    exact hinit
  apply locally_constant_predicate _ hP0
  intro t₀
  let x := α 0 t₀
  let c := coord (n := n) x
  let F := coordinateField x X
  have hx : c x ∈ c.target := mem_extChartAt_target x
  have hf : ContDiffAt ℝ ∞ F (c x) := coordinateField_contDiffAt hx X
  obtain ⟨K, A, hA, hKA⟩ := (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
  obtain ⟨L, B, hB, hLB⟩ := (hf.fderiv_right (m := 1) (show (1 : ℕ∞ω) + 1 ≤ ∞ by decide)).exists_lipschitzOnWith
  have hW : A ∩ (B ∩ c.target) ∈ 𝓝 (c x) := Filter.inter_mem hA (Filter.inter_mem hB (extChartAt_target_mem_nhds' hx))
  obtain ⟨r, hr, hW'⟩ := Metric.mem_nhds_iff.mp hW
  have hrt : ball (c x) r ⊆ c.target := fun z hz ↦ (hW' hz).2.2
  have hhalf : ball (c x) (r/2) ⊆ c.target := (ball_subset_ball (by linarith)).trans hrt
  obtain ⟨U, hU, hUopen, ε, hε, hcontrol⟩ :=
    completeFlow_stays_in_chart hX x (ball_mem_nhds _ (half_pos hr)) hhalf
  have he : ∀ᶠ t in 𝓝 t₀, α 0 t ∈ U ∧ t ∈ ball t₀ (ε/2) := by
    have hh : ContinuousAt (α 0) t₀ := (completeFlow_integral hX (γ 0)).continuous.continuousAt
    exact Filter.inter_mem (hh.preimage_mem_nhds hU) (ball_mem_nhds _ (half_pos hε))
  have hstep (t₁ t₂ : ℝ) (ht₁ : α 0 t₁ ∈ U) (ht₂ : t₂ - t₁ ∈ Ioo (-ε) ε)
      (hP₁ : P t₁) : P t₂ := by
    have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), α s t₁ ∈ U := hP₁.continuousAt.preimage_mem_nhds
      (hUopen.mem_nhds ht₁)
    let β : ℝ → ℝ → Model n := fun s u ↦ c (α s (u + t₁))
    let w : ℝ → Model n := fun u ↦ coordinateField x (Y (u + t₁)) (β 0 u)
    let d := t₂ - t₁
    have htime : uIcc 0 d ⊆ Ioo (-ε) ε := by
      intro u hu
      change min 0 d ≤ u ∧ u ≤ max 0 d at hu
      exact ⟨(lt_min (neg_neg_of_pos hε) ht₂.1).trans_le hu.1,
        hu.2.trans_lt (max_lt hε ht₂.2)⟩
    have hlocal (s : ℝ) (hs : α s t₁ ∈ U) (u : ℝ) (hu : u ∈ uIcc 0 d) :
        α s (u + t₁) ∈ c.source ∧ β s u ∈ ball (c x) (r/2) := by
      have H := hcontrol _ hs _ (htime hu)
      simpa only [α, β, completeFlow_add] using H
    have hβ : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ u ∈ uIcc 0 d,
        β s u ∈ ball (c x) (r/2) ∧ HasDerivAt (β s) (F (β s u)) u := by
      filter_upwards [hnear] with s hs
      intro u hu
      have hsrc := hlocal s hs u hu
      refine ⟨hsrc.2, ?_⟩
      have H := chart_deriv_of_curve (γ := fun u ↦ α s (u + t₁)) (v := X)
        hsrc.1 (((completeFlow_integral hX (γ s)).comp_add t₁) u)
      exact H
    have hw (u : ℝ) (hu : u ∈ uIcc 0 d) :
        HasDerivAt w (fderiv ℝ F (β 0 u) (w u)) u := by
      have hsrc := (hlocal 0 ht₁ u hu).1
      have H := (hvar x (u + t₁) hsrc).scomp u (show HasDerivAt (fun v : ℝ ↦ v + t₁) 1 u from (hasDerivAt_id u).add_const t₁)
      simpa only [Function.comp_def, one_smul] using H
    have hstart : HasDerivAt (fun s ↦ β s 0) (w 0) 0 := by
      have hsrc := (hlocal 0 ht₁ 0 left_mem_uIcc).1
      simp only [zero_add] at hsrc
      change HasDerivAt (fun s ↦ c (α s (0 + t₁)))
        (coordinateField x (Y (0 + t₁)) (c (α 0 (0 + t₁)))) 0
      rw [zero_add]
      exact chart_deriv_of_curve (γ := fun s ↦ α s t₁) (v := Y t₁) hsrc hP₁
    have hfinish := variation_in_ball hr (show (0 : ℝ≥0) < K + 1 by positivity)
      (fun z hz ↦ (coordinateField_contDiffAt (hrt hz) X).differentiableAt (by simp))
      ((hKA.mono (fun z hz ↦ (hW' hz).1)).weaken (le_self_add)) 
      (hLB.mono (fun z hz ↦ (hW' hz).2.1)) hβ hw hstart
    have hh : ∀ᶠ s in 𝓝 (0 : ℝ), α s t₂ ∈ c.source := by
      filter_upwards [hnear] with s hs
      simpa [d] using (hlocal s hs d right_mem_uIcc).1
    apply curve_deriv_of_chart hh
    change HasDerivAt (fun s ↦ c (α s t₂)) (coordinateField x (Y t₂) (c (α 0 t₂))) 0
    have hd : d + t₁ = t₂ := sub_add_cancel _ _
    simpa only [w, β, hd] using hfinish
  filter_upwards [he] with t ht
  have hxU : α 0 t₀ ∈ U := mem_of_mem_nhds hU
  have hdt : t - t₀ ∈ Ioo (-ε) ε := by
    have H := (mem_ball.mp ht.2)
    rw [Real.dist_eq, abs_lt] at H
    exact ⟨by linarith [H.1], by linarith [H.2]⟩
  have hdt' : t₀ - t ∈ Ioo (-ε) ε := ⟨by linarith [hdt.2], by linarith [hdt.1]⟩
  exact ⟨hstep t₀ t hxU hdt, hstep t t₀ ht.1 hdt'⟩

end

noncomputable section

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

private def killingBracket (g : PseudoRiemannianMetric n M p q) (X Y : killingFields g) :
    killingFields g :=
  ⟨smoothBracket X.val Y.val, killing_bracket g X Y⟩

private def killingBracketLinear (g : PseudoRiemannianMetric n M p q) :
    killingFields g →ₗ[ℝ] killingFields g →ₗ[ℝ] killingFields g :=
  LinearMap.mk₂ ℝ (killingBracket g)
    (by
      intro X Z Y
      apply Subtype.ext
      apply ContMDiffSection.ext
      intro y
      exact VectorField.mlieBracket_add_left X.val.mdifferentiableAt Z.val.mdifferentiableAt)
    (by
      intro c X Y
      apply Subtype.ext
      apply ContMDiffSection.ext
      intro y
      exact VectorField.mlieBracket_const_smul_left X.val.mdifferentiableAt)
    (by
      intro X Y Z
      apply Subtype.ext
      apply ContMDiffSection.ext
      intro y
      exact VectorField.mlieBracket_add_right Y.val.mdifferentiableAt Z.val.mdifferentiableAt)
    (by
      intro c X Y
      apply Subtype.ext
      apply ContMDiffSection.ext
      intro y
      exact VectorField.mlieBracket_const_smul_right Y.val.mdifferentiableAt)

private theorem chart_deriv_killing_variation
    (g : PseudoRiemannianMetric n M p q) (X : killingFields g)
    {k : ℕ} (B : Module.Basis (Fin k) ℝ (killingFields g))
    (a : ℝ → Model k) (Y : ℝ → killingFields g)
    (ha : ∀ t, Y t = B.equivFun.symm (a t))
    (had : ∀ t, HasDerivAt a (B.equivFun (-killingBracket g X (Y t))) t)
    (α : ℝ → M) (hα : IsMIntegralCurve (I := 𝓘(ℝ, Model n)) α (fun y ↦ X.val y))
    (x : M) (t : ℝ) (hsrc : α t ∈ (coord (n := n) x).source) :
    let z := fun u ↦ coord (n := n) x (α u)
    HasDerivAt (fun u ↦ coordinateField x (Y u).val (z u))
      (fderiv ℝ (coordinateField x X.val) (z t) (coordinateField x (Y t).val (z t))) t := by
  let c := coord (n := n) x
  let z := fun u ↦ c (α u)
  let v := coordinateField x X.val (z t)
  let a' := B.equivFun (-killingBracket g X (Y t))
  have hz : z t ∈ c.target := c.map_source hsrc
  have hzd : HasDerivAt z v t := chart_deriv_of_curve (v := X.val) hsrc (hα t)
  have hrepr {w : Model n} (hw : w ∈ c.target) (b : Model k) :
      coordinateField x (B.equivFun.symm b).val w =
        ∑ i, b i • coordinateField x (B i).val w := by
    let L := (valueInChart x w hw).comp (killingFields g).subtype
    change L (B.equivFun.symm b) = ∑ i, b i • L (B i)
    rw [B.equivFun_symm_apply, map_sum]
    simp only [map_smul]
  have hdrepr (b : Model k) :
      fderiv ℝ (coordinateField x (B.equivFun.symm b).val) (z t) v =
        ∑ i, b i • fderiv ℝ (coordinateField x (B i).val) (z t) v := by
    let L := (derivativeInChart x (z t) hz).comp (killingFields g).subtype
    change (L (B.equivFun.symm b)) v = ∑ i, b i • (L (B i)) v
    rw [B.equivFun_symm_apply, map_sum]
    simp only [map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  have hterm (i : Fin k) :
      HasDerivAt (fun u ↦ a u i • coordinateField x (B i).val (z u))
        (a' i • coordinateField x (B i).val (z t) +
          a t i • fderiv ℝ (coordinateField x (B i).val) (z t) v) t := by
    have h₁ : HasDerivAt (fun u ↦ a u i) (a' i) t :=
      (ContinuousLinearMap.proj i : Model k →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (had t)
    have h₂ : HasDerivAt (fun u ↦ coordinateField x (B i).val (z u))
        (fderiv ℝ (coordinateField x (B i).val) (z t) v) t :=
      ((coordinateField_contDiffAt hz (B i).val).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hzd
    simpa only [add_comm] using h₁.fun_smul h₂
  have H := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hterm i)
  rw [Finset.sum_add_distrib, ← hrepr hz, ← hdrepr, ← ha t] at H
  change HasDerivAt (fun u ↦ coordinateField x (Y u).val (z u))
    (fderiv ℝ (coordinateField x X.val) (z t) (coordinateField x (Y t).val (z t))) t
  have hb : coordinateField x (B.equivFun.symm a').val (z t) =
      -VectorField.lieBracket ℝ (coordinateField x X.val) (coordinateField x (Y t).val) (z t) := by
    let L := (valueInChart x (z t) hz).comp (killingFields g).subtype
    change L (B.equivFun.symm a') = _
    rw [B.equivFun.symm_apply_apply, map_neg]
    exact congrArg Neg.neg (coordinateBracket hz X.val (Y t).val)
  rw [hb] at H
  have E : -VectorField.lieBracket ℝ (coordinateField x X.val) (coordinateField x (Y t).val) (z t) +
      fderiv ℝ (coordinateField x (Y t).val) (z t) v =
        fderiv ℝ (coordinateField x X.val) (z t) (coordinateField x (Y t).val (z t)) := by
    change -(fderiv ℝ (coordinateField x (Y t).val) (z t) v -
      fderiv ℝ (coordinateField x X.val) (z t) (coordinateField x (Y t).val (z t))) +
      fderiv ℝ (coordinateField x (Y t).val) (z t) v = _
    abel
  rw [E] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [hzd.continuousAt.preimage_mem_nhds (extChartAt_target_mem_nhds' hz)] with u hu
  rw [ha u]
  exact hrepr hu (a u)

private theorem exists_adjoint_curve
    (g : PseudoRiemannianMetric n M p q) (X Y₀ : killingFields g)
    {k : ℕ} (B : Module.Basis (Fin k) ℝ (killingFields g)) :
    ∃ a : ℝ → Model k, a 0 = B.equivFun Y₀ ∧
      ∀ t, HasDerivAt a (B.equivFun (-killingBracket g X (B.equivFun.symm (a t)))) t := by
  let e := B.equivFun
  let A : Model k →L[ℝ] Model k :=
    LinearMap.toContinuousLinearMap
      (e.toLinearMap.comp ((-killingBracketLinear g X).comp e.symm.toLinearMap))
  let a : ℝ → Model k := fun t ↦ NormedSpace.exp (t • A) (e Y₀)
  refine ⟨a, ?_, ?_⟩
  · simp [a, NormedSpace.exp_zero, e]
  · intro t
    have H := (ContinuousLinearMap.apply ℝ (Model k) (e Y₀)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' A t)
    exact H

end

noncomputable section

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

private theorem completeFlow_adjoint_complete
    {X : SmoothVectorField n M} (hX : IsCompleteField X)
    (Y : ℝ → SmoothVectorField n M) (hY : IsCompleteField (Y 0))
    (hvar : ∀ (γ : ℝ → M) (x : M) (t : ℝ),
      completeFlow hX t (γ 0) ∈ (coord (n := n) x).source →
      let z := fun u ↦ coord (n := n) x (completeFlow hX u (γ 0))
      HasDerivAt (fun u ↦ coordinateField x (Y u) (z u))
        (fderiv ℝ (coordinateField x X) (z t) (coordinateField x (Y t) (z t))) t)
    (t : ℝ) : IsCompleteField (Y t) := by
  intro x
  obtain ⟨γ, hγ0, hγ⟩ := hY (completeFlow hX (-t) x)
  refine ⟨fun s ↦ completeFlow hX t (γ s), ?_, ?_⟩
  · change completeFlow hX t (γ 0) = x
    rw [hγ0, ← completeFlow_add, add_neg_cancel, completeFlow_zero]
  · intro r
    let δ := fun s : ℝ ↦ γ (s + r)
    let η := fun s ↦ completeFlow hX t (δ s)
    have hd := completeFlow_transports_derivative hX δ Y (hvar δ) ((hγ.comp_add r) 0) t
    have hr : HasDerivAt (fun s : ℝ ↦ s - r) 1 r := (hasDerivAt_id r).sub_const r
    have hm := hasMFDerivAt_iff_hasFDerivAt.mpr hr.hasFDerivAt
    have hη : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) η (r - r)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (Y t (η 0))) := by
      rw [sub_self]
      exact hd
    have H := hη.comp (f := fun s : ℝ ↦ s - r) r hm
    have heq : η ∘ (fun s : ℝ ↦ s - r) = fun s ↦ completeFlow hX t (γ s) := by
      funext s
      change completeFlow hX t (γ (s - r + r)) = completeFlow hX t (γ s)
      rw [sub_add_cancel]
    have harg : η 0 = completeFlow hX t (γ r) := by simp [η, δ]
    change HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) (fun s ↦ completeFlow hX t (γ s)) r _
    rw [← heq]
    apply H.congr_mfderiv
    change (((1 : ℝ →L[ℝ] ℝ).smulRight (Y t (η 0))).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (1 : ℝ))) = _
    have hr0 : (η ∘ (fun s : ℝ ↦ s - r)) r = η 0 := by
      simp only [Function.comp_apply, sub_self]
    rw [hr0, harg]
    apply ContinuousLinearMap.ext_ring
    change ((1 : ℝ) • (1 : ℝ)) • (Y t (completeFlow hX t (γ r)) : Model n) =
      (1 : ℝ) • (Y t (completeFlow hX t (γ r)) : Model n)
    rw [one_smul ℝ (1 : ℝ)]

private theorem killingBracket_complete_mem_span
    (g : PseudoRiemannianMetric n M p q) (X Y₀ : killingFields g)
    (hX : IsCompleteField X.val) (hY₀ : IsCompleteField Y₀.val) :
    killingBracket g X Y₀ ∈ completeSpan g := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  letI : Module.Finite ℝ (killingFields g) := killingFields_finite g x
  let B := Module.finBasis ℝ (killingFields g)
  obtain ⟨a, ha0, had⟩ := exists_adjoint_curve g X Y₀ B
  let Y := fun t ↦ B.equivFun.symm (a t)
  have hy0 : Y 0 = Y₀ := by simp [Y, ha0]
  have hY (t : ℝ) : Y t ∈ completeSpan g := by
    apply Submodule.subset_span
    apply completeFlow_adjoint_complete hX (fun t ↦ (Y t).val) (by simpa only [hy0] using hY₀) _ t
    intro γ z u hsrc
    exact chart_deriv_killing_variation g X B a Y (fun _ ↦ rfl) had
      (fun u ↦ completeFlow hX u (γ 0)) (completeFlow_integral hX _) z u hsrc
  let Q (t : ℝ) : completeSpan g :=
    ⟨t⁻¹ • (Y t - Y 0), (completeSpan g).smul_mem _ ((completeSpan g).sub_mem (hY t) (hY 0))⟩
  have H (y : M) : Tendsto (fun t ↦ (Q t).val.val y) (𝓝[≠] (0 : ℝ))
      (𝓝 ((-killingBracket g X Y₀).val y)) := by
    let L : Model (Module.finrank ℝ (killingFields g)) →ₗ[ℝ] Model n :=
      { toFun := fun u ↦ (B.equivFun.symm u).val y
        map_add' := by intros; rw [map_add]; rfl
        map_smul' := by intros; rw [map_smul]; rfl }
    let Lc : Model (Module.finrank ℝ (killingFields g)) →L[ℝ] Model n :=
      LinearMap.toContinuousLinearMap L
    have hd := (Lc.hasFDerivAt.comp_hasDerivAt 0 (had 0)).tendsto_slope_zero
    change Tendsto (fun t ↦ t⁻¹ • (Lc (a (0 + t)) - Lc (a 0))) _
      (𝓝 (Lc (B.equivFun (-killingBracket g X (Y 0))))) at hd
    have hQ (t : ℝ) : ((Q t).val.val y : Model n) = t⁻¹ • (Lc (a t) - Lc (a 0)) := by
      change (t⁻¹ • (Y t - Y 0)).val y = _
      rfl
    change Tendsto (fun t ↦ ((Q t).val.val y : Model n)) (𝓝[≠] (0 : ℝ))
      (𝓝 ((-killingBracket g X Y₀).val y : Model n))
    simp only [hQ, zero_add, hy0, show Lc (B.equivFun (-killingBracket g X Y₀)) =
      (-killingBracket g X Y₀).val y from congrArg (fun V : killingFields g ↦ V.val y)
        (B.equivFun.symm_apply_apply _)] at hd ⊢
    exact hd
  obtain ⟨Z, hZ⟩ := pointwise_limit_mem_killing_subspace g (completeSpan g) Q _ H
  have he : Z.val = -killingBracket g X Y₀ :=
    Subtype.ext (ContMDiffSection.ext hZ)
  rw [← neg_neg (killingBracket g X Y₀), ← he]
  exact (completeSpan g).neg_mem Z.prop

private theorem completeSpan_bracket_closed
    (g : PseudoRiemannianMetric n M p q) (X Y : completeSpan g) :
    ∃ Z : completeSpan g, ∀ y,
      Z.val.val y = VectorField.mlieBracket 𝓘(ℝ, Model n) X.val.val Y.val.val y := by
  have hs : ∀ U : killingFields g, IsCompleteField U.val →
      completeSpan g ≤ (completeSpan g).comap (killingBracketLinear g U) := by
    intro U hU
    apply Submodule.span_le.mpr
    intro V hV
    exact killingBracket_complete_mem_span g U V hU hV
  have hh : completeSpan g ≤ (completeSpan g).comap ((killingBracketLinear g).flip Y.val) := by
    apply Submodule.span_le.mpr
    intro U hU
    exact hs U hU Y.prop
  exact ⟨⟨killingBracket g X.val Y.val, hh X.prop⟩, fun _ ↦ rfl⟩

end

noncomputable section

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
  {g : PseudoRiemannianMetric n M p q}

private theorem killing_subspace_ext (W : Submodule ℝ (killingFields g)) (X Y : W)
    (h : ∀ y, X.val.val y = Y.val.val y) : X = Y :=
  Subtype.ext (Subtype.ext (ContMDiffSection.ext h))

set_option maxHeartbeats 800000 in
private def killing_subspace_lieRing (W : Submodule ℝ (killingFields g))
    (bracket : W → W → W)
    (hb : ∀ X Y : W, ((bracket X Y).val.val : ∀ y, TangentSpace 𝓘(ℝ, Model n) y) =
      VectorField.mlieBracket 𝓘(ℝ, Model n) X.val.val Y.val.val) : LieRing W where
  toBracket := ⟨bracket⟩
  add_lie X Y Z := by
    apply killing_subspace_ext W
    intro y
    change (bracket (X + Y) Z).val.val y =
      (bracket X Z).val.val y + (bracket Y Z).val.val y
    rw [hb, hb, hb]
    exact VectorField.mlieBracket_add_left X.val.val.mdifferentiableAt Y.val.val.mdifferentiableAt
  lie_add X Y Z := by
    apply killing_subspace_ext W
    intro y
    change (bracket X (Y + Z)).val.val y =
      (bracket X Y).val.val y + (bracket X Z).val.val y
    rw [hb, hb, hb]
    exact VectorField.mlieBracket_add_right Y.val.val.mdifferentiableAt Z.val.val.mdifferentiableAt
  lie_self X := by
    apply killing_subspace_ext W
    intro y
    change (bracket X X).val.val y = 0
    rw [hb, VectorField.mlieBracket_self]
    rfl
  leibniz_lie X Y Z := by
    apply killing_subspace_ext W
    intro y
    change (bracket X (bracket Y Z)).val.val y =
      (bracket (bracket X Y) Z).val.val y + (bracket Y (bracket X Z)).val.val y
    simp only [hb]
    have h₃ : minSmoothness ℝ 3 ≤ (∞ : ℕ∞ω) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      decide
    letI : IsManifold 𝓘(ℝ, Model n) (minSmoothness ℝ 3) M := IsManifold.of_le h₃
    have h₂ : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact two_le_smooth
    exact VectorField.leibniz_identity_mlieBracket_apply
      (X.val.val.contMDiff.contMDiffAt.of_le h₂)
      (Y.val.val.contMDiff.contMDiffAt.of_le h₂)
      (Z.val.val.contMDiff.contMDiffAt.of_le h₂)

private def killing_subspace_lieAlgebra (W : Submodule ℝ (killingFields g))
    (bracket : W → W → W)
    (hb : ∀ X Y : W, ((bracket X Y).val.val : ∀ y, TangentSpace 𝓘(ℝ, Model n) y) =
      VectorField.mlieBracket 𝓘(ℝ, Model n) X.val.val Y.val.val) :
    @LieAlgebra ℝ W _ (killing_subspace_lieRing W bracket hb) := by
  letI := killing_subspace_lieRing W bracket hb
  refine { (inferInstance : Module ℝ W) with lie_smul := ?_ }
  intro c X Y
  apply killing_subspace_ext W
  intro y
  change (bracket X (c • Y)).val.val y = c • (bracket X Y).val.val y
  rw [hb, hb]
  exact VectorField.mlieBracket_const_smul_right Y.val.val.mdifferentiableAt

end

noncomputable section

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

private local instance : NormedAddCommGroup (Model n →L[ℝ] Model n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Model n →L[ℝ] Model n →L[ℝ] ℝ) := inferInstance
private local instance : NormedAddCommGroup
    (Model n →L[ℝ] Model n →L[ℝ] Model n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ
    (Model n →L[ℝ] Model n →L[ℝ] Model n →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 150000 in
private theorem normalized_center_jet
    (g : PseudoRiemannianMetric n M p q) (x : M) :
    ∃ D : killingFields g →ₗ[ℝ] (Model n →L[ℝ] Model n),
      (∀ X, centerValue g x X = 0 → D X = centerDerivative g x X) ∧
      (∀ X u v, coordinateMetric x g (centerInChart x) (D X u) v +
        coordinateMetric x g (centerInChart x) u (D X v) = 0) ∧
      (∀ X Y Z : killingFields g,
        (∀ y, Z.val y = VectorField.mlieBracket 𝓘(ℝ, Model n) Y.val X.val y) →
        centerValue g x Z = D X (centerValue g x Y) - D Y (centerValue g x X) ∧
        (centerValue g x X = 0 → D Z = (D X).comp (D Y) - (D Y).comp (D X))) := by
  let z := centerInChart (n := n) x
  have hz : z ∈ (coord (n := n) x).target := mem_extChartAt_target x
  have htz := extChartAt_target_mem_nhds' hz
  let G := coordinateMetric x g
  let G' := fderiv ℝ G z
  have hG : ContDiffAt ℝ 2 G z :=
    (((coordinateMetric_smooth x g).contDiffAt htz).of_le two_le_smooth)
  have hdG := hG.differentiableAt (by decide)
  have hsym : ∀ᶠ y in 𝓝 z, ∀ u v, G y u v = G y v u := by
    filter_upwards [htz] with y hy
    exact coordinateMetric_symmetric hy g
  obtain ⟨E, hE⟩ := coordinateMetric_invertible hz g
  have hEq (u : Model n) : G z u = E u :=
    congrArg (fun L : Model n →L[ℝ] Model n →L[ℝ] ℝ ↦ L u) hE.symm
  let swap := (ContinuousLinearMap.flipₗᵢ ℝ (Model n) (Model n) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let rhs := G' + G'.flip - swap.comp G'.flip
  have hrhs (u v w : Model n) :
      rhs u v w = G' u v w + G' v u w - G' w u v := rfl
  let Γ₀ : Model n →ₗ[ℝ] Model n →ₗ[ℝ] Model n := LinearMap.mk₂ ℝ
    (fun u v ↦ (1 / 2 : ℝ) • E.symm (rhs u v))
    (by intros; simp [ContinuousLinearMap.add_apply, smul_add])
    (by
      intro c u v
      rw [map_smul, ContinuousLinearMap.smul_apply, map_smul]
      exact smul_comm (1 / 2 : ℝ) c _)
    (by intros; simp [smul_add])
    (by
      intro c u v
      rw [map_smul, map_smul]
      exact smul_comm (1 / 2 : ℝ) c _)
  let Γ : Model n →L[ℝ] Model n →L[ℝ] Model n :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp Γ₀)
  have hΓ (u v w : Model n) :
      2 * G z (Γ u v) w = fderiv ℝ G z u v w + fderiv ℝ G z v u w -
        fderiv ℝ G z w u v := by
    change 2 * G z ((1 / 2 : ℝ) • E.symm (rhs u v)) w = _
    rw [hEq, map_smul, E.apply_symm_apply]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hrhs, G']
    ring
  have hND : Function.Injective (G z) := by
    intro u v h
    apply E.injective
    rw [← hEq, ← hEq, h]
  have hΓsym (u v : Model n) : Γ u v = Γ v u := by
    apply hND
    ext w
    have hu := hΓ u v w
    have hv := hΓ v u w
    rw [derivative_bilinear_symmetric hdG hsym w v u] at hv
    linarith only [hu, hv]
  let D := centerDerivative g x + Γ.toLinearMap.comp (centerValue g x)
  have hval (X : killingFields g) : centerValue g x X = coordinateField x X.val z := rfl
  have hD (X : killingFields g) :
      D X = fderiv ℝ (coordinateField x X.val) z + Γ (coordinateField x X.val z) := rfl
  have hK (X : killingFields g) (u v : Model n) :
      (fun y ↦ coordinateKillingExpr G (coordinateField x X.val) y u v) =ᶠ[𝓝 z] 0 := by
    filter_upwards [htz] with y hy
    exact coordinateKilling hy g X u v
  refine ⟨D, ?_, ?_, ?_⟩
  · intro X hX
    change centerDerivative g x X + Γ (centerValue g x X) = _
    rw [hX, map_zero, add_zero]
  · intro X u v
    rw [hD]
    exact normalized_derivative_skew hdG hsym (fun a b ↦ (hK X a b).eq_of_nhds) Γ hΓ u v
  · intro X Y Z hZ
    have H : coordinateField x Z.val =ᶠ[𝓝 z]
        VectorField.lieBracket ℝ (coordinateField x Y.val) (coordinateField x X.val) := by
      have he : (Z.val : ∀ y, TangentSpace 𝓘(ℝ, Model n) y) =
          VectorField.mlieBracket 𝓘(ℝ, Model n) Y.val X.val := funext hZ
      filter_upwards [htz] with y hy
      rw [he, coordinateBracket hy]
    constructor
    · change coordinateField x Z.val z = _
      rw [H.eq_of_nhds, hD, hD]
      change (fderiv ℝ (coordinateField x X.val) z) (coordinateField x Y.val z) -
        (fderiv ℝ (coordinateField x Y.val) z) (coordinateField x X.val z) = _
      simp only [hval, ContinuousLinearMap.add_apply]
      rw [hΓsym (coordinateField x Y.val z) (coordinateField x X.val z)]
      abel
    · intro hX
      apply ContinuousLinearMap.ext
      intro v
      simp only [hD, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply]
      rw [H.fderiv_eq, H.eq_of_nhds]
      change coordinateField x X.val z = 0 at hX
      simp only [hX, map_zero, add_zero]
      simpa only [ContinuousLinearMap.add_apply] using normalized_bracket_isotropy hG
        ((coordinateField_contDiffAt hz X.val).of_le two_le_smooth)
        ((coordinateField_contDiffAt hz Y.val).of_le two_le_smooth)
        hsym hND (hK X) hX Γ hΓ v

end

private theorem jetMatrix_skew_from_form {n : ℕ}
    (s : Fin n → ℝ) (e : Model n ≃ₗ[ℝ] Model n) (A : Model n →L[ℝ] Model n)
    (hA : ∀ u v, (∑ i, s i * e (A u) i * e v i) +
      (∑ i, s i * e u i * e (A v) i) = 0) :
    jetMatrix e A ∈ Skew s := by
  rw [mem_skew]
  intro i j
  let u : Model n := e.symm (Pi.single i 1)
  let v : Model n := e.symm (Pi.single j 1)
  have h := hA u v
  simp only [u, v, LinearEquiv.apply_symm_apply] at h
  rw [Finset.sum_eq_single j, Finset.sum_eq_single i] at h
  · simp only [Pi.single_eq_same, mul_one, one_mul] at h
    have hi := congrFun (jetMatrix_mulVec e A (Pi.single i 1)) j
    have hj := congrFun (jetMatrix_mulVec e A (Pi.single j 1)) i
    simp only [Matrix.mulVec_single_one, Matrix.col_apply] at hi hj
    change jetMatrix e A j i = e (A u) j at hi
    change jetMatrix e A i j = e (A v) i at hj
    change s j * e (A u) j + s i * e (A v) i = 0 at h
    rw [hi, hj]
    linear_combination h
  all_goals
    first | (intro k _ hk; simp [Pi.single_eq_of_ne hk]) | simp

noncomputable section

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 140000 in
private theorem near_maximal_center_curvature
    (g : PseudoRiemannianMetric n M p q) (x : M) (hn : 3 ≤ n)
    (W : Submodule ℝ (killingFields g))
    (closed : ∀ X Y : W, ∃ Z : W, ∀ y,
      Z.val.val y = VectorField.mlieBracket 𝓘(ℝ, Model n) X.val.val Y.val.val y)
    (hd : Module.finrank ℝ W = n * (n + 1) / 2 - 1) :
    ∃ (s : Fin n → ℝ) (e : Model n ≃ₗ[ℝ] Model n)
      (D : W →ₗ[ℝ] Skew s) (κ : ℝ),
      (∀ i, s i = if i.val < p then -1 else 1) ∧
      (∀ i, s i * s i = 1) ∧
      (∀ u v, coordinateMetric x g (centerInChart x) u v = ∑ i, s i * e u i * e v i) ∧
      Function.Injective (D.prod (e.toLinearMap.comp ((centerValue g x).comp W.subtype))) ∧
      ∀ X Y : W, ∃ Z : W,
        (∀ y, Z.val.val y = VectorField.mlieBracket 𝓘(ℝ, Model n) X.val.val Y.val.val y) ∧
        e (centerValue g x Z.val) =
          (D X).val *ᵥ e (centerValue g x Y.val) - (D Y).val *ᵥ e (centerValue g x X.val) ∧
        ∀ i j, (D Z).val i j = ((D X).val * (D Y).val - (D Y).val * (D X).val) i j +
          κ * s j * (e (centerValue g x Y.val) i * e (centerValue g x X.val) j -
            e (centerValue g x X.val) i * e (centerValue g x Y.val) j) := by
  obtain ⟨s, e, H, _, hs, hsign, he, hc, hsurj, hH⟩ :=
    near_maximal_center_data g x hn W closed hd
  choose br hbr using closed
  have hb (X Y : W) : ((br X Y).val.val : ∀ y, TangentSpace 𝓘(ℝ, Model n) y) =
      VectorField.mlieBracket 𝓘(ℝ, Model n) X.val.val Y.val.val := funext (hbr X Y)
  letI := killing_subspace_lieRing W br hb
  letI := killing_subspace_lieAlgebra W br hb
  obtain ⟨C, hCzero, hCsk, hCbr⟩ := normalized_center_jet g x
  let ev : W →ₗ[ℝ] Model n := e.toLinearMap.comp ((centerValue g x).comp W.subtype)
  letI : LieRing (Matrix (Fin n) (Fin n) ℝ) := LieRing.ofAssociativeRing
  let D : W →ₗ[ℝ] Skew s :=
    ((jetMatrix e).toLinearMap.comp ((-C).comp W.subtype)).codRestrict (Skew s).toSubmodule
      (by
        intro X
        apply jetMatrix_skew_from_form
        intro u v
        have h := hCsk X.val u v
        rw [he, he] at h
        change
          (∑ i, s i * e ((-C X.val) u) i * e v i) +
          (∑ i, s i * e u i * e ((-C X.val) v) i) = 0
        simp only [LinearMap.neg_apply, ContinuousLinearMap.neg_apply, map_neg, Pi.neg_apply,
          mul_neg, neg_mul, Finset.sum_neg_distrib]
        linear_combination -h)
  let act : Skew s →ₗ[ℝ] Model n →ₗ[ℝ] Model n :=
    Matrix.toLin'.toLinearMap.comp skewIncl
  have ha (A : Skew s) (v : Model n) : act A v = A.val *ᵥ v := rfl
  have hD (X : W) : (D X).val = jetMatrix e (-C X.val) := rfl
  have hact (A B : Skew s) (u : Model n) :
      act ⁅A, B⁆ u = act A (act B u) - act B (act A u) := by
    simp only [ha]
    change (A.val * B.val - B.val * A.val) *ᵥ u = _
    rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hcv (X Y : W) :=
    hCbr Y.val X.val (br X Y).val (hbr X Y)
  have hv (X Y : W) : ev ⁅X, Y⁆ = act (D X) (ev Y) - act (D Y) (ev X) := by
    change e (centerValue g x (br X Y).val) =
      act (D X) (e (centerValue g x Y.val)) - act (D Y) (e (centerValue g x X.val))
    rw [ha, ha, hD, hD, jetMatrix_mulVec, jetMatrix_mulVec, (hcv X Y).1, map_sub]
    simp
    abel
  have hi (X Y : W) (hX : ev X = 0) : D ⁅X, Y⁆ = ⁅D X, D Y⁆ := by
    have hx : centerValue g x X.val = 0 := e.map_eq_zero_iff.mp hX
    have hneg : ∀ y, (-(br X Y).val : killingFields g).val y =
        VectorField.mlieBracket 𝓘(ℝ, Model n) Y.val.val X.val.val y := by
      intro y
      change -(br X Y).val.val y = _
      rw [hbr X Y, VectorField.mlieBracket_swap_apply (V := Y.val.val) (W := X.val.val)]
    have h := (hCbr X.val Y.val (-(br X Y).val) hneg).2 hx
    apply Subtype.ext
    change jetMatrix e (-C (br X Y).val) =
      (jetMatrix e (-C X.val)) * (jetMatrix e (-C Y.val)) -
        (jetMatrix e (-C Y.val)) * (jetMatrix e (-C X.val))
    rw [← map_neg C, h, map_sub, jetMatrix_comp, jetMatrix_comp]
    simp [neg_mul_neg]
  obtain ⟨R, hR, hsk, hEq, hB⟩ := bracket_curvature ev (e.surjective.comp hsurj) D act hact hv hi
  have hFull (A : Skew s) (hA : A ∈ H) : ∀ u v, ⁅A, R u v⁆ =
      R (A.val *ᵥ u) v + R u (A.val *ᵥ v) := by
    obtain ⟨X, hX, hX'⟩ := (hH A).mp hA
    have heX : ev (-X) = 0 := by simp [ev, hX]
    have hdX : D (-X) = A := by
      apply Subtype.ext
      change jetMatrix e (-(C (-X.val))) = _
      rw [map_neg C, neg_neg, hCzero X.val hX, hX']
    intro u v
    apply Subtype.ext
    have h := congrArg (fun B : Skew s ↦ B.val) (hEq (-X) heX u v)
    change (D (-X)).val * (R u v).val - (R u v).val * (D (-X)).val =
      (R (act (D (-X)) u) v).val + (R u (act (D (-X)) v)).val at h
    change A.val * (R u v).val - (R u v).val * A.val =
      (R (A.val *ᵥ u) v).val + (R u (A.val *ᵥ v)).val
    rw [hdX, ha, ha] at h
    exact h
  have h₁ (a b c d : Fin n) : curvatureCoords R a b c d = -curvatureCoords R b a c d := by
    unfold curvatureCoords
    rw [hsk (Pi.single a 1) (Pi.single b 1)]
    simp [curvatureCoords]
  have h₂ (a b c d : Fin n) : curvatureCoords R a b c d = -curvatureCoords R a b d c := by
    unfold curvatureCoords
    have hh := (mem_skew _).mp (R (Pi.single a 1) (Pi.single b 1)).prop d c
    linarith only [hh]
  have hbR (a b c d : Fin n) :
      curvatureCoords R a b c d + curvatureCoords R b c a d +
        curvatureCoords R c a b d = 0 := by
    have hh := congrFun (hB (Pi.single a 1) (Pi.single b 1) (Pi.single c 1)) d
    simp only [ha, Matrix.mulVec_single_one, Matrix.col_apply, Pi.add_apply, Pi.zero_apply] at hh
    unfold curvatureCoords
    linear_combination s d * hh
  obtain ⟨κ, hκ⟩ := curvature_hyperplane_constant hn s hs H hc _ h₁ h₂ hbR
    (fun A hA ↦ curvature_tensor_invariant R A (hFull A hA))
  have hinj : Function.Injective (D.prod ev) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro X h
    have hvX : centerValue g x X.val = 0 := e.map_eq_zero_iff.mp (congrArg Prod.snd h)
    have hdX : D X = 0 := congrArg Prod.fst h
    have hjX : jetMatrix e (-C X.val) = 0 := by
      rw [← hD, hdX]
      rfl
    have hder : centerDerivative g x X.val = 0 := by
      have hcX := (jetMatrix e).injective (hjX.trans (map_zero (jetMatrix e)).symm)
      rw [hCzero _ hvX] at hcX
      exact neg_eq_zero.mp hcX
    apply Subtype.ext
    apply killingJet_injective g x
    change killingJet g x X.val = killingJet g x 0
    rw [map_zero]
    exact Prod.ext hvX hder
  refine ⟨s, e, D, κ, hsign, hs, he, hinj, fun X Y ↦ ⟨br X Y, hbr X Y, ?_, ?_⟩⟩
  · exact hv X Y
  · intro i j
    have h := congrArg (fun A : Skew s ↦ A.val i j) (hR X Y)
    change (D (br X Y)).val i j =
      ((D X).val * (D Y).val - (D Y).val * (D X).val) i j + (R (ev X) (ev Y)).val i j at h
    rw [curvature_val_eq_wedge hs R κ hκ] at h
    exact h

end

noncomputable section

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

private theorem near_maximal_spatial_algebra
    (g : PseudoRiemannianMetric n M p q) (x : M) (hn : 3 ≤ n)
    (hd : Module.finrank ℝ (completeSpan g) = n * (n + 1) / 2 - 1) :
    ∃ (s : Fin n → ℝ) (e : Model n ≃ₗ[ℝ] Model n)
      (D : completeSpan g →ₗ[ℝ] Skew s) (κ : ℝ),
      (∀ i, s i = if i.val < p then -1 else 1) ∧
      (∀ i, s i * s i = 1) ∧
      (∀ u v, coordinateMetric x g (centerInChart x) u v = ∑ i, s i * e u i * e v i) ∧
      let ev := e.toLinearMap.comp ((centerValue g x).comp (completeSpan g).subtype)
      let J := D.prod ev
      Function.Injective J ∧
      (∀ X Y : completeSpan g, ∃ Z : completeSpan g,
        (∀ y, Z.val.val y = VectorField.mlieBracket 𝓘(ℝ, Model n) X.val.val Y.val.val y) ∧
        ev Z = (D X).val *ᵥ ev Y - (D Y).val *ᵥ ev X ∧
        ∀ i j, (D Z).val i j = ((D X).val * (D Y).val - (D Y).val * (D X).val) i j +
          κ * s j * (ev Y i * ev X j - ev X i * ev Y j)) ∧
      ((4 ≤ n ∨ (p = 1 ∧ q = 2 ∧ 0 ≤ κ) ∨ (p = 2 ∧ q = 1 ∧ κ ≤ 0)) → κ = 0) ∧
      (κ = 0 → ∀ v : Model n, ∃ T : completeSpan g, D T = 0 ∧ ev T = v) := by
  obtain ⟨s, e, D, κ, hs, hsq, he, hJ, hb⟩ :=
    near_maximal_center_curvature g x hn (completeSpan g) (completeSpan_bracket_closed g) hd
  let ev := e.toLinearMap.comp ((centerValue g x).comp (completeSpan g).subtype)
  let J := D.prod ev
  let K := LinearMap.range J
  have hK : Module.finrank ℝ K = (n + 1).choose 2 - 1 := by
    rw [← (LinearEquiv.ofInjective J hJ).finrank_eq, hd, Nat.choose_two_right]
    rw [Nat.add_sub_cancel, Nat.mul_comm n (n + 1)]
  have hb' (A B : Skew s) (u v : Model n) (hA : (A, u) ∈ K) (hB : (B, v) ∈ K) :
      ∃ C : Skew s, (C, A.val *ᵥ v - B.val *ᵥ u) ∈ K ∧
        ∀ i j, C.val i j = (A.val * B.val - B.val * A.val) i j +
          κ * s j * (v i * u j - u i * v j) := by
    obtain ⟨X, hx⟩ := hA
    obtain ⟨Y, hy⟩ := hB
    change (D X, ev X) = (A, u) at hx
    change (D Y, ev Y) = (B, v) at hy
    have hxa := congrArg Prod.fst hx
    have hxu := congrArg Prod.snd hx
    have hyb := congrArg Prod.fst hy
    have hyv := congrArg Prod.snd hy
    change D X = A at hxa
    change ev X = u at hxu
    change D Y = B at hyb
    change ev Y = v at hyv
    obtain ⟨Z, _, hz, hdz⟩ := hb X Y
    change ev Z = (D X).val *ᵥ ev Y - (D Y).val *ᵥ ev X at hz
    change ∀ i j, (D Z).val i j = ((D X).val * (D Y).val - (D Y).val * (D X).val) i j +
      κ * s j * (ev Y i * ev X j - ev X i * ev Y j) at hdz
    rw [hxa, hxu, hyb, hyv] at hz hdz
    exact ⟨D Z, ⟨Z, Prod.ext rfl hz⟩, hdz⟩
  refine ⟨s, e, D, κ, hs, hsq, he, hJ, hb, ?_, ?_⟩
  · intro hlarge
    by_contra hk
    let r := Real.sqrt |κ|
    have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (abs_pos.mpr hk))
    have hr2 : r * r = |κ| := Real.mul_self_sqrt (abs_nonneg κ)
    have hnpq := (center_metric_diagonal g x).1
    by_cases hsign : 0 ≤ κ
    · have hκ : κ = 1 * (r * r) := by rw [one_mul, hr2, abs_of_nonneg hsign]
      apply nonzero_curvature_forbids_hyperplane s hsq K hK κ 1 r (by norm_num) hr hκ hb'
      rcases hlarge with h | ⟨hp, hq, _⟩ | ⟨_, _, h⟩
      · exact Or.inl h
      · have hn' : n = 3 := by omega
        subst n
        subst p
        subst q
        right
        refine ⟨(1 : Fin 3).castSucc, (2 : Fin 3).castSucc, Fin.last 3, by decide, by decide, by decide, ?_, ?_⟩
        all_goals simp only [ambientSign, Fin.lastCases_castSucc, Fin.lastCases_last, hs] <;> norm_num
      · exact (hk (le_antisymm h hsign)).elim
    · have hκ : κ = -1 * (r * r) := by rw [hr2, abs_of_neg (lt_of_not_ge hsign)]; ring
      apply nonzero_curvature_forbids_hyperplane s hsq K hK κ (-1) r (by norm_num) hr hκ hb'
      rcases hlarge with h | ⟨_, _, h⟩ | ⟨hp, hq, _⟩
      · exact Or.inl h
      · exact (hsign h).elim
      · have hn' : n = 3 := by omega
        subst n
        subst p
        subst q
        right
        refine ⟨(0 : Fin 3).castSucc, (1 : Fin 3).castSucc, Fin.last 3, by decide, by decide, by decide, ?_, ?_⟩
        all_goals simp only [ambientSign, Fin.lastCases_castSucc, Fin.lastCases_last, hs] <;> norm_num
  · intro hκ v
    have hc (A B : Skew s) (u v : Model n) (hA : (A, u) ∈ K) (hB : (B, v) ∈ K) :
        (⁅A, B⁆, A.val *ᵥ v - B.val *ᵥ u) ∈ K := by
      obtain ⟨C, hc, hh⟩ := hb' A B u v hA hB
      have he : C = ⁅A, B⁆ := by
        apply Subtype.ext
        ext i j
        change C.val i j = (A.val * B.val - B.val * A.val) i j
        simpa [hκ] using hh i j
      rwa [he] at hc
    obtain ⟨T, hT⟩ := affine_hyperplane_contains_translations hn s hsq K hc hK v
    exact ⟨T, congrArg Prod.fst hT, congrArg Prod.snd hT⟩

end

noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 130000 in
private theorem completeFlow_add_time_derivative
    {X Y : SmoothVectorField n M} (hX : IsCompleteField X)
    (γ : ℝ → M) (τ : ℝ → ℝ) {t a : ℝ}
    (hzero : τ t = 0) (hτ : HasDerivAt τ a t)
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (γ t)))) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n)
      (fun s ↦ completeFlow hX (τ s) (γ s)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((Y + a • X) (completeFlow hX (τ t) (γ t)))) := by
  let x := γ t
  let c := coord (n := n) x
  let F := coordinateField x X
  let z := c x
  let β := fun s u ↦ c (completeFlow hX u (γ s))
  let η := fun s ↦ completeFlow hX (τ s) (γ s)
  have hη : η t = x := by
    change completeFlow hX (τ t) (γ t) = γ t
    rw [hzero, completeFlow_zero]
  have hz : z ∈ c.target := mem_extChartAt_target x
  have hF : ContinuousAt F z := (coordinateField_contDiffAt hz X).continuousAt
  have hnear {B : Set (Model n)} (hB : B ∈ 𝓝 z) (hBT : B ⊆ c.target) :
      ∀ᶠ s in 𝓝 t, ∀ u ∈ uIcc 0 (τ s),
        completeFlow hX u (γ s) ∈ c.source ∧ β s u ∈ B := by
    obtain ⟨U, hU, hUopen, ε, hε, hcontrol⟩ := completeFlow_stays_in_chart hX x hB hBT
    have hε' : Ioo (-ε) ε ∈ 𝓝 (τ t) := hzero ▸ Ioo_mem_nhds (neg_neg_of_pos hε) hε
    filter_upwards [hγ.continuousAt.preimage_mem_nhds hU, hτ.continuousAt.preimage_mem_nhds hε']
      with s hs hts
    intro u hu
    have hu' : u ∈ Ioo (-ε) ε := (ordConnected_Ioo (a := -ε) (b := ε)).uIcc_subset
      ⟨neg_neg_of_pos hε, hε⟩ hts hu
    exact hcontrol _ hs _ hu'
  have hsrc : ∀ᶠ s in 𝓝 t, η s ∈ c.source :=
    (hnear (extChartAt_target_mem_nhds' hz) Subset.rfl).mono
      fun s hs ↦ (hs _ right_mem_uIcc).1
  have htime : (fun s ↦ β s (τ s) - β s 0 - τ s • F z) =o[𝓝 t] τ := by
    rw [isLittleO_iff]
    intro δ hδ
    let B := c.target ∩ F ⁻¹' closedBall (F z) δ
    have hB : B ∈ 𝓝 z := Filter.inter_mem (extChartAt_target_mem_nhds' hz)
      (hF.preimage_mem_nhds (closedBall_mem_nhds _ hδ))
    filter_upwards [hnear hB Set.inter_subset_left] with s hs
    let G := fun u ↦ β s u - u • F z
    have hD (u : ℝ) (hu : u ∈ uIcc 0 (τ s)) :
        HasDerivAt G (F (β s u) - F z) u := by
      have h := chart_deriv_of_curve (v := X) (hs u hu).1 (completeFlow_integral hX (γ s) u)
      exact h.sub (by simpa using (hasDerivAt_id u).smul_const (F z))
    have hD' (u : ℝ) (hu : u ∈ uIcc 0 (τ s)) : ‖F (β s u) - F z‖ ≤ δ :=
      mem_closedBall_iff_norm.mp (hs u hu).2.2
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hD u hu).hasDerivWithinAt) hD' (convex_uIcc (0 : ℝ) (τ s))
      left_mem_uIcc right_mem_uIcc
    have heq : G (τ s) - G 0 = β s (τ s) - β s 0 - τ s • F z := by
      simp only [G, zero_smul, sub_zero]
      abel
    simpa only [heq, sub_zero] using H
  have htime' : (fun s ↦ β s (τ s) - β s 0 - τ s • F z) =o[𝓝 t] (fun s ↦ s - t) :=
    htime.trans_isBigO (by simpa only [hzero, sub_zero] using hτ.isBigO_sub)
  have hγ' : HasDerivAt (c ∘ γ) (coordinateField x Y z) t :=
    chart_deriv_of_curve (mem_extChartAt_source x) hγ
  have H := hγ'.add (hτ.smul_const (F z))
  have H0 : ((c ∘ γ) t + τ t • F z) = c x := by simp [hzero, x]
  have hDer : HasDerivAt (fun s ↦ c (η s)) (coordinateField x Y z + a • F z) t := by
    apply hasDerivAt_iff_isLittleO.mpr
    have hO := htime'.add H.isLittleO
    change (fun s ↦ (β s (τ s) - β s 0 - τ s • F z) +
      ((c ∘ γ) s + τ s • F z - ((c ∘ γ) t + τ t • F z) -
        (s - t) • (coordinateField x Y z + a • F z))) =o[𝓝 t] (fun s ↦ s - t) at hO
    rw [H0] at hO
    refine hO.congr_left ?_
    intro s
    change β s (τ s) - β s 0 - τ s • F z +
      (c (γ s) + τ s • F z - c x - (s - t) • (coordinateField x Y z + a • F z)) =
      c (η s) - c (η t) - (s - t) • (coordinateField x Y z + a • F z)
    rw [hη, show β s 0 = c (γ s) by exact congrArg c (completeFlow_zero hX (γ s))]
    change _ = β s (τ s) - c x - _
    abel
  apply curve_deriv_of_chart hsrc
  rw [hη]
  have hL : coordinateField x (Y + a • X) z = coordinateField x Y z + a • F z := by
    let L := valueInChart x z hz
    change L (Y + a • X) = L Y + a • L X
    rw [map_add, map_smul]
  change HasDerivAt (fun s ↦ c (η s)) (coordinateField x (Y + a • X) z) t
  exact hL.symm ▸ hDer

end

noncomputable section

private theorem velocity_coordinates {k : ℕ}
    (V : Model k → Model k →L[ℝ] Model k)
    (hV : ContDiffAt ℝ 1 V 0) (hV0 : V 0 = 1) (b : Model k) :
    ∃ ε > (0 : ℝ), ∃ u : ℝ → Model k, u 0 = 0 ∧
      ∀ t ∈ Ioo (-ε) ε, ∃ v : Model k, HasDerivAt u v t ∧ V (u t) v = b := by
  let E := Model k
  let F : E → E := fun q ↦ Ring.inverse (V q) b
  have hF : ContDiffAt ℝ 1 F 0 := by
    have hI : ContDiffAt ℝ 1 (Ring.inverse : (E →L[ℝ] E) → E →L[ℝ] E) (V 0) := by
      rw [hV0]
      exact contDiffAt_ringInverse ℝ (1 : (E →L[ℝ] E)ˣ)
    exact (hI.comp 0 hV).clm_apply contDiffAt_const
  have hB : {q : E | IsUnit (V q)} ∈ 𝓝 (0 : E) := by
    change V ⁻¹' {L : E →L[ℝ] E | IsUnit L} ∈ 𝓝 0
    apply hV.continuousAt.preimage_mem_nhds
    apply Units.isOpen.mem_nhds
    rw [Set.mem_setOf_eq, hV0]
    exact isUnit_one
  obtain ⟨Q, _, hQ0, ε, hε, a, ha⟩ := local_ode_inside hF hB
  obtain ⟨h0, h⟩ := ha 0 hQ0
  refine ⟨ε, hε, a 0, h0, fun t ht ↦ ?_⟩
  obtain ⟨hu, hv⟩ := h t ht
  refine ⟨_, hv, ?_⟩
  change (V (a 0 t) * Ring.inverse (V (a 0 t))) b = b
  rw [Ring.mul_inverse_cancel _ hu]
  rfl

end

noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

set_option maxHeartbeats 1400000 in
private theorem completeFlow_time_and_initial_derivative {X : SmoothVectorField n M}
    (hX : IsCompleteField X) (γ : ℝ → M) (Y : ℝ → SmoothVectorField n M)
    (τ : ℝ → ℝ) {r a : ℝ} (hτ : HasDerivAt τ a r)
    (hinit : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) γ r
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Y 0 (γ r))))
    (hvar : ∀ (x : M) (t : ℝ), completeFlow hX t (γ r) ∈ (coord (n := n) x).source →
      let z := fun u ↦ coord (n := n) x (completeFlow hX u (γ r))
      HasDerivAt (fun u ↦ coordinateField x (Y u) (z u))
        (fderiv ℝ (coordinateField x X) (z t) (coordinateField x (Y t) (z t))) t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n)
      (fun s ↦ completeFlow hX (τ s) (γ s)) r
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((Y (τ r) + a • X) (completeFlow hX (τ r) (γ r)))) := by
  have hspan : ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) = (1 : ℝ →L[ℝ] ℝ) := by
    ext u
    simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  let δ := fun s : ℝ ↦ γ (s + r)
  have hδ0 : δ 0 = γ r := by simp [δ]
  have hδ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) δ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Y 0 (δ 0))) := by
    let b : ℝ → ℝ := fun s ↦ s + r
    have H := hasMFDerivAt_iff_hasFDerivAt.mpr
      ((hasDerivAt_id (0 : ℝ)).add_const r).hasFDerivAt
    have hinit' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) γ (b 0)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (Y 0 (γ r))) := by
      change HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) γ (0 + r)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (Y 0 (γ r)))
      rw [zero_add]
      exact hinit
    rw [hδ0]
    apply (hinit'.comp (f := b) 0 H).congr_mfderiv
    change ((1 : ℝ →L[ℝ] ℝ).smulRight (Y 0 (γ r))).comp
      (ContinuousLinearMap.toSpanSingleton ℝ 1) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (Y 0 (γ r))
    rw [hspan]
    rfl
  let η := fun s ↦ completeFlow hX (τ r) (γ s)
  let ζ := fun s ↦ completeFlow hX (τ r) (δ s)
  have hζ := completeFlow_transports_derivative hX δ Y
    (by simpa only [hδ0] using hvar) hδ (τ r)
  have hζ' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) ζ (r - r)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (τ r) (ζ 0))) := by
    rw [sub_self]
    exact hζ
  have hd := hζ'.comp (f := fun s : ℝ ↦ s - r) r
    (hasMFDerivAt_iff_hasFDerivAt.mpr ((hasDerivAt_id r).sub_const r).hasFDerivAt)
  have he : ζ ∘ (fun s : ℝ ↦ s - r) = η := by
    funext s
    change completeFlow hX (τ r) (γ (s - r + r)) = completeFlow hX (τ r) (γ s)
    rw [sub_add_cancel]
  have hη : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) η r
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (τ r) (η r))) := by
    rw [← he]
    apply hd.congr_mfderiv
    change ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (τ r) (ζ 0))).comp
      (ContinuousLinearMap.toSpanSingleton ℝ 1) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (Y (τ r) (ζ (r - r)))
    rw [sub_self, hspan]
    rfl
  have hτ0 : τ r - τ r = 0 := sub_self _
  have h := completeFlow_add_time_derivative hX η (fun s ↦ τ s - τ r) hτ0 (hτ.sub_const _) hη
  have heq : (fun s ↦ completeFlow hX (τ s - τ r) (η s)) =
      (fun s ↦ completeFlow hX (τ s) (γ s)) := by
    funext s
    change completeFlow hX (τ s - τ r) (completeFlow hX (τ r) (γ s)) = _
    rw [← completeFlow_add, sub_add_cancel]
  have hr := congrFun heq r
  rw [heq, hr] at h
  exact h

end

noncomputable section

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

private theorem completeSpan_basis (g : PseudoRiemannianMetric n M p q) :
    ∃ k : ℕ, ∃ B : Module.Basis (Fin k) ℝ (completeSpan g),
      ∀ i, IsCompleteField (B i).val.val := by
  classical
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  letI : Module.Finite ℝ (killingFields g) := killingFields_finite g x
  let S := {X : killingFields g | IsCompleteField X.val}
  obtain ⟨s, hs, hspan, hLI⟩ := exists_linearIndependent ℝ S
  letI : Fintype s := hLI.set_finite_of_isNoetherian.fintype
  have heq : Submodule.span ℝ (Set.range ((↑) : s → killingFields g)) = completeSpan g := by
    rw [Subtype.range_coe_subtype]
    change Submodule.span ℝ s = Submodule.span ℝ S
    exact hspan
  let B := (Module.Basis.span hLI).map (LinearEquiv.ofEq _ _ heq)
  refine ⟨Fintype.card s, B.reindex (Fintype.equivFin s), ?_⟩
  intro i
  rw [Module.Basis.reindex_apply, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.coe_span_apply]
  exact hs ((Fintype.equivFin s).symm i).prop

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 150000 in
private theorem completeSpan_complete (g : PseudoRiemannianMetric n M p q)
    (U : completeSpan g) : IsCompleteField U.val.val := by
  classical
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  letI : Module.Finite ℝ (killingFields g) := killingFields_finite g x
  obtain ⟨k, B, hB⟩ := completeSpan_basis g
  let G := Module.finBasis ℝ (killingFields g)
  let E := Model k
  let e := B.equivFun
  let field : E → SmoothVectorField n M := fun v ↦ (e.symm v).val.val
  let Ξ := fun i ↦ (B i).val.val
  let J := LinearMap.toContinuousLinearMap
    (G.equivFun.toLinearMap.comp ((completeSpan g).subtype.comp e.symm.toLinearMap))
  have hclosed (i : Fin k) (Z : completeSpan g) :
      killingBracket g (B i).val Z.val ∈ completeSpan g := by
    obtain ⟨V, hV⟩ := completeSpan_bracket_closed g (B i) Z
    have he : V.val = killingBracket g (B i).val Z.val :=
      Subtype.ext (ContMDiffSection.ext hV)
    exact he ▸ V.prop
  let bracket (i : Fin k) : completeSpan g →ₗ[ℝ] completeSpan g :=
    (((killingBracketLinear g) (B i).val).comp (completeSpan g).subtype).codRestrict
      (completeSpan g) (hclosed i)
  let A (i : Fin k) : E →L[ℝ] E :=
    LinearMap.toContinuousLinearMap (e.toLinearMap.comp ((-bracket i).comp e.symm.toLinearMap))
  let P (i : Fin k) (t : ℝ) : E →L[ℝ] E := NormedSpace.exp (t • A i)
  have hP0 (i : Fin k) : P i 0 = 1 := by simp [P, NormedSpace.exp_zero]
  have hP (i : Fin k) : ContDiff ℝ 1 (P i) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    have h : ContDiffAt ℝ 1 (NormedSpace.exp : (E →L[ℝ] E) → E →L[ℝ] E) (t • A i) :=
      (NormedSpace.exp_analytic (𝕂 := ℝ) (t • A i)).contDiffAt
    exact h.comp t (contDiffAt_id.smul contDiffAt_const)
  have hvar (i : Fin k) (b : E) (x y : M) (t : ℝ)
      (hsrc : completeFlow (hB i) t x ∈ (coord (n := n) y).source) :
      let z := fun u ↦ coord (n := n) y (completeFlow (hB i) u x)
      HasDerivAt (fun u ↦ coordinateField y (field (P i u b)) (z u))
        (fderiv ℝ (coordinateField y (Ξ i)) (z t)
          (coordinateField y (field (P i t b)) (z t))) t := by
    let a : ℝ → Model (Module.finrank ℝ (killingFields g)) := fun u ↦ J (P i u b)
    let Y : ℝ → killingFields g := fun u ↦ (e.symm (P i u b)).val
    have ha (u : ℝ) : Y u = G.equivFun.symm (a u) := by
      change Y u = G.equivFun.symm (G.equivFun (Y u))
      exact (G.equivFun.symm_apply_apply _).symm
    have had (u : ℝ) : HasDerivAt a (G.equivFun (-killingBracket g (B i).val (Y u))) u := by
      have h := J.hasFDerivAt.comp_hasDerivAt u
        ((ContinuousLinearMap.apply ℝ E b).hasFDerivAt.comp_hasDerivAt u
          (hasDerivAt_exp_smul_const' (A i) u))
      change HasDerivAt a (J (A i (P i u b))) u at h
      have he : J (A i (P i u b)) = G.equivFun (-killingBracket g (B i).val (Y u)) := by
        change G.equivFun (e.symm (e (-(bracket i (e.symm (P i u b)))))).val = _
        rw [e.symm_apply_apply]
        rfl
      rwa [he] at h
    exact chart_deriv_killing_variation g (B i).val G a Y ha had
      (fun u ↦ completeFlow (hB i) u x) (completeFlow_integral (hB i) x) y t hsrc
  let T (i : Fin k) : E →L[ℝ] E :=
    (ContinuousLinearMap.proj i : E →L[ℝ] ℝ).smulRight (Pi.single i 1)
  have hT (i : Fin k) (v : E) : T i v = v i • Pi.single i 1 := rfl
  let Q : List (Fin k) → E → E →L[ℝ] E :=
    fun l q ↦ l.foldr (fun i m ↦ (P i (q i)).comp m + T i) 0
  let F : List (Fin k) → E → M → M :=
    fun l q y ↦ l.foldr (fun i z ↦ completeFlow (hB i) (q i) z) y
  have hF0 (l : List (Fin k)) (y : M) : F l 0 y = y := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change completeFlow (hB i) 0 (F l 0 y) = y
      rw [completeFlow_zero, ih]
  have hQ (l : List (Fin k)) : ContDiff ℝ 1 (Q l) := by
    induction l with
    | nil => exact contDiff_const
    | cons i l ih =>
      change ContDiff ℝ 1 (fun q : E ↦ (P i (q i)).comp (Q l q) + T i)
      exact (((hP i).comp (ContinuousLinearMap.proj i).contDiff).clm_comp ih).add contDiff_const
  have hQ0 (l : List (Fin k)) (hl : l.Nodup) (v : E) (j : Fin k) :
      Q l 0 v j = if j ∈ l then v j else 0 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      obtain ⟨hil, hnodup⟩ := List.nodup_cons.mp hl
      change ((P i 0).comp (Q l 0) + T i) v j = _
      simp only [hP0, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        one_apply_eq_self, hT, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, List.mem_cons]
      change (Q l 0 v) j + v i * (Pi.single i (1 : ℝ) : E) j = _
      rw [ih hnodup, Pi.single_apply]
      by_cases hj : j = i
      · subst j
        simp [hil]
      · by_cases hjl : j ∈ l <;> simp [hj, hjl]
  have hder (l : List (Fin k)) (u : ℝ → E) (t : ℝ) (v : E) (hu : HasDerivAt u v t)
      (y : M) :
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) (fun s ↦ F l (u s) y) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (field (Q l (u t) v) (F l (u t) y))) := by
    induction l with
    | nil =>
      change HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) (fun _ : ℝ ↦ y) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (field 0 y))
      have hz : field 0 y = 0 := by
        change ((e.symm 0).val.val y) = 0
        rw [map_zero]
        rfl
      rw [hz, ContinuousLinearMap.smulRight_zero]
      exact hasMFDerivAt_const _ _
    | cons i l ih =>
      let b := Q l (u t) v
      have h0 : field (P i 0 b) = field b := by rw [hP0, one_apply_eq_self]
      have hi : HasDerivAt (fun s ↦ u s i) (v i) t :=
        (ContinuousLinearMap.proj i : E →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hu
      have H := completeFlow_time_and_initial_derivative (hB i)
        (fun s ↦ F l (u s) y) (fun r ↦ field (P i r b)) (fun s ↦ u s i) hi
        (by simpa only [h0] using ih) (fun z r hz ↦ hvar i b _ z r hz)
      apply H.congr_mfderiv
      have he : field (Q (i :: l) (u t) v) =
          field (P i (u t i) b) + v i • Ξ i := by
        change field (P i (u t i) b + T i v) = _
        rw [hT]
        have hv : e.symm (Pi.single i 1) = B i  := by
          apply e.injective
          rw [e.apply_symm_apply]
          ext j
          change (Pi.single i (1 : ℝ) : E) j = B.equivFun (B i) j
          rw [B.equivFun_self, Pi.single_apply]
          by_cases h : i = j
          · simp [h]
          · simp [h, Ne.symm h]
        simp [field, Ξ, hv]
      rw [he]
      rfl
  let l := (Finset.univ : Finset (Fin k)).toList
  have hq0 : Q l 0 = 1 := by
    ext v j
    rw [hQ0 l (Finset.nodup_toList _) v j]
    simp [l]
  obtain ⟨ε, hε, u, hu0, hu⟩ := velocity_coordinates (Q l) (hQ l).contDiffAt hq0 (e U)
  intro y
  apply exists_isMIntegralCurve_of_isMIntegralCurveOn (smoothVectorField_contMDiff_one U.val.val) hε _ y
  intro z
  refine ⟨fun s ↦ F l (u s) z, ?_, ?_⟩
  · change F l (u 0) z = z
    rw [hu0, hF0]
  · intro t ht
    obtain ⟨v, hv, he⟩ := hu t ht
    have H := hder l u t v hv z
    rw [he] at H
    have h : field (e U) = U.val.val := congrArg (fun X : completeSpan g ↦ X.val.val) (e.symm_apply_apply U)
    rw [h] at H
    exact H.hasMFDerivWithinAt

end

private theorem affine_isotropy_common_kernel {n : ℕ} (hn : 3 ≤ n)
    (s : Fin n → ℝ) (hs : ∀ i, s i * s i = 1)
    (f : Skew s →ₗ[ℝ] ℝ) (v : Model n)
    (hv : ∀ A : Skew s, f A = 0 → A.val *ᵥ v = 0) :
    v = 0 := by
  funext i
  by_contra hi
  let t := Finset.univ.erase i
  have ht : t.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp (show 1 < t.card by omega)
  have hji := (Finset.mem_erase.mp hj).1
  have hki := (Finset.mem_erase.mp hk).1
  have hs' : s i ≠ 0 := by intro h; simpa [h] using hs i
  have hni : s i * v i ≠ 0 := mul_ne_zero hs' hi
  let A := elementary s j i
  let B := elementary s k i
  have hentry (a b : Fin n) (hbi : b ≠ i) :
      ((elementary s a i).val *ᵥ v) b = if b = a then s i * v i else 0 := by
    change ((s i • Matrix.single a i 1 - s a • Matrix.single i a 1) *ᵥ v) b = _
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.single_mulVec_eq,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.single_apply, hbi, if_false, mul_zero, sub_zero]
    split_ifs <;> simp_all
  let T := f B • A - f A • B
  have hT : f T = 0 := by simp [T]; ring
  have hz := congrFun (hv T hT) k
  change ((f B • A.val - f A • B.val) *ᵥ v) k = 0 at hz
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    A, B, hentry _ _ hki, Ne.symm hjk, if_neg, if_pos rfl, mul_zero, zero_sub, neg_eq_zero, Pi.zero_apply] at hz
  simp only [if_false, if_true, mul_zero, zero_sub, neg_eq_zero] at hz
  have hA : f A = 0 := (mul_eq_zero.mp hz).resolve_right hni
  have ha := congrFun (hv A hA) j
  change ((elementary s j i).val *ᵥ v) j = 0 at ha
  rw [hentry _ _ hji, if_pos rfl] at ha
  exact hni ha

section

variable {n : ℕ} {ι : Type*} [Fintype ι]

private theorem chart_linear_system_zero
    {a : Model n → (ι → ℝ)} {S : Set (Model n)} {z : Model n}
    (hz : z ∈ S) (hS : IsOpen S) (ha : DifferentiableOn ℝ a S)
    (B : Fin n → Model n → Model n)
    (hB : ∀ i, ContinuousOn (B i) S)
    (hB0 : ∀ i, B i z = Pi.single i 1)
    (A : Fin n → (ι → ℝ) →L[ℝ] (ι → ℝ))
    (he : ∀ y ∈ S, ∀ i, fderiv ℝ a y (B i y) = A i (a y))
    (h0 : a z = 0) :
    ∀ᶠ y in 𝓝 z, a y = 0 := by
  let P (y : Model n) : Model n →L[ℝ] Model n :=
    ∑ i, (ContinuousLinearMap.proj i : Model n →L[ℝ] ℝ).smulRight (B i y)
  have hP (y u : Model n) : P y u = ∑ i, u i • B i y := by
    simp [P, ContinuousLinearMap.sum_apply]
  have hp0 : P z = 1 := by
    ext u j
    rw [hP]
    simp only [hB0, one_apply_eq_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp [Pi.single_apply, mul_ite, Finset.sum_ite_eq', eq_comm]
  have hp : ContinuousOn P S := by
    apply continuousOn_finset_sum
    intro i _
    exact (ContinuousLinearMap.smulRightL ℝ (Model n) (Model n)
      (ContinuousLinearMap.proj i)).continuous.comp_continuousOn (hB i)
  let inv := fun y ↦ Ring.inverse (P y)
  have hInv : ContinuousAt inv z := by
    have h : ContinuousAt (Ring.inverse : (Model n →L[ℝ] Model n) → Model n →L[ℝ] Model n) (P z) := by
      rw [hp0]
      exact (contDiffAt_ringInverse ℝ (n := 1) (1 : (Model n →L[ℝ] Model n)ˣ)).continuousAt
    exact h.comp (hp.continuousAt (hS.mem_nhds hz))
  have hUnit : ∀ᶠ y in 𝓝 z, IsUnit (P y) := by
    have h : {L : Model n →L[ℝ] Model n | IsUnit L} ∈ 𝓝 (P z) := by
      apply Units.isOpen.mem_nhds
      change IsUnit (P z)
      rw [hp0]
      exact isUnit_one
    exact (hp.continuousAt (hS.mem_nhds hz)).preimage_mem_nhds h
  have hBound : ∀ᶠ y in 𝓝 z, ‖inv y‖ < ‖inv z‖ + 1 :=
    (hInv.norm.eventually_lt continuousAt_const (lt_add_one _))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hS.mem_nhds hz) (Filter.inter_mem hUnit hBound))
  filter_upwards [ball_mem_nhds z hr] with w hw
  let v := w - z
  let L (t : ℝ) := z + t • v
  let b (t : ℝ) := a (L t)
  let D (t : ℝ) := fderiv ℝ a (L t) v
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : L t ∈ ball z r :=
    (convex_ball z r).add_smul_sub_mem (mem_ball_self hr) hw ht
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt b (D t) t := by
    have hd := (ha (L t) (hball (hseg t ht)).1).differentiableAt
      (hS.mem_nhds (hball (hseg t ht)).1)
    have hL : HasDerivAt L v t := by
      simpa [L] using ((hasDerivAt_id t).smul_const v).const_add z
    exact hd.hasFDerivAt.comp_hasDerivAt t hL
  have hbnd (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖D t‖ ≤ ((∑ i, ‖A i‖) * ((‖inv z‖ + 1) * ‖v‖)) * ‖b t‖ := by
    have H := hball (hseg t ⟨ht.1, ht.2.le⟩)
    let u := inv (L t) v
    have heq : P (L t) u = v := by
      change (P (L t) * Ring.inverse (P (L t))) v = v
      rw [Ring.mul_inverse_cancel _ H.2.1]
      rfl
    have hu : ‖u‖ ≤ (‖inv z‖ + 1) * ‖v‖ :=
      ((inv (L t)).le_opNorm v).trans (mul_le_mul_of_nonneg_right H.2.2.le (norm_nonneg _))
    have hd : D t = ∑ i, u i • A i (b t) := by
      change fderiv ℝ a (L t) v = _
      rw [← heq, hP, map_sum]
      simp only [map_smul, he _ H.1]
      rfl
    rw [hd]
    apply (norm_sum_le _ _).trans
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have hu' : ‖u i‖ ≤ (‖inv z‖ + 1) * ‖v‖ := (norm_le_pi_norm _ _).trans hu
    rw [norm_smul]
    calc
      ‖u i‖ * ‖A i (b t)‖ ≤ ((‖inv z‖ + 1) * ‖v‖) * (‖A i‖ * ‖b t‖) :=
        mul_le_mul hu' ((A i).le_opNorm _) (norm_nonneg _) (by positivity)
      _ = ‖A i‖ * ((‖inv z‖ + 1) * ‖v‖) * ‖b t‖ := by ring
  have H := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f' := D) (K := (∑ i, ‖A i‖) * ((‖inv z‖ + 1) * ‖v‖))
    (fun t ht ↦ (hb t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hb t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [b, L, h0]) hbnd
  simpa [b, L, v] using H 1 (by simp)

end


noncomputable section

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

private theorem coordinate_contraction_smooth (g : PseudoRiemannianMetric n M p q)
    (x : M) (Y Z : SmoothVectorField n M) :
    ContDiffOn ℝ ∞
      (fun w ↦ coordinateMetric x g w (coordinateField x Y w) (coordinateField x Z w))
      (coord (n := n) x).target :=
  ((coordinateMetric_smooth x g).clm_apply (coordinateField_smooth x Y.contMDiff)).clm_apply
    (coordinateField_smooth x Z.contMDiff)

set_option maxHeartbeats 700000 in
private theorem coordinate_contraction_deriv (g : PseudoRiemannianMetric n M p q)
    (x : M) (X : killingFields g) (Y Z : SmoothVectorField n M)
    (z : Model n) (hz : z ∈ (coord (n := n) x).target) :
    let y := (coord (n := n) x).symm z
    fderiv ℝ (fun w ↦ coordinateMetric x g w (coordinateField x Y w) (coordinateField x Z w))
      z (coordinateField x X.val z) =
      g.form y (VectorField.mlieBracket 𝓘(ℝ, Model n) X.val Y y) (Z y) +
      g.form y (Y y) (VectorField.mlieBracket 𝓘(ℝ, Model n) X.val Z y) := by
  let c := coord (n := n) x
  let y := c.symm z
  have hy : y ∈ c.source := c.map_target hz
  have hy' : y ∈ (chartAt (Model n) x).source := by simpa only [c, coord, extChartAt_source] using hy
  have hxy : c y = z := c.right_inv hz
  let f : M → ℝ := fun m ↦ g.form m (Y m) (Z m)
  let a : Model n → ℝ := fun w ↦ coordinateMetric x g w (coordinateField x Y w) (coordinateField x Z w)
  have hf : f =ᶠ[𝓝 y] a ∘ c := by
    filter_upwards [(chartAt (Model n) x).open_source.mem_nhds hy'] with w hw
    have hw' : w ∈ c.source := by simpa only [c, coord, extChartAt_source] using hw
    have h := coordinateMetric_contract (c.map_source hw') g Y Z
    change a (c w) = f (c.symm (c w)) at h
    rw [c.left_inv hw'] at h
    exact h.symm
  have ha := ((coordinate_contraction_smooth g x Y Z z hz).contDiffAt
    (extChartAt_target_mem_nhds' hz)).differentiableAt (by simp)
  have ha' := mfderiv_comp_apply_of_eq (x := y)
    (I := 𝓘(ℝ, Model n)) (I' := 𝓘(ℝ, Model n)) (I'' := 𝓘(ℝ, ℝ))
    ha.mdifferentiableAt (mdifferentiableAt_extChartAt hy') hxy (X.val y)
  have hD : (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) f y (X.val y) : ℝ) =
      fderiv ℝ a z (coordinateField x X.val z) := by
    change (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) (a ∘ c) y (X.val y) : ℝ) = _ at ha'
    rw [hf.mfderiv_eq (I := 𝓘(ℝ, Model n)) (I' := 𝓘(ℝ, ℝ))]
    refine ha'.trans ?_
    have he := coordinateField_apply hz X.val
    change coordinateField x X.val z =
      mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) c y (X.val y) at he
    rw [← he]
    exact DFunLike.congr_fun mfderiv_eq_fderiv _
  have h := X.prop Y Z y
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) (f y)
      (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) f y (X.val y)) -
      g.form y (VectorField.mlieBracket 𝓘(ℝ, Model n) X.val Y y) (Z y) -
      g.form y (Y y) (VectorField.mlieBracket 𝓘(ℝ, Model n) X.val Z y) = 0 at h
  rw [hD] at h
  change fderiv ℝ a z (coordinateField x X.val z) -
      g.form y (VectorField.mlieBracket 𝓘(ℝ, Model n) X.val Y y) (Z y) -
      g.form y (Y y) (VectorField.mlieBracket 𝓘(ℝ, Model n) X.val Z y) = 0 at h
  change fderiv ℝ a z (coordinateField x X.val z) = _
  linarith

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 150000 in
private theorem metric_frame_constant
    (g : PseudoRiemannianMetric n M p q) (W : Submodule ℝ (killingFields g))
    (hW : ∀ y, Function.Surjective ((centerValue g y).comp W.subtype))
    (T : Model n →ₗ[ℝ] SmoothVectorField n M) (s : Fin n → ℝ)
    (A : W → Skew s)
    (hbr : ∀ (X : W) (v : Model n) y, VectorField.mlieBracket 𝓘(ℝ, Model n)
      X.val.val (T v) y = T ((A X).val *ᵥ v) y)
    (x : M) (h0 : ∀ i j, g.form x (T (Pi.single i 1) x) (T (Pi.single j 1) x) =
      Matrix.diagonal s i j) :
    ∀ y i j, g.form y (T (Pi.single i 1) y) (T (Pi.single j 1) y) =
      Matrix.diagonal s i j := by
  classical
  let I := Fin n × Fin n
  let d : I → ℝ := fun ij ↦ Matrix.diagonal s ij.1 ij.2
  let V (i : Fin n) := T (Pi.single i 1)
  let F (y : M) : I → ℝ := fun ij ↦ g.form y (V ij.1 y) (V ij.2 y)
  let G (y : M) (w : Model n) : I → ℝ := fun ij ↦
    coordinateMetric y g w (coordinateField y (V ij.1) w) (coordinateField y (V ij.2) w)
  have hG (y : M) : ContDiffOn ℝ ∞ (G y) (coord (n := n) y).target := by
    apply contDiffOn_pi.mpr
    intro ij
    exact coordinate_contraction_smooth g y (V ij.1) (V ij.2)
  have hEq (y : M) {w : Model n} (hw : w ∈ (coord (n := n) y).target) :
      G y w = F ((coord (n := n) y).symm w) := by
    funext ij
    exact coordinateMetric_contract hw g (V ij.1) (V ij.2)
  have hcont : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro y
    let c := coord (n := n) y
    have hc := (contMDiffAt_extChartAt' (I := 𝓘(ℝ, Model n)) (n := ∞)
      (mem_chart_source (Model n) y)).continuousAt
    have hf : F =ᶠ[𝓝 y] G y ∘ c := by
      filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, Model n)) y] with z hz
      have H := hEq y (c.map_source hz)
      rw [c.left_inv hz] at H
      exact H.symm
    exact (((hG y).continuousOn.continuousAt
      (extChartAt_target_mem_nhds' (mem_extChartAt_target y))).comp hc).congr hf.symm
  let act (X : W) : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun a ij ↦ (∑ l, (A X).val l ij.1 * a (l, ij.2)) +
        ∑ l, (A X).val l ij.2 * a (ij.1, l)
      map_add' := by intro a b; funext ij; simp [mul_add, Finset.sum_add_distrib]; ring
      map_smul' := by
        intro r a
        funext ij
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro l hl <;> ring }
  have hact (X : W) : act X d = 0 := by
    funext ij
    obtain ⟨i,j⟩ := ij
    change (∑ l, (A X).val l i * Matrix.diagonal s l j) +
      ∑ l, (A X).val l j * Matrix.diagonal s i l = 0
    simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h := (mem_skew (A X).val).mp (A X).prop i j
    linarith [mul_comm ((A X).val j i) (s j), mul_comm ((A X).val i j) (s i)]
  have hTv (v : Model n) (y : M) : T v y = ∑ l, v l • V l y := by
    let B := Pi.basisFun ℝ (Fin n)
    let ev : SmoothVectorField n M →ₗ[ℝ] TangentSpace 𝓘(ℝ, Model n) y :=
      { toFun := fun U ↦ U y, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hvec : v = ∑ l, v l • Pi.single l 1 := by
      simpa [B, Pi.basisFun_apply] using (B.sum_equivFun v).symm
    have H := congrArg (ev.comp T) hvec
    simpa [V, ev] using H
  let S := {y | F y = d}
  have hclosed : IsClosed S := isClosed_eq hcont continuous_const
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    let c := coord (n := n) y
    let z := centerInChart (n := n) y
    have hz : z ∈ c.target := mem_extChartAt_target y
    choose X hX using fun i : Fin n ↦ hW y (Pi.single i 1)
    let B (i : Fin n) := coordinateField y (X i).val.val
    let a : Model n → I → ℝ := fun w ↦ G y w - d
    have ha : ContDiffOn ℝ ∞ a c.target := (hG y).sub contDiffOn_const
    have hzero : a z = 0 := by
      change G y z - d = 0
      rw [hEq y hz, c.left_inv (mem_extChartAt_source y)]
      exact sub_eq_zero.mpr hy
    have hA (w : Model n) (hw : w ∈ c.target) (i : Fin n) :
        fderiv ℝ a w (B i w) = LinearMap.toContinuousLinearMap (act (X i)) (a w) := by
      funext ij
      obtain ⟨j,k⟩ := ij
      let m := c.symm w
      have hd := (ha w hw).differentiableWithinAt (by simp)
      have hd' := hd.differentiableAt (extChartAt_target_mem_nhds' hw)
      have H := ((ContinuousLinearMap.proj (j,k) : (I → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp
        w hd'.hasFDerivAt).fderiv
      have H' := coordinate_contraction_deriv g y (X i).val (V j) (V k) w hw
      change fderiv ℝ (fun w ↦ G y w (j,k) - d (j,k)) w = _ at H
      have hG' := (((hG y) w hw).differentiableWithinAt (by simp)).differentiableAt
        (extChartAt_target_mem_nhds' hw)
      rw [fderiv_sub_const] at H
      have H'' := congrArg (fun L : Model n →L[ℝ] ℝ ↦ L (B i w)) H
      change fderiv ℝ (fun w ↦ G y w (j,k)) w (B i w) =
        (fderiv ℝ a w (B i w)) (j,k) at H''
      rw [← H'', H']
      change g.form m (VectorField.mlieBracket 𝓘(ℝ, Model n) (X i).val.val (V j) m) (V k m) +
        g.form m (V j m) (VectorField.mlieBracket 𝓘(ℝ, Model n) (X i).val.val (V k) m) = _
      change g.form m (VectorField.mlieBracket 𝓘(ℝ, Model n) (X i).val.val (T (Pi.single j 1)) m) (V k m) +
        g.form m (V j m) (VectorField.mlieBracket 𝓘(ℝ, Model n) (X i).val.val (T (Pi.single k 1)) m) =
          act (X i) (G y w - d) (j,k)
      rw [hbr, hbr, hTv ((A (X i)).val *ᵥ Pi.single j 1) m,
        hTv ((A (X i)).val *ᵥ Pi.single k 1) m, map_sub, hact, sub_zero, hEq y hw]
      simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul, Matrix.mulVec_single_one]
      rfl
    have hnear := chart_linear_system_zero hz (isOpen_extChartAt_target y)
      (ha.differentiableOn (by simp)) B
      (fun i ↦ (coordinateField_smooth y (X i).val.val.contMDiff).continuousOn)
      hX (fun i ↦ LinearMap.toContinuousLinearMap (act (X i))) hA hzero
    have hc := (contMDiffAt_extChartAt' (I := 𝓘(ℝ, Model n)) (n := ∞)
      (mem_chart_source (Model n) y)).continuousAt
    filter_upwards [hc.tendsto.eventually hnear,
      extChartAt_source_mem_nhds (I := 𝓘(ℝ, Model n)) y] with m hm hmc
    change G y (c m) - d = 0 at hm
    rw [hEq y (c.map_source hmc), c.left_inv hmc] at hm
    exact sub_eq_zero.mp hm
  have hall : S = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨x, funext fun ij ↦ h0 ij.1 ij.2⟩
  intro y i j
  have hy : y ∈ S := hall.symm ▸ mem_univ y
  exact congrFun hy (i,j)

end

noncomputable section

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

set_option maxHeartbeats 1200000 in
private theorem flat_translation_frame
    (g : PseudoRiemannianMetric n M p q) (x : M)
    (hW : ∀ y, Function.Surjective ((centerValue g y).comp (completeSpan g).subtype))
    (s : Fin n → ℝ) (e : Model n ≃ₗ[ℝ] Model n)
    (D : completeSpan g →ₗ[ℝ] Skew s)
    (he : ∀ u v, coordinateMetric x g (centerInChart x) u v = ∑ i, s i * e u i * e v i)
    (hJ : Function.Injective (D.prod (e.toLinearMap.comp ((centerValue g x).comp (completeSpan g).subtype))))
    (hb : let ev := e.toLinearMap.comp ((centerValue g x).comp (completeSpan g).subtype)
      ∀ X Y : completeSpan g, ∃ Z : completeSpan g,
        (∀ y, Z.val.val y = VectorField.mlieBracket 𝓘(ℝ, Model n) X.val.val Y.val.val y) ∧
        ev Z = (D X).val *ᵥ ev Y - (D Y).val *ᵥ ev X ∧
        ∀ i j, (D Z).val i j = ((D X).val * (D Y).val - (D Y).val * (D X).val) i j)
    (hT : let ev := e.toLinearMap.comp ((centerValue g x).comp (completeSpan g).subtype)
      ∀ v : Model n, ∃ T : completeSpan g, D T = 0 ∧ ev T = v) :
    ∃ T : Model n →ₗ[ℝ] completeSpan g,
      (∀ v, D (T v) = 0) ∧
      (∀ v, e (centerValue g x (T v).val) = v) ∧
      (∀ X v y, VectorField.mlieBracket 𝓘(ℝ, Model n) X.val.val (T v).val.val y =
        (T ((D X).val *ᵥ v)).val.val y) ∧
      (∀ y i j, g.form y ((T (Pi.single i 1)).val.val y) ((T (Pi.single j 1)).val.val y) =
        Matrix.diagonal s i j) := by
  classical
  let ev := e.toLinearMap.comp ((centerValue g x).comp (completeSpan g).subtype)
  let E := ev.comp (LinearMap.ker D).subtype
  have hE : Function.Bijective E := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply hJ
      exact Prod.ext ((LinearMap.mem_ker.mp a.prop).trans (LinearMap.mem_ker.mp b.prop).symm) hab
    · intro v
      obtain ⟨U, hU, hv⟩ := hT v
      exact ⟨⟨U, LinearMap.mem_ker.mpr hU⟩, hv⟩
  let η := LinearEquiv.ofBijective E hE
  let T := (LinearMap.ker D).subtype.comp η.symm.toLinearMap
  have hDT (v : Model n) : D (T v) = 0 := LinearMap.mem_ker.mp (η.symm v).prop
  have hET (v : Model n) : ev (T v) = v := η.apply_symm_apply v
  have hXT (X : completeSpan g) (v : Model n) (y : M) :
      VectorField.mlieBracket 𝓘(ℝ, Model n) X.val.val (T v).val.val y =
        (T ((D X).val *ᵥ v)).val.val y := by
    obtain ⟨Z, hZ, hz, hdz⟩ := hb X (T v)
    have heq : Z = T ((D X).val *ᵥ v) := by
      apply hJ
      apply Prod.ext
      · change D Z = D (T ((D X).val *ᵥ v))
        rw [hDT]
        apply Subtype.ext
        ext i j
        rw [hdz, hDT]
        simp
      · change ev Z = ev (T ((D X).val *ᵥ v))
        change ev Z = (D X).val *ᵥ ev (T v) - (D (T v)).val *ᵥ ev X at hz
        simp only [hET, hDT, ZeroMemClass.coe_zero, Matrix.zero_mulVec, sub_zero] at hz ⊢
        exact hz
    rw [← heq, hZ]
  let U := (killingFields g).subtype.comp ((completeSpan g).subtype.comp T)
  refine ⟨T, hDT, hET, hXT, ?_⟩
  apply metric_frame_constant g (completeSpan g) hW U s D hXT x
  intro i j
  have hVi (i : Fin n) : coordinateField x (T (Pi.single i 1)).val.val (centerInChart x) =
      e.symm (Pi.single i 1) := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact hET (Pi.single i 1)
  have H := coordinateMetric_contract (mem_extChartAt_target x) g
    (T (Pi.single i 1)).val.val (T (Pi.single j 1)).val.val
  rw [(coord (n := n) x).left_inv (mem_extChartAt_source x), hVi, hVi, he,
    e.apply_symm_apply, e.apply_symm_apply] at H
  change g.form x ((T (Pi.single i 1)).val.val x) ((T (Pi.single j 1)).val.val x) = _
  rw [← H]
  by_cases hij : i = j
  · subst j
    simp [Pi.single_apply, Matrix.diagonal_apply, mul_ite, ite_mul]
  · simp [Pi.single_apply, Matrix.diagonal_apply, hij, mul_ite, ite_mul, Ne.symm hij]

end

noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

set_option maxHeartbeats 1400000 in
private theorem commuting_complete_motion
    (T : Model n →ₗ[ℝ] SmoothVectorField n M)
    (hcomp : ∀ v, IsCompleteField (T v))
    (hbr : ∀ u v y, VectorField.mlieBracket 𝓘(ℝ, Model n) (T u) (T v) y = 0) :
    ∃ Φ : Model n → M → M, (∀ y, Φ 0 y = y) ∧
      ∀ (γ : ℝ → Model n) (t : ℝ) (v : Model n), HasDerivAt γ v t →
        ∀ y, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) (fun r ↦ Φ (γ r) y) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (T v (Φ (γ t) y))) := by
  classical
  let b (i : Fin n) : Model n := Pi.single i 1
  let F (l : List (Fin n)) (q : Model n) (y : M) :=
    l.foldr (fun i z ↦ completeFlow (hcomp (b i)) (q i) z) y
  let P (l : List (Fin n)) (v : Model n) := (l.map (fun i ↦ v i • b i)).sum
  have hF0 (l : List (Fin n)) (y : M) : F l 0 y = y := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change completeFlow (hcomp (b i)) 0 (F l 0 y) = y
      rw [completeFlow_zero, ih]
  have hder (l : List (Fin n)) (γ : ℝ → Model n) (t : ℝ) (v : Model n)
      (hγ : HasDerivAt γ v t) (y : M) :
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) (fun r ↦ F l (γ r) y) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (T (P l v) (F l (γ t) y))) := by
    induction l with
    | nil =>
      change HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) (fun _ : ℝ ↦ y) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (T 0 y))
      have hz : T 0 y = 0 := by rw [map_zero]; rfl
      rw [hz, ContinuousLinearMap.smulRight_zero]
      exact hasMFDerivAt_const _ _
    | cons i l ih =>
      have hi : HasDerivAt (fun r ↦ γ r i) (v i) t :=
        (ContinuousLinearMap.proj i : Model n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hγ
      let X := T (b i)
      let Y := T (P l v)
      have H := completeFlow_time_and_initial_derivative (hcomp (b i))
        (fun r ↦ F l (γ r) y) (fun _ ↦ Y) (fun r ↦ γ r i) hi ih
        (by
          intro x r hr
          let z := fun u ↦ coord (n := n) x (completeFlow (hcomp (b i)) u (F l (γ t) y))
          have hX := chart_deriv_of_curve hr
            ((completeFlow_integral (hcomp (b i)) (F l (γ t) y)) r)
          have hz : z r ∈ (coord (n := n) x).target := (coord (n := n) x).map_source hr
          have hY := ((coordinateField_contDiffAt hz Y).differentiableAt (by simp)).hasFDerivAt
          have hb := coordinateBracket hz X Y
          have he : coordinateField x (VectorField.mlieBracket 𝓘(ℝ, Model n) X Y) (z r) = 0 := by
            have h0 : VectorField.mlieBracket 𝓘(ℝ, Model n) X Y =
                (0 : SmoothVectorField n M) := funext (hbr _ _)
            rw [h0]
            exact (valueInChart x (z r) hz).map_zero
          have hh : fderiv ℝ (coordinateField x Y) (z r) (coordinateField x X (z r)) =
              fderiv ℝ (coordinateField x X) (z r) (coordinateField x Y (z r)) := by
            rw [he, VectorField.lieBracket] at hb
            exact sub_eq_zero.mp hb.symm
          have Hd := hY.comp_hasDerivAt r hX
          change HasDerivAt (fun u ↦ coordinateField x Y (z u))
            (fderiv ℝ (coordinateField x Y) (z r) (coordinateField x X (z r))) r at Hd
          rwa [hh] at Hd)
      apply H.congr_mfderiv
      have hP : T (P (i :: l) v) = Y + v i • X := by
        change T (v i • b i + P l v) = _
        rw [map_add, map_smul, add_comm]
      rw [hP]
      rfl
  let l := (Finset.univ : Finset (Fin n)).toList
  have hP (v : Model n) : P l v = v := by
    change ((Finset.univ.toList.map (fun i ↦ v i • b i)).sum) = v
    rw [Finset.sum_map_toList]
    let B := Pi.basisFun ℝ (Fin n)
    simpa [b, B] using B.sum_equivFun v
  exact ⟨F l, hF0 l, fun γ t v hγ y ↦ by simpa only [hP] using hder l γ t v hγ y⟩

end

noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

private theorem linear_frame_motion_complete
    (T : Model n →ₗ[ℝ] SmoothVectorField n M)
    (hcomp : ∀ v, IsCompleteField (T v))
    (hbr : ∀ u v y, VectorField.mlieBracket 𝓘(ℝ, Model n) (T u) (T v) y = 0)
    (U : M → Model n) (hU : MDifferentiable 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) U)
    (hU' : ∀ y v, mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) U y (T v y) = v)
    (A : Model n →L[ℝ] Model n) (X : SmoothVectorField n M)
    (hX : ∀ y, X y = T (A (U y)) y) : IsCompleteField X := by
  obtain ⟨Φ, hΦ0, hΦ⟩ := commuting_complete_motion T hcomp hbr
  intro y
  let a (t : ℝ) := (NormedSpace.exp (t • A)) (U y)
  let b (t : ℝ) := a t - U y
  let c (t : ℝ) := Φ (b t) y
  have ha (t : ℝ) : HasDerivAt a (A (a t)) t :=
    (ContinuousLinearMap.apply ℝ (Model n) (U y)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' A t)
  have hb (t : ℝ) : HasDerivAt b (A (a t)) t := (ha t).sub_const _
  have hc (t : ℝ) := hΦ b t (A (a t)) (hb t) y
  have ha0 : a 0 = U y := by simp [a, NormedSpace.exp_zero]
  have hb0 : b 0 = 0 := sub_eq_zero.mpr ha0
  have hc0 : c 0 = y := by change Φ (b 0) y = y; rw [hb0, hΦ0]
  have hUc (t : ℝ) : HasDerivAt (U ∘ c) (A (a t)) t := by
    have H := (hU (c t)).hasMFDerivAt.comp t (hc t)
    have H' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) (U ∘ c) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (A (a t))) := by
      apply H.congr_mfderiv
      apply ContinuousLinearMap.ext_ring
      change (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) U (c t))
        ((1 : ℝ) • T (A (a t)) (c t)) = (1 : ℝ) • A (a t)
      rw [one_smul, one_smul, hU']
    exact hasMFDerivAt_iff_hasFDerivAt.mp H'
  have hUca : U ∘ c = a :=
    eq_of_fderiv_eq (fun t ↦ (hUc t).differentiableAt) (fun t ↦ (ha t).differentiableAt)
      (fun t ↦ ((hUc t).hasFDerivAt.fderiv).trans (ha t).hasFDerivAt.fderiv.symm)
      0 (by change U (c 0) = a 0; rw [hc0, ha0])
  refine ⟨c, hc0, fun t ↦ ?_⟩
  have h := hc t
  have he := congrFun hUca t
  change U (c t) = a t at he
  change HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) c t
    ((1 : ℝ →L[ℝ] ℝ).smulRight (X (c t)))
  rw [hX, he]
  exact h

end

noncomputable section

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem metricLieDerivative_in_chart (g : PseudoRiemannianMetric n M p q)
    (X Y Z : SmoothVectorField n M) (x : M) :
    metricLieDerivative g X Y Z x =
      coordinateKillingExpr (coordinateMetric x g) (coordinateField x X) (centerInChart x)
        (coordinateField x Y (centerInChart x)) (coordinateField x Z (centerInChart x)) := by
  let c := coord (n := n) x
  let z := centerInChart (n := n) x
  have hz : z ∈ c.target := mem_extChartAt_target x
  have hx : x ∈ c.source := mem_extChartAt_source x
  have hleft : c.symm z = x := c.left_inv hx
  let G := coordinateMetric x g
  let F := coordinateField x X
  let U := coordinateField x Y
  let V := coordinateField x Z
  let f : M → ℝ := fun y ↦ g.form y (Y y) (Z y)
  let k : Model n → ℝ := fun w ↦ G w (U w) (V w)
  have hEq : f =ᶠ[𝓝 x] k ∘ c := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, Model n)) x] with w hw
    have he := coordinateMetric_contract (c.map_source hw) g Y Z
    change k (c w) = f (c.symm (c w)) at he
    rw [c.left_inv hw] at he
    exact he.symm
  have hG := ((coordinateMetric_smooth x g).contDiffAt
    (extChartAt_target_mem_nhds' hz)).differentiableAt (by simp)
  have hU := (coordinateField_contDiffAt hz Y).differentiableAt (by simp)
  have hV := (coordinateField_contDiffAt hz Z).differentiableAt (by simp)
  have hk := (hG.hasFDerivAt.clm_apply hU.hasFDerivAt).clm_apply hV.hasFDerivAt
  have ha := mfderiv_comp_apply_of_eq (x := x)
    (I := 𝓘(ℝ, Model n)) (I' := 𝓘(ℝ, Model n)) (I'' := 𝓘(ℝ, ℝ))
    hk.differentiableAt.mdifferentiableAt
    (mdifferentiableAt_extChartAt (mem_chart_source (Model n) x)) (y := z) rfl (X x)
  have hD : NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)
      (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) f x (X x)) = fderiv ℝ k z (F z) := by
    change (show ℝ from mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) f x (X x) : ℝ) = _
    change (show ℝ from mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) (k ∘ c) x (X x) : ℝ) = _ at ha
    rw [hEq.mfderiv_eq (I := 𝓘(ℝ, Model n)) (I' := 𝓘(ℝ, ℝ))]
    refine ha.trans ?_
    have he := coordinateField_apply hz X
    change F z = mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) c (c.symm z) (X (c.symm z)) at he
    rw [hleft] at he
    rw [← he]
    exact DFunLike.congr_fun mfderiv_eq_fderiv _
  have hBy := coordinateMetric_contract hz g (VectorField.mlieBracket 𝓘(ℝ, Model n) X Y) Z
  have hBz := coordinateMetric_contract hz g Y (VectorField.mlieBracket 𝓘(ℝ, Model n) X Z)
  rw [coordinateBracket hz, hleft] at hBy hBz
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)
      (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) f x (X x)) -
      g.form x (VectorField.mlieBracket 𝓘(ℝ, Model n) X Y x) (Z x) -
      g.form x (Y x) (VectorField.mlieBracket 𝓘(ℝ, Model n) X Z x) = _
  rw [hD, hk.fderiv, ← hBy, ← hBz]
  change _ - G z (VectorField.lieBracket ℝ F U z) (V z) -
      G z (U z) (VectorField.lieBracket ℝ F V z) = _
  simp only [VectorField.lieBracket, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    add_apply, sub_apply, map_add, map_sub]
  dsimp only [coordinateKillingExpr]
  abel

private theorem contraction_contMDiff (g : PseudoRiemannianMetric n M p q)
    (Y Z : SmoothVectorField n M) :
    ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ g.form y (Y y) (Z y)) := by
  intro x
  let c := coord (n := n) x
  let z := centerInChart (n := n) x
  let f := fun w ↦ coordinateMetric x g w (coordinateField x Y w) (coordinateField x Z w)
  have hz : z ∈ c.target := mem_extChartAt_target x
  have hf := (coordinate_contraction_smooth g x Y Z z hz).contDiffAt
    (extChartAt_target_mem_nhds' hz)
  have H := hf.contMDiffAt.comp x (contMDiffAt_extChartAt' (I := 𝓘(ℝ, Model n))
    (n := ∞) (mem_chart_source (Model n) x))
  apply H.congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, Model n)) x] with y hy
  have E := coordinateMetric_contract (c.map_source hy) g Y Z
  rw [c.left_inv hy] at E
  exact E.symm

private theorem contraction_deriv (g : PseudoRiemannianMetric n M p q)
    (X : killingFields g) (Y Z : SmoothVectorField n M) (y : M) :
    (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) (fun z ↦ g.form z (Y z) (Z z)) y (X.val y) : ℝ) =
      g.form y (VectorField.mlieBracket 𝓘(ℝ, Model n) X.val Y y) (Z y) +
      g.form y (Y y) (VectorField.mlieBracket 𝓘(ℝ, Model n) X.val Z y) := by
  have H := X.prop Y Z y
  unfold metricLieDerivative at H
  change (show ℝ from mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) (fun z ↦ g.form z (Y z) (Z z)) y (X.val y)) -
    g.form y (VectorField.mlieBracket 𝓘(ℝ, Model n) X.val Y y) (Z y) -
    g.form y (Y y) (VectorField.mlieBracket 𝓘(ℝ, Model n) X.val Z y) = 0 at H
  exact (sub_eq_zero.mp H |> sub_eq_iff_eq_add.mp).trans (add_comm _ _)

private def frameEval (T : Model n →ₗ[ℝ] SmoothVectorField n M) (y : M) :
    Model n →ₗ[ℝ] TangentSpace 𝓘(ℝ, Model n) y :=
  { toFun := fun v ↦ T v y
    map_add' := by intros; rw [map_add]; rfl
    map_smul' := by intros; rw [map_smul]; rfl }

private theorem frame_gram (g : PseudoRiemannianMetric n M p q)
    (T : Model n →ₗ[ℝ] SmoothVectorField n M) (s : Fin n → ℝ)
    (hT : ∀ y i j, g.form y (T (Pi.single i 1) y) (T (Pi.single j 1) y) =
      Matrix.diagonal s i j) (y : M) (u v : Model n) :
    g.form y (T u y) (T v y) = ∑ i, s i * u i * v i := by
  classical
  have hu := congrArg (frameEval T y) (vector_eq_sum_columns u)
  have hv := congrArg (frameEval T y) (vector_eq_sum_columns v)
  simp only [map_sum, map_smul] at hu hv
  change T u y = ∑ i, u i • T (Pi.single i 1) y at hu
  change T v y = ∑ i, v i • T (Pi.single i 1) y at hv
  rw [hu, hv]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, hT, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem frameEval_bijective (g : PseudoRiemannianMetric n M p q)
    (T : Model n →ₗ[ℝ] SmoothVectorField n M) (s : Fin n → ℝ)
    (hs : ∀ i, s i * s i = 1)
    (hT : ∀ y i j, g.form y (T (Pi.single i 1) y) (T (Pi.single j 1) y) =
      Matrix.diagonal s i j) (y : M) : Function.Bijective (frameEval T y) := by
  let L : Model n →ₗ[ℝ] Model n := frameEval T y
  change Function.Bijective L
  suffices h : Function.Injective L from ⟨h, LinearMap.injective_iff_surjective.mp h⟩
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  change T v y = 0 at hv
  funext i
  have H := frame_gram g T s hT y v (Pi.single i 1)
  rw [hv, map_zero, ContinuousLinearMap.zero_apply] at H
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at H
  have H' := congrArg (fun r : ℝ ↦ s i * r) H
  change v i = (0 : ℝ)
  simpa only [mul_zero, ← mul_assoc, hs, one_mul] using H'.symm

private def frameField (T : Model n →ₗ[ℝ] SmoothVectorField n M) (F : M → Model n)
    (hF : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ F) : SmoothVectorField n M :=
  ∑ i : Fin n, (⟨(fun y ↦ F y i) • (T (Pi.single i 1) : SmoothVectorField n M),
    ((ContinuousLinearMap.proj i : Model n →L[ℝ] ℝ).contDiff.contMDiff.comp hF).smul_section
      (T (Pi.single i 1)).contMDiff⟩ : SmoothVectorField n M)

private theorem frameField_apply (T : Model n →ₗ[ℝ] SmoothVectorField n M) (F : M → Model n)
    (hF : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ F) (y : M) :
    frameField T F hF y = T (F y) y := by
  have H := congrArg (frameEval T y) (vector_eq_sum_columns (F y))
  simp only [map_sum, map_smul] at H
  change T (F y) y = ∑ i, F y i • T (Pi.single i 1) y at H
  rw [H]
  exact map_sum (show SmoothVectorField n M →ₗ[ℝ] TangentSpace 𝓘(ℝ, Model n) y from
    { toFun := fun U ↦ U y, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }) _ _

end

noncomputable section

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

private theorem mfderiv_proj_apply {F : M → Model n} {y : M}
    (hF : MDifferentiableAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) F y)
    (i : Fin n) (v : TangentSpace 𝓘(ℝ, Model n) y) :
    (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) (fun z ↦ F z i) y v : ℝ) =
      (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) F y v : Model n) i := by
  let P : Model n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have H := (P.hasFDerivAt.hasMFDerivAt (x := F y)).comp y hF.hasMFDerivAt
  exact DFunLike.congr_fun H.mfderiv v

private def frameCoords (g : PseudoRiemannianMetric n M p q)
    (T : Model n →ₗ[ℝ] SmoothVectorField n M) (s : Fin n → ℝ)
    (X : SmoothVectorField n M) (y : M) (i : Fin n) : ℝ :=
  s i * g.form y (X y) (T (Pi.single i 1) y)

private theorem frameCoords_contMDiff (g : PseudoRiemannianMetric n M p q)
    (T : Model n →ₗ[ℝ] SmoothVectorField n M) (s : Fin n → ℝ)
    (X : SmoothVectorField n M) :
    ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ (frameCoords g T s X) :=
  contMDiff_pi_space.mpr fun i ↦ contMDiff_const.mul
    (contraction_contMDiff g X (T (Pi.single i 1)))

private theorem frameCoords_eval (g : PseudoRiemannianMetric n M p q)
    (T : Model n →ₗ[ℝ] SmoothVectorField n M) (s : Fin n → ℝ) (hs : ∀ i, s i * s i = 1)
    (hT : ∀ y i j, g.form y (T (Pi.single i 1) y) (T (Pi.single j 1) y) =
      Matrix.diagonal s i j) (y : M) (u : Model n) (i : Fin n) :
    frameCoords g T s (T u) y i = u i := by
  unfold frameCoords
  rw [frame_gram g T s hT]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, ← mul_assoc, hs, one_mul]

private theorem frameField_bracket_right
    (T : Model n →ₗ[ℝ] SmoothVectorField n M) (F : M → Model n)
    (hF : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ F)
    (X : SmoothVectorField n M) (A : Model n →ₗ[ℝ] Model n)
    (hX : ∀ v y, VectorField.mlieBracket 𝓘(ℝ, Model n) X (T v) y = T (A v) y)
    (y : M) :
    VectorField.mlieBracket 𝓘(ℝ, Model n) X (frameField T F hF) y =
      T ((show Model n from mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) F y (X y)) + A (F y)) y := by
  classical
  let k (i : Fin n) : SmoothVectorField n M :=
    ⟨(fun y ↦ F y i) • (T (Pi.single i 1) : SmoothVectorField n M),
    ((ContinuousLinearMap.proj i : Model n →L[ℝ] ℝ).contDiff.contMDiff.comp hF).smul_section
      (T (Pi.single i 1)).contMDiff⟩
  let L : SmoothVectorField n M →ₗ[ℝ] TangentSpace 𝓘(ℝ, Model n) y :=
    { toFun := fun Y ↦ VectorField.mlieBracket 𝓘(ℝ, Model n) X Y y
      map_add' := fun Y Z ↦ VectorField.mlieBracket_add_right Y.mdifferentiableAt Z.mdifferentiableAt
      map_smul' := fun r Y ↦ VectorField.mlieBracket_const_smul_right Y.mdifferentiableAt }
  change L (∑ i, k i) = _
  rw [map_sum]
  have hki (i : Fin n) : L (k i) =
      ((show Model n from mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) F y (X y)) i) • T (Pi.single i 1) y +
        F y i • T (A (Pi.single i 1)) y := by
    change VectorField.mlieBracket 𝓘(ℝ, Model n) X
      ((fun z ↦ F z i) • (T (Pi.single i 1) : SmoothVectorField n M)) y = _
    have hi : MDifferentiableAt 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) (fun z ↦ F z i) y :=
      (((ContinuousLinearMap.proj i : Model n →L[ℝ] ℝ).contDiff.contMDiff.comp hF).mdifferentiableAt (by simp))
    rw [VectorField.mlieBracket_smul_right hi (T (Pi.single i 1)).mdifferentiableAt, hX]
    change (show ℝ from mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) (fun z ↦ F z i) y (X y)) • _ + _ = _
    rw [mfderiv_proj_apply (hF.mdifferentiableAt (by simp))]
  simp only [hki, Finset.sum_add_distrib]
  have hu := congrArg (frameEval T y)
    (vector_eq_sum_columns (show Model n from mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) F y (X y)))
  have hv := congrArg ((frameEval T y).comp A) (vector_eq_sum_columns (F y))
  simp only [map_sum, map_smul] at hu hv
  change T ((show Model n from mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) F y (X y))) y = _ at hu
  change T (A (F y)) y = _ at hv
  let a : Model n := mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) F y (X y)
  change (∑ i, a i • frameEval T y (Pi.single i 1)) +
    (∑ i, F y i • (frameEval T y).comp A (Pi.single i 1)) =
    frameEval T y (a + A (F y))
  change frameEval T y a = _ at hu
  change frameEval T y (A (F y)) = _ at hv
  rw [← hu, ← hv, map_add]

private theorem killing_of_frame (g : PseudoRiemannianMetric n M p q)
    (T : Model n →ₗ[ℝ] SmoothVectorField n M) (X : SmoothVectorField n M)
    (hT : ∀ y, Function.Surjective (frameEval T y))
    (hK : ∀ y u v, metricLieDerivative g X (T u) (T v) y = 0) :
    X ∈ killingFields g := by
  apply killing_of_coordinateKilling g X
  intro y u v
  let z := centerInChart (n := n) y
  have hz : z ∈ (coord (n := n) y).target := mem_extChartAt_target y
  have hsurj (a : Model n) : ∃ b, coordinateField y (T b) z = a := by
    obtain ⟨Y, hY⟩ := coordinate_testField hz a
    obtain ⟨b, hb⟩ := hT y (Y y)
    refine ⟨b, ?_⟩
    have H := hY.eq_of_nhds
    rw [← H]
    rw [coordinateField_apply hz, coordinateField_apply hz,
      (coord (n := n) y).left_inv (mem_extChartAt_source y)]
    exact DFunLike.congr_arg _ hb
  obtain ⟨a, ha⟩ := hsurj u
  obtain ⟨b, hb⟩ := hsurj v
  rw [← ha, ← hb, ← metricLieDerivative_in_chart]
  exact hK y a b

end

noncomputable section

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

set_option maxHeartbeats 1200000 in
private theorem flat_frame_coordinates
    (g : PseudoRiemannianMetric n M p q) (x : M) (hn : 3 ≤ n)
    (s : Fin n → ℝ) (hs : ∀ i, s i * s i = 1) (D : completeSpan g →ₗ[ℝ] Skew s)
    (f : Skew s →ₗ[ℝ] ℝ) (hf : LinearMap.ker f = LinearMap.range D)
    (T : Model n →ₗ[ℝ] completeSpan g)
    (hD : ∀ v, D (T v) = 0)
    (hbr : ∀ X v y, VectorField.mlieBracket 𝓘(ℝ, Model n) X.val.val (T v).val.val y =
      (T ((D X).val *ᵥ v)).val.val y)
    (hgram : ∀ y i j, g.form y ((T (Pi.single i 1)).val.val y) ((T (Pi.single j 1)).val.val y) =
      Matrix.diagonal s i j) :
    ∃ U : M → Model n, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ U ∧ U x = 0 ∧
      ∀ y v, mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) U y ((T v).val.val y) = v := by
  letI := killingFields_finite g x
  let B := Module.finBasis ℝ (completeSpan g)
  let k := Module.finrank ℝ (completeSpan g)
  let V : Model n →ₗ[ℝ] SmoothVectorField n M :=
    (killingFields g).subtype.comp ((completeSpan g).subtype.comp T)
  let P : Model n →ₗ[ℝ] (Fin k → Model n) :=
    LinearMap.pi fun i ↦ -((D (B i)).val.mulVecLin)
  have hP : LinearMap.ker P = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    apply affine_isotropy_common_kernel hn s hs f v
    intro A ha
    have hA : A ∈ LinearMap.range D := hf ▸ LinearMap.mem_ker.mpr ha
    obtain ⟨X, rfl⟩ := hA
    let Q : completeSpan g →ₗ[ℝ] Model n :=
      { toFun := fun Z ↦ (D Z).val *ᵥ v
        map_add' := fun Z W ↦ by rw [map_add]; exact Matrix.add_mulVec _ _ _
        map_smul' := fun r Z ↦ by rw [map_smul]; exact Matrix.smul_mulVec _ _ _ }
    have hQ (Z : completeSpan g) : Q Z = (D Z).val *ᵥ v := rfl
    have hzero (i : Fin k) : Q (B i) = 0 := by
      have H := congrFun (LinearMap.mem_ker.mp hv) i
      change -((D (B i)).val *ᵥ v) = 0 at H
      rw [hQ]
      exact neg_eq_zero.mp H
    have HQ : Q = 0 := B.ext fun i ↦ hzero i
    rw [← hQ, HQ]
    rfl
  obtain ⟨L, hL⟩ := P.exists_leftInverse_of_injective hP
  let Lc : (Fin k → Model n) →L[ℝ] Model n := LinearMap.toContinuousLinearMap L
  let F (y : M) (i : Fin k) := frameCoords g V s (B i).val.val y
  have hF : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, (Fin k → Model n)) ∞ F :=
    contMDiff_pi_space.mpr fun i ↦ frameCoords_contMDiff g V s (B i).val.val
  have hFd (y : M) (v : Model n) :
      (show Fin k → Model n from mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, (Fin k → Model n)) F y (V v y)) = P v := by
    funext i j
    let R : (Fin k → Model n) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj j : Model n →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i)
    have hR := (R.hasFDerivAt.hasMFDerivAt (x := F y)).comp y
      (hF.mdifferentiableAt (by simp)).hasMFDerivAt
    have hr := DFunLike.congr_fun hR.mfderiv (V v y)
    change (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) (fun z ↦ F z i j) y (V v y) : ℝ) =
      _ at hr
    change _ = (show Fin k → Model n from mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, (Fin k → Model n)) F y (V v y)) i j at hr
    refine hr.symm.trans ?_
    let G : M → ℝ := fun z ↦ g.form z ((B i).val.val z) (V (Pi.single j 1) z)
    have hG := contraction_contMDiff g (B i).val.val (V (Pi.single j 1))
    have hDG := contraction_deriv g (T v).val (B i).val.val (V (Pi.single j 1)) y
    have hleft : VectorField.mlieBracket 𝓘(ℝ, Model n) (V v) (B i).val.val y =
        V (-((D (B i)).val *ᵥ v)) y := by
      rw [VectorField.mlieBracket_swap, Pi.neg_apply]
      change -VectorField.mlieBracket 𝓘(ℝ, Model n) (B i).val.val (T v).val.val y = _
      rw [hbr, map_neg]
      rfl
    have hright : VectorField.mlieBracket 𝓘(ℝ, Model n) (V v) (V (Pi.single j 1)) y = 0 := by
      change VectorField.mlieBracket 𝓘(ℝ, Model n) (T v).val.val (T (Pi.single j 1)).val.val y = 0
      rw [hbr, hD, ZeroMemClass.coe_zero, Matrix.zero_mulVec, map_zero]
      rfl
    change (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) G y (V v y) : ℝ) =
      g.form y (VectorField.mlieBracket 𝓘(ℝ, Model n) (V v) (B i).val.val y) (V (Pi.single j 1) y) +
        g.form y ((B i).val.val y) (VectorField.mlieBracket 𝓘(ℝ, Model n) (V v) (V (Pi.single j 1)) y) at hDG
    rw [hleft, hright, map_zero, add_zero] at hDG
    have h := ((s j) • (1 : ℝ →L[ℝ] ℝ)).hasFDerivAt.hasMFDerivAt (x := G y)
    have h' := DFunLike.congr_fun (h.comp y (hG.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv (V v y)
    change (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) (fun z ↦ F z i j) y (V v y) : ℝ) =
      s j * (show ℝ from mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) G y (V v y)) at h'
    rw [h', hDG]
    exact frameCoords_eval g V s hs hgram y (-((D (B i)).val *ᵥ v)) j
  let H : M → Model n := Lc ∘ F
  have hH : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ H := Lc.contDiff.contMDiff.comp hF
  refine ⟨fun y ↦ H y - H x, hH.sub contMDiff_const, sub_self _, fun y v ↦ ?_⟩
  have hd := ((Lc.hasFDerivAt (x := F y)).sub_const (H x)).hasMFDerivAt.comp y
    (hF.mdifferentiableAt (by simp)).hasMFDerivAt
  have HH := DFunLike.congr_fun hd.mfderiv (V v y)
  change (show Model n from mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n)
    (fun w ↦ H w - H x) y (V v y)) = Lc
      (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, (Fin k → Model n)) F y (V v y)) at HH
  change (show Model n from mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n)
    (fun w ↦ H w - H x) y (V v y)) = v
  calc
    _ = Lc (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, (Fin k → Model n)) F y (V v y)) := HH
    _ = Lc (P v) := congrArg Lc (hFd y v)
    _ = v := DFunLike.congr_fun hL v

end

private theorem skew_gram_sum {n : ℕ} (s : Fin n → ℝ) (A : Skew s) (u v : Model n) :
    (∑ i, s i * (A.val *ᵥ u) i * v i) + (∑ i, s i * u i * (A.val *ᵥ v) i) = 0 := by
  classical
  have eq (i j : Fin n) : s i * A.val i j * u j * v i +
      s j * A.val j i * u j * v i = 0 := by
    have h := (mem_skew A.val).mp A.prop i j
    linear_combination (u j * v i) * h
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j ↦ s i * u i * (A.val i j * v j)), ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  linear_combination eq i j

noncomputable section

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

set_option maxHeartbeats 1800000 in
private theorem flat_frame_gap
    (g : PseudoRiemannianMetric n M p q) (x : M) (hn : 3 ≤ n)
    (s : Fin n → ℝ) (hs : ∀ i, s i * s i = 1) (D : completeSpan g →ₗ[ℝ] Skew s)
    (f : Skew s →ₗ[ℝ] ℝ) (hf : f ≠ 0) (hfker : LinearMap.ker f = LinearMap.range D)
    (T : Model n →ₗ[ℝ] completeSpan g) (hD : ∀ v, D (T v) = 0)
    (hbr : ∀ X v y, VectorField.mlieBracket 𝓘(ℝ, Model n) X.val.val (T v).val.val y =
      (T ((D X).val *ᵥ v)).val.val y)
    (hgram : ∀ y i j, g.form y ((T (Pi.single i 1)).val.val y) ((T (Pi.single j 1)).val.val y) =
      Matrix.diagonal s i j) : False := by
  let V : Model n →ₗ[ℝ] SmoothVectorField n M :=
    (killingFields g).subtype.comp ((completeSpan g).subtype.comp T)
  obtain ⟨U, hU, hU0, hUd⟩ := flat_frame_coordinates g x hn s hs D f hfker T hD hbr hgram
  have hbij (y : M) := frameEval_bijective g V s hs hgram y
  have hcomp (v : Model n) : IsCompleteField (V v) := completeSpan_complete g (T v)
  have hcomm (u v : Model n) (y : M) : VectorField.mlieBracket 𝓘(ℝ, Model n) (V u) (V v) y = 0 := by
    change VectorField.mlieBracket 𝓘(ℝ, Model n) (T u).val.val (T v).val.val y = 0
    rw [hbr, hD, ZeroMemClass.coe_zero, Matrix.zero_mulVec, map_zero]
    rfl
  apply hf
  ext A
  change f A = 0
  let B : Model n →L[ℝ] Model n := (-A.val.mulVecLin).toContinuousLinearMap
  let F : M → Model n := B ∘ U
  have hF : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ F := B.contDiff.contMDiff.comp hU
  let X := frameField V F hF
  have hBV (v : Model n) : B v = -(A.val *ᵥ v) := rfl
  have hXbr (y : M) (v : Model n) :
      VectorField.mlieBracket 𝓘(ℝ, Model n) X (V v) y = V (A.val *ᵥ v) y := by
    have hF' := (B.hasFDerivAt.hasMFDerivAt (x := U y)).comp y
      (hU.mdifferentiableAt (by simp)).hasMFDerivAt
    have hder := DFunLike.congr_fun hF'.mfderiv (V v y)
    change (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) F y (V v y) : Model n) =
      B (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) U y ((T v).val.val y)) at hder
    rw [hUd, hBV] at hder
    have HH := frameField_bracket_right V F hF (V v) 0
      (fun u z ↦ by
        rw [LinearMap.zero_apply, map_zero]
        exact (hcomm v u z).trans (show (0 : TangentSpace 𝓘(ℝ, Model n) z) =
          (0 : SmoothVectorField n M) z from rfl)) y
    rw [VectorField.mlieBracket_swap, Pi.neg_apply]
    change -VectorField.mlieBracket 𝓘(ℝ, Model n) (V v) (frameField V F hF) y = _
    rw [HH, hder, LinearMap.zero_apply, add_zero, map_neg]
    exact neg_neg _
  have hX : X ∈ killingFields g := by
    apply killing_of_frame g V X (fun y ↦ (hbij y).2)
    intro y u v
    have hc : (fun z ↦ g.form z (V u z) (V v z)) = fun _ : M ↦ ∑ i, s i * u i * v i :=
      funext fun z ↦ frame_gram g V s hgram z u v
    unfold metricLieDerivative
    change (show ℝ from mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ)
        (fun z ↦ g.form z (V u z) (V v z)) y (X y)) - _ - _ = 0
    let E (f : M → ℝ) : ℝ := mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) f y (X y)
    change E (fun z ↦ g.form z (V u z) (V v z)) - _ - _ = 0
    have hz : E (fun _ : M ↦ ∑ i, s i * u i * v i) = 0 :=
      (DFunLike.congr_fun (mfderiv_const (I := 𝓘(ℝ, Model n)) (I' := 𝓘(ℝ, ℝ))
        (x := y) (c := ∑ i, s i * u i * v i)) (X y)).trans rfl
    rw [(congrArg E hc).trans hz, hXbr, hXbr, frame_gram g V s hgram, frame_gram g V s hgram]
    linarith only [skew_gram_sum s A u v]
  have hCX : IsCompleteField X :=
    linear_frame_motion_complete V hcomp hcomm U (hU.mdifferentiable (by simp))
      hUd B X (frameField_apply V F hF)
  let Y : completeSpan g := ⟨⟨X, hX⟩, Submodule.subset_span hCX⟩
  have heq (v : Model n) : A.val *ᵥ v = (D Y).val *ᵥ v := by
    apply (hbij x).1
    change V (A.val *ᵥ v) x = V ((D Y).val *ᵥ v) x
    rw [← hXbr x v]
    exact hbr Y v x
  have hA : A = D Y := by
    apply Subtype.ext
    ext i j
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun (heq (Pi.single j 1)) i
  apply LinearMap.mem_ker.mp
  rw [hfker]
  exact ⟨Y, hA.symm⟩

private theorem flat_range_functional
    (g : PseudoRiemannianMetric n M p q) (x : M) (hn : 3 ≤ n)
    (hd : Module.finrank ℝ (completeSpan g) = n * (n + 1) / 2 - 1)
    (s : Fin n → ℝ) (hs : ∀ i, s i * s i = 1) (D : completeSpan g →ₗ[ℝ] Skew s)
    (ev : completeSpan g →ₗ[ℝ] Model n) (hJ : Function.Injective (D.prod ev))
    (hTranslation : ∀ v : Model n, ∃ T : completeSpan g, D T = 0 ∧ ev T = v) :
    ∃ f : Skew s →ₗ[ℝ] ℝ, f ≠ 0 ∧ LinearMap.ker f = LinearMap.range D := by
  letI := killingFields_finite g x
  letI : Module.Finite ℝ (Skew s) :=
    Module.Finite.of_injective skewIncl fun _ _ h ↦ Subtype.ext h
  let E := ev.comp (LinearMap.ker D).subtype
  have hi : Function.Injective E := by
    intro a b h
    apply Subtype.ext
    apply hJ
    exact Prod.ext ((LinearMap.mem_ker.mp a.prop).trans (LinearMap.mem_ker.mp b.prop).symm) h
  have hs' : Function.Surjective E := by
    intro v
    obtain ⟨T, hT, h⟩ := hTranslation v
    exact ⟨⟨T, LinearMap.mem_ker.mpr hT⟩, h⟩
  have hker : Module.finrank ℝ (LinearMap.ker D) = n := by
    rw [(LinearEquiv.ofBijective E ⟨hi, hs'⟩).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hr := D.finrank_range_add_finrank_ker
  rw [hker, hd] at hr
  have ht := (LinearMap.range D).finrank_quotient_add_finrank
  rw [finrank_skew _ hs, Fintype.card_fin] at ht
  apply quotient_line_functional
  have he : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hchoose := Nat.choose_two_right (n + 1)
  rw [Nat.add_sub_cancel, Nat.mul_comm (n + 1) n] at hchoose
  rw [← hchoose, he] at hr
  have hp : 0 < n.choose 2 := Nat.choose_pos (by omega)
  omega

end

noncomputable section

private def signedCrossMatrix (s : Fin 3 → ℝ) (u : Model 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -(s 0 * u 2), s 0 * u 1;
    s 1 * u 2, 0, -(s 1 * u 0);
    -(s 2 * u 1), s 2 * u 0, 0]

private theorem signedCrossMatrix_skew (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1)
    (u : Model 3) : signedCrossMatrix s u ∈ Skew s := by
  rw [mem_skew]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [signedCrossMatrix, mul_neg, ← mul_assoc, hs]

private def signedAxial (s : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : Model 3 :=
  ![s 2 * A 2 1, s 0 * A 0 2, s 1 * A 1 0]

private theorem signedAxial_crossMatrix (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1)
    (u : Model 3) : signedAxial s (signedCrossMatrix s u) = u := by
  ext i
  fin_cases i <;> simp [signedAxial, signedCrossMatrix, ← mul_assoc, hs]

private theorem signedCrossMatrix_axial (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1)
    (A : Skew s) : signedCrossMatrix s (signedAxial s A.val) = A.val := by
  have h := (mem_skew _).mp A.prop
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [signedAxial, signedCrossMatrix, ← mul_assoc, hs]
  · have hh := h 0 0
    have ht := hs 0
    linear_combination -(s 0 / 2) * hh + A.val 0 0 * ht
  · linear_combination -(s 0) * h 0 1 + A.val 0 1 * hs 0
  · have hh := h 1 1
    have ht := hs 1
    linear_combination -(s 1 / 2) * hh + A.val 1 1 * ht
  · linear_combination -(s 1) * h 1 2 + A.val 1 2 * hs 1
  · linear_combination -(s 2) * h 2 0 + A.val 2 0 * hs 2
  · have hh := h 2 2
    have ht := hs 2
    linear_combination -(s 2 / 2) * hh + A.val 2 2 * ht

private def signedCrossEquiv (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1) :
    Model 3 ≃ₗ[ℝ] Skew s where
  toFun u := ⟨signedCrossMatrix s u, signedCrossMatrix_skew s hs u⟩
  invFun A := signedAxial s A.val
  left_inv := signedAxial_crossMatrix s hs
  right_inv A := Subtype.ext (signedCrossMatrix_axial s hs A)
  map_add' u v := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [signedCrossMatrix, mul_add] <;> ring
  map_smul' c u := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [signedCrossMatrix] <;> ring

private def signedCross (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1) :
    Model 3 →ₗ[ℝ] Model 3 →ₗ[ℝ] Model 3 :=
  Matrix.toLin'.toLinearMap.comp (skewIncl.comp (signedCrossEquiv s hs).toLinearMap)

private theorem signedCross_action (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1)
    (u v : Model 3) : signedCross s hs u v = signedCrossMatrix s u *ᵥ v := rfl

private theorem signedCross_self (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1)
    (u : Model 3) : signedCross s hs u u = 0 := by
  ext i
  rw [signedCross_action]
  fin_cases i <;> simp [signedCrossMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private theorem signedCross_perfect (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1)
    (f : Model 3 →ₗ[ℝ] ℝ) (hf : ∀ u v, f (signedCross s hs u v) = 0) : f = 0 := by
  let b := Pi.basisFun ℝ (Fin 3)
  apply b.ext
  intro i
  have hb (i : Fin 3) : b i = Pi.single i 1 := Pi.basisFun_apply _ _ _
  rw [hb]
  have hcoord (i : Fin 3) : ∃ j k : Fin 3,
      signedCross s hs (Pi.single j 1) (Pi.single k 1) = s i • Pi.single i 1 := by
    fin_cases i
    · refine ⟨1, 2, ?_⟩
      ext j
      fin_cases j <;> simp [signedCross_action, signedCrossMatrix, Matrix.mulVec_single_one,
        Matrix.col_apply, Pi.single_apply]
    · refine ⟨2, 0, ?_⟩
      ext j
      fin_cases j <;> simp [signedCross_action, signedCrossMatrix, Matrix.mulVec_single_one,
        Matrix.col_apply, Pi.single_apply]
    · refine ⟨0, 1, ?_⟩
      ext j
      fin_cases j <;> simp [signedCross_action, signedCrossMatrix, Matrix.mulVec_single_one,
        Matrix.col_apply, Pi.single_apply]
  obtain ⟨j, k, hk⟩ := hcoord i
  have H := hf (Pi.single j 1) (Pi.single k 1)
  rw [hk, map_smul, smul_eq_mul] at H
  exact (mul_eq_zero.mp H).resolve_left (fun hz ↦ by simpa [hz] using hs i)

private theorem signedCross_commutator (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1)
    (u v : Model 3) :
    signedCrossMatrix s (signedCross s hs u v) =
      signedCrossMatrix s u * signedCrossMatrix s v -
        signedCrossMatrix s v * signedCrossMatrix s u := by
  rw [signedCross_action]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [signedCrossMatrix, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem signedCross_curvature (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1)
    (u v : Model 3) (i j : Fin 3) :
    signedCrossMatrix s (signedCross s hs u v) i j =
      (s 0 * s 1 * s 2) * s j * (v i * u j - u i * v j) := by
  rw [signedCross_action]
  fin_cases i <;> fin_cases j <;>
    simp [signedCrossMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring_nf <;>
    simp [pow_two, hs] <;> ring

end

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem split_product_hyperplane
    (B : V →ₗ[ℝ] V →ₗ[ℝ] V) (hB : ∀ u, B u u = 0)
    (hperfect : ∀ F : V →ₗ[ℝ] ℝ, (∀ u v, F (B u v) = 0) → F = 0)
    (f : (V × V) →ₗ[ℝ] ℝ)
    (hf : ∀ u v : V × V, f u = 0 → f v = 0 →
      f (B u.1 v.1, B u.2 v.2) = 0) :
    f.comp (LinearMap.inl ℝ V V) = 0 ∨ f.comp (LinearMap.inr ℝ V V) = 0 := by
  let f₁ := f.comp (LinearMap.inl ℝ V V)
  let f₂ := f.comp (LinearMap.inr ℝ V V)
  have hsum (u v : V) : f (u, v) = f₁ u + f₂ v := by
    change f (u, v) = f (u, 0) + f (0, v)
    rw [← map_add]
    congr 1
    simp
  change f₁ = 0 ∨ f₂ = 0
  by_cases h₂ : f₂ = 0
  · exact Or.inr h₂
  left
  have hs : Function.Surjective f₂ := LinearMap.surjective_of_ne_zero h₂
  have hi (u v : V) (hu : f₁ u = 0) : f₁ (B u v) = 0 := by
    obtain ⟨w, hw⟩ := hs (-f₁ v)
    have H := hf (u, 0) (v, w) (by simp [hsum, hu]) (by simp [hsum, hw])
    change f (B u v, B 0 w) = 0 at H
    simpa only [hsum, map_zero, LinearMap.zero_apply, add_zero] using H
  have ha (u v : V) : B u v = -B v u := by
    have H := hB (u + v)
    simp only [map_add, LinearMap.add_apply, hB, zero_add, add_zero] at H
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans H)
  by_contra h₁
  obtain ⟨t, ht⟩ := LinearMap.surjective_of_ne_zero h₁ (1 : ℝ)
  apply h₁
  apply hperfect
  intro u v
  have hv : f₁ (v - f₁ v • t) = 0 := by simp [ht]
  have hu : f₁ (u - f₁ u • t) = 0 := by simp [ht]
  have H := hi _ v hu
  have J := hi _ t hv
  rw [ha (v - f₁ v • t) t, map_neg, neg_eq_zero] at J
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    hB, smul_zero, sub_zero] at H J
  rw [J, smul_zero, sub_zero] at H
  exact H

end

noncomputable section

private theorem signedCross_swap (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1)
    (u v : Model 3) : signedCross s hs v u = -signedCross s hs u v := by
  have H := signedCross_self s hs (u + v)
  simp only [map_add, LinearMap.add_apply, signedCross_self, zero_add, add_zero] at H
  exact eq_neg_of_add_eq_zero_left H

private def splitJet {W : Type*} [AddCommGroup W] [Module ℝ W]
    (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1)
    (D : W →ₗ[ℝ] Skew s) (ev : W →ₗ[ℝ] Model 3) (r : ℝ) : W →ₗ[ℝ] Model 3 :=
  (signedCrossEquiv s hs).symm.toLinearMap.comp D + r • ev

private theorem signedCrossEquiv_apply (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1)
    (u : Model 3) : (signedCrossEquiv s hs u).val = signedCrossMatrix s u := rfl

private theorem splitJet_bracket {W : Type*} [AddCommGroup W] [Module ℝ W]
    (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1)
    (D : W →ₗ[ℝ] Skew s) (ev : W →ₗ[ℝ] Model 3) (r κ : ℝ)
    (hκ : κ = (s 0 * s 1 * s 2) * (r * r))
    (X Y Z : W)
    (hV : ev Z = (D X).val *ᵥ ev Y - (D Y).val *ᵥ ev X)
    (hD : ∀ i j, (D Z).val i j = ((D X).val * (D Y).val - (D Y).val * (D X).val) i j +
        κ * s j * (ev Y i * ev X j - ev X i * ev Y j)) :
    splitJet s hs D ev r Z = signedCross s hs (splitJet s hs D ev r X) (splitJet s hs D ev r Y) := by
  let E := signedCrossEquiv s hs
  let B := signedCross s hs
  have hM (a : W) : signedCrossMatrix s (E.symm (D a)) = (D a).val := by
    rw [← signedCrossEquiv_apply s hs, show signedCrossEquiv s hs = E from rfl,
      LinearEquiv.apply_symm_apply]
  have hV' : ev Z = B (E.symm (D X)) (ev Y) + B (ev X) (E.symm (D Y)) := by
    rw [hV, ← hM X, ← hM Y, ← signedCross_action s hs, ← signedCross_action s hs]
    change B (E.symm (D X)) (ev Y) - signedCross s hs (E.symm (D Y)) (ev X) = _
    rw [signedCross_swap s hs (ev X) (E.symm (D Y)), sub_neg_eq_add]
  have hD' : E.symm (D Z) = B (E.symm (D X)) (E.symm (D Y)) +
      (r * r) • B (ev X) (ev Y) := by
    apply E.injective
    simp only [LinearEquiv.apply_symm_apply, map_add, map_smul]
    apply Subtype.ext
    ext i j
    change (D Z).val i j =
      (signedCrossMatrix s (B (E.symm (D X)) (E.symm (D Y))) +
        (r * r) • signedCrossMatrix s (B (ev X) (ev Y))) i j
    rw [Matrix.add_apply, Matrix.smul_apply]
    change _ = signedCrossMatrix s (signedCross s hs (E.symm (D X)) (E.symm (D Y))) i j +
      (r * r) * signedCrossMatrix s (signedCross s hs (ev X) (ev Y)) i j
    rw [signedCross_commutator s hs, hM X, hM Y, signedCross_curvature s hs, hD, hκ]
    ring
  change E.symm (D Z) + r • ev Z =
    B (E.symm (D X) + r • ev X) (E.symm (D Y) + r • ev Y)
  rw [hD', hV']
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul]
  abel

private theorem splitJet_pair_injective {W : Type*} [AddCommGroup W] [Module ℝ W]
    (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1)
    (D : W →ₗ[ℝ] Skew s) (ev : W →ₗ[ℝ] Model 3) (r : ℝ) (hr : r ≠ 0)
    (hJ : Function.Injective (D.prod ev)) :
    Function.Injective ((splitJet s hs D ev r).prod (splitJet s hs D ev (-r))) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro X h
  let E := signedCrossEquiv s hs
  have h₁ : E.symm (D X) + r • ev X = 0 := congrArg Prod.fst h
  have h₂ : E.symm (D X) + (-r) • ev X = 0 := congrArg Prod.snd h
  rw [neg_smul, ← sub_eq_add_neg] at h₂
  have h₃ : E.symm (D X) = r • ev X := sub_eq_zero.mp h₂
  rw [h₃, ← add_smul] at h₁
  have hv : ev X = 0 := (smul_eq_zero.mp h₁).resolve_left (by
    intro hh
    apply hr
    linarith)
  rw [hv, smul_zero] at h₃
  have hd : D X = 0 := E.symm.map_eq_zero_iff.mp h₃
  exact (LinearMap.ker_eq_bot'.mp (LinearMap.ker_eq_bot.mpr hJ)) X (Prod.ext hd hv)

end

noncomputable section

private theorem splitJet_full_factor {W : Type*} [AddCommGroup W] [Module ℝ W]
    (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1)
    (D : W →ₗ[ℝ] Skew s) (ev : W →ₗ[ℝ] Model 3) (r κ : ℝ)
    (hr : r ≠ 0) (hκ : κ = (s 0 * s 1 * s 2) * (r * r))
    (hd : Module.finrank ℝ W = 5)
    (hJ : Function.Injective (D.prod ev))
    (hb : ∀ X Y : W, ∃ Z : W,
      ev Z = (D X).val *ᵥ ev Y - (D Y).val *ᵥ ev X ∧
      ∀ i j, (D Z).val i j = ((D X).val * (D Y).val - (D Y).val * (D X).val) i j +
          κ * s j * (ev Y i * ev X j - ev X i * ev Y j)) :
    ∃ a : ℝ, a ≠ 0 ∧ a * a = r * r ∧
      ∀ v : Model 3, ∃ X : W, splitJet s hs D ev a X = v ∧ splitJet s hs D ev (-a) X = 0 := by
  let P := splitJet s hs D ev r
  let Q := splitJet s hs D ev (-r)
  let J := P.prod Q
  let K := LinearMap.range J
  have hinj : Function.Injective J := splitJet_pair_injective s hs D ev r hr hJ
  have hdim : Module.finrank ℝ K = 5 :=
    (LinearEquiv.ofInjective J hinj).finrank_eq.symm.trans hd
  have hquot := K.finrank_quotient_add_finrank
  rw [hdim, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] at hquot
  obtain ⟨f, _, hf⟩ := quotient_line_functional K (by omega)
  have hκ' : κ = (s 0 * s 1 * s 2) * ((-r) * (-r)) := by rw [neg_mul_neg, hκ]
  have hcl (u v : Model 3 × Model 3) (hu : f u = 0) (hv : f v = 0) :
      f (signedCross s hs u.1 v.1, signedCross s hs u.2 v.2) = 0 := by
    have hu' : u ∈ K := hf ▸ LinearMap.mem_ker.mpr hu
    have hv' : v ∈ K := hf ▸ LinearMap.mem_ker.mpr hv
    obtain ⟨X, rfl⟩ := hu'
    obtain ⟨Y, rfl⟩ := hv'
    obtain ⟨Z, hV, hD⟩ := hb X Y
    apply LinearMap.mem_ker.mp
    rw [hf]
    exact ⟨Z, Prod.ext (splitJet_bracket s hs D ev r κ hκ X Y Z hV hD)
      (splitJet_bracket s hs D ev (-r) κ hκ' X Y Z hV hD)⟩
  rcases split_product_hyperplane (signedCross s hs) (signedCross_self s hs)
      (signedCross_perfect s hs) f hcl with h | h
  · refine ⟨r, hr, rfl, fun v ↦ ?_⟩
    have hm : (v, 0) ∈ K := by
      rw [← hf]
      exact LinearMap.mem_ker.mpr (DFunLike.congr_fun h v)
    obtain ⟨X, hX⟩ := hm
    exact ⟨X, congrArg Prod.fst hX, congrArg Prod.snd hX⟩
  · refine ⟨-r, neg_ne_zero.mpr hr, neg_mul_neg r r, fun v ↦ ?_⟩
    have hm : (0, v) ∈ K := by
      rw [← hf]
      exact LinearMap.mem_ker.mpr (DFunLike.congr_fun h v)
    obtain ⟨X, hX⟩ := hm
    refine ⟨X, congrArg Prod.snd hX, ?_⟩
    rw [neg_neg]
    exact congrArg Prod.fst hX

private theorem splitJet_lift_frame {W : Type*} [AddCommGroup W] [Module ℝ W]
    (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1)
    (D : W →ₗ[ℝ] Skew s) (ev : W →ₗ[ℝ] Model 3) (r : ℝ) (hr : r ≠ 0)
    (hJ : Function.Injective (D.prod ev))
    (hF : ∀ v : Model 3, ∃ X : W, splitJet s hs D ev r X = v ∧
      splitJet s hs D ev (-r) X = 0) :
    ∃ T : Model 3 →ₗ[ℝ] W, (∀ v, ev (T v) = v) ∧
      (∀ v, splitJet s hs D ev r (T v) = (r + r) • v) ∧
      (∀ v, splitJet s hs D ev (-r) (T v) = 0) := by
  let P := splitJet s hs D ev r
  let Q := splitJet s hs D ev (-r)
  let J := P.prod Q
  let A := LinearEquiv.ofInjective J (splitJet_pair_injective s hs D ev r hr hJ)
  let L : Model 3 →ₗ[ℝ] LinearMap.range J :=
    ((r + r) • LinearMap.inl ℝ (Model 3) (Model 3)).codRestrict _ (by
      intro v
      obtain ⟨X, hP, hQ⟩ := hF ((r + r) • v)
      exact ⟨X, Prod.ext hP (hQ.trans (smul_zero _).symm)⟩)
  let T := A.symm.toLinearMap.comp L
  have hT (v : Model 3) : J (T v) = (r + r) • (v, (0 : Model 3)) :=
    congrArg Subtype.val (A.apply_symm_apply (L v))
  have hp (v : Model 3) : P (T v) = (r + r) • v := congrArg Prod.fst (hT v)
  have hq (v : Model 3) : Q (T v) = 0 := (congrArg Prod.snd (hT v)).trans (smul_zero _)
  refine ⟨T, fun v ↦ ?_, hp, hq⟩
  let E := signedCrossEquiv s hs
  have h₁ : E.symm (D (T v)) + r • ev (T v) = (r + r) • v := hp v
  have h₂ : E.symm (D (T v)) + (-r) • ev (T v) = 0 := hq v
  rw [neg_smul, ← sub_eq_add_neg] at h₂
  rw [sub_eq_zero.mp h₂, ← add_smul] at h₁
  have H : (r + r) • (ev (T v) - v) = 0 := by rw [smul_sub, h₁, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp H).resolve_left (by
    intro hh
    apply hr
    linarith))

end

noncomputable section

variable {p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model 3) M] [IsManifold 𝓘(ℝ, Model 3) ∞ M]

set_option maxHeartbeats 1100000 in
private theorem split_translation_frame
    (g : PseudoRiemannianMetric 3 M p q) (x : M)
    (hW : ∀ y, Function.Surjective ((centerValue g y).comp (completeSpan g).subtype))
    (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1) (e : Model 3 ≃ₗ[ℝ] Model 3)
    (D : completeSpan g →ₗ[ℝ] Skew s) (r κ : ℝ) (hr : r ≠ 0)
    (hκ : κ = (s 0 * s 1 * s 2) * (r * r))
    (hd : Module.finrank ℝ (completeSpan g) = 5)
    (he : ∀ u v, coordinateMetric x g (centerInChart x) u v = ∑ i, s i * e u i * e v i)
    (hJ : Function.Injective (D.prod (e.toLinearMap.comp ((centerValue g x).comp (completeSpan g).subtype))))
    (hb : let ev := e.toLinearMap.comp ((centerValue g x).comp (completeSpan g).subtype)
      ∀ X Y : completeSpan g, ∃ Z : completeSpan g,
        (∀ y, Z.val.val y = VectorField.mlieBracket 𝓘(ℝ, Model 3) X.val.val Y.val.val y) ∧
        ev Z = (D X).val *ᵥ ev Y - (D Y).val *ᵥ ev X ∧
        ∀ i j, (D Z).val i j = ((D X).val * (D Y).val - (D Y).val * (D X).val) i j +
          κ * s j * (ev Y i * ev X j - ev X i * ev Y j)) :
    ∃ (a : ℝ) (T : Model 3 →ₗ[ℝ] completeSpan g) (P : completeSpan g →ₗ[ℝ] Model 3),
      a ≠ 0 ∧
      (∀ v, e (centerValue g x (T v).val) = v) ∧ (∀ v, P (T v) = (a + a) • v) ∧
      Module.finrank ℝ P.ker = 2 ∧
      (∀ X v y, VectorField.mlieBracket 𝓘(ℝ, Model 3) X.val.val (T v).val.val y =
        (T (signedCross s hs (P X) v)).val.val y) ∧
      (∀ y i j, g.form y ((T (Pi.single i 1)).val.val y) ((T (Pi.single j 1)).val.val y) =
        Matrix.diagonal s i j) ∧
      (∀ X Y Z : completeSpan g, (∀ y, Z.val.val y =
        VectorField.mlieBracket 𝓘(ℝ, Model 3) X.val.val Y.val.val y) →
          P Z = signedCross s hs (P X) (P Y)) ∧
      P = splitJet s hs D (e.toLinearMap.comp ((centerValue g x).comp (completeSpan g).subtype)) a := by
  classical
  letI := killingFields_finite g x
  let ev := e.toLinearMap.comp ((centerValue g x).comp (completeSpan g).subtype)
  obtain ⟨a, ha, ha2, hF⟩ := splitJet_full_factor s hs D ev r κ hr hκ hd hJ
    (fun X Y ↦ by obtain ⟨Z, _, hZ⟩ := hb X Y; exact ⟨Z, hZ⟩)
  let P := splitJet s hs D ev a
  let Q := splitJet s hs D ev (-a)
  obtain ⟨T, hET, hPT, hQT⟩ := splitJet_lift_frame s hs D ev a ha hJ hF
  have hp : Function.Surjective P := fun v ↦ by
    obtain ⟨X, hX, _⟩ := hF v
    exact ⟨X, hX⟩
  have hp' : Module.finrank ℝ P.ker = 2 := by
    have H := P.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hp, finrank_top, Module.finrank_pi, Fintype.card_fin, hd] at H
    omega
  have hκa : κ = (s 0 * s 1 * s 2) * (a * a) := by rw [ha2, hκ]
  have hκb : κ = (s 0 * s 1 * s 2) * ((-a) * (-a)) := by rw [neg_mul_neg, hκa]
  have hXT (X : completeSpan g) (v : Model 3) (y : M) :
      VectorField.mlieBracket 𝓘(ℝ, Model 3) X.val.val (T v).val.val y =
        (T (signedCross s hs (P X) v)).val.val y := by
    obtain ⟨Z, hZ, hV, hD⟩ := hb X (T v)
    have hP := splitJet_bracket s hs D ev a κ hκa X (T v) Z hV hD
    have hQ := splitJet_bracket s hs D ev (-a) κ hκb X (T v) Z hV hD
    have hZ' : Z = T (signedCross s hs (P X) v) := by
      apply splitJet_pair_injective s hs D ev a ha hJ
      apply Prod.ext
      · change P Z = P (T (signedCross s hs (P X) v))
        change P Z = signedCross s hs (P X) (P (T v)) at hP
        rw [hP, hPT, hPT, map_smul]
      · change Q Z = Q (T (signedCross s hs (P X) v))
        change Q Z = signedCross s hs (Q X) (Q (T v)) at hQ
        rw [hQ, hQT, hQT, map_zero]
    rw [← hZ', hZ]
  refine ⟨a, T, P, ha, hET, hPT, hp', hXT, ?_, ?_, rfl⟩
  · let U := (killingFields g).subtype.comp ((completeSpan g).subtype.comp T)
    let A := (signedCrossEquiv s hs).toLinearMap.comp P
    apply metric_frame_constant g (completeSpan g) hW U s A hXT x
    intro i j
    have hVi (i : Fin 3) : coordinateField x (T (Pi.single i 1)).val.val (centerInChart x) =
        e.symm (Pi.single i 1) := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact hET (Pi.single i 1)
    have H := coordinateMetric_contract (mem_extChartAt_target x) g
      (T (Pi.single i 1)).val.val (T (Pi.single j 1)).val.val
    rw [(coord (n := 3) x).left_inv (mem_extChartAt_source x), hVi, hVi, he,
      e.apply_symm_apply, e.apply_symm_apply] at H
    change g.form x ((T (Pi.single i 1)).val.val x) ((T (Pi.single j 1)).val.val x) = _
    rw [← H]
    by_cases hij : i = j
    · subst j
      simp [Pi.single_apply, Matrix.diagonal_apply, mul_ite, ite_mul]
    · simp [Pi.single_apply, Matrix.diagonal_apply, hij, mul_ite, ite_mul, Ne.symm hij]
  · intro X Y Z hZ
    obtain ⟨Z', hZ', hV, hD⟩ := hb X Y
    have heq : Z = Z' := by
      apply Subtype.ext
      apply Subtype.ext
      ext y : 1
      exact (hZ y).trans (hZ' y).symm
    rw [heq]
    exact splitJet_bracket s hs D ev a κ hκa X Y Z' hV hD

end

noncomputable section

private def signedGram {n : ℕ} (s : Fin n → ℝ) : Model n →ₗ[ℝ] Model n →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ ∑ i, s i * u i * v i
      map_add' := fun v w ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        apply Finset.sum_congr rfl
        intro i _
        ring }
  map_add' u v := by
    apply LinearMap.ext
    intro w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, mul_add, add_mul,
      Finset.sum_add_distrib, LinearMap.add_apply]
  map_smul' a u := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      RingHom.id_apply, LinearMap.smul_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem signedGram_apply {n : ℕ} (s : Fin n → ℝ) (u v : Model n) :
    signedGram s u v = ∑ i, s i * u i * v i := rfl

private theorem signedGram_comm {n : ℕ} (s : Fin n → ℝ) (u v : Model n) :
    signedGram s u v = signedGram s v u := by
  simp only [signedGram_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem signedGram_nondegenerate {n : ℕ} (s : Fin n → ℝ)
    (hs : ∀ i, s i * s i = 1) : Function.Injective (signedGram s) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  funext i
  have H := DFunLike.congr_fun hu (Pi.single i (1 : ℝ))
  simp only [signedGram_apply, LinearMap.zero_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at H
  have H' := congrArg (fun z : ℝ ↦ s i * z) H
  change u i = (0 : ℝ)
  simpa only [mul_zero, ← mul_assoc, hs, one_mul] using H'

private theorem signedCross_orthogonal (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1)
    (u v : Model 3) :
    signedGram s (signedCross s hs u v) u = 0 ∧
      signedGram s (signedCross s hs u v) v = 0 := by
  simp only [signedGram_apply, signedCross_action, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp [signedCrossMatrix, mul_neg, ← mul_assoc, hs] <;> constructor <;>
    ring_nf <;> simp [pow_two, hs] <;> ring

private theorem signedCross_eq_zero_imp (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1)
    (u v : Model 3) (hu : u ≠ 0) (h : signedCross s hs u v = 0) :
    ∃ a : ℝ, v = a • u := by
  have hminor (i j : Fin 3) : u i * v j = u j * v i := by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    change _ = (0 : ℝ) at h0 h1 h2
    simp only [signedCross_action, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
    simp [signedCrossMatrix] at h0 h1 h2
    have H0 := congrArg (fun a : ℝ ↦ s 0 * a) h0
    have H1 := congrArg (fun a : ℝ ↦ s 1 * a) h1
    have H2 := congrArg (fun a : ℝ ↦ s 2 * a) h2
    fin_cases i <;> fin_cases j <;> try rfl
    · change u 0 * v 1 = u 1 * v 0
      linear_combination H2 + (u 1 * v 0 - u 0 * v 1) * hs 2
    · change u 0 * v 2 = u 2 * v 0
      linear_combination -H1 - (u 0 * v 2 - u 2 * v 0) * hs 1
    · change u 1 * v 0 = u 0 * v 1
      linear_combination -H2 - (u 1 * v 0 - u 0 * v 1) * hs 2
    · change u 1 * v 2 = u 2 * v 1
      linear_combination H0 + (u 2 * v 1 - u 1 * v 2) * hs 0
    · change u 2 * v 0 = u 0 * v 2
      linear_combination H1 + (u 0 * v 2 - u 2 * v 0) * hs 1
    · change u 2 * v 1 = u 1 * v 2
      linear_combination -H0 - (u 2 * v 1 - u 1 * v 2) * hs 0
  have hu' : ∃ i, u i ≠ 0 := by
    contrapose! hu
    funext i
    exact hu i
  obtain ⟨i, hi⟩ := hu'
  refine ⟨v i / u i, ?_⟩
  funext j
  change v j = v i / u i * u j
  rw [div_mul_eq_mul_div, eq_div_iff hi]
  linear_combination hminor i j

private theorem signedGram_three_injective (s : Fin 3 → ℝ)
    (p q f : Model 3) (hp : signedGram s p p ≠ 0)
    (hpq : signedGram s p q = 0) (hpf : signedGram s p f = 0)
    (hq : signedGram s q q = 0) (hqf : signedGram s q f = 1)
    (hf : signedGram s f f = 0) :
    Function.Injective ((signedGram s p).prod ((signedGram s q).prod (signedGram s f))) := by
  let G := (signedGram s p).prod ((signedGram s q).prod (signedGram s f))
  change Function.Injective G
  have hS : Function.Surjective G := by
    rintro ⟨a,b,c⟩
    refine ⟨(a / signedGram s p p) • p + b • f + c • q, ?_⟩
    have hqp := (signedGram_comm s q p).trans hpq
    have hfp := (signedGram_comm s f p).trans hpf
    have hfq := (signedGram_comm s f q).trans hqf
    apply Prod.ext
    · change signedGram s p ((a / signedGram s p p) • p + b • f + c • q) = a
      simp [hpf, hpq, div_mul_cancel₀ _ hp]
    · apply Prod.ext
      · change signedGram s q ((a / signedGram s p p) • p + b • f + c • q) = b
        simp [hqp, hqf, hq]
      · change signedGram s f ((a / signedGram s p p) • p + b • f + c • q) = c
        simp [hfp, hfq, hf]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := G) ?_).mpr hS
  simp [Module.finrank_pi, Module.finrank_prod]

end

noncomputable section

private theorem signedCross_plane (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1)
    (L : Submodule ℝ (Model 3)) (hd : Module.finrank ℝ L = 2)
    (hL : ∀ u ∈ L, ∀ v ∈ L, signedCross s hs u v ∈ L) :
    ∃ p ∈ L, ∃ q ∈ L, signedGram s p p ≠ 0 ∧ q ≠ 0 ∧
      ∀ w ∈ L, signedGram s q w = 0 := by
  let b := Module.finBasisOfFinrankEq ℝ L hd
  let u := (b 0).val
  let v := (b 1).val
  have hind : LinearIndependent ℝ (fun i ↦ (b i).val) :=
    b.linearIndependent.map' L.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hi : LinearIndependent ℝ ![u, v] := by
    convert hind using 1
    funext i
    fin_cases i <;> rfl
  have hu : u ≠ 0 := hi.ne_zero 0
  let q := signedCross s hs u v
  have hq : q ∈ L := hL u (b 0).prop v (b 1).prop
  have hq0 : q ≠ 0 := by
    intro hz
    obtain ⟨a, ha⟩ := signedCross_eq_zero_imp s hs u v hu hz
    have H : a • u + (-1 : ℝ) • v = 0 := by rw [← ha, neg_one_smul, add_neg_cancel]
    have := (LinearIndependent.pair_iff.mp hi a (-1) H).2
    norm_num at this
  have hqL (w : Model 3) (hw : w ∈ L) : signedGram s q w = 0 := by
    have H := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩).symm
    rw [Fin.sum_univ_two] at H
    change w = (b.repr ⟨w, hw⟩ 0) • u + (b.repr ⟨w, hw⟩ 1) • v at H
    rw [H, map_add, map_smul, map_smul, (signedCross_orthogonal s hs u v).1,
      (signedCross_orthogonal s hs u v).2, smul_zero, smul_zero, add_zero]
  suffices h : ∃ p ∈ L, signedGram s p p ≠ 0 by
    obtain ⟨p, hp, hp'⟩ := h
    exact ⟨p, hp, q, hq, hp', hq0, hqL⟩
  by_contra! H
  have H0 (x : L) : signedGram s x.val ∈ L.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro y hy
    have hh := H (x.val + y) (L.add_mem x.prop hy)
    simp only [map_add, LinearMap.add_apply, H x.val x.prop, H y hy, zero_add, add_zero] at hh
    rw [signedGram_comm s y x.val] at hh
    linarith
  let φ := ((signedGram s).comp L.subtype).codRestrict L.dualAnnihilator H0
  have hφ : Function.Injective φ :=
    fun _ _ h ↦ Subtype.ext (signedGram_nondegenerate s hs (congrArg Subtype.val h))
  have hle := LinearMap.finrank_le_finrank_of_injective hφ
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq L
  rw [hd, Module.finrank_pi, Fintype.card_fin] at he
  change Module.finrank ℝ L ≤ Module.finrank ℝ L.dualAnnihilator at hle
  omega

end

noncomputable section

private theorem split_centralizer_plane {W : Type*} [AddCommGroup W] [Module ℝ W]
    (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1)
    (D : W →ₗ[ℝ] Skew s) (ev : W →ₗ[ℝ] Model 3) (a : ℝ) (ha : a ≠ 0)
    (hJ : Function.Injective (D.prod ev))
    (P : W →ₗ[ℝ] Model 3) (hP : P = splitJet s hs D ev a)
    (hK : Module.finrank ℝ P.ker = 2)
    (hbr : ∀ X Y : W, ∃ Z : W,
      P Z = signedCross s hs (P X) (P Y) ∧
      ev Z = (D X).val *ᵥ ev Y - (D Y).val *ᵥ ev X) :
    ∃ L : Submodule ℝ (Model 3), L = LinearMap.range (ev.comp P.ker.subtype) ∧
      ∃ p ∈ L, ∃ q ∈ L, signedGram s p p ≠ 0 ∧ q ≠ 0 ∧ ∀ w ∈ L, signedGram s q w = 0 := by
  let S := signedCrossEquiv s hs
  have hD (X : W) (hx : P X = 0) : D X = (-a) • S (ev X) := by
    rw [hP] at hx
    have hh : S.symm (D X) + a • ev X = 0 := hx
    have H := congrArg S (eq_neg_of_add_eq_zero_left hh)
    simpa only [LinearEquiv.apply_symm_apply, map_neg, map_smul, neg_smul] using H
  let E := ev.comp P.ker.subtype
  let L := LinearMap.range E
  have hi : Function.Injective E := by
    intro X Y hXY
    apply Subtype.ext
    apply hJ
    apply Prod.ext
    · change D X.val = D Y.val
      rw [hD X.val (LinearMap.mem_ker.mp X.prop), hD Y.val (LinearMap.mem_ker.mp Y.prop)]
      change ev X.val = ev Y.val at hXY
      rw [hXY]
    · exact hXY
  have hd : Module.finrank ℝ L = 2 := (LinearEquiv.ofInjective E hi).finrank_eq.symm.trans hK
  refine ⟨L, rfl, signedCross_plane s hs L hd ?_⟩
  intro u hu v hv
  obtain ⟨X, rfl⟩ := hu
  obtain ⟨Y, rfl⟩ := hv
  obtain ⟨Z, hZ, hz⟩ := hbr X.val Y.val
  have hx := LinearMap.mem_ker.mp X.prop
  have hy := LinearMap.mem_ker.mp Y.prop
  rw [hx, hy, map_zero] at hZ
  have hZ' : ev Z = (-(a + a)) • signedCross s hs (ev X.val) (ev Y.val) := by
    rw [hz, hD _ hx, hD _ hy, SetLike.val_smul, SetLike.val_smul,
      Matrix.smul_mulVec, Matrix.smul_mulVec]
    change (-a) • signedCross s hs (ev X.val) (ev Y.val) -
      (-a) • signedCross s hs (ev Y.val) (ev X.val) = _
    rw [signedCross_swap s hs (ev X.val) (ev Y.val), smul_neg, sub_neg_eq_add, ← add_smul, neg_add]
  have hne : -(a + a) ≠ 0 := by
    intro hh
    apply ha
    linarith
  have hmem : ev Z ∈ L := ⟨⟨Z, LinearMap.mem_ker.mpr hZ⟩, rfl⟩
  have H := L.smul_mem (-(a + a))⁻¹ hmem
  rw [hZ', smul_smul, inv_mul_cancel₀ hne, one_smul] at H
  exact H

end

noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

set_option maxHeartbeats 1000000 in
private theorem complete_of_commuting_frame
    (T : Model n →ₗ[ℝ] SmoothVectorField n M)
    (hT : ∀ v, IsCompleteField (T v))
    (hspan : ∀ y (w : TangentSpace 𝓘(ℝ, Model n) y), ∃ v, T v y = w)
    (X : SmoothVectorField n M)
    (hX : ∀ v y, VectorField.mlieBracket 𝓘(ℝ, Model n) (T v) X y = 0) :
    IsCompleteField X := by
  intro y
  obtain ⟨v, hv⟩ := hspan y (X y)
  let Y := T v
  let D := X - Y
  have hD0 : D y = 0 := by change X y - Y y = 0; exact sub_eq_zero.mpr hv.symm
  have hb : VectorField.mlieBracket 𝓘(ℝ, Model n) Y D =
      (0 : SmoothVectorField n M) := by
    funext z
    have hdX : MDifferentiableAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n).tangent
        (fun w ↦ (⟨w, X w⟩ : TangentBundle 𝓘(ℝ, Model n) M)) z := X.mdifferentiableAt
    have hdY : MDifferentiableAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n).tangent
        (fun w ↦ (⟨w, Y w⟩ : TangentBundle 𝓘(ℝ, Model n) M)) z := Y.mdifferentiableAt
    change VectorField.mlieBracket 𝓘(ℝ, Model n) Y (fun w ↦ X w - Y w) z = _
    have he : (fun w ↦ X w - Y w) = (fun w ↦ X w + (-1 : ℝ) • Y w) := by
      funext w
      simp [sub_eq_add_neg]
    rw [he]
    change VectorField.mlieBracket 𝓘(ℝ, Model n) Y
      ((X : ∀ w, TangentSpace 𝓘(ℝ, Model n) w) + (-1 : ℝ) •
        (Y : ∀ w, TangentSpace 𝓘(ℝ, Model n) w)) z = _
    rw [VectorField.mlieBracket_add_right hdX (by
      exact ((-1 : ℝ) • Y).mdifferentiableAt (x := z)),
      VectorField.mlieBracket_const_smul_right hdY, hX v z]
    simp only [VectorField.mlieBracket_self, Pi.zero_apply, add_zero, smul_zero]
    rfl
  have hin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) (fun _ : ℝ ↦ y) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (D y)) := by
    rw [hD0, ContinuousLinearMap.smulRight_zero]
    exact hasMFDerivAt_const _ _
  let c := fun t ↦ completeFlow (hT v) t y
  have H := completeFlow_transports_derivative (hT v) (fun _ : ℝ ↦ y) (fun _ ↦ D)
    (by
      intro x t ht
      let z := fun u ↦ coord (n := n) x (c u)
      have hY := chart_deriv_of_curve ht ((completeFlow_integral (hT v) y) t)
      have hz : z t ∈ (coord (n := n) x).target := (coord (n := n) x).map_source ht
      have hD := ((coordinateField_contDiffAt hz D).differentiableAt (by simp)).hasFDerivAt
      have H := coordinateBracket hz Y D
      have hzero : coordinateField x (0 : SmoothVectorField n M) (z t) = 0 :=
        (valueInChart x (z t) hz).map_zero
      rw [hb, hzero, VectorField.lieBracket] at H
      have HH := hD.comp_hasDerivAt t hY
      change HasDerivAt (fun u ↦ coordinateField x D (z u))
        (fderiv ℝ (coordinateField x D) (z t) (coordinateField x Y (z t))) t at HH
      rwa [sub_eq_zero.mp H.symm] at HH) hin
  refine ⟨c, completeFlow_zero (hT v) y, fun t ↦ ?_⟩
  have hconst : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) (fun _ : ℝ ↦ c t) 0 0 :=
    hasMFDerivAt_const _ _
  have hzero : D (c t) = 0 := by
    have h := DFunLike.congr_fun ((H t).mfderiv.symm.trans hconst.mfderiv) (1 : ℝ)
    change (1 : ℝ) • D (c t) = (0 : TangentSpace 𝓘(ℝ, Model n) (c t)) at h
    rwa [one_smul] at h
  change X (c t) - Y (c t) = 0 at hzero
  change HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) c t ((1 : ℝ →L[ℝ] ℝ).smulRight (X (c t)))
  rw [sub_eq_zero.mp hzero]
  exact completeFlow_integral (hT v) y t

end

noncomputable section

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]

private theorem constant_of_mfderiv_zero (f : M → ℝ)
    (hf : MDifferentiable 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) f)
    (hd : ∀ y, mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) f y = 0)
    (x y : M) : f y = f x := by
  let S : Set M := {y | f y = f x}
  have hc : IsClosed S := isClosed_eq hf.continuous continuous_const
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    let c := coord (n := n) w
    let z := c w
    have hz : z ∈ c.target := mem_extChartAt_target w
    let F := f ∘ c.symm
    have hD (u : Model n) (hu : u ∈ c.target) : HasFDerivAt F (0 : Model n →L[ℝ] ℝ) u := by
      have hcy : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ c.symm u :=
        (contMDiffOn_extChartAt_symm (n := ∞) w u hu).contMDiffAt (extChartAt_target_mem_nhds' hu)
      have H := (hf (c.symm u)).hasMFDerivAt.comp u (hcy.mdifferentiableAt (by simp)).hasMFDerivAt
      have H' := H.congr_mfderiv (by
        change (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) f (c.symm u)).comp _ = 0
        rw [hd]
        exact ContinuousLinearMap.zero_comp _)

      exact hasMFDerivAt_iff_hasFDerivAt.mp H'
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (extChartAt_target_mem_nhds' hz)
    have he := (isOpen_ball : IsOpen (ball z r)).eqOn_of_fderiv_eq
      (convex_ball z r).isPreconnected
      (fun u hu ↦ (hD u (hball hu)).differentiableAt.differentiableWithinAt)
      (differentiableOn_const (F z))
      (fun u hu ↦ (hD u (hball hu)).fderiv.trans (hasFDerivAt_const (F z) u).fderiv.symm)
      (mem_ball_self hr) rfl
    have hcw : ContinuousAt c w := continuousAt_extChartAt w
    filter_upwards [hcw.preimage_mem_nhds (ball_mem_nhds z hr),
      extChartAt_source_mem_nhds (I := 𝓘(ℝ, Model n)) w] with v hv hvs
    have H := he hv
    change f (c.symm (c v)) = f (c.symm (c w)) at H
    rw [c.left_inv hvs, c.left_inv (mem_extChartAt_source w)] at H
    exact H.trans hw
  have hS := IsClopen.eq_univ ⟨hc, ho⟩ (show S.Nonempty from ⟨x, rfl⟩)
  change y ∈ S
  rw [hS]
  exact mem_univ y

private theorem centralizer_metric_constant (g : PseudoRiemannianMetric n M p q)
    (T : Model n →ₗ[ℝ] killingFields g)
    (hspan : ∀ y (w : TangentSpace 𝓘(ℝ, Model n) y), ∃ v, (T v).val y = w)
    (X Y : SmoothVectorField n M)
    (hX : ∀ v y, VectorField.mlieBracket 𝓘(ℝ, Model n) (T v).val X y = 0)
    (hY : ∀ v y, VectorField.mlieBracket 𝓘(ℝ, Model n) (T v).val Y y = 0)
    (x y : M) : g.form y (X y) (Y y) = g.form x (X x) (Y x) := by
  apply constant_of_mfderiv_zero (fun z ↦ g.form z (X z) (Y z))
    ((contraction_contMDiff g X Y).mdifferentiable (by simp))
  intro z
  ext w : 1
  obtain ⟨v, hv⟩ := hspan z w
  rw [← hv]
  change (show ℝ from mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) (fun a ↦ g.form a (X a) (Y a)) z
    ((T v).val z)) = (0 : ℝ)
  rw [contraction_deriv g (T v) X Y z, hX, hY, map_zero, map_zero, zero_apply, add_zero]

private theorem centralizer_eval_injective (g : PseudoRiemannianMetric n M p q)
    (T : Model n →ₗ[ℝ] SmoothVectorField n M)
    (hspan : ∀ y (w : TangentSpace 𝓘(ℝ, Model n) y), ∃ v, T v y = w)
    (X : killingFields g)
    (hX : ∀ v y, VectorField.mlieBracket 𝓘(ℝ, Model n) (T v) X.val y = 0)
    (y : M) (h0 : X.val y = 0) : X = 0 := by
  apply killingField_first_jet_unique g X y h0
  let z := centerInChart (n := n) y
  have hz : z ∈ (coord (n := n) y).target := mem_extChartAt_target y
  have hx : coordinateField y X.val z = 0 := by
    rw [coordinateField_apply hz, (coord (n := n) y).left_inv (mem_extChartAt_source y),
      h0, map_zero]
    rfl
  ext u : 1
  have hs (v : Model n) :
      fderiv ℝ (coordinateField y X.val) z (coordinateField y (T v) z) = 0 := by
    have H := coordinateBracket hz (T v) X.val
    have hfield : coordinateField y (VectorField.mlieBracket 𝓘(ℝ, Model n) (T v) X.val) z = 0 := by
      have H' : VectorField.mlieBracket 𝓘(ℝ, Model n) (T v) X.val =
          (0 : SmoothVectorField n M) := funext (hX v)
      rw [H']
      exact (valueInChart y z hz).map_zero
    rw [hfield, VectorField.lieBracket, hx, map_zero, sub_zero] at H
    exact H.symm
  obtain ⟨Y, hY⟩ := coordinate_testField hz u
  obtain ⟨v, hv⟩ := hspan y (Y y)
  have hv' : coordinateField y (T v) z = u := by
    rw [← hY.eq_of_nhds]
    rw [coordinateField_apply hz, coordinateField_apply hz,
      (coord (n := n) y).left_inv (mem_extChartAt_source y), hv]
  change fderiv ℝ (coordinateField y X.val) z u = (0 : Model n)
  rw [← hv', hs]

end

noncomputable section

variable {p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model 3) M] [IsManifold 𝓘(ℝ, Model 3) ∞ M]

private theorem frameCoords_repr (g : PseudoRiemannianMetric 3 M p q)
    (T : Model 3 →ₗ[ℝ] SmoothVectorField 3 M) (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1)
    (hT : ∀ y i j, g.form y (T (Pi.single i 1) y) (T (Pi.single j 1) y) =
      Matrix.diagonal s i j) (X : SmoothVectorField 3 M) (y : M) :
    T (frameCoords g T s X y) y = X y := by
  obtain ⟨u, hu⟩ := (frameEval_bijective g T s hs hT y).2 (X y)
  change T u y = X y at hu
  have H : frameCoords g T s X y = u := by
    funext i
    simpa only [frameCoords, hu] using frameCoords_eval g T s hs hT y u i
  rw [H, hu]

private theorem metric_constant_direction (g : PseudoRiemannianMetric 3 M p q)
    (T : killingFields g) (X Y : SmoothVectorField 3 M) (c : ℝ)
    (h : ∀ y, g.form y (X y) (Y y) = c) (y : M) :
    g.form y (VectorField.mlieBracket 𝓘(ℝ, Model 3) T.val X y) (Y y) +
      g.form y (X y) (VectorField.mlieBracket 𝓘(ℝ, Model 3) T.val Y y) = 0 := by
  let E (f : M → ℝ) : ℝ := mfderiv 𝓘(ℝ, Model 3) 𝓘(ℝ, ℝ) f y (T.val y)
  have hcon : E (fun z ↦ g.form z (X z) (Y z)) = E (fun _ ↦ c) := congrArg E (funext h)
  have hz : E (fun _ ↦ c) = 0 :=
    (DFunLike.congr_fun (mfderiv_const (I := 𝓘(ℝ, Model 3)) (I' := 𝓘(ℝ, ℝ))
      (x := y) (c := c)) (T.val y)).trans rfl
  exact (contraction_deriv g T X Y y).symm.trans (hcon.trans hz)

set_option maxHeartbeats 1500000 in
private theorem complete_null_frame
    (g : PseudoRiemannianMetric 3 M p q) (T₀ : Model 3 →ₗ[ℝ] killingFields g)
    (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1)
    (hgram : ∀ y i j, g.form y ((T₀ (Pi.single i 1)).val y) ((T₀ (Pi.single j 1)).val y) =
      Matrix.diagonal s i j)
    (X Y : SmoothVectorField 3 M) (a : ℝ) (ha : a ≠ 0)
    (hX : ∀ v y, VectorField.mlieBracket 𝓘(ℝ, Model 3) (T₀ v).val X y = 0)
    (hY : ∀ v y, VectorField.mlieBracket 𝓘(ℝ, Model 3) (T₀ v).val Y y = 0)
    (hpp : ∀ y, g.form y (X y) (X y) = a)
    (hpq : ∀ y, g.form y (X y) (Y y) = 0)
    (hqq : ∀ y, g.form y (Y y) (Y y) = 0)
    (hYn : ∀ y, Y y ≠ 0) :
    ∃ Z : killingFields g, (∀ y, g.form y (Y y) (Z.val y) = 1) ∧
      ∀ v y, VectorField.mlieBracket 𝓘(ℝ, Model 3) (T₀ v).val Z.val y = 0 := by
  let T := (killingFields g).subtype.comp T₀
  have hsym (y : M) (x w : TangentSpace 𝓘(ℝ, Model 3) y) : g.form y x w = g.form y w x := by
    obtain ⟨u, hu⟩ := (frameEval_bijective g T s hs hgram y).2 x
    obtain ⟨v, hv⟩ := (frameEval_bijective g T s hs hgram y).2 w
    change T u y = x at hu
    change T v y = w at hv
    rw [← hu, ← hv, frame_gram g T s hgram, frame_gram g T s hgram]
    exact signedGram_comm s u v
  let P := frameCoords g T s X
  let Q := frameCoords g T s Y
  have hP : ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3) ∞ P := frameCoords_contMDiff g T s X
  have hQ : ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3) ∞ Q := frameCoords_contMDiff g T s Y
  have hp (y : M) : T (P y) y = X y := frameCoords_repr g T s hs hgram X y
  have hq (y : M) : T (Q y) y = Y y := frameCoords_repr g T s hs hgram Y y
  let N (y : M) : ℝ := ∑ i, Q y i ^ 2
  have hn (y : M) : N y ≠ 0 := by
    intro hn
    have hqi : Q y = 0 := by
      funext i
      have H := Finset.single_le_sum (f := fun j ↦ Q y j ^ 2)
        (fun j _ ↦ sq_nonneg (Q y j)) (Finset.mem_univ i)
      change Q y i ^ 2 ≤ N y at H
      rw [hn] at H
      change Q y i = (0 : ℝ)
      nlinarith
    apply hYn y
    rw [← hq, hqi, map_zero]
    rfl
  have hproj (i : Fin 3) : ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, ℝ) ∞ (fun y ↦ Q y i) :=
    (ContinuousLinearMap.proj i : Model 3 →L[ℝ] ℝ).contDiff.contMDiff.comp hQ
  have hN : ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, ℝ) ∞ N :=
    by
      apply contMDiff_finset_sum
      intro i _
      exact (hproj i).pow 2
  let V (y : M) (i : Fin 3) := s i * Q y i / N y
  have hV : ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3) ∞ V := contMDiff_pi_space.mpr
    fun i ↦ (contMDiff_const.mul (hproj i)).div₀ hN hn
  have hqv (y : M) : signedGram s (Q y) (V y) = 1 := by
    rw [signedGram_apply]
    calc
      _ = ∑ i, Q y i ^ 2 / N y := by
        apply Finset.sum_congr rfl
        intro i _
        change s i * Q y i * (s i * Q y i / N y) = Q y i ^ 2 / N y
        rw [← mul_div_assoc]
        congr 1
        linear_combination Q y i ^ 2 * hs i
      _ = 1 := by rw [← Finset.sum_div]; exact div_self (hn y)
  let W (y : M) := V y - (signedGram s (P y) (V y) / a) • P y
  let Zc (y : M) := W y - (signedGram s (W y) (W y) / 2) • Q y
  have hG {F G : M → Model 3}
      (hF : ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3) ∞ F)
      (hG : ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3) ∞ G) :
      ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, ℝ) ∞ (fun y ↦ signedGram s (F y) (G y)) := by
    simp only [signedGram_apply]
    apply contMDiff_finset_sum
    intro i _
    let pr : Model 3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact (contMDiff_const.mul (pr.contDiff.contMDiff.comp hF)).mul
      (pr.contDiff.contMDiff.comp hG)
  have hW : ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3) ∞ W :=
    hV.sub (((hG hP hV).div_const a).smul hP)
  have hZc : ContMDiff 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3) ∞ Zc :=
    hW.sub (((hG hW hW).div_const 2).smul hQ)
  have hgram' (y : M) (u v : Model 3) : g.form y (T u y) (T v y) = signedGram s u v :=
    frame_gram g T s hgram y u v
  have hPP (y : M) : signedGram s (P y) (P y) = a := by rw [← hgram', hp, hpp]
  have hPQ (y : M) : signedGram s (P y) (Q y) = 0 := by rw [← hgram', hp, hq, hpq]
  have hQP (y : M) : signedGram s (Q y) (P y) = 0 :=
    (signedGram_comm s _ _).trans (hPQ y)
  have hQQ (y : M) : signedGram s (Q y) (Q y) = 0 := by rw [← hgram', hq, hqq]
  have hPW (y : M) : signedGram s (P y) (W y) = 0 := by
    simp [W, hPP, div_mul_cancel₀ _ ha]
  have hQW (y : M) : signedGram s (Q y) (W y) = 1 := by
    simp [W, hqv, hQP]
  have hWQ (y : M) : signedGram s (W y) (Q y) = 1 :=
    (signedGram_comm s _ _).trans (hQW y)
  have hPZ (y : M) : signedGram s (P y) (Zc y) = 0 := by simp [Zc, hPW, hPQ]
  have hQZ (y : M) : signedGram s (Q y) (Zc y) = 1 := by simp [Zc, hQW, hQQ]
  have hZZ (y : M) : signedGram s (Zc y) (Zc y) = 0 := by
    simp only [Zc, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      hQW, hWQ, hQQ, smul_eq_mul, mul_zero, mul_one, sub_zero]
    ring
  let Z := frameField T Zc hZc
  have hZ (y : M) : Z y = T (Zc y) y := frameField_apply T Zc hZc y
  have hXZ (y : M) : g.form y (X y) (Z y) = 0 := by rw [← hp, hZ, hgram', hPZ]
  have hYZ (y : M) : g.form y (Y y) (Z y) = 1 := by rw [← hq, hZ, hgram', hQZ]
  have hZZ' (y : M) : g.form y (Z y) (Z y) = 0 := by rw [hZ, hgram', hZZ]
  have hZbr (v : Model 3) (y : M) : VectorField.mlieBracket 𝓘(ℝ, Model 3) (T₀ v).val Z y = 0 := by
    let b := VectorField.mlieBracket 𝓘(ℝ, Model 3) (T₀ v).val Z y
    have hx := metric_constant_direction g (T₀ v) X Z 0 hXZ y
    have hy := metric_constant_direction g (T₀ v) Y Z 1 hYZ y
    have hz := metric_constant_direction g (T₀ v) Z Z 0 hZZ' y
    rw [hX, map_zero, zero_apply, zero_add] at hx
    rw [hY, map_zero, zero_apply, zero_add] at hy
    change g.form y b (Z y) + g.form y (Z y) b = 0 at hz
    rw [hsym y b] at hz
    obtain ⟨u, hu⟩ := (frameEval_bijective g T s hs hgram y).2 b
    change T u y = b at hu
    change g.form y (X y) b = 0 at hx
    change g.form y (Y y) b = 0 at hy
    rw [← hu, ← hp, hgram'] at hx
    rw [← hu, ← hq, hgram'] at hy
    rw [← hu, hZ, hgram'] at hz
    have hz' : signedGram s (Zc y) u = 0 := by linarith
    have hinj := signedGram_three_injective s (P y) (Q y) (Zc y)
      ((hPP y).trans_ne ha) (hPQ y) (hPZ y) (hQQ y) (hQZ y) (hZZ y)
    have hu0 : u = 0 := hinj (Prod.ext (hx.trans (map_zero _).symm)
      (Prod.ext (hy.trans (map_zero _).symm) (hz'.trans (map_zero _).symm)))
    change b = 0
    rw [← hu, hu0, map_zero]
    rfl
  have hKill : Z ∈ killingFields g := by
    apply killing_of_frame g T Z (fun y ↦ (frameEval_bijective g T s hs hgram y).2)
    intro y u v
    have hbr (w : Model 3) : VectorField.mlieBracket 𝓘(ℝ, Model 3) Z (T w) y = 0 := by
      rw [VectorField.mlieBracket_swap, Pi.neg_apply]
      change -VectorField.mlieBracket 𝓘(ℝ, Model 3) (T₀ w).val Z y = 0
      rw [hZbr, neg_zero]
    let E (f : M → ℝ) : ℝ := mfderiv 𝓘(ℝ, Model 3) 𝓘(ℝ, ℝ) f y (Z y)
    have he : E (fun z ↦ g.form z (T u z) (T v z)) = E (fun _ ↦ signedGram s u v) :=
      congrArg E (funext fun z ↦ hgram' z u v)
    have hz : E (fun _ ↦ signedGram s u v) = 0 :=
      (DFunLike.congr_fun (mfderiv_const (I := 𝓘(ℝ, Model 3)) (I' := 𝓘(ℝ, ℝ))
        (x := y) (c := signedGram s u v)) (Z y)).trans rfl
    change E (fun z ↦ g.form z (T u z) (T v z)) - _ - _ = 0
    rw [he, hz, hbr, hbr, map_zero, map_zero, zero_apply, sub_zero, sub_zero]
  exact ⟨⟨Z, hKill⟩, hYZ, hZbr⟩

end

noncomputable section

variable {p q : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [ChartedSpace (Model 3) M] [IsManifold 𝓘(ℝ, Model 3) ∞ M]

set_option maxHeartbeats 1500000 in
private theorem curved_split_gap
    (g : PseudoRiemannianMetric 3 M p q) (x : M)
    (hW : ∀ y, Function.Surjective ((centerValue g y).comp (completeSpan g).subtype))
    (s : Fin 3 → ℝ) (hs : ∀ i, s i * s i = 1) (e : Model 3 ≃ₗ[ℝ] Model 3)
    (D : completeSpan g →ₗ[ℝ] Skew s) (r κ : ℝ) (hr : r ≠ 0)
    (hκ : κ = (s 0 * s 1 * s 2) * (r * r))
    (hd : Module.finrank ℝ (completeSpan g) = 5)
    (he : ∀ u v, coordinateMetric x g (centerInChart x) u v = ∑ i, s i * e u i * e v i)
    (hJ : Function.Injective (D.prod (e.toLinearMap.comp ((centerValue g x).comp (completeSpan g).subtype))))
    (hb : let ev := e.toLinearMap.comp ((centerValue g x).comp (completeSpan g).subtype)
      ∀ X Y : completeSpan g, ∃ Z : completeSpan g,
        (∀ y, Z.val.val y = VectorField.mlieBracket 𝓘(ℝ, Model 3) X.val.val Y.val.val y) ∧
        ev Z = (D X).val *ᵥ ev Y - (D Y).val *ᵥ ev X ∧
        ∀ i j, (D Z).val i j = ((D X).val * (D Y).val - (D Y).val * (D X).val) i j +
          κ * s j * (ev Y i * ev X j - ev X i * ev Y j)) :
    False := by
  let ev := e.toLinearMap.comp ((centerValue g x).comp (completeSpan g).subtype)
  obtain ⟨a, T, P, ha, _, _, hK, hXT, hgram, hPb, hP⟩ :=
    split_translation_frame g x hW s hs e D r κ hr hκ hd he hJ hb
  obtain ⟨L, hL, u, hu, v, hv, hu0, hv0, hvL⟩ := split_centralizer_plane s hs D ev
    a ha hJ P hP hK (fun X Y ↦ by
      obtain ⟨Z, hZ, hV, _⟩ := hb X Y
      exact ⟨Z, hPb X Y Z hZ, hV⟩)
  rw [hL] at hu hv
  obtain ⟨X, hx⟩ := hu
  obtain ⟨Y, hy⟩ := hv
  change ev X.val = u at hx
  change ev Y.val = v at hy
  let T₀ := (completeSpan g).subtype.comp T
  let V := (killingFields g).subtype.comp T₀
  have hT (w : Model 3) : IsCompleteField (V w) := completeSpan_complete g (T w)
  have hspan (y : M) (w : TangentSpace 𝓘(ℝ, Model 3) y) : ∃ v, V v y = w :=
    (frameEval_bijective g V s hs hgram y).2 w
  have hC (Z : P.ker) (v : Model 3) (y : M) :
      VectorField.mlieBracket 𝓘(ℝ, Model 3) (T₀ v).val Z.val.val.val y = 0 := by
    rw [VectorField.mlieBracket_swap, Pi.neg_apply]
    change -VectorField.mlieBracket 𝓘(ℝ, Model 3) Z.val.val.val (T v).val.val y = 0
    rw [hXT, LinearMap.mem_ker.mp Z.prop, map_zero, LinearMap.zero_apply, map_zero]
    change -(0 : TangentSpace 𝓘(ℝ, Model 3) y) = 0
    exact neg_zero
  have hbase (U W : completeSpan g) :
      g.form x (U.val.val x) (W.val.val x) = signedGram s (ev U) (ev W) := by
    have H := coordinateMetric_contract (mem_extChartAt_target x) g U.val.val W.val.val
    rw [(coord (n := 3) x).left_inv (mem_extChartAt_source x), he] at H
    exact H.symm
  have hpp (y : M) : g.form y (X.val.val.val y) (X.val.val.val y) = signedGram s u u := by
    rw [centralizer_metric_constant g T₀ hspan _ _ (hC X) (hC X) x y, hbase, hx]
  have hpq (y : M) : g.form y (X.val.val.val y) (Y.val.val.val y) = 0 := by
    rw [centralizer_metric_constant g T₀ hspan _ _ (hC X) (hC Y) x y, hbase, hx, hy,
      signedGram_comm]
    apply hvL
    rw [hL]
    exact ⟨X, hx⟩
  have hqq (y : M) : g.form y (Y.val.val.val y) (Y.val.val.val y) = 0 := by
    rw [centralizer_metric_constant g T₀ hspan _ _ (hC Y) (hC Y) x y, hbase, hy]
    apply hvL
    rw [hL]
    exact ⟨Y, hy⟩
  have hn (y : M) : Y.val.val.val y ≠ 0 := by
    intro h0
    have H := centralizer_eval_injective g V hspan Y.val.val (hC Y) y h0
    apply hv0
    rw [← hy]
    change e (centerValue g x Y.val.val) = 0
    rw [H, map_zero, map_zero]
  obtain ⟨Z, hpair, hZbr⟩ := complete_null_frame g T₀ s hs hgram _ _ _
    hu0 (hC X) (hC Y) hpp hpq hqq hn
  have hc := complete_of_commuting_frame V hT hspan Z.val hZbr
  let W : completeSpan g := ⟨Z, Submodule.subset_span hc⟩
  have hcross (w : Model 3) : signedCross s hs (P W) w = 0 := by
    apply (frameEval_bijective g V s hs hgram x).1
    change (T (signedCross s hs (P W) w)).val.val x = (T 0).val.val x
    rw [← hXT, VectorField.mlieBracket_swap, Pi.neg_apply]
    have hh := hZbr w x
    change VectorField.mlieBracket 𝓘(ℝ, Model 3) (T w).val.val W.val.val x = 0 at hh
    rw [hh, neg_zero, map_zero]
    rfl
  have hPW : P W = 0 := by
    let A := signedCrossEquiv s hs (P W)
    have hA : A = 0 := by
      apply Subtype.ext
      ext i j
      have hh := congrFun (hcross (Pi.single j 1)) i
      change (A.val *ᵥ Pi.single j 1) i = (0 : ℝ) at hh
      change A.val i j = (0 : ℝ)
      simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hh
    exact (signedCrossEquiv s hs).map_eq_zero_iff.mp hA
  have hw : ev W ∈ L := by
    rw [hL]
    exact ⟨⟨W, LinearMap.mem_ker.mpr hPW⟩, rfl⟩
  have H := hbase Y.val W
  rw [hy, hvL _ hw] at H
  exact one_ne_zero ((hpair x).symm.trans H)

end
theorem OMA.solution : type_of% @OMA.S_mo_365993.main := by
  intro n p q M _ _ _ _ _ _ g hn
  by_cases h : 5 ≤ n ∨ 3 ≤ p ∨ 3 ≤ q
  · exact isometry_dimension_gap_of_bracket_closed g hn h (completeSpan_bracket_closed g)
  · obtain ⟨x⟩ := (inferInstance : Nonempty M)
    have hnpq := (center_metric_diagonal g x).1
    have hsmall : (n = 3 ∧ (p = 1 ∧ q = 2 ∨ p = 2 ∧ q = 1)) ∨
        (n = 4 ∧ p = 2 ∧ q = 2) := by omega
    intro hdim
    have hd : Module.finrank ℝ (completeSpan g) = n * (n + 1) / 2 - 1 :=
      Module.finrank_eq_of_rank_eq hdim
    have hnear (y : M) :=
      near_maximal_center_data g y hn (completeSpan g) (completeSpan_bracket_closed g) hd
    have hspatial (y : M) := near_maximal_spatial_algebra g y hn hd
    obtain ⟨s, e, D, κ, hs, hsq, he, hJ, hb, hκ, htranslation⟩ := hspatial x
    have hflat : (n = 4 ∨ (p = 1 ∧ q = 2 ∧ 0 ≤ κ) ∨ (p = 2 ∧ q = 1 ∧ κ ≤ 0)) →
        κ = 0 := fun h ↦ hκ (h.imp (fun hn₄ ↦ hn₄.ge) id)
    by_cases hκ0 : κ = 0
    · have hW (y : M) :
          Function.Surjective ((centerValue g y).comp (completeSpan g).subtype) := by
        obtain ⟨_, _, _, _, _, _, _, _, hsurj, _⟩ := hnear y
        exact hsurj
      obtain ⟨f, hf, hker⟩ := flat_range_functional g x hn hd s hsq D _ hJ (htranslation hκ0)
      obtain ⟨T, hD, _, hbr, hgram⟩ := flat_translation_frame g x hW s e D he hJ
        (by simpa only [hκ0, zero_mul, add_zero] using hb) (htranslation hκ0)
      exact flat_frame_gap g x hn s hsq D f hf hker T hD hbr hgram
    · have hn3 : n = 3 := by
        rcases hsmall with h3 | h4
        · exact h3.1
        · exact (hκ0 (hflat (Or.inl h4.1))).elim
      subst hn3
      have hd5 : Module.finrank ℝ (completeSpan g) = 5 := hd
      have hW (y : M) :
          Function.Surjective ((centerValue g y).comp (completeSpan g).subtype) := by
        obtain ⟨_, _, _, _, _, _, _, _, hsurj, _⟩ := hnear y
        exact hsurj
      let r := Real.sqrt |κ|
      have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (abs_pos.mpr hκ0))
      have hr2 : r * r = |κ| := Real.mul_self_sqrt (abs_nonneg κ)
      have hpq : (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) := by omega
      have hc : κ = (s 0 * s 1 * s 2) * (r * r) := by
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hneg : κ < 0 :=
            lt_of_not_ge (fun hm ↦ hκ0 (hflat (Or.inr (Or.inl ⟨rfl, rfl, hm⟩))))
          rw [hs 0, hs 1, hs 2, hr2, abs_of_neg hneg]
          norm_num
        · have hpos : 0 < κ :=
            lt_of_not_ge (fun hm ↦ hκ0 (hflat (Or.inr (Or.inr ⟨rfl, rfl, hm⟩))))
          rw [hs 0, hs 1, hs 2, hr2, abs_of_pos hpos]
          norm_num
      exact curved_split_gap g x hW s hsq e D r κ hr hc hd5 he hJ hb
