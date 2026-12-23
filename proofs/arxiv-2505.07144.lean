import OMAStatements.S_arxiv_2505_07144
import Mathlib

/-!
Proof of Lemma `lemma proj crit kx/xp` from arxiv:2505.07144.

Let `R = k[x]/(x^p)` with `x` the image of `Polynomial.X` (`x^p = 0`).
- Free ⇒ projective is `Module.Projective.of_free`.
- Projective ⇒ condition: on `R`, `x * r = 0` kills all coefficients of degree `< p - 1`, so
  `r = x^(p - 1) * (coeff (p - 1) r)`. This passes to free modules `ι →₀ R` coordinatewise, and
  to projective modules as retracts of free modules.
- Condition ⇒ free: by induction on `m ∈ [1, p]`, `x^m • u = 0` implies `u ∈ x^(p - m) • M`.
  Choose a `k`-vector space complement `W` of `x • M` in `M` and a `k`-basis `e : I → W`.
  The `R`-linear map `φ : (I →₀ R) →ₗ[R] M` sending `single i 1 ↦ e i` is surjective by iterating
  `M = W + x • M` `p` times (using `x^p = 0`), and injective by factoring out the smallest degree
  `m < p` appearing in `f ∈ ker φ` and applying `ker(x^m) ⊆ im(x^(p - m))` to contradict
  `W ∩ x • M = 0`.
-/

section Helpers

variable {k : Type*} [Field k] (p : ℕ)

private abbrev TruncPoly (k : Type*) [Field k] (p : ℕ) :=
  Polynomial k ⧸ Ideal.span ({(Polynomial.X : Polynomial k) ^ p} : Set (Polynomial k))

private noncomputable def xElt (k : Type*) [Field k] (p : ℕ) : TruncPoly k p :=
  Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial k) ^ p} : Set (Polynomial k)))
    Polynomial.X

private lemma xElt_pow_eq_zero (k : Type*) [Field k] (p : ℕ) :
    (xElt k p) ^ p = 0 := by
  rw [xElt, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

private lemma mem_span_X_pow_coeff {q : Polynomial k}
    (hq : q ∈ Ideal.span ({(Polynomial.X : Polynomial k) ^ p} : Set (Polynomial k)))
    {i : ℕ} (hi : i < p) : q.coeff i = 0 := by
  rw [Ideal.mem_span_singleton] at hq
  rcases hq with ⟨t, rfl⟩
  rw [mul_comm, Polynomial.coeff_mul_X_pow']
  simp [not_le.mpr hi]

private noncomputable def coeffR {k : Type*} [Field k] {p : ℕ} (i : ℕ) (hi : i < p) :
    TruncPoly k p → k :=
  Quotient.lift (fun q : Polynomial k => q.coeff i) fun a b hab => by
    have hsub : a - b ∈ Ideal.span ({(Polynomial.X : Polynomial k) ^ p} : Set (Polynomial k)) :=
      (Ideal.Quotient.eq (I := Ideal.span {(Polynomial.X : Polynomial k) ^ p})).mp
        (Quotient.sound hab)
    have hz := mem_span_X_pow_coeff p hsub hi
    rw [Polynomial.coeff_sub, sub_eq_zero] at hz
    exact hz

@[simp]
private lemma coeffR_mk {i : ℕ} (hi : i < p) (q : Polynomial k) :
    coeffR i hi (Ideal.Quotient.mk _ q) = q.coeff i := rfl

private lemma coeffR_add {i : ℕ} (hi : i < p) (a b : TruncPoly k p) :
    coeffR i hi (a + b) = coeffR i hi a + coeffR i hi b := by
  refine Quotient.inductionOn₂ a b fun q₁ q₂ => ?_
  change (q₁ + q₂).coeff i = q₁.coeff i + q₂.coeff i
  exact Polynomial.coeff_add q₁ q₂ i

private lemma coeffR_zero {i : ℕ} (hi : i < p) : coeffR i hi (0 : TruncPoly k p) = 0 :=
  Polynomial.coeff_zero i

private lemma coeffR_xElt_mul {i : ℕ} (hi : i + 1 < p) (a : TruncPoly k p) :
    coeffR (i + 1) hi (xElt k p * a) = coeffR i (Nat.lt_of_succ_lt hi) a := by
  refine Quotient.inductionOn a fun q => ?_
  change (Polynomial.X * q).coeff (i + 1) = q.coeff i
  exact Polynomial.coeff_X_mul q i

private lemma coeffR_eq_zero_iff (a : TruncPoly k p) :
    a = 0 ↔ ∀ i (hi : i < p), coeffR i hi a = 0 := by
  refine ⟨fun h i hi => by rw [h]; exact coeffR_zero p hi, ?_⟩
  refine Quotient.inductionOn a fun q hq => ?_
  change Ideal.Quotient.mk _ q = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  exact hq d hd

private lemma eq_sum_coeffR (a : TruncPoly k p) :
    a = ∑ i : Fin p,
      Ideal.Quotient.mk _ (Polynomial.C (coeffR i.val i.isLt a)) * (xElt k p) ^ i.val := by
  rw [← sub_eq_zero, coeffR_eq_zero_iff]
  intro j hj
  have hsum : ∀ (s : Finset (Fin p)),
      coeffR j hj (∑ i ∈ s,
        Ideal.Quotient.mk _ (Polynomial.C (coeffR i.val i.isLt a)) * (xElt k p) ^ i.val) =
      ∑ i ∈ s, if j = i.val then coeffR i.val i.isLt a else 0 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [coeffR_zero p]
    | @insert t s hts ih =>
      rw [Finset.sum_insert hts, coeffR_add p, ih, Finset.sum_insert hts]
      congr 1
      change (Polynomial.C (coeffR t.val t.isLt a) * Polynomial.X ^ t.val).coeff j = _
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs <;> ring
  have hsub : coeffR j hj (a - ∑ i : Fin p,
        Ideal.Quotient.mk _ (Polynomial.C (coeffR i.val i.isLt a)) * (xElt k p) ^ i.val) =
      coeffR j hj a - coeffR j hj (∑ i : Fin p,
        Ideal.Quotient.mk _ (Polynomial.C (coeffR i.val i.isLt a)) * (xElt k p) ^ i.val) := by
    have := coeffR_add p hj
      (a - ∑ i : Fin p,
        Ideal.Quotient.mk _ (Polynomial.C (coeffR i.val i.isLt a)) * (xElt k p) ^ i.val)
      (∑ i : Fin p,
        Ideal.Quotient.mk _ (Polynomial.C (coeffR i.val i.isLt a)) * (xElt k p) ^ i.val)
    rw [sub_add_cancel] at this
    exact eq_sub_of_add_eq this.symm
  rw [hsub, hsum]
  have hsingle : (∑ i : Fin p, if j = i.val then coeffR i.val i.isLt a else 0) = coeffR j hj a := by
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro b _ hb
      simp only [ite_eq_right_iff]
      intro hjb
      exact absurd (Fin.ext hjb.symm) hb
    · simp
  rw [hsingle, sub_self]

private lemma ring_cond (hp : 0 < p) (r : TruncPoly k p) (hr : xElt k p * r = 0) :
    ∃ s : TruncPoly k p, (xElt k p) ^ (p - 1) * s = r := by
  refine ⟨Ideal.Quotient.mk _ (Polynomial.C (coeffR (p - 1) (Nat.sub_lt hp zero_lt_one) r)), ?_⟩
  conv_rhs => rw [eq_sum_coeffR p r]
  rw [Finset.sum_eq_single ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩]
  · rw [mul_comm]
  · intro i _ hi
    have hlt : i.val < p - 1 := by
      have hne : i.val ≠ p - 1 := fun h => hi (Fin.ext h)
      omega
    have hz : coeffR i.val i.isLt r = 0 := by
      have h1 := coeffR_xElt_mul p (i := i.val) (by omega) r
      rw [hr, coeffR_zero p] at h1
      exact h1.symm
    simp [hz]
  · simp

private lemma factor_out (a : TruncPoly k p) (m : ℕ) (hm : m < p)
    (hlow : ∀ j : ℕ, ∀ hj : j < m, coeffR j (lt_trans hj hm) a = 0) :
    ∃ g : TruncPoly k p,
      a = (xElt k p) ^ m * (Ideal.Quotient.mk _ (Polynomial.C (coeffR m hm a)) + xElt k p * g) := by
  refine Quotient.inductionOn a (fun q hq => ?_) hlow
  refine ⟨Ideal.Quotient.mk _
    (∑ i ∈ Finset.range (p - m - 1), Polynomial.C (q.coeff (m + 1 + i)) * Polynomial.X ^ i), ?_⟩
  change Ideal.Quotient.mk _ q =
    (xElt k p) ^ m * (Ideal.Quotient.mk _ (Polynomial.C (q.coeff m)) +
      xElt k p * Ideal.Quotient.mk _
        (∑ i ∈ Finset.range (p - m - 1), Polynomial.C (q.coeff (m + 1 + i)) * Polynomial.X ^ i))
  rw [← sub_eq_zero, coeffR_eq_zero_iff]
  intro j hj
  have hsub : coeffR j hj
      (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ p}) q -
        (xElt k p) ^ m * (Ideal.Quotient.mk _ (Polynomial.C (q.coeff m)) +
          xElt k p * Ideal.Quotient.mk _
            (∑ i ∈ Finset.range (p - m - 1),
              Polynomial.C (q.coeff (m + 1 + i)) * Polynomial.X ^ i))) =
      q.coeff j -
        (Polynomial.X ^ m * (Polynomial.C (q.coeff m) +
          Polynomial.X * ∑ i ∈ Finset.range (p - m - 1),
            Polynomial.C (q.coeff (m + 1 + i)) * Polynomial.X ^ i)).coeff j := by
    change (q - _).coeff j = _
    exact Polynomial.coeff_sub _ _ j
  rw [hsub]
  by_cases hjm : j < m
  · have hq0 : q.coeff j = 0 := hq j hjm
    rw [hq0, mul_comm (Polynomial.X ^ m), Polynomial.coeff_mul_X_pow']
    simp [not_le.mpr hjm]
  · by_cases hjeq : j = m
    · subst hjeq
      rw [mul_comm (Polynomial.X ^ j), Polynomial.coeff_mul_X_pow']
      simp [Polynomial.coeff_add, Polynomial.coeff_C_zero]
    · have hgt : m < j := by omega
      rw [mul_comm (Polynomial.X ^ m), Polynomial.coeff_mul_X_pow']
      simp only [le_of_lt hgt, ↓reduceIte, Polynomial.coeff_add]
      have hcj : (Polynomial.C (q.coeff m)).coeff (j - m) = 0 := by
        rw [Polynomial.coeff_C, if_neg (by omega)]
      rw [hcj, zero_add]
      have hidx : j - m = (j - m - 1) + 1 := by omega
      rw [hidx, Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single (j - m - 1)]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
        have heq : m + 1 + (j - m - 1) = j := by omega
        rw [heq, sub_self]
      · intro i _ hi
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hi.symm, mul_zero]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))

private lemma ker_pow_subset_im (hp : 0 < p) {M : Type*} [AddCommGroup M] [Module (TruncPoly k p) M]
    (hcond : ∀ v : M, xElt k p • v = 0 → ∃ w : M, (xElt k p) ^ (p - 1) • w = v) :
    ∀ m : ℕ, 1 ≤ m → m ≤ p →
      ∀ u : M, (xElt k p) ^ m • u = 0 → ∃ y : M, (xElt k p) ^ (p - m) • y = u := by
  intro m hm1 hmp
  induction m with
  | zero => omega
  | succ m ih =>
    intro u hu
    cases m with
    | zero =>
      rw [pow_one] at hu
      exact hcond u hu
    | succ m' =>
      have hm_ge : 1 ≤ m' + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have hm_le : m' + 1 ≤ p := by omega
      have hxu : xElt k p • ((xElt k p) ^ (m' + 1) • u) = 0 := by
        rw [← mul_smul, ← pow_succ']
        exact hu
      rcases hcond _ hxu with ⟨z, hz⟩
      have hexp : p - 1 = (m' + 1) + (p - (m' + 2)) := by omega
      have hdiff : (xElt k p) ^ (m' + 1) • (u - (xElt k p) ^ (p - (m' + 2)) • z) = 0 := by
        rw [smul_sub, ← mul_smul, ← pow_add, ← hexp, hz, sub_self]
      rcases ih hm_ge hm_le _ hdiff with ⟨y₀, hy₀⟩
      refine ⟨xElt k p • y₀ + z, ?_⟩
      have hexp2 : p - (m' + 1) = (p - (m' + 2)) + 1 := by omega
      rw [smul_add, ← mul_smul, ← pow_succ, ← hexp2, hy₀, sub_add_cancel]

end Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_07144.main := by
  intro k _ p hp M _ _
  change (Module.Projective (TruncPoly k p) M ↔ Module.Free (TruncPoly k p) M) ∧
    (Module.Projective (TruncPoly k p) M ↔
      ∀ v : M, xElt k p • v = 0 → ∃ w : M, (xElt k p) ^ (p - 1) • w = v)
  have hfree_imp_proj : Module.Free (TruncPoly k p) M → Module.Projective (TruncPoly k p) M :=
    fun _ => Module.Projective.of_free
  have hproj_imp_cond : Module.Projective (TruncPoly k p) M →
      ∀ v : M, xElt k p • v = 0 → ∃ w : M, (xElt k p) ^ (p - 1) • w = v := by
    intro hproj v hv
    obtain ⟨s, hs⟩ := Module.projective_lifting_property
      (Finsupp.linearCombination (TruncPoly k p) (id : M → M))
      LinearMap.id
      (Finsupp.linearCombination_id_surjective (TruncPoly k p) M)
    have hs_eq : ∀ u : M, Finsupp.linearCombination (TruncPoly k p) id (s u) = u := by
      intro u
      exact congrArg (fun f : M →ₗ[TruncPoly k p] M => f u) hs
    have hsv : xElt k p • s v = 0 := by rw [← map_smul, hv, map_zero]
    classical
    have hcoord : ∀ m : M, xElt k p * (s v m) = 0 := by
      intro m
      have := congrArg (fun f : M →₀ TruncPoly k p => f m) hsv
      simpa using this
    let g : M → TruncPoly k p := fun m =>
      if h : s v m = 0 then 0 else Classical.choose (ring_cond p hp (s v m) (hcoord m))
    have hg_spec : ∀ m : M, (xElt k p) ^ (p - 1) * g m = s v m := by
      intro m
      dsimp [g]
      split_ifs with h
      · rw [mul_zero, h]
      · exact Classical.choose_spec (ring_cond p hp (s v m) (hcoord m))
    let u : M →₀ TruncPoly k p :=
      ∑ m ∈ (s v).support, Finsupp.single m (g m)
    refine ⟨Finsupp.linearCombination (TruncPoly k p) id u, ?_⟩
    rw [← map_smul, ← hs_eq v]
    congr 1
    ext m
    simp only [u, Finsupp.smul_apply, smul_eq_mul, Finsupp.finsetSum_apply,
      Finsupp.single_apply, Finset.mul_sum]
    by_cases hm : m ∈ (s v).support
    · rw [Finset.sum_eq_single m]
      · simp [hg_spec m]
      · intro b _ hb; simp [hb]
      · intro hnot; exact absurd hm hnot
    · rw [Finset.sum_eq_zero]
      · rw [Finsupp.notMem_support_iff.mp hm]
      · intro b hb
        have hbm : b ≠ m := fun h => hm (h ▸ hb)
        simp [hbm]
  have hcond_imp_free :
      (∀ v : M, xElt k p • v = 0 → ∃ w : M, (xElt k p) ^ (p - 1) • w = v) →
      Module.Free (TruncPoly k p) M := by
    intro hcond
    let _ : Module k M := Module.compHom M
      ((Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial k) ^ p} : Set (Polynomial k)))).comp
        Polynomial.C)
    have hsmul_C : ∀ (c : k) (m : M),
        c • m = Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ p})
          (Polynomial.C c) • m :=
      fun _ _ => rfl
    have hsmul_x_comm : ∀ (c : k) (m : M), xElt k p • (c • m) = c • (xElt k p • m) := by
      intro c m
      rw [hsmul_C, hsmul_C, ← mul_smul, ← mul_smul, mul_comm]
    let xLin : M →ₗ[k] M :=
      { toFun := fun m => xElt k p • m
        map_add' := fun a b => smul_add _ a b
        map_smul' := fun c m => hsmul_x_comm c m }
    let N : Submodule k M := LinearMap.range xLin
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl N
    let b := Module.Basis.ofVectorSpace k W
    let φ : (Module.Basis.ofVectorSpaceIndex k W →₀ TruncPoly k p) →ₗ[TruncPoly k p] M :=
      Finsupp.linearCombination (TruncPoly k p) (fun i => (b i : M))
    have hsurj : Function.Surjective φ := by
      intro v
      suffices hiter : ∀ n : ℕ, ∃ s ∈ LinearMap.range φ, ∃ u : M, v = s + (xElt k p) ^ n • u by
        rcases hiter p with ⟨s, ⟨f, rfl⟩, u, hv⟩
        have hzero : (xElt k p) ^ p • u = 0 := by
          rw [xElt_pow_eq_zero]
          exact zero_smul (TruncPoly k p) u
        rw [hzero, add_zero] at hv
        exact ⟨f, hv.symm⟩
      intro n
      induction n with
      | zero =>
        exact ⟨0, Submodule.zero_mem _, v, by simp⟩
      | succ n ih =>
        rcases ih with ⟨s, hs, u, hv⟩
        have hu_mem : u ∈ W ⊔ N := by rw [hW.symm.sup_eq_top]; trivial
        rw [Submodule.mem_sup] at hu_mem
        rcases hu_mem with ⟨w, hw, y, ⟨u', rfl⟩, rfl⟩
        have hw_mem : w ∈ LinearMap.range φ := by
          have hw_eq : (⟨w, hw⟩ : W) = ∑ i ∈ (b.repr ⟨w, hw⟩).support,
              (b.repr ⟨w, hw⟩ i) • b i := by
            simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
              (b.linearCombination_repr ⟨w, hw⟩).symm
          have hw_val : w = ∑ i ∈ (b.repr ⟨w, hw⟩).support,
              (b.repr ⟨w, hw⟩ i) • (b i : M) := by
            simpa using congrArg Subtype.val hw_eq
          refine ⟨∑ i ∈ (b.repr ⟨w, hw⟩).support,
            Finsupp.single i (Ideal.Quotient.mk _ (Polynomial.C (b.repr ⟨w, hw⟩ i))), ?_⟩
          rw [map_sum]
          conv_rhs => rw [hw_val]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [φ, hsmul_C]
        refine ⟨s + (xElt k p) ^ n • w,
          Submodule.add_mem _ hs (Submodule.smul_mem _ _ hw_mem), u', ?_⟩
        rw [hv, smul_add, ← add_assoc]
        congr 1
        change (xElt k p) ^ n • (xElt k p • u') = (xElt k p) ^ (n + 1) • u'
        rw [← mul_smul, ← pow_succ]
    have hinj : Function.Injective φ := by
      classical
      rw [injective_iff_map_eq_zero]
      intro f hf
      by_contra hf_ne
      have hex_nz : ∃ m : ℕ, ∃ hm : m < p, ∃ i ∈ f.support, coeffR m hm (f i) ≠ 0 := by
        obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hf_ne
        have hfi : f i ≠ 0 := Finsupp.mem_support_iff.mp hi
        by_contra hall
        push Not at hall
        exact hfi ((coeffR_eq_zero_iff p (f i)).mpr fun m hm => hall m hm i hi)
      let m := Nat.find hex_nz
      obtain ⟨hm_lt, i₀, hi₀_supp, hi₀_ne⟩ := Nat.find_spec hex_nz
      have hm_min : ∀ j : ℕ, ∀ hj : j < m, ∀ i : _, coeffR j (lt_trans hj hm_lt) (f i) = 0 := by
        intro j hj i
        by_cases hi : i ∈ f.support
        · by_contra hne
          exact Nat.find_min hex_nz hj ⟨lt_trans hj hm_lt, i, hi, hne⟩
        · rw [Finsupp.notMem_support_iff.mp hi, coeffR_zero p]
      have hfac : ∀ i ∈ f.support, ∃ g : TruncPoly k p,
          f i = (xElt k p) ^ m *
            (Ideal.Quotient.mk _ (Polynomial.C (coeffR m hm_lt (f i))) + xElt k p * g) := by
        intro i _
        exact factor_out p (f i) m hm_lt (fun j hj => hm_min j hj i)
      let gfun : Module.Basis.ofVectorSpaceIndex k W → TruncPoly k p := fun i =>
        if h : i ∈ f.support then Classical.choose (hfac i h) else 0
      let v : M := ∑ i ∈ f.support, (coeffR m hm_lt (f i)) • (b i : M)
      let tail : M := ∑ i ∈ f.support, gfun i • (b i : M)
      have hv_W : v ∈ W := Submodule.sum_mem W fun i _ => Submodule.smul_mem W _ (b i).2
      have hv_ne : v ≠ 0 := by
        intro hv0
        have hv0_sub : (∑ i ∈ f.support, (coeffR m hm_lt (f i)) • b i : W) = 0 := by
          apply Subtype.ext
          simpa [v] using hv0
        have hli := Fintype.linearIndependent_iff.mp (b.linearIndependent.comp
          (fun x : f.support => x.1) Subtype.val_injective)
        have hsum_sub : ∑ x : f.support, coeffR m hm_lt (f x.1) • b x.1 = 0 := by
          rw [Finset.sum_coe_sort f.support (fun i => coeffR m hm_lt (f i) • b i)]
          exact hv0_sub
        exact hi₀_ne (hli (fun x => coeffR m hm_lt (f x.1)) hsum_sub ⟨i₀, hi₀_supp⟩)
      have hφ_eq : φ f = (xElt k p) ^ m • (v + xElt k p • tail) := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        dsimp only [v, tail]
        rw [Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hspec := Classical.choose_spec (hfac i hi)
        have hgf : gfun i = Classical.choose (hfac i hi) := dif_pos hi
        change f i • (b i : M) = _
        conv_lhs => rw [hspec]
        rw [mul_smul, add_smul, ← hsmul_C, mul_smul, ← hgf]
      have hv_N : v ∈ N := by
        rw [hf] at hφ_eq
        rcases Nat.eq_zero_or_pos m with hm0 | hmpos
        · rw [hm0, pow_zero, one_smul] at hφ_eq
          refine ⟨-tail, ?_⟩
          change xElt k p • (-tail) = v
          rw [smul_neg]
          exact (eq_neg_of_add_eq_zero_left hφ_eq.symm).symm
        · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
          have hm'_lt : m' + 1 < p := by omega
          rw [hm'] at hφ_eq
          rcases ker_pow_subset_im p hp hcond (m' + 1) (Nat.succ_pos _) (le_of_lt hm'_lt)
            (v + xElt k p • tail) hφ_eq.symm with ⟨y, hy⟩
          have hexp : p - (m' + 1) = (p - (m' + 2)) + 1 := by omega
          rw [hexp, pow_succ'] at hy
          refine ⟨(xElt k p) ^ (p - (m' + 2)) • y - tail, ?_⟩
          change xElt k p • ((xElt k p) ^ (p - (m' + 2)) • y - tail) = v
          rw [smul_sub, ← mul_smul, hy, add_sub_cancel_right]
      have hv_zero : v = 0 := by
        have hmem : v ∈ W ⊓ N := ⟨hv_W, hv_N⟩
        rw [hW.symm.inf_eq_bot] at hmem
        exact hmem
      exact hv_ne hv_zero
    exact Module.Free.of_equiv (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩)
  exact ⟨⟨fun h => hcond_imp_free (hproj_imp_cond h), hfree_imp_proj⟩,
    ⟨hproj_imp_cond, fun h => hfree_imp_proj (hcond_imp_free h)⟩⟩
