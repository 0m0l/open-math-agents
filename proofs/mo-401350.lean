import OMAStatements.S_mo_401350

open OMA.S_mo_401350

open scoped Classical

section Echelon

variable {M ι κ k : Type*} [Field k] [AddCommGroup M] [Module k M] [LinearOrder κ]

lemma fd_of_coords (c : ι → M →ₗ[k] k) (hext : ∀ v : M, (∀ μ, c μ v = 0) → v = 0)
    (T : Finset ι) (V : Submodule k M)
    (hV : ∀ v ∈ V, ∀ μ, c μ v ≠ 0 → μ ∈ T) : FiniteDimensional k V := by
  let Φ : V →ₗ[k] (T → k) := LinearMap.pi (fun μ : T => (c μ).comp V.subtype)
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 : ∀ μ, c μ (v : M) = 0 := by
      intro μ
      by_cases hμ : μ ∈ T
      · have := congrFun hv ⟨μ, hμ⟩
        simpa [Φ] using this
      · by_contra hne
        exact hμ (hV v v.2 μ hne)
    exact Subtype.ext (hext _ h0)
  exact Module.Finite.of_injective Φ hinj

lemma finrank_step (c : M →ₗ[k] k) (V V' : Submodule k M) [FiniteDimensional k V]
    (hV' : V' = V ⊓ LinearMap.ker c) :
    Module.finrank k V = Module.finrank k V' + (if ∃ v ∈ V, c v ≠ 0 then 1 else 0) := by
  have hle : V' ≤ V := by rw [hV']; exact inf_le_left
  have : FiniteDimensional k V' := Submodule.finiteDimensional_of_le hle
  split_ifs with h
  · obtain ⟨v₀, hv₀, hne⟩ := h
    have hsp : V = V' ⊔ Submodule.span k {v₀} := by
      apply le_antisymm
      · intro v hv
        have : v - (c v / c v₀) • v₀ ∈ V' := by
          rw [hV']
          refine ⟨V.sub_mem hv (V.smul_mem _ hv₀), ?_⟩
          simp [LinearMap.mem_ker, hne]
        have h2 : v = (v - (c v / c v₀) • v₀) + (c v / c v₀) • v₀ := by abel
        rw [h2]
        exact Submodule.add_mem_sup this (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      · exact sup_le hle (Submodule.span_le.2 (by simpa using hv₀))
    have hdisj : V' ⊓ Submodule.span k {v₀} = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hx1, hx2⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx2
      have h3 : c (a • v₀) = 0 := by
        have := hx1; rw [hV'] at this; exact this.2
      have ha : a = 0 := by
        simpa [hne] using h3
      simp [ha]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V' (Submodule.span k {v₀})
    rw [hdisj, ← hsp, finrank_bot, finrank_span_singleton (by
      intro h0; apply hne; simp [h0])] at h1
    omega
  · have : V = V' := by
      apply le_antisymm
      · intro v hv
        rw [hV']
        refine ⟨hv, ?_⟩
        push Not at h
        simpa [LinearMap.mem_ker] using h v hv
      · exact hle
    rw [this]; simp

lemma echelon (c : ι → M →ₗ[k] k) (hext : ∀ v : M, (∀ μ, c μ v = 0) → v = 0)
    (key : ι → κ) (hkey : Function.Injective key) (T : Finset ι) :
    ∀ (V : Submodule k M), (∀ v ∈ V, ∀ μ, c μ v ≠ 0 → μ ∈ T) →
    Module.finrank k V =
      (T.filter (fun μ => ∃ v ∈ V, c μ v ≠ 0 ∧ ∀ ν, c ν v ≠ 0 → key ν ≤ key μ)).card := by
  induction T using Finset.induction_on_max_value key with
  | empty =>
    intro V hV
    have : V = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      refine (Submodule.mem_bot k).2 (hext v fun μ => ?_)
      by_contra hne
      simpa using hV v hv μ hne
    subst this
    simp
  | insert t T0 ht hmax ih =>
    intro V hV
    have := fd_of_coords c hext (insert t T0) V hV
    set V' := V ⊓ LinearMap.ker (c t) with hV'
    have hV'sup : ∀ v ∈ V', ∀ μ, c μ v ≠ 0 → μ ∈ T0 := by
      intro v hv μ hμ
      have h1 := hV v hv.1 μ hμ
      have h2 : c t v = 0 := hv.2
      rw [Finset.mem_insert] at h1
      rcases h1 with rfl | h1
      · exact absurd h2 hμ
      · exact h1
    have hstep := finrank_step (c t) V V' hV'
    rw [ih V' hV'sup] at hstep
    rw [hstep, Finset.filter_insert]
    have hlt : ∀ x ∈ T0, key x < key t := fun x hx =>
      lt_of_le_of_ne (hmax x hx) (fun h => ht (hkey h ▸ hx))
    have hfilt : T0.filter (fun μ => ∃ v ∈ V', c μ v ≠ 0 ∧ ∀ ν, c ν v ≠ 0 → key ν ≤ key μ) =
        T0.filter (fun μ => ∃ v ∈ V, c μ v ≠ 0 ∧ ∀ ν, c ν v ≠ 0 → key ν ≤ key μ) := by
      apply Finset.filter_congr
      intro μ hμ
      constructor
      · rintro ⟨v, hv, h1, h2⟩; exact ⟨v, hv.1, h1, h2⟩
      · rintro ⟨v, hv, h1, h2⟩
        refine ⟨v, ⟨hv, ?_⟩, h1, h2⟩
        by_contra hvt
        have := h2 t hvt
        exact absurd (hlt μ hμ) (not_lt.2 this)
    rw [hfilt]
    by_cases h : ∃ v ∈ V, c t v ≠ 0
    · have hcond : ∃ v ∈ V, c t v ≠ 0 ∧ ∀ ν, c ν v ≠ 0 → key ν ≤ key t := by
        obtain ⟨v, hv, hvt⟩ := h
        refine ⟨v, hv, hvt, fun ν hν => ?_⟩
        have := hV v hv ν hν
        rw [Finset.mem_insert] at this
        rcases this with rfl | h2
        · exact le_rfl
        · exact (hmax ν h2)
      rw [if_pos hcond, if_pos h, Finset.card_insert_of_notMem (fun h => ht (Finset.mem_filter.1 h).1)]
    · rw [if_neg h, if_neg (by
        rintro ⟨v, hv, h1, _⟩; exact h ⟨v, hv, h1⟩)]
      simp

end Echelon

section Leads

variable {k : Type*} [Field k] {n : ℕ}

abbrev Ex (n : ℕ) := Fin (n + 1) →₀ ℕ

noncomputable def Tm (n m : ℕ) : Finset (Ex n) := Finset.finsuppAntidiag Finset.univ m

lemma mem_Tm {m : ℕ} {μ : Ex n} : μ ∈ Tm n m ↔ μ.degree = m := by
  simp [Tm, Finsupp.degree_eq_sum]

lemma hom_iff {P : MvPolynomial (Fin (n + 1)) k} {m : ℕ} :
    P.IsHomogeneous m ↔ ∀ d, P.coeff d ≠ 0 → d.degree = m := by
  constructor
  · intro h d hd
    by_contra hne
    exact hd (h.coeff_eq_zero hne)
  · intro h d hd
    have := h d hd
    rw [Finsupp.degree_eq_weight_one] at this
    exact this

lemma wt_add (lam : Fin (n + 1) → ℤ) (J K : Ex n) : wt lam (J + K) = wt lam J + wt lam K := by
  simp [wt, add_mul, Finset.sum_add_distrib]

noncomputable def keyf (lam : Fin (n + 1) → ℤ) (J : Ex n) : ℤ ×ₗ Lex (Ex n) :=
  toLex (wt lam J, toLex J)

lemma keyf_inj (lam : Fin (n + 1) → ℤ) : Function.Injective (keyf lam) := by
  intro J J' h
  have h' := toLex_inj.1 h
  have h2 : toLex J = toLex J' := congrArg Prod.snd h'
  exact toLex_inj.1 h2

lemma keyf_le_iff (lam : Fin (n + 1) → ℤ) (J J' : Ex n) :
    keyf lam J ≤ keyf lam J' ↔
      wt lam J < wt lam J' ∨ (wt lam J = wt lam J' ∧ toLex J ≤ toLex J') := by
  unfold keyf
  exact Prod.Lex.toLex_le_toLex

lemma wt_le_of_keyf_le (lam : Fin (n + 1) → ℤ) {J J' : Ex n} (h : keyf lam J ≤ keyf lam J') :
    wt lam J ≤ wt lam J' := by
  rcases (keyf_le_iff lam J J').1 h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

lemma keyf_add_le (lam : Fin (n + 1) → ℤ) {J J' : Ex n} (K : Ex n)
    (h : keyf lam J ≤ keyf lam J') : keyf lam (J + K) ≤ keyf lam (J' + K) := by
  rw [keyf_le_iff] at h ⊢
  rw [wt_add, wt_add]
  rcases h with h | ⟨h1, h2⟩
  · left; omega
  · right
    refine ⟨by omega, ?_⟩
    rw [toLex_add, toLex_add]
    exact add_le_add_left h2 _

lemma mem_G {lam : Fin (n + 1) → ℤ} {m : ℕ} {w : ℤ} {v : MvPolynomial (Fin (n + 1)) k} :
    v ∈ G lam m w ↔ ∀ d, v.coeff d ≠ 0 → d.degree = m ∧ wt lam d ≤ w := by
  unfold G
  rw [Submodule.mem_inf, MvPolynomial.mem_homogeneousSubmodule, hom_iff,
    MvPolynomial.mem_restrictSupport_iff]
  constructor
  · rintro ⟨h1, h2⟩ d hd
    exact ⟨h1 d hd, h2 (by simpa using hd)⟩
  · intro h
    exact ⟨fun d hd => (h d hd).1, fun d hd => (h d (by simpa using hd)).2⟩

def IsLd (lam : Fin (n + 1) → ℤ) (P : MvPolynomial (Fin (n + 1)) k) (μ : Ex n) : Prop :=
  P.coeff μ ≠ 0 ∧ ∀ ν, P.coeff ν ≠ 0 → keyf lam ν ≤ keyf lam μ

def Ld (lam : Fin (n + 1) → ℤ) (I : Ideal (MvPolynomial (Fin (n + 1)) k)) : Set (Ex n) :=
  {μ | ∃ P ∈ I, P.IsHomogeneous μ.degree ∧ IsLd lam P μ}

lemma Ld_add (lam : Fin (n + 1) → ℤ) (I : Ideal (MvPolynomial (Fin (n + 1)) k)) {μ : Ex n}
    (hμ : μ ∈ Ld lam I) (e : Ex n) : μ + e ∈ Ld lam I := by
  obtain ⟨P, hP, hhom, hc, hmax⟩ := hμ
  refine ⟨MvPolynomial.monomial e 1 * P, I.mul_mem_left _ hP, ?_, ?_, ?_⟩
  · rw [hom_iff]
    intro d hd
    rw [MvPolynomial.coeff_monomial_mul'] at hd
    split_ifs at hd with hle
    · have h1 := (hom_iff.1 hhom) (d - e) (by simpa using hd)
      have : d = (d - e) + e := (tsub_add_cancel_of_le hle).symm
      rw [this, map_add, h1, map_add]
    · exact absurd rfl hd
  · rw [MvPolynomial.coeff_monomial_mul', if_pos (by simp)]
    simpa using hc
  · intro ν hν
    rw [MvPolynomial.coeff_monomial_mul'] at hν
    split_ifs at hν with hle
    · have h1 := hmax (ν - e) (by simpa using hν)
      have h2 := keyf_add_le lam e h1
      rwa [tsub_add_cancel_of_le hle] at h2
    · exact absurd rfl hν

end Leads

section Dim

variable {k : Type*} [Field k] {n : ℕ}

lemma coords_ext (v : MvPolynomial (Fin (n + 1)) k)
    (h : ∀ μ, MvPolynomial.lcoeff k μ v = 0) : v = 0 :=
  MvPolynomial.ext _ _ (fun μ => by simpa using h μ)

lemma G_supp (lam : Fin (n + 1) → ℤ) (m : ℕ) (w : ℤ) (v : MvPolynomial (Fin (n + 1)) k)
    (hv : v ∈ G lam m w) (μ : Ex n) (hμ : MvPolynomial.lcoeff k μ v ≠ 0) : μ ∈ Tm n m := by
  rw [mem_Tm]
  exact ((mem_G.1 hv) μ (by simpa using hμ)).1

lemma GI_supp (lam : Fin (n + 1) → ℤ) (I : Ideal (MvPolynomial (Fin (n + 1)) k)) (m : ℕ) (w : ℤ)
    (v : MvPolynomial (Fin (n + 1)) k) (hv : v ∈ G lam m w ⊓ I.restrictScalars k) (μ : Ex n)
    (hμ : MvPolynomial.lcoeff k μ v ≠ 0) : μ ∈ Tm n m :=
  G_supp lam m w v hv.1 μ hμ

lemma finrank_G (lam : Fin (n + 1) → ℤ) (m : ℕ) (w : ℤ) :
    Module.finrank k (G lam m w : Submodule k (MvPolynomial (Fin (n + 1)) k)) = ((Tm n m).filter (fun μ => wt lam μ ≤ w)).card := by
  rw [echelon (k := k) (M := MvPolynomial (Fin (n + 1)) k) (ι := Ex n) (fun μ => MvPolynomial.lcoeff k μ) coords_ext (keyf lam) (keyf_inj lam) (Tm n m)
    (G lam m w) (G_supp lam m w)]
  congr 1
  apply Finset.filter_congr
  intro μ hμ
  rw [mem_Tm] at hμ
  constructor
  · rintro ⟨v, hv, h1, _⟩
    exact ((mem_G.1 hv) μ (by simpa using h1)).2
  · intro h
    refine ⟨MvPolynomial.monomial μ 1, ?_, by simp, ?_⟩
    · rw [mem_G]
      intro d hd
      rw [MvPolynomial.coeff_monomial] at hd
      split_ifs at hd with h'
      · subst h'; exact ⟨hμ, h⟩
      · exact absurd rfl hd
    · intro ν hν
      simp only [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial] at hν
      split_ifs at hν with h'
      · subst h'; exact le_rfl
      · exact absurd rfl hν

lemma finrank_GI (lam : Fin (n + 1) → ℤ) (I : Ideal (MvPolynomial (Fin (n + 1)) k)) (m : ℕ)
    (w : ℤ) :
    Module.finrank k (G lam m w ⊓ I.restrictScalars k : Submodule k (MvPolynomial (Fin (n + 1)) k)) =
      ((Tm n m).filter (fun μ => wt lam μ ≤ w ∧ μ ∈ Ld lam I)).card := by
  rw [echelon (k := k) (M := MvPolynomial (Fin (n + 1)) k) (ι := Ex n) (fun μ => MvPolynomial.lcoeff k μ) coords_ext (keyf lam) (keyf_inj lam) (Tm n m)
    (G lam m w ⊓ I.restrictScalars k) (GI_supp lam I m w)]
  congr 1
  apply Finset.filter_congr
  intro μ hμ
  rw [mem_Tm] at hμ
  constructor
  · rintro ⟨v, ⟨hvG, hvI⟩, h1, h2⟩
    refine ⟨((mem_G.1 hvG) μ (by simpa using h1)).2, v, hvI, ?_, by simpa using h1, ?_⟩
    · rw [hom_iff]
      intro d hd
      exact ((mem_G.1 hvG) d hd).1.trans hμ.symm
    · intro ν hν
      exact h2 ν (by simpa using hν)
  · rintro ⟨hw, P, hP, hhom, hc, hmax⟩
    refine ⟨P, ⟨mem_G.2 ?_, hP⟩, by simpa using hc, fun ν hν => hmax ν (by simpa using hν)⟩
    intro d hd
    refine ⟨(hom_iff.1 hhom d hd).trans hμ, ?_⟩
    exact (wt_le_of_keyf_le lam (hmax d hd)).trans hw

lemma finrank_F_add (lam : Fin (n + 1) → ℤ) (I : Ideal (MvPolynomial (Fin (n + 1)) k)) (m : ℕ)
    (w : ℤ) :
    Module.finrank k (F lam I m w) +
      Module.finrank k (G lam m w ⊓ I.restrictScalars k : Submodule k (MvPolynomial (Fin (n + 1)) k)) =
      Module.finrank k (G lam m w : Submodule k (MvPolynomial (Fin (n + 1)) k)) := by
  have hfd : FiniteDimensional k (G lam m w) :=
    fd_of_coords (k := k) (M := MvPolynomial (Fin (n + 1)) k) (ι := Ex n) (fun μ => MvPolynomial.lcoeff k μ) coords_ext (Tm n m) _ (G_supp lam m w)
  have h := LinearMap.finrank_range_add_finrank_ker ((I.restrictScalars k).mkQ.domRestrict (G lam m w))
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at h
  have h2 : Module.finrank k ((I.restrictScalars k).comap (G lam m w).subtype) =
      Module.finrank k (G lam m w ⊓ I.restrictScalars k : Submodule k (MvPolynomial (Fin (n + 1)) k)) := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
  rw [h2] at h
  exact h

end Dim

section Comb

variable {n : ℕ}

def EP (f : ℕ → ℤ) : Prop :=
  ∃ (p : Polynomial ℚ) (M : ℕ), ∀ m : ℕ, M ≤ m → ((f m : ℤ) : ℚ) = p.eval (m : ℚ)

lemma EP.add {f g : ℕ → ℤ} (hf : EP f) (hg : EP g) : EP (fun m => f m + g m) := by
  obtain ⟨p, M, hp⟩ := hf
  obtain ⟨q, N, hq⟩ := hg
  refine ⟨p + q, max M N, fun m hm => ?_⟩
  push_cast
  rw [hp m (le_of_max_le_left hm), hq m (le_of_max_le_right hm), Polynomial.eval_add]

lemma EP.sub {f g : ℕ → ℤ} (hf : EP f) (hg : EP g) : EP (fun m => f m - g m) := by
  obtain ⟨p, M, hp⟩ := hf
  obtain ⟨q, N, hq⟩ := hg
  refine ⟨p - q, max M N, fun m hm => ?_⟩
  push_cast
  rw [hp m (le_of_max_le_left hm), hq m (le_of_max_le_right hm), Polynomial.eval_sub]

lemma EP.zero : EP (fun _ => 0) := ⟨0, 0, fun m _ => by simp⟩

lemma EP.const_mul (c : ℤ) {f : ℕ → ℤ} (hf : EP f) : EP (fun m => c * f m) := by
  obtain ⟨p, M, hp⟩ := hf
  refine ⟨Polynomial.C (c : ℚ) * p, M, fun m hm => ?_⟩
  push_cast
  rw [hp m hm, Polynomial.eval_mul, Polynomial.eval_C]

lemma EP.congr {f g : ℕ → ℤ} (hf : EP f) (h : ∃ M, ∀ m, M ≤ m → f m = g m) : EP g := by
  obtain ⟨p, M, hp⟩ := hf
  obtain ⟨N, hN⟩ := h
  refine ⟨p, max M N, fun m hm => ?_⟩
  rw [← hN m (le_of_max_le_right hm), hp m (le_of_max_le_left hm)]

lemma EP.shift {f : ℕ → ℤ} (hf : EP f) (c : ℕ) : EP (fun m => f (m - c)) := by
  obtain ⟨p, M, hp⟩ := hf
  refine ⟨p.comp (Polynomial.X - Polynomial.C (c : ℚ)), M + c, fun m hm => ?_⟩
  have hcm : c ≤ m := by omega
  rw [hp (m - c) (by omega), Polynomial.eval_comp]
  simp [Nat.cast_sub hcm]

lemma poly_choose (a j : ℕ) :
    ∃ p : Polynomial ℚ, ∀ d : ℕ, (((d + a).choose j : ℕ) : ℚ) = p.eval (d : ℚ) := by
  refine ⟨Polynomial.C (1 / (j.factorial : ℚ)) *
    (descPochhammer ℚ j).comp (Polynomial.X + Polynomial.C (a : ℚ)), fun d => ?_⟩
  have h1 := descPochhammer_eval_eq_descFactorial ℚ (d + a) j
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (d + a) j
  have hf : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X]
  have h3 : ((d : ℚ) + a) = ((d + a : ℕ) : ℚ) := by push_cast; ring
  rw [h3, h1, h2]
  push_cast
  field_simp

lemma degree_sub' {g μ : Ex n} (h : g ≤ μ) : (μ - g).degree = μ.degree - g.degree := by
  have hμ : μ = g + (μ - g) := (add_tsub_cancel_of_le h).symm
  have h2 : μ.degree = g.degree + (μ - g).degree := by
    conv_lhs => rw [hμ]
    exact map_add _ _ _
  omega

lemma degree_le_of_le {g μ : Ex n} (h : g ≤ μ) : g.degree ≤ μ.degree := by
  have := degree_sub' h
  have hμ : μ = g + (μ - g) := (add_tsub_cancel_of_le h).symm
  have h2 : μ.degree = g.degree + (μ - g).degree := by
    conv_lhs => rw [hμ]
    exact map_add _ _ _
  omega

lemma sum_shift {β : Type*} [AddCommMonoid β] (g : Ex n) (m : ℕ) (hm : g.degree ≤ m)
    (f : Ex n → β) :
    ∑ μ ∈ (Tm n m).filter (fun μ => g ≤ μ), f μ = ∑ ν ∈ Tm n (m - g.degree), f (g + ν) := by
  refine Finset.sum_nbij' (fun μ => μ - g) (fun ν => g + ν) ?_ ?_ ?_ ?_ ?_
  · intro μ hμ
    rw [Finset.mem_filter, mem_Tm] at hμ
    rw [mem_Tm, degree_sub' hμ.2, hμ.1]
  · intro ν hν
    rw [mem_Tm] at hν
    rw [Finset.mem_filter, mem_Tm]
    refine ⟨?_, le_add_right le_rfl⟩
    rw [map_add, hν]
    omega
  · intro μ hμ
    rw [Finset.mem_filter] at hμ
    exact add_tsub_cancel_of_le hμ.2
  · intro ν _
    exact add_tsub_cancel_left g ν
  · intro μ hμ
    rw [Finset.mem_filter] at hμ
    rw [add_tsub_cancel_of_le hμ.2]

lemma Tm_zero : Tm n 0 = {0} := by
  ext μ
  rw [mem_Tm, Finset.mem_singleton, Finsupp.degree_eq_sum, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext i
    exact h i (Finset.mem_univ i)
  · rintro rfl i _
    rfl

noncomputable def Ncnt (n d : ℕ) : ℕ := (Tm n d).card

noncomputable def Scnt (n d : ℕ) (i : Fin (n + 1)) : ℕ := ∑ μ ∈ Tm n d, μ i

lemma sum_Scnt (d : ℕ) : ∑ i, Scnt n d i = d * Ncnt n d := by
  unfold Scnt Ncnt
  rw [Finset.sum_comm]
  have : ∀ μ ∈ Tm n d, ∑ i, μ i = d := by
    intro μ hμ
    rw [mem_Tm, Finsupp.degree_eq_sum] at hμ
    exact hμ
  rw [Finset.sum_congr rfl this]
  simp [mul_comm]

lemma Scnt_succ (d : ℕ) (i : Fin (n + 1)) : Scnt n (d + 1) i = Scnt n d i + Ncnt n d := by
  unfold Scnt Ncnt
  have hdeg : (Finsupp.single i 1 : Ex n).degree = 1 := Finsupp.degree_single i 1
  have h1 : ∑ μ ∈ Tm n (d + 1), μ i =
      ∑ μ ∈ (Tm n (d + 1)).filter (fun μ => Finsupp.single i 1 ≤ μ), μ i := by
    rw [← Finset.sum_filter_add_sum_filter_not (Tm n (d + 1)) (fun μ => Finsupp.single i 1 ≤ μ)]
    have : ∑ μ ∈ (Tm n (d + 1)).filter (fun μ => ¬ Finsupp.single i 1 ≤ μ), μ i = 0 := by
      apply Finset.sum_eq_zero
      intro μ hμ
      rw [Finset.mem_filter, Finsupp.single_le_iff] at hμ
      omega
    rw [this, add_zero]
  rw [h1, sum_shift (Finsupp.single i 1) (d + 1) (by rw [hdeg]; omega) (fun μ => μ i)]
  have : d + 1 - (Finsupp.single i 1 : Ex n).degree = d := by rw [hdeg]; omega
  rw [this]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finset.sum_add_distrib]
  simp [add_comm]

lemma counting (d : ℕ) :
    Ncnt n d = (d + n).choose n ∧ ∀ i : Fin (n + 1), Scnt n d i = (d + n).choose (n + 1) := by
  induction d with
  | zero =>
    refine ⟨?_, fun i => ?_⟩
    · simp [Ncnt, Tm_zero]
    · simp [Scnt, Tm_zero]
  | succ d ih =>
    have hS : ∀ i : Fin (n + 1), Scnt n (d + 1) i = (d + 1 + n).choose (n + 1) := by
      intro i
      rw [Scnt_succ, ih.2 i, ih.1]
      have := Nat.choose_succ_succ (d + n) n
      rw [show d + 1 + n = (d + n) + 1 by omega, this]
      ring
    refine ⟨?_, hS⟩
    have h1 := sum_Scnt (n := n) (d + 1)
    simp only [hS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have h2 := Nat.choose_succ_right_eq (d + 1 + n) n
    have h3 : d + 1 + n - n = d + 1 := by omega
    rw [h3] at h2
    have h4 : (d + 1) * Ncnt n (d + 1) = (d + 1) * (d + 1 + n).choose n := by
      rw [← h1, mul_comm (n + 1), h2, mul_comm]
    exact Nat.eq_of_mul_eq_mul_left (by omega) h4

end Comb

section Fin

variable {n : ℕ}

lemma EP_N : EP (fun d => (Ncnt n d : ℤ)) := by
  obtain ⟨p, hp⟩ := poly_choose n n
  refine ⟨p, 0, fun m _ => ?_⟩
  show (((Ncnt n m : ℕ) : ℤ) : ℚ) = _
  rw [(counting m).1]
  simpa using hp m

lemma EP_S : EP (fun d => (((d + n).choose (n + 1) : ℕ) : ℤ)) := by
  obtain ⟨p, hp⟩ := poly_choose n (n + 1)
  refine ⟨p, 0, fun m _ => ?_⟩
  simpa using hp m

noncomputable def Asum (lam : Fin (n + 1) → ℤ) (d : ℕ) : ℤ := ∑ μ ∈ Tm n d, wt lam μ

lemma Asum_eq (lam : Fin (n + 1) → ℤ) (d : ℕ) :
    Asum lam d = (∑ i, lam i) * (((d + n).choose (n + 1) : ℕ) : ℤ) := by
  unfold Asum wt
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul, mul_comm]
  congr 1
  rw [← (counting d).2 i]
  unfold Scnt
  push_cast
  rfl

lemma EP_A (lam : Fin (n + 1) → ℤ) : EP (Asum lam) := by
  have := EP_S (n := n) |>.const_mul (∑ i, lam i)
  exact this.congr ⟨0, fun m _ => by rw [Asum_eq]⟩

noncomputable def sg (lam : Fin (n + 1) → ℤ) (g : Ex n) (m : ℕ) : ℤ :=
  ∑ μ ∈ (Tm n m).filter (fun μ => g ≤ μ), wt lam μ

lemma EP_sg (lam : Fin (n + 1) → ℤ) (g : Ex n) : EP (sg lam g) := by
  have h1 : EP (fun d => wt lam g * (Ncnt n d : ℤ) + Asum lam d) :=
    (EP_N.const_mul _).add (EP_A lam)
  have h2 := h1.shift g.degree
  refine h2.congr ⟨g.degree, fun m hm => ?_⟩
  unfold sg
  rw [sum_shift g m hm]
  simp only [wt_add, Finset.sum_add_distrib, Finset.sum_const, Ncnt, Asum, nsmul_eq_mul]
  ring

lemma sum_filter_or {α β : Type*} [AddCommGroup β] (T : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] [DecidablePred (fun x => p x ∨ q x)]
    [DecidablePred (fun x => p x ∧ q x)] (f : α → β) :
    ∑ x ∈ T.filter (fun x => p x ∨ q x), f x =
      ∑ x ∈ T.filter p, f x + ∑ x ∈ T.filter q, f x -
        ∑ x ∈ T.filter (fun x => p x ∧ q x), f x := by
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hp : p x <;> by_cases hq : q x <;> simp [hp, hq]

noncomputable def bsum (lam : Fin (n + 1) → ℤ) (Gen : Finset (Ex n)) (m : ℕ) : ℤ :=
  ∑ μ ∈ (Tm n m).filter (fun μ => ∃ g ∈ Gen, g ≤ μ), wt lam μ

lemma bsum_empty (lam : Fin (n + 1) → ℤ) (m : ℕ) : bsum lam ∅ m = 0 := by
  simp [bsum]

lemma EP_bsum (lam : Fin (n + 1) → ℤ) :
    ∀ (r : ℕ) (Gen : Finset (Ex n)), Gen.card ≤ r → EP (bsum lam Gen) := by
  intro r
  induction r with
  | zero =>
    intro Gen h
    have : Gen = ∅ := Finset.card_eq_zero.1 (by omega)
    subst this
    exact EP.zero.congr ⟨0, fun m _ => (bsum_empty lam m).symm⟩
  | succ r ih =>
    intro Gen hcard
    by_cases hE : Gen = ∅
    · subst hE
      exact EP.zero.congr ⟨0, fun m _ => (bsum_empty lam m).symm⟩
    · obtain ⟨g, hg⟩ := Finset.nonempty_iff_ne_empty.2 hE
      have hc0 : (Gen.erase g).card ≤ r := by
        rw [Finset.card_erase_of_mem hg]; omega
      have hc1 : ((Gen.erase g).image (fun g' => g ⊔ g')).card ≤ r :=
        Finset.card_image_le.trans hc0
      have hEP := ((ih (Gen.erase g) hc0).add (EP_sg lam g)).sub (ih _ hc1)
      refine hEP.congr ⟨0, fun m _ => ?_⟩
      have e1 : ∀ μ : Ex n, (∃ g' ∈ Gen, g' ≤ μ) ↔ ((∃ g' ∈ Gen.erase g, g' ≤ μ) ∨ g ≤ μ) := by
        intro μ
        constructor
        · rintro ⟨g', hg', hle⟩
          by_cases h : g' = g
          · subst h; exact Or.inr hle
          · exact Or.inl ⟨g', Finset.mem_erase.2 ⟨h, hg'⟩, hle⟩
        · rintro (⟨g', h1, h2⟩ | h)
          · exact ⟨g', Finset.mem_of_mem_erase h1, h2⟩
          · exact ⟨g, hg, h⟩
      have e2 : ∀ μ : Ex n, ((∃ g' ∈ Gen.erase g, g' ≤ μ) ∧ g ≤ μ) ↔
          ∃ h ∈ (Gen.erase g).image (fun g' => g ⊔ g'), h ≤ μ := by
        intro μ
        constructor
        · rintro ⟨⟨g', h1, h2⟩, h3⟩
          exact ⟨g ⊔ g', Finset.mem_image_of_mem _ h1, sup_le h3 h2⟩
        · rintro ⟨h, hh, hle⟩
          obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hh
          exact ⟨⟨g', hg', le_trans le_sup_right hle⟩, le_trans le_sup_left hle⟩
      have hA : bsum lam Gen m = ∑ μ ∈ (Tm n m).filter
          (fun μ => (∃ g' ∈ Gen.erase g, g' ≤ μ) ∨ g ≤ μ), wt lam μ := by
        unfold bsum
        exact Finset.sum_congr (Finset.filter_congr (fun μ _ => e1 μ)) (fun _ _ => rfl)
      have hB : bsum lam ((Gen.erase g).image (fun g' => g ⊔ g')) m = ∑ μ ∈ (Tm n m).filter
          (fun μ => (∃ g' ∈ Gen.erase g, g' ≤ μ) ∧ g ≤ μ), wt lam μ := by
        unfold bsum
        exact (Finset.sum_congr (Finset.filter_congr (fun μ _ => (e2 μ).symm)) (fun _ _ => rfl))
      rw [hA, sum_filter_or, hB]
      rfl

lemma Ld_fg {k : Type*} [Field k] (lam : Fin (n + 1) → ℤ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) k)) :
    ∃ Gen : Finset (Ex n), ∀ μ, μ ∈ Ld lam I ↔ ∃ g ∈ Gen, g ≤ μ := by
  let U := Ld lam I
  let B : Set (Ex n) := {μ | μ ∈ U ∧ ∀ ν ∈ U, ν ≤ μ → ν = μ}
  have hB : B.Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro a ha b hb hab hle
    exact hab (hb.2 a ha.1 hle)
  refine ⟨hB.toFinset, fun μ => ⟨fun hμ => ?_, fun ⟨g, hg, hle⟩ => ?_⟩⟩
  · obtain ⟨b, hbmem, hbmin⟩ :=
      (wellFounded_lt (α := Ex n)).has_min {ν | ν ∈ U ∧ ν ≤ μ} ⟨μ, hμ, le_rfl⟩
    refine ⟨b, hB.mem_toFinset.2 ⟨hbmem.1, fun ν hν hνb => ?_⟩, hbmem.2⟩
    by_contra hne
    exact hbmin ν ⟨hν, hνb.trans hbmem.2⟩ (lt_of_le_of_ne hνb hne)
  · have hgU : g ∈ U := (hB.mem_toFinset.1 hg).1
    have : μ = g + (μ - g) := (add_tsub_cancel_of_le hle).symm
    rw [this]
    exact Ld_add lam I hgU _

end Fin

section Final

variable {k : Type*} [Field k] {n : ℕ}

lemma finrank_F_eq (lam : Fin (n + 1) → ℤ) (I : Ideal (MvPolynomial (Fin (n + 1)) k)) (m : ℕ)
    (w : ℤ) :
    Module.finrank k (F lam I m w) =
      (((Tm n m).filter (fun μ => μ ∉ Ld lam I)).filter (fun μ => wt lam μ ≤ w)).card := by
  have h := finrank_F_add lam I m w
  rw [finrank_G, finrank_GI] at h
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (Tm n m).filter (fun μ => wt lam μ ≤ w)) (fun μ => μ ∈ Ld lam I)
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  rw [Finset.filter_filter]
  have h3 : ((Tm n m).filter (fun μ => μ ∉ Ld lam I ∧ wt lam μ ≤ w)) =
      (Tm n m).filter (fun μ => wt lam μ ≤ w ∧ ¬ μ ∈ Ld lam I) :=
    Finset.filter_congr (fun μ _ => and_comm)
  rw [h3]
  omega

lemma finsum_wt (lam : Fin (n + 1) → ℤ) (S : Finset (Ex n)) :
    ∑ᶠ w : ℤ, w * (((S.filter (fun μ => wt lam μ ≤ w)).card : ℤ) -
      ((S.filter (fun μ => wt lam μ ≤ w - 1)).card : ℤ)) = ∑ μ ∈ S, wt lam μ := by
  have hjump : ∀ w : ℤ, (((S.filter (fun μ => wt lam μ ≤ w)).card : ℤ) -
      ((S.filter (fun μ => wt lam μ ≤ w - 1)).card : ℤ)) =
      ((S.filter (fun μ => wt lam μ = w)).card : ℤ) := by
    intro w
    have h := Finset.card_filter_add_card_filter_not
      (s := S.filter (fun μ => wt lam μ ≤ w)) (fun μ => wt lam μ ≤ w - 1)
    rw [Finset.filter_filter, Finset.filter_filter] at h
    have e1 : S.filter (fun μ => wt lam μ ≤ w ∧ wt lam μ ≤ w - 1) =
        S.filter (fun μ => wt lam μ ≤ w - 1) := Finset.filter_congr (fun μ _ => by omega)
    have e2 : S.filter (fun μ => wt lam μ ≤ w ∧ ¬ wt lam μ ≤ w - 1) =
        S.filter (fun μ => wt lam μ = w) := Finset.filter_congr (fun μ _ => by omega)
    rw [e1, e2] at h
    omega
  simp_rw [hjump]
  rw [finsum_eq_sum_of_support_subset (s := S.image (wt lam))]
  · rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image (wt lam)) (g := wt lam)
      (fun x hx => Finset.mem_image_of_mem _ hx) (fun μ => wt lam μ)]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.sum_congr rfl (g := fun _ => w) (fun μ hμ => (Finset.mem_filter.1 hμ).2)]
    simp [mul_comm]
  · intro w hw
    rw [Function.mem_support] at hw
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    by_contra hne
    apply hw
    have : S.filter (fun μ => wt lam μ = w) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro μ hμ h
      exact hne ⟨μ, hμ, h⟩
    simp [this]

lemma weightOf_eq (lam : Fin (n + 1) → ℤ) (I : Ideal (MvPolynomial (Fin (n + 1)) k)) (m : ℕ) :
    weightOf lam I m = ∑ μ ∈ (Tm n m).filter (fun μ => μ ∉ Ld lam I), wt lam μ := by
  unfold weightOf
  simp_rw [finrank_F_eq]
  exact finsum_wt lam _

end Final

theorem OMA.solution : type_of% @OMA.S_mo_401350.main := by
  intro k _ n lam I _hI
  obtain ⟨Gen, hGen⟩ := Ld_fg lam I
  have hEP : EP (fun m => Asum lam m - bsum lam Gen m) :=
    (EP_A lam).sub (EP_bsum lam _ Gen le_rfl)
  obtain ⟨p, M, hp⟩ := hEP
  refine ⟨p, M, fun m hm => ?_⟩
  have e : (Tm n m).filter (fun μ => μ ∉ Ld lam I) =
      (Tm n m).filter (fun μ => ¬ ∃ g ∈ Gen, g ≤ μ) :=
    Finset.filter_congr (fun μ _ => by rw [hGen μ])
  have hs := Finset.sum_filter_add_sum_filter_not (Tm n m) (fun μ => ∃ g ∈ Gen, g ≤ μ) (wt lam)
  have key : weightOf lam I m = Asum lam m - bsum lam Gen m := by
    rw [weightOf_eq, e]
    unfold Asum bsum
    linarith
  rw [key]
  exact hp m hm

