import OMAStatements.S_arxiv_2501_17383
import Mathlib.Data.Fin.Tuple.Sort

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_2501_17383_R2

lemma degRevLexLT_irrefl {n : ℕ} (a : OMA.S_arxiv_2501_17383.Exponent n) :
    ¬ OMA.S_arxiv_2501_17383.degRevLexLT a a := by
  rintro (hlt | ⟨_, i, hlt, _⟩) <;> exact Nat.lt_irrefl _ hlt

lemma degRevLexLT_trans {n : ℕ} {a b c : OMA.S_arxiv_2501_17383.Exponent n}
    (hab : OMA.S_arxiv_2501_17383.degRevLexLT a b)
    (hbc : OMA.S_arxiv_2501_17383.degRevLexLT b c) :
    OMA.S_arxiv_2501_17383.degRevLexLT a c := by
  rcases hab with hdeg1 | ⟨hdeg1, i₁, hi₁, hj₁⟩
  · rcases hbc with hdeg2 | ⟨hdeg2, -⟩
    · exact Or.inl (Nat.lt_trans hdeg1 hdeg2)
    · exact Or.inl (hdeg2 ▸ hdeg1)
  · rcases hbc with hdeg2 | ⟨hdeg2, i₂, hi₂, hj₂⟩
    · exact Or.inl (hdeg1.symm ▸ hdeg2)
    · refine Or.inr ⟨hdeg1.trans hdeg2, ?_⟩
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · refine ⟨i₂, ?_, fun j hj => (hj₁ j (lt_trans hlt hj)).trans (hj₂ j hj)⟩
        rw [hj₁ i₂ hlt]
        exact hi₂
      · exact ⟨i₁, Nat.lt_trans hi₂ hi₁, fun j hj => (hj₁ j hj).trans (hj₂ j hj)⟩
      · refine ⟨i₁, ?_, fun j hj => (hj₁ j hj).trans (hj₂ j (lt_trans hgt hj))⟩
        rw [← hj₂ i₁ hgt]
        exact hi₁

lemma degRevLexLT_trichotomy {n : ℕ}
    (a b : OMA.S_arxiv_2501_17383.Exponent n) :
    a = b ∨ OMA.S_arxiv_2501_17383.degRevLexLT a b ∨
      OMA.S_arxiv_2501_17383.degRevLexLT b a := by
  rcases lt_trichotomy a.degree b.degree with hlt | heq | hgt
  · exact Or.inr (Or.inl (Or.inl hlt))
  · by_cases hab : a = b
    · exact Or.inl hab
    · have hne : (Finset.univ.filter (fun k : Fin n => a k ≠ b k)).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        apply hab
        ext k
        by_contra hk
        have hmem : k ∈ Finset.univ.filter (fun k : Fin n => a k ≠ b k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        rw [h] at hmem
        exact Finset.notMem_empty k hmem
      let i := (Finset.univ.filter (fun k : Fin n => a k ≠ b k)).max' hne
      have hi_mem : i ∈ Finset.univ.filter (fun k : Fin n => a k ≠ b k) :=
        Finset.max'_mem _ hne
      have hi_ne : a i ≠ b i := (Finset.mem_filter.mp hi_mem).2
      have htail : ∀ j : Fin n, i < j → a j = b j := by
        intro j hj
        by_contra hjne
        have hj_mem : j ∈ Finset.univ.filter (fun k : Fin n => a k ≠ b k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩
        exact not_le_of_gt hj (Finset.le_max' _ j hj_mem)
      rcases lt_or_gt_of_ne hi_ne with hlt_i | hgt_i
      · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, i, hlt_i, fun j hj => (htail j hj).symm⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨heq, i, hgt_i, htail⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

lemma degRevLexLT_add_right {n : ℕ}
    {a b : OMA.S_arxiv_2501_17383.Exponent n}
    (c : OMA.S_arxiv_2501_17383.Exponent n)
    (h : OMA.S_arxiv_2501_17383.degRevLexLT a b) :
    OMA.S_arxiv_2501_17383.degRevLexLT (a + c) (b + c) := by
  rcases h with hlt | ⟨heq, i, hi, hj⟩
  · left
    rw [map_add, map_add]
    exact Nat.add_lt_add_right hlt _
  · right
    refine ⟨?_, i, ?_, ?_⟩
    · rw [map_add, map_add, heq]
    · simp only [Finsupp.add_apply]
      exact Nat.add_lt_add_right hi _
    · intro j hji
      simp only [Finsupp.add_apply, hj j hji]

lemma degRevLex_add_of_le {n : ℕ}
    {x₁ y₁ x₂ y₂ : OMA.S_arxiv_2501_17383.Exponent n}
    (h₁ : x₁ = y₁ ∨ OMA.S_arxiv_2501_17383.degRevLexLT x₁ y₁)
    (h₂ : x₂ = y₂ ∨ OMA.S_arxiv_2501_17383.degRevLexLT x₂ y₂) :
    (x₁ = y₁ ∧ x₂ = y₂) ∨ OMA.S_arxiv_2501_17383.degRevLexLT (x₁ + x₂) (y₁ + y₂) := by
  rcases h₁ with rfl | hlt₁
  · rcases h₂ with rfl | hlt₂
    · exact Or.inl ⟨rfl, rfl⟩
    · right
      have h := degRevLexLT_add_right x₁ hlt₂
      simpa only [add_comm] using h
  · rcases h₂ with rfl | hlt₂
    · exact Or.inr (degRevLexLT_add_right x₂ hlt₁)
    · right
      have hlt_a := degRevLexLT_add_right x₂ hlt₁
      have hlt_b : OMA.S_arxiv_2501_17383.degRevLexLT (y₁ + x₂) (y₁ + y₂) := by
        simpa only [add_comm] using degRevLexLT_add_right y₁ hlt₂
      exact degRevLexLT_trans hlt_a hlt_b

lemma exists_degRevLex_max {n : ℕ}
    {S : Finset (OMA.S_arxiv_2501_17383.Exponent n)} (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ c ∈ S, c = m ∨ OMA.S_arxiv_2501_17383.degRevLexLT c m := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert x T hx ih =>
    rcases T.eq_empty_or_nonempty with rfl | hT
    · refine ⟨x, Finset.mem_singleton_self x, ?_⟩
      intro c hc
      exact Or.inl (Finset.mem_singleton.mp hc)
    · obtain ⟨m, hmT, hm_max⟩ := ih hT
      rcases degRevLexLT_trichotomy x m with rfl | hxm | hmx
      · refine ⟨x, Finset.mem_insert_self x T, ?_⟩
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hcT
        · exact Or.inl rfl
        · exact hm_max c hcT
      · refine ⟨m, Finset.mem_insert_of_mem hmT, ?_⟩
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hcT
        · exact Or.inr hxm
        · exact hm_max c hcT
      · refine ⟨x, Finset.mem_insert_self x T, ?_⟩
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hcT
        · exact Or.inl rfl
        · rcases hm_max c hcT with rfl | hcm
          · exact Or.inr hmx
          · exact Or.inr (degRevLexLT_trans hcm hmx)

lemma degRevLexLT_single_zero {n : ℕ} (hn : 0 < n) (D : ℕ)
    (c : OMA.S_arxiv_2501_17383.Exponent n) (hc : c.degree = D) :
    c = Finsupp.single (⟨0, hn⟩ : Fin n) D ∨
      OMA.S_arxiv_2501_17383.degRevLexLT c (Finsupp.single (⟨0, hn⟩ : Fin n) D) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : OMA.S_arxiv_2501_17383.Exponent n := Finsupp.single i₀ D
  have he₀ : e₀.degree = D := Finsupp.degree_single i₀ D
  rcases degRevLexLT_trichotomy c e₀ with hce | hlt | hgt
  · exact Or.inl hce
  · exact Or.inr hlt
  · exfalso
    rcases hgt with hdeg | ⟨_, i, hi, hj⟩
    · rw [he₀, hc] at hdeg
      exact Nat.lt_irrefl D hdeg
    · have hi0 : i = i₀ := by
        by_contra hne
        have hzero : e₀ i = 0 := by simp [e₀, Finsupp.single_apply, Ne.symm hne]
        exact Nat.not_lt_zero (c i) (hzero ▸ hi)
      subst hi0
      have hczero : ∀ k : Fin n, k ≠ i₀ → c k = 0 := by
        intro k hk
        have hpos : i₀ < k :=
          Fin.lt_def.mpr (Nat.pos_of_ne_zero (fun hk0 => hk (Fin.ext hk0)))
        rw [← hj k hpos]
        simp [e₀, Finsupp.single_apply, Ne.symm hk]
      have hc_sum : c.degree = c i₀ := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.sum_eq_single i₀
          (fun k _ hk => hczero k hk)
          (fun h => absurd (Finset.mem_univ _) h)
      have hlt_D : c i₀ < D := by
        simpa [e₀] using hi
      exact Nat.lt_irrefl D (by omega)

lemma homogeneous_mem_support_degree {K : Type} [Field K] {n D : ℕ}
    {p : MvPolynomial (Fin n) K} (hp : p.IsHomogeneous D)
    {c : OMA.S_arxiv_2501_17383.Exponent n} (hc : c ∈ p.support) :
    c.degree = D := by
  rw [Finsupp.degree_apply]
  exact (hp.degree_eq_sum_deg_support hc).symm

/-- Univariate case (`n = 1`): two exponents of equal total degree in one variable are identical,
so every monomial set is vacuously weakly reverse lexicographic; `P = 1` suffices. -/
lemma univariate_case (K : Type) [Field K] (s : ℕ) (d : Fin s → ℕ) :
    ∃ P : MvPolynomial (OMA.S_arxiv_2501_17383.Parameter 1 s d) K, P ≠ 0 ∧
      ∀ (a : OMA.S_arxiv_2501_17383.Parameter 1 s d → K)
        (f : Fin s → MvPolynomial (Fin 1) K),
        MvPolynomial.eval a P ≠ 0 →
        (∀ i, (f i).IsHomogeneous (d i)) →
        (∀ z : OMA.S_arxiv_2501_17383.Parameter 1 s d, (f z.1).coeff z.2.val = a z) →
        OMA.S_arxiv_2501_17383.WeaklyReverseLexicographic
          (OMA.S_arxiv_2501_17383.initialExponents (Ideal.span (Set.range f))) := by
  refine ⟨1, one_ne_zero, fun _ _ _ _ _ u _ _ v huv hlt => ?_⟩
  exfalso
  have hu : u.degree = u 0 := by simp [Finsupp.degree_eq_sum]
  have hv : v.degree = v 0 := by simp [Finsupp.degree_eq_sum]
  rcases hlt with hdeg | ⟨_, i, hi, _⟩
  · exact Nat.lt_irrefl _ (huv ▸ hdeg)
  · rw [Fin.eq_zero i] at hi
    omega

/-- Unit-generator case (`∃ i, d i = 0`): nonvanishing of the constant-term coordinate `X z₀`
forces the ideal to contain a nonzero constant, so `initialExponents = Set.univ`. -/
lemma zero_degree_case (K : Type) [Field K] (n s : ℕ) (d : Fin s → ℕ)
    (i₀ : Fin s) (hd0 : d i₀ = 0) :
    ∃ P : MvPolynomial (OMA.S_arxiv_2501_17383.Parameter n s d) K, P ≠ 0 ∧
      ∀ (a : OMA.S_arxiv_2501_17383.Parameter n s d → K)
        (f : Fin s → MvPolynomial (Fin n) K),
        MvPolynomial.eval a P ≠ 0 →
        (∀ i, (f i).IsHomogeneous (d i)) →
        (∀ z : OMA.S_arxiv_2501_17383.Parameter n s d, (f z.1).coeff z.2.val = a z) →
        OMA.S_arxiv_2501_17383.WeaklyReverseLexicographic
          (OMA.S_arxiv_2501_17383.initialExponents (Ideal.span (Set.range f))) := by
  let z₀ : OMA.S_arxiv_2501_17383.Parameter n s d :=
    ⟨i₀, ⟨0, by simp [hd0]⟩⟩
  refine ⟨MvPolynomial.X z₀, MvPolynomial.X_ne_zero z₀, ?_⟩
  intro a f heval hf_hom hf_coeff _ _ _ b _ _
  have haz : a z₀ ≠ 0 := by simpa [MvPolynomial.eval_X] using heval
  have hcoeff0 : (f i₀).coeff 0 ≠ 0 := by
    have h := hf_coeff z₀
    simpa [z₀] using h.trans_ne haz
  have h0_mem : (0 : OMA.S_arxiv_2501_17383.Exponent n) ∈ (f i₀).support :=
    MvPolynomial.mem_support_iff.mpr hcoeff0
  refine ⟨f i₀, Ideal.subset_span ⟨i₀, rfl⟩, 0, h0_mem, ?_, zero_le⟩
  intro c hc
  have hc_deg : c.degree = 0 := by
    rw [homogeneous_mem_support_degree (hf_hom i₀) hc, hd0]
  exact Or.inl ((Finsupp.degree_eq_zero_iff c).mp hc_deg)

/-- Principal-ideal case (`s = 1`, `n ≥ 1`): requiring the coefficient of `x₀^(d 0)` to be
nonzero forces the initial exponents to be the principal filter `{a | x₀^(d 0) ≤ a}`, whose
unique minimal generator `x₀^(d 0)` is already the `degRevLexLT`-largest monomial of degree `d 0`. -/
lemma principal_case (K : Type) [Field K] (n : ℕ) (hn : 0 < n) (d : Fin 1 → ℕ) :
    ∃ P : MvPolynomial (OMA.S_arxiv_2501_17383.Parameter n 1 d) K, P ≠ 0 ∧
      ∀ (a : OMA.S_arxiv_2501_17383.Parameter n 1 d → K)
        (f : Fin 1 → MvPolynomial (Fin n) K),
        MvPolynomial.eval a P ≠ 0 →
        (∀ i, (f i).IsHomogeneous (d i)) →
        (∀ z : OMA.S_arxiv_2501_17383.Parameter n 1 d, (f z.1).coeff z.2.val = a z) →
        OMA.S_arxiv_2501_17383.WeaklyReverseLexicographic
          (OMA.S_arxiv_2501_17383.initialExponents (Ideal.span (Set.range f))) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : OMA.S_arxiv_2501_17383.Exponent n := Finsupp.single i₀ (d 0)
  let z₀ : OMA.S_arxiv_2501_17383.Parameter n 1 d :=
    ⟨0, ⟨e₀, Finsupp.degree_single i₀ (d 0)⟩⟩
  refine ⟨MvPolynomial.X z₀, MvPolynomial.X_ne_zero z₀, ?_⟩
  intro a f heval hf_hom hf_coeff
  have haz : a z₀ ≠ 0 := by simpa [MvPolynomial.eval_X] using heval
  have he₀_coeff : (f 0).coeff e₀ ≠ 0 := by
    have h := hf_coeff z₀
    simpa [z₀] using h.trans_ne haz
  have he₀_supp : e₀ ∈ (f 0).support := MvPolynomial.mem_support_iff.mpr he₀_coeff
  have he₀_max : ∀ c ∈ (f 0).support,
      c = e₀ ∨ OMA.S_arxiv_2501_17383.degRevLexLT c e₀ := by
    intro c hc
    exact degRevLexLT_single_zero hn (d 0) c (homogeneous_mem_support_degree (hf_hom 0) hc)
  have hrange : Set.range f = {f 0} := by
    ext g
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ => by rw [Fin.eq_zero i] at hi; exact hi.symm, fun hg => ⟨0, hg.symm⟩⟩
  have he₀_mem : e₀ ∈ OMA.S_arxiv_2501_17383.initialExponents (Ideal.span (Set.range f)) :=
    ⟨f 0, Ideal.subset_span ⟨0, rfl⟩, e₀, he₀_supp, he₀_max, le_rfl⟩
  have hlower : ∀ x ∈ OMA.S_arxiv_2501_17383.initialExponents (Ideal.span (Set.range f)),
      e₀ ≤ x := by
    rintro x ⟨g, hgI, b, hb_supp, hb_max, hbx⟩
    rw [hrange, Ideal.mem_span_singleton] at hgI
    rcases hgI with ⟨q, rfl⟩
    have hg_ne : f 0 * q ≠ 0 := by
      intro hzero
      rw [hzero] at hb_supp
      exact Finset.notMem_empty b hb_supp
    have hq_ne : q ≠ 0 := right_ne_zero_of_mul hg_ne
    obtain ⟨bq, hbq_supp, hbq_max⟩ :=
      exists_degRevLex_max (MvPolynomial.support_nonempty.mpr hq_ne)
    have hbq_coeff : q.coeff bq ≠ 0 := MvPolynomial.mem_support_iff.mp hbq_supp
    have hprod_coeff : (f 0 * q).coeff (e₀ + bq) ≠ 0 := by
      rw [MvPolynomial.coeff_mul]
      have hsum :
          ∑ p ∈ Finset.antidiagonal (e₀ + bq), (f 0).coeff p.1 * q.coeff p.2 =
            (f 0).coeff e₀ * q.coeff bq := by
        refine Finset.sum_eq_single (e₀, bq) ?_ ?_
        · intro p hp hp_ne
          rw [Finset.mem_antidiagonal] at hp
          by_cases hp1 : (f 0).coeff p.1 = 0
          · rw [hp1, zero_mul]
          · by_cases hp2 : q.coeff p.2 = 0
            · rw [hp2, mul_zero]
            · exfalso
              have hs1 : p.1 ∈ (f 0).support := MvPolynomial.mem_support_iff.mpr hp1
              have hs2 : p.2 ∈ q.support := MvPolynomial.mem_support_iff.mpr hp2
              rcases degRevLex_add_of_le (he₀_max p.1 hs1) (hbq_max p.2 hs2) with ⟨h1, h2⟩ | hlt
              · exact hp_ne (Prod.ext h1 h2)
              · rw [hp] at hlt
                exact degRevLexLT_irrefl (e₀ + bq) hlt
        · intro hnot
          exfalso
          apply hnot
          rw [Finset.mem_antidiagonal]
      rw [hsum]
      exact mul_ne_zero he₀_coeff hbq_coeff
    have hprod_supp : e₀ + bq ∈ (f 0 * q).support :=
      MvPolynomial.mem_support_iff.mpr hprod_coeff
    have hprod_le_b : e₀ + bq = b ∨ OMA.S_arxiv_2501_17383.degRevLexLT (e₀ + bq) b :=
      hb_max (e₀ + bq) hprod_supp
    have hb_le_prod : b = e₀ + bq ∨ OMA.S_arxiv_2501_17383.degRevLexLT b (e₀ + bq) := by
      have hb_coeff : (f 0 * q).coeff b ≠ 0 := MvPolynomial.mem_support_iff.mp hb_supp
      rw [MvPolynomial.coeff_mul] at hb_coeff
      obtain ⟨p, hp_anti, hp_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb_coeff
      rw [Finset.mem_antidiagonal] at hp_anti
      have hp1 : p.1 ∈ (f 0).support :=
        MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hp_nz)
      have hp2 : p.2 ∈ q.support :=
        MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hp_nz)
      rcases degRevLex_add_of_le (he₀_max p.1 hp1) (hbq_max p.2 hp2) with ⟨h1, h2⟩ | hlt
      · exact Or.inl (by rw [← hp_anti, h1, h2])
      · rw [hp_anti] at hlt
        exact Or.inr hlt
    have hbeq : b = e₀ + bq := by
      rcases hb_le_prod with hbeq | hlt1
      · exact hbeq
      · rcases hprod_le_b with hbeq | hlt2
        · exact hbeq.symm
        · exact absurd (degRevLexLT_trans hlt1 hlt2) (degRevLexLT_irrefl b)
    exact le_trans le_self_add (hbeq ▸ hbx)
  intro u hu hu_min w huw_deg huw_lt
  have he₀_eq_u : e₀ = u := hu_min e₀ he₀_mem (hlower u hu)
  have hw_deg : w.degree = d 0 := by
    rw [← huw_deg, ← he₀_eq_u]
    exact Finsupp.degree_single i₀ (d 0)
  rw [← he₀_eq_u] at huw_lt
  rcases degRevLexLT_single_zero hn (d 0) w hw_deg with rfl | hw_lt
  · exact absurd huw_lt (degRevLexLT_irrefl e₀)
  · exact absurd (degRevLexLT_trans huw_lt hw_lt) (degRevLexLT_irrefl e₀)

/-- Permutation invariance of the degree tuple `d`: reordering generators by `σ : Perm (Fin s)`
preserves `Ideal.span (Set.range f)` and transports the Zariski-open witness via `rename`. -/
lemma perm_invariance {K : Type} [Field K] {n s : ℕ}
    {d : Fin s → ℕ} (σ : Equiv.Perm (Fin s))
    (hsorted :
      ∃ P' : MvPolynomial (OMA.S_arxiv_2501_17383.Parameter n s (d ∘ σ)) K, P' ≠ 0 ∧
        ∀ (a' : OMA.S_arxiv_2501_17383.Parameter n s (d ∘ σ) → K)
          (f' : Fin s → MvPolynomial (Fin n) K),
          MvPolynomial.eval a' P' ≠ 0 →
          (∀ i, (f' i).IsHomogeneous ((d ∘ σ) i)) →
          (∀ z : OMA.S_arxiv_2501_17383.Parameter n s (d ∘ σ),
            (f' z.1).coeff z.2.val = a' z) →
          OMA.S_arxiv_2501_17383.WeaklyReverseLexicographic
            (OMA.S_arxiv_2501_17383.initialExponents (Ideal.span (Set.range f')))) :
    ∃ P : MvPolynomial (OMA.S_arxiv_2501_17383.Parameter n s d) K, P ≠ 0 ∧
      ∀ (a : OMA.S_arxiv_2501_17383.Parameter n s d → K)
        (f : Fin s → MvPolynomial (Fin n) K),
        MvPolynomial.eval a P ≠ 0 →
        (∀ i, (f i).IsHomogeneous (d i)) →
        (∀ z : OMA.S_arxiv_2501_17383.Parameter n s d, (f z.1).coeff z.2.val = a z) →
        OMA.S_arxiv_2501_17383.WeaklyReverseLexicographic
          (OMA.S_arxiv_2501_17383.initialExponents (Ideal.span (Set.range f))) := by
  obtain ⟨P', hP'_ne, hP'⟩ := hsorted
  let e : OMA.S_arxiv_2501_17383.Parameter n s (d ∘ σ) →
      OMA.S_arxiv_2501_17383.Parameter n s d :=
    fun z => ⟨σ z.1, z.2⟩
  have he : Function.Injective e := by
    rintro ⟨i₁, u₁, hu₁⟩ ⟨i₂, u₂, hu₂⟩ h
    have hi : i₁ = i₂ := σ.injective (congrArg Sigma.fst h)
    subst hi
    have hu : (⟨u₁, hu₁⟩ : {a : OMA.S_arxiv_2501_17383.Exponent n // a.degree = d (σ i₁)}) =
        ⟨u₂, hu₂⟩ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    cases hu
    rfl
  refine ⟨MvPolynomial.rename e P',
    (MvPolynomial.rename_eq_zero_iff_of_injective P' he).not.mpr hP'_ne, ?_⟩
  intro a f heval hf_hom hf_coeff
  rw [MvPolynomial.eval_rename] at heval
  have hrange : Set.range (f ∘ σ) = Set.range f := by
    ext g
    simp only [Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simp [hj]⟩⟩
  rw [← hrange]
  exact hP' (a ∘ e) (f ∘ σ) heval (fun i => hf_hom (σ i)) (fun z => hf_coeff (e z))

/-- The bivariate Moreno–Socías theorem: over any infinite field `K`, for `s ≥ 2`
homogeneous polynomials in two variables (`Fin 2`) of positive nondecreasing degrees,
there is a nonzero polynomial `P` in the homogeneous coefficients whose nonvanishing
ensures that the `degRevLexLT` initial exponents form a weakly reverse lexicographic set. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (s : ℕ), 2 ≤ s →
    ∀ d : Fin s → ℕ, (∀ i, 0 < d i) → Monotone d →
      ∃ P : MvPolynomial (OMA.S_arxiv_2501_17383.Parameter 2 s d) K, P ≠ 0 ∧
        ∀ (a : OMA.S_arxiv_2501_17383.Parameter 2 s d → K)
          (f : Fin s → MvPolynomial (Fin 2) K),
          MvPolynomial.eval a P ≠ 0 →
          (∀ i, (f i).IsHomogeneous (d i)) →
          (∀ z : OMA.S_arxiv_2501_17383.Parameter 2 s d, (f z.1).coeff z.2.val = a z) →
          OMA.S_arxiv_2501_17383.WeaklyReverseLexicographic
            (OMA.S_arxiv_2501_17383.initialExponents (Ideal.span (Set.range f)))

/-- The higher-dimensional Moreno–Socías conjecture (`n ≥ 3`): over any infinite field `K`,
for `s ≥ 2` homogeneous polynomials in `n ≥ 3` variables of positive nondecreasing degrees,
there is a nonzero polynomial `P` in the homogeneous coefficients whose nonvanishing
ensures that the `degRevLexLT` initial exponents form a weakly reverse lexicographic set. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (n s : ℕ), 3 ≤ n → 2 ≤ s →
    ∀ d : Fin s → ℕ, (∀ i, 0 < d i) → Monotone d →
      ∃ P : MvPolynomial (OMA.S_arxiv_2501_17383.Parameter n s d) K, P ≠ 0 ∧
        ∀ (a : OMA.S_arxiv_2501_17383.Parameter n s d → K)
          (f : Fin s → MvPolynomial (Fin n) K),
          MvPolynomial.eval a P ≠ 0 →
          (∀ i, (f i).IsHomogeneous (d i)) →
          (∀ z : OMA.S_arxiv_2501_17383.Parameter n s d, (f z.1).coeff z.2.val = a z) →
          OMA.S_arxiv_2501_17383.WeaklyReverseLexicographic
            (OMA.S_arxiv_2501_17383.initialExponents (Ideal.span (Set.range f)))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2501_17383.main := by
  intro h1 h2 K _ _ n s hn hs
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1n | hn2
  · subst h1n
    intro d
    exact univariate_case K s d
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hs) with h1s | hs2
    · subst h1s
      intro d
      exact principal_case K n hn d
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with h2n | hn3
      · subst h2n
        intro d
        by_cases hzero : ∃ i : Fin s, d i = 0
        · obtain ⟨i₀, hd0⟩ := hzero
          exact zero_degree_case K 2 s d i₀ hd0
        · have hd_pos : ∀ i : Fin s, 0 < (d ∘ Tuple.sort d) i := by
            intro i
            exact Nat.pos_of_ne_zero (fun h => hzero ⟨Tuple.sort d i, h⟩)
          exact perm_invariance (Tuple.sort d)
            (h1 K s (Nat.succ_le_of_lt hs2) (d ∘ Tuple.sort d) hd_pos (Tuple.monotone_sort d))
      · intro d
        by_cases hzero : ∃ i : Fin s, d i = 0
        · obtain ⟨i₀, hd0⟩ := hzero
          exact zero_degree_case K n s d i₀ hd0
        · have hd_pos : ∀ i : Fin s, 0 < (d ∘ Tuple.sort d) i := by
            intro i
            exact Nat.pos_of_ne_zero (fun h => hzero ⟨Tuple.sort d i, h⟩)
          exact perm_invariance (Tuple.sort d)
            (h2 K n s (Nat.succ_le_of_lt hn3) (Nat.succ_le_of_lt hs2)
              (d ∘ Tuple.sort d) hd_pos (Tuple.monotone_sort d))

end OMA.R_arxiv_2501_17383_R2
