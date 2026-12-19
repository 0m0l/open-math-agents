import OMAStatements.S_mo_436600

open OMA.S_mo_436600

namespace OMA.P_mo_436600

open scoped DirectSum BigOperators

/-! ### Part 1: Discrete integration of polynomials over Q -/

lemma exists_antidiff_monomial (d : ℕ) :
    ∃ P : Polynomial ℚ, ∀ x : ℚ, P.eval (x + 1) - P.eval x = x ^ d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have hchoose : ∀ i ∈ Finset.range d,
        ∃ P : Polynomial ℚ, ∀ x : ℚ, P.eval (x + 1) - P.eval x = x ^ i :=
      fun i hi => ih i (Finset.mem_range.mp hi)
    choose Ps hPs using hchoose
    refine ⟨Polynomial.C ((d + 1 : ℚ)⁻¹) *
      (Polynomial.X ^ (d + 1) -
        ∑ i ∈ (Finset.range d).attach,
          Polynomial.C (((d + 1).choose i.1 : ℕ) : ℚ) * Ps i.1 i.2), ?_⟩
    intro x
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finset_sum]
    rw [← mul_sub]
    have hsum :
        (∑ i ∈ (Finset.range d).attach,
            (((d + 1).choose i.1 : ℕ) : ℚ) * (Ps i.1 i.2).eval (x + 1)) -
        (∑ i ∈ (Finset.range d).attach,
            (((d + 1).choose i.1 : ℕ) : ℚ) * (Ps i.1 i.2).eval x) =
        ∑ i ∈ Finset.range d, (((d + 1).choose i : ℕ) : ℚ) * x ^ i := by
      rw [← Finset.sum_sub_distrib]
      trans ∑ i ∈ (Finset.range d).attach, (((d + 1).choose i.1 : ℕ) : ℚ) * x ^ i.1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_sub, hPs i.1 i.2 x]
      · exact Finset.sum_attach (Finset.range d) (fun i => (((d + 1).choose i : ℕ) : ℚ) * x ^ i)
    have hbinom : (x + 1) ^ (d + 1) =
        (∑ i ∈ Finset.range d, (((d + 1).choose i : ℕ) : ℚ) * x ^ i) +
          (d + 1 : ℚ) * x ^ d + x ^ (d + 1) := by
      rw [add_pow]
      have h1 : Finset.range (d + 2) = insert (d + 1) (insert d (Finset.range d)) := by
        rw [Finset.range_add_one, Finset.range_add_one]
      rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, Nat.choose_succ_self_right,
        Nat.cast_add]
      have h2 : ∑ i ∈ Finset.range d, x ^ i * ((d + 1).choose i : ℚ) =
          ∑ i ∈ Finset.range d, (((d + 1).choose i : ℕ) : ℚ) * x ^ i :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [h2]
      ring
    have hd : (d + 1 : ℚ) ≠ 0 := by positivity
    have hdiff : (x + 1) ^ (d + 1) -
        ∑ i ∈ (Finset.range d).attach,
          (((d + 1).choose i.1 : ℕ) : ℚ) * (Ps i.1 i.2).eval (x + 1) -
        (x ^ (d + 1) -
        ∑ i ∈ (Finset.range d).attach,
          (((d + 1).choose i.1 : ℕ) : ℚ) * (Ps i.1 i.2).eval x) = (d + 1 : ℚ) * x ^ d := by
      linarith
    rw [hdiff, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

lemma exists_antidiff_univ (Q : Polynomial ℚ) :
    ∃ R : Polynomial ℚ, ∀ x : ℚ, R.eval (x + 1) - R.eval x = Q.eval x := by
  choose Ps hPs using exists_antidiff_monomial
  refine ⟨∑ d ∈ Q.support, Polynomial.C (Q.coeff d) * Ps d, ?_⟩
  intro x
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
  rw [← Finset.sum_sub_distrib]
  trans ∑ d ∈ Q.support, Q.coeff d * x ^ d
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [← mul_sub, hPs d x]
  · rw [Polynomial.eval_eq_sum]
    rfl

lemma exists_antidiff_biv (Q : MvPolynomial (Fin 2) ℚ) :
    ∃ R : MvPolynomial (Fin 2) ℚ,
      ∀ a b : ℚ,
        MvPolynomial.eval ![a + 1, b] R - MvPolynomial.eval ![a, b] R =
          MvPolynomial.eval ![a, b] Q := by
  choose Ps hPs using exists_antidiff_monomial
  refine ⟨∑ m ∈ Q.support,
    MvPolynomial.C (Q.coeff m) *
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) (Ps (m 0))) *
      (MvPolynomial.X (1 : Fin 2)) ^ (m 1), ?_⟩
  intro a b
  have heval_lift : ∀ (P : Polynomial ℚ) (u v : ℚ),
      MvPolynomial.eval ![u, v]
        (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) P) =
      P.eval u := by
    intro P u v
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n c => simp
  simp only [map_sum, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X,
    Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, heval_lift]
  rw [← Finset.sum_sub_distrib]
  trans ∑ m ∈ Q.support, Q.coeff m * a ^ (m 0) * b ^ (m 1)
  · refine Finset.sum_congr rfl fun m _ => ?_
    have h := hPs (m 0) a
    linear_combination Q.coeff m * b ^ (m 1) * h
  · rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.prod_univ_two]
    simp [mul_assoc]

lemma poly_of_diff_univ (f : ℤ → ℚ) (Q : Polynomial ℚ) (B : ℤ)
    (hdiff : ∀ b ≥ B, f (b + 1) - f b = Q.eval (b : ℚ)) :
    ∃ P : Polynomial ℚ, ∀ b ≥ B, f b = P.eval (b : ℚ) := by
  obtain ⟨R, hR⟩ := exists_antidiff_univ Q
  refine ⟨R + Polynomial.C (f B - R.eval (B : ℚ)), ?_⟩
  intro b hb
  obtain ⟨k, rfl⟩ := Int.exists_add_of_le hb
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : B ≤ B + (k : ℤ) := by omega
    have h1 := hdiff (B + (k : ℤ)) hk
    have h2 := ih hk
    have h3 := hR ((B + (k : ℤ) : ℤ) : ℚ)
    simp only [Polynomial.eval_add, Polynomial.eval_C, Int.cast_add, Int.cast_natCast] at h2 ⊢
    have hstep : B + ((k + 1 : ℕ) : ℤ) = (B + (k : ℤ)) + 1 := by omega
    rw [hstep]
    push_cast at h1 h2 h3 ⊢
    rw [← add_assoc]
    linarith

lemma poly_of_diff_biv (f : ℤ × ℤ → ℚ) (Q : MvPolynomial (Fin 2) ℚ)
    (P₀ : Polynomial ℚ) (A B : ℤ)
    (hdiff : ∀ a ≥ A, ∀ b ≥ B,
      f (a + 1, b) - f (a, b) = MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q)
    (hinit : ∀ b ≥ B, f (A, b) = P₀.eval (b : ℚ)) :
    ∃ P : MvPolynomial (Fin 2) ℚ, ∀ a ≥ A, ∀ b ≥ B,
      f (a, b) = MvPolynomial.eval ![(a : ℚ), (b : ℚ)] P := by
  obtain ⟨R, hR⟩ := exists_antidiff_biv Q
  let P₀_biv : MvPolynomial (Fin 2) ℚ :=
    Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) P₀
  let R_init : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.aeval ![MvPolynomial.C (A : ℚ), MvPolynomial.X (1 : Fin 2)] R
  refine ⟨R + P₀_biv - R_init, ?_⟩
  have hP₀_eval : ∀ (P : Polynomial ℚ) (u v : ℚ),
      MvPolynomial.eval ![u, v]
        (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) P) =
      P.eval v := by
    intro P u v
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n c => simp
  have hR_init_eval : ∀ (P : MvPolynomial (Fin 2) ℚ) (u v : ℚ),
      MvPolynomial.eval ![u, v]
        (MvPolynomial.aeval ![MvPolynomial.C (A : ℚ), MvPolynomial.X (1 : Fin 2)] P) =
      MvPolynomial.eval ![(A : ℚ), v] P := by
    intro P u v
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp]
      fin_cases i
      · simp
      · simp
  intro a ha b hb
  obtain ⟨k, rfl⟩ := Int.exists_add_of_le ha
  induction k with
  | zero =>
    simp only [Nat.cast_zero, add_zero, map_sub, map_add, P₀_biv, R_init, hP₀_eval, hR_init_eval,
      hinit b hb]
    ring
  | succ k ih =>
    have hk : A ≤ A + (k : ℤ) := by omega
    have h1 := hdiff (A + (k : ℤ)) hk b hb
    have h2 := ih hk
    have h3 := hR ((A + (k : ℤ) : ℤ) : ℚ) (b : ℚ)
    have hstep : A + ((k + 1 : ℕ) : ℤ) = (A + (k : ℤ)) + 1 := by omega
    rw [hstep]
    simp only [P₀_biv, R_init, map_sub, map_add, hP₀_eval, hR_init_eval] at h2 ⊢
    push_cast at h1 h2 h3 ⊢
    linarith

/-! ### Part 2: General graded modules over MvPolynomial -/

def monomialDeg {σ G : Type} [Fintype σ] [AddCommGroup G] (deg : σ → G)
    (c : σ →₀ ℕ) : G :=
  ∑ v : σ, (c v : ℤ) • deg v

lemma monomialDeg_zero {σ G : Type} [Fintype σ] [AddCommGroup G] (deg : σ → G) :
    monomialDeg deg 0 = 0 := by
  simp [monomialDeg]

lemma monomialDeg_add {σ G : Type} [Fintype σ] [AddCommGroup G] (deg : σ → G)
    (c₁ c₂ : σ →₀ ℕ) :
    monomialDeg deg (c₁ + c₂) = monomialDeg deg c₁ + monomialDeg deg c₂ := by
  simp only [monomialDeg, Finsupp.add_apply, Nat.cast_add, add_zsmul, Finset.sum_add_distrib]

lemma monomialDeg_single {σ G : Type} [Fintype σ] [AddCommGroup G] [DecidableEq σ]
    (deg : σ → G) (v : σ) (n : ℕ) :
    monomialDeg deg (Finsupp.single v n) = (n : ℤ) • deg v := by
  simp only [monomialDeg]
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hw
    simp [Finsupp.single_apply, hw, hw.symm]
  · intro hv
    exact absurd (Finset.mem_univ v) hv

def degSubmodule (k : Type) [Field k] {σ G : Type} [Fintype σ] [DecidableEq σ] [AddCommGroup G]
    (deg : σ → G) (d : G) : Submodule k (MvPolynomial σ k) where
  carrier := {f | ∀ c ∈ f.support, monomialDeg deg c = d}
  zero_mem' c hc := by simp at hc
  add_mem' {f g} hf hg c hc := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hc) with h | h
    · exact hf c h
    · exact hg c h
  smul_mem' r f hf c hc := hf c (Finsupp.support_smul hc)

lemma mem_degSubmodule {k : Type} [Field k] {σ G : Type} [Fintype σ] [DecidableEq σ]
    [AddCommGroup G] {deg : σ → G} {d : G} {r : MvPolynomial σ k} :
    r ∈ degSubmodule k deg d ↔ ∀ c ∈ r.support, monomialDeg deg c = d :=
  Iff.rfl

lemma monomial_mem_degSubmodule (k : Type) [Field k] {σ G : Type} [Fintype σ] [DecidableEq σ]
    [AddCommGroup G] (deg : σ → G) (c : σ →₀ ℕ) (a : k) :
    MvPolynomial.monomial c a ∈ degSubmodule k deg (monomialDeg deg c) := by
  intro c' hc'
  have h := MvPolynomial.support_monomial_subset hc'
  rw [Finset.mem_singleton.mp h]

lemma X_mem_degSubmodule (k : Type) [Field k] {σ G : Type} [Fintype σ] [AddCommGroup G]
    [DecidableEq σ] (deg : σ → G) (v : σ) :
    MvPolynomial.X v ∈ degSubmodule k deg (deg v) := by
  rw [MvPolynomial.X]
  have h := monomial_mem_degSubmodule k deg (Finsupp.single v 1) (1 : k)
  simpa [monomialDeg_single] using h

structure IsGraded (k : Type) [Field k] {σ G : Type} [Fintype σ] [DecidableEq σ]
    [AddCommGroup G] [DecidableEq G]
    (deg : σ → G) (M : Type) [AddCommGroup M] [Module (MvPolynomial σ k) M] [Module k M]
    (M_sub : G → Submodule k M) : Prop where
  decomp : DirectSum.IsInternal M_sub
  graded_smul : ∀ d₁ d₂ (r : MvPolynomial σ k),
    r ∈ degSubmodule k deg d₁ → ∀ x ∈ M_sub d₂, r • x ∈ M_sub (d₁ + d₂)

lemma decomp_sum_eq {k : Type} [Field k] {G : Type} [DecidableEq G]
    {M : Type} [AddCommGroup M] [Module k M]
    {M_sub : G → Submodule k M} (h : DirectSum.IsInternal M_sub)
    {ι : Type*} (s : Finset ι) (f : ι → G) (y : ι → M)
    (hy : ∀ i ∈ s, y i ∈ M_sub (f i)) (d : G) (x : M) (hx : x ∈ M_sub d)
    (heq : x = ∑ i ∈ s, y i) :
    x = ∑ i ∈ s.filter (fun i => f i = d), y i := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap M_sub) h
  have hproj : ∀ i ∈ s,
      (e.symm (y i) d : M) = if f i = d then y i else 0 := by
    intro i hi
    by_cases hfi : f i = d
    · subst hfi
      have := h.ofBijective_coeLinearMap_same ⟨y i, hy i hi⟩
      simpa [e] using congrArg Subtype.val this
    · have := h.ofBijective_coeLinearMap_of_ne hfi ⟨y i, hy i hi⟩
      simpa [e, hfi] using congrArg Subtype.val this
  have hxproj : (e.symm x d : M) = x := by
    have := h.ofBijective_coeLinearMap_same ⟨x, hx⟩
    simpa [e] using congrArg Subtype.val this
  rw [← hxproj, heq, map_sum]
  change ((∑ i ∈ s, e.symm (y i)) d : M) = _
  rw [DFinsupp.finsetSum_apply, Submodule.coe_sum]
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun i hi => hproj i hi

lemma decomp_unique_of_inj {k : Type} [Field k] {G : Type} [DecidableEq G]
    {M : Type} [AddCommGroup M] [Module k M]
    {M_sub : G → Submodule k M} (h : DirectSum.IsInternal M_sub)
    {ι : Type*} [DecidableEq ι] {s : Finset ι} (g : ι → G) (hg : Function.Injective g)
    (y : ι → M) (hy : ∀ d ∈ s, y d ∈ M_sub (g d))
    (hsum : ∑ d ∈ s, y d = 0) :
    ∀ d ∈ s, y d = 0 := by
  intro d hd
  have hzero : (0 : M) ∈ M_sub (g d) := Submodule.zero_mem _
  have h1 := decomp_sum_eq h s g y hy (g d) 0 hzero hsum.symm
  have hfilt : s.filter (fun e => g e = g d) = {d} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨_, he⟩ => hg he, fun he => by subst he; exact ⟨hd, rfl⟩⟩
  rw [hfilt, Finset.sum_singleton] at h1
  exact h1.symm

lemma exists_homog_generators {k : Type} [Field k] {σ G : Type} [Fintype σ] [DecidableEq σ]
    [AddCommGroup G] [DecidableEq G] {deg : σ → G} {M : Type} [AddCommGroup M]
    [Module (MvPolynomial σ k) M] [Module k M]
    [Module.Finite (MvPolynomial σ k) M]
    {M_sub : G → Submodule k M} (hM : IsGraded k deg M M_sub) :
    ∃ (I : Finset (G × M)),
      (∀ p ∈ I, p.2 ∈ M_sub p.1) ∧
      Submodule.span (MvPolynomial σ k) (Prod.snd '' (I : Set (G × M))) = ⊤ := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := MvPolynomial σ k) (M := M)
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap M_sub) hM.decomp
  let I : Finset (G × M) :=
    S.biUnion fun s => (e.symm s).support.image fun d => (d, ((e.symm s d : M_sub d) : M))
  refine ⟨I, ?_, ?_⟩
  · intro p hp
    simp only [I, Finset.mem_biUnion, Finset.mem_image] at hp
    rcases hp with ⟨s, _, d, _, rfl⟩
    exact (e.symm s d).2
  · rw [eq_top_iff, ← hS, Submodule.span_le]
    intro s hs
    have hsum : s = ∑ d ∈ (e.symm s).support, ((e.symm s d : M_sub d) : M) := by
      have := e.apply_symm_apply s
      conv_lhs => rw [← this]
      change DirectSum.coeLinearMap M_sub (e.symm s) = _
      rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
    rw [hsum]
    refine Submodule.sum_mem _ fun d hd => Submodule.subset_span ?_
    refine ⟨(d, ((e.symm s d : M_sub d) : M)), ?_, rfl⟩
    simp only [I, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨s, hs, d, hd, rfl⟩

lemma mem_span_monomial_generators {k : Type} [Field k] {σ G : Type} [Fintype σ] [DecidableEq σ]
    [AddCommGroup G] [DecidableEq G] {deg : σ → G} {M : Type} [AddCommGroup M]
    [Module (MvPolynomial σ k) M] [Module k M] [IsScalarTower k (MvPolynomial σ k) M]
    {M_sub : G → Submodule k M} (hM : IsGraded k deg M M_sub)
    (I : Finset (G × M)) (hI_mem : ∀ p ∈ I, p.2 ∈ M_sub p.1)
    (hI_span : Submodule.span (MvPolynomial σ k) (Prod.snd '' (I : Set (G × M))) = ⊤)
    (d : G) (x : M) (hx : x ∈ M_sub d) :
    x ∈ Submodule.span k
      { y : M | ∃ p ∈ I, ∃ c : σ →₀ ℕ,
        monomialDeg deg c + p.1 = d ∧ y = (MvPolynomial.monomial c (1 : k)) • p.2 } := by
  classical
  have hx_mem : x ∈ Submodule.span (MvPolynomial σ k) (Prod.snd '' (I : Set (G × M))) := by
    rw [hI_span]; trivial
  rw [Submodule.mem_span_set'] at hx_mem
  rcases hx_mem with ⟨n, r, g, hsum⟩
  have hg_ex : ∀ i : Fin n, ∃ p ∈ I, p.2 = (g i : M) := fun i => by
    rcases (g i).2 with ⟨p, hp, hpeq⟩
    exact ⟨p, hp, hpeq⟩
  choose pI hpI hpI_eq using hg_ex
  let T : Finset (Fin n × (σ →₀ ℕ)) :=
    Finset.univ.biUnion fun i => (r i).support.image fun c => (i, c)
  have hx_eq : x = ∑ ic ∈ T, (MvPolynomial.monomial ic.2 ((r ic.1).coeff ic.2)) • (pI ic.1).2 := by
    rw [← hsum]
    trans ∑ i : Fin n, ∑ c ∈ (r i).support,
        (MvPolynomial.monomial c ((r i).coeff c)) • (pI i).2
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hpI_eq i, ← Finset.sum_smul]
      congr 1
      exact MvPolynomial.as_sum (r i)
    · rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_image]
        intro c₁ _ c₂ _ h
        exact congrArg Prod.snd h
      · intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_image] at ha hb
        rcases ha with ⟨_, _, rfl⟩
        rcases hb with ⟨_, _, h⟩
        exact hij (congrArg Prod.fst h).symm
  have hT_mem : ∀ ic ∈ T,
      (MvPolynomial.monomial ic.2 ((r ic.1).coeff ic.2)) • (pI ic.1).2 ∈
        M_sub (monomialDeg deg ic.2 + (pI ic.1).1) := by
    intro ic _
    exact hM.graded_smul _ _ _ (monomial_mem_degSubmodule k deg ic.2 _) _ (hI_mem _ (hpI ic.1))
  have hx_filt := decomp_sum_eq hM.decomp T
    (fun ic => monomialDeg deg ic.2 + (pI ic.1).1)
    (fun ic => (MvPolynomial.monomial ic.2 ((r ic.1).coeff ic.2)) • (pI ic.1).2)
    hT_mem d x hx hx_eq
  rw [hx_filt]
  refine Submodule.sum_mem _ fun ic hic => ?_
  rw [Finset.mem_filter] at hic
  have hmon : MvPolynomial.monomial ic.2 ((r ic.1).coeff ic.2) =
      ((r ic.1).coeff ic.2) • MvPolynomial.monomial ic.2 (1 : k) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, smul_assoc]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨pI ic.1, hpI ic.1, ic.2, hic.2, rfl⟩

lemma module_finite_of_finite_fibers {k : Type} [Field k] {σ G : Type} [Fintype σ] [DecidableEq σ]
    [AddCommGroup G] [DecidableEq G] {deg : σ → G} {M : Type} [AddCommGroup M]
    [Module (MvPolynomial σ k) M] [Module k M] [IsScalarTower k (MvPolynomial σ k) M]
    [Module.Finite (MvPolynomial σ k) M]
    {M_sub : G → Submodule k M} (hM : IsGraded k deg M M_sub)
    (hfib : ∀ u : G, { c : σ →₀ ℕ | monomialDeg deg c = u }.Finite) (d : G) :
    Module.Finite k (M_sub d) := by
  classical
  obtain ⟨I, hI_mem, hI_span⟩ := exists_homog_generators hM
  let S : Set M := { y : M | ∃ p ∈ I, ∃ c : σ →₀ ℕ,
    monomialDeg deg c + p.1 = d ∧ y = (MvPolynomial.monomial c (1 : k)) • p.2 }
  have hS_fin : S.Finite := by
    have h1 : S = ⋃ p ∈ (I : Set (G × M)),
        (fun c : σ →₀ ℕ => (MvPolynomial.monomial c (1 : k)) • p.2) ''
          { c : σ →₀ ℕ | monomialDeg deg c = d - p.1 } := by
      ext y
      simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨p, hp, c, hc, rfl⟩
        exact ⟨p, hp, c, eq_sub_of_add_eq hc, rfl⟩
      · rintro ⟨p, hp, c, hc, rfl⟩
        exact ⟨p, hp, c, add_eq_of_eq_sub hc, rfl⟩
    rw [h1]
    exact I.finite_toSet.biUnion fun p _ => (hfib (d - p.1)).image _
  have hS_sub : S ⊆ (M_sub d : Set M) := by
    rintro y ⟨p, hp, c, hc, rfl⟩
    rw [← hc]
    exact hM.graded_smul _ _ _ (monomial_mem_degSubmodule k deg c 1) _ (hI_mem p hp)
  have htop : Submodule.span k ((M_sub d).subtype ⁻¹' S) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx := mem_span_monomial_generators hM I hI_mem hI_span d x.1 x.2
    have hmap : Submodule.map (M_sub d).subtype (Submodule.span k ((M_sub d).subtype ⁻¹' S)) =
        Submodule.span k S := by
      rw [Submodule.map_span, Set.image_preimage_eq_iff.mpr]
      simpa using hS_sub
    have : (x : M) ∈ Submodule.map (M_sub d).subtype (Submodule.span k ((M_sub d).subtype ⁻¹' S)) := by
      rw [hmap]
      exact hx
    rcases this with ⟨x', hx', hxx'⟩
    have : x' = x := Subtype.ext hxx'
    rwa [← this]
  have hpre_fin : ((M_sub d).subtype ⁻¹' S).Finite :=
    hS_fin.preimage (Subtype.coe_injective.injOn)
  exact Module.Finite.of_fg_top ⟨hpre_fin.toFinset, by simpa using htop⟩

/-! ### Part 3: Killing one variable (kernel and cokernel exact sequence) -/

lemma mvpoly_split_var {k : Type} [Field k] {σ' σ : Type} [Fintype σ'] [Fintype σ]
    [DecidableEq σ] (ι : σ' → σ) (v₀ : σ)
    (hι_compl : ∀ v : σ, v ≠ v₀ ↔ ∃ w : σ', ι w = v)
    (r : MvPolynomial σ k) :
    ∃ (r₀ : MvPolynomial σ' k) (r₁ : MvPolynomial σ k),
      r = MvPolynomial.rename ι r₀ + MvPolynomial.X v₀ * r₁ := by
  classical
  let ψ : MvPolynomial σ k →ₐ[k] MvPolynomial σ' k :=
    MvPolynomial.aeval fun v =>
      if h : v = v₀ then 0
      else MvPolynomial.X ((hι_compl v).mp h).choose
  refine ⟨ψ r, ?_⟩
  have hmem : r - MvPolynomial.rename ι (ψ r) ∈ Ideal.span {MvPolynomial.X v₀} := by
    induction r using MvPolynomial.induction_on with
    | C a =>
      simp [ψ]
    | add p q hp hq =>
      have : p + q - MvPolynomial.rename ι (ψ (p + q)) =
          (p - MvPolynomial.rename ι (ψ p)) + (q - MvPolynomial.rename ι (ψ q)) := by
        simp [map_add]; ring
      rw [this]
      exact Ideal.add_mem _ hp hq
    | mul_X p v hp =>
      by_cases hv : v = v₀
      · subst hv
        have hψ : ψ (p * MvPolynomial.X v) = 0 := by
          simp [ψ]
        rw [hψ, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ p (Ideal.subset_span (Set.mem_singleton _))
      · have hψv : MvPolynomial.rename ι (ψ (MvPolynomial.X v)) = MvPolynomial.X v := by
          simp only [ψ, MvPolynomial.aeval_X, dif_neg hv, MvPolynomial.rename_X]
          congr 1
          exact ((hι_compl v).mp hv).choose_spec
        have : p * MvPolynomial.X v - MvPolynomial.rename ι (ψ (p * MvPolynomial.X v)) =
            (p - MvPolynomial.rename ι (ψ p)) * MvPolynomial.X v := by
          rw [map_mul, map_mul, hψv]
          ring
        rw [this]
        exact Ideal.mul_mem_right _ _ hp
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨r₁, hr₁⟩
  refine ⟨r₁, ?_⟩
  linear_combination hr₁

lemma rename_mem_degSubmodule {k : Type} [Field k] {σ' σ G : Type} [Fintype σ'] [DecidableEq σ']
    [Fintype σ] [DecidableEq σ] [AddCommGroup G] (deg : σ → G) (ι : σ' → σ)
    (_hι_inj : Function.Injective ι)
    (d : G) (r : MvPolynomial σ' k) (hr : r ∈ degSubmodule k (deg ∘ ι) d) :
    MvPolynomial.rename ι r ∈ degSubmodule k deg d := by
  classical
  rw [MvPolynomial.as_sum r, map_sum]
  refine Submodule.sum_mem _ fun c' hc' => ?_
  rw [MvPolynomial.rename_monomial]
  have h1 : (Finsupp.mapDomain ι c').sum (fun v n => (n : ℤ) • deg v) =
      ∑ v : σ, ((Finsupp.mapDomain ι c') v : ℤ) • deg v :=
    Finsupp.sum_fintype _ _ (fun _ => by simp)
  have h2 : c'.sum (fun w n => (n : ℤ) • deg (ι w)) =
      ∑ w : σ', (c' w : ℤ) • deg (ι w) :=
    Finsupp.sum_fintype _ _ (fun _ => by simp)
  have hdeg : monomialDeg deg (Finsupp.mapDomain ι c') = monomialDeg (deg ∘ ι) c' := by
    simp only [monomialDeg, Function.comp_apply, ← h1, ← h2]
    exact Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_zsmul])
  rw [← mem_degSubmodule.mp hr c' hc', ← hdeg]
  exact monomial_mem_degSubmodule k deg (Finsupp.mapDomain ι c') (r.coeff c')

lemma exact_seq_step {k : Type} [Field k] {σ' σ G : Type} [Fintype σ'] [DecidableEq σ'] [Fintype σ]
    [DecidableEq σ] [AddCommGroup G] [DecidableEq G]
    (deg : σ → G) (ι : σ' → σ) (v₀ : σ)
    (hι_inj : Function.Injective ι)
    (hι_compl : ∀ v : σ, v ≠ v₀ ↔ ∃ w : σ', ι w = v)
    (M : Type) [AddCommGroup M] [Module (MvPolynomial σ k) M] [Module k M]
    [IsScalarTower k (MvPolynomial σ k) M] [Module.Finite (MvPolynomial σ k) M]
    (M_sub : G → Submodule k M) (hM : IsGraded k deg M M_sub)
    (hfin : ∀ d, Module.Finite k (M_sub d)) :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : Module (MvPolynomial σ' k) K)
      (_ : Module k K) (_ : IsScalarTower k (MvPolynomial σ' k) K)
      (_ : Module.Finite (MvPolynomial σ' k) K)
      (K_sub : G → Submodule k K)
      (C : Type) (_ : AddCommGroup C) (_ : Module (MvPolynomial σ' k) C)
      (_ : Module k C) (_ : IsScalarTower k (MvPolynomial σ' k) C)
      (_ : Module.Finite (MvPolynomial σ' k) C)
      (C_sub : G → Submodule k C),
      IsGraded k (deg ∘ ι) K K_sub ∧
      IsGraded k (deg ∘ ι) C C_sub ∧
      ∀ d : G,
        (Module.finrank k (M_sub (d + deg v₀)) : ℚ) - (Module.finrank k (M_sub d) : ℚ) =
          (Module.finrank k (C_sub (d + deg v₀)) : ℚ) - (Module.finrank k (K_sub d) : ℚ) := by
  classical
  let R := MvPolynomial σ k
  let R' := MvPolynomial σ' k
  let φ : R' →+* R := (MvPolynomial.rename ι).toRingHom
  let x : R := MvPolynomial.X v₀
  let mulX : M →ₗ[R] M := LinearMap.lsmul R M x
  let K_mod : Submodule R M := LinearMap.ker mulX
  let xM : Submodule R M := LinearMap.range mulX
  let C_type := M ⧸ xM
  let π : M →ₗ[R] C_type := Submodule.mkQ xM
  let : Module R' K_mod := Module.compHom (↥K_mod) φ
  let : Module R' C_type := Module.compHom C_type φ
  have hK_tower : IsScalarTower k R' K_mod := by
    constructor
    intro a r y
    apply Subtype.ext
    change (MvPolynomial.rename ι (a • r)) • (y : M) = a • ((MvPolynomial.rename ι r) • (y : M))
    rw [map_smul, smul_assoc]
  have hC_tower : IsScalarTower k R' C_type := by
    constructor
    intro a r y
    change (MvPolynomial.rename ι (a • r)) • y = a • ((MvPolynomial.rename ι r) • y)
    rw [map_smul, smul_assoc]
  have : IsNoetherianRing R := inferInstance
  have : IsNoetherian R M := isNoetherian_of_isNoetherianRing_of_finite R M
  have hK_fg_R : Module.Finite R K_mod :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K_mod)
  have hC_fg_R : Module.Finite R C_type :=
    Module.Finite.of_surjective π (Submodule.mkQ_surjective xM)
  have hK_ann : ∀ y : K_mod, x • y = 0 := by
    intro y
    apply Subtype.ext
    exact y.2
  have hC_ann : ∀ y : C_type, x • y = 0 := by
    intro y
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective xM y
    change π (x • m) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨m, rfl⟩
  have hK_fg_R' : Module.Finite R' K_mod := by
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := K_mod)
    refine Module.Finite.of_fg_top ⟨S, ?_⟩
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ Submodule.span R (S : Set K_mod) := by rw [hS]; trivial
    rw [Submodule.mem_span_set'] at hy
    rcases hy with ⟨n, r, g, rfl⟩
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨r₀, r₁, hr⟩ := mvpoly_split_var ι v₀ hι_compl (r i)
    have hsmul : r i • (g i : K_mod) = r₀ • (g i : K_mod) := by
      change r i • (g i : K_mod) = (MvPolynomial.rename ι r₀) • (g i : K_mod)
      rw [hr, add_smul, mul_comm, mul_smul, hK_ann, smul_zero, add_zero]
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (g i).2)
  have hC_fg_R' : Module.Finite R' C_type := by
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := C_type)
    refine Module.Finite.of_fg_top ⟨S, ?_⟩
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ Submodule.span R (S : Set C_type) := by rw [hS]; trivial
    rw [Submodule.mem_span_set'] at hy
    rcases hy with ⟨n, r, g, rfl⟩
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨r₀, r₁, hr⟩ := mvpoly_split_var ι v₀ hι_compl (r i)
    have hsmul : r i • (g i : C_type) = r₀ • (g i : C_type) := by
      change r i • (g i : C_type) = (MvPolynomial.rename ι r₀) • (g i : C_type)
      rw [hr, add_smul, mul_comm, mul_smul, hC_ann, smul_zero, add_zero]
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (g i).2)
  let K_sub : G → Submodule k K_mod := fun d => (M_sub d).comap (K_mod.subtype.restrictScalars k)
  let C_sub : G → Submodule k C_type := fun d => (M_sub d).map (π.restrictScalars k)
  let eM := LinearEquiv.ofBijective (DirectSum.coeLinearMap M_sub) hM.decomp
  have hx_deg : x ∈ degSubmodule k deg (deg v₀) := X_mem_degSubmodule k deg v₀
  have hK_graded : IsGraded k (deg ∘ ι) K_mod K_sub := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change Function.Injective (DirectSum.coeLinearMap K_sub)
      intro f₁ f₂ hfeq
      let s := f₁.support ∪ f₂.support
      have hsum : ∑ d ∈ s, (((f₁ d : K_mod) : M) - ((f₂ d : K_mod) : M)) = 0 := by
        rw [Finset.sum_sub_distrib, sub_eq_zero]
        have h1 : ∑ d ∈ s, ((f₁ d : K_mod) : M) = (DirectSum.coeLinearMap K_sub f₁ : M) := by
          rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum, Submodule.coe_sum]
          exact (Finset.sum_subset Finset.subset_union_left fun d _ hd => by
            simp [DFinsupp.notMem_support_iff.mp hd]).symm
        have h2 : ∑ d ∈ s, ((f₂ d : K_mod) : M) = (DirectSum.coeLinearMap K_sub f₂ : M) := by
          rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum, Submodule.coe_sum]
          exact (Finset.sum_subset Finset.subset_union_right fun d _ hd => by
            simp [DFinsupp.notMem_support_iff.mp hd]).symm
        rw [h1, h2, hfeq]
      have hzero := decomp_unique_of_inj hM.decomp id Function.injective_id
        (fun d => ((f₁ d : K_mod) : M) - ((f₂ d : K_mod) : M))
        (fun d _ => Submodule.sub_mem _ (f₁ d).2 (f₂ d).2) hsum
      refine DFinsupp.ext fun d => ?_
      by_cases hd : d ∈ s
      · exact Subtype.ext (Subtype.ext (sub_eq_zero.mp (hzero d hd)))
      · have h1 : f₁ d = 0 := DFinsupp.notMem_support_iff.mp fun h => hd (Finset.mem_union_left _ h)
        have h2 : f₂ d = 0 := DFinsupp.notMem_support_iff.mp fun h => hd (Finset.mem_union_right _ h)
        rw [h1, h2]
    · intro y
      have hy_sum : (y : M) = ∑ d ∈ (eM.symm y.1).support, ((eM.symm y.1 d : M_sub d) : M) := by
        have := eM.apply_symm_apply y.1
        conv_lhs => rw [← this]
        change DirectSum.coeLinearMap M_sub (eM.symm y.1) = _
        rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
      have hx_sum : ∑ d ∈ (eM.symm y.1).support, x • ((eM.symm y.1 d : M_sub d) : M) = 0 := by
        rw [← Finset.smul_sum, ← hy_sum]
        exact y.2
      have hcomp_ker : ∀ d ∈ (eM.symm y.1).support,
          x • ((eM.symm y.1 d : M_sub d) : M) = 0 :=
        decomp_unique_of_inj hM.decomp (fun d => deg v₀ + d) (add_right_injective _)
          (fun d => x • ((eM.symm y.1 d : M_sub d) : M))
          (fun d _ => hM.graded_smul _ _ x hx_deg _ (eM.symm y.1 d).2) hx_sum
      let f : ⨁ d, K_sub d :=
        ∑ d ∈ (eM.symm y.1).support.attach,
          DirectSum.of (fun d => K_sub d) d.1
            ⟨⟨((eM.symm y.1 d.1 : M_sub d.1) : M), hcomp_ker d.1 d.2⟩, (eM.symm y.1 d.1).2⟩
      refine ⟨f, ?_⟩
      change DirectSum.coeLinearMap K_sub f = y
      apply Subtype.ext
      simp only [f, map_sum, DirectSum.coeLinearMap_of, Submodule.coe_sum]
      rw [Finset.sum_attach (eM.symm y.1).support (fun d => ((eM.symm y.1 d : M_sub d) : M))]
      exact hy_sum.symm
    · intro d₁ d₂ r hr y hy
      change (MvPolynomial.rename ι r) • (y : M) ∈ M_sub (d₁ + d₂)
      exact hM.graded_smul d₁ d₂ _ (rename_mem_degSubmodule deg ι hι_inj d₁ r hr) y.1 hy
  have hC_graded : IsGraded k (deg ∘ ι) C_type C_sub := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change Function.Injective (DirectSum.coeLinearMap C_sub)
      intro f₁ f₂ hfeq
      let s := f₁.support ∪ f₂.support
      have hlift : ∀ d : G, ∃ m : M, m ∈ M_sub d ∧ π m = (f₁ d : C_type) - (f₂ d : C_type) := by
        intro d
        rcases (f₁ d).2 with ⟨m₁, hm₁, hm₁eq⟩
        rcases (f₂ d).2 with ⟨m₂, hm₂, hm₂eq⟩
        refine ⟨m₁ - m₂, Submodule.sub_mem _ hm₁ hm₂, ?_⟩
        rw [map_sub]
        exact congrArg₂ (· - ·) hm₁eq hm₂eq
      choose lift hlift_mem hlift_eq using hlift
      have hpi_sum : π (∑ d ∈ s, lift d) = 0 := by
        rw [map_sum]
        have h1 : ∑ d ∈ s, π (lift d) =
            (∑ d ∈ s, (f₁ d : C_type)) - (∑ d ∈ s, (f₂ d : C_type)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun d _ => hlift_eq d
        have hf1 : ∑ d ∈ s, (f₁ d : C_type) = DirectSum.coeLinearMap C_sub f₁ := by
          rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
          exact (Finset.sum_subset Finset.subset_union_left fun d _ hd => by
            simp [DFinsupp.notMem_support_iff.mp hd]).symm
        have hf2 : ∑ d ∈ s, (f₂ d : C_type) = DirectSum.coeLinearMap C_sub f₂ := by
          rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
          exact (Finset.sum_subset Finset.subset_union_right fun d _ hd => by
            simp [DFinsupp.notMem_support_iff.mp hd]).symm
        rw [h1, hf1, hf2, hfeq, sub_self]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hpi_sum
      rcases hpi_sum with ⟨z, hz⟩
      have hz_sum : z = ∑ e ∈ (eM.symm z).support, ((eM.symm z e : M_sub e) : M) := by
        have := eM.apply_symm_apply z
        conv_lhs => rw [← this]
        change DirectSum.coeLinearMap M_sub (eM.symm z) = _
        rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
      have heq_sum : ∑ d ∈ s, lift d =
          ∑ e ∈ (eM.symm z).support, x • ((eM.symm z e : M_sub e) : M) := by
        rw [← hz, ← Finset.smul_sum, ← hz_sum]
        rfl
      refine DFinsupp.ext fun d => ?_
      by_cases hd : d ∈ s
      · have hlhs : (eM.symm (∑ d' ∈ s, lift d') d : M) = lift d := by
          rw [map_sum]
          change ((∑ d' ∈ s, eM.symm (lift d')) d : M) = _
          rw [DFinsupp.finsetSum_apply, Submodule.coe_sum, Finset.sum_eq_single d]
          · have := hM.decomp.ofBijective_coeLinearMap_same ⟨lift d, hlift_mem d⟩
            simpa [eM] using congrArg Subtype.val this
          · intro d' _ hd'
            have := hM.decomp.ofBijective_coeLinearMap_of_ne hd' ⟨lift d', hlift_mem d'⟩
            simpa [eM] using congrArg Subtype.val this
          · intro hnd; exact absurd hd hnd
        have hrhs : (eM.symm (∑ e ∈ (eM.symm z).support,
            x • ((eM.symm z e : M_sub e) : M)) d : M) ∈ xM := by
          rw [map_sum]
          change ((∑ e ∈ (eM.symm z).support,
            eM.symm (x • ((eM.symm z e : M_sub e) : M))) d : M) ∈ xM
          rw [DFinsupp.finsetSum_apply, Submodule.coe_sum]
          refine Submodule.sum_mem _ fun e _ => ?_
          by_cases he : deg v₀ + e = d
          · have hmem : x • ((eM.symm z e : M_sub e) : M) ∈ M_sub d := by
              rw [← he]
              exact hM.graded_smul _ _ x hx_deg _ (eM.symm z e).2
            have := hM.decomp.ofBijective_coeLinearMap_same ⟨x • ((eM.symm z e : M_sub e) : M), hmem⟩
            have hval : (eM.symm (x • ((eM.symm z e : M_sub e) : M)) d : M) =
                x • ((eM.symm z e : M_sub e) : M) := by
              simpa [eM] using congrArg Subtype.val this
            rw [hval]
            exact ⟨(eM.symm z e : M_sub e), rfl⟩
          · have hmem : x • ((eM.symm z e : M_sub e) : M) ∈ M_sub (deg v₀ + e) :=
              hM.graded_smul _ _ x hx_deg _ (eM.symm z e).2
            have := hM.decomp.ofBijective_coeLinearMap_of_ne he
              ⟨x • ((eM.symm z e : M_sub e) : M), hmem⟩
            have hval : (eM.symm (x • ((eM.symm z e : M_sub e) : M)) d : M) = 0 := by
              simpa [eM] using congrArg Subtype.val this
            rw [hval]
            exact Submodule.zero_mem _
        have hlift_xM : lift d ∈ xM := by
          rw [← hlhs, heq_sum]
          exact hrhs
        have hsub0 : (f₁ d : C_type) - (f₂ d : C_type) = 0 := by
          rw [← hlift_eq d, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact hlift_xM
        exact Subtype.ext (sub_eq_zero.mp hsub0)
      · have h1 : f₁ d = 0 := DFinsupp.notMem_support_iff.mp fun h => hd (Finset.mem_union_left _ h)
        have h2 : f₂ d = 0 := DFinsupp.notMem_support_iff.mp fun h => hd (Finset.mem_union_right _ h)
        rw [h1, h2]
    · intro y
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective xM y
      have hm_sum : m = ∑ d ∈ (eM.symm m).support, ((eM.symm m d : M_sub d) : M) := by
        have := eM.apply_symm_apply m
        conv_lhs => rw [← this]
        change DirectSum.coeLinearMap M_sub (eM.symm m) = _
        rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
      let f : ⨁ d, C_sub d :=
        ∑ d ∈ (eM.symm m).support,
          DirectSum.of (fun d => C_sub d) d
            ⟨π ((eM.symm m d : M_sub d) : M), ⟨_, (eM.symm m d).2, rfl⟩⟩
      refine ⟨f, ?_⟩
      change DirectSum.coeLinearMap C_sub f = _
      simp only [f, map_sum, DirectSum.coeLinearMap_of]
      rw [← map_sum, ← hm_sum]
    · intro d₁ d₂ r hr y hy
      rcases hy with ⟨m, hm, rfl⟩
      refine ⟨(MvPolynomial.rename ι r) • m,
        hM.graded_smul d₁ d₂ _ (rename_mem_degSubmodule deg ι hι_inj d₁ r hr) m hm, ?_⟩
      change π ((MvPolynomial.rename ι r) • m) = (MvPolynomial.rename ι r) • π m
      exact map_smul π _ m
  refine ⟨K_mod, inferInstance, inferInstance, inferInstance, hK_tower, hK_fg_R', K_sub,
    C_type, inferInstance, inferInstance, inferInstance, hC_tower, hC_fg_R', C_sub,
    hK_graded, hC_graded, ?_⟩
  intro d
  have hcomm : d + deg v₀ = deg v₀ + d := add_comm d (deg v₀)
  let f_d : M_sub d →ₗ[k] M_sub (d + deg v₀) :=
    { toFun := fun y =>
        ⟨x • y.1, hcomm ▸ hM.graded_smul _ _ x hx_deg y.1 y.2⟩
      map_add' := fun y₁ y₂ => Subtype.ext (smul_add x y₁.1 y₂.1)
      map_smul' := fun a y => Subtype.ext (smul_comm x a y.1) }
  let g_d : M_sub (d + deg v₀) →ₗ[k] C_sub (d + deg v₀) :=
    { toFun := fun y => ⟨π y.1, ⟨y.1, y.2, rfl⟩⟩
      map_add' := fun y₁ y₂ => Subtype.ext (map_add π y₁.1 y₂.1)
      map_smul' := fun a y => Subtype.ext (map_smul (π.restrictScalars k) a y.1) }
  have hker_eq : Module.finrank k (LinearMap.ker f_d) = Module.finrank k (K_sub d) := by
    refine LinearEquiv.finrank_eq
      { toFun := fun y => ⟨⟨y.1.1, by
          have := congrArg Subtype.val y.2
          exact this⟩, y.1.2⟩
        invFun := fun y => ⟨⟨y.1.1, y.2⟩, Subtype.ext y.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hg_surj : Function.Surjective g_d := by
    rintro ⟨c, ⟨m, hm, rfl⟩⟩
    exact ⟨⟨m, hm⟩, rfl⟩
  have hker_g : LinearMap.ker g_d = LinearMap.range f_d := by
    ext ⟨y, hy⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff, g_d, f_d,
      LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero]
    constructor
    · intro hpi
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hpi
      rcases hpi with ⟨z, hz⟩
      have hz_sum : z = ∑ e ∈ (eM.symm z).support, ((eM.symm z e : M_sub e) : M) := by
        have := eM.apply_symm_apply z
        conv_lhs => rw [← this]
        change DirectSum.coeLinearMap M_sub (eM.symm z) = _
        rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
      have hy_eq : y = ∑ e ∈ (eM.symm z).support, x • ((eM.symm z e : M_sub e) : M) := by
        rw [← hz, ← Finset.smul_sum, ← hz_sum]
        rfl
      have hfilt := decomp_sum_eq hM.decomp (eM.symm z).support
        (fun e => deg v₀ + e) (fun e => x • ((eM.symm z e : M_sub e) : M))
        (fun e _ => hM.graded_smul _ _ x hx_deg _ (eM.symm z e).2)
        (d + deg v₀) y hy hy_eq
      refine ⟨eM.symm z d, ?_⟩
      by_cases hd : d ∈ (eM.symm z).support
      · have hf : (eM.symm z).support.filter (fun e => deg v₀ + e = d + deg v₀) = {d} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨_, he⟩
            rw [add_comm d (deg v₀)] at he
            exact add_left_cancel he
          · rintro rfl
            exact ⟨hd, add_comm (deg v₀) e⟩
        rw [hf, Finset.sum_singleton] at hfilt
        exact hfilt.symm
      · have hf : (eM.symm z).support.filter (fun e => deg v₀ + e = d + deg v₀) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro e he hEq
          rw [add_comm d (deg v₀)] at hEq
          exact hd (add_left_cancel hEq ▸ he)
        rw [hf, Finset.sum_empty] at hfilt
        have hzero : (eM.symm z d : M_sub d) = 0 := DFinsupp.notMem_support_iff.mp hd
        rw [hfilt, hzero, ZeroMemClass.coe_zero, smul_zero]
    · rintro ⟨⟨w, hw⟩, hxw⟩
      change π y = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨w, hxw⟩
  have hcoker_eq : Module.finrank k (M_sub (d + deg v₀) ⧸ LinearMap.range f_d) =
      Module.finrank k (C_sub (d + deg v₀)) := by
    rw [← hker_g]
    exact LinearEquiv.finrank_eq (LinearMap.quotKerEquivOfSurjective g_d hg_surj)
  have : Module.Finite k (M_sub d) := hfin d
  have : Module.Finite k (M_sub (d + deg v₀)) := hfin (d + deg v₀)
  have hrk1 := LinearMap.finrank_range_add_finrank_ker f_d
  have hrk2 := Submodule.finrank_quotient_add_finrank (LinearMap.range f_d)
  rw [hker_eq] at hrk1
  rw [hcoker_eq] at hrk2
  have hrk1q : (Module.finrank k (LinearMap.range f_d) : ℚ) + (Module.finrank k (K_sub d) : ℚ) =
      (Module.finrank k (M_sub d) : ℚ) := by exact_mod_cast hrk1
  have hrk2q : (Module.finrank k (C_sub (d + deg v₀)) : ℚ) +
      (Module.finrank k (LinearMap.range f_d) : ℚ) =
      (Module.finrank k (M_sub (d + deg v₀)) : ℚ) := by exact_mod_cast hrk2
  linarith

/-! ### Part 4: Univariate Hilbert polynomial -/

lemma finite_fibers_univ (q : ℕ) (u : ℤ) :
    { c : Fin q →₀ ℕ | monomialDeg (fun _ : Fin q => (1 : ℤ)) c = u }.Finite := by
  have hsub : { c : Fin q →₀ ℕ | monomialDeg (fun _ : Fin q => (1 : ℤ)) c = u } ⊆
      (Finsupp.equivFunOnFinite.symm '' { f : Fin q → ℕ | ∀ i, f i ≤ u.natAbs }) := by
    intro c hc
    refine ⟨c, ?_, Finsupp.equivFunOnFinite.symm_apply_apply c⟩
    intro i
    have hsum : ∑ j : Fin q, (c j : ℤ) = u := by
      simpa [monomialDeg] using hc
    have hle : (c i : ℤ) ≤ ∑ j : Fin q, (c j : ℤ) :=
      Finset.single_le_sum (fun j _ => Nat.cast_nonneg (c j)) (Finset.mem_univ i)
    omega
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.image _ ?_
  have hpi : { f : Fin q → ℕ | ∀ i, f i ≤ u.natAbs } =
      Set.pi Set.univ (fun _ : Fin q => Set.Iic u.natAbs) := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_true_left]
  rw [hpi]
  exact Set.Finite.pi fun _ => Set.finite_Iic u.natAbs

lemma exists_upper_bound {α : Type*} (s : Finset α) (f : α → ℤ) :
    ∃ B : ℤ, ∀ a ∈ s, f a < B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => by simp at h⟩
  | insert x s _ ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max (f x + 1) B, fun a ha => ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
    · exact lt_of_lt_of_le (hB a ha') (le_max_right _ _)

lemma hilbert_univ (k : Type) [Field k] (q : ℕ) :
    ∀ (M : Type) [AddCommGroup M] [Module (MvPolynomial (Fin q) k) M] [Module k M]
      [IsScalarTower k (MvPolynomial (Fin q) k) M] [Module.Finite (MvPolynomial (Fin q) k) M]
      (M_sub : ℤ → Submodule k M),
      IsGraded k (fun _ : Fin q => (1 : ℤ)) M M_sub →
      ∃ (P : Polynomial ℚ) (B : ℤ),
        ∀ b ≥ B, (Module.finrank k (M_sub b) : ℚ) = P.eval (b : ℚ) := by
  induction q with
  | zero =>
    intro M _ _ _ _ _ M_sub hM
    obtain ⟨I, hI_mem, hI_span⟩ := exists_homog_generators hM
    obtain ⟨B, hB⟩ := exists_upper_bound I Prod.fst
    refine ⟨0, B, ?_⟩
    intro b hb
    have hbot : M_sub b = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hmem := mem_span_monomial_generators hM I hI_mem hI_span b x hx
      have hempty : { y : M | ∃ p ∈ I, ∃ c : Fin 0 →₀ ℕ,
          monomialDeg (fun _ : Fin 0 => (1 : ℤ)) c + p.1 = b ∧
          y = (MvPolynomial.monomial c (1 : k)) • p.2 } = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro p hp c hc _
        have hzero : monomialDeg (fun _ : Fin 0 => (1 : ℤ)) c = 0 := by
          simp [monomialDeg]
        have hlt := hB p hp
        omega
      rw [hempty, Submodule.span_empty, Submodule.mem_bot] at hmem
      exact hmem
    have hfr : Module.finrank k (M_sub b) = 0 := by
      rw [hbot]; exact finrank_bot k M
    simp [hfr]
  | succ q ih =>
    intro M _ _ _ _ _ M_sub hM
    have hfin : ∀ b, Module.Finite k (M_sub b) :=
      module_finite_of_finite_fibers hM (finite_fibers_univ (q + 1))
    have hcompl : ∀ v : Fin (q + 1), v ≠ Fin.last q ↔ ∃ w : Fin q, Fin.castSucc w = v := by
      intro v
      constructor
      · intro hv
        exact ⟨v.castPred hv, Fin.castSucc_castPred v hv⟩
      · rintro ⟨w, rfl⟩
        exact Fin.castSucc_ne_last w
    obtain ⟨K, _, _, _, _, _, K_sub, C, _, _, _, _, _, C_sub, hK, hC, hrec⟩ :=
      exact_seq_step (fun _ : Fin (q + 1) => (1 : ℤ)) Fin.castSucc (Fin.last q)
        (Fin.castSucc_injective q) hcompl M M_sub hM hfin
    obtain ⟨P_K, B_K, hPK⟩ := ih K K_sub hK
    obtain ⟨P_C, B_C, hPC⟩ := ih C C_sub hC
    let B : ℤ := max B_K B_C
    let Q : Polynomial ℚ := P_C.comp (Polynomial.X + 1) - P_K
    have hdiff : ∀ b ≥ B,
        (Module.finrank k (M_sub (b + 1)) : ℚ) - (Module.finrank k (M_sub b) : ℚ) =
          Q.eval (b : ℚ) := by
      intro b hb
      have hbK : b ≥ B_K := le_trans (le_max_left _ _) hb
      have hbC : b + 1 ≥ B_C := by
        have := le_trans (le_max_right B_K B_C) hb
        omega
      rw [hrec b, hPC (b + 1) hbC, hPK b hbK]
      simp [Q, Polynomial.eval_comp]
    obtain ⟨P, hP⟩ := poly_of_diff_univ (fun b => (Module.finrank k (M_sub b) : ℚ)) Q B hdiff
    exact ⟨P, B, hP⟩

/-! ### Part 5: Bivariate Hilbert polynomial and slice lemma -/

def bideg (p q : ℕ) : Fin p ⊕ Fin q → ℤ × ℤ :=
  Sum.elim (fun _ => (1, 0)) (fun _ => (0, 1))

lemma finite_fibers_biv (p q : ℕ) (u : ℤ × ℤ) :
    { c : (Fin p ⊕ Fin q) →₀ ℕ | monomialDeg (bideg p q) c = u }.Finite := by
  have hsub : { c : (Fin p ⊕ Fin q) →₀ ℕ | monomialDeg (bideg p q) c = u } ⊆
      (Finsupp.equivFunOnFinite.symm ''
        { f : Fin p ⊕ Fin q → ℕ | ∀ v, f v ≤ max u.1.natAbs u.2.natAbs }) := by
    intro c hc
    refine ⟨c, ?_, Finsupp.equivFunOnFinite.symm_apply_apply c⟩
    have hsum : (∑ i : Fin p, (c (Sum.inl i) : ℤ), ∑ j : Fin q, (c (Sum.inr j) : ℤ)) = u := by
      rw [← hc]
      ext
      · simp [monomialDeg, bideg, Fintype.sum_sum_type, Prod.fst_sum]
      · simp [monomialDeg, bideg, Fintype.sum_sum_type, Prod.snd_sum]
    intro v
    cases v with
    | inl i =>
      have h1 : ∑ i' : Fin p, (c (Sum.inl i') : ℤ) = u.1 := congrArg Prod.fst hsum
      have hle : (c (Sum.inl i) : ℤ) ≤ ∑ i' : Fin p, (c (Sum.inl i') : ℤ) :=
        Finset.single_le_sum (f := fun i' : Fin p => (c (Sum.inl i') : ℤ))
          (fun j _ => Nat.cast_nonneg _) (Finset.mem_univ i)
      omega
    | inr j =>
      have h2 : ∑ j' : Fin q, (c (Sum.inr j') : ℤ) = u.2 := congrArg Prod.snd hsum
      have hle : (c (Sum.inr j) : ℤ) ≤ ∑ j' : Fin q, (c (Sum.inr j') : ℤ) :=
        Finset.single_le_sum (f := fun j' : Fin q => (c (Sum.inr j') : ℤ))
          (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ j)
      omega
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.image _ ?_
  have hpi : { f : Fin p ⊕ Fin q → ℕ | ∀ v, f v ≤ max u.1.natAbs u.2.natAbs } =
      Set.pi Set.univ (fun _ : Fin p ⊕ Fin q => Set.Iic (max u.1.natAbs u.2.natAbs)) := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_true_left]
  rw [hpi]
  exact Set.Finite.pi fun _ => Set.finite_Iic _

lemma slice_hilbert (k : Type) [Field k] (p q : ℕ)
    (M : Type) [AddCommGroup M] [Module (MvPolynomial (Fin p ⊕ Fin q) k) M] [Module k M]
    [IsScalarTower k (MvPolynomial (Fin p ⊕ Fin q) k) M]
    [Module.Finite (MvPolynomial (Fin p ⊕ Fin q) k) M]
    (M_sub : ℤ × ℤ → Submodule k M) (hM : IsGraded k (bideg p q) M M_sub) (A₀ : ℤ) :
    ∃ (P₀ : Polynomial ℚ) (B₁ : ℤ),
      ∀ b ≥ B₁, (Module.finrank k (M_sub (A₀, b)) : ℚ) = P₀.eval (b : ℚ) := by
  classical
  let R := MvPolynomial (Fin p ⊕ Fin q) k
  let RY := MvPolynomial (Fin q) k
  let ιY : Fin q → Fin p ⊕ Fin q := Sum.inr
  let φY : RY →+* R := (MvPolynomial.rename ιY).toRingHom
  let : Module RY M := Module.compHom M φY
  have hM_RY_tower : IsScalarTower k RY M := by
    constructor
    intro a r x
    change (MvPolynomial.rename ιY (a • r)) • x = a • ((MvPolynomial.rename ιY r) • x)
    rw [map_smul, smul_assoc]
  have hsmul_slice : ∀ (r : RY) (b : ℤ) (x : M), x ∈ M_sub (A₀, b) →
      r • x ∈ ⨆ b' : ℤ, M_sub (A₀, b') := by
    intro r b x hx
    change (MvPolynomial.rename ιY r) • x ∈ ⨆ b' : ℤ, M_sub (A₀, b')
    rw [MvPolynomial.as_sum r, map_sum, Finset.sum_smul]
    refine Submodule.sum_mem _ fun c _ => ?_
    have hdeg : MvPolynomial.rename ιY (MvPolynomial.monomial c (r.coeff c)) ∈
        degSubmodule k (bideg p q) (0, monomialDeg (fun _ : Fin q => (1 : ℤ)) c) := by
      have h1 : MvPolynomial.monomial c (r.coeff c) ∈
          degSubmodule k (bideg p q ∘ ιY) (0, monomialDeg (fun _ : Fin q => (1 : ℤ)) c) := by
        have h2 := monomial_mem_degSubmodule k (bideg p q ∘ ιY) c (r.coeff c)
        have h3 : monomialDeg (bideg p q ∘ ιY) c =
            (0, monomialDeg (fun _ : Fin q => (1 : ℤ)) c) := by
          ext
          · simp [monomialDeg, bideg, ιY, Prod.fst_sum]
          · simp [monomialDeg, bideg, ιY, Prod.snd_sum]
        rwa [h3] at h2
      exact rename_mem_degSubmodule (bideg p q) ιY Sum.inr_injective _ _ h1
    have hmem := hM.graded_smul _ _ _ hdeg x hx
    have heq : (0, monomialDeg (fun _ : Fin q => (1 : ℤ)) c) + (A₀, b) =
        (A₀, monomialDeg (fun _ : Fin q => (1 : ℤ)) c + b) := by
      ext <;> simp
    rw [heq] at hmem
    exact Submodule.mem_iSup_of_mem _ hmem
  let N_k : Submodule k M := ⨆ b : ℤ, M_sub (A₀, b)
  let N : Submodule RY M :=
    { carrier := N_k
      add_mem' := N_k.add_mem'
      zero_mem' := N_k.zero_mem'
      smul_mem' := fun r x hx => by
        have hle : N_k ≤ Submodule.comap (LinearMap.lsmul RY M r |>.restrictScalars k) N_k := by
          rw [iSup_le_iff]
          intro b y hy
          exact hsmul_slice r b y hy
        exact hle hx }
  have hN_tower : IsScalarTower k RY N := by
    constructor
    intro a r x
    apply Subtype.ext
    exact smul_assoc a r (x : M)
  -- Finite generation of N over RY
  obtain ⟨I, hI_mem, hI_span⟩ := exists_homog_generators hM
  let genSet : Set M :=
    ⋃ pI ∈ (I : Set ((ℤ × ℤ) × M)),
      (fun α : Fin p →₀ ℕ =>
        (MvPolynomial.monomial (Finsupp.mapDomain (Sum.inl : Fin p → Fin p ⊕ Fin q) α) (1 : k)) •
          pI.2) ''
        { α : Fin p →₀ ℕ | monomialDeg (fun _ : Fin p => (1 : ℤ)) α = A₀ - pI.1.1 }
  have hgenSet_fin : genSet.Finite :=
    I.finite_toSet.biUnion fun pI _ => (finite_fibers_univ p (A₀ - pI.1.1)).image _
  have hgenSet_sub : genSet ⊆ (N : Set M) := by
    rintro y hy
    simp only [genSet, Set.mem_iUnion, Set.mem_image, Finset.mem_coe] at hy
    rcases hy with ⟨pI, hpI, α, hα, rfl⟩
    have hdeg : monomialDeg (bideg p q) (Finsupp.mapDomain Sum.inl α) = (A₀ - pI.1.1, 0) := by
      have h1 : monomialDeg (bideg p q) (Finsupp.mapDomain Sum.inl α) =
          monomialDeg (bideg p q ∘ Sum.inl) α := by
        simp only [monomialDeg, Function.comp_apply]
        rw [Fintype.sum_sum_type]
        have hright : ∑ j : Fin q,
            ((Finsupp.mapDomain (Sum.inl : Fin p → Fin p ⊕ Fin q) α (Sum.inr j) : ℤ) •
              bideg p q (Sum.inr j)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [Finsupp.mapDomain_of_notMem_range]
          · simp
          · simp
        rw [hright, add_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finsupp.mapDomain_apply Sum.inl_injective]
      rw [h1]
      ext
      · simpa [monomialDeg, bideg, Prod.fst_sum] using hα
      · simp [monomialDeg, bideg, Prod.snd_sum]
    have hmem := hM.graded_smul _ _ _
      (monomial_mem_degSubmodule k (bideg p q) (Finsupp.mapDomain Sum.inl α) 1) _ (hI_mem pI hpI)
    rw [hdeg] at hmem
    have heq : (A₀ - pI.1.1, (0 : ℤ)) + pI.1 = (A₀, pI.1.2) := by
      ext <;> simp
    rw [heq] at hmem
    exact Submodule.mem_iSup_of_mem pI.1.2 hmem
  have hN_fg : Module.Finite RY N := by
    have hspan_le : N ≤ Submodule.span RY genSet := by
      change (N_k : Set M) ⊆ (Submodule.span RY genSet : Set M)
      change N_k ≤ (Submodule.span RY genSet).restrictScalars k
      rw [iSup_le_iff]
      intro b x hx
      have hx_span := mem_span_monomial_generators hM I hI_mem hI_span (A₀, b) x hx
      refine Submodule.span_le.mpr ?_ hx_span
      rintro y ⟨pI, hpI, c, hc, rfl⟩
      let α : Fin p →₀ ℕ := c.comapDomain Sum.inl Sum.inl_injective.injOn
      let β : Fin q →₀ ℕ := c.comapDomain Sum.inr Sum.inr_injective.injOn
      have hc_split : c = Finsupp.mapDomain Sum.inl α + Finsupp.mapDomain Sum.inr β := by
        ext v
        cases v with
        | inl i =>
          simp [α, β, Finsupp.mapDomain_apply Sum.inl_injective,
            Finsupp.mapDomain_of_notMem_range]
        | inr j =>
          simp [α, β, Finsupp.mapDomain_apply Sum.inr_injective,
            Finsupp.mapDomain_of_notMem_range]
      have hα_deg : monomialDeg (fun _ : Fin p => (1 : ℤ)) α = A₀ - pI.1.1 := by
        have h1 : (monomialDeg (bideg p q) c).1 + pI.1.1 = A₀ := congrArg Prod.fst hc
        have h2 : (monomialDeg (bideg p q) c).1 = monomialDeg (fun _ : Fin p => (1 : ℤ)) α := by
          simp [monomialDeg, bideg, Fintype.sum_sum_type, Prod.fst_sum, α]
        omega
      have hmon_mul : MvPolynomial.monomial c (1 : k) =
          MvPolynomial.rename ιY (MvPolynomial.monomial β (1 : k)) *
            MvPolynomial.monomial (Finsupp.mapDomain Sum.inl α) (1 : k) := by
        rw [MvPolynomial.rename_monomial, MvPolynomial.monomial_mul, mul_one, add_comm, hc_split]
      change (MvPolynomial.monomial c (1 : k)) • pI.2 ∈ Submodule.span RY genSet
      rw [hmon_mul, mul_smul]
      change (MvPolynomial.monomial β (1 : k)) •
        ((MvPolynomial.monomial (Finsupp.mapDomain Sum.inl α) (1 : k)) • pI.2) ∈
          Submodule.span RY genSet
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      simp only [genSet, Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
      exact ⟨pI, hpI, α, hα_deg, rfl⟩
    have htop : Submodule.span RY (N.subtype ⁻¹' genSet) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : (x : M) ∈ Submodule.span RY genSet := hspan_le x.2
      have hmap : Submodule.map N.subtype (Submodule.span RY (N.subtype ⁻¹' genSet)) =
          Submodule.span RY genSet := by
        rw [Submodule.map_span, Set.image_preimage_eq_iff.mpr]
        simpa using hgenSet_sub
      rw [← hmap] at hx
      rcases hx with ⟨x', hx', hxx'⟩
      have : x' = x := Subtype.ext hxx'
      rwa [← this]
    have hpre_fin : (N.subtype ⁻¹' genSet).Finite :=
      hgenSet_fin.preimage Subtype.coe_injective.injOn
    exact Module.Finite.of_fg_top ⟨hpre_fin.toFinset, by simpa using htop⟩
  let N_sub : ℤ → Submodule k N := fun b => (M_sub (A₀, b)).comap (N.subtype.restrictScalars k)
  let eM := LinearEquiv.ofBijective (DirectSum.coeLinearMap M_sub) hM.decomp
  have hN_graded : IsGraded k (fun _ : Fin q => (1 : ℤ)) N N_sub := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change Function.Injective (DirectSum.coeLinearMap N_sub)
      intro f₁ f₂ hfeq
      let s := f₁.support ∪ f₂.support
      have hsum : ∑ b ∈ s, (((f₁ b : N) : M) - ((f₂ b : N) : M)) = 0 := by
        rw [Finset.sum_sub_distrib, sub_eq_zero]
        have h1 : ∑ b ∈ s, ((f₁ b : N) : M) = (DirectSum.coeLinearMap N_sub f₁ : M) := by
          rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum, Submodule.coe_sum]
          exact (Finset.sum_subset Finset.subset_union_left fun b _ hb => by
            simp [DFinsupp.notMem_support_iff.mp hb]).symm
        have h2 : ∑ b ∈ s, ((f₂ b : N) : M) = (DirectSum.coeLinearMap N_sub f₂ : M) := by
          rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum, Submodule.coe_sum]
          exact (Finset.sum_subset Finset.subset_union_right fun b _ hb => by
            simp [DFinsupp.notMem_support_iff.mp hb]).symm
        rw [h1, h2, hfeq]
      have hzero := decomp_unique_of_inj hM.decomp (fun b => (A₀, b))
        (fun _ _ h => congrArg Prod.snd h)
        (fun b => ((f₁ b : N) : M) - ((f₂ b : N) : M))
        (fun b _ => Submodule.sub_mem _ (f₁ b).2 (f₂ b).2) hsum
      refine DFinsupp.ext fun b => ?_
      by_cases hb : b ∈ s
      · exact Subtype.ext (Subtype.ext (sub_eq_zero.mp (hzero b hb)))
      · have h1 : f₁ b = 0 := DFinsupp.notMem_support_iff.mp fun h => hb (Finset.mem_union_left _ h)
        have h2 : f₂ b = 0 := DFinsupp.notMem_support_iff.mp fun h => hb (Finset.mem_union_right _ h)
        rw [h1, h2]
    · intro x
      have hrange : N_k ≤ Submodule.map (N.subtype.restrictScalars k)
          (LinearMap.range (DirectSum.coeLinearMap N_sub)) := by
        rw [iSup_le_iff]
        intro b y hy
        have hyN : y ∈ N := Submodule.mem_iSup_of_mem b hy
        refine ⟨⟨y, hyN⟩, ⟨DirectSum.of (fun b => N_sub b) b ⟨⟨y, hyN⟩, hy⟩, ?_⟩, rfl⟩
        simp
      rcases hrange x.2 with ⟨x', ⟨f, hf⟩, hxx'⟩
      exact ⟨f, by rwa [Subtype.ext hxx'] at hf⟩
    · intro d₁ d₂ r hr y hy
      change (MvPolynomial.rename ιY r) • (y : M) ∈ M_sub (A₀, d₁ + d₂)
      have hr' : r ∈ degSubmodule k (bideg p q ∘ ιY) (0, d₁) := by
        intro c hc
        have h1 := mem_degSubmodule.mp hr c hc
        ext
        · simp [monomialDeg, bideg, ιY, Prod.fst_sum]
        · simpa [monomialDeg, bideg, ιY, Prod.snd_sum] using h1
      have hmem := hM.graded_smul (0, d₁) (A₀, d₂) _
        (rename_mem_degSubmodule (bideg p q) ιY Sum.inr_injective (0, d₁) r hr') y.1 hy
      have heq : ((0 : ℤ), d₁) + (A₀, d₂) = (A₀, d₁ + d₂) := by ext <;> simp
      rwa [heq] at hmem
  obtain ⟨P₀, B₁, hP₀⟩ := hilbert_univ k q N N_sub hN_graded
  refine ⟨P₀, B₁, fun b hb => ?_⟩
  have hfr : Module.finrank k (M_sub (A₀, b)) = Module.finrank k (N_sub b) := by
    refine LinearEquiv.finrank_eq
      { toFun := fun y => ⟨⟨y.1, Submodule.mem_iSup_of_mem b y.2⟩, y.2⟩
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  rw [hfr]
  exact hP₀ b hb

lemma hilbert_biv (k : Type) [Field k] (q p : ℕ) :
    ∀ (M : Type) [AddCommGroup M] [Module (MvPolynomial (Fin p ⊕ Fin q) k) M] [Module k M]
      [IsScalarTower k (MvPolynomial (Fin p ⊕ Fin q) k) M]
      [Module.Finite (MvPolynomial (Fin p ⊕ Fin q) k) M]
      (M_sub : ℤ × ℤ → Submodule k M),
      IsGraded k (bideg p q) M M_sub →
      ∃ (P : MvPolynomial (Fin 2) ℚ) (A B : ℤ),
        ∀ a ≥ A, ∀ b ≥ B,
          Module.Finite k (M_sub (a, b)) ∧
          (Module.finrank k (M_sub (a, b)) : ℚ) =
            MvPolynomial.eval ![(a : ℚ), (b : ℚ)] P := by
  induction p with
  | zero =>
    intro M _ _ _ _ _ M_sub hM
    obtain ⟨I, hI_mem, hI_span⟩ := exists_homog_generators hM
    obtain ⟨A, hA⟩ := exists_upper_bound I (fun p => p.1.1)
    refine ⟨0, A, 0, ?_⟩
    intro a ha b _
    have hbot : M_sub (a, b) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hmem := mem_span_monomial_generators hM I hI_mem hI_span (a, b) x hx
      have hempty : { y : M | ∃ p ∈ I, ∃ c : (Fin 0 ⊕ Fin q) →₀ ℕ,
          monomialDeg (bideg 0 q) c + p.1 = (a, b) ∧
          y = (MvPolynomial.monomial c (1 : k)) • p.2 } = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro p hp c hc _
        have h1 : (monomialDeg (bideg 0 q) c).1 + p.1.1 = a := congrArg Prod.fst hc
        have hzero : (monomialDeg (bideg 0 q) c).1 = 0 := by
          simp [monomialDeg, bideg, Fintype.sum_sum_type, Prod.fst_sum]
        have hlt := hA p hp
        omega
      rw [hempty, Submodule.span_empty, Submodule.mem_bot] at hmem
      exact hmem
    refine ⟨module_finite_of_finite_fibers hM (finite_fibers_biv 0 q) (a, b), ?_⟩
    have hfr : Module.finrank k (M_sub (a, b)) = 0 := by
      rw [hbot]; exact finrank_bot k M
    simp [hfr]
  | succ p ih =>
    intro M _ _ _ _ _ M_sub hM
    have hfin : ∀ d, Module.Finite k (M_sub d) :=
      module_finite_of_finite_fibers hM (finite_fibers_biv (p + 1) q)
    let ι : Fin p ⊕ Fin q → Fin (p + 1) ⊕ Fin q := Sum.map Fin.castSucc id
    let v₀ : Fin (p + 1) ⊕ Fin q := Sum.inl (Fin.last p)
    have hι_inj : Function.Injective ι :=
      Function.Injective.sumMap (Fin.castSucc_injective p) Function.injective_id
    have hι_compl : ∀ v : Fin (p + 1) ⊕ Fin q, v ≠ v₀ ↔ ∃ w : Fin p ⊕ Fin q, ι w = v := by
      intro v
      cases v with
      | inl i =>
        constructor
        · intro hi
          have hi' : i ≠ Fin.last p := fun h => hi (congrArg Sum.inl h)
          exact ⟨Sum.inl (i.castPred hi'), congrArg Sum.inl (Fin.castSucc_castPred i hi')⟩
        · rintro ⟨w, hw⟩
          cases w with
          | inl j =>
            intro h
            have h1 : Fin.castSucc j = i := Sum.inl.inj hw
            have h2 : i = Fin.last p := Sum.inl.inj h
            exact Fin.castSucc_ne_last j (h1.trans h2)
          | inr j => exact absurd hw (by simp [ι])
      | inr j =>
        constructor
        · intro _
          exact ⟨Sum.inr j, rfl⟩
        · intro _ h
          exact absurd h (by simp [v₀])
    have hdeg_comp : bideg (p + 1) q ∘ ι = bideg p q := by
      ext w <;> cases w <;> rfl
    obtain ⟨K, _, _, _, _, _, K_sub, C, _, _, _, _, _, C_sub, hK, hC, hrec⟩ :=
      exact_seq_step (bideg (p + 1) q) ι v₀ hι_inj hι_compl M M_sub hM hfin
    rw [hdeg_comp] at hK hC
    obtain ⟨P_K, A_K, B_K, hPK⟩ := ih K K_sub hK
    obtain ⟨P_C, A_C, B_C, hPC⟩ := ih C C_sub hC
    let A₀ : ℤ := max A_K A_C
    let B₀ : ℤ := max B_K B_C
    obtain ⟨P₀, B₁, hP₀⟩ := slice_hilbert k (p + 1) q M M_sub hM A₀
    let B : ℤ := max B₀ B₁
    let P_C_shift : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2) + 1, MvPolynomial.X (1 : Fin 2)] P_C
    have hPC_shift_eval : ∀ (P : MvPolynomial (Fin 2) ℚ) (u v : ℚ),
        MvPolynomial.eval ![u, v]
          (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2) + 1, MvPolynomial.X (1 : Fin 2)] P) =
        MvPolynomial.eval ![u + 1, v] P := by
      intro P u v
      induction P using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, map_add, hp₁, hp₂]
      | mul_X p₁ i hp₁ =>
        rw [map_mul, map_mul, map_mul, hp₁]
        fin_cases i
        · simp
        · simp
    let Q : MvPolynomial (Fin 2) ℚ := P_C_shift - P_K
    have hdiff : ∀ a ≥ A₀, ∀ b ≥ B,
        (Module.finrank k (M_sub (a + 1, b)) : ℚ) - (Module.finrank k (M_sub (a, b)) : ℚ) =
          MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q := by
      intro a ha b hb
      have haK : a ≥ A_K := le_trans (le_max_left _ _) ha
      have haC : a + 1 ≥ A_C := by
        have := le_trans (le_max_right A_K A_C) ha
        omega
      have hb0 : b ≥ B₀ := le_trans (le_max_left _ _) hb
      have hbK : b ≥ B_K := le_trans (le_max_left _ _) hb0
      have hbC : b ≥ B_C := le_trans (le_max_right _ _) hb0
      have hstep := hrec (a, b)
      have hadd : (a, b) + bideg (p + 1) q v₀ = (a + 1, b) := by
        ext <;> simp [bideg, v₀]
      rw [hadd] at hstep
      rw [hstep, (hPC (a + 1) haC b hbC).2, (hPK a haK b hbK).2]
      simp only [Q, P_C_shift, map_sub, hPC_shift_eval, Int.cast_add, Int.cast_one]
    have hinit : ∀ b ≥ B, (Module.finrank k (M_sub (A₀, b)) : ℚ) = P₀.eval (b : ℚ) :=
      fun b hb => hP₀ b (le_trans (le_max_right _ _) hb)
    obtain ⟨P, hP⟩ := poly_of_diff_biv (fun d => (Module.finrank k (M_sub d) : ℚ)) Q P₀ A₀ B
      hdiff hinit
    exact ⟨P, A₀, B, fun a ha b hb => ⟨hfin (a, b), hP a ha b hb⟩⟩

lemma mem_bidegSubmodule_of_mem_degSubmodule {p q : ℕ} {k : Type} [Field k]
    {d : ℤ × ℤ} {r : MvPolynomial (Fin p ⊕ Fin q) k}
    (hr : r ∈ degSubmodule k (bideg p q) d) :
    r ∈ bidegSubmodule (p := p) (q := q) k d := by
  intro c hc
  have h1 := mem_degSubmodule.mp hr c hc
  rw [← h1]
  ext
  · simp [monomialDeg, bideg, Fintype.sum_sum_type, Prod.fst_sum]
  · simp [monomialDeg, bideg, Fintype.sum_sum_type, Prod.snd_sum]

end OMA.P_mo_436600

theorem OMA.solution : type_of% @OMA.S_mo_436600.main := by
  intro k _ n m M _ _ _ _ _ M_sub hM
  have hG : OMA.P_mo_436600.IsGraded k (OMA.P_mo_436600.bideg (n + 1) (m + 1)) M M_sub := by
    refine ⟨hM.decomp, ?_⟩
    intro d₁ d₂ r hr x hx
    exact hM.graded_smul d₁.1 d₁.2 d₂.1 d₂.2 r
      (OMA.P_mo_436600.mem_bidegSubmodule_of_mem_degSubmodule hr) x hx
  exact OMA.P_mo_436600.hilbert_biv k (m + 1) (n + 1) M M_sub hG
