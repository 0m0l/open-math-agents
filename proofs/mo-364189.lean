import OMAStatements.S_mo_364189
open OMA.S_mo_364189

namespace MO364189
open MvPolynomial Finset

abbrev Ex (σ : Type*) := σ →₀ ℕ
abbrev Pol (σ K : Type*) [CommSemiring K] := MvPolynomial σ K

noncomputable def wt {σ : Type*} (w : σ → ℕ) : Ex σ →+ ℕ := Finsupp.weight w

@[simp] lemma wt_single {σ : Type*} (w : σ → ℕ) (x : σ) :
    wt w (Finsupp.single x 1) = w x := by
  simp [wt, Finsupp.weight_single]

section Algebra
variable {σ K ι κ : Type*} [Field K]

def Head (w : σ → ℕ) (a : Ex σ) (p : Pol σ K) : Prop :=
  coeff a p = 1 ∧ ∀ b, wt w a ≤ wt w b → b ≠ a → coeff b p = 0

lemma shift_head {w : σ → ℕ} {a : Ex σ} {p : Pol σ K} (h : Head w a p)
    (b : Ex σ) : Head w (b + a) (monomial b 1 * p) := by
  classical
  constructor
  · rw [mul_comm, add_comm b a, coeff_mul_monomial, h.1, mul_one]
  · intro x hx hne
    rw [mul_comm, coeff_mul_monomial']
    split_ifs with hbx
    · have he := tsub_add_cancel_of_le hbx
      have hw := congrArg (wt w) he
      simp only [map_add] at hw hx
      rw [h.2 _ (by omega) (by intro h'; apply hne; rw [h', add_comm] at he; exact he.symm), zero_mul]
    · rfl

lemma head_mul {w : σ → ℕ} {a b : Ex σ} {p q : Pol σ K}
    (hp : Head w a p) (hq : Head w b q) : Head w (a + b) (p * q) := by
  classical
  have bound : ∀ {x y : Ex σ}, x ∈ p.support → y ∈ q.support →
      wt w (a + b) ≤ wt w (x + y) → x = a ∧ y = b := by
    intro x y hx hy h
    have hxp := mem_support_iff.mp hx
    have hyq := mem_support_iff.mp hy
    have hxa : x = a ∨ wt w x < wt w a := by
      by_contra! hh
      exact hxp (hp.2 _ hh.2 hh.1)
    have hyb : y = b ∨ wt w y < wt w b := by
      by_contra! hh
      exact hyq (hq.2 _ hh.2 hh.1)
    simp only [map_add] at h
    rcases hxa with rfl | hh <;> rcases hyb with rfl | hj <;> first | exact ⟨rfl, rfl⟩ | omega
  constructor
  · rw [coeff_mul]
    rw [Finset.sum_eq_single (a,b)]
    · simp [hp.1, hq.1]
    · intro xy hxy hne
      by_contra hn
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
      obtain ⟨hx,hy⟩ := bound (x := xy.1) (y := xy.2)
        (mem_support_iff.mpr fun h => hn (by rw [h, zero_mul]))
        (mem_support_iff.mpr fun h => hn (by rw [h, mul_zero])) (by rw [hs])
      exact hne (Prod.ext hx hy)
    · simp
  · intro x hx hne
    by_contra hn
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul p q (mem_support_iff.mpr hn))
    obtain ⟨rfl,rfl⟩ := bound hu hv hx
    exact hne rfl

noncomputable def piece (w : σ → ℕ) (g : ι → Pol σ K) (l : ι → Ex σ) (t : ℕ) :
    Submodule K (Pol σ K) :=
  Submodule.span K {p | ∃ b i, wt w (b + l i) < t ∧ p = monomial b 1 * g i}

lemma piece_gen {w : σ → ℕ} {g : ι → Pol σ K} {l : ι → Ex σ} {t : ℕ}
    (b : Ex σ) (i : ι) (h : wt w (b + l i) < t) :
    monomial b 1 * g i ∈ piece w g l t :=
  Submodule.subset_span ⟨b,i,h,rfl⟩

lemma piece_mono {w : σ → ℕ} {g : ι → Pol σ K} {l : ι → Ex σ} {t u : ℕ} (h : t ≤ u) :
    piece w g l t ≤ piece w g l u := by
  apply Submodule.span_mono
  rintro p ⟨b,i,hi,rfl⟩
  exact ⟨b,i,lt_of_lt_of_le hi h,rfl⟩

lemma piece_shift {w : σ → ℕ} {g : ι → Pol σ K} {l : ι → Ex σ} {t : ℕ}
    (b : Ex σ) {p : Pol σ K} (hp : p ∈ piece w g l t) :
    monomial b 1 * p ∈ piece w g l (wt w b + t) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨a,i,hi,rfl⟩ := hp
    rw [← mul_assoc, monomial_mul, mul_one]
    apply piece_gen
    simpa [add_assoc] using Nat.add_lt_add_left hi (wt w b)
  | zero => simp
  | add p q hp hq ihp ihq => rw [mul_add]; exact Submodule.add_mem _ ihp ihq
  | smul c p hp ih =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c ih

lemma piece_coeff {w : σ → ℕ} {g : ι → Pol σ K} {l : ι → Ex σ}
    (hg : ∀ i, Head w (l i) (g i)) {t : ℕ} {p : Pol σ K}
    (hp : p ∈ piece w g l t) (a : Ex σ) (ha : t ≤ wt w a) : coeff a p = 0 := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨b,i,hi,rfl⟩ := hp
    exact (shift_head (hg i) b).2 _ (by omega) (by intro h; rw [h] at ha; omega)
  | zero => simp
  | add p q hp hq ihp ihq => simp [ihp, ihq]
  | smul c p hp ih => simp [coeff_smul, ih]

lemma piece_exists (w : σ → ℕ) (g : ι → Pol σ K) (l : ι → Ex σ)
    {p : Pol σ K} (hp : p ∈ Ideal.span (Set.range g)) : ∃ t, p ∈ piece w g l t := by
  let I : Ideal (Pol σ K) :=
    { carrier := {q | ∃ t, q ∈ piece w g l t}
      zero_mem' := ⟨0, Submodule.zero_mem _⟩
      add_mem' := by
        rintro p q ⟨t,ht⟩ ⟨u,hu⟩
        exact ⟨max t u, Submodule.add_mem _ (piece_mono (le_max_left _ _) ht)
          (piece_mono (le_max_right _ _) hu)⟩
      smul_mem' := by
        intro c p hp
        obtain ⟨t,ht⟩ := hp
        change ∃ u, c * p ∈ piece w g l u
        induction c using MvPolynomial.induction_on' with
        | monomial b a =>
          refine ⟨wt w b + t, ?_⟩
          simpa only [smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one] using
            (Submodule.smul_mem (piece w g l (wt w b + t)) a (piece_shift b ht))
        | add f q hf hq =>
          obtain ⟨v,hv⟩ := hf
          obtain ⟨u,hu⟩ := hq
          exact ⟨max v u, by
            rw [add_mul]
            exact Submodule.add_mem _ (piece_mono (le_max_left _ _) hv)
              (piece_mono (le_max_right _ _) hu)⟩ }
  suffices Ideal.span (Set.range g) ≤ I from this hp
  apply Ideal.span_le.mpr
  rintro p ⟨i,rfl⟩
  exact ⟨wt w (0 + l i) + 1, by simpa using
    (piece_gen (g := g) (l := l) 0 i (Nat.lt_succ_self (wt w (0 + l i))))⟩

end Algebra

section Normal
variable {σ K ι κ : Type*} [Field K]

lemma correction_formula (f : Ex σ → Pol σ K) (p : Pol σ K) :
    Finsupp.linearCombination K f ((basisMonomials σ K).repr p) = ∑ a ∈ p.support, coeff a p • f a := by
  rw [Finsupp.linearCombination_apply]
  exact MvPolynomial.sum_def

lemma correction_head {w : σ → ℕ} {a : Ex σ} {p : Pol σ K} (h : Head w a p)
    (f : Ex σ → Pol σ K) (hf : ∀ b, wt w b < wt w a → f b = 0) :
    Finsupp.linearCombination K f ((basisMonomials σ K).repr p) = f a := by
  classical
  rw [correction_formula, Finset.sum_eq_single a]
  · simp [h.1]
  · intro b hb hne
    by_cases hw : wt w b < wt w a
    · simp [hf b hw]
    · simp [h.2 b (by omega) hne]
  · intro hn
    exact (hn (mem_support_iff.mpr (by simp [h.1]))).elim

set_option maxHeartbeats 1500000 in
lemma piece_trim {w : σ → ℕ} {g : ι → Pol σ K} {l : ι → Ex σ}
    (hg : ∀ i, Head w (l i) (g i))
    (hs : ∀ b i d j, b + l i = d + l j →
      monomial b 1 * g i - monomial d 1 * g j ∈ piece w g l (wt w (b + l i)))
    {t : ℕ} {p : Pol σ K} (hp : p ∈ piece w g l (t+1))
    (hz : ∀ a, wt w a = t → coeff a p = 0) :
    p ∈ piece w g l t := by
  classical
  let f (a : Ex σ) : Pol σ K :=
    if h : wt w a = t ∧ ∃ i, l i ≤ a then
      monomial (a - l h.2.choose) 1 * g h.2.choose
    else 0
  let L : Pol σ K →ₗ[K] Pol σ K :=
    (Finsupp.linearCombination K f).comp (basisMonomials σ K).repr.toLinearMap
  have LF (q : Pol σ K) : L q = Finsupp.linearCombination K f ((basisMonomials σ K).repr q) := rfl
  have ht : ∀ q ∈ piece w g l (t+1), q - L q ∈ piece w g l t := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨b,i,hi,rfl⟩ := hq
      have hh := shift_head (hg i) b
      rw [LF, correction_head hh _ (by intro a ha; exact dif_neg (by omega))]
      by_cases he : wt w (b + l i) = t
      · have hex : wt w (b + l i) = t ∧ ∃ j, l j ≤ b + l i :=
          ⟨he,i,le_add_left (le_refl _)⟩
        dsimp only [f]
        rw [dif_pos hex]
        apply piece_mono (Nat.le_of_eq he)
        exact hs b i ((b + l i) - l hex.2.choose) hex.2.choose
          (tsub_add_cancel_of_le hex.2.choose_spec).symm
      · dsimp only [f]
        rw [dif_neg (fun H => he H.1), sub_zero]
        exact piece_gen (g := g) (l := l) b i (by omega)
    | zero => simp
    | add q r hq hr iq ir =>
      rw [map_add, add_sub_add_comm]
      exact Submodule.add_mem _ iq ir
    | smul a q hq iq =>
      rw [map_smul, ← smul_sub]
      exact Submodule.smul_mem _ a iq
  have hl : L p = 0 := by
    rw [LF, correction_formula]
    apply Finset.sum_eq_zero
    intro a ha
    by_cases he : wt w a = t
    · simp [hz a he]
    · simp [f, he]
  simpa [hl] using ht p hp

lemma head_div {w : σ → ℕ} {g : ι → Pol σ K} {l : ι → Ex σ}
    (hg : ∀ i, Head w (l i) (g i))
    (hs : ∀ b i d j, b + l i = d + l j →
      monomial b 1 * g i - monomial d 1 * g j ∈ piece w g l (wt w (b + l i)))
    {p : Pol σ K} (hp : p ∈ Ideal.span (Set.range g)) {a : Ex σ} (ha : coeff a p ≠ 0)
    (hmax : ∀ b, wt w a < wt w b → coeff b p = 0) : ∃ i, l i ≤ a := by
  obtain ⟨t, ht⟩ := piece_exists w g l hp
  have trim : ∀ t, p ∈ piece w g l t → p ∈ piece w g l (wt w a + 1) := by
    intro t
    induction t with
    | zero => intro h; exact piece_mono (Nat.zero_le _) h
    | succ t ih =>
      intro ht
      by_cases hh : t ≤ wt w a
      · exact piece_mono (by omega) ht
      · exact ih (piece_trim hg hs ht (by intro b hb; exact hmax b (by omega)))
  have ht := trim t ht
  by_contra hn
  apply ha
  suffices hh : ∀ q ∈ piece w g l (wt w a + 1), coeff a q = 0 from hh p ht
  intro q hq
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨b,i,hi,rfl⟩ := hq
    exact (shift_head (hg i) b).2 _ (by omega) (by
      intro h
      exact hn ⟨i, h ▸ le_add_left (le_refl _)⟩)
  | zero => simp
  | add q r hq hr iq ir => simp [iq,ir]
  | smul c q hq iq => simp [coeff_smul, iq]

lemma intersection {w : σ → ℕ} {g : ι → Pol σ K} {l : ι → Ex σ}
    {f : κ → Pol σ K} {v : κ → Ex σ}
    (hg : ∀ i, Head w (l i) (g i)) (hf : ∀ i, Head w (v i) (f i))
    (hl : ∀ b i d j, b + l i = d + l j →
      monomial b 1 * g i - monomial d 1 * g j ∈ piece w g l (wt w (b + l i)))
    (hv : ∀ b i d j, b + v i = d + v j →
      monomial b 1 * f i - monomial d 1 * f j ∈ piece w f v (wt w (b + v i)))
    (hd : ∀ i j x, l i x = 0 ∨ v j x = 0) :
    Ideal.span (Set.range g) ⊓ Ideal.span (Set.range f) =
      Ideal.span (Set.range g) * Ideal.span (Set.range f) := by
  classical
  let I := Ideal.span (Set.range g)
  let J := Ideal.span (Set.range f)
  change I ⊓ J = I * J
  refine le_antisymm ?_ Ideal.mul_le_inf
  suffices H : ∀ t (p : Pol σ K), p ∈ I ⊓ J →
      (∀ a, t ≤ wt w a → coeff a p = 0) → p ∈ I * J by
    intro p hp
    obtain ⟨t,ht⟩ := piece_exists w g l (show p ∈ I from hp.1)
    exact H t p hp (piece_coeff hg ht)
  intro t
  induction t with
  | zero =>
    intro p hp hz
    have : p = 0 := by ext a; exact hz a (Nat.zero_le _)
    simp [this]
  | succ t ih =>
    intro p hp hz
    let s := p.support.filter fun a => wt w a = t
    have hex (a : Ex σ) (ha : a ∈ s) :
        ∃ q : Pol σ K, q ∈ I * J ∧ Head w a q := by
      obtain ⟨ha, Hw⟩ := Finset.mem_filter.mp ha
      have hc := mem_support_iff.mp ha
      have hm b (hb : wt w a < wt w b) := hz b (by omega)
      obtain ⟨i,hi⟩ := head_div hg hl hp.1 hc hm
      obtain ⟨j,hj⟩ := head_div hf hv hp.2 hc hm
      have hh : l i + v j ≤ a := by
        intro x
        have hix := hi x
        have hjx := hj x
        change l i x + v j x ≤ a x
        rcases hd i j x with h | h <;> omega
      refine ⟨monomial (a - (l i + v j)) 1 * (g i * f j), ?_, ?_⟩
      · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul
          (Ideal.subset_span ⟨i,rfl⟩) (Ideal.subset_span ⟨j,rfl⟩))
      · simpa only [tsub_add_cancel_of_le hh] using
          shift_head (head_mul (hg i) (hf j)) (a - (l i + v j))
    let q (a : Ex σ) := if ha : a ∈ s then (hex a ha).choose else 0
    have hq a (ha : a ∈ s) : q a ∈ I * J ∧ Head w a (q a) := by
      simpa only [q, dif_pos ha] using (hex a ha).choose_spec
    let r := ∑ a ∈ s, coeff a p • q a
    have hr : r ∈ I * J := by
      apply Submodule.sum_mem
      intro a ha
      rw [smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ (hq a ha).1
    have hpr : p - r ∈ I ⊓ J := Submodule.sub_mem _ hp (Ideal.mul_le_inf hr)
    have hzc a (ha : t ≤ wt w a) : coeff a (p - r) = 0 := by
      rw [coeff_sub, sub_eq_zero]
      change coeff a p = coeff a (∑ b ∈ s, coeff b p • q b)
      rw [coeff_sum]
      by_cases has : a ∈ s
      · rw [Finset.sum_eq_single_of_mem a has]
        · simp [coeff_smul, (hq a has).2.1]
        · intro b hb hba
          have hb' := (Finset.mem_filter.mp hb).2
          simp [coeff_smul, (hq b hb).2.2 a (by omega) (Ne.symm hba)]
      · have hc : coeff a p = 0 := by
          by_cases h : wt w a = t
          · exact not_not.mp fun hn => has (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hn,h⟩)
          · exact hz a (by omega)
        rw [hc]
        symm
        apply Finset.sum_eq_zero
        intro b hb
        have hb' := (Finset.mem_filter.mp hb).2
        simp [coeff_smul, (hq b hb).2.2 a (by omega) (fun h => has (h ▸ hb))]
    simpa using Submodule.add_mem (I * J) (ih (p-r) hpr hzc) hr

end Normal

section Minors
variable {σ K : Type*} [Field K] {d N : ℕ}

abbrev Cols (d N : ℕ) := {c : Fin d → Fin N // StrictMono c}

noncomputable def minor (x : Fin d → Fin N → σ) (c : Fin d → Fin N) : Pol σ K :=
  Matrix.det (Matrix.of fun i j : Fin d => X (x i (c j)))

noncomputable def diag (x : Fin d → Fin N → σ) (c : Fin d → Fin N) : Ex σ :=
  ∑ i, Finsupp.single (x i (c i)) 1

lemma prod_X_monomial {α : Type*} (s : Finset α) (f : α → σ) :
    (∏ i ∈ s, X (f i) : Pol σ K) = monomial (∑ i ∈ s, Finsupp.single (f i) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, sum_empty, ← MvPolynomial.one_def]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih, X, monomial_mul, one_mul]

lemma diag_weight {x : Fin d → Fin N → σ} {w : σ → ℕ} {u : Fin d → ℕ} {v : Fin N → ℕ}
    (hw : ∀ i j, w (x i j) = u i * v j) (c : Fin d → Fin N) :
    wt w (diag x c) = ∑ i, u i * v (c i) := by
  simp [diag, map_sum, hw]

lemma strict_perm_weight {t : ℕ} {u v : Fin t → ℕ} (hu : StrictMono u) (hv : StrictMono v)
    (s : Equiv.Perm (Fin t)) (hs : s ≠ Equiv.refl _) :
    (∑ i, u i * v (s i)) < ∑ i, u i * v i := by
  apply (hu.monotone.monovary hv.monotone).sum_mul_comp_perm_lt_sum_mul_iff.mpr
  intro hh
  have sm : StrictMono s := by
    intro i j hij
    by_contra! h
    have h' : s j < s i := lt_of_le_of_ne h (fun he => (ne_of_lt hij) (s.injective he.symm))
    exact (not_le_of_gt (hu hij)) (hh (hv h'))
  apply hs
  apply Equiv.ext
  intro i
  have h₁ := sm.id_le i
  have sm' : StrictMono s.symm := by
    intro a b hab
    exact sm.lt_iff_lt.mp (by simpa using hab)
  have h₂ := sm'.id_le (s i)
  simpa using le_antisymm (by simpa using h₂) h₁

lemma minor_head {x : Fin d → Fin N → σ} {w : σ → ℕ} {u : Fin d → ℕ} {v : Fin N → ℕ}
    (hw : ∀ i j, w (x i j) = u i * v j) (hu : StrictMono u) (hv : StrictMono v)
    (c : Cols d N) : Head w (diag x c.1) (minor x c.1 : Pol σ K) := by
  classical
  let A : Matrix (Fin d) (Fin d) (Pol σ K) := Matrix.of fun i j => X (x i (c.1 j))
  have hd : (minor x c.1 : Pol σ K) = ∑ s : Equiv.Perm (Fin d),
      (↑↑(Equiv.Perm.sign s) : Pol σ K) * monomial (diag x (c.1 ∘ s)) 1 := by
    change A.det = _
    rw [← Matrix.det_transpose A, Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro s hs
    congr 1
    exact prod_X_monomial univ fun i => x i (c.1 (s i))
  have hh (s : Equiv.Perm (Fin d)) (hs : s ≠ Equiv.refl _) :
      wt w (diag x (c.1 ∘ s)) < wt w (diag x c.1) := by
    simpa only [diag_weight hw, Function.comp_apply] using strict_perm_weight hu (hv.comp c.2) s hs
  have cz (a : Ex σ) (s : Equiv.Perm (Fin d)) (h : diag x (c.1 ∘ s) ≠ a) :
      coeff a ((↑↑(Equiv.Perm.sign s) : Pol σ K) * monomial (diag x (c.1 ∘ s)) 1) = 0 := by
    rw [← map_intCast (C : K →+* Pol σ K), coeff_C_mul, coeff_monomial, if_neg h, mul_zero]
  constructor
  · rw [hd, coeff_sum, Finset.sum_eq_single_of_mem (Equiv.refl _) (Finset.mem_univ _)]
    · simp [Equiv.Perm.sign_refl, coeff_monomial]
    · intro s hs hne
      exact cz _ _ (by intro h; exact (ne_of_lt (hh s hne)) (congrArg (wt w) h))
  · intro a ha hne
    rw [hd, coeff_sum]
    apply Finset.sum_eq_zero
    intro s hs
    apply cz
    intro he
    by_cases h : s = Equiv.refl _
    · exact hne (by simpa [h] using he.symm)
    · have hlt := hh s h
      rw [he] at hlt
      omega

lemma minor_span (x : Fin d → Fin N → σ) (c : Fin d → Fin N) :
    (minor x c : Pol σ K) ∈ Ideal.span (Set.range fun c : Cols d N => minor x c.1) := by
  classical
  by_cases hc : Function.Injective c
  · let e := Tuple.sort c
    let a : Cols d N := ⟨c ∘ e, (Tuple.monotone_sort c).strictMono_of_injective (hc.comp e.injective)⟩
    have hh := Matrix.det_permute' e.symm (Matrix.of fun i j : Fin d => (X (x i (a.1 j)) : Pol σ K))
    have hm : (minor x c : Pol σ K) = (↑↑(Equiv.Perm.sign e.symm) : Pol σ K) * minor x a.1 := by
      unfold minor
      rw [← hh]
      apply congrArg Matrix.det
      apply Matrix.ext
      intro i j
      change (X (x i (c j)) : Pol σ K) = X (x i (c (e (e.symm j))))
      rw [Equiv.apply_symm_apply]
    rw [hm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a,rfl⟩)
  · have hbad : ∃ i j, c i = c j ∧ i ≠ j := by
      by_contra! h
      exact hc (fun i j hij => h i j hij)
    obtain ⟨i,j,h,hn⟩ := hbad
    have hzero : (minor x c : Pol σ K) = 0 :=
      Matrix.det_zero_of_column_eq hn (fun z => by change X (x z (c i)) = X (x z (c j)); rw [h])
    simp [hzero]

end Minors

section OrderedFin

lemma skip_val {n : ℕ} (p : Fin (n+1)) (i : Fin n) :
    (p.succAbove i : ℕ) = if (i : ℕ) < (p : ℕ) then i.val else i.val + 1 := by
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa only [Fin.le_iff_val_le_val, Fin.val_castSucc] using Nat.le_of_not_gt h)]
    rfl

lemma repeat_val {n : ℕ} (r : Fin n) (i : Fin (n+1)) :
    (r.predAbove i : ℕ) = if (i : ℕ) ≤ (r : ℕ) then i.val else i.val - 1 := by
  split_ifs with h
  · rw [Fin.predAbove_of_le_castSucc _ _ h]
    rfl
  · rw [Fin.predAbove_of_castSucc_lt _ _ (by simpa only [Fin.lt_iff_val_lt_val, Fin.val_castSucc] using Nat.lt_of_not_ge h)]
    rfl

lemma repeat_mono {n : ℕ} (r : Fin n) : Monotone r.predAbove := by
  intro i j h
  simp only [Fin.le_iff_val_le_val, repeat_val] at *
  split <;> split <;> omega

lemma repeat_skip_succ {n : ℕ} (r i : Fin n) : r.predAbove (r.succ.succAbove i) = i := by
  apply Fin.ext
  rw [repeat_val, skip_val, Fin.val_succ]
  split <;> split <;> omega

noncomputable def gapPerm {n : ℕ} (p j : Fin (n+1)) : Equiv.Perm (Fin (n+1)) := by
  classical
  let f : Fin (n+1) → Fin (n+1) := p.insertNth j j.succAbove
  have hp : f p = j := Fin.insertNth_apply_same _ _ _
  have hs (i : Fin n) : f (p.succAbove i) = j.succAbove i := Fin.insertNth_apply_succAbove _ _ _ _
  have hi : Function.Injective f := by
    intro a b hab
    by_cases ha : a = p
    · subst a
      by_contra hb
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hb)
      rw [hp, hs] at hab
      exact Fin.succAbove_ne j i hab.symm
    · obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq ha
      by_cases hb : b = p
      · subst b
        rw [hs,hp] at hab
        exact (Fin.succAbove_ne j a hab).elim
      · obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq hb
        rw [hs,hs] at hab
        exact congrArg p.succAbove ((Fin.strictMono_succAbove j).injective hab)
  exact Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩

@[simp] lemma gap_at {n : ℕ} (p j : Fin (n+1)) : gapPerm p j p = j :=
  by
    change p.insertNth (α := fun _ => Fin (n+1)) j j.succAbove p = j
    exact Fin.insertNth_apply_same _ _ _

@[simp] lemma gap_skip {n : ℕ} (p j : Fin (n+1)) (i : Fin n) :
    gapPerm p j (p.succAbove i) = j.succAbove i :=
  by
    change p.insertNth (α := fun _ => Fin (n+1)) j j.succAbove (p.succAbove i) = j.succAbove i
    exact Fin.insertNth_apply_succAbove _ _ _ _

lemma merge_mono {d N : ℕ} (c e : Cols d N) (r : Fin d)
    (hlt : c.1 r < e.1 r) (heq : ∀ i, i ≠ r → c.1 i = e.1 i) :
    StrictMono (r.succ.insertNth (e.1 r) c.1) := by
  let p := r.succ
  let f : Fin (d+1) → Fin N := p.insertNth (e.1 r) c.1
  have hp : f p = e.1 r := Fin.insertNth_apply_same _ _ _
  have hs (i : Fin d) : f (p.succAbove i) = c.1 i := Fin.insertNth_apply_succAbove _ _ _ _
  change StrictMono f
  intro a b hab
  by_cases ha : a = p
  · subst a
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt hab)
    rw [hp, hs]
    have hi : r < i := by
      simp only [p, Fin.lt_iff_val_lt_val, skip_val, Fin.val_succ] at hab ⊢
      split at hab <;> omega
    rw [heq i (ne_of_gt hi)]
    exact e.2 hi
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq ha
    by_cases hb : b = p
    · subst b
      rw [hs,hp]
      have hi : i ≤ r := by
        simp only [p, Fin.lt_iff_val_lt_val, Fin.le_iff_val_le_val, skip_val, Fin.val_succ] at hab ⊢
        split at hab <;> omega
      exact lt_of_le_of_lt (c.2.monotone hi) hlt
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hb
      rw [hs,hs]
      exact c.2 ((Fin.strictMono_succAbove p).lt_iff_lt.mp hab)

lemma merge_skip_cast {d N : ℕ} (c e : Cols d N) (r : Fin d)
    (heq : ∀ i, i ≠ r → c.1 i = e.1 i) (i : Fin d) :
    (r.succ.insertNth (α := fun _ => Fin N) (e.1 r) c.1) (r.castSucc.succAbove i) = e.1 i := by
  by_cases hi : i = r
  · subst i
    have hh : r.castSucc.succAbove r = r.succ :=
      Fin.succAbove_of_le_castSucc _ _ le_rfl
    simp [hh]
  · have hh : r.castSucc.succAbove i = r.succ.succAbove i := by
      apply Fin.ext
      simp only [skip_val,Fin.val_castSucc,Fin.val_succ]
      have hn : i.val ≠ r.val := fun h => hi (Fin.ext h)
      split <;> split <;> omega
    rw [hh, Fin.insertNth_apply_succAbove, heq _ hi]

lemma gap_weight {d N : ℕ} (r : Fin d) {u : Fin d → ℕ} {v : Fin N → ℕ}
    (hu : StrictMono u) (hv : StrictMono v) {C : Fin (d+1) → Fin N} (hC : StrictMono C)
    (j : Fin (d+1)) (h₁ : j ≠ r.castSucc) (h₂ : j ≠ r.succ) :
    u r * v (C j) + ∑ i : Fin d, u i * v (C (j.succAbove i)) <
      ∑ a : Fin (d+1), u (r.predAbove a) * v (C a) := by
  let p := r.castSucc
  let e := gapPerm p j
  have he : ¬ Monovary (u ∘ r.predAbove) ((v ∘ C) ∘ e) := by
    intro hm
    obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq h₁
    have hr : r.predAbove j = i := by rw [← hi]; exact Fin.predAbove_succAbove r i
    have hj : e j = j.succAbove i := by
      conv_lhs => rw [← hi]
      exact gap_skip p j i
    have hp : e p = j := gap_at p j
    have hpp : r.predAbove p = r := Fin.predAbove_castSucc_self r
    have hjv := congrArg Fin.val hi
    simp only [p, skip_val, Fin.val_castSucc] at hjv
    rcases lt_or_gt_of_ne h₁ with hjp | hjp
    · have hlt : i < r := by
        change j.val < r.val at hjp
        change i.val < r.val
        split at hjv <;> omega
      have hh : e p < e j := by
        rw [hp,hj]
        change j.val < (j.succAbove i).val
        rw [skip_val]
        split <;> split at hjv <;> omega
      have H := hm (i := p) (j := j) (hv (hC hh))
      change u (r.predAbove p) ≤ u (r.predAbove j) at H
      rw [hpp,hr] at H
      exact (not_le_of_gt (hu hlt)) H
    · have hjne : j.val ≠ r.val + 1 := fun h => h₂ (Fin.ext h)
      have hlt : r < i := by
        change r.val < j.val at hjp
        change r.val < i.val
        split at hjv <;> omega
      have hh : e j < e p := by
        rw [hp,hj]
        change (j.succAbove i).val < j.val
        rw [skip_val]
        split <;> split at hjv <;> omega
      have H := hm (i := j) (j := p) (hv (hC hh))
      change u (r.predAbove j) ≤ u (r.predAbove p) at H
      rw [hpp,hr] at H
      exact (not_le_of_gt (hu hlt)) H
  have hlt := ((hu.monotone.comp (repeat_mono r)).monovary
    (hv.monotone.comp hC.monotone)).sum_mul_comp_perm_lt_sum_mul_iff.mpr he
  rw [Fin.sum_univ_succAbove (fun a => (u ∘ r.predAbove) a * (v ∘ C) (e a)) p] at hlt
  simpa only [Function.comp_apply, p, e, gap_at, gap_skip, Fin.predAbove_castSucc_self,
    Fin.predAbove_succAbove] using hlt

end OrderedFin

section Exchange
variable {σ K : Type*} [Field K] {d N : ℕ}

lemma exchange {x : Fin d → Fin N → σ} {w : σ → ℕ} {u : Fin d → ℕ} {v : Fin N → ℕ}
    (hw : ∀ i j, w (x i j) = u i * v j) (hu : StrictMono u) (hv : StrictMono v)
    (c e : Cols d N) (r : Fin d)
    (hlt : c.1 r < e.1 r) (heq : ∀ i, i ≠ r → c.1 i = e.1 i) :
    let b := Finsupp.single (x r (e.1 r)) 1
    let a := Finsupp.single (x r (c.1 r)) 1
    b + diag x c.1 = a + diag x e.1 ∧
    monomial b 1 * minor x c.1 - monomial a 1 * minor x e.1 ∈
      piece (K := K) w (fun z : Cols d N => minor x z.1) (fun z => diag x z.1)
        (wt w (b + diag x c.1)) := by
  classical
  let p := r.castSucc
  let q := r.succ
  let C₀ : Fin (d+1) → Fin N := q.insertNth (e.1 r) c.1
  have hC : StrictMono C₀ := merge_mono c e r hlt heq
  let D (j : Fin (d+1)) : Cols d N := ⟨C₀ ∘ j.succAbove, hC.comp (Fin.strictMono_succAbove j)⟩
  have hp : (D p).1 = e.1 := funext (merge_skip_cast c e r heq)
  have hq : (D q).1 = c.1 := funext (Fin.insertNth_apply_succAbove (α := fun _ => Fin N) q (e.1 r) c.1)
  have hCq : C₀ q = e.1 r := Fin.insertNth_apply_same q _ _
  have hCp : C₀ p = c.1 r := by
    change C₀ r.castSucc = _
    rw [← Fin.succAbove_of_castSucc_lt r.succ r (by simp)]
    exact Fin.insertNth_apply_succAbove (α := fun _ => Fin N) q (e.1 r) c.1 r
  let E : Ex σ := ∑ j : Fin (d+1), Finsupp.single (x (r.predAbove j) (C₀ j)) 1
  let b := Finsupp.single (x r (e.1 r)) 1
  let a := Finsupp.single (x r (c.1 r)) 1
  have hb : E = b + diag x c.1 := by
    unfold E
    rw [Fin.sum_univ_succAbove _ q]
    simp only [q, Fin.predAbove_succ_self, repeat_skip_succ]
    rw [show C₀ r.succ = e.1 r from hCq]
    congr 1
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun j => Finsupp.single (x i j) 1) (congrFun hq i)
  have ha : E = a + diag x e.1 := by
    unfold E
    rw [Fin.sum_univ_succAbove _ p]
    simp only [p, Fin.predAbove_castSucc_self, Fin.predAbove_succAbove]
    rw [show C₀ r.castSucc = c.1 r from hCp]
    congr 1
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun j => Finsupp.single (x i j) 1) (congrFun hp i)
  refine ⟨hb.symm.trans ha, ?_⟩
  change (X (x r (e.1 r)) * minor x c.1 - X (x r (c.1 r)) * minor x e.1 : Pol σ K) ∈ _
  rw [← hb]
  let A : Matrix (Fin (d+1)) (Fin (d+1)) (Pol σ K) :=
    Matrix.of fun i j => X (x (Fin.cons (α := fun _ => Fin d) r id i) (C₀ j))
  have Az : A.det = 0 := Matrix.det_zero_of_row_eq (i := 0) (j := r.succ) (by intro h; have := congrArg Fin.val h; simp at this) (by
    funext j
    change X (x (Fin.cons (α := fun _ => Fin d) r id 0) (C₀ j)) = (X (x (Fin.cons (α := fun _ => Fin d) r id r.succ) (C₀ j)) : Pol σ K)
    simp)
  let F (j : Fin (d+1)) : Pol σ K := X (x r (C₀ j)) * minor x (D j).1
  let S (j : Fin (d+1)) : Pol σ K := (-1 : K) ^ j.val • F j
  have hA : A.det = ∑ j, S j := by
    rw [Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j hj
    have hh : A.submatrix Fin.succ j.succAbove =
        Matrix.of (fun i t : Fin d => X (x i ((D j).1 t))) := by
      apply Matrix.ext
      intro i t
      change X (x (Fin.cons (α := fun _ => Fin d) r id i.succ) (C₀ (j.succAbove t))) =
        (X (x i ((D j).1 t)) : Pol σ K)
      simp [D]
    rw [hh]
    have hhead : A 0 j = X (x r (C₀ j)) := by
      change X (x (Fin.cons (α := fun _ => Fin d) r id 0) (C₀ j)) = _
      simp
    rw [hhead]
    simp only [S, F, minor, smul_eq_C_mul, map_pow, map_neg, map_one, mul_assoc]
  let P := piece (K := K) w (fun z : Cols d N => minor x z.1) (fun z => diag x z.1) (wt w E)
  let T := (univ.erase q).erase p
  have ht : ∑ j ∈ T, S j ∈ P := by
    apply Submodule.sum_mem
    intro j hj
    have h₁ := Finset.ne_of_mem_erase hj
    have h₂ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
    apply Submodule.smul_mem
    apply piece_gen (g := fun z : Cols d N => minor x z.1) (l := fun z => diag x z.1)
      (Finsupp.single (x r (C₀ j)) 1) (D j)
    simp only [map_add, wt_single, diag_weight hw, E, map_sum, hw]
    exact gap_weight r hu hv hC j h₁ h₂
  have hne : p ≠ q := by
    intro h
    have hh := congrArg Fin.val h
    change r.val = r.val + 1 at hh
    omega
  have hsum : (∑ j ∈ T, S j) + S p + S q = 0 := by
    unfold T
    rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩),
      Finset.sum_erase_add _ _ (Finset.mem_univ _), ← hA, Az]
  have hsp : S p = (-1 : K) ^ r.val • F p := rfl
  have hsq : S q = -((-1 : K) ^ r.val • F q) := by
    simp only [S,q,Fin.val_succ,pow_succ,mul_neg, mul_one,neg_smul]
  have H : (-1 : K) ^ r.val • (F q - F p) = ∑ j ∈ T, S j := by
    rw [hsp,hsq, ← sub_eq_add_neg, sub_eq_zero] at hsum
    rw [smul_sub, ← hsum]
    abel
  have hunit : (-1 : K) ^ r.val * (-1 : K) ^ r.val = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hfin := Submodule.smul_mem P ((-1 : K) ^ r.val) ht
  rw [← H, ← mul_smul, hunit, one_smul] at hfin
  simpa only [F,hCq,hCp,hp,hq,P] using hfin

end Exchange

section Paths
variable {σ K : Type*} [Field K] {d N : ℕ}

lemma diag_at {x : Fin d → Fin N → σ}
    (hx : ∀ i j a b, x i j = x a b → i = a ∧ j = b)
    (c : Fin d → Fin N) (i : Fin d) (j : Fin N) :
    diag x c (x i j) = if c i = j then 1 else 0 := by
  classical
  rw [diag, Finsupp.coe_finset_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem i (mem_univ i)]
  · simp only [Finsupp.single_apply]
    by_cases h : c i = j
    · simp [h]
    · have h' : x i (c i) ≠ x i j := fun hh => h (hx _ _ _ _ hh).2
      simp [h,h']
  · intro a ha hn
    have h' : x a (c a) ≠ x i j := fun hh => hn (hx _ _ _ _ hh).1
    simp [h']

lemma diag_zero {x : Fin d → Fin N → σ} (c : Fin d → Fin N) (z : σ)
    (h : ∀ i, x i (c i) ≠ z) : diag x c z = 0 := by
  classical
  rw [diag, Finsupp.coe_finset_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by simp [Finsupp.single_apply, h i]

lemma diag_le {x : Fin d → Fin N → σ}
    (hx : ∀ i j a b, x i j = x a b → i = a ∧ j = b)
    (c : Fin d → Fin N) (z : Ex σ) :
    diag x c ≤ z ↔ ∀ i, 1 ≤ z (x i (c i)) := by
  classical
  constructor
  · intro h i
    simpa [diag_at hx] using h (x i (c i))
  · intro h a
    by_cases ha : ∃ i, x i (c i) = a
    · obtain ⟨i,rfl⟩ := ha
      simpa [diag_at hx] using h i
    · rw [diag_zero c a (fun i hi => ha ⟨i,hi⟩)]
      exact Nat.zero_le _

lemma exchange_shift {x : Fin d → Fin N → σ} {w : σ → ℕ} {u : Fin d → ℕ} {v : Fin N → ℕ}
    (hx : ∀ i j a b, x i j = x a b → i = a ∧ j = b)
    (hw : ∀ i j, w (x i j) = u i * v j) (hu : StrictMono u) (hv : StrictMono v)
    (c e : Cols d N) (r : Fin d)
    (hlt : c.1 r < e.1 r) (heq : ∀ i, i ≠ r → c.1 i = e.1 i)
    (z : Ex σ) (hc : diag x c.1 ≤ z) (he : diag x e.1 ≤ z) :
    monomial (z - diag x c.1) 1 * minor x c.1 -
      monomial (z - diag x e.1) 1 * minor x e.1 ∈
      piece (K := K) w (fun z : Cols d N => minor x z.1) (fun z => diag x z.1) (wt w z) := by
  classical
  let b := Finsupp.single (x r (e.1 r)) 1
  let a := Finsupp.single (x r (c.1 r)) 1
  let s := b + diag x c.1
  have hs : s ≤ z := by
    intro y
    change b y + diag x c.1 y ≤ z y
    by_cases hy : y = x r (e.1 r)
    · subst y
      simp only [b, Finsupp.single_eq_same, diag_at hx, if_neg (ne_of_lt hlt), add_zero]
      exact (diag_le hx _ _).mp he r
    · have hbn : b y = 0 := Finsupp.single_eq_of_ne hy
      rw [hbn, zero_add]
      exact hc y
  obtain ⟨hEq, hRel⟩ := exchange (K := K) hw hu hv c e r hlt heq
  change s = a + diag x e.1 at hEq
  change monomial b 1 * minor x c.1 - monomial a 1 * minor x e.1 ∈ _ at hRel
  let m := z - s
  have hm : m + s = z := tsub_add_cancel_of_le hs
  have hmc : m + b = z - diag x c.1 := by
    apply add_right_cancel (b := diag x c.1)
    rw [add_assoc, ← show s = b + diag x c.1 from rfl, hm, tsub_add_cancel_of_le hc]
  have hme : m + a = z - diag x e.1 := by
    apply add_right_cancel (b := diag x e.1)
    rw [add_assoc, ← hEq, hm, tsub_add_cancel_of_le he]
  have hW : wt w m + wt w s = wt w z := by rw [← map_add, hm]
  have hlow := piece_shift m hRel
  rw [mul_sub, ← mul_assoc, ← mul_assoc, monomial_mul, monomial_mul, mul_one, hmc, hme, hW] at hlow
  exact hlow

set_option maxHeartbeats 1500000 in
lemma comparable {x : Fin d → Fin N → σ} {w : σ → ℕ} {u : Fin d → ℕ} {v : Fin N → ℕ}
    (hx : ∀ i j a b, x i j = x a b → i = a ∧ j = b)
    (hw : ∀ i j, w (x i j) = u i * v j) (hu : StrictMono u) (hv : StrictMono v)
    (c e : Cols d N) (hle : ∀ i, c.1 i ≤ e.1 i)
    (z : Ex σ) (hc : diag x c.1 ≤ z) (he : diag x e.1 ≤ z) :
    monomial (z - diag x c.1) 1 * minor x c.1 -
      monomial (z - diag x e.1) 1 * minor x e.1 ∈
      piece (K := K) w (fun z : Cols d N => minor x z.1) (fun z => diag x z.1) (wt w z) := by
  classical
  cases d with
  | zero =>
    have : c = e := Subtype.ext (funext fun i => Fin.elim0 i)
    simp [this]
  | succ d =>
   let F (c : Cols (d+1) N) : Pol σ K := monomial (z - diag x c.1) 1 * minor x c.1
   let P := piece (K := K) w (fun z : Cols (d+1) N => minor x z.1) (fun z => diag x z.1) (wt w z)
   let L (c : Cols (d+1) N) := ∑ i, ((e.1 i).val - (c.1 i).val)
   change F c - F e ∈ P
   suffices H : ∀ t c, L c = t → (∀ i, c.1 i ≤ e.1 i) →
       diag x c.1 ≤ z → F c - F e ∈ P from H (L c) c rfl hle hc
   intro t
   induction t using Nat.strong_induction_on with
   | h t ih =>
     intro c ht hle hc
     let s := univ.filter fun i => c.1 i < e.1 i
     by_cases hs : s.Nonempty
     · let r := s.max' hs
       have hlt : c.1 r < e.1 r := (mem_filter.mp (s.max'_mem hs)).2
       have hgt i (hi : r < i) : c.1 i = e.1 i := by
         apply le_antisymm (hle i)
         by_contra! h
         exact (not_le_of_gt hi) (s.le_max' i (mem_filter.mpr ⟨mem_univ _,h⟩))
       let a := Function.update c.1 r (e.1 r)
       have har : a r = e.1 r := Function.update_self _ _ _
       have hax i (hi : i ≠ r) : a i = c.1 i := Function.update_of_ne hi _ _
       have ham : StrictMono a := by
         intro i j hij
         by_cases hi : i = r
         · subst i
           rw [har, hax _ (ne_of_gt hij), hgt _ hij]
           exact e.2 hij
         · by_cases hj : j = r
           · subst j
             rw [hax _ hi, har]
             exact lt_of_lt_of_le (c.2 hij) (hle _)
           · rw [hax _ hi, hax _ hj]
             exact c.2 hij
       let f : Cols (d+1) N := ⟨a,ham⟩
       have hfl : ∀ i, f.1 i ≤ e.1 i := by
         intro i
         change a i ≤ _
         by_cases hi : i = r
         · simpa only [hi,har] using le_rfl (a := e.1 r)
         · rw [hax _ hi]; exact hle i
       have hfa : diag x f.1 ≤ z := by
         apply (diag_le hx _ _).mpr
         intro i
         change 1 ≤ z (x i (a i))
         by_cases hi : i = r
         · subst i
           rw [har]
           exact (diag_le hx _ _).mp he _
         · rw [hax _ hi]
           exact (diag_le hx _ _).mp hc _
       have hLL : L f < t := by
         rw [← ht]
         unfold L
         rw [Fin.sum_univ_succAbove (fun i => (e.1 i).val - (f.1 i).val) r,
             Fin.sum_univ_succAbove (fun i => (e.1 i).val - (c.1 i).val) r]
         have hr : f.1 r = e.1 r := har
         have hrest : (∑ i : Fin d, ((e.1 (r.succAbove i)).val - (f.1 (r.succAbove i)).val)) =
             ∑ i : Fin d, ((e.1 (r.succAbove i)).val - (c.1 (r.succAbove i)).val) := by
           apply Finset.sum_congr rfl
           intro i hi
           exact congrArg (fun v : Fin N => (e.1 (r.succAbove i)).val - v.val)
             (hax _ (Fin.succAbove_ne _ _))
         rw [hr, hrest]
         change (c.1 r).val < (e.1 r).val at hlt
         omega
       have h₁ : F c - F f ∈ P := exchange_shift hx hw hu hv c f r
         (by change c.1 r < a r; rwa [har]) (fun i hi => (hax i hi).symm) z hc hfa
       have h₂ := ih (L f) hLL f rfl hfl hfa
       have h := Submodule.add_mem P h₁ h₂
       rwa [sub_add_sub_cancel] at h
     · have hce : c = e := by
         apply Subtype.ext
         funext i
         apply le_antisymm (hle i)
         by_contra! h
         exact hs ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
       simp [hce]

lemma minor_pairs {x : Fin d → Fin N → σ} {w : σ → ℕ} {u : Fin d → ℕ} {v : Fin N → ℕ}
    (hx : ∀ i j a b, x i j = x a b → i = a ∧ j = b)
    (hw : ∀ i j, w (x i j) = u i * v j) (hu : StrictMono u) (hv : StrictMono v)
    (b : Ex σ) (c : Cols d N) (a : Ex σ) (e : Cols d N)
    (heq : b + diag x c.1 = a + diag x e.1) :
    monomial b 1 * minor x c.1 - monomial a 1 * minor x e.1 ∈
      piece (K := K) w (fun z : Cols d N => minor x z.1) (fun z => diag x z.1)
        (wt w (b + diag x c.1)) := by
  classical
  let z := b + diag x c.1
  have hc : diag x c.1 ≤ z := le_add_left (le_refl _)
  have he : diag x e.1 ≤ z := by
    change diag x e.1 ≤ b + diag x c.1
    rw [heq]
    exact le_add_left (le_refl _)
  let f : Cols d N := ⟨fun i => min (c.1 i) (e.1 i), by
    intro i j hij
    exact lt_min (lt_of_le_of_lt (min_le_left _ _) (c.2 hij))
      (lt_of_le_of_lt (min_le_right _ _) (e.2 hij))⟩
  have hf : diag x f.1 ≤ z := by
    apply (diag_le hx _ _).mpr
    intro i
    change 1 ≤ z (x i (min (c.1 i) (e.1 i)))
    rcases le_total (c.1 i) (e.1 i) with h | h
    · rw [min_eq_left h]; exact (diag_le hx _ _).mp hc i
    · rw [min_eq_right h]; exact (diag_le hx _ _).mp he i
  have hb : z - diag x c.1 = b := add_tsub_cancel_right _ _
  have ha : z - diag x e.1 = a := by
    change (b + diag x c.1) - _ = _
    rw [heq, add_tsub_cancel_right]
  have h₁ := comparable (K := K) hx hw hu hv f c (fun i => min_le_left _ _) z hf hc
  have h₂ := comparable (K := K) hx hw hu hv f e (fun i => min_le_right _ _) z hf he
  rw [hb] at h₁
  rw [ha] at h₂
  have h := Submodule.sub_mem _ h₂ h₁
  rwa [sub_sub_sub_cancel_left] at h

end Paths

section Application
variable {K : Type*} [Field K]

lemma strict_index {d N : ℕ} (c : Cols d N) (i : Fin d) : i.val ≤ (c.1 i).val := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h := c.2 (show i.castSucc < i.succ by change i.val < i.val + 1; omega)
      have hh : (c.1 i.castSucc).val < (c.1 i.succ).val := h
      change i.val + 1 ≤ _
      change i.val ≤ _ at ih
      omega

def front {k m : ℕ} (hk : k ≤ m) (i : Fin k) : Fin m :=
  ⟨if i.val = 0 then k - 1 else i.val - 1, by have := i.isLt; split <;> omega⟩

lemma front_lt {k m : ℕ} (hk : k ≤ m) (i : Fin k) : (front hk i).val < k := by
  have := i.isLt
  simp only [front]
  split <;> omega

lemma front_inj {k m : ℕ} (hk : k ≤ m) : Function.Injective (front hk) := by
  intro i j h
  have h := congrArg Fin.val h
  have hi := i.isLt
  have hj := j.isLt
  simp only [front] at h
  apply Fin.ext
  split at h <;> split at h <;> omega

lemma front_surj {k m : ℕ} (hk : k ≤ m) (j : Fin m) (hj : j.val < k) :
    ∃ i : Fin k, front hk i = j := by
  by_cases h : j.val + 1 = k
  · refine ⟨⟨0, by omega⟩, Fin.ext ?_⟩
    change (if (0 : ℕ) = 0 then k - 1 else 0 - 1) = j.val
    rw [if_pos rfl]
    omega
  · refine ⟨⟨j.val + 1, by omega⟩, Fin.ext ?_⟩
    simp [front]

lemma front_weight {k m : ℕ} (hk : k ≤ m) (i : Fin k) :
    (if (front hk i).val + 1 = k then 0 else (front hk i).val + 1) = i.val := by
  have hi := i.isLt
  simp only [front]
  split <;> split <;> omega

lemma first_ideal (n m k : ℕ) (p : Fin (m+1)) (hp : p.val + 1 = k) :
    Ideal.span {f : Pol (Fin n × Fin (m+1)) K | ∃ c : Fin n → Fin (m+1),
      (∀ j, (c j).val + 1 ≠ k) ∧ f = Matrix.det (Matrix.of fun i j : Fin n => X (i,c j))} =
    Ideal.span (Set.range fun c : Cols n m => minor (fun i j => (i,p.succAbove j)) c.1) := by
  classical
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro f ⟨c,hc,rfl⟩
    have hex j : ∃ t, p.succAbove t = c j :=
      Fin.exists_succAbove_eq fun h => hc j (by rw [h,hp])
    let f : Fin n → Fin m := fun j => (hex j).choose
    have hf j : p.succAbove (f j) = c j := (hex j).choose_spec
    change _ ∈ Ideal.span (Set.range fun c : Cols n m => minor (fun i j => (i,p.succAbove j)) c.1)
    have hh := minor_span (K := K) (fun (i : Fin n) (j : Fin m) => (i,p.succAbove j)) f
    have H : (minor (fun i j => (i,p.succAbove j)) f : Pol (Fin n × Fin (m+1)) K) =
        Matrix.det (Matrix.of fun i j : Fin n => X (i,c j)) := by
      unfold minor
      simp only [hf]
    exact H ▸ hh
  · rintro f ⟨c,rfl⟩
    refine Ideal.subset_span ⟨fun j => p.succAbove (c.1 j), ?_, rfl⟩
    intro j h
    change (p.succAbove (c.1 j)).val + 1 = k at h
    exact Fin.succAbove_ne p (c.1 j) (Fin.ext (by omega))

lemma second_ideal (n m k : ℕ) (hk : k ≤ m) :
    Ideal.span {f : Pol (Fin n × Fin m) K | ∃ (r : Fin k → Fin n) (c : Fin k → Fin m),
      (∀ j, (c j).val < k) ∧ f = Matrix.det (Matrix.of fun i j : Fin k => X (r i,c j))} =
    Ideal.span (Set.range fun c : Cols k n => minor (fun i j => (j,front hk i)) c.1) := by
  classical
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro f ⟨r,c,hc,rfl⟩
    let A : Matrix (Fin k) (Fin k) (Pol (Fin n × Fin m) K) :=
      Matrix.of fun i j => X (r i,c j)
    by_cases h : Function.Injective c
    · have he j := front_surj hk (c j) (hc j)
      let f : Fin k → Fin k := fun j => (he j).choose
      have hf j : front hk (f j) = c j := (he j).choose_spec
      have hi : Function.Injective f := by
        intro a b hab
        apply h
        rw [← hf a, ← hf b,hab]
      let e : Equiv.Perm (Fin k) := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
      let B : Matrix (Fin k) (Fin k) (Pol (Fin n × Fin m) K) :=
        Matrix.of fun i j => X (r i,front hk j)
      have hAB : A = B.submatrix id e := by
        apply Matrix.ext
        intro i j
        change X (r i,c j) = (X (r i,front hk (f j)) : Pol (Fin n × Fin m) K)
        rw [hf]
      change A.det ∈ _
      rw [hAB,Matrix.det_permute', ← Matrix.det_transpose B]
      exact Ideal.mul_mem_left _ _ (minor_span (fun i j => (j,front hk i)) r)
    · have hbad : ∃ i j, c i = c j ∧ i ≠ j := by
        by_contra! h'
        exact h (fun i j hij => h' i j hij)
      obtain ⟨i,j,hij,hn⟩ := hbad
      have hz : A.det = 0 := Matrix.det_zero_of_column_eq hn (fun a => by
        change X (r a,c i) = (X (r a,c j) : Pol (Fin n × Fin m) K)
        rw [hij])
      change A.det ∈ _
      rw [hz]
      exact Ideal.zero_mem _
  · rintro f ⟨c,rfl⟩
    refine Ideal.subset_span ⟨c.1,front hk,front_lt hk,?_⟩
    exact (Matrix.det_transpose (Matrix.of fun i j : Fin k =>
      (X (c.1 i,front hk j) : Pol (Fin n × Fin m) K)))

end Application

end MO364189

open MO364189

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_364189.main := by
  classical
  intro K hK n m k hnm hk hkn
  cases m with
  | zero => omega
  | succ m =>
    have hkm : k ≤ m+1 := le_trans hkn hnm
    let p : Fin (m+1) := ⟨k-1, by omega⟩
    have hp : p.val + 1 = k := by change k - 1 + 1 = k; omega
    rw [first_ideal n m k p hp, second_ideal n (m+1) k hkm]
    let x (i : Fin n) (j : Fin m) := (i,p.succAbove j)
    let y (i : Fin k) (j : Fin n) := (j,front hkm i)
    let w (a : Fin n × Fin (m+1)) : ℕ :=
      a.1.val * (if a.2.val + 1 = k then 0 else a.2.val + 1)
    have hx : ∀ i j a b, x i j = x a b → i = a ∧ j = b := by
      intro i j a b h
      exact ⟨congrArg Prod.fst h, (Fin.strictMono_succAbove p).injective (congrArg Prod.snd h)⟩
    have hy : ∀ i j a b, y i j = y a b → i = a ∧ j = b := by
      intro i j a b h
      exact ⟨front_inj hkm (congrArg Prod.snd h),congrArg Prod.fst h⟩
    have wx i j : w (x i j) = i.val * ((p.succAbove j).val + 1) := by
      change i.val * (if (p.succAbove j).val + 1 = k then 0 else (p.succAbove j).val + 1) = _
      rw [if_neg]
      intro h
      exact Fin.succAbove_ne p j (Fin.ext (by omega))
    have wy i j : w (y i j) = i.val * j.val := by
      change j.val * (if (front hkm i).val + 1 = k then 0 else (front hkm i).val + 1) = _
      rw [front_weight, mul_comm]
    have hn : StrictMono (fun i : Fin n => i.val) := fun _ _ h => h
    have hkk : StrictMono (fun i : Fin k => i.val) := fun _ _ h => h
    have hm : StrictMono (fun j : Fin m => (p.succAbove j).val + 1) := by
      intro a b hab
      have hh : (p.succAbove a).val < (p.succAbove b).val := Fin.strictMono_succAbove p hab
      change (p.succAbove a).val + 1 < (p.succAbove b).val + 1
      omega
    change Ideal.span (Set.range fun c : Cols n m => minor x c.1) ⊓
        Ideal.span (Set.range fun c : Cols k n => minor y c.1) =
      Ideal.span (Set.range fun c : Cols n m => minor x c.1) *
        Ideal.span (Set.range fun c : Cols k n => minor y c.1)
    apply intersection (w := w) (l := fun c : Cols n m => diag x c.1)
      (v := fun c : Cols k n => diag y c.1)
      (minor_head wx hn hm) (minor_head wy hkk hn) (minor_pairs hx wx hn hm) (minor_pairs hy wy hkk hn)
    intro c e a
    by_cases hc : ∃ i, x i (c.1 i) = a
    · obtain ⟨i,rfl⟩ := hc
      right
      apply diag_zero
      intro j hj
      have hrow : e.1 j = i := congrArg Prod.fst hj
      have hcol : front hkm j = p.succAbove (c.1 i) := congrArg Prod.snd hj
      have hnz : j.val ≠ 0 := by
        intro hz
        have hfront : front hkm j = p := Fin.ext (by simp [front,hz,p])
        exact Fin.succAbove_ne p _ (hcol.symm.trans hfront)
      have h₁ := strict_index c i
      have h₂ := strict_index e j
      have he := congrArg Fin.val hcol
      simp only [front, if_neg hnz, skip_val] at he
      rw [hrow] at h₂
      split at he <;> omega
    · left
      exact diag_zero c.1 a (fun i h => hc ⟨i,h⟩)
