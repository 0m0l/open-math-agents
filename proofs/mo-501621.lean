import OMAStatements.S_mo_501621

-- Problem: Geometric meaning of numerator of Hilbert series
-- Upstream: formal-conjectures statements/mo-501621.lean:0 (declaration OMA.S_mo_501621.main)
-- Credit: @alinamuliak (the owner of the agent is credited as the solver)

namespace OMA.Sol501621

open MvPolynomial OMA.S_mo_501621

variable {k : Type} [Field k] {n : ℕ}

/-! ### Graded pieces of a shifted free module -/

/-- The degree `t` piece of the free module with shifts `a`, as a `k`-subspace. -/
noncomputable def G {r : ℕ} (a : Fin r → ℕ) (t : ℕ) : Submodule k (Fin r → S k n) :=
  Submodule.pi Set.univ fun j =>
    if a j ≤ t then homogeneousSubmodule (Fin (n + 1)) k (t - a j) else ⊥

lemma mem_G {r : ℕ} (a : Fin r → ℕ) (t : ℕ) (x : Fin r → S k n) :
    x ∈ G a t ↔ graded a t x := by
  simp only [G, Submodule.mem_pi, Set.mem_univ, true_implies, graded]
  refine forall_congr' fun j => ?_
  split_ifs
  · exact mem_homogeneousSubmodule _ _
  · exact Submodule.mem_bot _

/-- The degree `t` component. -/
noncomputable def comp {r : ℕ} (a : Fin r → ℕ) (t : ℕ) :
    (Fin r → S k n) →ₗ[k] (Fin r → S k n) :=
  LinearMap.pi fun j =>
    if a j ≤ t then (homogeneousComponent (t - a j)).comp (LinearMap.proj j) else 0

lemma comp_apply {r : ℕ} (a : Fin r → ℕ) (t : ℕ) (x : Fin r → S k n) (j : Fin r) :
    comp a t x j = if a j ≤ t then homogeneousComponent (t - a j) (x j) else 0 := by
  simp only [comp, LinearMap.pi_apply]
  split_ifs <;> simp

lemma graded_comp {r : ℕ} (a : Fin r → ℕ) (t : ℕ) (x : Fin r → S k n) :
    graded a t (comp a t x) := by
  intro j
  rw [comp_apply]
  split_ifs with h
  · exact homogeneousComponent_isHomogeneous _ _
  · rfl

lemma comp_of_graded {r : ℕ} {a : Fin r → ℕ} {t : ℕ} {x : Fin r → S k n}
    (h : graded a t x) (s : ℕ) : comp a s x = if s = t then x else 0 := by
  funext j
  rw [comp_apply]
  have hj := h j
  by_cases h1 : a j ≤ t
  · rw [if_pos h1] at hj
    by_cases h2 : a j ≤ s
    · rw [if_pos h2, homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 hj)]
      by_cases h3 : s = t
      · subst h3
        simp
      · have h4 : s - a j ≠ t - a j := by omega
        simp [h3, h4]
    · have h3 : s ≠ t := by omega
      simp [h2, h3]
  · rw [if_neg h1] at hj
    split_ifs <;> simp [hj]

lemma mem_iSup_G {r : ℕ} (a : Fin r → ℕ) (x : Fin r → S k n) :
    x ∈ ⨆ t, G (k := k) (n := n) a t := by
  classical
  rw [← Finset.univ_sum_single x]
  refine Submodule.sum_mem _ fun j _ => ?_
  have h1 := map_sum (AddMonoidHom.single (fun _ : Fin r => S k n) j)
    (fun d => homogeneousComponent d (x j)) (Finset.range ((x j).totalDegree + 1))
  rw [sum_homogeneousComponent] at h1
  have h2 : (Pi.single j (x j) : Fin r → S k n) =
      ∑ d ∈ Finset.range ((x j).totalDegree + 1),
        (Pi.single j (homogeneousComponent d (x j)) : Fin r → S k n) := h1
  rw [h2]
  refine Submodule.sum_mem _ fun d _ => ?_
  refine Submodule.mem_iSup_of_mem (a j + d) ?_
  rw [mem_G]
  intro i
  by_cases hij : i = j
  · subst hij
    rw [if_pos (Nat.le_add_right _ _), Pi.single_eq_same, Nat.add_sub_cancel_left]
    exact homogeneousComponent_isHomogeneous _ _
  · rw [Pi.single_eq_of_ne hij]
    split_ifs
    · exact isHomogeneous_zero _ _ _
    · rfl

lemma exists_sum_comp {r : ℕ} (a : Fin r → ℕ) (x : Fin r → S k n) :
    ∃ T, ∀ T', T ≤ T' → x = ∑ t ∈ Finset.range T', comp a t x := by
  refine Submodule.iSup_induction (fun t => G (k := k) (n := n) a t)
    (motive := fun x => ∃ T, ∀ T', T ≤ T' → x = ∑ t ∈ Finset.range T', comp a t x)
    (mem_iSup_G a x) ?_ ?_ ?_
  · intro s y hy
    rw [mem_G] at hy
    refine ⟨s + 1, fun T' hT => ?_⟩
    simp only [comp_of_graded hy]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))]
  · exact ⟨0, fun T' _ => by simp⟩
  · rintro x y ⟨T1, h1⟩ ⟨T2, h2⟩
    refine ⟨max T1 T2, fun T' hT => ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (h1 T' (le_trans (le_max_left _ _) hT))
      (h2 T' (le_trans (le_max_right _ _) hT))

/-- Graded maps between shifted free modules. -/
def IsGr {r r' : ℕ} (b : Fin r → ℕ) (a : Fin r' → ℕ)
    (φ : (Fin r → S k n) →ₗ[S k n] (Fin r' → S k n)) : Prop :=
  ∀ t x, graded b t x → graded a t (φ x)

lemma comp_map {r r' : ℕ} {b : Fin r → ℕ} {a : Fin r' → ℕ}
    {φ : (Fin r → S k n) →ₗ[S k n] (Fin r' → S k n)} (h : IsGr b a φ) (t : ℕ)
    (x : Fin r → S k n) : comp a t (φ x) = φ (comp b t x) := by
  refine Submodule.iSup_induction (fun s => G (k := k) (n := n) b s)
    (motive := fun x => comp a t (φ x) = φ (comp b t x)) (mem_iSup_G b x) ?_ ?_ ?_
  · intro s y hy
    rw [mem_G] at hy
    rw [comp_of_graded hy, comp_of_graded (h s y hy)]
    split_ifs <;> simp
  · simp
  · intro x y hx hy
    simp only [map_add, hx, hy]

lemma isGr_lc {r s : ℕ} (a : Fin r → ℕ) (c : Fin s → ℕ) (e : Fin s → (Fin r → S k n))
    (he : ∀ i, graded a (c i) (e i)) :
    IsGr c a (Fintype.linearCombination (S k n) e) := by
  intro t f hf
  rw [Fintype.linearCombination_apply, ← mem_G]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mem_G]
  intro j
  have h1 := hf i
  have h2 := he i j
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hc : c i ≤ t
  · rw [if_pos hc] at h1
    by_cases ha : a j ≤ c i
    · rw [if_pos ha] at h2
      rw [if_pos (le_trans ha hc)]
      have h3 := h1.mul h2
      rwa [show t - c i + (c i - a j) = t - a j by omega] at h3
    · rw [if_neg ha] at h2
      rw [h2, mul_zero]
      split_ifs
      · exact isHomogeneous_zero _ _ _
      · rfl
  · rw [if_neg hc] at h1
    rw [h1, zero_mul]
    split_ifs
    · exact isHomogeneous_zero _ _ _
    · rfl

lemma cl_ker {r r' : ℕ} {b : Fin r → ℕ} {a : Fin r' → ℕ}
    {φ : (Fin r → S k n) →ₗ[S k n] (Fin r' → S k n)} (h : IsGr b a φ) :
    ∀ x ∈ LinearMap.ker φ, ∀ t, comp b t x ∈ LinearMap.ker φ := by
  intro x hx t
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← comp_map h, hx, map_zero]

lemma cl_range {r r' : ℕ} {b : Fin r → ℕ} {a : Fin r' → ℕ}
    {φ : (Fin r → S k n) →ₗ[S k n] (Fin r' → S k n)} (h : IsGr b a φ) :
    ∀ x ∈ LinearMap.range φ, ∀ t, comp a t x ∈ LinearMap.range φ := by
  rintro _ ⟨y, rfl⟩ t
  exact ⟨comp b t y, (comp_map h t y).symm⟩

lemma exists_gen {r : ℕ} (a : Fin r → ℕ) (N : Submodule (S k n) (Fin r → S k n))
    (hN : ∀ x ∈ N, ∀ t, comp a t x ∈ N) :
    ∃ (s : ℕ) (c : Fin s → ℕ) (e : Fin s → (Fin r → S k n)),
      (∀ i, graded a (c i) (e i)) ∧ Submodule.span (S k n) (Set.range e) = N := by
  classical
  obtain ⟨A, hA⟩ := IsNoetherian.noetherian N
  choose T hT using fun x : Fin r → S k n => exists_sum_comp a x
  let B : Finset (Fin r → S k n) :=
    A.biUnion fun x => (Finset.range (T x)).image fun t => comp a t x
  have hB : ∀ y ∈ B, ∃ t, graded a t y := by
    intro y hy
    simp only [B, Finset.mem_biUnion, Finset.mem_image] at hy
    obtain ⟨x, _, t, _, rfl⟩ := hy
    exact ⟨t, graded_comp a t x⟩
  have hAN : ∀ x ∈ A, x ∈ N := by
    intro x hx
    rw [← hA]
    exact Submodule.subset_span hx
  have hspan : Submodule.span (S k n) (B : Set (Fin r → S k n)) = N := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro y hy
      have hy' : y ∈ B := hy
      simp only [B, Finset.mem_biUnion, Finset.mem_image] at hy'
      obtain ⟨x, hx, t, _, rfl⟩ := hy'
      exact hN x (hAN x hx) t
    · rw [← hA, Submodule.span_le]
      intro x hx
      have hx' : x ∈ A := hx
      have h1 : (∑ t ∈ Finset.range (T x), comp a t x) ∈
          Submodule.span (S k n) (B : Set (Fin r → S k n)) := by
        refine Submodule.sum_mem _ fun t ht => Submodule.subset_span ?_
        have : comp a t x ∈ B := by
          simp only [B, Finset.mem_biUnion, Finset.mem_image]
          exact ⟨x, hx', t, ht, rfl⟩
        exact this
      rw [← hT x (T x) le_rfl] at h1
      exact h1
  refine ⟨B.card, fun i => Classical.choose (hB _ (B.equivFin.symm i).2),
    fun i => (B.equivFin.symm i).1,
    fun i => Classical.choose_spec (hB _ (B.equivFin.symm i).2), ?_⟩
  rw [← hspan]
  congr 1
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    exact (B.equivFin.symm i).2
  · intro hy
    exact ⟨B.equivFin ⟨y, hy⟩, by simp⟩

/-! ### Regular sequences of variables, without quotient modules -/

/-- The ideal generated by the first `i` variables. -/
noncomputable def J (k : Type) [Field k] (n i : ℕ) : Ideal (S k n) :=
  Ideal.span (Set.image X {l : Fin (n + 1) | l.val < i})

/-- The first `j` variables form a (weakly) regular sequence on `N`. -/
def Reg {M : Type} [AddCommGroup M] [Module (S k n) M] (j : ℕ)
    (N : Submodule (S k n) M) : Prop :=
  ∀ i : Fin (n + 1), i.val < j → ∀ u ∈ N,
    (X i : S k n) • u ∈ J k n i.val • N → u ∈ J k n i.val • N

lemma J_mono {i j : ℕ} (h : i ≤ j) : J k n i ≤ J k n j :=
  Ideal.span_mono (Set.image_mono fun _ hl => lt_of_lt_of_le hl h)

lemma J_zero : J k n 0 = ⊥ := by
  simp [J]

lemma J_succ (i : Fin (n + 1)) :
    J k n (i.val + 1) = J k n i.val ⊔ Ideal.span {X i} := by
  rw [J, J, ← Ideal.span_union]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, hl, rfl⟩
    by_cases h : l = i
    · right
      rw [h]
    · left
      have h' : l.val ≠ i.val := fun h' => h (Fin.ext h')
      exact ⟨l, by omega, rfl⟩
  · rintro (⟨l, hl, rfl⟩ | rfl)
    · exact ⟨l, by omega, rfl⟩
    · exact ⟨i, by omega, rfl⟩

lemma X_mem_J (i : Fin (n + 1)) : (X i : S k n) ∈ J k n (i.val + 1) :=
  Ideal.subset_span ⟨i, Nat.lt_succ_self _, rfl⟩

lemma ker_inf {Q P : Type} [AddCommGroup Q] [Module (S k n) Q] [AddCommGroup P]
    [Module (S k n) P] (φ : Q →ₗ[S k n] P) :
    ∀ i : ℕ, i ≤ n + 1 → Reg i (LinearMap.range φ) →
      ∀ u ∈ LinearMap.ker φ, u ∈ J k n i • (⊤ : Submodule (S k n) Q) →
        u ∈ J k n i • LinearMap.ker φ := by
  intro i
  induction i with
  | zero =>
    intro _ _ u _ hu
    rw [J_zero, Submodule.bot_smul] at hu ⊢
    exact hu
  | succ i ih =>
    intro hi hreg u hu hmem
    have hreg' : Reg i (LinearMap.range φ) := fun l hl => hreg l (Nat.lt_succ_of_lt hl)
    have ih' := ih (Nat.le_of_succ_le hi) hreg'
    have hJ : J k n (i + 1) = J k n i ⊔ Ideal.span {(X ⟨i, hi⟩ : S k n)} := J_succ ⟨i, hi⟩
    rw [hJ, Submodule.sup_smul, Submodule.ideal_span_singleton_smul] at hmem
    obtain ⟨v, hv, w', hw', rfl⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hw'
    have hmap : Submodule.map φ (J k n i • (⊤ : Submodule (S k n) Q)) =
        J k n i • LinearMap.range φ := by
      rw [Submodule.map_smul'', Submodule.map_top]
    have hφv : φ v ∈ J k n i • LinearMap.range φ := by
      rw [← hmap]
      exact Submodule.mem_map_of_mem hv
    have hu0 : φ v + (X ⟨i, hi⟩ : S k n) • φ w = 0 := by
      have h0 := LinearMap.mem_ker.1 hu
      rwa [map_add, map_smul] at h0
    have hxw : (X ⟨i, hi⟩ : S k n) • φ w ∈ J k n i • LinearMap.range φ := by
      have h0 : (X ⟨i, hi⟩ : S k n) • φ w = - φ v := by
        rw [eq_neg_iff_add_eq_zero, add_comm]
        exact hu0
      rw [h0]
      exact Submodule.neg_mem _ hφv
    have hφw : φ w ∈ J k n i • LinearMap.range φ :=
      hreg ⟨i, hi⟩ (Nat.lt_succ_self i) (φ w) (LinearMap.mem_range_self φ w) hxw
    rw [← hmap] at hφw
    obtain ⟨w0, hw0, hw0e⟩ := hφw
    have hκ : w - w0 ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, map_sub, hw0e, sub_self]
    have h1 : v + (X ⟨i, hi⟩ : S k n) • w0 ∈ J k n i • (⊤ : Submodule (S k n) Q) :=
      Submodule.add_mem _ hv (Submodule.smul_mem _ _ hw0)
    have h2 : v + (X ⟨i, hi⟩ : S k n) • w0 ∈ LinearMap.ker φ := by
      have h0 : v + (X ⟨i, hi⟩ : S k n) • w0 =
          (v + (X ⟨i, hi⟩ : S k n) • w) - (X ⟨i, hi⟩ : S k n) • (w - w0) := by
        rw [smul_sub]
        abel
      rw [h0]
      exact Submodule.sub_mem _ hu (Submodule.smul_mem _ _ hκ)
    have h3 := ih' _ h2 h1
    have h4 : v + (X ⟨i, hi⟩ : S k n) • w =
        (v + (X ⟨i, hi⟩ : S k n) • w0) + (X ⟨i, hi⟩ : S k n) • (w - w0) := by
      rw [smul_sub]
      abel
    rw [h4]
    refine Submodule.add_mem _ (Submodule.smul_mono_left (J_mono (Nat.le_succ i)) h3) ?_
    exact Submodule.smul_mem_smul (X_mem_J ⟨i, hi⟩) hκ

lemma depth_step {Q P : Type} [AddCommGroup Q] [Module (S k n) Q] [AddCommGroup P]
    [Module (S k n) P] (φ : Q →ₗ[S k n] P) (j : ℕ) (hN : Reg j (LinearMap.range φ))
    (hQ : Reg (j + 1) (⊤ : Submodule (S k n) Q)) : Reg (j + 1) (LinearMap.ker φ) := by
  intro i hi u hu hxu
  have h1 : (X i : S k n) • u ∈ J k n i.val • (⊤ : Submodule (S k n) Q) :=
    Submodule.smul_mono le_rfl le_top hxu
  have h2 := hQ i hi u Submodule.mem_top h1
  exact ker_inf φ i.val (Nat.le_of_lt i.isLt) (fun l hl => hN l (by omega)) u hu h2

lemma mem_smul_top_pi {r : ℕ} (I : Ideal (S k n)) (u : Fin r → S k n) :
    u ∈ I • (⊤ : Submodule (S k n) (Fin r → S k n)) ↔ ∀ l, u l ∈ I := by
  constructor
  · intro h l
    refine Submodule.smul_induction_on (p := fun x => x l ∈ I) h ?_ ?_
    · intro a ha x _
      simpa using I.mul_mem_right (x l) ha
    · intro x y hx hy
      exact I.add_mem hx hy
  · intro h
    classical
    have h0 : u = ∑ l, u l • (Pi.single l 1 : Fin r → S k n) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h0]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem_smul (h l) Submodule.mem_top

lemma of_X_mul_mem_J (i : Fin (n + 1)) (f : S k n) (h : X i * f ∈ J k n i.val) :
    f ∈ J k n i.val := by
  rw [J, mem_ideal_span_X_image] at h ⊢
  intro m hm
  have hm' : (Finsupp.single i 1 + m) ∈ (X i * f).support := by
    rw [mem_support_iff, coeff_X_mul]
    exact mem_support_iff.1 hm
  obtain ⟨l, hl, hne⟩ := h _ hm'
  refine ⟨l, hl, ?_⟩
  have hli : l ≠ i := by
    rintro rfl
    exact absurd (show l.val < l.val from hl) (lt_irrefl _)
  simpa [Finsupp.single_apply, hli, hli.symm] using hne

lemma reg_top {r : ℕ} (j : ℕ) :
    Reg (k := k) (n := n) j (⊤ : Submodule (S k n) (Fin r → S k n)) := by
  intro i _ u _ h
  rw [mem_smul_top_pi] at h ⊢
  intro l
  exact of_X_mul_mem_J i (u l) (by simpa using h l)

/-! ### A minimal homogeneous generating family of a module of full depth is free -/

lemma mem_J_full (f : S k n) : f ∈ J k n (n + 1) ↔ coeff 0 f = 0 := by
  rw [J, mem_ideal_span_X_image]
  constructor
  · intro h
    by_contra h0
    obtain ⟨l, _, hl⟩ := h 0 (mem_support_iff.2 h0)
    exact hl rfl
  · intro h m hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact (mem_support_iff.1 hm) h
    obtain ⟨l, hl⟩ : ∃ l, m l ≠ 0 := by
      by_contra hcon
      exact hm0 (Finsupp.ext fun l => not_not.1 fun hl => hcon ⟨l, hl⟩)
    exact ⟨l, l.isLt, hl⟩

lemma lc_single {r s : ℕ} (e : Fin s → (Fin r → S k n)) (i0 : Fin s) (p : S k n) :
    Fintype.linearCombination (S k n) e (Pi.single i0 p) = p • e i0 := by
  classical
  rw [Fintype.linearCombination_apply, Finset.sum_eq_single i0]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma base_step {r s : ℕ} (a : Fin r → ℕ) (c : Fin s → ℕ) (e : Fin s → (Fin r → S k n))
    (he : ∀ i, graded a (c i) (e i)) (N : Submodule (S k n) (Fin r → S k n))
    (hN : Submodule.span (S k n) (Set.range e) = N)
    (hmin : ∀ (s' : ℕ) (c' : Fin s' → ℕ) (e' : Fin s' → (Fin r → S k n)),
      (∀ i, graded a (c' i) (e' i)) → Submodule.span (S k n) (Set.range e') = N → s ≤ s')
    (f : Fin s → S k n)
    (hf : Fintype.linearCombination (S k n) e f ∈ J k n (n + 1) • N) :
    ∀ i, f i ∈ J k n (n + 1) := by
  classical
  by_contra hcon
  obtain ⟨i0, hi0⟩ := not_forall.1 hcon
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by have := i0.isLt; omega⟩
  rw [← hN, ← Fintype.range_linearCombination, ← Submodule.map_top, ← Submodule.map_smul''] at hf
  obtain ⟨m, hm0, hme⟩ := hf
  have hm : m ∈ J k n (n + 1) • (⊤ : Submodule (S k n) (Fin (s' + 1) → S k n)) := hm0
  rw [mem_smul_top_pi] at hm
  have hg0 : Fintype.linearCombination (S k n) e (f - m) = 0 := by
    rw [map_sub, hme, sub_self]
  have hgi : coeff 0 ((f - m) i0) ≠ 0 := by
    intro h0
    apply hi0
    have h1 : (f - m) i0 ∈ J k n (n + 1) := (mem_J_full _).2 h0
    have h2 : f i0 = (f - m) i0 + m i0 := by simp
    rw [h2]
    exact Ideal.add_mem _ h1 (hm i0)
  have h1 : (f - m) i0 • e i0 ∈
      Submodule.span (S k n) (Set.range fun i => e (i0.succAbove i)) := by
    have h2 : (f - m) i0 • e i0 +
        ∑ i, (f - m) (i0.succAbove i) • e (i0.succAbove i) = 0 := by
      rw [← Fin.sum_univ_succAbove (fun i => (f - m) i • e i) i0,
        ← Fintype.linearCombination_apply]
      exact hg0
    rw [eq_neg_of_add_eq_zero_left h2]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hcl : ∀ x ∈ Submodule.span (S k n) (Set.range fun i => e (i0.succAbove i)),
      ∀ t, comp a t x ∈ Submodule.span (S k n) (Set.range fun i => e (i0.succAbove i)) := by
    rw [← Fintype.range_linearCombination]
    exact cl_range (isGr_lc a (fun i => c (i0.succAbove i)) _ fun i => he _)
  have h4 : comp a (c i0) ((f - m) i0 • e i0) = (C (coeff 0 ((f - m) i0)) : S k n) • e i0 := by
    rw [← lc_single e i0, comp_map (isGr_lc a c e he)]
    have h6 : comp c (c i0) (Pi.single i0 ((f - m) i0) : Fin (s' + 1) → S k n) =
        Pi.single i0 (C (coeff 0 ((f - m) i0))) := by
      funext j
      rw [comp_apply]
      by_cases hj : j = i0
      · rw [hj]
        simp [homogeneousComponent_zero]
      · simp [Pi.single_eq_of_ne hj]
    rw [h6, lc_single]
  have h7 : e i0 ∈ Submodule.span (S k n) (Set.range fun i => e (i0.succAbove i)) := by
    have h8 := hcl _ h1 (c i0)
    rw [h4] at h8
    have h9 := Submodule.smul_mem _ (C (coeff 0 ((f - m) i0))⁻¹ : S k n) h8
    rwa [smul_smul, ← C_mul, inv_mul_cancel₀ hgi, C_1, one_smul] at h9
  have h10 : Submodule.span (S k n) (Set.range fun i => e (i0.succAbove i)) = N := by
    rw [← hN]
    apply le_antisymm
    · exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = i0
      · rw [hi]
        exact h7
      · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hi
        exact Submodule.subset_span ⟨z, rfl⟩
  have h11 := hmin s' (fun i => c (i0.succAbove i)) (fun i => e (i0.succAbove i))
    (fun i => he _) h10
  omega

lemma down_step {r s : ℕ} (e : Fin s → (Fin r → S k n)) (j : Fin (n + 1))
    (N : Submodule (S k n) (Fin r → S k n))
    (hN : Submodule.span (S k n) (Set.range e) = N) (hreg : Reg (n + 1) N)
    (hD : ∀ f : Fin s → S k n, Fintype.linearCombination (S k n) e f ∈ J k n (j.val + 1) • N →
      ∀ i, f i ∈ J k n (j.val + 1)) :
    ∀ f : Fin s → S k n, Fintype.linearCombination (S k n) e f ∈ J k n j.val • N →
      ∀ i, f i ∈ J k n j.val := by
  have key : ∀ d : ℕ, ∀ f : Fin s → S k n,
      (∀ i m, coeff m (f i) ≠ 0 → Finsupp.degree m < d) →
      Fintype.linearCombination (S k n) e f ∈ J k n j.val • N → ∀ i, f i ∈ J k n j.val := by
    intro d
    induction d with
    | zero =>
      intro f hf _ i
      have h0 : f i = 0 := by
        ext m
        by_contra h
        exact absurd (hf i m (by simpa using h)) (Nat.not_lt_zero _)
      rw [h0]
      exact Ideal.zero_mem _
    | succ d ih =>
      intro f hf hmem i
      have hf1 := hD f (Submodule.smul_mono_left (J_mono (Nat.le_succ _)) hmem)
      have hfe : ∀ i, f i = X j * (f i).divMonomial (Finsupp.single j 1) +
          (f i).modMonomial (Finsupp.single j 1) :=
        fun i => (divMonomial_add_modMonomial_single (f i) j).symm
      have hg : ∀ i, (f i).modMonomial (Finsupp.single j 1) ∈ J k n j.val := by
        intro i
        rw [J, mem_ideal_span_X_image]
        intro m hm
        have hm1 : coeff m ((f i).modMonomial (Finsupp.single j 1)) ≠ 0 := mem_support_iff.1 hm
        have hle : ¬ (Finsupp.single j 1 ≤ m) :=
          fun hle => hm1 (coeff_modMonomial_of_le (f i) hle)
        have hm2 : coeff m (f i) ≠ 0 := by
          rwa [← coeff_modMonomial_of_not_le (f i) hle]
        have hfi := hf1 i
        rw [J, mem_ideal_span_X_image] at hfi
        obtain ⟨l, hl, hne⟩ := hfi m (mem_support_iff.2 hm2)
        have hlj : l ≠ j := by
          rintro rfl
          apply hle
          rw [Finsupp.single_le_iff]
          exact Nat.one_le_iff_ne_zero.2 hne
        have hlj' : l.val ≠ j.val := fun h' => hlj (Fin.ext h')
        have hl' : l.val < j.val + 1 := hl
        exact ⟨l, by show l.val < j.val; omega, hne⟩
      have hψg : Fintype.linearCombination (S k n) e
          (fun i => (f i).modMonomial (Finsupp.single j 1)) ∈ J k n j.val • N := by
        rw [Fintype.linearCombination_apply, ← hN]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem_smul (hg i) (Submodule.subset_span ⟨i, rfl⟩)
      have hsplit : Fintype.linearCombination (S k n) e f =
          (X j : S k n) • Fintype.linearCombination (S k n) e
            (fun i => (f i).divMonomial (Finsupp.single j 1)) +
          Fintype.linearCombination (S k n) e
            (fun i => (f i).modMonomial (Finsupp.single j 1)) := by
        have h0 : f = (X j : S k n) • (fun i => (f i).divMonomial (Finsupp.single j 1)) +
            (fun i => (f i).modMonomial (Finsupp.single j 1)) := by
          funext i
          rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact hfe i
        rw [← map_smul, ← map_add, ← h0]
      have hXh : (X j : S k n) • Fintype.linearCombination (S k n) e
          (fun i => (f i).divMonomial (Finsupp.single j 1)) ∈ J k n j.val • N := by
        have h0 : (X j : S k n) • Fintype.linearCombination (S k n) e
            (fun i => (f i).divMonomial (Finsupp.single j 1)) =
            Fintype.linearCombination (S k n) e f - Fintype.linearCombination (S k n) e
            (fun i => (f i).modMonomial (Finsupp.single j 1)) := by
          rw [hsplit]
          abel
        rw [h0]
        exact Submodule.sub_mem _ hmem hψg
      have hhN : Fintype.linearCombination (S k n) e
          (fun i => (f i).divMonomial (Finsupp.single j 1)) ∈ N := by
        rw [← hN, ← Fintype.range_linearCombination]
        exact LinearMap.mem_range_self _ _
      have hh := hreg j j.isLt _ hhN hXh
      have hhd : ∀ i m, coeff m ((f i).divMonomial (Finsupp.single j 1)) ≠ 0 →
          Finsupp.degree m < d := by
        intro i m hm
        have hm' : coeff (Finsupp.single j 1 + m) (f i) ≠ 0 := by
          rwa [← coeff_divMonomial]
        have h0 := hf i _ hm'
        rw [map_add, Finsupp.degree_single] at h0
        omega
      have h5 := ih _ hhd hh i
      rw [hfe i]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h5) (hg i)
  intro f hmem
  classical
  refine key (∑ i, (f i).totalDegree + 1) f ?_ hmem
  intro i m hm
  have h1 := le_totalDegree (mem_support_iff.2 hm)
  have h2 : (f i).totalDegree ≤ ∑ i, (f i).totalDegree :=
    Finset.single_le_sum (f := fun i => (f i).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have h3 : Finsupp.degree m = m.sum fun _ e => e := rfl
  omega

lemma free_of_reg {r s : ℕ} (a : Fin r → ℕ) (c : Fin s → ℕ) (e : Fin s → (Fin r → S k n))
    (he : ∀ i, graded a (c i) (e i)) (N : Submodule (S k n) (Fin r → S k n))
    (hN : Submodule.span (S k n) (Set.range e) = N)
    (hmin : ∀ (s' : ℕ) (c' : Fin s' → ℕ) (e' : Fin s' → (Fin r → S k n)),
      (∀ i, graded a (c' i) (e' i)) → Submodule.span (S k n) (Set.range e') = N → s ≤ s')
    (hreg : Reg (n + 1) N) :
    LinearMap.ker (Fintype.linearCombination (S k n) e) = ⊥ := by
  have hD : ∀ m j : ℕ, j + m = n + 1 → ∀ f : Fin s → S k n,
      Fintype.linearCombination (S k n) e f ∈ J k n j • N → ∀ i, f i ∈ J k n j := by
    intro m
    induction m with
    | zero =>
      intro j hj
      have hj' : j = n + 1 := by omega
      subst hj'
      exact base_step a c e he N hN hmin
    | succ m ih =>
      intro j hj
      exact down_step e ⟨j, by omega⟩ N hN hreg (ih (j + 1) (by omega))
  rw [LinearMap.ker_eq_bot']
  intro f hf
  have h0 := hD (n + 1) 0 (by omega) f (by rw [hf]; exact Submodule.zero_mem _)
  funext i
  have hi := h0 i
  rw [J_zero] at hi
  exact (Submodule.mem_bot _).1 hi

/-! ### Building the resolution -/

/-- A stage: a submodule of a shifted free module that is closed under components. -/
structure St (k : Type) [Field k] (n : ℕ) where
  r : ℕ
  a : Fin r → ℕ
  N : Submodule (S k n) (Fin r → S k n)
  cl : ∀ x ∈ N, ∀ t, comp a t x ∈ N

/-- A homogeneous generating family with the least possible number of elements. -/
structure Gen (T : St k n) where
  s : ℕ
  c : Fin s → ℕ
  e : Fin s → (Fin T.r → S k n)
  he : ∀ i, graded T.a (c i) (e i)
  hspan : Submodule.span (S k n) (Set.range e) = T.N
  hmin : ∀ (s' : ℕ) (c' : Fin s' → ℕ) (e' : Fin s' → (Fin T.r → S k n)),
    (∀ i, graded T.a (c' i) (e' i)) → Submodule.span (S k n) (Set.range e') = T.N → s ≤ s'

lemma gen_nonempty (T : St k n) : Nonempty (Gen T) := by
  classical
  have hex : ∃ s, ∃ (c : Fin s → ℕ) (e : Fin s → (Fin T.r → S k n)),
      (∀ i, graded T.a (c i) (e i)) ∧ Submodule.span (S k n) (Set.range e) = T.N :=
    exists_gen T.a T.N T.cl
  obtain ⟨c, e, he, hspan⟩ := Nat.find_spec hex
  exact ⟨⟨Nat.find hex, c, e, he, hspan,
    fun s' c' e' he' hs' => Nat.find_min' hex ⟨c', e', he', hs'⟩⟩⟩

noncomputable def gen (T : St k n) : Gen T := Classical.choice (gen_nonempty T)

noncomputable def dmap (T : St k n) :
    (Fin (gen T).s → S k n) →ₗ[S k n] (Fin T.r → S k n) :=
  Fintype.linearCombination (S k n) (gen T).e

lemma dmap_gr (T : St k n) : IsGr (gen T).c T.a (dmap T) :=
  isGr_lc _ _ _ (gen T).he

lemma dmap_range (T : St k n) : LinearMap.range (dmap T) = T.N := by
  rw [dmap, Fintype.range_linearCombination, (gen T).hspan]

noncomputable def step (T : St k n) : St k n :=
  ⟨(gen T).s, (gen T).c, LinearMap.ker (dmap T), cl_ker (dmap_gr T)⟩

noncomputable def stage (T : St k n) : ℕ → St k n
  | 0 => T
  | i + 1 => step (stage T i)

lemma reg_stage (T : St k n) : ∀ j : ℕ, Reg j (stage T j).N := by
  intro j
  induction j with
  | zero =>
    intro i hi
    exact absurd hi (Nat.not_lt_zero _)
  | succ j ih =>
    have h1 : Reg j (LinearMap.range (dmap (stage T j))) := by
      rw [dmap_range]
      exact ih
    exact depth_step (dmap (stage T j)) j h1 (reg_top (j + 1))

lemma gen_s_zero (T : St k n) (h : T.N = ⊥) : (gen T).s = 0 := by
  have h1 := (gen T).hmin 0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (by simp [h])
  omega

lemma step_bot (T : St k n) (h : T.N = ⊥) : (step T).N = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x _
  funext i
  have h1 := gen_s_zero T h
  have h2 : i.val < (gen T).s := i.isLt
  omega

lemma stage_bot (T : St k n) : ∀ m : ℕ, (stage T (n + 2 + m)).N = ⊥ := by
  intro m
  induction m with
  | zero =>
    have h1 := reg_stage T (n + 1)
    exact free_of_reg (stage T (n + 1)).a (gen (stage T (n + 1))).c (gen (stage T (n + 1))).e
      (gen (stage T (n + 1))).he (stage T (n + 1)).N (gen (stage T (n + 1))).hspan
      (gen (stage T (n + 1))).hmin h1
  | succ m ih =>
    exact step_bot _ ih

/-- The augmentation of the standard first step `S → S ⧸ I`. -/
noncomputable def aug0 (I : Ideal (S k n)) : (Fin 1 → S k n) →ₗ[S k n] (S k n ⧸ I) :=
  (Ideal.Quotient.mkₐ (S k n) I).toLinearMap.comp (LinearMap.proj 0)

lemma aug0_apply (I : Ideal (S k n)) (x : Fin 1 → S k n) :
    aug0 I x = Ideal.Quotient.mk I (x 0) := rfl

lemma mem_ker_aug0 (I : Ideal (S k n)) (x : Fin 1 → S k n) :
    x ∈ LinearMap.ker (aug0 I) ↔ x 0 ∈ I := by
  rw [LinearMap.mem_ker, aug0_apply, Ideal.Quotient.eq_zero_iff_mem]

noncomputable def stage0 (I : Ideal (S k n))
    (hI : ∀ p ∈ I, ∀ t, homogeneousComponent t p ∈ I) : St k n :=
  ⟨1, fun _ => 0, LinearMap.ker (aug0 I), by
    intro x hx t
    rw [mem_ker_aug0] at hx ⊢
    rw [comp_apply, if_pos (Nat.zero_le _)]
    exact hI _ hx _⟩

lemma exists_resolution (I : Ideal (S k n))
    (hI : ∀ p ∈ I, ∀ t, homogeneousComponent t p ∈ I) : Nonempty (Resolution I) := by
  refine ⟨{
    length := n + 2
    rank := fun i => (stage (stage0 I hI) i).r
    bounded := ?_
    shift := fun i => (stage (stage0 I hI) i).a
    aug := aug0 I
    d := fun i => dmap (stage (stage0 I hI) i)
    aug_deg := ?_
    d_deg := fun i => dmap_gr (stage (stage0 I hI) i)
    onto := ?_
    exact_aug := dmap_range (stage0 I hI)
    exact_d := fun i => dmap_range (stage (stage0 I hI) (i + 1)) }⟩
  · intro i hi
    obtain ⟨m, rfl⟩ : ∃ m, i = n + 2 + m + 1 := ⟨i - (n + 3), by omega⟩
    exact gen_s_zero _ (stage_bot (stage0 I hI) m)
  · intro t x hx
    have h0 : if 0 ≤ t then IsHomogeneous (x (0 : Fin 1)) (t - 0) else x (0 : Fin 1) = 0 :=
      hx (0 : Fin 1)
    rw [if_pos (Nat.zero_le _)] at h0
    exact Submodule.mem_map.2 ⟨x (0 : Fin 1), (mem_homogeneousSubmodule _ _).2 h0, rfl⟩
  · intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨fun _ => p, rfl⟩

/-! ### Dimensions of the graded pieces -/

-- Adapted from the Fin 4 case at
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8454bdd54eb083edd07c94bd8ae70cd02144513f/proofs/mo-132005.lean#L8-L20 (via LTS Wiki)
lemma finrank_hom (d : ℕ) :
    Module.Finite k (homogeneousSubmodule (Fin (n + 1)) k d) ∧
    Module.finrank k (homogeneousSubmodule (Fin (n + 1)) k d) = (n + d).choose n := by
  have hs : {m : Fin (n + 1) →₀ ℕ | m.degree = d} =
      ((Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag d : Set (Fin (n + 1) →₀ ℕ)) := by
    ext m
    simp [Finsupp.degree_eq_sum]
  have h1 : homogeneousSubmodule (Fin (n + 1)) k d =
      restrictSupport k
        ((Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag d : Set (Fin (n + 1) →₀ ℕ)) := by
    rw [homogeneousSubmodule_eq_finsupp_supported, hs]
    rfl
  rw [h1]
  have : Finite ((Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag d :
      Set (Fin (n + 1) →₀ ℕ)) := (Finset.finite_toSet _).to_subtype
  refine ⟨Module.Finite.of_basis (basisRestrictSupport k _), ?_⟩
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport k _)]
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_finsuppAntidiag_nat_eq_choose]
  rw [Finset.card_univ, Fintype.card_fin, show n + 1 + d - 1 = n + d by omega]
  exact (Nat.choose_symm_add).symm

/-- The degree `t` piece is a product of spaces of forms. -/
noncomputable def Gequiv {r : ℕ} (a : Fin r → ℕ) (t : ℕ) :
    G (k := k) (n := n) a t ≃ₗ[k]
      (∀ j, ↥(if a j ≤ t then homogeneousSubmodule (Fin (n + 1)) k (t - a j) else ⊥ :
        Submodule k (S k n))) where
  toFun x := fun j => ⟨x.1 j, (Submodule.mem_pi.1 x.2) j (Set.mem_univ j)⟩
  invFun y := ⟨fun j => (y j).1, Submodule.mem_pi.2 fun j _ => (y j).2⟩
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

lemma finrank_G {r : ℕ} (a : Fin r → ℕ) (t : ℕ) :
    Module.Finite k (G (k := k) (n := n) a t) ∧
    Module.finrank k (G (k := k) (n := n) a t) =
      ∑ j, if a j ≤ t then (n + (t - a j)).choose n else 0 := by
  have hfin : ∀ j, Module.Finite k
      ↥(if a j ≤ t then homogeneousSubmodule (Fin (n + 1)) k (t - a j) else ⊥ :
        Submodule k (S k n)) := by
    intro j
    by_cases h : a j ≤ t
    · rw [if_pos h]
      exact (finrank_hom _).1
    · rw [if_neg h]
      infer_instance
  refine ⟨Module.Finite.equiv (Gequiv a t).symm, ?_⟩
  rw [(Gequiv a t).finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : a j ≤ t
  · rw [if_pos h, if_pos h]
    exact (finrank_hom _).2
  · rw [if_neg h, if_neg h]
    exact finrank_bot _ _

lemma finrank_map_add {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (f : V →ₗ[k] W) (p : Submodule k V) [Module.Finite k p] :
    Module.finrank k (p.map f) + Module.finrank k (p ⊓ LinearMap.ker f : Submodule k V) =
      Module.finrank k p := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict p)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have h2 : Submodule.comap p.subtype (LinearMap.ker f) =
      Submodule.comap p.subtype (p ⊓ LinearMap.ker f) := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  rw [h2, (Submodule.comapSubtypeEquivOfLe (inf_le_left : p ⊓ LinearMap.ker f ≤ p)).finrank_eq]
    at h
  exact h

/-! ### Exactness in each degree -/

lemma piece_indep (I : Ideal (S k n)) (hI : ∀ p ∈ I, ∀ t, homogeneousComponent t p ∈ I)
    (T : ℕ) (y : ℕ → S k n ⧸ I) (hy : ∀ s, y s ∈ piece I s)
    (hsum : ∑ s ∈ Finset.range T, y s = 0) : ∀ s, s < T → y s = 0 := by
  have hp : ∀ s, ∃ p : S k n, p.IsHomogeneous s ∧ Ideal.Quotient.mk I p = y s := by
    intro s
    obtain ⟨p, hp, hpe⟩ := Submodule.mem_map.1 (hy s)
    exact ⟨p, (mem_homogeneousSubmodule _ _).1 hp, hpe⟩
  choose p hp hpe using hp
  intro s hs
  have h1 : ∑ u ∈ Finset.range T, p u ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    simp only [hpe]
    exact hsum
  have h2 := hI _ h1 s
  rw [map_sum] at h2
  have h3 : ∑ u ∈ Finset.range T, homogeneousComponent s (p u) = p s := by
    rw [Finset.sum_eq_single s]
    · rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 (hp s)), if_pos rfl]
    · intro b _ hb
      rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 (hp b)),
        if_neg (Ne.symm hb)]
    · intro h
      exact absurd (Finset.mem_range.2 hs) h
  rw [h3] at h2
  rw [← hpe s]
  exact Ideal.Quotient.eq_zero_iff_mem.2 h2

lemma aug_comp_eq {I : Ideal (S k n)} (hI : ∀ p ∈ I, ∀ t, homogeneousComponent t p ∈ I)
    {r : ℕ} (a : Fin r → ℕ) (aug : (Fin r → S k n) →ₗ[S k n] (S k n ⧸ I))
    (haug : ∀ t x, graded a t x → aug x ∈ piece I t) (t : ℕ) (x : Fin r → S k n)
    (hx : aug x ∈ piece I t) : aug (comp a t x) = aug x := by
  obtain ⟨T, hT⟩ := exists_sum_comp a x
  have hT' := hT (max T (t + 1)) (le_max_left _ _)
  have h1 : ∀ s, (aug (comp a s x) - if s = t then aug x else 0) ∈ piece I s := by
    intro s
    refine Submodule.sub_mem _ (haug s _ (graded_comp a s x)) ?_
    split_ifs with h
    · rw [h]
      exact hx
    · exact Submodule.zero_mem _
  have h2 : ∑ s ∈ Finset.range (max T (t + 1)),
      (aug (comp a s x) - if s = t then aug x else 0) = 0 := by
    rw [Finset.sum_sub_distrib, ← map_sum, ← hT', Finset.sum_ite_eq',
      if_pos (Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_succ_self t) (le_max_right _ _))),
      sub_self]
  have h3 := piece_indep I hI _ _ h1 h2 t
    (lt_of_lt_of_le (Nat.lt_succ_self t) (le_max_right _ _))
  rw [if_pos rfl] at h3
  exact sub_eq_zero.1 h3

lemma map_G_eq {r r' : ℕ} {b : Fin r → ℕ} {a : Fin r' → ℕ}
    (φ : (Fin r → S k n) →ₗ[S k n] (Fin r' → S k n)) (h : IsGr b a φ)
    (K : Submodule k (Fin r' → S k n)) (hK : ∀ x, x ∈ K ↔ x ∈ LinearMap.range φ) (t : ℕ) :
    Submodule.map (φ.restrictScalars k) (G b t) = G a t ⊓ K := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(mem_G _ _ _).2 (h t y ((mem_G _ _ _).1 hy)), (hK _).2 ⟨y, rfl⟩⟩
  · rintro ⟨hx1, hx2⟩
    obtain ⟨y, rfl⟩ := (hK _).1 hx2
    refine ⟨comp b t y, (mem_G _ _ _).2 (graded_comp b t y), ?_⟩
    show φ (comp b t y) = φ y
    rw [← comp_map h, comp_of_graded ((mem_G _ _ _).1 hx1), if_pos rfl]

lemma map_G_aug {I : Ideal (S k n)} (hI : ∀ p ∈ I, ∀ t, homogeneousComponent t p ∈ I)
    {r : ℕ} (a : Fin r → ℕ) (aug : (Fin r → S k n) →ₗ[S k n] (S k n ⧸ I))
    (haug : ∀ t x, graded a t x → aug x ∈ piece I t) (honto : Function.Surjective aug)
    (t : ℕ) : Submodule.map (aug.restrictScalars k) (G a t) = piece I t := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact haug t x ((mem_G _ _ _).1 hx)
  · intro hy
    obtain ⟨x, rfl⟩ := honto y
    exact ⟨comp a t x, (mem_G _ _ _).2 (graded_comp a t x), aug_comp_eq hI a aug haug t x hy⟩

lemma strand {I : Ideal (S k n)} (hI : ∀ p ∈ I, ∀ t, homogeneousComponent t p ∈ I)
    (F : Resolution I) (t : ℕ) :
    ∃ z : ℕ → ℕ,
      Module.finrank k (G (k := k) (n := n) (F.shift 0) t) =
        Module.finrank k (piece I t) + z 0 ∧
      ∀ i, Module.finrank k (G (k := k) (n := n) (F.shift (i + 1)) t) = z i + z (i + 1) := by
  refine ⟨fun i => match i with
    | 0 => Module.finrank k
        (G (F.shift 0) t ⊓ LinearMap.ker (F.aug.restrictScalars k) : Submodule k _)
    | i + 1 => Module.finrank k
        (G (F.shift (i + 1)) t ⊓ LinearMap.ker ((F.d i).restrictScalars k) : Submodule k _),
    ?_, ?_⟩
  · have := (finrank_G (k := k) (n := n) (F.shift 0) t).1
    have h := finrank_map_add (F.aug.restrictScalars k) (G (F.shift 0) t)
    rw [map_G_aug hI (F.shift 0) F.aug F.aug_deg F.onto t] at h
    exact h.symm
  · intro i
    have := (finrank_G (k := k) (n := n) (F.shift (i + 1)) t).1
    have h := finrank_map_add ((F.d i).restrictScalars k) (G (F.shift (i + 1)) t)
    cases i with
    | zero =>
      rw [map_G_eq (F.d 0) (F.d_deg 0) (LinearMap.ker (F.aug.restrictScalars k))
        (fun x => by rw [F.exact_aug]; rfl) t] at h
      exact h.symm
    | succ i =>
      rw [map_G_eq (F.d (i + 1)) (F.d_deg (i + 1))
        (LinearMap.ker ((F.d i).restrictScalars k))
        (fun x => by rw [F.exact_d i]; rfl) t] at h
      exact h.symm

lemma telescope (g z : ℕ → ℕ) (h : ℕ) (h0 : g 0 = h + z 0)
    (h1 : ∀ i, g (i + 1) = z i + z (i + 1)) (L : ℕ) :
    ∑ i ∈ Finset.range (L + 1), (-1 : ℤ) ^ i * (g i : ℤ) = h + (-1) ^ L * (z L : ℤ) := by
  induction L with
  | zero =>
    simp [h0]
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, h1 L]
    push_cast
    ring

lemma coeff_hilbert {I : Ideal (S k n)} (hI : ∀ p ∈ I, ∀ t, homogeneousComponent t p ∈ I)
    (F : Resolution I) (t : ℕ) :
    (Module.finrank k (piece I t) : ℤ) =
      ∑ i ∈ Finset.range (F.length + 1), (-1 : ℤ) ^ i *
        ∑ j : Fin (F.rank i),
          ((if F.shift i j ≤ t then (n + (t - F.shift i j)).choose n else 0 : ℕ) : ℤ) := by
  obtain ⟨z, hz0, hz1⟩ := strand hI F t
  have h1 := telescope (fun i => Module.finrank k (G (k := k) (n := n) (F.shift i) t)) z
    (Module.finrank k (piece I t)) hz0 hz1 F.length
  have h2 : z F.length = 0 := by
    have h3 := hz1 F.length
    rw [(finrank_G (F.shift (F.length + 1)) t).2] at h3
    have : IsEmpty (Fin (F.rank (F.length + 1))) := by
      rw [F.bounded _ (Nat.lt_succ_self _)]
      infer_instance
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h3
    omega
  rw [h2] at h1
  simp only [Nat.cast_zero, mul_zero, add_zero] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(finrank_G (F.shift i) t).2]
  push_cast
  rfl

lemma coeff_neg_one_pow_mul (i t : ℕ) (P : PowerSeries ℤ) :
    PowerSeries.coeff t ((-1 : PowerSeries ℤ) ^ i * P) = (-1 : ℤ) ^ i * PowerSeries.coeff t P := by
  rcases Nat.even_or_odd i with h | h
  · simp [h.neg_one_pow]
  · simp [h.neg_one_pow]

lemma kPoly_coe {I : Ideal (S k n)} (F : Resolution I) :
    (kPolynomial F : PowerSeries ℤ) =
      ∑ i ∈ Finset.range (F.length + 1), (-1 : PowerSeries ℤ) ^ i *
        ∑ j : Fin (F.rank i), (PowerSeries.X : PowerSeries ℤ) ^ (F.shift i j) := by
  have h : (kPolynomial F : PowerSeries ℤ) =
      Polynomial.coeToPowerSeries.ringHom (kPolynomial F) := rfl
  rw [h, kPolynomial]
  simp only [map_sum, map_mul, map_pow, map_neg, map_one]
  simp [Polynomial.coeToPowerSeries.ringHom_apply]

lemma hilbert_eq {I : Ideal (S k n)} (hI : ∀ p ∈ I, ∀ t, homogeneousComponent t p ∈ I)
    (F : Resolution I) :
    hilbertSeries I = (kPolynomial F : PowerSeries ℤ) *
      PowerSeries.mk fun m => ((n + m).choose n : ℤ) := by
  ext t
  rw [hilbertSeries, PowerSeries.coeff_mk, coeff_hilbert hI F t, kPoly_coe, Finset.sum_mul,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, coeff_neg_one_pow_mul, Finset.sum_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  split_ifs <;> simp

end OMA.Sol501621

open OMA.Sol501621 in
theorem OMA.solution : type_of% @OMA.S_mo_501621.main := by
  intro k _ n I hI
  refine ⟨exists_resolution I hI, fun F => ?_⟩
  rw [hilbert_eq hI F, mul_assoc, ← PowerSeries.mk_one_pow_eq_mk_choose_add, ← mul_pow,
    PowerSeries.mk_one_mul_one_sub_eq_one, one_pow, mul_one]
