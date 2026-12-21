import OMAStatements.S_arxiv_2403_03443

open OMA.S_arxiv_2403_03443

-- ============================================================================
-- Section 1: General Finset & sign-reversing involution lemmas
-- ============================================================================

private theorem single_le_sum_nat {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ) (a : ι) (ha : a ∈ s) :
    f a ≤ ∑ i ∈ s, f i := by
  rw [← Finset.add_sum_erase s f ha]
  exact Nat.le_add_right _ _

private theorem sum_le_sum_nat {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f g : ι → ℕ) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h1 := hle a (Finset.mem_insert_self a s)
      have h2 := ih (fun i hi => hle i (Finset.mem_insert_of_mem hi))
      omega

private theorem sum_lt_sum_nat {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f g : ι → ℕ) (hle : ∀ i ∈ s, f i ≤ g i)
    (a : ι) (ha : a ∈ s) (hlt : f a < g a) :
    ∑ i ∈ s, f i < ∑ i ∈ s, g i := by
  rw [← Finset.add_sum_erase s f ha, ← Finset.add_sum_erase s g ha]
  have hrest := sum_le_sum_nat (s.erase a) f g (fun i hi => hle i (Finset.mem_of_mem_erase hi))
  omega

private theorem sum_sigma_int {ι : Type*} {α : ι → Type*} [DecidableEq ι]
    [∀ i, DecidableEq (α i)] (s : Finset ι) (t : ∀ i, Finset (α i)) (f : (Σ i, α i) → ℤ) :
    ∑ x ∈ s.sigma t, f x = ∑ i ∈ s, ∑ a ∈ t i, f ⟨i, a⟩ := by
  induction s using Finset.induction_on with
  | empty =>
      have h : (∅ : Finset ι).sigma t = ∅ := by ext x; simp
      simp [h]
  | insert a s ha ih =>
      have hdisj : Disjoint ((t a).map ⟨fun b => ⟨a, b⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩)
          (s.sigma t) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_map] at hx1
        rcases hx1 with ⟨b, _, rfl⟩
        simp only [Finset.mem_sigma] at hx2
        exact ha hx2.1
      have hsig : (insert a s).sigma t =
          (t a).map ⟨fun b => ⟨a, b⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩ ∪ s.sigma t := by
        ext x
        simp only [Finset.mem_sigma, Finset.mem_insert, Finset.mem_union, Finset.mem_map]
        rcases x with ⟨i, b⟩
        constructor
        · rintro ⟨rfl | hi, hb⟩
          · exact Or.inl ⟨b, hb, rfl⟩
          · exact Or.inr ⟨hi, hb⟩
        · rintro (⟨b', hb', heq⟩ | ⟨hi, hb⟩)
          · rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, hheq⟩
            cases eq_of_heq hheq
            exact ⟨Or.inl rfl, hb'⟩
          · exact ⟨Or.inr hi, hb⟩
      rw [hsig, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_insert ha, ih]
      rfl

private theorem sum_sign_reversing_involution {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → α) (sgn : α → ℤ)
    (hmem : ∀ x ∈ s, f x ∈ s)
    (hinv : ∀ x ∈ s, f (f x) = x)
    (hsgn : ∀ x ∈ s, f x ≠ x → sgn (f x) = - sgn x) :
    ∑ x ∈ s, sgn x = ∑ x ∈ s.filter (fun x => f x = x), sgn x := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not s (fun x => f x = x) sgn).symm
  rw [hsplit]
  suffices hzero : ∑ x ∈ s.filter (fun x => ¬ f x = x), sgn x = 0 by
    rw [hzero, add_zero]
  let sm := s.filter (fun x => ¬ f x = x)
  have hf_mem : ∀ x ∈ sm, f x ∈ sm := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hmem x hx.1, fun hff => hx.2 ?_⟩
    have h1 := hinv x hx.1
    rw [hff] at h1
    exact h1
  have hneg : ∑ x ∈ sm, sgn x = ∑ x ∈ sm, - sgn x := by
    refine Finset.sum_nbij f hf_mem ?_ ?_ ?_
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      calc
        a = f (f a) := (hinv a ha.1).symm
        _ = f (f b) := by rw [hab]
        _ = b := hinv b hb.1
    · intro y hy
      rw [Finset.mem_coe] at hy
      refine ⟨f y, Finset.mem_coe.mpr (hf_mem y hy), ?_⟩
      rw [Finset.mem_filter] at hy
      exact hinv y hy.1
    · intro x hx
      rw [Finset.mem_filter] at hx
      have h1 := hsgn x hx.1 hx.2
      have h2 := hsgn (f x) (hmem x hx.1) (by
        intro hff
        have h3 := hinv x hx.1
        rw [hff] at h3
        exact hx.2 h3)
      rw [hinv x hx.1] at h2
      omega
  rw [Finset.sum_neg_distrib] at hneg
  change ∑ x ∈ sm, sgn x = 0
  omega

-- ============================================================================
-- Section 2: Row & standard tableau characterizations
-- ============================================================================

private theorem getD_eq_getElem {l : List ℕ} {c : ℕ} (hc : c < l.length) :
    l.getD c 0 = l[c] := by
  simp [List.getD, List.getElem?_eq_getElem hc]

private def IsValidRow (row : List ℕ) : Prop :=
  ∀ c : ℕ, (h : c + 1 < row.length) → row[c] + row[c] % 2 ≤ row[c + 1]

private theorem isValidRow_nil : IsValidRow [] := by
  intro c h
  simp at h

private theorem isValidRow_cons_iff (e : ℕ) (rest : List ℕ) :
    IsValidRow (e :: rest) ↔ canPrepend e rest = true ∧ IsValidRow rest := by
  constructor
  · intro h
    constructor
    · cases rest with
      | nil => rfl
      | cons b tl =>
          simp only [canPrepend, decide_eq_true_eq]
          exact h 0 (by simp)
    · intro c hc
      exact h (c + 1) (by simp; omega)
  · rintro ⟨hp, hr⟩ c hc
    cases c with
    | zero =>
        cases rest with
        | nil => simp at hc
        | cons b tl =>
            simp only [canPrepend, decide_eq_true_eq] at hp
            exact hp
    | succ c' =>
        exact hr c' (by simp at hc; omega)

private theorem mem_validRows_iff :
    ∀ (len maxE : ℕ) (row : List ℕ),
      row ∈ validRows len maxE ↔ row.length = len ∧ IsValidRow row ∧ ∀ e ∈ row, e ≤ maxE
  | 0, maxE, row => by
      simp only [validRows, Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨rfl, isValidRow_nil, by simp⟩
      · rintro ⟨hlen, _, _⟩
        exact List.eq_nil_of_length_eq_zero hlen
  | len + 1, maxE, row => by
      simp only [validRows, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        Finset.mem_filter]
      constructor
      · rintro ⟨e, he, rest, ⟨hrest, hcan⟩, rfl⟩
        rw [mem_validRows_iff len maxE rest] at hrest
        refine ⟨by simp [hrest.1], (isValidRow_cons_iff e rest).mpr ⟨hcan, hrest.2.1⟩, ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact hrest.2.2 x hx
      · rintro ⟨hlen, hval, hle⟩
        cases row with
        | nil => simp at hlen
        | cons e rest =>
            have hcons := (isValidRow_cons_iff e rest).mp hval
            refine ⟨e, ?_, rest, ⟨?_, hcons.1⟩, rfl⟩
            · have := hle e (by simp)
              omega
            · rw [mem_validRows_iff len maxE rest]
              refine ⟨by simp at hlen; exact hlen, hcons.2, ?_⟩
              intro x hx
              exact hle x (by simp [hx])

private theorem entry_le_two_mul_rowWeight_add_one :
    ∀ (row : List ℕ) (e : ℕ), e ∈ row → e ≤ 2 * rowWeight row + 1
  | [], _, h => by simp at h
  | x :: xs, e, h => by
      simp only [List.mem_cons] at h
      simp only [rowWeight, List.map_cons, List.sum_cons, entryVal]
      rcases h with rfl | hmem
      · omega
      · have ih := entry_le_two_mul_rowWeight_add_one xs e hmem
        unfold rowWeight at ih
        omega

private theorem rowWeight_le_tabWeight {d : ℕ} (T : Fin d → List ℕ) (i : Fin d) :
    rowWeight (T i) ≤ tabWeight T :=
  single_le_sum_nat Finset.univ (fun j => rowWeight (T j)) i (Finset.mem_univ i)

private theorem mem_stFinset_iff {d : ℕ} (α : Fin d → ℕ) (r w : ℕ) (T : Fin d → List ℕ) :
    T ∈ stFinset α r w ↔
      (∀ i : Fin d, (T i).length = α i ∧ IsValidRow (T i)) ∧
      tabRedCount T = r ∧ tabWeight T = w := by
  simp only [stFinset, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hrows, hr, hw⟩
    refine ⟨fun i => ?_, hr, hw⟩
    have hi := (mem_validRows_iff (α i) (2 * w + 1) (T i)).mp (hrows i)
    exact ⟨hi.1, hi.2.1⟩
  · rintro ⟨hrows, hr, hw⟩
    refine ⟨fun i => ?_, hr, hw⟩
    rw [mem_validRows_iff]
    refine ⟨(hrows i).1, (hrows i).2, fun e he => ?_⟩
    have h1 := entry_le_two_mul_rowWeight_add_one (T i) e he
    have h2 := rowWeight_le_tabWeight T i
    omega

private theorem rowWeight_append (l₁ l₂ : List ℕ) :
    rowWeight (l₁ ++ l₂) = rowWeight l₁ + rowWeight l₂ := by
  simp [rowWeight, List.map_append, List.sum_append]

private theorem rowRedCount_append (l₁ l₂ : List ℕ) :
    rowRedCount (l₁ ++ l₂) = rowRedCount l₁ + rowRedCount l₂ := by
  simp [rowRedCount, List.countP_append]

private theorem isValidRow_le_of_lt {row : List ℕ} (hv : IsValidRow row) :
    ∀ {c₁ c₂ : ℕ} (h₁ : c₁ < c₂) (h₂ : c₂ < row.length),
      row[c₁] + row[c₁] % 2 ≤ row[c₂] := by
  intro c₁ c₂ h₁ h₂
  induction c₂ with
  | zero => omega
  | succ c₂ ih =>
      by_cases heq : c₁ = c₂
      · subst heq
        exact hv c₁ h₂
      · have hlt : c₁ < c₂ := by omega
        have hstep1 := ih hlt (by omega)
        have hstep2 := hv c₂ h₂
        omega

private theorem isValidRow_mono {row : List ℕ} (hv : IsValidRow row)
    {c₁ c₂ : ℕ} (h₁ : c₁ ≤ c₂) (h₂ : c₂ < row.length) :
    row[c₁] ≤ row[c₂] := by
  rcases Nat.eq_or_lt_of_le h₁ with rfl | hlt
  · exact Nat.le_refl _
  · have h := isValidRow_le_of_lt hv hlt h₂
    omega

private theorem isValidRow_take {row : List ℕ} (hv : IsValidRow row) (k : ℕ) :
    IsValidRow (row.take k) := by
  intro c hc
  simp only [List.length_take] at hc
  have h2 : c + 1 < row.length := by omega
  simp only [List.getElem_take]
  exact hv c h2

private theorem isValidRow_drop {row : List ℕ} (hv : IsValidRow row) (k : ℕ) :
    IsValidRow (row.drop k) := by
  intro c hc
  simp only [List.length_drop] at hc
  have h2 : k + c + 1 < row.length := by omega
  simp only [List.getElem_drop]
  have hstep := hv (k + c) h2
  have heq : k + (c + 1) = k + c + 1 := by omega
  simpa [heq] using hstep

private theorem isValidRow_append {l₁ l₂ : List ℕ}
    (h₁ : IsValidRow l₁) (h₂ : IsValidRow l₂)
    (hmid : ∀ (hl₁ : 0 < l₁.length) (hl₂ : 0 < l₂.length),
      l₁[l₁.length - 1] + l₁[l₁.length - 1] % 2 ≤ l₂[0]) :
    IsValidRow (l₁ ++ l₂) := by
  intro c hc
  simp only [List.length_append] at hc
  by_cases hlt : c + 1 < l₁.length
  · have hlt0 : c < l₁.length := by omega
    simp only [List.getElem_append_left hlt0, List.getElem_append_left hlt]
    exact h₁ c hlt
  · by_cases heq : c + 1 = l₁.length
    · have hc1 : c < l₁.length := by omega
      have hc2 : ¬ (c + 1 < l₁.length) := by omega
      have hpos1 : 0 < l₁.length := by omega
      have hpos2 : 0 < l₂.length := by omega
      have hc_eq : c = l₁.length - 1 := by omega
      have hsub : c + 1 - l₁.length = 0 := by omega
      simp only [List.getElem_append_left hc1, List.getElem_append_right (Nat.le_of_not_lt hc2),
        hsub]
      simpa [hc_eq] using hmid hpos1 hpos2
    · have hge1 : l₁.length ≤ c := by omega
      have hge2 : l₁.length ≤ c + 1 := by omega
      simp only [List.getElem_append_right hge1, List.getElem_append_right hge2]
      have hsub : c + 1 - l₁.length = (c - l₁.length) + 1 := by omega
      have hlt2 : (c - l₁.length) + 1 < l₂.length := by omega
      simpa [hsub] using h₂ (c - l₁.length) hlt2

-- ============================================================================
-- Section 3: Inner sign-reversing involution (Theorem 5.2)
-- ============================================================================

private def isColBadAt (rPrev rCurr : List ℕ) (c : ℕ) : Bool :=
  decide (rPrev.length ≤ c) ||
    match rCurr[c]? with
    | none => false
    | some v => decide (v + v % 2 ≤ rPrev.getD c 0)

private def findRowViolationAux (rPrev rCurr : List ℕ) : ℕ → Option ℕ
  | 0 => none
  | n + 1 =>
      match findRowViolationAux rPrev rCurr n with
      | some c => some c
      | none => if isColBadAt rPrev rCurr n then some n else none

private def findRowViolation (rPrev rCurr : List ℕ) : Option ℕ :=
  findRowViolationAux rPrev rCurr rCurr.length

private theorem findRowViolationAux_spec (rPrev rCurr : List ℕ) :
    ∀ n ≤ rCurr.length,
      (findRowViolationAux rPrev rCurr n = none ↔
        ∀ c < n, isColBadAt rPrev rCurr c = false) ∧
      (∀ jm, findRowViolationAux rPrev rCurr n = some jm ↔
        jm < n ∧ isColBadAt rPrev rCurr jm = true ∧
        ∀ c < jm, isColBadAt rPrev rCurr c = false)
  | 0, _ => by
      constructor
      · simp [findRowViolationAux]
      · intro jm
        simp [findRowViolationAux]
  | n + 1, hn => by
      have ih := findRowViolationAux_spec rPrev rCurr n (by omega)
      constructor
      · simp only [findRowViolationAux]
        cases hprev : findRowViolationAux rPrev rCurr n with
        | some c =>
            simp only [reduceCtorEq, false_iff, not_forall]
            have hc := (ih.2 c).mp hprev
            exact ⟨c, by omega, by rw [hc.2.1]; decide⟩
        | none =>
            have hnone := ih.1.mp hprev
            cases hbad : isColBadAt rPrev rCurr n with
            | true =>
                simp only [ite_true, reduceCtorEq, false_iff, not_forall]
                exact ⟨n, by omega, by rw [hbad]; decide⟩
            | false =>
                simp only [Bool.false_eq_true, ite_false, true_iff]
                intro c hc
                by_cases hcn : c < n
                · exact hnone c hcn
                · have : c = n := by omega
                  subst this
                  exact hbad
      · intro jm
        simp only [findRowViolationAux]
        cases hprev : findRowViolationAux rPrev rCurr n with
        | some c =>
            have hc := (ih.2 c).mp hprev
            simp only [Option.some.injEq]
            constructor
            · rintro rfl
              exact ⟨by omega, hc.2.1, hc.2.2⟩
            · rintro ⟨_, hjm_bad, hjm_min⟩
              by_contra hne
              by_cases hlt : c < jm
              · have := hjm_min c hlt
                rw [hc.2.1] at this
                cases this
              · have hlt2 : jm < c := by omega
                have := hc.2.2 jm hlt2
                rw [hjm_bad] at this
                cases this
        | none =>
            have hnone := ih.1.mp hprev
            cases hbad : isColBadAt rPrev rCurr n with
            | true =>
                simp only [ite_true, Option.some.injEq]
                constructor
                · rintro rfl
                  exact ⟨by omega, hbad, hnone⟩
                · rintro ⟨hjm_lt, hjm_bad, _⟩
                  by_contra hne
                  have hlt : jm < n := by omega
                  have := hnone jm hlt
                  rw [hjm_bad] at this
                  cases this
            | false =>
                simp only [Bool.false_eq_true, ite_false, reduceCtorEq, false_iff]
                rintro ⟨hjm_lt, hjm_bad, _⟩
                by_cases hlt : jm < n
                · have := hnone jm hlt
                  rw [hjm_bad] at this
                  cases this
                · have : jm = n := by omega
                  subst this
                  rw [hbad] at hjm_bad
                  cases hjm_bad

private theorem isColBadAt_iff_false (rPrev rCurr : List ℕ) (c : ℕ) (hc : c < rCurr.length) :
    isColBadAt rPrev rCurr c = false ↔
      c < rPrev.length ∧ rPrev.getD c 0 < rCurr.getD c 0 + rCurr.getD c 0 % 2 := by
  rw [getD_eq_getElem hc]
  simp only [isColBadAt, List.getElem?_eq_getElem hc, Bool.or_eq_false_iff,
    decide_eq_false_iff_not, not_le]

private theorem isColBadAt_iff_true (rPrev rCurr : List ℕ) (c : ℕ) (hc : c < rCurr.length) :
    isColBadAt rPrev rCurr c = true ↔
      rPrev.length ≤ c ∨ rCurr.getD c 0 + rCurr.getD c 0 % 2 ≤ rPrev.getD c 0 := by
  rw [getD_eq_getElem hc]
  simp only [isColBadAt, List.getElem?_eq_getElem hc, Bool.or_eq_true, decide_eq_true_eq]

private theorem findRowViolation_none_iff (rPrev rCurr : List ℕ) :
    findRowViolation rPrev rCurr = none ↔ IsColValid rPrev rCurr := by
  rw [findRowViolation, (findRowViolationAux_spec rPrev rCurr rCurr.length (Nat.le_refl _)).1]
  constructor
  · intro h
    constructor
    · by_contra hgt
      have hlt : rPrev.length < rCurr.length := by omega
      have h1 := (isColBadAt_iff_false rPrev rCurr rPrev.length hlt).mp (h rPrev.length hlt)
      omega
    · intro c
      have h1 := ((isColBadAt_iff_false rPrev rCurr c.val c.isLt).mp (h c.val c.isLt)).2
      rwa [getD_eq_getElem c.isLt] at h1
  · rintro ⟨hlen, hcol⟩ c hc
    rw [isColBadAt_iff_false rPrev rCurr c hc, getD_eq_getElem hc]
    exact ⟨by omega, hcol ⟨c, hc⟩⟩

private theorem findRowViolation_some_iff (rPrev rCurr : List ℕ) (jm : ℕ) :
    findRowViolation rPrev rCurr = some jm ↔
      jm < rCurr.length ∧
      (rPrev.length ≤ jm ∨ rCurr.getD jm 0 + rCurr.getD jm 0 % 2 ≤ rPrev.getD jm 0) ∧
      ∀ c < jm, c < rPrev.length ∧ rPrev.getD c 0 < rCurr.getD c 0 + rCurr.getD c 0 % 2 := by
  rw [findRowViolation, (findRowViolationAux_spec rPrev rCurr rCurr.length (Nat.le_refl _)).2 jm]
  constructor
  · rintro ⟨hjm, hbad, hmin⟩
    refine ⟨hjm, (isColBadAt_iff_true rPrev rCurr jm hjm).mp hbad, fun c hc => ?_⟩
    exact (isColBadAt_iff_false rPrev rCurr c (by omega)).mp (hmin c hc)
  · rintro ⟨hjm, hbad, hmin⟩
    refine ⟨hjm, (isColBadAt_iff_true rPrev rCurr jm hjm).mpr hbad, fun c hc => ?_⟩
    exact (isColBadAt_iff_false rPrev rCurr c (by omega)).mpr (hmin c hc)

private def findSpotAux {d : ℕ} (T : Fin d → List ℕ) : (n : ℕ) → n ≤ d → Option (Fin d × ℕ)
  | 0, _ => none
  | 1, _ => none
  | n + 2, hn =>
      let prev := findSpotAux T (n + 1) (by omega)
      let i : Fin d := ⟨n + 1, by omega⟩
      let iPrev : Fin d := ⟨n, by omega⟩
      match findRowViolation (T iPrev) (T i) with
      | none => prev
      | some c =>
          match prev with
          | none => some (i, c)
          | some (m, jm) => if c ≤ jm then some (i, c) else some (m, jm)

private def findSpot {d : ℕ} (T : Fin d → List ℕ) : Option (Fin d × ℕ) :=
  findSpotAux T d (Nat.le_refl d)

private theorem findSpotAux_spec {d : ℕ} (T : Fin d → List ℕ) :
    ∀ (n : ℕ) (hn : n ≤ d),
      (findSpotAux T n hn = none ↔
        ∀ i : Fin d, (h1 : 1 ≤ i.val) → i.val < n →
          findRowViolation (T ⟨i.val - 1, by omega⟩) (T i) = none) ∧
      (∀ (m : Fin d) (jm : ℕ), findSpotAux T n hn = some (m, jm) ↔
        1 ≤ m.val ∧ m.val < n ∧
        findRowViolation (T ⟨m.val - 1, by omega⟩) (T m) = some jm ∧
        (∀ i : Fin d, (h1 : 1 ≤ i.val) → i.val < n → ∀ c,
          findRowViolation (T ⟨i.val - 1, by omega⟩) (T i) = some c → jm ≤ c) ∧
        (∀ i : Fin d, (h1 : 1 ≤ i.val) → i.val < n → m.val < i.val → ∀ c,
          findRowViolation (T ⟨i.val - 1, by omega⟩) (T i) = some c → jm < c))
  | 0, _ => by
      constructor
      · simp [findSpotAux]
      · intro m jm
        simp [findSpotAux]
  | 1, _ => by
      constructor
      · simp only [findSpotAux, true_iff]
        intro i h1 h2
        omega
      · intro m jm
        simp only [findSpotAux, reduceCtorEq, false_iff]
        intro h
        omega
  | n + 2, hn => by
      have ih := findSpotAux_spec T (n + 1) (by omega)
      let iCur : Fin d := ⟨n + 1, by omega⟩
      let iPrev : Fin d := ⟨n, by omega⟩
      have hiCur_val : iCur.val = n + 1 := rfl
      constructor
      · dsimp only [findSpotAux]
        cases hcur : findRowViolation (T iPrev) (T iCur) with
        | none =>
            rw [ih.1]
            constructor
            · intro h i h1 h2
              by_cases hlt : i.val < n + 1
              · exact h i h1 hlt
              · have heq : i = iCur := Fin.ext (by omega)
                subst heq
                exact hcur
            · intro h i h1 h2
              exact h i h1 (by omega)
        | some c =>
            cases hprev : findSpotAux T (n + 1) (by omega) with
            | none =>
                simp only [reduceCtorEq, false_iff, not_forall]
                refine ⟨iCur, by omega, by omega, ?_⟩
                change findRowViolation (T iPrev) (T iCur) ≠ none
                rw [hcur]
                simp
            | some p =>
                rcases p with ⟨m', jm'⟩
                dsimp only
                split_ifs <;>
                · simp only [false_iff, not_forall]
                  refine ⟨iCur, by omega, by omega, ?_⟩
                  change findRowViolation (T iPrev) (T iCur) ≠ none
                  rw [hcur]
                  simp
      · intro m jm
        dsimp only [findSpotAux]
        cases hcur : findRowViolation (T iPrev) (T iCur) with
        | none =>
            rw [ih.2 m jm]
            constructor
            · rintro ⟨hm1, hm2, hmv, hmin, hgt⟩
              refine ⟨hm1, by omega, hmv, ?_, ?_⟩
              · intro i h1 h2 c hc
                by_cases hlt : i.val < n + 1
                · exact hmin i h1 hlt c hc
                · have heq : i = iCur := Fin.ext (by omega)
                  subst heq
                  change findRowViolation (T iPrev) (T iCur) = some c at hc
                  rw [hcur] at hc
                  cases hc
              · intro i h1 h2 hmi c hc
                by_cases hlt : i.val < n + 1
                · exact hgt i h1 hlt hmi c hc
                · have heq : i = iCur := Fin.ext (by omega)
                  subst heq
                  change findRowViolation (T iPrev) (T iCur) = some c at hc
                  rw [hcur] at hc
                  cases hc
            · rintro ⟨hm1, hm2, hmv, hmin, hgt⟩
              have hmlt : m.val < n + 1 := by
                by_contra hge
                have heq : m = iCur := Fin.ext (by omega)
                subst heq
                change findRowViolation (T iPrev) (T iCur) = some jm at hmv
                rw [hcur] at hmv
                cases hmv
              exact ⟨hm1, hmlt, hmv, fun i h1 h2 => hmin i h1 (by omega),
                fun i h1 h2 => hgt i h1 (by omega)⟩
        | some c =>
            cases hprev : findSpotAux T (n + 1) (by omega) with
            | none =>
                have hnone := ih.1.mp hprev
                simp only [Option.some.injEq, Prod.mk.injEq]
                constructor
                · rintro ⟨rfl, rfl⟩
                  refine ⟨by omega, by omega, hcur, ?_, ?_⟩
                  · intro i h1 h2 c' hc'
                    by_cases hlt : i.val < n + 1
                    · rw [hnone i h1 hlt] at hc'; cases hc'
                    · have heq : i = iCur := Fin.ext (by omega)
                      subst heq
                      change findRowViolation (T iPrev) (T iCur) = some c' at hc'
                      rw [hcur] at hc'
                      injection hc' with hcc
                      omega
                  · intro i _ h2 hmi _ _
                    omega
                · rintro ⟨hm1, hm2, hmv, _, _⟩
                  have heq : m = iCur := by
                    by_contra hne
                    have hlt : m.val < n + 1 := by
                      have : m.val ≠ n + 1 := fun h => hne (Fin.ext h)
                      omega
                    rw [hnone m hm1 hlt] at hmv
                    cases hmv
                  subst heq
                  change findRowViolation (T iPrev) (T iCur) = some jm at hmv
                  rw [hcur] at hmv
                  injection hmv with hcc
                  exact ⟨rfl, hcc⟩
            | some p =>
                rcases p with ⟨m', jm'⟩
                have hp := (ih.2 m' jm').mp hprev
                dsimp only
                split_ifs with hle
                · simp only [Option.some.injEq, Prod.mk.injEq]
                  constructor
                  · rintro ⟨rfl, rfl⟩
                    refine ⟨by omega, by omega, hcur, ?_, ?_⟩
                    · intro i h1 h2 c' hc'
                      by_cases hlt : i.val < n + 1
                      · have := hp.2.2.2.1 i h1 hlt c' hc'
                        omega
                      · have heq : i = iCur := Fin.ext (by omega)
                        subst heq
                        change findRowViolation (T iPrev) (T iCur) = some c' at hc'
                        rw [hcur] at hc'
                        injection hc' with hcc
                        omega
                    · intro i _ h2 hmi _ _
                      omega
                  · rintro ⟨hm1, hm2, hmv, hmin, hgt⟩
                    have hcm : jm ≤ c := hmin iCur (by omega) (by omega) c hcur
                    by_cases hlt : m.val < n + 1
                    · have hjm' : jm' ≤ jm := hp.2.2.2.1 m hm1 hlt jm hmv
                      have hlt2 : jm < c := hgt iCur (by omega) (by omega)
                        (by omega) c hcur
                      omega
                    · have heq : m = iCur := Fin.ext (by omega)
                      subst heq
                      change findRowViolation (T iPrev) (T iCur) = some jm at hmv
                      rw [hcur] at hmv
                      injection hmv with hcc
                      exact ⟨rfl, hcc⟩
                · simp only [Option.some.injEq, Prod.mk.injEq]
                  constructor
                  · rintro ⟨rfl, rfl⟩
                    refine ⟨hp.1, by omega, hp.2.2.1, ?_, ?_⟩
                    · intro i h1 h2 c' hc'
                      by_cases hlt : i.val < n + 1
                      · exact hp.2.2.2.1 i h1 hlt c' hc'
                      · have heq : i = iCur := Fin.ext (by omega)
                        subst heq
                        change findRowViolation (T iPrev) (T iCur) = some c' at hc'
                        rw [hcur] at hc'
                        injection hc' with hcc
                        omega
                    · intro i h1 h2 hmi c' hc'
                      by_cases hlt : i.val < n + 1
                      · exact hp.2.2.2.2 i h1 hlt hmi c' hc'
                      · have heq : i = iCur := Fin.ext (by omega)
                        subst heq
                        change findRowViolation (T iPrev) (T iCur) = some c' at hc'
                        rw [hcur] at hc'
                        injection hc' with hcc
                        omega
                  · rintro ⟨hm1, hm2, hmv, hmin, hgt⟩
                    have hmlt : m.val < n + 1 := by
                      by_contra hge
                      have heq : m = iCur := Fin.ext (by omega)
                      subst heq
                      change findRowViolation (T iPrev) (T iCur) = some jm at hmv
                      rw [hcur] at hmv
                      injection hmv with hcc
                      subst hcc
                      have := hmin m' hp.1 (by omega) jm' hp.2.2.1
                      omega
                    have hjm1 : jm' ≤ jm := hp.2.2.2.1 m hm1 hmlt jm hmv
                    have hjm2 : jm ≤ jm' := hmin m' hp.1 (by omega) jm' hp.2.2.1
                    have hjeq : jm' = jm := by omega
                    have hmeq : m' = m := by
                      by_contra hne
                      by_cases h1 : m'.val < m.val
                      · have := hp.2.2.2.2 m hm1 hmlt h1 jm hmv
                        omega
                      · have h2 : m.val < m'.val := by
                          have : m'.val ≠ m.val := fun h => hne (Fin.ext h)
                          omega
                        have := hgt m' hp.1 (by omega) h2 jm' hp.2.2.1
                        omega
                    exact ⟨hmeq, hjeq⟩

private theorem findSpot_none_iff {d : ℕ} (T : Fin d → List ℕ) :
    findSpot T = none ↔ IsSupertableau T := by
  rw [findSpot, (findSpotAux_spec T d (Nat.le_refl d)).1]
  constructor
  · intro h i hi
    exact (findRowViolation_none_iff _ _).mp (h i hi i.isLt)
  · intro h i hi _
    exact (findRowViolation_none_iff _ _).mpr (h i hi)

private theorem findSpot_some_iff {d : ℕ} (T : Fin d → List ℕ) (m : Fin d) (jm : ℕ) :
    findSpot T = some (m, jm) ↔
      1 ≤ m.val ∧
      findRowViolation (T ⟨m.val - 1, by omega⟩) (T m) = some jm ∧
      (∀ i : Fin d, (h1 : 1 ≤ i.val) → ∀ c,
        findRowViolation (T ⟨i.val - 1, by omega⟩) (T i) = some c → jm ≤ c) ∧
      (∀ i : Fin d, (h1 : 1 ≤ i.val) → m.val < i.val → ∀ c,
        findRowViolation (T ⟨i.val - 1, by omega⟩) (T i) = some c → jm < c) := by
  rw [findSpot, (findSpotAux_spec T d (Nat.le_refl d)).2 m jm]
  constructor
  · rintro ⟨h1, _, hv, hmin, hgt⟩
    exact ⟨h1, hv, fun i hi => hmin i hi i.isLt, fun i hi => hgt i hi i.isLt⟩
  · rintro ⟨h1, hv, hmin, hgt⟩
    exact ⟨h1, m.isLt, hv, fun i hi _ => hmin i hi, fun i hi _ => hgt i hi⟩

private def flipTab {d : ℕ} (T : Fin d → List ℕ) (m : Fin d) (hm : 1 ≤ m.val) (jm : ℕ) :
    Fin d → List ℕ :=
  let mPrev : Fin d := ⟨m.val - 1, by omega⟩
  fun i =>
    if i = mPrev then (T mPrev).take jm ++ (T m).drop (jm + 1)
    else if i = m then (T m).take (jm + 1) ++ (T mPrev).drop jm
    else T i

private def innerDomain {d : ℕ} (μ : Fin d → ℕ) (r w : ℕ) :
    Finset (Σ _ : Equiv.Perm (Fin d), Fin d → List ℕ) :=
  (Finset.univ.filter (IsValidShifted μ)).sigma fun σ => stFinset (shiftedNat μ σ) r w

private def innerInv {d : ℕ} (x : Σ _ : Equiv.Perm (Fin d), Fin d → List ℕ) :
    Σ _ : Equiv.Perm (Fin d), Fin d → List ℕ :=
  match h : findSpot x.2 with
  | none => x
  | some (m, jm) =>
      have hm : 1 ≤ m.val := ((findSpot_some_iff x.2 m jm).mp h).1
      ⟨Equiv.swap ⟨m.val - 1, by omega⟩ m * x.1, flipTab x.2 m hm jm⟩

private theorem innerInv_of_none {d : ℕ} (σ : Equiv.Perm (Fin d)) (T : Fin d → List ℕ)
    (h : findSpot T = none) :
    innerInv (⟨σ, T⟩ : Σ _ : Equiv.Perm (Fin d), Fin d → List ℕ) = ⟨σ, T⟩ := by
  unfold innerInv
  split
  · rfl
  · next m jm h' =>
      rw [h] at h'
      cases h'

private theorem innerInv_of_some {d : ℕ} (σ : Equiv.Perm (Fin d)) (T : Fin d → List ℕ)
    (m : Fin d) (jm : ℕ) (h : findSpot T = some (m, jm)) :
    have hm : 1 ≤ m.val := ((findSpot_some_iff T m jm).mp h).1
    innerInv (⟨σ, T⟩ : Σ _ : Equiv.Perm (Fin d), Fin d → List ℕ) =
      ⟨Equiv.swap ⟨m.val - 1, by omega⟩ m * σ, flipTab T m hm jm⟩ := by
  intro hm
  unfold innerInv
  split
  · next h' =>
      rw [h] at h'
      cases h'
  · next m' jm' h' =>
      rw [h] at h'
      injection h' with hp
      injection hp with hmeq hjeq
      subst hmeq; subst hjeq
      rfl

private theorem shiftedPart_swap {d : ℕ} (μ : Fin d → ℕ) (σ : Equiv.Perm (Fin d))
    (m : Fin d) (hm : 1 ≤ m.val) :
    let mPrev : Fin d := ⟨m.val - 1, by omega⟩
    let σ' := Equiv.swap mPrev m * σ
    shiftedPart μ σ' mPrev = shiftedPart μ σ m - 1 ∧
    shiftedPart μ σ' m = shiftedPart μ σ mPrev + 1 ∧
    ∀ i : Fin d, i ≠ mPrev → i ≠ m → shiftedPart μ σ' i = shiftedPart μ σ i := by
  intro mPrev σ'
  have hinv_eq : σ'⁻¹ = σ⁻¹ * Equiv.swap mPrev m := by
    simp [σ', mul_inv_rev]
  refine ⟨?_, ?_, ?_⟩
  · simp only [shiftedPart, hinv_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_left, mPrev]
    have hsub : ((m.val - 1 : ℕ) : ℤ) = (m.val : ℤ) - 1 := by omega
    omega
  · simp only [shiftedPart, hinv_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_right, mPrev]
    have hsub : ((m.val - 1 : ℕ) : ℤ) = (m.val : ℤ) - 1 := by omega
    omega
  · intro i hi1 hi2
    simp only [shiftedPart, hinv_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi1 hi2]

private theorem jm_le_prev_len {rPrev rCurr : List ℕ} {jm : ℕ}
    (hv : findRowViolation rPrev rCurr = some jm) :
    jm ≤ rPrev.length := by
  have hspec := (findRowViolation_some_iff rPrev rCurr jm).mp hv
  by_cases h0 : jm = 0
  · omega
  · have hlt := (hspec.2.2 (jm - 1) (by omega)).1
    omega

private theorem flipTab_preserves_validRows {d : ℕ} {T : Fin d → List ℕ}
    (hrows : ∀ i : Fin d, IsValidRow (T i))
    {m : Fin d} (hm : 1 ≤ m.val) {jm : ℕ}
    (hv : findRowViolation (T ⟨m.val - 1, by omega⟩) (T m) = some jm) :
    ∀ i : Fin d, IsValidRow (flipTab T m hm jm i) := by
  let mPrev : Fin d := ⟨m.val - 1, by omega⟩
  have hspec := (findRowViolation_some_iff (T mPrev) (T m) jm).mp hv
  have hjm_le : jm ≤ (T mPrev).length := jm_le_prev_len hv
  intro i
  simp only [flipTab]
  split_ifs with h1 h2
  · refine isValidRow_append (isValidRow_take (hrows mPrev) jm)
      (isValidRow_drop (hrows m) (jm + 1)) ?_
    intro hl1 hl2
    simp only [List.length_take, List.length_drop] at hl1 hl2 ⊢
    have hjm_pos : 0 < jm := by omega
    have hmin_eq : min jm (T mPrev).length = jm := Nat.min_eq_left hjm_le
    have hprev := (hspec.2.2 (jm - 1) (by omega)).2
    have hprev_len : jm - 1 < (T mPrev).length := by omega
    have hcur_len : jm - 1 < (T m).length := by omega
    rw [getD_eq_getElem hprev_len, getD_eq_getElem hcur_len] at hprev
    have hstep1 := hrows m (jm - 1) (by omega)
    have hstep2 := hrows m jm (by omega)
    have hidx : jm - 1 + 1 = jm := by omega
    simp only [hidx] at hstep1
    have hget1 : ((T mPrev).take jm)[min jm (T mPrev).length - 1]'(by rw [List.length_take]; omega) = (T mPrev)[jm - 1] := by
      simp [hmin_eq]
    have hget2 : ((T m).drop (jm + 1))[0]'(by simp; omega) = (T m)[jm + 1] := by
      simp
    rw [hget1, hget2]
    omega
  · refine isValidRow_append (isValidRow_take (hrows m) (jm + 1))
      (isValidRow_drop (hrows mPrev) jm) ?_
    intro hl1 hl2
    simp only [List.length_take, List.length_drop] at hl1 hl2 ⊢
    change 0 < (T mPrev).length - jm at hl2
    have hjm_lt_prev : jm < (T mPrev).length := by omega
    have hmin_eq : min (jm + 1) (T m).length = jm + 1 := Nat.min_eq_left (by omega)
    have hget1 : ((T m).take (jm + 1))[min (jm + 1) (T m).length - 1]'(by rw [List.length_take]; omega) = (T m)[jm] := by
      simp [hmin_eq]
    have hget2 : ((T mPrev).drop jm)[0]'(by simp; omega) = (T mPrev)[jm] := by
      simp
    rw [hget1, hget2]
    rcases hspec.2.1 with hge | hle
    · omega
    · rw [getD_eq_getElem hjm_lt_prev, getD_eq_getElem hspec.1] at hle
      exact hle
  · exact hrows i

private theorem sum_update_two {d : ℕ} (f g : Fin d → ℕ) (a b : Fin d) (hab : a ≠ b)
    (hother : ∀ i : Fin d, i ≠ a → i ≠ b → g i = f i)
    (hpair : g a + g b = f a + f b) :
    ∑ i : Fin d, g i = ∑ i : Fin d, f i := by
  have h1 : ∑ i : Fin d, g i = g a + g b + ∑ i ∈ (Finset.univ.erase a).erase b, g i := by
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ a)]
    rw [← Finset.add_sum_erase (Finset.univ.erase a) g (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    omega
  have h2 : ∑ i : Fin d, f i = f a + f b + ∑ i ∈ (Finset.univ.erase a).erase b, f i := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)]
    rw [← Finset.add_sum_erase (Finset.univ.erase a) f (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    omega
  have h3 : ∑ i ∈ (Finset.univ.erase a).erase b, g i = ∑ i ∈ (Finset.univ.erase a).erase b, f i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_erase] at hi
    exact hother i hi.2.1 hi.1
  omega

private theorem flipTab_preserves_counts {d : ℕ} (T : Fin d → List ℕ)
    (m : Fin d) (hm : 1 ≤ m.val) (jm : ℕ) :
    tabRedCount (flipTab T m hm jm) = tabRedCount T ∧
    tabWeight (flipTab T m hm jm) = tabWeight T := by
  let mPrev : Fin d := ⟨m.val - 1, by omega⟩
  have hne : mPrev ≠ m := by
    intro h
    have := congrArg Fin.val h
    simp only [mPrev] at this
    omega
  have hprev_eq : flipTab T m hm jm mPrev = (T mPrev).take jm ++ (T m).drop (jm + 1) := by
    simp [flipTab, mPrev]
  have hcur_eq : flipTab T m hm jm m = (T m).take (jm + 1) ++ (T mPrev).drop jm := by
    simp [flipTab, mPrev, hne.symm]
  have hother : ∀ i : Fin d, i ≠ mPrev → i ≠ m → flipTab T m hm jm i = T i := by
    intro i h1 h2
    simp [flipTab, mPrev, h1, h2]
  constructor
  · refine sum_update_two (fun i => rowRedCount (T i)) (fun i => rowRedCount (flipTab T m hm jm i))
      mPrev m hne (fun i h1 h2 => by rw [hother i h1 h2]) ?_
    rw [hprev_eq, hcur_eq, rowRedCount_append, rowRedCount_append]
    have hsplit1 : rowRedCount (T mPrev) =
        rowRedCount ((T mPrev).take jm) + rowRedCount ((T mPrev).drop jm) := by
      rw [← rowRedCount_append, List.take_append_drop]
    have hsplit2 : rowRedCount (T m) =
        rowRedCount ((T m).take (jm + 1)) + rowRedCount ((T m).drop (jm + 1)) := by
      rw [← rowRedCount_append, List.take_append_drop]
    omega
  · refine sum_update_two (fun i => rowWeight (T i)) (fun i => rowWeight (flipTab T m hm jm i))
      mPrev m hne (fun i h1 h2 => by rw [hother i h1 h2]) ?_
    rw [hprev_eq, hcur_eq, rowWeight_append, rowWeight_append]
    have hsplit1 : rowWeight (T mPrev) =
        rowWeight ((T mPrev).take jm) + rowWeight ((T mPrev).drop jm) := by
      rw [← rowWeight_append, List.take_append_drop]
    have hsplit2 : rowWeight (T m) =
        rowWeight ((T m).take (jm + 1)) + rowWeight ((T m).drop (jm + 1)) := by
      rw [← rowWeight_append, List.take_append_drop]
    omega

private theorem flipTab_findSpot {d : ℕ} {T : Fin d → List ℕ}
    (hrows : ∀ i : Fin d, IsValidRow (T i))
    {m : Fin d} {jm : ℕ} (hspot : findSpot T = some (m, jm)) :
    let hm : 1 ≤ m.val := ((findSpot_some_iff T m jm).mp hspot).1
    findSpot (flipTab T m hm jm) = some (m, jm) := by
  have hsp := (findSpot_some_iff T m jm).mp hspot
  rcases hsp with ⟨hm, hmv, hmin, hgt⟩
  let mPrev : Fin d := ⟨m.val - 1, by omega⟩
  have hne : mPrev ≠ m := by
    intro h
    have := congrArg Fin.val h
    simp only [mPrev] at this
    omega
  have hmv_spec := (findRowViolation_some_iff (T mPrev) (T m) jm).mp hmv
  have hjm_le : jm ≤ (T mPrev).length := jm_le_prev_len hmv
  let T' := flipTab T m hm jm
  have hT'_prev : T' mPrev = (T mPrev).take jm ++ (T m).drop (jm + 1) := by
    simp [T', flipTab, mPrev]
  have hT'_cur : T' m = (T m).take (jm + 1) ++ (T mPrev).drop jm := by
    simp [T', flipTab, mPrev, hne.symm]
  have hT'_prev_len : (T' mPrev).length = (T m).length - 1 := by
    rw [hT'_prev, List.length_append, List.length_take, List.length_drop]
    omega
  have hT'_cur_len : (T' m).length = (T mPrev).length + 1 := by
    rw [hT'_cur, List.length_append, List.length_take, List.length_drop]
    omega
  have hT'_prev_lt : ∀ c < jm, (T' mPrev).getD c 0 = (T mPrev).getD c 0 := by
    intro c hc
    have hc1 : c < (T mPrev).length := by omega
    have hc2 : c < ((T mPrev).take jm).length := by simp [List.length_take]; omega
    have hc3 : c < (T' mPrev).length := by rw [hT'_prev, List.length_append]; omega
    rw [getD_eq_getElem hc3, getD_eq_getElem hc1]
    simp only [hT'_prev, List.getElem_append_left hc2, List.getElem_take]
  have hT'_cur_le : ∀ c ≤ jm, (T' m).getD c 0 = (T m).getD c 0 := by
    intro c hc
    have hc1 : c < (T m).length := by omega
    have hc2 : c < ((T m).take (jm + 1)).length := by simp [List.length_take]; omega
    have hc3 : c < (T' m).length := by rw [hT'_cur, List.length_append]; omega
    rw [getD_eq_getElem hc3, getD_eq_getElem hc1]
    simp only [hT'_cur, List.getElem_append_left hc2, List.getElem_take]
  have hmv' : findRowViolation (T' mPrev) (T' m) = some jm := by
    rw [findRowViolation_some_iff]
    refine ⟨by omega, ?_, ?_⟩
    · by_cases hlen : jm + 1 < (T m).length
      · right
        have hc1 : jm < (T' mPrev).length := by omega
        have hc2 : jm < (T' m).length := by omega
        have hcur_eq : (T' m)[jm] = (T m)[jm] := by
          have hc_take : jm < ((T m).take (jm + 1)).length := by simp [List.length_take]; omega
          simp only [hT'_cur, List.getElem_append_left hc_take, List.getElem_take]
        have hprev_eq : (T' mPrev)[jm] = (T m)[jm + 1] := by
          have htake_len : ((T mPrev).take jm).length = jm := by
            rw [List.length_take]; omega
          simp only [hT'_prev, List.getElem_append_right (by omega : ((T mPrev).take jm).length ≤ jm),
            htake_len, Nat.sub_self, List.getElem_drop, add_zero]
        rw [getD_eq_getElem hc1, getD_eq_getElem hc2, hprev_eq, hcur_eq]
        exact hrows m jm hlen
      · left
        omega
    · intro c hc
      have horig := hmv_spec.2.2 c hc
      refine ⟨by omega, ?_⟩
      rw [hT'_prev_lt c hc, hT'_cur_le c (by omega)]
      exact horig.2
  rw [findSpot_some_iff]
  refine ⟨hm, hmv', ?_, ?_⟩
  · intro i hi c hc
    let iPrev : Fin d := ⟨i.val - 1, by omega⟩
    have hc_spec := (findRowViolation_some_iff (T' iPrev) (T' i) c).mp hc
    by_contra hlt
    have hclt : c < jm := by omega
    have hclen_orig : c < (T i).length := by
      by_cases him : i = m
      · subst him; omega
      · by_cases hip : i = mPrev
        · subst hip; omega
        · have heq : T' i = T i := by simp [T', flipTab, mPrev, him, hip]
          rw [← heq]; exact hc_spec.1
    have hcur_eq : (T' i).getD c 0 = (T i).getD c 0 := by
      by_cases him : i = m
      · subst him; exact hT'_cur_le c (by omega)
      · by_cases hip : i = mPrev
        · subst hip; exact hT'_prev_lt c hclt
        · have heq : T' i = T i := by simp [T', flipTab, mPrev, him, hip]
          rw [heq]
    have hbad_orig : isColBadAt (T iPrev) (T i) c = true := by
      rw [isColBadAt_iff_true (T iPrev) (T i) c hclen_orig]
      rcases hc_spec.2.1 with hge | hle
      · by_cases hp1 : iPrev = m
        · rw [hp1] at hge
          omega
        · by_cases hp2 : iPrev = mPrev
          · rw [hp2] at hge
            omega
          · have heq : T' iPrev = T iPrev := by simp [T', flipTab, mPrev, hp1, hp2]
            rw [← heq]
            left; exact hge
      · right
        have hprev_eq : (T' iPrev).getD c 0 = (T iPrev).getD c 0 := by
          by_cases hp1 : iPrev = m
          · rw [hp1]; exact hT'_cur_le c (by omega)
          · by_cases hp2 : iPrev = mPrev
            · rw [hp2]; exact hT'_prev_lt c hclt
            · have heq : T' iPrev = T iPrev := by simp [T', flipTab, mPrev, hp1, hp2]
              rw [heq]
        rw [← hprev_eq, ← hcur_eq]
        exact hle
    cases hfv : findRowViolation (T iPrev) (T i) with
    | none =>
        have hno := (findRowViolationAux_spec (T iPrev) (T i) (T i).length (Nat.le_refl _)).1.mp hfv
        have := hno c hclen_orig
        rw [hbad_orig] at this
        cases this
    | some c0 =>
        have hc0_min := hmin i hi c0 hfv
        have hc0_spec := (findRowViolationAux_spec (T iPrev) (T i) (T i).length (Nat.le_refl _)).2 c0 |>.mp hfv
        have := hc0_spec.2.2 c (by omega)
        rw [hbad_orig] at this
        cases this
  · intro i hi hmi c hc
    let iPrev : Fin d := ⟨i.val - 1, by omega⟩
    have hc_spec := (findRowViolation_some_iff (T' iPrev) (T' i) c).mp hc
    by_contra hle_jm
    have hcle : c ≤ jm := by omega
    have hi_ne_m : i ≠ m := by intro h; subst h; omega
    have hi_ne_mPrev : i ≠ mPrev := by
      intro h
      have := congrArg Fin.val h
      simp only [mPrev] at this
      omega
    have hTi_eq : T' i = T i := by simp [T', flipTab, mPrev, hi_ne_m, hi_ne_mPrev]
    have hiPrev_ne_mPrev : iPrev ≠ mPrev := by
      intro h
      have := congrArg Fin.val h
      simp only [iPrev, mPrev] at this
      omega
    have hclen : c < (T i).length := by rw [← hTi_eq]; exact hc_spec.1
    have hbad_orig : isColBadAt (T iPrev) (T i) c = true := by
      rw [isColBadAt_iff_true (T iPrev) (T i) c hclen]
      rcases hc_spec.2.1 with hge | hle
      · by_cases hp1 : iPrev = m
        · rw [hp1] at hge
          omega
        · have heq : T' iPrev = T iPrev := by simp [T', flipTab, mPrev, hp1, hiPrev_ne_mPrev]
          rw [← heq]
          left; exact hge
      · right
        have hprev_eq : (T' iPrev).getD c 0 = (T iPrev).getD c 0 := by
          by_cases hp1 : iPrev = m
          · rw [hp1]; exact hT'_cur_le c hcle
          · have heq : T' iPrev = T iPrev := by simp [T', flipTab, mPrev, hp1, hiPrev_ne_mPrev]
            rw [heq]
        rw [← hprev_eq, ← hTi_eq]
        exact hle
    cases hfv : findRowViolation (T iPrev) (T i) with
    | none =>
        have hno := (findRowViolationAux_spec (T iPrev) (T i) (T i).length (Nat.le_refl _)).1.mp hfv
        have := hno c hclen
        rw [hbad_orig] at this
        cases this
    | some c0 =>
        have hc0_gt := hgt i hi hmi c0 hfv
        have hc0_spec := (findRowViolationAux_spec (T iPrev) (T i) (T i).length (Nat.le_refl _)).2 c0 |>.mp hfv
        have := hc0_spec.2.2 c (by omega)
        rw [hbad_orig] at this
        cases this

private theorem flipTab_involutive {d : ℕ} (T : Fin d → List ℕ)
    (m : Fin d) (hm : 1 ≤ m.val) (jm : ℕ)
    (h1 : jm ≤ (T ⟨m.val - 1, by omega⟩).length) (h2 : jm < (T m).length) :
    flipTab (flipTab T m hm jm) m hm jm = T := by
  let mPrev : Fin d := ⟨m.val - 1, by omega⟩
  have h1' : jm ≤ (T mPrev).length := h1
  have hne : mPrev ≠ m := by
    intro h
    have := congrArg Fin.val h
    simp only [mPrev] at this
    omega
  have hprev : flipTab T m hm jm mPrev = (T mPrev).take jm ++ (T m).drop (jm + 1) := by
    simp [flipTab, mPrev]
  have hcur : flipTab T m hm jm m = (T m).take (jm + 1) ++ (T mPrev).drop jm := by
    simp [flipTab, mPrev, hne.symm]
  funext i
  by_cases ha : i = mPrev
  · rw [ha]
    have houter : flipTab (flipTab T m hm jm) m hm jm mPrev =
        (flipTab T m hm jm mPrev).take jm ++ (flipTab T m hm jm m).drop (jm + 1) := by
      simp [flipTab, mPrev]
    rw [houter, hprev, hcur]
    have htake1 : ((T mPrev).take jm ++ (T m).drop (jm + 1)).take jm = (T mPrev).take jm := by
      rw [List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take, Nat.min_self]
    have hdrop1 : ((T m).take (jm + 1) ++ (T mPrev).drop jm).drop (jm + 1) = (T mPrev).drop jm := by
      rw [List.drop_append_of_le_length (by rw [List.length_take]; omega)]
      simp
    rw [htake1, hdrop1, List.take_append_drop]
  · by_cases hb : i = m
    · rw [hb]
      have houter : flipTab (flipTab T m hm jm) m hm jm m =
          (flipTab T m hm jm m).take (jm + 1) ++ (flipTab T m hm jm mPrev).drop jm := by
        simp [flipTab, mPrev, hne.symm]
      rw [houter, hprev, hcur]
      have htake2 : ((T m).take (jm + 1) ++ (T mPrev).drop jm).take (jm + 1) = (T m).take (jm + 1) := by
        rw [List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take, Nat.min_self]
      have hdrop2 : ((T mPrev).take jm ++ (T m).drop (jm + 1)).drop jm = (T m).drop (jm + 1) := by
        rw [List.drop_append_of_le_length (by rw [List.length_take]; omega)]
        simp
      rw [htake2, hdrop2, List.take_append_drop]
    · simp [flipTab, mPrev, ha, hb]

private theorem innerInv_mem {d : ℕ} (μ : Fin d → ℕ) (r w : ℕ)
    (x : Σ _ : Equiv.Perm (Fin d), Fin d → List ℕ) (hx : x ∈ innerDomain μ r w) :
    innerInv x ∈ innerDomain μ r w := by
  rcases x with ⟨σ, T⟩
  simp only [innerDomain, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rcases hx with ⟨hvalid, hst⟩
  rw [mem_stFinset_iff] at hst
  rcases hst with ⟨hrows, hred, hwt⟩
  cases hspot : findSpot T with
  | none =>
      rw [innerInv_of_none σ T hspot]
      simp only [innerDomain, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hvalid, (mem_stFinset_iff _ _ _ _).mpr ⟨hrows, hred, hwt⟩⟩
  | some p =>
      rcases p with ⟨m, jm⟩
      rw [innerInv_of_some σ T m jm hspot]
      have hsp := (findSpot_some_iff T m jm).mp hspot
      have hm : 1 ≤ m.val := hsp.1
      let mPrev : Fin d := ⟨m.val - 1, by omega⟩
      have hne : mPrev ≠ m := by
        intro h; have := congrArg Fin.val h; simp only [mPrev] at this; omega
      have hmv_spec := (findRowViolation_some_iff (T mPrev) (T m) jm).mp hsp.2.1
      have hjm_le : jm ≤ (T mPrev).length := jm_le_prev_len hsp.2.1
      have hjm_lt : jm < (T m).length := hmv_spec.1
      have hsw := shiftedPart_swap μ σ m hm
      have hvm : 0 ≤ shiftedPart μ σ m := hvalid m
      have hvp : 0 ≤ shiftedPart μ σ ⟨m.val - 1, by omega⟩ := hvalid mPrev
      have hmlen : (T m).length = (shiftedPart μ σ m).toNat := (hrows m).1
      have hplen : (T mPrev).length = (shiftedPart μ σ ⟨m.val - 1, by omega⟩).toNat := (hrows mPrev).1
      have hvalid' : IsValidShifted μ (Equiv.swap mPrev m * σ) := by
        intro i
        by_cases h1 : i = mPrev
        · rw [h1, hsw.1]
          omega
        · by_cases h2 : i = m
          · rw [h2, hsw.2.1]
            omega
          · rw [hsw.2.2 i h1 h2]
            exact hvalid i
      simp only [innerDomain, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hvalid', (mem_stFinset_iff _ _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
      · intro i
        refine ⟨?_, flipTab_preserves_validRows (fun j => (hrows j).2) hm hsp.2.1 i⟩
        by_cases h1 : i = mPrev
        · rw [h1]
          have hfp : flipTab T m hm jm mPrev = (T mPrev).take jm ++ (T m).drop (jm + 1) := by
            simp [flipTab, mPrev]
          rw [hfp, List.length_append, List.length_take, List.length_drop, shiftedNat, hsw.1]
          omega
        · by_cases h2 : i = m
          · rw [h2]
            have hfc : flipTab T m hm jm m = (T m).take (jm + 1) ++ (T mPrev).drop jm := by
              simp [flipTab, mPrev, hne.symm]
            rw [hfc, List.length_append, List.length_take, List.length_drop, shiftedNat, hsw.2.1]
            omega
          · have hfo : flipTab T m hm jm i = T i := by simp [flipTab, mPrev, h1, h2]
            rw [hfo, shiftedNat, hsw.2.2 i h1 h2]
            exact (hrows i).1
      · rw [(flipTab_preserves_counts T m hm jm).1, hred]
      · rw [(flipTab_preserves_counts T m hm jm).2, hwt]

private theorem innerInv_involutive {d : ℕ} (μ : Fin d → ℕ) (r w : ℕ)
    (x : Σ _ : Equiv.Perm (Fin d), Fin d → List ℕ) (hx : x ∈ innerDomain μ r w) :
    innerInv (innerInv x) = x := by
  rcases x with ⟨σ, T⟩
  simp only [innerDomain, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rcases hx with ⟨_, hst⟩
  rw [mem_stFinset_iff] at hst
  rcases hst with ⟨hrows, _, _⟩
  cases hspot : findSpot T with
  | none =>
      rw [innerInv_of_none σ T hspot, innerInv_of_none σ T hspot]
  | some p =>
      rcases p with ⟨m, jm⟩
      have hsp := (findSpot_some_iff T m jm).mp hspot
      have hm : 1 ≤ m.val := hsp.1
      have hmv_spec := (findRowViolation_some_iff (T ⟨m.val - 1, by omega⟩) (T m) jm).mp hsp.2.1
      have hjm_le : jm ≤ (T ⟨m.val - 1, by omega⟩).length := jm_le_prev_len hsp.2.1
      have hspot' : findSpot (flipTab T m hm jm) = some (m, jm) :=
        flipTab_findSpot (fun i => (hrows i).2) hspot
      rw [innerInv_of_some σ T m jm hspot, innerInv_of_some _ _ m jm hspot']
      refine Sigma.ext ?_ (heq_of_eq ?_)
      · simp [← mul_assoc]
      · exact flipTab_involutive T m hm jm hjm_le hmv_spec.1

private theorem innerInv_neg_sign {d : ℕ}
    (x : Σ _ : Equiv.Perm (Fin d), Fin d → List ℕ) (hne : innerInv x ≠ x) :
    (Equiv.Perm.sign (innerInv x).1 : ℤ) = - (Equiv.Perm.sign x.1 : ℤ) := by
  rcases x with ⟨σ, T⟩
  cases hspot : findSpot T with
  | none =>
      exact absurd (innerInv_of_none σ T hspot) hne
  | some p =>
      rcases p with ⟨m, jm⟩
      have hm : 1 ≤ m.val := ((findSpot_some_iff T m jm).mp hspot).1
      rw [innerInv_of_some σ T m jm hspot]
      have hne_idx : (⟨m.val - 1, by omega⟩ : Fin d) ≠ m := by
        intro h
        have hval : m.val - 1 = m.val := congrArg Fin.val h
        omega
      simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne_idx]

private theorem innerInv_fixed_iff {d : ℕ}
    (x : Σ _ : Equiv.Perm (Fin d), Fin d → List ℕ) :
    innerInv x = x ↔ IsSupertableau x.2 := by
  rcases x with ⟨σ, T⟩
  cases hspot : findSpot T with
  | none =>
      rw [innerInv_of_none σ T hspot]
      simp only [true_iff]
      exact (findSpot_none_iff T).mp hspot
  | some p =>
      rcases p with ⟨m, jm⟩
      have hm : 1 ≤ m.val := ((findSpot_some_iff T m jm).mp hspot).1
      rw [innerInv_of_some σ T m jm hspot]
      constructor
      · intro heq
        have hfst : Equiv.swap (⟨m.val - 1, by omega⟩ : Fin d) m * σ = σ := congrArg Sigma.fst heq
        have h2 : Equiv.swap (⟨m.val - 1, by omega⟩ : Fin d) m = 1 :=
          mul_right_cancel (b := σ) (by simpa using hfst)
        have h3 := Equiv.ext_iff.mp h2 m
        simp only [Equiv.swap_apply_right, Equiv.Perm.one_apply] at h3
        have h4 : m.val - 1 = m.val := congrArg Fin.val h3
        omega
      · intro hspt
        have hnone := (findSpot_none_iff T).mpr hspt
        rw [hnone] at hspot
        cases hspot

private theorem perm_eq_one_of_strictMono {d : ℕ} (τ : Equiv.Perm (Fin d))
    (hmono : ∀ i j : Fin d, i < j → τ i < τ j) : τ = 1 := by
  have hle : ∀ i : Fin d, i.val ≤ (τ i).val := by
    intro i
    rcases i with ⟨v, hv⟩
    induction v with
    | zero => exact Nat.zero_le _
    | succ v ih =>
        have hlt := hmono ⟨v, by omega⟩ ⟨v + 1, hv⟩ (by simp [Fin.lt_def])
        have hprev : v ≤ (τ ⟨v, by omega⟩).val := ih (by omega)
        have hlt' : (τ ⟨v, by omega⟩).val < (τ ⟨v + 1, hv⟩).val := hlt
        dsimp only
        omega
  have hge : ∀ i : Fin d, (τ i).val ≤ i.val := by
    intro i
    have hsum : ∑ j : Fin d, (τ j).val = ∑ j : Fin d, j.val :=
      Equiv.sum_comp τ (fun j : Fin d => j.val)
    by_contra hgt
    have hlt_i : i.val < (τ i).val := by omega
    have hlt_sum : ∑ j : Fin d, j.val < ∑ j : Fin d, (τ j).val :=
      sum_lt_sum_nat Finset.univ (fun j : Fin d => j.val) (fun j : Fin d => (τ j).val)
        (fun j _ => hle j) i (Finset.mem_univ i) hlt_i
    omega
  ext i
  exact Nat.le_antisymm (hge i) (hle i)

private theorem supertableau_forces_perm_one {d : ℕ} {μ : Fin d → ℕ} (hμ : IsPartition μ)
    {σ : Equiv.Perm (Fin d)} (hvalid : IsValidShifted μ σ) {r w : ℕ}
    {T : Fin d → List ℕ} (hst : T ∈ stFinset (shiftedNat μ σ) r w) (hspt : IsSupertableau T) :
    σ = 1 := by
  have hrows := ((mem_stFinset_iff _ _ _ _).mp hst).1
  have hstep : ∀ (k : ℕ) (hk : k + 1 < d),
      shiftedPart μ σ ⟨k + 1, hk⟩ ≤ shiftedPart μ σ ⟨k, by omega⟩ := by
    intro k hk
    have hcol := hspt ⟨k + 1, hk⟩ (by simp)
    have hlen1 := (hrows ⟨k + 1, hk⟩).1
    have hlen0 := (hrows ⟨k, by omega⟩).1
    have hcol_len : (T ⟨k + 1, hk⟩).length ≤ (T ⟨k, by omega⟩).length := hcol.1
    rw [hlen1, hlen0] at hcol_len
    unfold shiftedNat at hcol_len
    have hv1 := hvalid ⟨k + 1, hk⟩
    have hv0 := hvalid ⟨k, by omega⟩
    omega
  have hdec_nat : ∀ (a t : ℕ) (ha : a < d) (hat : a + t < d),
      shiftedPart μ σ ⟨a + t, hat⟩ ≤ shiftedPart μ σ ⟨a, ha⟩ := by
    intro a t ha hat
    induction t with
    | zero => exact le_refl _
    | succ t ih =>
        have h1 := hstep (a + t) (by omega)
        have h2 := ih (by omega)
        exact le_trans h1 h2
  have hdec : ∀ i j : Fin d, i ≤ j → shiftedPart μ σ j ≤ shiftedPart μ σ i := by
    intro i j hij
    rcases i with ⟨a, ha⟩
    rcases j with ⟨b, hb⟩
    have hab : a ≤ b := hij
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact hdec_nat a t ha hb
  have hmono : ∀ i j : Fin d, i < j → σ⁻¹ i < σ⁻¹ j := by
    intro i j hij
    have hle := hdec i j (le_of_lt hij)
    simp only [shiftedPart] at hle
    have hij_val : (i.val : ℤ) < (j.val : ℤ) := by exact_mod_cast hij
    by_contra hnot
    have hge : σ⁻¹ j ≤ σ⁻¹ i := not_lt.mp hnot
    have hμle : μ (σ⁻¹ i) ≤ μ (σ⁻¹ j) := hμ (σ⁻¹ j) (σ⁻¹ i) hge
    have hval_le : ((σ⁻¹ j).val : ℤ) ≤ ((σ⁻¹ i).val : ℤ) := by exact_mod_cast hge
    omega
  have hinv_one : σ⁻¹ = 1 := perm_eq_one_of_strictMono σ⁻¹ hmono
  calc
    σ = (σ⁻¹)⁻¹ := (inv_inv σ).symm
    _ = (1 : Equiv.Perm (Fin d))⁻¹ := by rw [hinv_one]
    _ = 1 := inv_one

private theorem shiftedNat_one {d : ℕ} (μ : Fin d → ℕ) : shiftedNat μ 1 = μ := by
  funext i
  simp [shiftedNat, shiftedPart]

private theorem innerAltSum_eq_spt_card {d : ℕ} (μ : Fin d → ℕ) (hμ : IsPartition μ) (r w : ℕ) :
    innerAltSum μ r w = ((sptFinset μ r w).card : ℤ) := by
  have hsum_eq : innerAltSum μ r w =
      ∑ x ∈ innerDomain μ r w, (Equiv.Perm.sign x.1 : ℤ) := by
    unfold innerAltSum innerDomain
    rw [sum_sigma_int, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum_eq]
  rw [sum_sign_reversing_involution (innerDomain μ r w) innerInv
    (fun x => (Equiv.Perm.sign x.1 : ℤ))
    (innerInv_mem μ r w) (innerInv_involutive μ r w)
    (fun x _ hne => innerInv_neg_sign x hne)]
  have hcard :
      ∑ x ∈ (innerDomain μ r w).filter (fun x => innerInv x = x),
        (Equiv.Perm.sign x.1 : ℤ) =
      ∑ _x ∈ sptFinset μ r w, (1 : ℤ) := by
    refine Finset.sum_nbij (fun x => x.2) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      rcases x with ⟨σ, T⟩
      have hspt := (innerInv_fixed_iff ⟨σ, T⟩).mp hx.2
      simp only [innerDomain, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hσ : σ = 1 := supertableau_forces_perm_one hμ hx.1.1 hx.1.2 hspt
      subst hσ
      rw [shiftedNat_one] at hx
      exact Finset.mem_filter.mpr ⟨hx.1.2, hspt⟩
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      rcases a with ⟨σ₁, T₁⟩
      rcases b with ⟨σ₂, T₂⟩
      dsimp at hab
      subst hab
      have hs1 := (innerInv_fixed_iff ⟨σ₁, T₁⟩).mp ha.2
      have hs2 := (innerInv_fixed_iff ⟨σ₂, T₁⟩).mp hb.2
      simp only [innerDomain, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hσ1 : σ₁ = 1 := supertableau_forces_perm_one hμ ha.1.1 ha.1.2 hs1
      have hσ2 : σ₂ = 1 := supertableau_forces_perm_one hμ hb.1.1 hb.1.2 hs2
      subst hσ1; subst hσ2
      rfl
    · intro T hT
      rw [Finset.mem_coe, sptFinset, Finset.mem_filter] at hT
      refine ⟨⟨1, T⟩, Finset.mem_coe.mpr ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨?_, (innerInv_fixed_iff ⟨1, T⟩).mpr hT.2⟩
      simp only [innerDomain, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i => by simp [shiftedPart], ?_⟩
      rw [shiftedNat_one]
      exact hT.1
    · intro x hx
      rw [Finset.mem_filter] at hx
      rcases x with ⟨σ, T⟩
      have hspt := (innerInv_fixed_iff ⟨σ, T⟩).mp hx.2
      simp only [innerDomain, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hσ : σ = 1 := supertableau_forces_perm_one hμ hx.1.1 hx.1.2 hspt
      subst hσ
      simp
  rw [hcard, Finset.sum_const, nsmul_eq_mul, mul_one]

-- ============================================================================
-- Section 4: Outer sign-reversing involution & witness bijection
-- ============================================================================

private def lastFin {d : ℕ} (hd : 0 < d) : Fin d :=
  ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩

private theorem getLastD_eq_getElem {row : List ℕ} (hne : row ≠ []) :
    row.getLastD 0 = row[row.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one) := by
  cases row with
  | nil => exact absurd rfl hne
  | cons a tl =>
      induction tl generalizing a with
      | nil => simp [List.getLastD]
      | cons b tl ih =>
          simpa [List.getLastD] using ih b

private theorem mem_row_le_last {row : List ℕ} (hv : IsValidRow row) (hne : row ≠ [])
    {e : ℕ} (he : e ∈ row) : e ≤ row.getLastD 0 := by
  rw [getLastD_eq_getElem hne]
  rcases List.getElem_of_mem he with ⟨c, hc, rfl⟩
  exact isValidRow_mono hv (by omega) (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one)

private theorem rowWeight_set {row : List ℕ} {idx val : ℕ} (hidx : idx < row.length) :
    rowWeight (row.set idx val) + entryVal (row[idx]) = rowWeight row + entryVal val := by
  induction row generalizing idx with
  | nil => simp at hidx
  | cons a tl ih =>
      cases idx with
      | zero =>
          simp [rowWeight]
          omega
      | succ idx' =>
          simp only [List.set_cons_succ, rowWeight, List.map_cons, List.sum_cons,
            List.getElem_cons_succ]
          have h := ih (by simp at hidx; omega)
          unfold rowWeight at h
          omega

private theorem rowRedCount_set {row : List ℕ} {idx val : ℕ} (hidx : idx < row.length) :
    rowRedCount (row.set idx val) + (if isRed (row[idx]) then 1 else 0) =
      rowRedCount row + (if isRed val then 1 else 0) := by
  induction row generalizing idx with
  | nil => simp at hidx
  | cons a tl ih =>
      cases idx with
      | zero =>
          simp only [List.set_cons_zero, rowRedCount, List.countP_cons, List.getElem_cons_zero]
          omega
      | succ idx' =>
          simp only [List.set_cons_succ, rowRedCount, List.countP_cons, List.getElem_cons_succ]
          have h := ih (by simp at hidx; omega)
          unfold rowRedCount at h
          by_cases ha : isRed a = true
          · simp only [ha, ite_true]
            omega
          · simp only [ha]
            omega

private theorem rowRedCount_pos_of_mem {row : List ℕ} {e : ℕ} (he : e ∈ row) (hred : e % 2 = 1) :
    1 ≤ rowRedCount row := by
  unfold rowRedCount
  have : 0 < row.countP isRed := List.countP_pos_iff.mpr ⟨e, he, by simp [isRed, hred]⟩
  omega

private theorem tabRedCount_pos_of_row {d : ℕ} (T : Fin d → List ℕ) (i : Fin d)
    (h : 1 ≤ rowRedCount (T i)) : 1 ≤ tabRedCount T := by
  have hle : rowRedCount (T i) ≤ tabRedCount T :=
    single_le_sum_nat Finset.univ (fun j => rowRedCount (T j)) i (Finset.mem_univ i)
  omega

private theorem updateLast_counts {d : ℕ} (hd : 0 < d) (T : Fin d → List ℕ) (row' : List ℕ) :
    tabWeight (fun i => if i = lastFin hd then row' else T i) + rowWeight (T (lastFin hd)) =
      tabWeight T + rowWeight row' ∧
    tabRedCount (fun i => if i = lastFin hd then row' else T i) + rowRedCount (T (lastFin hd)) =
      tabRedCount T + rowRedCount row' := by
  let T' : Fin d → List ℕ := fun i => if i = lastFin hd then row' else T i
  have hw1 := (Finset.add_sum_erase Finset.univ (fun i => rowWeight (T' i)) (Finset.mem_univ (lastFin hd))).symm
  have hw2 := (Finset.add_sum_erase Finset.univ (fun i => rowWeight (T i)) (Finset.mem_univ (lastFin hd))).symm
  have hweq : ∑ i ∈ Finset.univ.erase (lastFin hd), rowWeight (T' i) =
      ∑ i ∈ Finset.univ.erase (lastFin hd), rowWeight (T i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [T', Finset.ne_of_mem_erase hi]
  have hr1 := (Finset.add_sum_erase Finset.univ (fun i => rowRedCount (T' i)) (Finset.mem_univ (lastFin hd))).symm
  have hr2 := (Finset.add_sum_erase Finset.univ (fun i => rowRedCount (T i)) (Finset.mem_univ (lastFin hd))).symm
  have hreq : ∑ i ∈ Finset.univ.erase (lastFin hd), rowRedCount (T' i) =
      ∑ i ∈ Finset.univ.erase (lastFin hd), rowRedCount (T i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [T', Finset.ne_of_mem_erase hi]
  have hTl : T' (lastFin hd) = row' := by simp [T']
  change tabWeight T' + rowWeight (T (lastFin hd)) = tabWeight T + rowWeight row' ∧
    tabRedCount T' + rowRedCount (T (lastFin hd)) = tabRedCount T + rowRedCount row'
  unfold tabWeight tabRedCount
  rw [hw1, hw2, hweq, hr1, hr2, hreq, hTl]
  omega

private theorem lastEntry_ge_two_of_blue {d : ℕ} (hd : 0 < d) {μ : Fin d → ℕ}
    (hμ : IsPosPartition μ) {r w : ℕ} (hw : 1 ≤ w) {T : Fin d → List ℕ}
    (hT : T ∈ sptFinset μ r w) :
    (T (lastFin hd)) ≠ [] ∧
    ((T (lastFin hd)).getLastD 0 % 2 = 0 → 2 ≤ (T (lastFin hd)).getLastD 0) := by
  rw [sptFinset, Finset.mem_filter, mem_stFinset_iff] at hT
  rcases hT with ⟨⟨hrows, _, hwt⟩, hspt⟩
  have hlen : (T (lastFin hd)).length = μ (lastFin hd) := (hrows (lastFin hd)).1
  have hpos : 1 ≤ (T (lastFin hd)).length := by rw [hlen]; exact hμ.2 (lastFin hd)
  have hne : T (lastFin hd) ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine ⟨hne, fun heven => ?_⟩
  by_cases hd1 : d = 1
  · by_contra hlt
    have he0 : (T (lastFin hd)).getLastD 0 = 0 := by omega
    have hzero : rowWeight (T (lastFin hd)) = 0 := by
      have hall : ∀ e ∈ T (lastFin hd), entryVal e = 0 := by
        intro e he
        have hle := mem_row_le_last (hrows (lastFin hd)).2 hne he
        rw [he0] at hle
        simp [entryVal]
        omega
      unfold rowWeight
      exact List.sum_eq_zero (fun x hx => by
        rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
        exact hall e he)
    have htab0 : tabWeight T = 0 := by
      unfold tabWeight
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : i = lastFin hd := Fin.ext (by simp [lastFin]; omega)
      rw [hi, hzero]
    omega
  · have hge2 : 1 ≤ (lastFin hd).val := by simp [lastFin]; omega
    have hcol := hspt (lastFin hd) hge2
    have hc_lt : (T (lastFin hd)).length - 1 < (T (lastFin hd)).length := by omega
    have hlt := hcol.2 ⟨(T (lastFin hd)).length - 1, hc_lt⟩
    rw [getLastD_eq_getElem hne] at heven ⊢
    simp only [heven, add_zero] at hlt
    omega

private theorem idxOf_le_of_getElem :
    ∀ (row : List ℕ) (c : ℕ) (hc : c < row.length), row.idxOf row[c] ≤ c
  | [], _, hc => by simp at hc
  | a :: tl, 0, _ => by simp
  | a :: tl, c + 1, hc => by
      simp only [List.getElem_cons_succ, List.idxOf_cons]
      have hc' : c < tl.length := by simp at hc; omega
      cases (a == tl[c]'hc')
      · simp only [cond_false]
        have ih := idxOf_le_of_getElem tl c hc'
        omega
      · simp only [cond_true]
        exact Nat.zero_le _

private theorem idxOf_valid_spec {row : List ℕ} (hv : IsValidRow row) {e : ℕ} (he : e ∈ row) :
    row.idxOf e < row.length ∧ row[row.idxOf e]'(List.idxOf_lt_length_of_mem he) = e ∧
    ∀ (c : ℕ) (hc : c < row.idxOf e), row[c]'(Nat.lt_trans hc (List.idxOf_lt_length_of_mem he)) < e := by
  have hlt : row.idxOf e < row.length := List.idxOf_lt_length_of_mem he
  have hget : row[row.idxOf e]'hlt = e := List.getElem_idxOf hlt
  refine ⟨hlt, hget, fun c hc => ?_⟩
  have hle : row[c] ≤ row[row.idxOf e] := isValidRow_mono hv (le_of_lt hc) hlt
  rw [hget] at hle
  have hne : row[c] ≠ e := by
    intro heq
    have hmin : row.idxOf e ≤ c := by
      have h1 := idxOf_le_of_getElem row c (Nat.lt_trans hc hlt)
      simpa [heq] using h1
    omega
  omega

private theorem unique_odd_in_validRow {row : List ℕ} (hv : IsValidRow row)
    {c₁ c₂ : ℕ} (h₁ : c₁ < row.length) (h₂ : c₂ < row.length)
    (heq : row[c₁] = row[c₂]) (hodd : row[c₁] % 2 = 1) : c₁ = c₂ := by
  by_contra hne
  by_cases hlt : c₁ < c₂
  · have h := isValidRow_le_of_lt hv hlt h₂
    omega
  · have hlt2 : c₂ < c₁ := by omega
    have h := isValidRow_le_of_lt hv hlt2 h₁
    omega

private theorem set_preserves_isColValid {rPrev rCurr : List ℕ} (hcol : IsColValid rPrev rCurr)
    {idx val : ℕ} (hidx : idx < rCurr.length)
    (hnew : rCurr[idx] + rCurr[idx] % 2 ≤ val + val % 2) :
    IsColValid rPrev (rCurr.set idx val) := by
  refine ⟨by rw [List.length_set]; exact hcol.1, fun c => ?_⟩
  rcases c with ⟨cv, hcv⟩
  have hclt : cv < rCurr.length := by rwa [List.length_set] at hcv
  by_cases heq : cv = idx
  · subst heq
    have h1 := hcol.2 ⟨cv, hclt⟩
    dsimp only at h1
    simp only [List.getElem_set_self]
    omega
  · have h1 := hcol.2 ⟨cv, hclt⟩
    simp only [List.getElem_set_ne (Ne.symm heq)]
    exact h1

private theorem set_preserves_isValidRow {row : List ℕ} (hv : IsValidRow row)
    {idx val : ℕ} (hidx : idx < row.length)
    (hleft : ∀ hpos : 0 < idx, row[idx - 1] + row[idx - 1] % 2 ≤ val)
    (hright : ∀ hlt : idx + 1 < row.length, val + val % 2 ≤ row[idx + 1]) :
    IsValidRow (row.set idx val) := by
  intro c hc
  have hc' : c + 1 < row.length := by rwa [List.length_set] at hc
  by_cases h1 : c = idx
  · subst h1
    simp only [List.getElem_set_self, List.getElem_set_ne (by omega : c ≠ c + 1)]
    exact hright hc'
  · by_cases h2 : c + 1 = idx
    · have hpos : 0 < idx := by omega
      have hc_eq : c = idx - 1 := by omega
      simp only [List.getElem_set_ne (Ne.symm h1), h2, List.getElem_set_self]
      simpa [hc_eq] using hleft hpos
    · simp only [List.getElem_set_ne (Ne.symm h1), List.getElem_set_ne (Ne.symm h2)]
      exact hv c hc'

private def outerDomain {d : ℕ} (μ : Fin d → ℕ) (k ℓ : ℕ) :
    Finset (Σ _ : ℕ, Fin d → List ℕ) :=
  (Finset.range (ℓ + 1)).sigma fun j => sptFinset μ (ℓ - j) (k + 1 + j)

private def stepUpRow (row : List ℕ) : List ℕ :=
  if row.getLastD 0 % 2 = 1 then
    row.set (row.length - 1) (row.getLastD 0 + 1)
  else
    row.set (row.idxOf (row.getLastD 0 - 1)) (row.getLastD 0)

private def stepDownRow (row : List ℕ) : List ℕ :=
  row.set (row.idxOf (row.getLastD 0)) (row.getLastD 0 - 1)

private def outerInv {d : ℕ} (hd : 0 < d) (x : Σ _ : ℕ, Fin d → List ℕ) :
    Σ _ : ℕ, Fin d → List ℕ :=
  let row := x.2 (lastFin hd)
  let e := row.getLastD 0
  if e % 2 = 1 ∨ (e % 2 = 0 ∧ 2 ≤ e ∧ (e - 1) ∈ row) then
    ⟨x.1 + 1, fun i => if i = lastFin hd then stepUpRow row else x.2 i⟩
  else if x.1 = 0 then
    x
  else
    ⟨x.1 - 1, fun i => if i = lastFin hd then stepDownRow row else x.2 i⟩

private theorem outerInv_of_wit {d : ℕ} (hd : 0 < d) (j : ℕ) (T : Fin d → List ℕ)
    (hwit : (T (lastFin hd)).getLastD 0 % 2 = 1 ∨
      ((T (lastFin hd)).getLastD 0 % 2 = 0 ∧ 2 ≤ (T (lastFin hd)).getLastD 0 ∧
        ((T (lastFin hd)).getLastD 0 - 1) ∈ T (lastFin hd))) :
    outerInv hd ⟨j, T⟩ = ⟨j + 1, fun i => if i = lastFin hd then stepUpRow (T (lastFin hd)) else T i⟩ := by
  simp only [outerInv, hwit, ite_true]

private theorem outerInv_of_not_wit_zero {d : ℕ} (hd : 0 < d) (T : Fin d → List ℕ)
    (hnot : ¬ ((T (lastFin hd)).getLastD 0 % 2 = 1 ∨
      ((T (lastFin hd)).getLastD 0 % 2 = 0 ∧ 2 ≤ (T (lastFin hd)).getLastD 0 ∧
        ((T (lastFin hd)).getLastD 0 - 1) ∈ T (lastFin hd)))) :
    outerInv hd ⟨0, T⟩ = ⟨0, T⟩ := by
  simp only [outerInv, hnot, ite_false, ite_true]

private theorem outerInv_of_not_wit_pos {d : ℕ} (hd : 0 < d) (j : ℕ) (T : Fin d → List ℕ)
    (hnot : ¬ ((T (lastFin hd)).getLastD 0 % 2 = 1 ∨
      ((T (lastFin hd)).getLastD 0 % 2 = 0 ∧ 2 ≤ (T (lastFin hd)).getLastD 0 ∧
        ((T (lastFin hd)).getLastD 0 - 1) ∈ T (lastFin hd))))
    (hj : j ≠ 0) :
    outerInv hd ⟨j, T⟩ = ⟨j - 1, fun i => if i = lastFin hd then stepDownRow (T (lastFin hd)) else T i⟩ := by
  simp only [outerInv, hnot, hj, ite_false]

private theorem stepUpRow_spec {row : List ℕ} (hv : IsValidRow row) (hne : row ≠ [])
    (hwit : row.getLastD 0 % 2 = 1 ∨
      (row.getLastD 0 % 2 = 0 ∧ 2 ≤ row.getLastD 0 ∧ (row.getLastD 0 - 1) ∈ row)) :
    (stepUpRow row).length = row.length ∧
    IsValidRow (stepUpRow row) ∧
    rowWeight (stepUpRow row) = rowWeight row + 1 ∧
    rowRedCount (stepUpRow row) + 1 = rowRedCount row ∧
    1 ≤ rowRedCount row ∧
    (stepUpRow row).getLastD 0 % 2 = 0 ∧
    2 ≤ (stepUpRow row).getLastD 0 ∧
    ((stepUpRow row).getLastD 0 - 1) ∉ stepUpRow row ∧
    stepDownRow (stepUpRow row) = row ∧
    ∀ (rPrev : List ℕ), IsColValid rPrev row → IsColValid rPrev (stepUpRow row) := by
  have hpos : 0 < row.length := List.length_pos_of_ne_nil hne
  have hlast_idx : row.length - 1 < row.length := Nat.sub_lt hpos Nat.zero_lt_one
  have he_get : row.getLastD 0 = row[row.length - 1]'hlast_idx := getLastD_eq_getElem hne
  have he_mem : row.getLastD 0 ∈ row := he_get ▸ List.getElem_mem hlast_idx
  rcases hwit with hodd | ⟨heven, hge2, hmem_pred⟩
  · have hrow'_eq : stepUpRow row = row.set (row.length - 1) (row.getLastD 0 + 1) := by
      unfold stepUpRow; rw [if_pos hodd]
    have hlen' : (stepUpRow row).length = row.length := by rw [hrow'_eq, List.length_set]
    have hne' : stepUpRow row ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hval' : IsValidRow (stepUpRow row) := by
      rw [hrow'_eq]
      refine set_preserves_isValidRow hv hlast_idx ?_ (fun hlt => by omega)
      intro hpos2
      have h1 := hv (row.length - 2) (by omega)
      have heq1 : row.length - 1 - 1 = row.length - 2 := by omega
      have heq2 : row.length - 2 + 1 = row.length - 1 := by omega
      simp only [heq1]
      simp only [heq2] at h1
      rw [← he_get] at h1
      omega
    have hwt' : rowWeight (stepUpRow row) = rowWeight row + 1 := by
      have hw := rowWeight_set (row := row) (idx := row.length - 1) (val := row.getLastD 0 + 1) hlast_idx
      rw [← hrow'_eq, ← he_get] at hw
      simp only [entryVal] at hw
      omega
    have hred_pos : 1 ≤ rowRedCount row := rowRedCount_pos_of_mem he_mem hodd
    have hred' : rowRedCount (stepUpRow row) + 1 = rowRedCount row := by
      have hr := rowRedCount_set (row := row) (idx := row.length - 1) (val := row.getLastD 0 + 1) hlast_idx
      rw [← hrow'_eq, ← he_get] at hr
      have h1 : isRed (row.getLastD 0) = true := by simp only [isRed, beq_iff_eq]; omega
      have h2 : isRed (row.getLastD 0 + 1) = false := by simp only [isRed, beq_eq_false_iff_ne]; omega
      simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false] at hr
      omega
    have hlast' : (stepUpRow row).getLastD 0 = row.getLastD 0 + 1 := by
      rw [getLastD_eq_getElem hne']
      simp only [hrow'_eq, List.length_set, List.getElem_set_self]
    have hnotmem' : row.getLastD 0 ∉ stepUpRow row := by
      intro hm
      rcases List.getElem_of_mem hm with ⟨c, hc, hce⟩
      have hc' : c < row.length := by rwa [hlen'] at hc
      by_cases hcl : c = row.length - 1
      · subst hcl
        simp only [hrow'_eq, List.getElem_set_self] at hce
        omega
      · simp only [hrow'_eq, List.getElem_set_ne (Ne.symm hcl)] at hce
        have hlt := isValidRow_le_of_lt hv (by omega : c < row.length - 1) hlast_idx
        rw [← he_get, hce] at hlt
        omega
    have hidx' : (stepUpRow row).idxOf (row.getLastD 0 + 1) = row.length - 1 := by
      have hmem' : row.getLastD 0 + 1 ∈ stepUpRow row :=
        hlast' ▸ (getLastD_eq_getElem hne' ▸ List.getElem_mem _)
      have hsp' := idxOf_valid_spec hval' hmem'
      by_contra hne_idx
      have hlt : (stepUpRow row).idxOf (row.getLastD 0 + 1) < row.length - 1 := by omega
      have hlt_r : (stepUpRow row).idxOf (row.getLastD 0 + 1) < row.length := by omega
      have hget : (stepUpRow row)[(stepUpRow row).idxOf (row.getLastD 0 + 1)]'hsp'.1 =
          row.getLastD 0 + 1 := hsp'.2.1
      have hget_orig : row[(stepUpRow row).idxOf (row.getLastD 0 + 1)]'hlt_r = row.getLastD 0 + 1 := by
        have heq_elem : ∀ (k : ℕ) (hk1 : k < (stepUpRow row).length) (hk2 : k < row.length),
            row.length - 1 ≠ k → (stepUpRow row)[k]'hk1 = row[k]'hk2 := fun k hk1 hk2 hne => by
          simp only [hrow'_eq, List.getElem_set_ne hne]
        rw [← heq_elem _ hsp'.1 hlt_r (by omega), hget]
      have hle := mem_row_le_last hv hne (hget_orig ▸ List.getElem_mem hlt_r)
      omega
    have hdown' : stepDownRow (stepUpRow row) = row := by
      unfold stepDownRow
      rw [hlast', hidx', Nat.add_sub_cancel, hrow'_eq, List.set_set, he_get]
      exact List.set_getElem_self hlast_idx
    refine ⟨hlen', hval', hwt', hred', hred_pos, by rw [hlast']; omega, by rw [hlast']; omega,
      by rw [hlast', Nat.add_sub_cancel]; exact hnotmem', hdown', fun rPrev hcol => ?_⟩
    rw [hrow'_eq]
    refine set_preserves_isColValid hcol hlast_idx ?_
    rw [← he_get]
    omega
  · have hnotodd : ¬ (row.getLastD 0 % 2 = 1) := by omega
    have hrow'_eq : stepUpRow row = row.set (row.idxOf (row.getLastD 0 - 1)) (row.getLastD 0) := by
      unfold stepUpRow; rw [if_neg hnotodd]
    have hsp := idxOf_valid_spec hv hmem_pred
    have hidx : row.idxOf (row.getLastD 0 - 1) < row.length := hsp.1
    have hget : row[row.idxOf (row.getLastD 0 - 1)]'hidx = row.getLastD 0 - 1 := hsp.2.1
    have hidx_ne_last : row.idxOf (row.getLastD 0 - 1) ≠ row.length - 1 := by
      intro heq
      have h1 : row[row.idxOf (row.getLastD 0 - 1)]'hidx = row.getLastD 0 := by
        simp only [heq]; exact he_get.symm
      omega
    have hlen' : (stepUpRow row).length = row.length := by rw [hrow'_eq, List.length_set]
    have hne' : stepUpRow row ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hval' : IsValidRow (stepUpRow row) := by
      rw [hrow'_eq]
      refine set_preserves_isValidRow hv hidx ?_ ?_
      · intro hpos2
        have h1 := hv (row.idxOf (row.getLastD 0 - 1) - 1) (by omega)
        have hsub : row.idxOf (row.getLastD 0 - 1) - 1 + 1 = row.idxOf (row.getLastD 0 - 1) := by omega
        simp only [hsub, hget] at h1
        omega
      · intro hlt
        have h1 := hv (row.idxOf (row.getLastD 0 - 1)) hlt
        rw [hget] at h1
        omega
    have hwt' : rowWeight (stepUpRow row) = rowWeight row + 1 := by
      have hw := rowWeight_set (row := row) (idx := row.idxOf (row.getLastD 0 - 1))
        (val := row.getLastD 0) hidx
      rw [← hrow'_eq, hget] at hw
      simp only [entryVal] at hw
      omega
    have hred_pos : 1 ≤ rowRedCount row := rowRedCount_pos_of_mem hmem_pred (by omega)
    have hred' : rowRedCount (stepUpRow row) + 1 = rowRedCount row := by
      have hr := rowRedCount_set (row := row) (idx := row.idxOf (row.getLastD 0 - 1))
        (val := row.getLastD 0) hidx
      rw [← hrow'_eq, hget] at hr
      have h1 : isRed (row.getLastD 0 - 1) = true := by simp only [isRed, beq_iff_eq]; omega
      have h2 : isRed (row.getLastD 0) = false := by simp only [isRed, beq_eq_false_iff_ne]; omega
      simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false] at hr
      omega
    have hlast' : (stepUpRow row).getLastD 0 = row.getLastD 0 := by
      rw [getLastD_eq_getElem hne']
      simp only [hrow'_eq, List.length_set, List.getElem_set_ne hidx_ne_last, ← he_get]
    have hnotmem' : row.getLastD 0 - 1 ∉ stepUpRow row := by
      intro hm
      rcases List.getElem_of_mem hm with ⟨c, hc, hce⟩
      have hc' : c < row.length := by rwa [hlen'] at hc
      by_cases hci : c = row.idxOf (row.getLastD 0 - 1)
      · subst hci
        simp only [hrow'_eq, List.getElem_set_self] at hce
        omega
      · have hce' : row[c]'hc' = row.getLastD 0 - 1 := by
          rw [← hce]
          simp only [hrow'_eq, List.getElem_set_ne (Ne.symm hci)]
        have huniq := unique_odd_in_validRow hv hc' hidx (by rw [hce', hget]) (by rw [hce']; omega)
        exact hci huniq
    have hidx' : (stepUpRow row).idxOf (row.getLastD 0) = row.idxOf (row.getLastD 0 - 1) := by
      have hmem' : row.getLastD 0 ∈ stepUpRow row :=
        hlast' ▸ (getLastD_eq_getElem hne' ▸ List.getElem_mem _)
      have hsp' := idxOf_valid_spec hval' hmem'
      by_contra hne_idx
      by_cases hlt : (stepUpRow row).idxOf (row.getLastD 0) < row.idxOf (row.getLastD 0 - 1)
      · have hget' : (stepUpRow row)[(stepUpRow row).idxOf (row.getLastD 0)]'hsp'.1 = row.getLastD 0 :=
          hsp'.2.1
        have hlt_r : (stepUpRow row).idxOf (row.getLastD 0) < row.length := by omega
        have hget_orig : row[(stepUpRow row).idxOf (row.getLastD 0)]'hlt_r = row.getLastD 0 := by
          have heq_elem : ∀ (k : ℕ) (hk1 : k < (stepUpRow row).length) (hk2 : k < row.length),
              row.idxOf (row.getLastD 0 - 1) ≠ k → (stepUpRow row)[k]'hk1 = row[k]'hk2 := fun k hk1 hk2 hne => by
            simp only [hrow'_eq, List.getElem_set_ne hne]
          rw [← heq_elem _ hsp'.1 hlt_r (by omega), hget']
        have hlt2 := hsp.2.2 ((stepUpRow row).idxOf (row.getLastD 0)) hlt
        omega
      · have hlt2 : row.idxOf (row.getLastD 0 - 1) < (stepUpRow row).idxOf (row.getLastD 0) := by omega
        have hlt3 := hsp'.2.2 (row.idxOf (row.getLastD 0 - 1)) hlt2
        simp only [hrow'_eq, List.getElem_set_self] at hlt3
        omega
    have hdown' : stepDownRow (stepUpRow row) = row := by
      unfold stepDownRow
      rw [hlast', hidx', hrow'_eq, List.set_set]
      have hval_eq : row.getLastD 0 - 1 = row[row.idxOf (row.getLastD 0 - 1)]'hidx := hget.symm
      conv_lhs => arg 3; rw [hval_eq]
      exact List.set_getElem_self hidx
    refine ⟨hlen', hval', hwt', hred', hred_pos, by rw [hlast']; exact heven,
      by rw [hlast']; exact hge2, by rw [hlast']; exact hnotmem', hdown', fun rPrev hcol => ?_⟩
    rw [hrow'_eq]
    refine set_preserves_isColValid hcol hidx ?_
    rw [hget]
    omega

private theorem stepDownRow_spec {row : List ℕ} (hv : IsValidRow row) (hne : row ≠ [])
    (heven : row.getLastD 0 % 2 = 0) (hge2 : 2 ≤ row.getLastD 0)
    (hnotmem : row.getLastD 0 - 1 ∉ row) :
    (stepDownRow row).length = row.length ∧
    IsValidRow (stepDownRow row) ∧
    rowWeight (stepDownRow row) + 1 = rowWeight row ∧
    rowRedCount (stepDownRow row) = rowRedCount row + 1 ∧
    ((stepDownRow row).getLastD 0 % 2 = 1 ∨
      ((stepDownRow row).getLastD 0 % 2 = 0 ∧ 2 ≤ (stepDownRow row).getLastD 0 ∧
        ((stepDownRow row).getLastD 0 - 1) ∈ stepDownRow row)) ∧
    stepUpRow (stepDownRow row) = row ∧
    ∀ (rPrev : List ℕ), IsColValid rPrev row → IsColValid rPrev (stepDownRow row) := by
  have hpos : 0 < row.length := List.length_pos_of_ne_nil hne
  have hlast_idx : row.length - 1 < row.length := Nat.sub_lt hpos Nat.zero_lt_one
  have he_get : row.getLastD 0 = row[row.length - 1]'hlast_idx := getLastD_eq_getElem hne
  have he_mem : row.getLastD 0 ∈ row := he_get ▸ List.getElem_mem hlast_idx
  have hsp := idxOf_valid_spec hv he_mem
  have hidx : row.idxOf (row.getLastD 0) < row.length := hsp.1
  have hget : row[row.idxOf (row.getLastD 0)]'hidx = row.getLastD 0 := hsp.2.1
  have hlen' : (stepDownRow row).length = row.length := by simp [stepDownRow, List.length_set]
  have hne' : stepDownRow row ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hval' : IsValidRow (stepDownRow row) := by
    unfold stepDownRow
    refine set_preserves_isValidRow hv hidx ?_ ?_
    · intro hpos2
      have hlt := hsp.2.2 (row.idxOf (row.getLastD 0) - 1) (by omega)
      have hne1 : row[row.idxOf (row.getLastD 0) - 1]'(by omega) ≠ row.getLastD 0 - 1 :=
        fun heq => hnotmem (heq ▸ List.getElem_mem _)
      omega
    · intro hlt
      have hmono : row[row.idxOf (row.getLastD 0)]'hidx ≤ row[row.idxOf (row.getLastD 0) + 1]'hlt :=
        isValidRow_mono hv (by omega) hlt
      rw [hget] at hmono
      omega
  have hwt' : rowWeight (stepDownRow row) + 1 = rowWeight row := by
    have hw := rowWeight_set (row := row) (idx := row.idxOf (row.getLastD 0))
      (val := row.getLastD 0 - 1) hidx
    rw [hget] at hw
    simp only [entryVal] at hw
    change rowWeight (stepDownRow row) + row.getLastD 0 / 2 =
      rowWeight row + (row.getLastD 0 - 1) / 2 at hw
    omega
  have hred' : rowRedCount (stepDownRow row) = rowRedCount row + 1 := by
    have hr := rowRedCount_set (row := row) (idx := row.idxOf (row.getLastD 0))
      (val := row.getLastD 0 - 1) hidx
    rw [hget] at hr
    have h1 : isRed (row.getLastD 0) = false := by simp only [isRed, beq_eq_false_iff_ne]; omega
    have h2 : isRed (row.getLastD 0 - 1) = true := by simp only [isRed, beq_iff_eq]; omega
    simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false] at hr
    change rowRedCount (stepDownRow row) + 0 = rowRedCount row + 1 at hr
    omega
  have hwit_and_up :
      ((stepDownRow row).getLastD 0 % 2 = 1 ∨
        ((stepDownRow row).getLastD 0 % 2 = 0 ∧ 2 ≤ (stepDownRow row).getLastD 0 ∧
          ((stepDownRow row).getLastD 0 - 1) ∈ stepDownRow row)) ∧
      stepUpRow (stepDownRow row) = row := by
    by_cases hlast : row.idxOf (row.getLastD 0) = row.length - 1
    · have hlast' : (stepDownRow row).getLastD 0 = row.getLastD 0 - 1 := by
        rw [getLastD_eq_getElem hne']
        simp only [stepDownRow, List.length_set, hlast, List.getElem_set_self]
      have hodd' : (stepDownRow row).getLastD 0 % 2 = 1 := by rw [hlast']; omega
      refine ⟨Or.inl hodd', ?_⟩
      unfold stepUpRow
      rw [if_pos hodd', hlast', hlen']
      unfold stepDownRow
      rw [hlast, List.set_set]
      have hadd : row.getLastD 0 - 1 + 1 = row.getLastD 0 := by omega
      rw [hadd, he_get]
      exact List.set_getElem_self hlast_idx
    · have hlast' : (stepDownRow row).getLastD 0 = row.getLastD 0 := by
        rw [getLastD_eq_getElem hne']
        simp only [stepDownRow, List.length_set, List.getElem_set_ne hlast, ← he_get]
      have hidx' : row.idxOf (row.getLastD 0) < (stepDownRow row).length := by rw [hlen']; exact hidx
      have hget_new : (stepDownRow row)[row.idxOf (row.getLastD 0)]'hidx' = row.getLastD 0 - 1 := by
        simp only [stepDownRow, List.getElem_set_self]
      have hmem' : row.getLastD 0 - 1 ∈ stepDownRow row := hget_new ▸ List.getElem_mem hidx'
      have hidx_pred : (stepDownRow row).idxOf (row.getLastD 0 - 1) = row.idxOf (row.getLastD 0) := by
        have hsp' := idxOf_valid_spec hval' hmem'
        exact unique_odd_in_validRow hval' hsp'.1 hidx'
          (by rw [hsp'.2.1, hget_new]) (by rw [hsp'.2.1]; omega)
      have hnotodd' : ¬ ((stepDownRow row).getLastD 0 % 2 = 1) := by rw [hlast']; omega
      refine ⟨Or.inr ⟨by rw [hlast']; exact heven, by rw [hlast']; exact hge2,
        by rw [hlast']; exact hmem'⟩, ?_⟩
      unfold stepUpRow
      rw [if_neg hnotodd', hlast', hidx_pred]
      unfold stepDownRow
      rw [List.set_set]
      have hval_eq : row.getLastD 0 = row[row.idxOf (row.getLastD 0)]'hidx := hget.symm
      conv_lhs => arg 3; rw [hval_eq]
      exact List.set_getElem_self hidx
  refine ⟨hlen', hval', hwt', hred', hwit_and_up.1, hwit_and_up.2, fun rPrev hcol => ?_⟩
  unfold stepDownRow
  refine set_preserves_isColValid hcol hidx ?_
  rw [hget]
  omega

private theorem outerInv_mem {d : ℕ} (hd : 0 < d) {μ : Fin d → ℕ} (hμ : IsPosPartition μ)
    (k ℓ : ℕ) (x : Σ _ : ℕ, Fin d → List ℕ) (hx : x ∈ outerDomain μ k ℓ) :
    outerInv hd x ∈ outerDomain μ k ℓ := by
  rcases x with ⟨j, T⟩
  simp only [outerDomain, Finset.mem_sigma, Finset.mem_range] at hx
  rcases hx with ⟨hj, hT⟩
  have hge2 := lastEntry_ge_two_of_blue hd hμ (by omega) hT
  rw [sptFinset, Finset.mem_filter, mem_stFinset_iff] at hT
  rcases hT with ⟨⟨hrows, hred, hwt⟩, hspt⟩
  by_cases hwit : (T (lastFin hd)).getLastD 0 % 2 = 1 ∨
      ((T (lastFin hd)).getLastD 0 % 2 = 0 ∧ 2 ≤ (T (lastFin hd)).getLastD 0 ∧
        ((T (lastFin hd)).getLastD 0 - 1) ∈ T (lastFin hd))
  · rw [outerInv_of_wit hd j T hwit]
    have hsp := stepUpRow_spec (hrows (lastFin hd)).2 hge2.1 hwit
    have hred_pos : 1 ≤ tabRedCount T := tabRedCount_pos_of_row T (lastFin hd) hsp.2.2.2.2.1
    simp only [outerDomain, Finset.mem_sigma, Finset.mem_range, sptFinset, Finset.mem_filter,
      mem_stFinset_iff]
    refine ⟨by omega, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      split_ifs with hi
      · rw [hi]
        exact ⟨by rw [hsp.1, (hrows (lastFin hd)).1], hsp.2.1⟩
      · exact hrows i
    · have hc := (updateLast_counts hd T (stepUpRow (T (lastFin hd)))).2
      omega
    · have hc := (updateLast_counts hd T (stepUpRow (T (lastFin hd)))).1
      omega
    · intro i hi
      have hiPrev_ne : (⟨i.val - 1, by omega⟩ : Fin d) ≠ lastFin hd := by
        intro h; have := congrArg Fin.val h; simp only [lastFin] at this; omega
      dsimp only
      rw [if_neg hiPrev_ne]
      by_cases heq : i = lastFin hd
      · subst heq; rw [if_pos rfl]
        exact hsp.2.2.2.2.2.2.2.2.2 (T ⟨(lastFin hd).val - 1, by omega⟩) (hspt (lastFin hd) hi)
      · rw [if_neg heq]
        exact hspt i hi
  · by_cases hj0 : j = 0
    · subst hj0
      rw [outerInv_of_not_wit_zero hd T hwit]
      simp only [outerDomain, Finset.mem_sigma, Finset.mem_range, sptFinset, Finset.mem_filter,
        mem_stFinset_iff]
      exact ⟨hj, ⟨hrows, hred, hwt⟩, hspt⟩
    · rw [outerInv_of_not_wit_pos hd j T hwit hj0]
      have heven : (T (lastFin hd)).getLastD 0 % 2 = 0 := by omega
      have hge2' : 2 ≤ (T (lastFin hd)).getLastD 0 := hge2.2 heven
      have hnotmem : (T (lastFin hd)).getLastD 0 - 1 ∉ T (lastFin hd) := fun hm =>
        hwit (Or.inr ⟨heven, hge2', hm⟩)
      have hsp := stepDownRow_spec (hrows (lastFin hd)).2 hge2.1 heven hge2' hnotmem
      simp only [outerDomain, Finset.mem_sigma, Finset.mem_range, sptFinset, Finset.mem_filter,
        mem_stFinset_iff]
      refine ⟨by omega, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro i
        split_ifs with hi
        · rw [hi]
          exact ⟨by rw [hsp.1, (hrows (lastFin hd)).1], hsp.2.1⟩
        · exact hrows i
      · have hc := (updateLast_counts hd T (stepDownRow (T (lastFin hd)))).2
        omega
      · have hc := (updateLast_counts hd T (stepDownRow (T (lastFin hd)))).1
        omega
      · intro i hi
        have hiPrev_ne : (⟨i.val - 1, by omega⟩ : Fin d) ≠ lastFin hd := by
          intro h; have := congrArg Fin.val h; simp only [lastFin] at this; omega
        dsimp only
        rw [if_neg hiPrev_ne]
        by_cases heq : i = lastFin hd
        · subst heq; rw [if_pos rfl]
          exact hsp.2.2.2.2.2.2 (T ⟨(lastFin hd).val - 1, by omega⟩) (hspt (lastFin hd) hi)
        · rw [if_neg heq]
          exact hspt i hi

private theorem outerInv_involutive {d : ℕ} (hd : 0 < d) {μ : Fin d → ℕ} (hμ : IsPosPartition μ)
    (k ℓ : ℕ) (x : Σ _ : ℕ, Fin d → List ℕ) (hx : x ∈ outerDomain μ k ℓ) :
    outerInv hd (outerInv hd x) = x := by
  rcases x with ⟨j, T⟩
  simp only [outerDomain, Finset.mem_sigma, Finset.mem_range] at hx
  rcases hx with ⟨_, hT⟩
  have hge2 := lastEntry_ge_two_of_blue hd hμ (by omega) hT
  rw [sptFinset, Finset.mem_filter, mem_stFinset_iff] at hT
  rcases hT with ⟨⟨hrows, _, _⟩, _⟩
  by_cases hwit : (T (lastFin hd)).getLastD 0 % 2 = 1 ∨
      ((T (lastFin hd)).getLastD 0 % 2 = 0 ∧ 2 ≤ (T (lastFin hd)).getLastD 0 ∧
        ((T (lastFin hd)).getLastD 0 - 1) ∈ T (lastFin hd))
  · rw [outerInv_of_wit hd j T hwit]
    have hsp := stepUpRow_spec (hrows (lastFin hd)).2 hge2.1 hwit
    have hnotwit' : ¬ ((stepUpRow (T (lastFin hd))).getLastD 0 % 2 = 1 ∨
        ((stepUpRow (T (lastFin hd))).getLastD 0 % 2 = 0 ∧
         2 ≤ (stepUpRow (T (lastFin hd))).getLastD 0 ∧
         ((stepUpRow (T (lastFin hd))).getLastD 0 - 1) ∈ stepUpRow (T (lastFin hd)))) := by
      rintro (h1 | ⟨_, _, h3⟩)
      · omega
      · exact hsp.2.2.2.2.2.2.2.1 h3
    rw [outerInv_of_not_wit_pos hd (j + 1)
      (fun i => if i = lastFin hd then stepUpRow (T (lastFin hd)) else T i)
      (by simpa using hnotwit') (Nat.succ_ne_zero j)]
    refine Sigma.ext (Nat.add_sub_cancel j 1) (heq_of_eq ?_)
    dsimp only
    funext i
    by_cases hi : i = lastFin hd
    · rw [hi, if_pos rfl, if_pos rfl]
      exact hsp.2.2.2.2.2.2.2.2.1
    · rw [if_neg hi, if_neg hi]
  · by_cases hj0 : j = 0
    · subst hj0
      rw [outerInv_of_not_wit_zero hd T hwit, outerInv_of_not_wit_zero hd T hwit]
    · rw [outerInv_of_not_wit_pos hd j T hwit hj0]
      have heven : (T (lastFin hd)).getLastD 0 % 2 = 0 := by omega
      have hge2' : 2 ≤ (T (lastFin hd)).getLastD 0 := hge2.2 heven
      have hnotmem : (T (lastFin hd)).getLastD 0 - 1 ∉ T (lastFin hd) := fun hm =>
        hwit (Or.inr ⟨heven, hge2', hm⟩)
      have hsp := stepDownRow_spec (hrows (lastFin hd)).2 hge2.1 heven hge2' hnotmem
      rw [outerInv_of_wit hd (j - 1)
        (fun i => if i = lastFin hd then stepDownRow (T (lastFin hd)) else T i)
        (by simpa using hsp.2.2.2.2.1)]
      refine Sigma.ext (by dsimp only; omega) (heq_of_eq ?_)
      dsimp only
      funext i
      by_cases hi : i = lastFin hd
      · rw [hi, if_pos rfl, if_pos rfl]
        exact hsp.2.2.2.2.2.1
      · rw [if_neg hi, if_neg hi]

private theorem outerInv_neg_sign {d : ℕ} (hd : 0 < d) (x : Σ _ : ℕ, Fin d → List ℕ)
    (hne : outerInv hd x ≠ x) :
    (-1 : ℤ) ^ (outerInv hd x).1 = - ((-1 : ℤ) ^ x.1) := by
  rcases x with ⟨j, T⟩
  by_cases hwit : (T (lastFin hd)).getLastD 0 % 2 = 1 ∨
      ((T (lastFin hd)).getLastD 0 % 2 = 0 ∧ 2 ≤ (T (lastFin hd)).getLastD 0 ∧
        ((T (lastFin hd)).getLastD 0 - 1) ∈ T (lastFin hd))
  · rw [outerInv_of_wit hd j T hwit]
    dsimp only
    rw [pow_succ, mul_neg_one]
  · by_cases hj0 : j = 0
    · subst hj0
      exact absurd (outerInv_of_not_wit_zero hd T hwit) hne
    · rw [outerInv_of_not_wit_pos hd j T hwit hj0]
      dsimp only
      have heq : j = (j - 1) + 1 := by omega
      conv_rhs => rw [heq, pow_succ, mul_neg_one, neg_neg]

private theorem outerInv_fixed_iff {d : ℕ} (hd : 0 < d) {μ : Fin d → ℕ} (hμ : IsPosPartition μ)
    (k ℓ : ℕ) (x : Σ _ : ℕ, Fin d → List ℕ) (hx : x ∈ outerDomain μ k ℓ) :
    outerInv hd x = x ↔ x.1 = 0 ∧ IsOuterFixed hd x.2 := by
  rcases x with ⟨j, T⟩
  simp only [outerDomain, Finset.mem_sigma, Finset.mem_range] at hx
  rcases hx with ⟨_, hT⟩
  have hge2 := lastEntry_ge_two_of_blue hd hμ (by omega) hT
  by_cases hwit : (T (lastFin hd)).getLastD 0 % 2 = 1 ∨
      ((T (lastFin hd)).getLastD 0 % 2 = 0 ∧ 2 ≤ (T (lastFin hd)).getLastD 0 ∧
        ((T (lastFin hd)).getLastD 0 - 1) ∈ T (lastFin hd))
  · rw [outerInv_of_wit hd j T hwit]
    constructor
    · intro h
      have h1 : j + 1 = j := congrArg Sigma.fst h
      omega
    · rintro ⟨_, hfix⟩
      exfalso
      rcases hfix with ⟨_, heven, _, hnotmem⟩
      change (T (lastFin hd)).getLastD 0 % 2 = 0 at heven
      change (T (lastFin hd)).getLastD 0 - 1 ∉ T (lastFin hd) at hnotmem
      rcases hwit with hodd | ⟨_, _, hmem⟩
      · omega
      · exact hnotmem hmem
  · by_cases hj0 : j = 0
    · subst hj0
      rw [outerInv_of_not_wit_zero hd T hwit]
      simp only [true_iff, true_and, IsOuterFixed]
      have heven : (T (lastFin hd)).getLastD 0 % 2 = 0 := by omega
      have hge2' : 2 ≤ (T (lastFin hd)).getLastD 0 := hge2.2 heven
      have hnotmem : (T (lastFin hd)).getLastD 0 - 1 ∉ T (lastFin hd) := fun hm =>
        hwit (Or.inr ⟨heven, hge2', hm⟩)
      exact ⟨hge2.1, heven, hge2', hnotmem⟩
    · rw [outerInv_of_not_wit_pos hd j T hwit hj0]
      constructor
      · intro h
        have h1 : j - 1 = j := congrArg Sigma.fst h
        omega
      · rintro ⟨hj, _⟩
        exact absurd hj hj0

private theorem hookRestrictionCoeff_eq_outerFixed {d : ℕ} (hd : 0 < d)
    (μ : Fin d → ℕ) (hμ : IsPosPartition μ) (k ℓ : ℕ) :
    hookRestrictionCoeff μ k ℓ =
      (((sptFinset μ ℓ (k + 1)).filter (IsOuterFixed hd)).card : ℤ) := by
  have hsum : hookRestrictionCoeff μ k ℓ =
      ∑ x ∈ outerDomain μ k ℓ, (-1 : ℤ) ^ x.1 := by
    unfold hookRestrictionCoeff outerDomain
    rw [sum_sigma_int]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [innerAltSum_eq_spt_card μ hμ.1 (ℓ - j) (k + 1 + j),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum]
  rw [sum_sign_reversing_involution (outerDomain μ k ℓ) (outerInv hd)
    (fun x => (-1 : ℤ) ^ x.1)
    (outerInv_mem hd hμ k ℓ) (outerInv_involutive hd hμ k ℓ)
    (fun x _ hne => outerInv_neg_sign hd x hne)]
  have hcard :
      ∑ x ∈ (outerDomain μ k ℓ).filter (fun x => outerInv hd x = x), (-1 : ℤ) ^ x.1 =
      ∑ _x ∈ (sptFinset μ ℓ (k + 1)).filter (IsOuterFixed hd), (1 : ℤ) := by
    refine Finset.sum_nbij (fun x => x.2) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      have hfx := (outerInv_fixed_iff hd hμ k ℓ x hx.1).mp hx.2
      rcases x with ⟨j, T⟩
      dsimp at hfx
      rcases hfx with ⟨rfl, hof⟩
      simp only [outerDomain, Finset.mem_sigma, Finset.mem_range, Nat.sub_zero, add_zero] at hx
      exact Finset.mem_filter.mpr ⟨hx.1.2, hof⟩
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      have hfa := (outerInv_fixed_iff hd hμ k ℓ a ha.1).mp ha.2
      have hfb := (outerInv_fixed_iff hd hμ k ℓ b hb.1).mp hb.2
      rcases a with ⟨ja, Ta⟩
      rcases b with ⟨jb, Tb⟩
      dsimp at hfa hfb hab
      subst hab
      rw [hfa.1, hfb.1]
    · intro T hT
      rw [Finset.mem_coe, Finset.mem_filter] at hT
      have hmem : (⟨0, T⟩ : Σ _ : ℕ, Fin d → List ℕ) ∈ outerDomain μ k ℓ := by
        simp only [outerDomain, Finset.mem_sigma, Finset.mem_range, Nat.sub_zero, add_zero]
        exact ⟨Nat.zero_lt_succ ℓ, hT.1⟩
      refine ⟨⟨0, T⟩, Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨hmem, (outerInv_fixed_iff hd hμ k ℓ ⟨0, T⟩ hmem).mpr ⟨rfl, hT.2⟩⟩), rfl⟩
    · intro x hx
      rw [Finset.mem_filter] at hx
      have hfx := (outerInv_fixed_iff hd hμ k ℓ x hx.1).mp hx.2
      rw [hfx.1, pow_zero]
  rw [hcard, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem outerFixed_card_eq_redWitness_card {d : ℕ} (hd : 0 < d)
    (μ : Fin d → ℕ) (k ℓ : ℕ) :
    ((sptFinset μ ℓ (k + 1)).filter (IsOuterFixed hd)).card =
    ((sptFinset μ (ℓ + 1) k).filter (IsRedWitness hd)).card := by
  let φ : (Fin d → List ℕ) → (Fin d → List ℕ) :=
    fun T i => if i = lastFin hd then stepDownRow (T (lastFin hd)) else T i
  let ψ : (Fin d → List ℕ) → (Fin d → List ℕ) :=
    fun T i => if i = lastFin hd then stepUpRow (T (lastFin hd)) else T i
  refine Finset.card_nbij φ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_coe, Finset.mem_filter] at hT
    rcases hT with ⟨hTspt, hof⟩
    rw [sptFinset, Finset.mem_filter, mem_stFinset_iff] at hTspt
    rcases hTspt with ⟨⟨hrows, hred, hwt⟩, hspt⟩
    rcases hof with ⟨hne, heven, hge2, hnotmem⟩
    have hsp := stepDownRow_spec (hrows (lastFin hd)).2 hne heven hge2 hnotmem
    rw [Finset.mem_coe, Finset.mem_filter, sptFinset, Finset.mem_filter, mem_stFinset_iff]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro i
      simp only [φ]
      split_ifs with hi
      · rw [hi]
        exact ⟨by rw [hsp.1, (hrows (lastFin hd)).1], hsp.2.1⟩
      · exact hrows i
    · have hc := (updateLast_counts hd T (stepDownRow (T (lastFin hd)))).2
      change tabRedCount (fun i => if i = lastFin hd then stepDownRow (T (lastFin hd)) else T i) = ℓ + 1
      omega
    · have hc := (updateLast_counts hd T (stepDownRow (T (lastFin hd)))).1
      change tabWeight (fun i => if i = lastFin hd then stepDownRow (T (lastFin hd)) else T i) = k
      omega
    · intro i hi
      have hiPrev_ne : (⟨i.val - 1, by omega⟩ : Fin d) ≠ lastFin hd := by
        intro h; have := congrArg Fin.val h; simp only [lastFin] at this; omega
      simp only [φ]
      rw [if_neg hiPrev_ne]
      by_cases heq : i = lastFin hd
      · subst heq; rw [if_pos rfl]
        exact hsp.2.2.2.2.2.2 (T ⟨(lastFin hd).val - 1, by omega⟩) (hspt (lastFin hd) hi)
      · rw [if_neg heq]
        exact hspt i hi
    · have hφ_last : φ T (lastFin hd) = stepDownRow (T (lastFin hd)) := by simp [φ]
      unfold IsRedWitness
      change φ T (lastFin hd) ≠ [] ∧
        ((φ T (lastFin hd)).getLastD 0 % 2 = 1 ∨
          ((φ T (lastFin hd)).getLastD 0 % 2 = 0 ∧ 2 ≤ (φ T (lastFin hd)).getLastD 0 ∧
            ((φ T (lastFin hd)).getLastD 0 - 1) ∈ φ T (lastFin hd)))
      rw [hφ_last]
      exact ⟨List.ne_nil_of_length_pos (by rw [hsp.1]; exact List.length_pos_of_ne_nil hne),
        hsp.2.2.2.2.1⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hT₁ hT₂
    have h1 := ((mem_stFinset_iff _ _ _ _).mp (Finset.mem_filter.mp hT₁.1).1).1 (lastFin hd)
    have h2 := ((mem_stFinset_iff _ _ _ _).mp (Finset.mem_filter.mp hT₂.1).1).1 (lastFin hd)
    have hsp1 := stepDownRow_spec h1.2 hT₁.2.1 hT₁.2.2.1 hT₁.2.2.2.1 hT₁.2.2.2.2
    have hsp2 := stepDownRow_spec h2.2 hT₂.2.1 hT₂.2.2.1 hT₂.2.2.2.1 hT₂.2.2.2.2
    have hψ : ψ (φ T₁) = ψ (φ T₂) := congrArg ψ heq
    funext i
    have hi := congrFun hψ i
    by_cases him : i = lastFin hd
    · rw [him]
      have hlhs : ψ (φ T₁) (lastFin hd) = T₁ (lastFin hd) := by
        simp only [ψ, φ, ite_true]
        exact hsp1.2.2.2.2.2.1
      have hrhs : ψ (φ T₂) (lastFin hd) = T₂ (lastFin hd) := by
        simp only [ψ, φ, ite_true]
        exact hsp2.2.2.2.2.2.1
      rw [him, hlhs, hrhs] at hi
      exact hi
    · simp only [ψ, φ, him, ite_false] at hi
      exact hi
  · intro T hT
    rw [Finset.mem_coe, Finset.mem_filter] at hT
    rcases hT with ⟨hTspt, hwit⟩
    rw [sptFinset, Finset.mem_filter, mem_stFinset_iff] at hTspt
    rcases hTspt with ⟨⟨hrows, hred, hwt⟩, hspt⟩
    rcases hwit with ⟨hne, hw⟩
    have hsp := stepUpRow_spec (hrows (lastFin hd)).2 hne hw
    refine ⟨ψ T, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_filter, sptFinset, Finset.mem_filter, mem_stFinset_iff]
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
      · intro i
        simp only [ψ]
        split_ifs with hi
        · rw [hi]
          exact ⟨by rw [hsp.1, (hrows (lastFin hd)).1], hsp.2.1⟩
        · exact hrows i
      · have hc := (updateLast_counts hd T (stepUpRow (T (lastFin hd)))).2
        change tabRedCount (fun i => if i = lastFin hd then stepUpRow (T (lastFin hd)) else T i) = ℓ
        omega
      · have hc := (updateLast_counts hd T (stepUpRow (T (lastFin hd)))).1
        change tabWeight (fun i => if i = lastFin hd then stepUpRow (T (lastFin hd)) else T i) = k + 1
        omega
      · intro i hi
        have hiPrev_ne : (⟨i.val - 1, by omega⟩ : Fin d) ≠ lastFin hd := by
          intro h; have := congrArg Fin.val h; simp only [lastFin] at this; omega
        simp only [ψ]
        rw [if_neg hiPrev_ne]
        by_cases heq : i = lastFin hd
        · subst heq; rw [if_pos rfl]
          exact hsp.2.2.2.2.2.2.2.2.2 (T ⟨(lastFin hd).val - 1, by omega⟩) (hspt (lastFin hd) hi)
        · rw [if_neg heq]
          exact hspt i hi
      · have hψ_last : ψ T (lastFin hd) = stepUpRow (T (lastFin hd)) := by simp [ψ]
        unfold IsOuterFixed
        change ψ T (lastFin hd) ≠ [] ∧ (ψ T (lastFin hd)).getLastD 0 % 2 = 0 ∧
          2 ≤ (ψ T (lastFin hd)).getLastD 0 ∧ ((ψ T (lastFin hd)).getLastD 0 - 1) ∉ ψ T (lastFin hd)
        rw [hψ_last]
        exact ⟨List.ne_nil_of_length_pos (by rw [hsp.1]; exact List.length_pos_of_ne_nil hne),
          hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.1⟩
    · funext i
      by_cases hi : i = lastFin hd
      · rw [hi]
        simp only [φ, ψ, ite_true]
        exact hsp.2.2.2.2.2.2.2.2.1
      · simp only [φ, ψ, hi, ite_false]

-- ============================================================================
-- Main Solution
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03443.main := by
  refine ⟨fun d μ hμ r w => innerAltSum_eq_spt_card μ hμ r w, fun d hd μ hμ k ℓ => ?_⟩
  have h1 := hookRestrictionCoeff_eq_outerFixed hd μ hμ k ℓ
  have h2 := outerFixed_card_eq_redWitness_card hd μ k ℓ
  exact ⟨h1, by rw [h1, h2]⟩
