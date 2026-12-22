import OMAReductions.R_arxiv_1908_11300_R1_H1_R4

-- Credit: @samuelkahessay (new seed constructions and assembly)

/-!
# Odd directed circuits with at most one triangle

The extra exclusion concerning the auxiliary list of pairs can be dropped.
The theorem atMostOne proves the result under the remaining hypotheses.

Write r for the number of circuits longer than a triangle. Start each such
circuit as a pentagon with initial arc i → M-2-i, where M is the total
number of vertices of this seed. Row zero gets the exceptional largest
label or another short rotation. For the other rows the high labels have
step two and the middle labels step minus one. The resulting negative
differences occupy separate residue classes modulo three. The last column
rotates according to r mod 3. With a triangle present we reserve three
additional labels and treat r=2,3,4 by explicit tables.

The lengthening argument of @Andyi955 from reduction R2 turns these seeds
into the requested circuits. Its proof and supporting declarations appear
first, with source links. The new pentagons and the one-triangle construction
start at Seed below.
-/

namespace OddCycleSeeds
open OMA.S_arxiv_1908_11300

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/arxiv-1908.11300.R2.lean#L63-L65 (via LTS Wiki)
private lemma card_vert_eq_sum (ks : List ℕ) :
    Fintype.card (Vert ks) = ks.sum := by
  simp [Vert, Fintype.card_sigma, Fin.sum_univ_def]

/-- Equivalent GDL predicate using `Fin ks.sum` directly. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/arxiv-1908.11300.R2.lean#L68-L70 (via LTS Wiki)
private def HasCycleGDL (ks : List ℕ) : Prop :=
  ∃ f : Vert ks ≃ Fin ks.sum,
    Function.Injective fun v => ((f (next v) : ℕ) : ℤ) - (f v : ℕ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/arxiv-1908.11300.R2.lean#L72-L84 (via LTS Wiki)
private lemma hasCycleGDL_iff_hasGDL (ks : List ℕ) : HasCycleGDL ks ↔ HasGDL ks := by
  have hc : Fintype.card (Vert ks) = ks.sum := card_vert_eq_sum ks
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.trans (finCongr hc.symm), ?_⟩
    intro v₁ v₂ h
    apply hf
    simpa [finCongr] using h
  · rintro ⟨f, hf⟩
    refine ⟨f.trans (finCongr hc), ?_⟩
    intro v₁ v₂ h
    apply hf
    simpa [finCongr] using h

/-- Vertex equivalence induced by a list permutation, commuting with `next`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/arxiv-1908.11300.R2.lean#L87-L165 (via LTS Wiki)
private lemma vertEquivOfPerm {ks₁ ks₂ : List ℕ} (hp : ks₁.Perm ks₂) :
    ∃ e : Vert ks₁ ≃ Vert ks₂, ∀ v, e (next v) = next (e v) := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | @cons x l₁ l₂ _ ih =>
    rcases ih with ⟨e, he⟩
    let toF : Vert (x :: l₁) → Vert (x :: l₂) := fun ⟨i, j⟩ =>
      Fin.cases (motive := fun i => Fin (x :: l₁)[i] → Vert (x :: l₂))
        (fun j => ⟨⟨0, by simp⟩, j⟩)
        (fun i' j => let p := e ⟨i', j⟩; ⟨p.1.succ, p.2⟩) i j
    let invF : Vert (x :: l₂) → Vert (x :: l₁) := fun ⟨i, j⟩ =>
      Fin.cases (motive := fun i => Fin (x :: l₂)[i] → Vert (x :: l₁))
        (fun j => ⟨⟨0, by simp⟩, j⟩)
        (fun i' j => let p := e.symm ⟨i', j⟩; ⟨p.1.succ, p.2⟩) i j
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := by
        rintro ⟨i, j⟩
        refine Fin.cases (motive := fun i => ∀ j, invF (toF ⟨i, j⟩) = ⟨i, j⟩) ?_ ?_ i j
        · intro j; rfl
        · intro i' j
          simp only [toF, invF, Fin.cases_succ]
          have h1 : (⟨(e ⟨i', j⟩).1, (e ⟨i', j⟩).2⟩ : Vert l₂) = e ⟨i', j⟩ := rfl
          rw [h1, Equiv.symm_apply_apply]
      right_inv := by
        rintro ⟨i, j⟩
        refine Fin.cases (motive := fun i => ∀ j, toF (invF ⟨i, j⟩) = ⟨i, j⟩) ?_ ?_ i j
        · intro j; rfl
        · intro i' j
          simp only [toF, invF, Fin.cases_succ]
          have h1 : (⟨(e.symm ⟨i', j⟩).1, (e.symm ⟨i', j⟩).2⟩ : Vert l₁) = e.symm ⟨i', j⟩ := rfl
          rw [h1, Equiv.apply_symm_apply]
    }, ?_⟩
    rintro ⟨i, j⟩
    refine Fin.cases (motive := fun i => ∀ j, toF (next ⟨i, j⟩) = next (toF ⟨i, j⟩)) ?_ ?_ i j
    · intro j; rfl
    · intro i' j
      have h1 := he ⟨i', j⟩
      simp only [toF, next, Fin.cases_succ] at h1 ⊢
      exact congrArg (fun p : Vert l₂ => (⟨p.1.succ, p.2⟩ : Vert (x :: l₂))) h1
  | @swap x y l =>
    let toF : Vert (y :: x :: l) → Vert (x :: y :: l) := fun ⟨i, j⟩ =>
      Fin.cases (motive := fun i => Fin (y :: x :: l)[i] → Vert (x :: y :: l))
        (fun j => ⟨⟨1, by simp⟩, j⟩)
        (fun i₁ => Fin.cases (motive := fun i₁ => Fin (y :: x :: l)[i₁.succ] → Vert (x :: y :: l))
          (fun j => ⟨⟨0, by simp⟩, j⟩)
          (fun i₂ j => ⟨i₂.succ.succ, j⟩) i₁) i j
    let invF : Vert (x :: y :: l) → Vert (y :: x :: l) := fun ⟨i, j⟩ =>
      Fin.cases (motive := fun i => Fin (x :: y :: l)[i] → Vert (y :: x :: l))
        (fun j => ⟨⟨1, by simp⟩, j⟩)
        (fun i₁ => Fin.cases (motive := fun i₁ => Fin (x :: y :: l)[i₁.succ] → Vert (y :: x :: l))
          (fun j => ⟨⟨0, by simp⟩, j⟩)
          (fun i₂ j => ⟨i₂.succ.succ, j⟩) i₁) i j
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := by
        rintro ⟨i, j⟩
        refine Fin.cases (motive := fun i => ∀ j, invF (toF ⟨i, j⟩) = ⟨i, j⟩)
          (fun _ => rfl)
          (fun i₁ => Fin.cases (motive := fun i₁ => ∀ j, invF (toF ⟨i₁.succ, j⟩) = ⟨i₁.succ, j⟩)
            (fun _ => rfl) (fun _ _ => rfl) i₁) i j
      right_inv := by
        rintro ⟨i, j⟩
        refine Fin.cases (motive := fun i => ∀ j, toF (invF ⟨i, j⟩) = ⟨i, j⟩)
          (fun _ => rfl)
          (fun i₁ => Fin.cases (motive := fun i₁ => ∀ j, toF (invF ⟨i₁.succ, j⟩) = ⟨i₁.succ, j⟩)
            (fun _ => rfl) (fun _ _ => rfl) i₁) i j
    }, ?_⟩
    rintro ⟨i, j⟩
    refine Fin.cases (motive := fun i => ∀ j, toF (next ⟨i, j⟩) = next (toF ⟨i, j⟩))
      (fun _ => rfl)
      (fun i₁ => Fin.cases (motive := fun i₁ => ∀ j, toF (next ⟨i₁.succ, j⟩) = next (toF ⟨i₁.succ, j⟩))
        (fun _ => rfl) (fun _ _ => rfl) i₁) i j
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨e₁, he₁⟩
    rcases ih₂ with ⟨e₂, he₂⟩
    exact ⟨e₁.trans e₂, fun v => by simp [he₁, he₂]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/arxiv-1908.11300.R2.lean#L167-L179 (via LTS Wiki)
private lemma hasCycleGDL_of_perm {ks₁ ks₂ : List ℕ} (hp : ks₁.Perm ks₂) :
    HasCycleGDL ks₁ → HasCycleGDL ks₂ := by
  rintro ⟨f, hf⟩
  rcases vertEquivOfPerm hp with ⟨e, he⟩
  have hs : ks₁.sum = ks₂.sum := hp.sum_eq
  refine ⟨e.symm.trans (f.trans (finCongr hs)), ?_⟩
  intro v₁ v₂ h
  have h1 : ∀ v, e.symm (next v) = next (e.symm v) := by
    intro v; apply e.injective; simp [he]
  have hf_eq : ((f (next (e.symm v₁)) : ℕ) : ℤ) - (f (e.symm v₁) : ℕ) =
               ((f (next (e.symm v₂)) : ℕ) : ℤ) - (f (e.symm v₂) : ℕ) := by
    simpa [h1, finCongr] using h
  exact e.symm.injective (hf hf_eq)


/-- State U(k): the last `k` cycles (`ks_act`) are active, with cycle `i` starting `i → M - 2 - i`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/arxiv-1908.11300.R2.lean#L242-L251 (via LTS Wiki)
private def HasStateU (ks_free ks_act : List ℕ) : Prop :=
  ∃ (h2 : ∀ i : Fin ks_act.length, 2 ≤ ks_act[i])
    (f : Vert (ks_free ++ ks_act) ≃ Fin (ks_free ++ ks_act).sum),
    Function.Injective (fun v => ((f (next v) : ℕ) : ℤ) - (f v : ℕ)) ∧
    ∀ i : Fin ks_act.length,
      let idx : Fin (ks_free ++ ks_act).length := ⟨ks_free.length + i.1, by simp⟩
      have hgt : 2 ≤ (ks_free ++ ks_act)[idx] := by
        simpa [idx, List.getElem_append_right] using h2 i
      (f ⟨idx, ⟨0, by omega⟩⟩ : ℕ) = i.1 ∧
      (f ⟨idx, ⟨1, by omega⟩⟩ : ℕ) = (ks_free ++ ks_act).sum - 2 - i.1


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/arxiv-1908.11300.R2.lean#L285-L298 (via LTS Wiki)
private lemma finRotate_val_eq (n : ℕ) (x : Fin n) :
    (finRotate n x : ℕ) = if x.1 + 1 < n then x.1 + 1 else 0 := by
  rcases n with _ | m
  · exact Fin.elim0 x
  · by_cases h : x.1 + 1 < m + 1
    · rw [if_pos h]
      simp only [finRotate_apply, Fin.val_add, Fin.val_one']
      rcases m with _ | m'
      · omega
      · rw [Nat.mod_eq_of_lt (by omega : 1 < m' + 2), Nat.mod_eq_of_lt h]
    · rw [if_neg h]
      have heq : x = Fin.last m := by ext; simp [Fin.last]; omega
      subst heq
      simp [finRotate_apply]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/arxiv-1908.11300.R2.lean#L894-L899 (via LTS Wiki)
private lemma vert_ext {ks : List ℕ} {a b : Vert ks} (h1 : a.1.1 = b.1.1) (h2 : a.2.1 = b.2.1) :
    a = b := by
  rcases a with ⟨⟨c₁, hc₁⟩, ⟨p₁, hp₁⟩⟩
  rcases b with ⟨⟨c₂, hc₂⟩, ⟨p₂, hp₂⟩⟩
  dsimp only at h1 h2
  subst h1; subst h2; rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/arxiv-1908.11300.R2.lean#L901-L903 (via LTS Wiki)
private lemma list_getElem_eq_of_eq {α : Type*} (l : List α) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/arxiv-1908.11300.R2.lean#L905-L909 (via LTS Wiki)
private lemma list_sum_map_add_const (l : List ℕ) (c : ℕ) :
    (l.map (· + c)).sum = l.sum + c * l.length := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/arxiv-1908.11300.R2.lean#L911-L921 (via LTS Wiki)
private lemma dropWhile_head_false {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (z : α) (tl : List α), l.dropWhile p = z :: tl → p z = false := by
  intro l
  induction l with
  | nil => intro _ _ h; simp at h
  | cons a as ih =>
    intro z tl h
    simp only [List.dropWhile_cons] at h
    cases hp : p a
    · simp only [hp] at h; cases h; exact hp
    · simp only [hp] at h; exact ih z tl h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/arxiv-1908.11300.R2.lean#L923-L926 (via LTS Wiki)
private lemma length_takeWhile_le_self {α : Type*} (p : α → Bool) (l : List α) :
    (l.takeWhile p).length ≤ l.length := by
  have h := congrArg List.length (List.takeWhile_append_dropWhile (p := p) (l := l))
  simp only [List.length_append] at h; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/arxiv-1908.11300.R2.lean#L928-L931 (via LTS Wiki)
private lemma hasStateU_toGDL {ks_free ks_act : List ℕ} (hU : HasStateU ks_free ks_act) :
    HasCycleGDL (ks_free ++ ks_act) := by
  rcases hU with ⟨_, f, hf, _⟩
  exact ⟨f, hf⟩

-- ============================================================================
-- 2.1. Theorem U: Freeze tail + Single Layer + Full Lengthening Induction
-- ============================================================================

/-- Move the rightmost active cycles `ks_z` to `ks_free` without relabeling any vertex. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/arxiv-1908.11300.R2.lean#L938-L1075 (via LTS Wiki)
private lemma hasStateU_freeze_right {ks_free ks_q ks_z : List ℕ}
    (hU : HasStateU ks_free (ks_q ++ ks_z)) :
    HasStateU (ks_free ++ ks_z) ks_q := by
  rcases hU with ⟨h2, f, hf_inj, hact⟩
  have h2q : ∀ i : Fin ks_q.length, 2 ≤ ks_q[i] := fun i => by
    have h := h2 ⟨i.1, by simp; omega⟩
    simp only [Fin.getElem_fin, List.getElem_append_left i.2] at h ⊢
    exact h
  have hsum : ((ks_free ++ ks_z) ++ ks_q).sum = (ks_free ++ (ks_q ++ ks_z)).sum := by
    simp; omega
  let nf := ks_free.length
  let nq := ks_q.length
  let nz := ks_z.length
  let idxVal : ℕ → ℕ := fun c =>
    if c < nf then c else if c < nf + nz then c + nq else c - nz
  have hidx_lt : ∀ c < ((ks_free ++ ks_z) ++ ks_q).length,
      idxVal c < (ks_free ++ (ks_q ++ ks_z)).length := by
    intro c hc
    simp only [List.length_append] at hc ⊢
    dsimp only [idxVal]; split_ifs <;> omega
  let idxMap : Fin ((ks_free ++ ks_z) ++ ks_q).length → Fin (ks_free ++ (ks_q ++ ks_z)).length :=
    fun c => ⟨idxVal c.1, hidx_lt c.1 c.2⟩
  have hlen_eq : ∀ c : Fin ((ks_free ++ ks_z) ++ ks_q).length,
      ((ks_free ++ ks_z) ++ ks_q)[c.1]'c.2 =
      (ks_free ++ (ks_q ++ ks_z))[idxVal c.1]'(hidx_lt c.1 c.2) := by
    intro c
    have hc := c.2
    simp only [List.length_append] at hc
    by_cases h1 : c.1 < nf
    · have hval : idxVal c.1 = c.1 := by dsimp only [idxVal]; rw [if_pos h1]
      have hl : ((ks_free ++ ks_z) ++ ks_q)[c.1]'c.2 = ks_free[c.1]'h1 := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
      have hr : (ks_free ++ (ks_q ++ ks_z))[idxVal c.1]'(hidx_lt c.1 c.2) = ks_free[c.1]'h1 := by
        have hlt1 : c.1 < (ks_free ++ (ks_q ++ ks_z)).length := by simp; omega
        rw [list_getElem_eq_of_eq _ (hidx_lt c.1 c.2) hlt1 hval, List.getElem_append_left h1]
      exact hl.trans hr.symm
    · by_cases h2c : c.1 < nf + nz
      · have hval : idxVal c.1 = c.1 + nq := by dsimp only [idxVal]; rw [if_neg h1, if_pos h2c]
        have hl : ((ks_free ++ ks_z) ++ ks_q)[c.1]'c.2 = ks_z[c.1 - nf]'(by omega) := by
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by omega)]
        have hr : (ks_free ++ (ks_q ++ ks_z))[idxVal c.1]'(hidx_lt c.1 c.2) =
            ks_z[c.1 - nf]'(by omega) := by
          have hlt1 : c.1 + nq < (ks_free ++ (ks_q ++ ks_z)).length := by
            simp only [List.length_append]; dsimp only [nf, nq, nz] at *; omega
          have hge1 : ks_free.length ≤ c.1 + nq := by dsimp only [nf, nq] at *; omega
          have hge2 : ks_q.length ≤ c.1 + nq - ks_free.length := by dsimp only [nf, nq] at *; omega
          rw [list_getElem_eq_of_eq _ (hidx_lt c.1 c.2) hlt1 hval,
            List.getElem_append_right hge1, List.getElem_append_right hge2]
          exact list_getElem_eq_of_eq ks_z _ _ (by dsimp only [nf, nq]; omega)
        exact hl.trans hr.symm
      · have hval : idxVal c.1 = c.1 - nz := by dsimp only [idxVal]; rw [if_neg h1, if_neg h2c]
        have hl : ((ks_free ++ ks_z) ++ ks_q)[c.1]'c.2 = ks_q[c.1 - (nf + nz)]'(by omega) := by
          have hge : (ks_free ++ ks_z).length ≤ c.1 := by
            simp only [List.length_append]; dsimp only [nf, nz] at *; omega
          rw [List.getElem_append_right hge]
          exact list_getElem_eq_of_eq ks_q _ _ (by simp only [List.length_append, nf, nz])
        have hr : (ks_free ++ (ks_q ++ ks_z))[idxVal c.1]'(hidx_lt c.1 c.2) =
            ks_q[c.1 - (nf + nz)]'(by omega) := by
          have hlt1 : c.1 - nz < (ks_free ++ (ks_q ++ ks_z)).length := by
            simp only [List.length_append]; dsimp only [nf, nq, nz] at *; omega
          have hge1 : ks_free.length ≤ c.1 - nz := by dsimp only [nf, nz] at *; omega
          have hlt2 : c.1 - nz - ks_free.length < ks_q.length := by dsimp only [nf, nq, nz] at *; omega
          rw [list_getElem_eq_of_eq _ (hidx_lt c.1 c.2) hlt1 hval,
            List.getElem_append_right hge1, List.getElem_append_left hlt2]
          exact list_getElem_eq_of_eq ks_q _ _ (by dsimp only [nf, nz]; omega)
        exact hl.trans hr.symm
  let vmap : Vert ((ks_free ++ ks_z) ++ ks_q) → Vert (ks_free ++ (ks_q ++ ks_z)) :=
    fun v => ⟨idxMap v.1, ⟨v.2.1, by
      have hv2 := v.2.2
      simp only [Fin.getElem_fin] at hv2 ⊢
      dsimp only [idxMap]
      rw [← hlen_eq v.1]; exact hv2⟩⟩
  have hvmap_inj : Function.Injective vmap := by
    intro v₁ v₂ heq
    have h1 : idxVal v₁.1.1 = idxVal v₂.1.1 :=
      congrArg (fun x : Vert (ks_free ++ (ks_q ++ ks_z)) => x.1.1) heq
    have h2v : v₁.2.1 = v₂.2.1 :=
      congrArg (fun x : Vert (ks_free ++ (ks_q ++ ks_z)) => x.2.1) heq
    have hc1 := v₁.1.2; have hc2 := v₂.1.2
    simp only [List.length_append] at hc1 hc2
    dsimp only [idxVal] at h1
    have h1eq : v₁.1.1 = v₂.1.1 := by split_ifs at h1 <;> omega
    exact vert_ext h1eq h2v
  have hvmap_next : ∀ v, vmap (next v) = next (vmap v) := by
    intro v
    refine vert_ext (a := vmap (next v)) (b := next (vmap v)) rfl ?_
    dsimp only [vmap, next]
    simp only [finRotate_val_eq, Fin.getElem_fin, idxMap]
    by_cases hlt : v.2.1 + 1 < ((ks_free ++ ks_z) ++ ks_q)[v.1.1]'v.1.2
    · rw [if_pos hlt, if_pos (by rw [← hlen_eq v.1]; exact hlt)]
    · rw [if_neg hlt, if_neg (by rw [← hlen_eq v.1]; exact hlt)]
  have hcard : Fintype.card (Vert ((ks_free ++ ks_z) ++ ks_q)) =
      Fintype.card (Vert (ks_free ++ (ks_q ++ ks_z))) := by
    rw [card_vert_eq_sum, card_vert_eq_sum, hsum]
  let eVert : Vert ((ks_free ++ ks_z) ++ ks_q) ≃ Vert (ks_free ++ (ks_q ++ ks_z)) :=
    Equiv.ofBijective vmap ((Fintype.bijective_iff_injective_and_card vmap).mpr ⟨hvmap_inj, hcard⟩)
  let f' : Vert ((ks_free ++ ks_z) ++ ks_q) ≃ Fin ((ks_free ++ ks_z) ++ ks_q).sum :=
    eVert.trans (f.trans (finCongr hsum.symm))
  refine ⟨h2q, f', ?_, ?_⟩
  · intro v₁ v₂ hdiff
    have hdiff' : ((f (next (vmap v₁)) : ℕ) : ℤ) - (f (vmap v₁) : ℕ) =
                  ((f (next (vmap v₂)) : ℕ) : ℤ) - (f (vmap v₂) : ℕ) := by
      simp only [f', Equiv.trans_apply, eVert, Equiv.ofBijective_apply, finCongr_apply,
        Fin.val_cast, hvmap_next] at hdiff
      exact hdiff
    exact hvmap_inj (hf_inj hdiff')
  · intro i
    have hact_i := hact ⟨i.1, by simp; omega⟩
    let cnew : Fin ((ks_free ++ ks_z) ++ ks_q).length := ⟨(ks_free ++ ks_z).length + i.1, by simp; omega⟩
    let cold : Fin (ks_free ++ (ks_q ++ ks_z)).length := ⟨ks_free.length + i.1, by simp; omega⟩
    have hidx_val : idxVal cnew.1 = cold.1 := by
      dsimp only [idxVal, cnew, cold]
      have hn1 : ¬ ((ks_free ++ ks_z).length + i.1 < nf) := by simp only [List.length_append, nf]; omega
      have hn2 : ¬ ((ks_free ++ ks_z).length + i.1 < nf + nz) := by simp only [List.length_append]; omega
      rw [if_neg hn1, if_neg hn2]
      simp only [List.length_append, nz]; omega
    have h2_cnew : 2 ≤ ((ks_free ++ ks_z) ++ ks_q)[cnew] := by
      have hi := h2q i
      simp only [Fin.getElem_fin, cnew, List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] at hi ⊢
      exact hi
    have h2_cold : 2 ≤ (ks_free ++ (ks_q ++ ks_z))[cold] := by
      have hi := h2 ⟨i.1, by simp; omega⟩
      simp only [Fin.getElem_fin, cold, List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] at hi ⊢
      exact hi
    have hvm0 : vmap ⟨cnew, ⟨0, by omega⟩⟩ = ⟨cold, ⟨0, by omega⟩⟩ :=
      vert_ext hidx_val rfl
    have hvm1 : vmap ⟨cnew, ⟨1, by omega⟩⟩ = ⟨cold, ⟨1, by omega⟩⟩ :=
      vert_ext hidx_val rfl
    constructor
    · change (f (vmap ⟨cnew, ⟨0, _⟩⟩) : ℕ) = i.1
      rw [hvm0]
      exact hact_i.1
    · change (f (vmap ⟨cnew, ⟨1, _⟩⟩) : ℕ) = ((ks_free ++ ks_z) ++ ks_q).sum - 2 - i.1
      rw [hvm1, hsum]
      exact hact_i.2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/arxiv-1908.11300.R2.lean#L1077-L1100 (via LTS Wiki)
private lemma theorem_u_none_inj
    (M K nf nm nq c1 p1 L1 c2 p2 L2 g : ℕ)
    (hK : K = nm + 2 * nq) (hM : 2 * (nq + nm) ≤ M)
    (ha : (∃ j < nm, c1 = nf + j ∧ p1 = 1 ∧ g = M + K + (nm - 1 - j)) ∨
          (∃ j < nm, c1 = nf + j ∧ p1 = 2 ∧ g = 2 * nq + j) ∨
          (∃ i < nq, c1 = nf + nm + i ∧ p1 = 0 ∧ g = i) ∨
          (∃ i < nq, c1 = nf + nm + i ∧ p1 = 1 ∧ g = M + 2 * K - 2 - i) ∨
          (∃ i < nq, c1 = nf + nm + i ∧ p1 = 2 ∧ g = nq + i) ∨
          (0 < nq ∧ c1 = nf + nm ∧ p1 + 1 = L1 ∧ g = M + 2 * K - 1) ∨
          (∃ i < nq, 0 < i ∧ c1 = nf + nm + i ∧ p1 + 1 = L1 ∧ g = M + K + nm + (nq - 1 - i)))
    (hb : (∃ j < nm, c2 = nf + j ∧ p2 = 1 ∧ g = M + K + (nm - 1 - j)) ∨
          (∃ j < nm, c2 = nf + j ∧ p2 = 2 ∧ g = 2 * nq + j) ∨
          (∃ i < nq, c2 = nf + nm + i ∧ p2 = 0 ∧ g = i) ∨
          (∃ i < nq, c2 = nf + nm + i ∧ p2 = 1 ∧ g = M + 2 * K - 2 - i) ∨
          (∃ i < nq, c2 = nf + nm + i ∧ p2 = 2 ∧ g = nq + i) ∨
          (0 < nq ∧ c2 = nf + nm ∧ p2 + 1 = L2 ∧ g = M + 2 * K - 1) ∨
          (∃ i < nq, 0 < i ∧ c2 = nf + nm + i ∧ p2 + 1 = L2 ∧ g = M + K + nm + (nq - 1 - i))) :
    c1 = c2 ∧ (p1 = p2 ∨ (p1 + 1 = L1 ∧ p2 + 1 = L2)) := by
  rcases ha with ⟨j1, hj1, hc1, hp1, hg1⟩ | ⟨j1, hj1, hc1, hp1, hg1⟩ |
    ⟨i1, hi1, hc1, hp1, hg1⟩ | ⟨i1, hi1, hc1, hp1, hg1⟩ | ⟨i1, hi1, hc1, hp1, hg1⟩ |
    ⟨hnq1, hc1, hp1, hg1⟩ | ⟨i1, hi1, hpos1, hc1, hp1, hg1⟩ <;>
  rcases hb with ⟨j2, hj2, hc2, hp2, hg2⟩ | ⟨j2, hj2, hc2, hp2, hg2⟩ |
    ⟨i2, hi2, hc2, hp2, hg2⟩ | ⟨i2, hi2, hc2, hp2, hg2⟩ | ⟨i2, hi2, hc2, hp2, hg2⟩ |
    ⟨hnq2, hc2, hp2, hg2⟩ | ⟨i2, hi2, hpos2, hc2, hp2, hg2⟩ <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/arxiv-1908.11300.R2.lean#L1102-L1144 (via LTS Wiki)
private lemma theorem_u_arc_inj
    (M K k nf nm nq c1 p1 L1 c2 p2 L2 : ℕ) (d : ℤ)
    (hk : k = nq + nm) (hK : K = nm + 2 * nq) (hM : 2 * k ≤ M)
    (ha : (∃ a b : ℕ, a < M ∧ b < M ∧ k ≤ a ∧ d = (b : ℤ) - a) ∨
          (∃ j < nm, c1 = nf + j ∧ p1 = 0 ∧ d = (M : ℤ) - k + 1 + 2 * (nm - 1 - j)) ∨
          (∃ j < nm, c1 = nf + j ∧ p1 = 1 ∧ d = -((M : ℤ) + 1 + 2 * (nm - 1 - j))) ∨
          (∃ j < nm, c1 = nf + j ∧ p1 = 2 ∧ d = (M : ℤ) - k + 2 * (nm - 1 - j)) ∨
          (∃ i < nq, c1 = nf + nm + i ∧ p1 = 0 ∧ d = (M : ℤ) + 2 * K - 2 - 2 * i) ∨
          (∃ i < nq, c1 = nf + nm + i ∧ p1 = 1 ∧ d = -((M : ℤ) + 2 * K - 2 - nq - 2 * i)) ∨
          (∃ i < nq, c1 = nf + nm + i ∧ p1 = 2 ∧ d = (M : ℤ) + K - 2 - nq - 2 * i) ∨
          (∃ i < nq, 0 < i ∧ c1 = nf + nm + i ∧ p1 + 2 = L1 ∧ d = (M : ℤ) + nm + nq - 1 - 2 * i) ∨
          (0 < nq ∧ c1 = nf + nm ∧ p1 + 2 = L1 ∧ d = (M : ℤ) + K - 1) ∨
          (∃ i < nq, 0 < i ∧ c1 = nf + nm + i ∧ p1 + 1 = L1 ∧ d = -((M : ℤ) + K + nm + nq - 1 - 2 * i)) ∨
          (0 < nq ∧ c1 = nf + nm ∧ p1 + 1 = L1 ∧ d = -((M : ℤ) + 2 * K - 1)))
    (hb : (∃ a b : ℕ, a < M ∧ b < M ∧ k ≤ a ∧ d = (b : ℤ) - a) ∨
          (∃ j < nm, c2 = nf + j ∧ p2 = 0 ∧ d = (M : ℤ) - k + 1 + 2 * (nm - 1 - j)) ∨
          (∃ j < nm, c2 = nf + j ∧ p2 = 1 ∧ d = -((M : ℤ) + 1 + 2 * (nm - 1 - j))) ∨
          (∃ j < nm, c2 = nf + j ∧ p2 = 2 ∧ d = (M : ℤ) - k + 2 * (nm - 1 - j)) ∨
          (∃ i < nq, c2 = nf + nm + i ∧ p2 = 0 ∧ d = (M : ℤ) + 2 * K - 2 - 2 * i) ∨
          (∃ i < nq, c2 = nf + nm + i ∧ p2 = 1 ∧ d = -((M : ℤ) + 2 * K - 2 - nq - 2 * i)) ∨
          (∃ i < nq, c2 = nf + nm + i ∧ p2 = 2 ∧ d = (M : ℤ) + K - 2 - nq - 2 * i) ∨
          (∃ i < nq, 0 < i ∧ c2 = nf + nm + i ∧ p2 + 2 = L2 ∧ d = (M : ℤ) + nm + nq - 1 - 2 * i) ∨
          (0 < nq ∧ c2 = nf + nm ∧ p2 + 2 = L2 ∧ d = (M : ℤ) + K - 1) ∨
          (∃ i < nq, 0 < i ∧ c2 = nf + nm + i ∧ p2 + 1 = L2 ∧ d = -((M : ℤ) + K + nm + nq - 1 - 2 * i)) ∨
          (0 < nq ∧ c2 = nf + nm ∧ p2 + 1 = L2 ∧ d = -((M : ℤ) + 2 * K - 1))) :
    (∃ a b : ℕ, a < M ∧ b < M ∧ k ≤ a ∧ d = (b : ℤ) - a) ∨
    (c1 = c2 ∧ (p1 = p2 ∨ (p1 + 2 = L1 ∧ p2 + 2 = L2) ∨ (p1 + 1 = L1 ∧ p2 + 1 = L2))) := by
  rcases ha with ⟨a1, b1, ha1, hb1, hge1, hd1⟩ | ⟨j1, hj1, hc1, hp1, hd1⟩ |
      ⟨j1, hj1, hc1, hp1, hd1⟩ | ⟨j1, hj1, hc1, hp1, hd1⟩ |
      ⟨i1, hi1, hc1, hp1, hd1⟩ | ⟨i1, hi1, hc1, hp1, hd1⟩ |
      ⟨i1, hi1, hc1, hp1, hd1⟩ | ⟨i1, hi1, hpos1, hc1, hp1, hd1⟩ |
      ⟨hnq1, hc1, hp1, hd1⟩ | ⟨i1, hi1, hpos1, hc1, hp1, hd1⟩ |
      ⟨hnq1, hc1, hp1, hd1⟩
  · exact Or.inl ⟨a1, b1, ha1, hb1, hge1, hd1⟩
  all_goals
    rcases hb with ⟨a2, b2, ha2, hb2, hge2, hd2⟩ | ⟨j2, hj2, hc2, hp2, hd2⟩ |
        ⟨j2, hj2, hc2, hp2, hd2⟩ | ⟨j2, hj2, hc2, hp2, hd2⟩ |
        ⟨i2, hi2, hc2, hp2, hd2⟩ | ⟨i2, hi2, hc2, hp2, hd2⟩ |
        ⟨i2, hi2, hc2, hp2, hd2⟩ | ⟨i2, hi2, hpos2, hc2, hp2, hd2⟩ |
        ⟨hnq2, hc2, hp2, hd2⟩ | ⟨i2, hi2, hpos2, hc2, hp2, hd2⟩ |
        ⟨hnq2, hc2, hp2, hd2⟩
    · exact Or.inl ⟨a2, b2, ha2, hb2, hge2, hd2⟩
    all_goals omega

set_option maxHeartbeats 800000 in
/-- **Theorem U (Single Layer):**
Given `HasStateU ks_free (ks_q ++ ks_m)`, lengthen every cycle in `ks_m` by `+2`
(freezing it into `ks_free`) and every cycle in `ks_q` by `+4` (preserving exact `HasStateU`!). -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/arxiv-1908.11300.R2.lean#L1150-L1756 (via LTS Wiki)
private lemma theorem_u_layer {ks_free ks_q ks_m : List ℕ}
    (hU : HasStateU ks_free (ks_q ++ ks_m)) :
    HasStateU (ks_free ++ ks_m.map (· + 2)) (ks_q.map (· + 4)) := by
  rcases hU with ⟨h2, f, hf_inj, hact⟩
  let nf := ks_free.length
  let nq := ks_q.length
  let nm := ks_m.length
  let k := nq + nm
  let K := nm + 2 * nq
  let M := (ks_free ++ (ks_q ++ ks_m)).sum
  let ks' := (ks_free ++ ks_m.map (· + 2)) ++ ks_q.map (· + 4)
  have hM' : ks'.sum = M + 2 * K := by
    have hm_sum : (ks_m.map (· + 2)).sum = ks_m.sum + 2 * nm := list_sum_map_add_const ks_m 2
    have hq_sum : (ks_q.map (· + 4)).sum = ks_q.sum + 4 * nq := list_sum_map_add_const ks_q 4
    simp only [ks', M, K, List.sum_append, hm_sum, hq_sum]
    omega
  have h2q : ∀ i : Fin (ks_q.map (· + 4)).length, 2 ≤ (ks_q.map (· + 4))[i] := by
    intro i; simp
  have h2_q : ∀ i (hi : i < nq), 2 ≤ ks_q[i]'hi := fun i hi => by
    have h := h2 ⟨i, by simp; omega⟩
    simp only [Fin.getElem_fin, List.getElem_append_left hi] at h
    exact h
  have h2_m : ∀ j (hj : j < nm), 2 ≤ ks_m[j]'hj := fun j hj => by
    have h := h2 ⟨nq + j, by simp [nq]; omega⟩
    simp only [Fin.getElem_fin, nq, List.getElem_append_right (Nat.le_add_right ks_q.length j),
      Nat.add_sub_cancel_left] at h
    exact h
  have h2k_le_M : 2 * k ≤ M := by
    have hact_sum : 2 * (ks_q ++ ks_m).length ≤ (ks_q ++ ks_m).sum := by
      have : ∀ (l : List ℕ), (∀ i : Fin l.length, 2 ≤ l[i]) → 2 * l.length ≤ l.sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a tl ih =>
          have h0 : 2 ≤ a := hl ⟨0, by simp⟩
          have htl : ∀ i : Fin tl.length, 2 ≤ tl[i] := fun i => hl ⟨i.1 + 1, by simp⟩
          have := ih htl
          simp at this ⊢; omega
      exact this (ks_q ++ ks_m) h2
    simp only [M, k, nq, nm, List.sum_append, List.length_append] at hact_sum ⊢
    omega
  have hks'_b0 : ∀ (c : Fin ks'.length) (h1 : c.1 < nf),
      ks'[c] = ks_free[c.1]'h1 := fun c h1 => by
    have hlt1 : c.1 < (ks_free ++ ks_m.map (· + 2)).length := by simp; omega
    simp only [Fin.getElem_fin, ks']
    rw [List.getElem_append_left hlt1, List.getElem_append_left h1]
  have hks'_b1 : ∀ (c : Fin ks'.length) (h1 : ¬ c.1 < nf) (h2c : c.1 < nf + nm),
      ks'[c] = ks_m[c.1 - nf]'(by omega) + 2 := fun c h1 h2c => by
    have hlt1 : c.1 < (ks_free ++ ks_m.map (· + 2)).length := by simp; omega
    have hge1 : ks_free.length ≤ c.1 := by dsimp only [nf] at h1; omega
    simp only [Fin.getElem_fin, ks']
    rw [List.getElem_append_left hlt1, List.getElem_append_right hge1, List.getElem_map]
  have hks'_b2 : ∀ (c : Fin ks'.length) (h2c : ¬ c.1 < nf + nm),
      ks'[c] = ks_q[c.1 - (nf + nm)]'(by have := c.2; simp [ks'] at this; omega) + 4 := by
    intro c h2c
    have hge1 : (ks_free ++ ks_m.map (· + 2)).length ≤ c.1 := by
      simp only [List.length_append, List.length_map]; dsimp only [nf, nm] at *; omega
    simp only [Fin.getElem_fin, ks']
    rw [List.getElem_append_right hge1, List.getElem_map]
    congr 1
    exact list_getElem_eq_of_eq ks_q _ _ (by simp only [List.length_append, List.length_map]; dsimp only [nf, nm])
  have hold_b0 : ∀ (c : ℕ) (h1 : c < nf),
      (ks_free ++ (ks_q ++ ks_m))[c]'(by simp; omega) = ks_free[c]'h1 := fun c h1 =>
    List.getElem_append_left h1
  have hold_bm : ∀ (j : ℕ) (hj : j < nm),
      (ks_free ++ (ks_q ++ ks_m))[nf + (nq + j)]'(by simp [nf, nq]; omega) = ks_m[j]'hj := fun j hj => by
    rw [List.getElem_append_right (Nat.le_add_right ks_free.length _)]
    have hge2 : ks_q.length ≤ nf + (nq + j) - ks_free.length := by dsimp only [nf, nq]; omega
    rw [List.getElem_append_right hge2]
    exact list_getElem_eq_of_eq ks_m _ _ (by dsimp only [nf, nq]; omega)
  have hold_bq : ∀ (i : ℕ) (hi : i < nq),
      (ks_free ++ (ks_q ++ ks_m))[nf + i]'(by simp [nf]; omega) = ks_q[i]'hi := fun i hi => by
    rw [List.getElem_append_right (Nat.le_add_right ks_free.length i)]
    have hlt2 : nf + i - ks_free.length < ks_q.length := by dsimp only [nf]; omega
    rw [List.getElem_append_left hlt2]
    exact list_getElem_eq_of_eq ks_q _ _ (by dsimp only [nf]; omega)
  have hact_old : ∀ (i : ℕ) (hi : i < k),
      ∃ (hc : nf + i < (ks_free ++ (ks_q ++ ks_m)).length)
        (hL : 2 ≤ (ks_free ++ (ks_q ++ ks_m))[nf + i]'hc),
        (f ⟨⟨nf + i, hc⟩, ⟨0, by simp only [Fin.getElem_fin]; omega⟩⟩ : ℕ) = i ∧
        (f ⟨⟨nf + i, hc⟩, ⟨1, by simp only [Fin.getElem_fin]; omega⟩⟩ : ℕ) = M - 2 - i := by
    intro i hi
    have hi' : i < (ks_q ++ ks_m).length := by simp [k, nq, nm] at hi ⊢; exact hi
    have hc : nf + i < (ks_free ++ (ks_q ++ ks_m)).length := by simp [nf]; omega
    have hL : 2 ≤ (ks_free ++ (ks_q ++ ks_m))[nf + i]'hc := by
      have h := h2 ⟨i, hi'⟩
      simp only [Fin.getElem_fin] at h
      rw [List.getElem_append_right (Nat.le_add_right ks_free.length i)]
      rwa [list_getElem_eq_of_eq (ks_q ++ ks_m) _ hi' (by simp)]
    have ha := hact ⟨i, hi'⟩
    exact ⟨hc, hL, ha.1, ha.2⟩
  have hlt_k_eq : ∀ v : Vert (ks_free ++ (ks_q ++ ks_m)), (f v : ℕ) < k →
      ∃ (hc : nf + (f v : ℕ) < (ks_free ++ (ks_q ++ ks_m)).length)
        (hL : 2 ≤ (ks_free ++ (ks_q ++ ks_m))[nf + (f v : ℕ)]'hc),
        v = ⟨⟨nf + (f v : ℕ), hc⟩, ⟨0, by simp only [Fin.getElem_fin]; omega⟩⟩ := by
    intro v hv
    rcases hact_old (f v : ℕ) hv with ⟨hc, hL, h0, _⟩
    refine ⟨hc, hL, ?_⟩
    apply f.injective
    ext; exact h0.symm
  let oldVert_of : Vert ks' → Option (Vert (ks_free ++ (ks_q ++ ks_m))) := fun v =>
    if h1 : v.1.1 < nf then
      some ⟨⟨v.1.1, by simp; omega⟩,
        ⟨v.2.1, by
          have hv2 := v.2.2
          have ha := hks'_b0 v.1 h1
          have hb := hold_b0 v.1.1 h1
          simp only [Fin.getElem_fin] at ha hv2 ⊢; omega⟩⟩
    else if h2c : v.1.1 < nf + nm then
      let j := v.1.1 - nf
      have hj : j < nm := by omega
      have hLm := h2_m j hj
      have ha := hks'_b1 v.1 h1 h2c
      have hb := hold_bm j hj
      if v.2.1 = 0 then
        some ⟨⟨nf + (nq + j), by simp [nf, nq]; omega⟩,
          ⟨0, by simp only [Fin.getElem_fin]; omega⟩⟩
      else if 3 ≤ v.2.1 then
        some ⟨⟨nf + (nq + j), by simp [nf, nq]; omega⟩,
          ⟨v.2.1 - 2, by have hv2 : v.2.1 < ks'[v.1] := v.2.2; simp only [Fin.getElem_fin]; rw [hb]; dsimp only [j] at *; omega⟩⟩
      else none
    else
      let i := v.1.1 - (nf + nm)
      have hi : i < nq := by have := v.1.2; simp [ks'] at this; omega
      have hLq := h2_q i hi
      have ha := hks'_b2 v.1 h2c
      have hb := hold_bq i hi
      if hp3 : 3 ≤ v.2.1 ∧ v.2.1 + 2 < ks'[v.1] then
        some ⟨⟨nf + i, by simp [nf]; omega⟩,
          ⟨v.2.1 - 2, by simp only [Fin.getElem_fin]; rw [hb]; dsimp only [i] at *; omega⟩⟩
      else if v.2.1 + 2 = ks'[v.1] then
        some ⟨⟨nf + i, by simp [nf]; omega⟩,
          ⟨0, by simp only [Fin.getElem_fin]; omega⟩⟩
      else none
  let gVal : Vert ks' → ℕ := fun v =>
    match oldVert_of v with
    | some u => (f u : ℕ) + K
    | none =>
      if v.1.1 < nf + nm then
        let j := v.1.1 - nf
        if v.2.1 = 1 then M + K + (nm - 1 - j)
        else 2 * nq + j
      else
        let i := v.1.1 - (nf + nm)
        if v.2.1 = 0 then i
        else if v.2.1 = 1 then M + 2 * K - 2 - i
        else if v.2.1 = 2 then nq + i
        else if i = 0 then M + 2 * K - 1
        else M + K + nm + (nq - 1 - i)
  have hK_def : K = nm + 2 * nq := rfl
  have hk_def : k = nq + nm := rfl
  have hold_cases : ∀ v : Vert ks',
      (∃ u, oldVert_of v = some u ∧
        ((v.1.1 < nf ∧ u.1.1 = v.1.1 ∧ u.2.1 = v.2.1) ∨
         (nf ≤ v.1.1 ∧ v.1.1 < nf + nm ∧ v.2.1 = 0 ∧ u.1.1 = nf + nq + (v.1.1 - nf) ∧ u.2.1 = 0) ∨
         (nf ≤ v.1.1 ∧ v.1.1 < nf + nm ∧ 3 ≤ v.2.1 ∧ u.1.1 = nf + nq + (v.1.1 - nf) ∧ u.2.1 = v.2.1 - 2) ∨
         (nf + nm ≤ v.1.1 ∧ v.1.1 < nf + nm + nq ∧ 3 ≤ v.2.1 ∧ v.2.1 + 2 < ks'[v.1] ∧
           u.1.1 = nf + (v.1.1 - (nf + nm)) ∧ u.2.1 = v.2.1 - 2) ∨
         (nf + nm ≤ v.1.1 ∧ v.1.1 < nf + nm + nq ∧ v.2.1 + 2 = ks'[v.1] ∧
           u.1.1 = nf + (v.1.1 - (nf + nm)) ∧ u.2.1 = 0))) ∨
      (oldVert_of v = none ∧
        ((nf ≤ v.1.1 ∧ v.1.1 < nf + nm ∧ (v.2.1 = 1 ∨ v.2.1 = 2)) ∨
         (nf + nm ≤ v.1.1 ∧ v.1.1 < nf + nm + nq ∧
           (v.2.1 = 0 ∨ v.2.1 = 1 ∨ v.2.1 = 2 ∨ v.2.1 + 1 = ks'[v.1])))) := by
    intro v
    have hv1 := v.1.2; have hv2 := v.2.2
    simp only [ks', List.length_append, List.length_map] at hv1
    by_cases h1 : v.1.1 < nf
    · left; refine ⟨_, by dsimp only [oldVert_of]; rw [dif_pos h1], Or.inl ⟨h1, rfl, rfl⟩⟩
    · by_cases h2c : v.1.1 < nf + nm
      · by_cases hp0 : v.2.1 = 0
        · left; refine ⟨_, by dsimp only [oldVert_of]; rw [dif_neg h1, dif_pos h2c, if_pos hp0],
            Or.inr (Or.inl ⟨by omega, h2c, hp0, by dsimp only; omega, rfl⟩)⟩
        · by_cases hp3 : 3 ≤ v.2.1
          · left; refine ⟨_, by dsimp only [oldVert_of]; rw [dif_neg h1, dif_pos h2c, if_neg hp0, if_pos hp3],
              Or.inr (Or.inr (Or.inl ⟨by omega, h2c, hp3, by dsimp only; omega, rfl⟩))⟩
          · right; refine ⟨by dsimp only [oldVert_of]; rw [dif_neg h1, dif_pos h2c, if_neg hp0, if_neg hp3],
              Or.inl ⟨by omega, h2c, by omega⟩⟩
      · have hv_hi : v.1.1 < nf + nm + nq := by dsimp only [nf, nm, nq]; omega
        by_cases hp3 : 3 ≤ v.2.1 ∧ v.2.1 + 2 < ks'[v.1]
        · left; refine ⟨_, by dsimp only [oldVert_of]; rw [dif_neg h1, dif_neg h2c, dif_pos hp3],
            Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hv_hi, hp3.1, hp3.2, rfl, rfl⟩)))⟩
        · by_cases hpL2 : v.2.1 + 2 = ks'[v.1]
          · left; refine ⟨_, by dsimp only [oldVert_of]; rw [dif_neg h1, dif_neg h2c, dif_neg hp3, if_pos hpL2],
              Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hv_hi, hpL2, rfl, rfl⟩)))⟩
          · right; refine ⟨by dsimp only [oldVert_of]; rw [dif_neg h1, dif_neg h2c, dif_neg hp3, if_neg hpL2],
              Or.inr ⟨by omega, hv_hi, by omega⟩⟩
  have hgVal_lt : ∀ v : Vert ks', gVal v < M + 2 * K := by
    intro v; dsimp only [gVal]
    rcases hold_cases v with ⟨u, ho, _⟩ | ⟨ho, ⟨ha, hb, _⟩ | ⟨ha, hb, _⟩⟩
    · rw [ho]; dsimp only; have hu : (f u : ℕ) < M := (f u).2; omega
    · rw [ho]; dsimp only; rw [if_pos hb]; split_ifs <;> omega
    · rw [ho]; dsimp only; rw [if_neg (by omega)]; split_ifs <;> omega
  have hold_inj : ∀ v₁ v₂ u, oldVert_of v₁ = some u → oldVert_of v₂ = some u → v₁ = v₂ := by
    intro v₁ v₂ u h₁ h₂
    rcases hold_cases v₁ with ⟨u₁, ho₁, hc₁⟩ | ⟨ho₁, _⟩
    · rcases hold_cases v₂ with ⟨u₂, ho₂, hc₂⟩ | ⟨ho₂, _⟩
      · have hu₁ : u₁ = u := Option.some.inj (ho₁.symm.trans h₁)
        have hu₂ : u₂ = u := Option.some.inj (ho₂.symm.trans h₂)
        subst hu₁; subst hu₂
        rcases hc₁ with ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;>
        rcases hc₂ with ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _⟩
        all_goals try omega
        all_goals
          have hceq : v₁.1.1 = v₂.1.1 := by omega
          have hL_eq : ks'[v₁.1] = ks'[v₂.1] := congrArg (fun c : Fin ks'.length => ks'[c]) (Fin.ext hceq)
          exact vert_ext hceq (by omega)
      · rw [ho₂] at h₂; cases h₂
    · rw [ho₁] at h₁; cases h₁
  have hnone_val : ∀ v : Vert ks', oldVert_of v = none →
      (∃ j < nm, v.1.1 = nf + j ∧ v.2.1 = 1 ∧ gVal v = M + K + (nm - 1 - j)) ∨
      (∃ j < nm, v.1.1 = nf + j ∧ v.2.1 = 2 ∧ gVal v = 2 * nq + j) ∨
      (∃ i < nq, v.1.1 = nf + nm + i ∧ v.2.1 = 0 ∧ gVal v = i) ∨
      (∃ i < nq, v.1.1 = nf + nm + i ∧ v.2.1 = 1 ∧ gVal v = M + 2 * K - 2 - i) ∨
      (∃ i < nq, v.1.1 = nf + nm + i ∧ v.2.1 = 2 ∧ gVal v = nq + i) ∨
      (0 < nq ∧ v.1.1 = nf + nm ∧ v.2.1 + 1 = ks'[v.1] ∧ gVal v = M + 2 * K - 1) ∨
      (∃ i < nq, 0 < i ∧ v.1.1 = nf + nm + i ∧ v.2.1 + 1 = ks'[v.1] ∧
        gVal v = M + K + nm + (nq - 1 - i)) := by
    intro v hv
    rcases hold_cases v with ⟨_, ho, _⟩ | ⟨_, ⟨ha, hb, hp | hp⟩ | ⟨ha, hb, hp | hp | hp | hp⟩⟩
    · rw [ho] at hv; cases hv
    · left; refine ⟨v.1.1 - nf, by omega, by omega, hp, ?_⟩
      dsimp only [gVal]; rw [hv, if_pos hb, if_pos hp]
    · right; left; refine ⟨v.1.1 - nf, by omega, by omega, hp, ?_⟩
      dsimp only [gVal]; rw [hv, if_pos hb, if_neg (by omega)]
    · right; right; left; refine ⟨v.1.1 - (nf + nm), by omega, by omega, hp, ?_⟩
      dsimp only [gVal]; rw [hv, if_neg (by omega), if_pos hp]
    · right; right; right; left; refine ⟨v.1.1 - (nf + nm), by omega, by omega, hp, ?_⟩
      dsimp only [gVal]; rw [hv, if_neg (by omega), if_neg (by omega), if_pos hp]
    · right; right; right; right; left; refine ⟨v.1.1 - (nf + nm), by omega, by omega, hp, ?_⟩
      dsimp only [gVal]; rw [hv, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hp]
    · have hLq := h2_q (v.1.1 - (nf + nm)) (by omega)
      have hL := hks'_b2 v.1 (by omega)
      by_cases hi0 : v.1.1 - (nf + nm) = 0
      · right; right; right; right; right; left
        refine ⟨by omega, by omega, hp, ?_⟩
        dsimp only [gVal]
        rw [hv, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hi0]
      · right; right; right; right; right; right
        refine ⟨v.1.1 - (nf + nm), by omega, by omega, by omega, hp, ?_⟩
        dsimp only [gVal]
        rw [hv, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hi0]
  have hgVal_inj : Function.Injective gVal := by
    intro v₁ v₂ heq
    have hnone_range : ∀ v, oldVert_of v = none → gVal v < K ∨ M + K ≤ gVal v := by
      intro v hv
      rcases hnone_val v hv with ⟨_, _, _, _, hg⟩ | ⟨_, _, _, _, hg⟩ |
        ⟨_, _, _, _, hg⟩ | ⟨_, _, _, _, hg⟩ | ⟨_, _, _, _, hg⟩ |
        ⟨_, _, _, hg⟩ | ⟨_, _, _, _, _, hg⟩ <;> omega
    cases ho₁ : oldVert_of v₁ with
    | some u₁ =>
      cases ho₂ : oldVert_of v₂ with
      | some u₂ =>
        have hgv1 : gVal v₁ = (f u₁ : ℕ) + K := by dsimp only [gVal]; rw [ho₁]
        have hgv2 : gVal v₂ = (f u₂ : ℕ) + K := by dsimp only [gVal]; rw [ho₂]
        have hu : u₁ = u₂ := f.injective (by ext; omega)
        subst hu; exact hold_inj v₁ v₂ u₁ ho₁ ho₂
      | none =>
        have hgv1 : gVal v₁ = (f u₁ : ℕ) + K := by dsimp only [gVal]; rw [ho₁]
        have hu1 : (f u₁ : ℕ) < M := (f u₁).2
        have hr := hnone_range v₂ ho₂
        omega
    | none =>
      cases ho₂ : oldVert_of v₂ with
      | some u₂ =>
        have hgv2 : gVal v₂ = (f u₂ : ℕ) + K := by dsimp only [gVal]; rw [ho₂]
        have hu2 : (f u₂ : ℕ) < M := (f u₂).2
        have hr := hnone_range v₁ ho₁
        omega
      | none =>
        have h1 := hnone_val v₁ ho₁
        have h2 := hnone_val v₂ ho₂
        have ⟨hceq, hpeq⟩ := theorem_u_none_inj M K nf nm nq v₁.1.1 v₁.2.1 ks'[v₁.1] v₂.1.1 v₂.2.1 ks'[v₂.1]
          (gVal v₁) rfl h2k_le_M h1 (by rw [heq]; exact h2)
        have hL_eq : ks'[v₁.1] = ks'[v₂.1] := congrArg (fun c : Fin ks'.length => ks'[c]) (Fin.ext hceq)
        exact vert_ext hceq (by rcases hpeq with h | ⟨h1p, h2p⟩ <;> omega)
  let gFin : Vert ks' → Fin ks'.sum := fun v => ⟨gVal v, by rw [hM']; exact hgVal_lt v⟩
  have hgFin_inj : Function.Injective gFin := fun v₁ v₂ h => hgVal_inj (congrArg Fin.val h)
  have hcard' : Fintype.card (Vert ks') = Fintype.card (Fin ks'.sum) := by
    rw [card_vert_eq_sum, Fintype.card_fin]
  let f' : Vert ks' ≃ Fin ks'.sum :=
    Equiv.ofBijective gFin ((Fintype.bijective_iff_injective_and_card gFin).mpr ⟨hgFin_inj, hcard'⟩)
  have harc : ∀ v : Vert ks',
      (∃ u : Vert (ks_free ++ (ks_q ++ ks_m)),
        oldVert_of v = some u ∧ oldVert_of (next v) = some (next u) ∧
        k ≤ (f u : ℕ) ∧
        ((gVal (next v) : ℤ) - gVal v) = ((f (next u) : ℕ) : ℤ) - (f u : ℕ)) ∨
      (∃ j < nm, v.1.1 = nf + j ∧ v.2.1 = 0 ∧
        ((gVal (next v) : ℤ) - gVal v) = (M : ℤ) - k + 1 + 2 * (nm - 1 - j)) ∨
      (∃ j < nm, v.1.1 = nf + j ∧ v.2.1 = 1 ∧
        ((gVal (next v) : ℤ) - gVal v) = -((M : ℤ) + 1 + 2 * (nm - 1 - j))) ∨
      (∃ j < nm, v.1.1 = nf + j ∧ v.2.1 = 2 ∧
        ((gVal (next v) : ℤ) - gVal v) = (M : ℤ) - k + 2 * (nm - 1 - j)) ∨
      (∃ i < nq, v.1.1 = nf + nm + i ∧ v.2.1 = 0 ∧
        ((gVal (next v) : ℤ) - gVal v) = (M : ℤ) + 2 * K - 2 - 2 * i) ∨
      (∃ i < nq, v.1.1 = nf + nm + i ∧ v.2.1 = 1 ∧
        ((gVal (next v) : ℤ) - gVal v) = -((M : ℤ) + 2 * K - 2 - nq - 2 * i)) ∨
      (∃ i < nq, v.1.1 = nf + nm + i ∧ v.2.1 = 2 ∧
        ((gVal (next v) : ℤ) - gVal v) = (M : ℤ) + K - 2 - nq - 2 * i) ∨
      (∃ i < nq, 0 < i ∧ v.1.1 = nf + nm + i ∧ v.2.1 + 2 = ks'[v.1] ∧
        ((gVal (next v) : ℤ) - gVal v) = (M : ℤ) + nm + nq - 1 - 2 * i) ∨
      (0 < nq ∧ v.1.1 = nf + nm ∧ v.2.1 + 2 = ks'[v.1] ∧
        ((gVal (next v) : ℤ) - gVal v) = (M : ℤ) + K - 1) ∨
      (∃ i < nq, 0 < i ∧ v.1.1 = nf + nm + i ∧ v.2.1 + 1 = ks'[v.1] ∧
        ((gVal (next v) : ℤ) - gVal v) = -((M : ℤ) + K + nm + nq - 1 - 2 * i)) ∨
      (0 < nq ∧ v.1.1 = nf + nm ∧ v.2.1 + 1 = ks'[v.1] ∧
        ((gVal (next v) : ℤ) - gVal v) = -((M : ℤ) + 2 * K - 1)) := by
    intro v
    have hv1 := v.1.2; have hv2 := v.2.2
    have hnv : (next v).2.1 = if v.2.1 + 1 < ks'[v.1] then v.2.1 + 1 else 0 := finRotate_val_eq _ v.2
    have hnv1 : (next v).1 = v.1 := rfl
    have hnv_c : (next v).1.1 = v.1.1 := rfl
    have hL_nv : ks'[(next v).1] = ks'[v.1] := rfl
    simp only [ks', List.length_append, List.length_map] at hv1
    by_cases h1 : v.1.1 < nf
    · left
      have hc_old : v.1.1 < (ks_free ++ (ks_q ++ ks_m)).length := by simp; omega
      have hlen_eq : ks'[v.1] = (ks_free ++ (ks_q ++ ks_m))[v.1.1]'hc_old :=
        (hks'_b0 v.1 h1).trans (hold_b0 v.1.1 h1).symm
      let u : Vert (ks_free ++ (ks_q ++ ks_m)) :=
        ⟨⟨v.1.1, hc_old⟩, ⟨v.2.1, by simp only [Fin.getElem_fin]; omega⟩⟩
      have ho1 : oldVert_of v = some u := by
        dsimp only [oldVert_of, u]; rw [dif_pos h1]
      have ho2 : oldVert_of (next v) = some (next u) := by
        dsimp only [oldVert_of, u, next]; rw [dif_pos h1]
        congr 1
        refine vert_ext (a := _) (b := _) rfl ?_
        simp only [finRotate_val_eq, Fin.getElem_fin]
        by_cases hlt : v.2.1 + 1 < ks'[v.1]
        · rw [if_pos (by simp only [Fin.getElem_fin] at hlt; exact hlt),
              if_pos (by rw [← hlen_eq]; exact hlt)]
        · rw [if_neg (by simp only [Fin.getElem_fin] at hlt; exact hlt),
              if_neg (by rw [← hlen_eq]; exact hlt)]
      have hge : k ≤ (f u : ℕ) := by
        by_contra hlt; push Not at hlt
        rcases hlt_k_eq u hlt with ⟨_, _, heq⟩
        have := congrArg (fun x : Vert _ => x.1.1) heq
        dsimp only [u] at this; omega
      refine ⟨u, ho1, ho2, hge, ?_⟩
      have hgv1 : gVal v = (f u : ℕ) + K := by dsimp only [gVal]; rw [ho1]
      have hgv2 : gVal (next v) = (f (next u) : ℕ) + K := by dsimp only [gVal]; rw [ho2]
      omega
    · by_cases h2c : v.1.1 < nf + nm
      · let j := v.1.1 - nf
        have hj : j < nm := by omega
        have hLm : 2 ≤ ks_m[j]'hj := h2_m j hj
        have hc : nf + (nq + j) < (ks_free ++ (ks_q ++ ks_m)).length := by simp [nf, nq]; omega
        have hL_ks' : ks'[v.1] = ks_m[j]'hj + 2 := hks'_b1 v.1 h1 h2c
        have hL_old : (ks_free ++ (ks_q ++ ks_m))[nf + (nq + j)]'hc = ks_m[j]'hj := hold_bm j hj
        rcases hact_old (nq + j) (by omega) with ⟨hc', hL', hf0, hf1⟩
        by_cases hp0 : v.2.1 = 0
        · right; left
          have hnp : (next v).2.1 = 1 := by rw [hnv, if_pos (by omega)]; omega
          have ho1 : oldVert_of v = some ⟨⟨nf + (nq + j), hc⟩, ⟨0, by simp only [Fin.getElem_fin]; omega⟩⟩ := by
            dsimp only [oldVert_of]; rw [dif_neg h1, dif_pos h2c, if_pos hp0]
          have ho2 : oldVert_of (next v) = none := by
            dsimp only [oldVert_of]
            rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_pos (show (next v).1.1 < nf + nm from h2c),
              if_neg (by omega), if_neg (by omega)]
          have hgv1 : gVal v = (nq + j) + K := by dsimp only [gVal]; rw [ho1]; dsimp only; exact congrArg (· + K) hf0
          have hgv2 : gVal (next v) = M + K + (nm - 1 - j) := by
            dsimp only [gVal]; rw [ho2]; dsimp only
            rw [if_pos (show (next v).1.1 < nf + nm from h2c), if_pos hnp]; rfl
          refine ⟨j, hj, by omega, hp0, ?_⟩; omega
        · by_cases hp1 : v.2.1 = 1
          · right; right; left
            have hnp : (next v).2.1 = 2 := by rw [hnv, if_pos (by omega)]; omega
            have ho1 : oldVert_of v = none := by
              dsimp only [oldVert_of]; rw [dif_neg h1, dif_pos h2c, if_neg hp0, if_neg (by omega)]
            have ho2 : oldVert_of (next v) = none := by
              dsimp only [oldVert_of]
              rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_pos (show (next v).1.1 < nf + nm from h2c),
                if_neg (by omega), if_neg (by omega)]
            have hgv1 : gVal v = M + K + (nm - 1 - j) := by
              dsimp only [gVal]; rw [ho1]; dsimp only; rw [if_pos h2c, if_pos hp1]
            have hgv2 : gVal (next v) = 2 * nq + j := by
              dsimp only [gVal]; rw [ho2]; dsimp only
              rw [if_pos (show (next v).1.1 < nf + nm from h2c), if_neg (by omega)]; rfl
            refine ⟨j, hj, by omega, hp1, ?_⟩; omega
          · by_cases hp2 : v.2.1 = 2
            · right; right; right; left
              have hnp : (next v).2.1 = 3 := by rw [hnv, if_pos (by omega)]; omega
              have ho1 : oldVert_of v = none := by
                dsimp only [oldVert_of]; rw [dif_neg h1, dif_pos h2c, if_neg hp0, if_neg (by omega)]
              have ho2 : oldVert_of (next v) = some ⟨⟨nf + (nq + j), hc⟩, ⟨1, by simp only [Fin.getElem_fin]; omega⟩⟩ := by
                dsimp only [oldVert_of]
                rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_pos (show (next v).1.1 < nf + nm from h2c),
                  if_neg (by omega), if_pos (by omega)]
                congr 1; exact vert_ext (by dsimp only; omega) (by dsimp only; omega)
              have hgv1 : gVal v = 2 * nq + j := by
                dsimp only [gVal]; rw [ho1]; dsimp only; rw [if_pos h2c, if_neg (by omega)]
              have hgv2 : gVal (next v) = (M - 2 - (nq + j)) + K := by
                dsimp only [gVal]; rw [ho2]; dsimp only; exact congrArg (· + K) hf1
              refine ⟨j, hj, by omega, hp2, ?_⟩; omega
            · left
              have hp3 : 3 ≤ v.2.1 := by omega
              let u : Vert (ks_free ++ (ks_q ++ ks_m)) :=
                ⟨⟨nf + (nq + j), hc⟩, ⟨v.2.1 - 2, by simp only [Fin.getElem_fin]; omega⟩⟩
              have ho1 : oldVert_of v = some u := by
                dsimp only [oldVert_of, u]; rw [dif_neg h1, dif_pos h2c, if_neg hp0, if_pos hp3]
              have ho2 : oldVert_of (next v) = some (next u) := by
                by_cases hlast : v.2.1 + 1 < ks'[v.1]
                · have hnp : (next v).2.1 = v.2.1 + 1 := by rw [hnv, if_pos hlast]
                  dsimp only [oldVert_of]
                  rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_pos (show (next v).1.1 < nf + nm from h2c),
                    if_neg (by omega), if_pos (by omega)]
                  congr 1; refine vert_ext (a := _) (b := _) (by dsimp only [u, next]) ?_
                  dsimp only [u, next]; simp only [finRotate_val_eq, Fin.getElem_fin, hL_old]
                  rw [if_pos (by omega), if_pos (by omega)]; omega
                · have hnp : (next v).2.1 = 0 := by rw [hnv, if_neg hlast]
                  dsimp only [oldVert_of]
                  rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_pos (show (next v).1.1 < nf + nm from h2c),
                    if_pos hnp]
                  congr 1; refine vert_ext (a := _) (b := _) (by dsimp only [u, next]) ?_
                  dsimp only [u, next]; simp only [finRotate_val_eq, Fin.getElem_fin, hL_old]
                  rw [if_neg (by omega)]
              have hge : k ≤ (f u : ℕ) := by
                by_contra hlt; push Not at hlt
                rcases hlt_k_eq u hlt with ⟨_, _, heq⟩
                have := congrArg (fun x : Vert _ => x.2.1) heq
                dsimp only [u] at this; omega
              have hgv1 : gVal v = (f u : ℕ) + K := by dsimp only [gVal]; rw [ho1]
              have hgv2 : gVal (next v) = (f (next u) : ℕ) + K := by dsimp only [gVal]; rw [ho2]
              refine ⟨u, ho1, ho2, hge, ?_⟩; omega
      · let i := v.1.1 - (nf + nm)
        have hi : i < nq := by omega
        have hLq : 2 ≤ ks_q[i]'hi := h2_q i hi
        have hc : nf + i < (ks_free ++ (ks_q ++ ks_m)).length := by simp [nf]; omega
        have hL_ks' : ks'[v.1] = ks_q[i]'hi + 4 := hks'_b2 v.1 h2c
        have hL_old : (ks_free ++ (ks_q ++ ks_m))[nf + i]'hc = ks_q[i]'hi := hold_bq i hi
        rcases hact_old i (by omega) with ⟨hc', hL', hf0, hf1⟩
        by_cases hp0 : v.2.1 = 0
        · right; right; right; right; left
          have hnp : (next v).2.1 = 1 := by rw [hnv, if_pos (by omega)]; omega
          have ho1 : oldVert_of v = none := by
            dsimp only [oldVert_of]; rw [dif_neg h1, dif_neg h2c, dif_neg (by omega), if_neg (by omega)]
          have ho2 : oldVert_of (next v) = none := by
            dsimp only [oldVert_of]
            rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_neg (show ¬ (next v).1.1 < nf + nm from h2c),
              dif_neg (by omega), if_neg (by omega)]
          have hgv1 : gVal v = i := by dsimp only [gVal]; rw [ho1]; dsimp only; rw [if_neg h2c, if_pos hp0]
          have hgv2 : gVal (next v) = M + 2 * K - 2 - i := by
            dsimp only [gVal]; rw [ho2]; dsimp only
            rw [if_neg (show ¬ (next v).1.1 < nf + nm from h2c), if_neg (by omega), if_pos hnp]; rfl
          refine ⟨i, hi, by omega, hp0, ?_⟩; omega
        · by_cases hp1 : v.2.1 = 1
          · right; right; right; right; right; left
            have hnp : (next v).2.1 = 2 := by rw [hnv, if_pos (by omega)]; omega
            have ho1 : oldVert_of v = none := by
              dsimp only [oldVert_of]; rw [dif_neg h1, dif_neg h2c, dif_neg (by omega), if_neg (by omega)]
            have ho2 : oldVert_of (next v) = none := by
              dsimp only [oldVert_of]
              rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_neg (show ¬ (next v).1.1 < nf + nm from h2c),
                dif_neg (by omega), if_neg (by omega)]
            have hgv1 : gVal v = M + 2 * K - 2 - i := by
              dsimp only [gVal]; rw [ho1]; dsimp only; rw [if_neg h2c, if_neg (by omega), if_pos hp1]
            have hgv2 : gVal (next v) = nq + i := by
              dsimp only [gVal]; rw [ho2]; dsimp only
              rw [if_neg (show ¬ (next v).1.1 < nf + nm from h2c), if_neg (by omega), if_neg (by omega), if_pos hnp]; rfl
            refine ⟨i, hi, by omega, hp1, ?_⟩; omega
          · by_cases hp2 : v.2.1 = 2
            · right; right; right; right; right; right; left
              have hnp : (next v).2.1 = 3 := by rw [hnv, if_pos (by omega)]; omega
              have ho1 : oldVert_of v = none := by
                dsimp only [oldVert_of]; rw [dif_neg h1, dif_neg h2c, dif_neg (by omega), if_neg (by omega)]
              have ho2 : oldVert_of (next v) = some ⟨⟨nf + i, hc⟩, ⟨1, by simp only [Fin.getElem_fin]; omega⟩⟩ := by
                dsimp only [oldVert_of]
                rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_neg (show ¬ (next v).1.1 < nf + nm from h2c),
                  dif_pos (by omega)]
                congr 1; exact vert_ext (by dsimp only; omega) (by dsimp only; omega)
              have hgv1 : gVal v = nq + i := by
                dsimp only [gVal]; rw [ho1]; dsimp only; rw [if_neg h2c, if_neg (by omega), if_neg (by omega), if_pos hp2]
              have hgv2 : gVal (next v) = (M - 2 - i) + K := by
                dsimp only [gVal]; rw [ho2]; dsimp only; exact congrArg (· + K) hf1
              refine ⟨i, hi, by omega, hp2, ?_⟩; omega
            · by_cases hpL2 : v.2.1 + 2 = ks'[v.1]
              · have hnp : (next v).2.1 = v.2.1 + 1 := by rw [hnv, if_pos (by omega)]
                have ho1 : oldVert_of v = some ⟨⟨nf + i, hc⟩, ⟨0, by simp only [Fin.getElem_fin]; omega⟩⟩ := by
                  dsimp only [oldVert_of]; rw [dif_neg h1, dif_neg h2c, dif_neg (by omega), if_pos hpL2]
                have ho2 : oldVert_of (next v) = none := by
                  dsimp only [oldVert_of]
                  rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_neg (show ¬ (next v).1.1 < nf + nm from h2c),
                    dif_neg (by omega), if_neg (by omega)]
                have hgv1 : gVal v = i + K := by dsimp only [gVal]; rw [ho1]; dsimp only; exact congrArg (· + K) hf0
                by_cases hi0 : i = 0
                · right; right; right; right; right; right; right; right; left
                  have hgv2 : gVal (next v) = M + 2 * K - 1 := by
                    dsimp only [gVal]; rw [ho2]; dsimp only
                    rw [if_neg (show ¬ (next v).1.1 < nf + nm from h2c), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      if_pos (show (next v).1.1 - (nf + nm) = 0 from hi0)]
                  refine ⟨by omega, by omega, hpL2, ?_⟩; omega
                · right; right; right; right; right; right; right; left
                  have hgv2 : gVal (next v) = M + K + nm + (nq - 1 - i) := by
                    dsimp only [gVal]; rw [ho2]; dsimp only
                    rw [if_neg (show ¬ (next v).1.1 < nf + nm from h2c), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      if_neg (show ¬ (next v).1.1 - (nf + nm) = 0 from hi0)]; rfl
                  refine ⟨i, hi, by omega, by omega, hpL2, ?_⟩; omega
              · by_cases hpL3 : v.2.1 + 1 = ks'[v.1]
                · have hnp : (next v).2.1 = 0 := by rw [hnv, if_neg (by omega)]
                  have ho1 : oldVert_of v = none := by
                    dsimp only [oldVert_of]; rw [dif_neg h1, dif_neg h2c, dif_neg (by omega), if_neg (by omega)]
                  have ho2 : oldVert_of (next v) = none := by
                    dsimp only [oldVert_of]
                    rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_neg (show ¬ (next v).1.1 < nf + nm from h2c),
                      dif_neg (by omega), if_neg (by omega)]
                  have hgv2 : gVal (next v) = i := by
                    dsimp only [gVal]; rw [ho2]; dsimp only
                    rw [if_neg (show ¬ (next v).1.1 < nf + nm from h2c), if_pos hnp]; rfl
                  by_cases hi0 : i = 0
                  · right; right; right; right; right; right; right; right; right; right
                    have hgv1 : gVal v = M + 2 * K - 1 := by
                      dsimp only [gVal]; rw [ho1]; dsimp only
                      rw [if_neg h2c, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hi0]
                    refine ⟨by omega, by omega, hpL3, ?_⟩; omega
                  · right; right; right; right; right; right; right; right; right; left
                    have hgv1 : gVal v = M + K + nm + (nq - 1 - i) := by
                      dsimp only [gVal]; rw [ho1]; dsimp only
                      rw [if_neg h2c, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hi0]
                    refine ⟨i, hi, by omega, by omega, hpL3, ?_⟩; omega
                · left
                  have hp3 : 3 ≤ v.2.1 ∧ v.2.1 + 2 < ks'[v.1] := by omega
                  let u : Vert (ks_free ++ (ks_q ++ ks_m)) :=
                    ⟨⟨nf + i, hc⟩, ⟨v.2.1 - 2, by simp only [Fin.getElem_fin]; omega⟩⟩
                  have ho1 : oldVert_of v = some u := by
                    dsimp only [oldVert_of, u]; rw [dif_neg h1, dif_neg h2c, dif_pos hp3]
                  have ho2 : oldVert_of (next v) = some (next u) := by
                    have hnp : (next v).2.1 = v.2.1 + 1 := by rw [hnv, if_pos (by omega)]
                    by_cases hlast : v.2.1 + 3 = ks'[v.1]
                    · dsimp only [oldVert_of]
                      rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_neg (show ¬ (next v).1.1 < nf + nm from h2c),
                        dif_neg (by omega), if_pos (by omega)]
                      congr 1; refine vert_ext (a := _) (b := _) (by dsimp only [u, next]) ?_
                      dsimp only [u, next]; simp only [finRotate_val_eq, Fin.getElem_fin, hL_old]
                      rw [if_neg (by omega)]
                    · dsimp only [oldVert_of]
                      rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_neg (show ¬ (next v).1.1 < nf + nm from h2c),
                        dif_pos (by omega)]
                      congr 1; refine vert_ext (a := _) (b := _) (by dsimp only [u, next]) ?_
                      dsimp only [u, next]; simp only [finRotate_val_eq, Fin.getElem_fin, hL_old]
                      have hL_v : ks'[v.1.1]'v.1.2 = ks_q[i]'hi + 4 := hL_ks'
                      have hlt1 : v.2.1 + 1 < ks'[v.1.1]'v.1.2 := by omega
                      have hlt2 : v.2.1 - 2 + 1 < ks_q[i]'hi := by omega
                      rw [if_pos hlt1, if_pos hlt2]; omega
                  have hge : k ≤ (f u : ℕ) := by
                    by_contra hlt; push Not at hlt
                    rcases hlt_k_eq u hlt with ⟨_, _, heq⟩
                    have := congrArg (fun x : Vert _ => x.2.1) heq
                    dsimp only [u] at this; omega
                  have hgv1 : gVal v = (f u : ℕ) + K := by dsimp only [gVal]; rw [ho1]
                  have hgv2 : gVal (next v) = (f (next u) : ℕ) + K := by dsimp only [gVal]; rw [ho2]
                  refine ⟨u, ho1, ho2, hge, ?_⟩; omega
  refine ⟨h2q, f', ?_, ?_⟩
  · intro v₁ v₂ hdiff
    have hdiff' : (gVal (next v₁) : ℤ) - gVal v₁ = (gVal (next v₂) : ℤ) - gVal v₂ := by
      simp only [f', Equiv.ofBijective_apply, gFin] at hdiff; exact hdiff
    have h1 := harc v₁; have h2 := harc v₂
    rcases h1 with ⟨u₁, ho₁, _, hge₁, hd₁⟩ | h1r
    · rcases h2 with ⟨u₂, ho₂, _, hge₂, hd₂⟩ | h2r
      · have hu : u₁ = u₂ := hf_inj (by linarith)
        subst hu; exact hold_inj v₁ v₂ u₁ ho₁ ho₂
      · exfalso
        have ha : (∃ a b : ℕ, a < M ∧ b < M ∧ k ≤ a ∧ ((gVal (next v₁) : ℤ) - gVal v₁) = (b : ℤ) - a) :=
          ⟨(f u₁ : ℕ), (f (next u₁) : ℕ), (f u₁).2, (f (next u₁)).2, hge₁, hd₁⟩
        rcases ha with ⟨a, b, haM, hbM, hge, hd⟩
        rcases h2r with ⟨j, hj, _, _, hd2⟩ | ⟨j, hj, _, _, hd2⟩ | ⟨j, hj, _, _, hd2⟩ |
          ⟨i, hi, _, _, hd2⟩ | ⟨i, hi, _, _, hd2⟩ | ⟨i, hi, _, _, hd2⟩ |
          ⟨i, hi, hpos, _, _, hd2⟩ | ⟨hnq, _, _, hd2⟩ | ⟨i, hi, hpos, _, _, hd2⟩ |
          ⟨hnq, _, _, hd2⟩ <;> omega
    · rcases h2 with ⟨u₂, ho₂, _, hge₂, hd₂⟩ | h2r
      · exfalso
        have ha : (∃ a b : ℕ, a < M ∧ b < M ∧ k ≤ a ∧ ((gVal (next v₂) : ℤ) - gVal v₂) = (b : ℤ) - a) :=
          ⟨(f u₂ : ℕ), (f (next u₂) : ℕ), (f u₂).2, (f (next u₂)).2, hge₂, hd₂⟩
        rcases ha with ⟨a, b, haM, hbM, hge, hd⟩
        rcases h1r with ⟨j, hj, _, _, hd1⟩ | ⟨j, hj, _, _, hd1⟩ | ⟨j, hj, _, _, hd1⟩ |
          ⟨i, hi, _, _, hd1⟩ | ⟨i, hi, _, _, hd1⟩ | ⟨i, hi, _, _, hd1⟩ |
          ⟨i, hi, hpos, _, _, hd1⟩ | ⟨hnq, _, _, hd1⟩ | ⟨i, hi, hpos, _, _, hd1⟩ |
          ⟨hnq, _, _, hd1⟩ <;> omega
      · have hres := theorem_u_arc_inj M K k nf nm nq v₁.1.1 v₁.2.1 ks'[v₁.1] v₂.1.1 v₂.2.1 ks'[v₂.1]
          ((gVal (next v₁) : ℤ) - gVal v₁) rfl rfl h2k_le_M
          (Or.inr h1r) (Or.inr (by rw [hdiff']; exact h2r))
        rcases hres with ⟨a, b, haM, hbM, hge, hd⟩ | ⟨hceq, hpeq⟩
        · exfalso
          rcases h1r with ⟨j, hj, _, _, hd1⟩ | ⟨j, hj, _, _, hd1⟩ | ⟨j, hj, _, _, hd1⟩ |
            ⟨i, hi, _, _, hd1⟩ | ⟨i, hi, _, _, hd1⟩ | ⟨i, hi, _, _, hd1⟩ |
            ⟨i, hi, hpos, _, _, hd1⟩ | ⟨hnq, _, _, hd1⟩ | ⟨i, hi, hpos, _, _, hd1⟩ |
            ⟨hnq, _, _, hd1⟩ <;> omega
        · have hL_eq : ks'[v₁.1] = ks'[v₂.1] := congrArg (fun c : Fin ks'.length => ks'[c]) (Fin.ext hceq)
          exact vert_ext hceq (by rcases hpeq with h | ⟨h1p, h2p⟩ | ⟨h1p, h2p⟩ <;> omega)
  · intro i
    have hi : i.1 < nq := by simpa [nq] using i.2
    let cidx : Fin ks'.length := ⟨(ks_free ++ ks_m.map (· + 2)).length + i.1, by have := i.2; simp [ks'] at this ⊢; omega⟩
    have hc1 : ¬ (cidx.1 < nf) := by simp [cidx, nf]; omega
    have hc2 : ¬ (cidx.1 < nf + nm) := by simp [cidx, nf, nm]
    have hL : ks'[cidx] = ks_q[i.1]'hi + 4 := by
      have := hks'_b2 cidx hc2
      have hsub : cidx.1 - (nf + nm) = i.1 := by simp [cidx, nf, nm]
      simpa [hsub] using this
    have hsub : cidx.1 - (nf + nm) = i.1 := by simp [cidx, nf, nm]
    constructor
    · change gVal ⟨cidx, ⟨0, _⟩⟩ = i.1
      have ho : oldVert_of ⟨cidx, ⟨0, by omega⟩⟩ = none := by
        dsimp only [oldVert_of]; rw [dif_neg hc1, dif_neg hc2, dif_neg (by omega), if_neg (by omega)]
      dsimp only [gVal]; rw [ho]; dsimp only; rw [if_neg hc2, if_pos rfl]; exact hsub
    · change gVal ⟨cidx, ⟨1, _⟩⟩ = ks'.sum - 2 - i.1
      have ho : oldVert_of ⟨cidx, ⟨1, by omega⟩⟩ = none := by
        dsimp only [oldVert_of]; rw [dif_neg hc1, dif_neg hc2, dif_neg (by omega), if_neg (by omega)]
      dsimp only [gVal]; rw [ho]; dsimp only; rw [if_neg hc2, if_neg (by decide), if_pos rfl, hsub, hM']

/-- **Theorem U (Full Arbitrary Lengthening):** -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/arxiv-1908.11300.R2.lean#L1759-L1941 (via LTS Wiki)
private lemma theorem_u_lengthen : ∀ (N : ℕ) (ks_free ks_act es : List ℕ),
    es.sum ≤ N →
    es.length = ks_act.length →
    es.Pairwise (· ≥ ·) →
    HasStateU ks_free ks_act →
    HasCycleGDL (ks_free ++ List.zipWith (fun a e => a + 2 * e) ks_act es) := by
  intro N
  induction N with
  | zero =>
    intro ks_free ks_act es hsum hlen _ hU
    have hall0 : ∀ e ∈ es, e = 0 := fun e he => by
      have := List.le_sum_of_mem he; omega
    have hzip : List.zipWith (fun a e => a + 2 * e) ks_act es = ks_act := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi1 hi2
      simp only [List.getElem_zipWith]
      have he0 : es[i]'(by omega) = 0 := hall0 _ (List.getElem_mem _)
      omega
    rw [hzip]
    exact hasStateU_toGDL hU
  | succ N ih =>
    intro ks_free ks_act es hsum hlen hsorted hU
    let es_pos := es.takeWhile (· > 0)
    let es_zero := es.dropWhile (· > 0)
    have he_split : es = es_pos ++ es_zero := (List.takeWhile_append_dropWhile).symm
    have hzero_all : ∀ e ∈ es_zero, e = 0 := by
      intro e he
      cases hdw : es_zero with
      | nil => simp [hdw] at he
      | cons z tl =>
        have hz0 : z = 0 := by
          have hnz := dropWhile_head_false (fun x => decide (x > 0)) es z tl hdw
          simp at hnz; exact hnz
        have hpw_dw : (z :: tl).Pairwise (· ≥ ·) := by
          rw [← hdw]; have := hsorted; rw [he_split] at this
          exact (List.pairwise_append.mp this).2.1
        rw [hdw] at he
        rcases List.mem_cons.mp he with rfl | hmem
        · exact hz0
        · have := (List.pairwise_cons.mp hpw_dw).1 e hmem; omega
    have hpos_all : ∀ e ∈ es_pos, 1 ≤ e := fun e he => by
      have := List.mem_takeWhile_imp he; simp at this; omega
    let p := es_pos.length
    let ks_pos := ks_act.take p
    let ks_zero := ks_act.drop p
    have hks_split : ks_act = ks_pos ++ ks_zero := (List.take_append_drop p ks_act).symm
    have hp_le : p ≤ ks_act.length := by
      have : p ≤ es.length := length_takeWhile_le_self _ _; omega
    have hU_pos : HasStateU (ks_free ++ ks_zero) ks_pos := by
      rw [hks_split] at hU; exact hasStateU_freeze_right hU
    cases hpos_eq : es_pos with
    | nil =>
      have hzip : List.zipWith (fun a e => a + 2 * e) ks_act es = ks_act := by
        apply List.ext_getElem (by simp [hlen])
        intro i hi1 hi2
        simp only [List.getElem_zipWith]
        have he0 : es[i]'(by omega) = 0 := by
          have : es = es_zero := by rw [he_split, hpos_eq]; rfl
          exact hzero_all _ (by rw [← this]; exact List.getElem_mem _)
        omega
      rw [hzip]; exact hasStateU_toGDL hU
    | cons _ _ =>
      let es_q := es_pos.takeWhile (· ≥ 2)
      let es_m := es_pos.dropWhile (· ≥ 2)
      have hpos_split : es_pos = es_q ++ es_m := (List.takeWhile_append_dropWhile).symm
      have hpw_pos : es_pos.Pairwise (· ≥ ·) := by
        have := hsorted; rw [he_split] at this
        exact (List.pairwise_append.mp this).1
      have hq_all : ∀ e ∈ es_q, 2 ≤ e := fun e he => by
        have := List.mem_takeWhile_imp he; simp at this; omega
      have hm_all : ∀ e ∈ es_m, e = 1 := by
        intro e he
        have hge1 : 1 ≤ e := hpos_all e (by rw [hpos_split]; exact List.mem_append_right _ he)
        cases hdw : es_m with
        | nil => simp [hdw] at he
        | cons z tl =>
          have hz_le1 : z ≤ 1 := by
            have hnz := dropWhile_head_false (fun x => decide (x ≥ 2)) es_pos z tl hdw
            simp at hnz; omega
          have hpw_m : (z :: tl).Pairwise (· ≥ ·) := by
            rw [← hdw]; rw [hpos_split] at hpw_pos
            exact (List.pairwise_append.mp hpw_pos).2.1
          rw [hdw] at he
          rcases List.mem_cons.mp he with rfl | hmem
          · omega
          · have := (List.pairwise_cons.mp hpw_m).1 e hmem; omega
      let q := es_q.length
      let ks_q := ks_pos.take q
      let ks_m := ks_pos.drop q
      have hks_pos_split : ks_pos = ks_q ++ ks_m := (List.take_append_drop q ks_pos).symm
      have hlen_pos : ks_pos.length = es_pos.length := by simp [ks_pos, p, hp_le]
      have hlen_q : ks_q.length = es_q.length := by
        have : q ≤ es_pos.length := length_takeWhile_le_self _ _
        simp [ks_q, q]; omega
      have hlen_m : ks_m.length = es_m.length := by
        have : es_pos.length = es_q.length + es_m.length := by
          rw [hpos_split, List.length_append]
        simp [ks_m, q]; omega
      have hU_next : HasStateU ((ks_free ++ ks_zero) ++ ks_m.map (· + 2)) (ks_q.map (· + 4)) := by
        rw [hks_pos_split] at hU_pos; exact theorem_u_layer hU_pos
      let es_q' := es_q.map (· - 2)
      have hlen_q' : es_q'.length = (ks_q.map (· + 4)).length := by simp [es_q', hlen_q]
      have hpw_q' : es_q'.Pairwise (· ≥ ·) := by
        have hpw_q : es_q.Pairwise (· ≥ ·) := by
          rw [hpos_split] at hpw_pos; exact (List.pairwise_append.mp hpw_pos).1
        exact List.Pairwise.map _ (fun {a b} hab => by omega) hpw_q
      have hsum_q' : es_q'.sum ≤ N := by
        have hsum_pos : es_pos.sum ≤ es.sum := by
          rw [he_split, List.sum_append]; omega
        have hq_drop : es_q'.sum + 2 * es_q.length = es_q.sum := by
          have : ∀ l : List ℕ, (∀ e ∈ l, 2 ≤ e) → (l.map (· - 2)).sum + 2 * l.length = l.sum := by
            intro l hl
            induction l with
            | nil => simp
            | cons a tl ih =>
              have ha := hl a List.mem_cons_self
              have := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
              simp at this ⊢; omega
          exact this es_q hq_all
        have hpos_sum_eq : es_pos.sum = es_q.sum + es_m.sum := by
          rw [hpos_split, List.sum_append]
        have hm_sum_eq : es_m.sum = es_m.length := by
          have : ∀ l : List ℕ, (∀ e ∈ l, e = 1) → l.sum = l.length := by
            intro l hl
            induction l with
            | nil => simp
            | cons a tl ih =>
              have ha := hl a List.mem_cons_self
              have := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
              simp [ha, this]; omega
          exact this es_m hm_all
        have hne_both : 1 ≤ es_q.length + es_m.length := by
          have : es_pos.length = es_q.length + es_m.length := by
            rw [hpos_split, List.length_append]
          rw [hpos_eq] at this; simp at this; omega
        omega
      have hGDL_next := ih ((ks_free ++ ks_zero) ++ ks_m.map (· + 2)) (ks_q.map (· + 4)) es_q'
        hsum_q' hlen_q' hpw_q' hU_next
      have hzip_q : List.zipWith (fun a e => a + 2 * e) (ks_q.map (· + 4)) es_q' =
          List.zipWith (fun a e => a + 2 * e) ks_q es_q := by
        apply List.ext_getElem (by simp [hlen_q, es_q'])
        intro i hi1 hi2
        have hiq : i < es_q.length := by simp [es_q', hlen_q] at hi1; exact hi1
        simp only [List.getElem_zipWith, List.getElem_map, es_q']
        have := hq_all _ (List.getElem_mem hiq)
        omega
      have hzip_m : List.zipWith (fun a e => a + 2 * e) ks_m es_m = ks_m.map (· + 2) := by
        apply List.ext_getElem (by simp [hlen_m])
        intro i hi1 hi2
        have him : i < es_m.length := by simp [hlen_m] at hi1; exact hi1
        simp only [List.getElem_zipWith, List.getElem_map]
        have := hm_all _ (List.getElem_mem him)
        omega
      have hzip_z : List.zipWith (fun a e => a + 2 * e) ks_zero es_zero = ks_zero := by
        have hlen_z : ks_zero.length = es_zero.length := by
          have : es.length = es_pos.length + es_zero.length := by rw [he_split, List.length_append]
          simp [ks_zero, p]; omega
        apply List.ext_getElem (by simp [hlen_z])
        intro i hi1 hi2
        have hiz : i < es_zero.length := by simp [hlen_z] at hi1; exact hi1
        simp only [List.getElem_zipWith]
        have := hzero_all _ (List.getElem_mem hiz)
        omega
      have hzip_all : List.zipWith (fun a e => a + 2 * e) ks_act es =
          List.zipWith (fun a e => a + 2 * e) ks_q es_q ++ ks_m.map (· + 2) ++ ks_zero := by
        conv_lhs => rw [hks_split, he_split]
        rw [List.zipWith_append hlen_pos, hks_pos_split, hpos_split,
          List.zipWith_append hlen_q, hzip_m, hzip_z]
      have hperm : List.Perm
          (((ks_free ++ ks_zero) ++ ks_m.map (· + 2)) ++
            List.zipWith (fun a e => a + 2 * e) (ks_q.map (· + 4)) es_q')
          (ks_free ++ List.zipWith (fun a e => a + 2 * e) ks_act es) := by
        rw [hzip_q, hzip_all]
        simp only [List.append_assoc]
        apply List.Perm.append_left
        have h1 : List.Perm (ks_zero ++ (ks_m.map (· + 2) ++ List.zipWith (fun a e => a + 2 * e) ks_q es_q))
            ((ks_m.map (· + 2) ++ List.zipWith (fun a e => a + 2 * e) ks_q es_q) ++ ks_zero) :=
          List.perm_append_comm
        have h2 : List.Perm (ks_m.map (· + 2) ++ List.zipWith (fun a e => a + 2 * e) ks_q es_q)
            (List.zipWith (fun a e => a + 2 * e) ks_q es_q ++ ks_m.map (· + 2)) :=
          List.perm_append_comm
        simpa only [List.append_assoc] using h1.trans (h2.append_right ks_zero)
      exact hasCycleGDL_of_perm hperm hGDL_next


/-- A labeling of pentagons with an exposed initial arc in each row. -/
def Seed (r : ℕ) (w : ℕ → ℕ → ℤ) : Prop :=
  (∀ i < r, w i 0 = i ∧ w i 1 = 5 * (r:ℤ) - 2 - i) ∧
  (∀ i < r, ∀ j < 5, 0 ≤ w i j ∧ w i j < 5 * (r:ℤ)) ∧
  (∀ i < r, ∀ j < 5, ∀ a < r, ∀ b < 5, w i j = w a b → i = a ∧ j = b) ∧
  (∀ i < r, ∀ j < 5, ∀ a < r, ∀ b < 5,
    w i ((j + 1) % 5) - w i j = w a ((b + 1) % 5) - w a b → i = a ∧ j = b)

private lemma seeds_state {r : ℕ} {w : ℕ → ℕ → ℤ} (h : Seed r w) :
    HasStateU [] (List.replicate r 5) := by
  rcases h with ⟨h0, hb, hj, hd⟩
  let ks := List.replicate r 5
  have hu (i : Fin ks.length) : i.val < r := by simpa [ks] using i.isLt
  have hl (i : Fin ks.length) : ks[i] = 5 := by simp [ks]
  have hm (x : Vert ks) : x.2.val < 5 := (hl x.1) ▸ x.2.isLt
  have hs : ks.sum = r * 5 := by simp [ks]
  let f : Vert ks → Fin ks.sum := fun x =>
    ⟨(w x.1.val x.2.val).toNat, by have := hb _ (hu x.1) _ (hm x); omega⟩
  have fv (x : Vert ks) : ((f x : ℕ) : ℤ) = w x.1.val x.2.val :=
    Int.toNat_of_nonneg (hb _ (hu x.1) _ (hm x)).1
  have fn (x : Vert ks) : ((f (next x) : ℕ) : ℤ) = w x.1.val ((x.2.val + 1) % 5) := by
    rw [fv]
    change w _ (finRotate _ x.2).val = _
    rw [finRotate_val_eq]
    have h' := hm x
    have eq := hl x.1
    congr 1
    split <;> omega
  have hf : Function.Injective f := by
    intro x y e
    have ex : w x.1.val x.2.val = w y.1.val y.2.val := by rw [← fv, ← fv, e]
    obtain ⟨p,q⟩ := hj _ (hu x.1) _ (hm x) _ (hu y.1) _ (hm y) ex
    exact vert_ext p q
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by rw [card_vert_eq_sum, Fintype.card_fin]⟩)
  refine ⟨by intro i; simp, e, ?_, ?_⟩
  · intro x y hxy
    change (f (next x) : ℕ) - (f x : ℤ) = (f (next y) : ℕ) - (f y : ℤ) at hxy
    rw [fn, fv, fn, fv] at hxy
    obtain ⟨p,q⟩ := hd _ (hu x.1) _ (hm x) _ (hu y.1) _ (hm y) hxy
    exact vert_ext p q
  · intro i
    dsimp
    have hh := h0 i.val (by simpa using i.isLt)
    change (w (0 + i.val) 0).toNat = i.val ∧ (w (0 + i.val) 1).toNat = ks.sum - 2 - i.val
    rw [zero_add, hh.1, hh.2]
    omega


/-- The nontrivial negative differences occupy separate residue classes modulo three. -/
def baseZero (r i j : ℕ) : ℤ :=
  let n : ℤ := r
  let a : ℤ := i
  match j with
  | 0 => a
  | 1 => 5*n-2-a
  | 2 => if i=0 then 5*n-1 else 2*n+2*a-1
  | 3 => 2*n-1-a
  | _ => 4*n-2-2*a

set_option maxHeartbeats 1500000 in
theorem validZero (r : ℕ) (h : 3 ≤ r) (hr : r%3=0) : Seed r (baseZero r) := by
  refine ⟨fun _ _ => ⟨rfl,rfl⟩, ?_, ?_, ?_⟩
  · intro i hi j hj
    interval_cases j <;> simp only [baseZero] <;> (try split_ifs) <;> omega
  · intro i hi j hj a ha b hb e
    interval_cases j <;> interval_cases b <;> norm_num [baseZero] at e ⊢ <;> (try split_ifs at e) <;> omega
  · intro i hi j hj a ha b hb e
    interval_cases j <;> interval_cases b <;> norm_num [baseZero] at e ⊢ <;> (try split_ifs at e) <;> omega

/-- The nontrivial negative differences occupy separate residue classes modulo three. -/
def baseTwo (r i j : ℕ) : ℤ :=
  let n : ℤ := r
  let a : ℤ := i
  match j with
  | 0 => a
  | 1 => 5*n-2-a
  | 2 => if i=0 then 5*n-1 else 2*n+2*a-1
  | 3 => 2*n-1-a
  | _ => if i+1=r then 4*n-2 else 4*n-4-2*a

set_option maxHeartbeats 1500000 in
theorem validTwo (r : ℕ) (h : 5 ≤ r) (hr : r%3=2) : Seed r (baseTwo r) := by
  refine ⟨fun _ _ => ⟨rfl,rfl⟩, ?_, ?_, ?_⟩
  · intro i hi j hj
    interval_cases j <;> simp only [baseTwo] <;> (try split_ifs) <;> omega
  · intro i hi j hj a ha b hb e
    interval_cases j <;> interval_cases b <;> norm_num [baseTwo] at e ⊢ <;> (try split_ifs at e) <;> omega
  · intro i hi j hj a ha b hb e
    interval_cases j <;> interval_cases b <;> norm_num [baseTwo] at e ⊢ <;> (try split_ifs at e) <;> omega

/-- Rotate the first row to put the greatest label last in residue class one. -/
def baseOne (r i j : ℕ) : ℤ :=
  let n : ℤ := r
  let a : ℤ := i
  match j with
  | 0 => a
  | 1 => 5*n-2-a
  | 2 => if i=0 then 2*n-1 else 2*n+2*a-1
  | 3 => if i=0 then 2*n else 2*n-1-a
  | _ => if i=0 then 5*n-1 else 4*n-2*a
set_option maxHeartbeats 3000000 in
theorem validOne (r : ℕ) (h : 4 ≤ r) (hr : r%3=1) : Seed r (baseOne r) := by
  refine ⟨fun _ _ => ⟨rfl,rfl⟩, ?_, ?_, ?_⟩
  · intro i hi j hj
    interval_cases j <;> simp only [baseOne] <;> (try split_ifs) <;> omega
  · intro i hi j hj a ha b hb e
    interval_cases j <;> interval_cases b <;> norm_num [baseOne] at e ⊢ <;> (try split_ifs at e) <;> omega
  · intro i hi j hj a ha b hb e
    interval_cases j <;> interval_cases b <;> norm_num [baseOne] at e ⊢ <;> (try split_ifs at e) <;> omega

private lemma all_pentagons (r : ℕ) (hr : 3 ≤ r) :
    HasStateU [] (List.replicate r 5) := by
  by_cases h0 : r % 3 = 0
  · exact seeds_state (validZero r hr h0)
  by_cases h2 : r % 3 = 2
  · exact seeds_state (validTwo r (by omega) h2)
  exact seeds_state (validOne r (by omega) (by omega))

/-- The auxiliary triangle is stored in row r, after the pentagons. -/
def width (r i : ℕ) := if i = r then 3 else 5

def TriSeed (r : ℕ) (w : ℕ → ℕ → ℤ) : Prop :=
  (∀ i < r, w i 0 = i ∧ w i 1 = 5 * (r:ℤ) + 1 - i) ∧
  (∀ i < r+1, ∀ j < width r i, 0 ≤ w i j ∧ w i j < 5 * (r:ℤ) + 3) ∧
  (∀ i < r+1, ∀ j < width r i, ∀ a < r+1, ∀ b < width r a,
    w i j = w a b → i = a ∧ j = b) ∧
  (∀ i < r+1, ∀ j < width r i, ∀ a < r+1, ∀ b < width r a,
    w i ((j + 1) % width r i) - w i j =
      w a ((b + 1) % width r a) - w a b → i = a ∧ j = b)

private lemma tri_state {r : ℕ} {w : ℕ → ℕ → ℤ} (h : TriSeed r w) :
    HasStateU [3] (List.replicate r 5) := by
  rcases h with ⟨h0, hb, hj, hd⟩
  let ks := 3 :: List.replicate r 5
  let ix := fun i : Fin ks.length => if i.val = 0 then r else i.val - 1
  have hlen : ks.length = r+1 := by simp [ks]
  have hu (i : Fin ks.length) : ix i < r+1 := by
    have := i.isLt
    unfold ix; split <;> omega
  have hi {i a : Fin ks.length} (hh : ix i = ix a) : i.val = a.val := by
    have := i.isLt
    have ha := a.isLt
    unfold ix at hh; split_ifs at hh <;> omega
  have hl (i : Fin ks.length) : ks[i] = width r (ix i) := by
    rcases i with ⟨i,hii⟩
    cases i with
    | zero => simp [ks, width, ix]
    | succ i =>
      have hne : i ≠ r := by omega
      simp [ks, width, ix, hne]
  have hm (x : Vert ks) : x.2.val < width r (ix x.1) := (hl x.1) ▸ x.2.isLt
  have hs : ks.sum = 3+r*5 := by simp [ks]
  let f : Vert ks → Fin ks.sum := fun x =>
    ⟨(w (ix x.1) x.2.val).toNat, by have := hb _ (hu x.1) _ (hm x); omega⟩
  have fv (x : Vert ks) : ((f x : ℕ) : ℤ) = w (ix x.1) x.2.val :=
    Int.toNat_of_nonneg (hb _ (hu x.1) _ (hm x)).1
  have fn (x : Vert ks) : ((f (next x) : ℕ) : ℤ) =
      w (ix x.1) ((x.2.val + 1) % width r (ix x.1)) := by
    rw [fv]
    change w (ix x.1) (finRotate _ x.2).val = _
    rw [finRotate_val_eq]
    have h' := hm x
    have eq := hl x.1
    congr 1
    unfold width at *
    split_ifs at * <;> omega
  have hf : Function.Injective f := by
    intro x y e
    have ex : w (ix x.1) x.2.val = w (ix y.1) y.2.val := by rw [← fv, ← fv, e]
    obtain ⟨p,q⟩ := hj _ (hu x.1) _ (hm x) _ (hu y.1) _ (hm y) ex
    exact vert_ext (hi p) q
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by rw [card_vert_eq_sum, Fintype.card_fin]⟩)
  refine ⟨by intro i; simp, e, ?_, ?_⟩
  · intro x y hxy
    change (f (next x) : ℕ) - (f x : ℤ) = (f (next y) : ℕ) - (f y : ℤ) at hxy
    rw [fn, fv, fn, fv] at hxy
    obtain ⟨p,q⟩ := hd _ (hu x.1) _ (hm x) _ (hu y.1) _ (hm y) hxy
    exact vert_ext (hi p) q
  · intro i
    dsimp
    have hh := h0 i.val (by simpa using i.isLt)
    have hp : i.val < r := by simpa using i.isLt
    let v : Fin ks.length := ⟨1+i.val, by omega⟩
    have he : ix v = i.val := by simp [ix,v]
    change (w (ix v) 0).toNat = i.val ∧ (w (ix v) 1).toNat = ks.sum - 2 - i.val
    rw [he, hh.1, hh.2]
    omega

/-- Reserve the three positions 4r-2, 4r+1, 4r for a triangle. -/
def tri (r i j : ℕ) : ℤ :=
  let n : ℤ := r
  if i = r then
    match j with
    | 0 => 4*n-2
    | 1 => 4*n+1
    | _ => 4*n
  else
    let a : ℤ := i
    match j with
    | 0 => a
    | 1 => 5*n+1-a
    | 2 => if i=0 then 5*n+2 else 2*n+2*a-1
    | 3 => 2*n-1-a
    | _ => if i=0 then 4*n-1 else 4*n-2-2*a

set_option maxHeartbeats 3500000 in
private theorem tri_valid (r : ℕ) (h : 6 ≤ r) (hr : r%3=0) : TriSeed r (tri r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi; simp [tri, hi.ne]
  · intro i hi j hj
    by_cases he : i=r <;> simp [width, he] at hj <;>
      interval_cases j <;> simp [tri, he] <;> (try split_ifs) <;> omega
  · intro i hi j hj a ha b hb e
    by_cases he : i=r <;> by_cases hf : a=r <;> simp [width, he, hf] at hj hb <;>
      interval_cases j <;> interval_cases b <;>
      simp [tri, he, hf] at e <;> (try split_ifs at e) <;> omega
  · intro i hi j hj a ha b hb e
    by_cases he : i=r <;> by_cases hf : a=r <;> simp [width, he, hf] at hj hb <;>
      interval_cases j <;> interval_cases b <;>
      simp [tri, width, he, hf] at e <;> (try split_ifs at e) <;> omega

/-- Reserve the three positions 4r-2, 4r+1, 4r for a triangle. -/
def triTwo (r i j : ℕ) : ℤ :=
  let n : ℤ := r
  if i = r then
    match j with
    | 0 => 4*n-2
    | 1 => 4*n+1
    | _ => 4*n
  else
    let a : ℤ := i
    match j with
    | 0 => a
    | 1 => 5*n+1-a
    | 2 => if i=0 then 5*n+2 else 2*n+2*a-1
    | 3 => 2*n-1-a
    | _ => if i+1=r then 4*n-1 else 4*n-4-2*a

set_option maxHeartbeats 3500000 in
private theorem triTwo_valid (r : ℕ) (h : 5 ≤ r) (hr : r%3=2) : TriSeed r (triTwo r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi; simp [triTwo, hi.ne]
  · intro i hi j hj
    by_cases he : i=r <;> simp [width, he] at hj <;>
      interval_cases j <;> simp [triTwo, he] <;> (try split_ifs) <;> omega
  · intro i hi j hj a ha b hb e
    by_cases he : i=r <;> by_cases hf : a=r <;> simp [width, he, hf] at hj hb <;>
      interval_cases j <;> interval_cases b <;>
      simp [triTwo, he, hf] at e <;> (try split_ifs at e) <;> omega
  · intro i hi j hj a ha b hb e
    by_cases he : i=r <;> by_cases hf : a=r <;> simp [width, he, hf] at hj hb <;>
      interval_cases j <;> interval_cases b <;>
      simp [triTwo, width, he, hf] at e <;> (try split_ifs at e) <;> omega

/-- Reserve the three positions 4r-2, 4r+1, 4r for a triangle. -/
def triOne (r i j : ℕ) : ℤ :=
  let n : ℤ := r
  if i = r then
    match j with
    | 0 => 4*n-2
    | 1 => 4*n+1
    | _ => 4*n
  else
    let a : ℤ := i
    match j with
    | 0 => a
    | 1 => 5*n+1-a
    | 2 => if i=0 then 2*n-1 else 2*n+2*a-1
    | 3 => if i=0 then 2*n else 2*n-1-a
    | _ => if i=0 then 5*n+2 else if i=1 then 4*n-1 else 4*n-2*a

set_option maxHeartbeats 3500000 in
private theorem triOne_valid (r : ℕ) (h : 7 ≤ r) (hr : r%3=1) : TriSeed r (triOne r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi; simp [triOne, hi.ne]
  · intro i hi j hj
    by_cases he : i=r <;> simp [width, he] at hj <;>
      interval_cases j <;> simp [triOne, he] <;> (try split_ifs) <;> omega
  · intro i hi j hj a ha b hb e
    by_cases he : i=r <;> by_cases hf : a=r <;> simp [width, he, hf] at hj hb <;>
      interval_cases j <;> interval_cases b <;>
      simp [triOne, he, hf] at e <;> (try split_ifs at e) <;> omega
  · intro i hi j hj a ha b hb e
    by_cases he : i=r <;> by_cases hf : a=r <;> simp [width, he, hf] at hj hb <;>
      interval_cases j <;> interval_cases b <;>
      simp [triOne, width, he, hf] at e <;> (try split_ifs at e) <;> omega

def t2 (i j : ℕ) : ℤ :=
  [[0,11,7,5,6],[1,10,2,9,4],[12,3,8]].getD i [] |>.getD j 0
def t3 (i j : ℕ) : ℤ :=
  [[0,16,6,3,12],[1,15,10,4,17],[2,14,7,13,11],[5,8,9]].getD i [] |>.getD j 0
def t4 (i j : ℕ) : ℤ :=
  [[0,21,9,13,6],[1,20,16,5,14],[2,19,10,11,22],[3,18,8,15,17],
    [12,7,4]].getD i [] |>.getD j 0

private lemma tri2 : TriSeed 2 t2 := by simp only [TriSeed, Nat.forall_lt_iff_fin]; decide +kernel
private lemma tri3 : TriSeed 3 t3 := by simp only [TriSeed, Nat.forall_lt_iff_fin]; decide +kernel
private lemma tri4 : TriSeed 4 t4 := by simp only [TriSeed, Nat.forall_lt_iff_fin]; decide +kernel

private lemma all_with_triangle (r : ℕ) (hr : 2 ≤ r) :
    HasStateU [3] (List.replicate r 5) := by
  by_cases h5 : 5 ≤ r
  · rcases (show r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 by omega) with h|h|h
    · exact tri_state (tri_valid r (by omega) h)
    · exact tri_state (triOne_valid r (by omega) h)
    · exact tri_state (triTwo_valid r (by omega) h)
  rcases (show r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl|rfl|rfl
  · exact tri_state tri2
  · exact tri_state tri3
  · exact tri_state tri4

private lemma extend_seeds (front ks : List ℕ)
    (seed : HasStateU front (List.replicate ks.length 5))
    (hl : ∀ k ∈ ks, 5 ≤ k ∧ k%2=1) : HasCycleGDL (front ++ ks) := by
  let u := ks.map fun k => (k-5)/2
  let cmp := fun a b : ℕ => decide (a ≥ b)
  let l := u.mergeSort cmp
  have hp : l.Perm u := List.mergeSort_perm u cmp
  have hpw : l.Pairwise (· ≥ ·) := by
    have hh := List.pairwise_mergeSort (le:=cmp)
      (by simp [cmp]; intros; omega) (by simp [cmp]; intros; omega) u
    simpa [l, cmp] using hh
  have he : (u.map fun e => 5 + 2 * e) = ks := by
    unfold u
    rw [List.map_map]
    refine Eq.trans (List.map_congr_left ?_) (List.map_id ks)
    intro k hk
    have := hl k hk
    simp only [Function.comp_apply, id_eq]
    omega
  have hz : ∀ v : List ℕ, List.zipWith (fun a e => a + 2 * e) (List.replicate v.length 5) v =
      v.map fun e => 5 + 2*e := by
    intro v
    induction v with
    | nil => rfl
    | cons a t ih => simp [List.replicate_succ, ih]
  have hlen : l.length = ks.length := hp.length_eq.trans (by simp [u])
  have h := theorem_u_lengthen l.sum front (List.replicate l.length 5) l le_rfl
    (by simp) hpw (by rw [hlen]; exact seed)
  rw [hz] at h
  apply hasCycleGDL_of_perm _ h
  rw [← he]
  exact (hp.map _).append_left _

theorem atMostOne (ks : List ℕ) (hn : 3 ≤ ks.length)
    (h : ∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) (hc : ks.count 3 ≤ 1) : HasGDL ks := by
  rw [← hasCycleGDL_iff_hasGDL]
  by_cases ht : 3 ∈ ks
  · have hp := List.perm_cons_erase ht
    apply hasCycleGDL_of_perm hp.symm
    have hle : 2 ≤ (ks.erase 3).length := by
      have hlen := hp.length_eq
      simp only [List.length_cons] at hlen
      omega
    apply extend_seeds [3] (ks.erase 3) (all_with_triangle _ hle)
    intro k hk
    obtain ⟨hb,ho⟩ := h k (List.mem_of_mem_erase hk)
    have hne : 3 ∉ ks.erase 3 := List.count_eq_zero.mp (by rw [List.count_erase_self]; omega)
    have : k ≠ 3 := by intro e; exact hne (e ▸ hk)
    omega
  · apply extend_seeds [] ks (all_pentagons _ hn)
    intro k hk
    obtain ⟨hb,ho⟩ := h k hk
    have : k ≠ 3 := by intro e; exact ht (e ▸ hk)
    omega

end OddCycleSeeds

theorem OMA.solution : OMA.R_arxiv_1908_11300_R1_H1_R4.H2 := by
  intro ks hn hodd ht _
  exact OddCycleSeeds.atMostOne ks hn hodd ht
