import OMAStatements.S_mo_427957

-- Proof of mo-427957 via the Hall projective plane of order 9 (H_9)
-- Credit: @bajisci

namespace OMA.Proof_mo_427957

/-- Elements of the Hall right quasifield J_9 of order 9 over F_3. -/
abbrev J9 := ZMod 3 × ZMod 3

/-- Multiplication in the Hall right quasifield J_9 (using irreducible u^2 + 1 over F_3; in ZMod 3, v⁻¹ = v). -/
def hmul (x m : J9) : J9 :=
  if m.2 = 0 then (x.1 * m.1, x.2 * m.1)
  else (x.1 * m.1 - x.2 * m.2 * (m.1 * m.1 + 1), x.1 * m.2 - x.2 * m.1)

private lemma hmul_add (x y m : J9) : hmul (x + y) m = hmul x m + hmul y m := by
  decide +revert

private lemma hmul_sub (x y m : J9) : hmul (x - y) m = hmul x m - hmul y m := by
  decide +revert

private lemma hmul_zero (m : J9) : hmul 0 m = 0 := by
  decide +revert

private lemma hmul_eq_imp {x m₁ m₂ : J9} (hx : x ≠ 0) (h : hmul x m₁ = hmul x m₂) : m₁ = m₂ := by
  revert x m₁ m₂
  decide

private lemma exists_slope (dx dy : J9) (hdx : dx ≠ 0) : ∃ m : J9, hmul dx m = dy := by
  revert dx dy
  decide

private lemma exists_unique_meet_x (m₁ m₂ c : J9) (hm : m₁ ≠ m₂) :
    ∃ x : J9, hmul x m₁ - hmul x m₂ = c := by
  revert m₁ m₂ c
  decide

private lemma eq_of_hmul_sub_eq {x₁ x₂ m₁ m₂ : J9} (hm : m₁ ≠ m₂)
    (h : hmul x₁ m₁ - hmul x₁ m₂ = hmul x₂ m₁ - hmul x₂ m₂) : x₁ = x₂ := by
  revert x₁ x₂ m₁ m₂
  decide

/-- Points of the Hall projective plane H_9 (91 points). -/
inductive HPt : Type
  | aff (x y : J9) : HPt
  | inf (m : J9) : HPt
  | infV : HPt
  deriving DecidableEq

/-- Lines of the Hall projective plane H_9 (91 lines). -/
inductive HLine : Type
  | aff (m b : J9) : HLine
  | vert (c : J9) : HLine
  | linf : HLine
  deriving DecidableEq

instance : Finite HPt := by
  refine Finite.of_equiv ((J9 × J9) ⊕ J9 ⊕ Unit)
    { toFun := fun s => match s with
        | Sum.inl (x, y) => HPt.aff x y
        | Sum.inr (Sum.inl m) => HPt.inf m
        | Sum.inr (Sum.inr ()) => HPt.infV
      invFun := fun p => match p with
        | HPt.aff x y => Sum.inl (x, y)
        | HPt.inf m => Sum.inr (Sum.inl m)
        | HPt.infV => Sum.inr (Sum.inr ())
      left_inv := by rintro (⟨x, y⟩ | m | ⟨⟩) <;> rfl
      right_inv := by rintro (⟨x, y⟩ | m | _) <;> rfl }

instance : Finite HLine := by
  refine Finite.of_equiv ((J9 × J9) ⊕ J9 ⊕ Unit)
    { toFun := fun s => match s with
        | Sum.inl (m, b) => HLine.aff m b
        | Sum.inr (Sum.inl c) => HLine.vert c
        | Sum.inr (Sum.inr ()) => HLine.linf
      invFun := fun l => match l with
        | HLine.aff m b => Sum.inl (m, b)
        | HLine.vert c => Sum.inr (Sum.inl c)
        | HLine.linf => Sum.inr (Sum.inr ())
      left_inv := by rintro (⟨m, b⟩ | c | ⟨⟩) <;> rfl
      right_inv := by rintro (⟨m, b⟩ | c | _) <;> rfl }

/-- Incidence relation of the Hall projective plane H_9. -/
def hInc : HPt → HLine → Prop
  | HPt.aff x y, HLine.aff m b => y = hmul x m + b
  | HPt.aff x _, HLine.vert c => x = c
  | HPt.inf m', HLine.aff m _ => m' = m
  | HPt.inf _, HLine.linf => True
  | HPt.infV, HLine.vert _ => True
  | HPt.infV, HLine.linf => True
  | _, _ => False

instance : DecidableRel hInc := fun p l => by
  cases p <;> cases l <;> unfold hInc <;> infer_instance

instance : Membership HPt HLine := ⟨fun l p => hInc p l⟩

private lemma hInc_iff (p : HPt) (l : HLine) : p ∈ l ↔ hInc p l := Iff.rfl

private lemma hNondegenerate : Configuration.Nondegenerate HPt HLine where
  exists_point l := by
    cases l with
    | aff m b => exact ⟨HPt.infV, by simp [hInc_iff, hInc]⟩
    | vert c => exact ⟨HPt.inf 0, by simp [hInc_iff, hInc]⟩
    | linf => exact ⟨HPt.aff 0 0, by simp [hInc_iff, hInc]⟩
  exists_line p := by
    cases p with
    | aff x y => exact ⟨HLine.linf, by simp [hInc_iff, hInc]⟩
    | inf m => exact ⟨HLine.vert 0, by simp [hInc_iff, hInc]⟩
    | infV => exact ⟨HLine.aff 0 0, by simp [hInc_iff, hInc]⟩
  eq_or_eq := by
    intro p₁ p₂ l₁ l₂ h₁₁ h₂₁ h₁₂ h₂₂
    simp only [hInc_iff] at h₁₁ h₂₁ h₁₂ h₂₂
    cases l₁ with
    | aff m₁ b₁ =>
      cases l₂ with
      | aff m₂ b₂ =>
        cases p₁ with
        | aff x₁ y₁ =>
          cases p₂ with
          | aff x₂ y₂ =>
            simp only [hInc] at h₁₁ h₂₁ h₁₂ h₂₂
            by_cases hm : m₁ = m₂
            · right; subst hm
              have hb : b₁ = b₂ := by
                have h := h₁₁.symm.trans h₁₂
                exact add_left_cancel h
              subst hb; rfl
            · left
              have hsub₁ : hmul x₁ m₁ - hmul x₁ m₂ = b₂ - b₁ := by
                have := h₁₁.symm.trans h₁₂
                exact eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, this]; abel)
              have hsub₂ : hmul x₂ m₁ - hmul x₂ m₂ = b₂ - b₁ := by
                have := h₂₁.symm.trans h₂₂
                exact eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, this]; abel)
              have hx : x₁ = x₂ := eq_of_hmul_sub_eq hm (hsub₁.trans hsub₂.symm)
              subst hx
              have hy : y₁ = y₂ := h₁₁.trans h₂₁.symm
              subst hy; rfl
          | inf m' =>
            simp only [hInc] at h₁₁ h₂₁ h₁₂ h₂₂
            subst h₂₁; subst h₂₂
            right
            have hb : b₁ = b₂ := add_left_cancel (h₁₁.symm.trans h₁₂)
            subst hb; rfl
          | infV => simp only [hInc] at h₂₁
        | inf m' =>
          cases p₂ with
          | aff x₂ y₂ =>
            simp only [hInc] at h₁₁ h₂₁ h₁₂ h₂₂
            subst h₁₁; subst h₁₂
            right
            have hb : b₁ = b₂ := add_left_cancel (h₂₁.symm.trans h₂₂)
            subst hb; rfl
          | inf m'' =>
            simp only [hInc] at h₁₁ h₂₁
            left; rw [h₁₁, h₂₁]
          | infV => simp only [hInc] at h₂₁
        | infV => simp only [hInc] at h₁₁
      | vert c =>
        cases p₁ with
        | aff x₁ y₁ =>
          cases p₂ with
          | aff x₂ y₂ =>
            simp only [hInc] at h₁₁ h₂₁ h₁₂ h₂₂
            left; subst h₁₂; subst h₂₂
            have hy : y₁ = y₂ := h₁₁.trans h₂₁.symm
            subst hy; rfl
          | inf _ => simp only [hInc] at h₂₂
          | infV => simp only [hInc] at h₂₁
        | inf _ => simp only [hInc] at h₁₂
        | infV => simp only [hInc] at h₁₁
      | linf =>
        cases p₁ with
        | aff _ _ => simp only [hInc] at h₁₂
        | inf m₁' =>
          cases p₂ with
          | aff _ _ => simp only [hInc] at h₂₂
          | inf m₂' =>
            simp only [hInc] at h₁₁ h₂₁
            left; rw [h₁₁, h₂₁]
          | infV => simp only [hInc] at h₂₁
        | infV => simp only [hInc] at h₁₁
    | vert c₁ =>
      cases l₂ with
      | aff m₂ b₂ =>
        cases p₁ with
        | aff x₁ y₁ =>
          cases p₂ with
          | aff x₂ y₂ =>
            simp only [hInc] at h₁₁ h₂₁ h₁₂ h₂₂
            left; subst h₁₁; subst h₂₁
            have hy : y₁ = y₂ := h₁₂.trans h₂₂.symm
            subst hy; rfl
          | inf _ => simp only [hInc] at h₂₁
          | infV => simp only [hInc] at h₂₂
        | inf _ => simp only [hInc] at h₁₁
        | infV => simp only [hInc] at h₁₂
      | vert c₂ =>
        cases p₁ with
        | aff x₁ y₁ =>
          simp only [hInc] at h₁₁ h₁₂
          right; rw [← h₁₁, ← h₁₂]
        | inf _ => simp only [hInc] at h₁₁
        | infV =>
          cases p₂ with
          | aff x₂ y₂ =>
            simp only [hInc] at h₂₁ h₂₂
            right; rw [← h₂₁, ← h₂₂]
          | inf _ => simp only [hInc] at h₂₁
          | infV => left; rfl
      | linf =>
        cases p₁ with
        | aff _ _ => simp only [hInc] at h₁₂
        | inf _ => simp only [hInc] at h₁₁
        | infV =>
          cases p₂ with
          | aff _ _ => simp only [hInc] at h₂₂
          | inf _ => simp only [hInc] at h₂₁
          | infV => left; rfl
    | linf =>
      cases l₂ with
      | aff m₂ b₂ =>
        cases p₁ with
        | aff _ _ => simp only [hInc] at h₁₁
        | inf m₁' =>
          cases p₂ with
          | aff _ _ => simp only [hInc] at h₂₁
          | inf m₂' =>
            simp only [hInc] at h₁₂ h₂₂
            left; rw [h₁₂, h₂₂]
          | infV => simp only [hInc] at h₂₂
        | infV => simp only [hInc] at h₁₂
      | vert c₂ =>
        cases p₁ with
        | aff _ _ => simp only [hInc] at h₁₁
        | inf _ => simp only [hInc] at h₁₂
        | infV =>
          cases p₂ with
          | aff _ _ => simp only [hInc] at h₂₁
          | inf _ => simp only [hInc] at h₂₂
          | infV => left; rfl
      | linf => right; rfl

private lemma exists_line_through (p₁ p₂ : HPt) (hp : p₁ ≠ p₂) : ∃ l : HLine, p₁ ∈ l ∧ p₂ ∈ l := by
  cases p₁ with
  | aff x₁ y₁ =>
    cases p₂ with
    | aff x₂ y₂ =>
      by_cases hx : x₁ = x₂
      · exact ⟨HLine.vert x₁, rfl, hx.symm⟩
      · obtain ⟨m, hm⟩ := exists_slope (x₂ - x₁) (y₂ - y₁) (sub_ne_zero.mpr (Ne.symm hx))
        refine ⟨HLine.aff m (y₁ - hmul x₁ m), ?_, ?_⟩
        · simp only [hInc_iff, hInc]; abel
        · simp only [hInc_iff, hInc]
          rw [hmul_sub] at hm
          calc y₂ = y₁ + (y₂ - y₁) := by abel
            _ = y₁ + (hmul x₂ m - hmul x₁ m) := by rw [← hm]
            _ = hmul x₂ m + (y₁ - hmul x₁ m) := by abel
    | inf m => exact ⟨HLine.aff m (y₁ - hmul x₁ m), by simp [hInc_iff, hInc], rfl⟩
    | infV => exact ⟨HLine.vert x₁, rfl, trivial⟩
  | inf m =>
    cases p₂ with
    | aff x₂ y₂ => exact ⟨HLine.aff m (y₂ - hmul x₂ m), rfl, by simp [hInc_iff, hInc]⟩
    | inf _ => exact ⟨HLine.linf, trivial, trivial⟩
    | infV => exact ⟨HLine.linf, trivial, trivial⟩
  | infV =>
    cases p₂ with
    | aff x₂ _ => exact ⟨HLine.vert x₂, trivial, rfl⟩
    | inf _ => exact ⟨HLine.linf, trivial, trivial⟩
    | infV => exact absurd rfl hp

private lemma exists_point_on (l₁ l₂ : HLine) (hl : l₁ ≠ l₂) : ∃ p : HPt, p ∈ l₁ ∧ p ∈ l₂ := by
  cases l₁ with
  | aff m₁ b₁ =>
    cases l₂ with
    | aff m₂ b₂ =>
      by_cases hm : m₁ = m₂
      · exact ⟨HPt.inf m₁, rfl, hm⟩
      · obtain ⟨x, hx⟩ := exists_unique_meet_x m₁ m₂ (b₂ - b₁) hm
        refine ⟨HPt.aff x (hmul x m₁ + b₁), rfl, ?_⟩
        simp only [hInc_iff, hInc]
        calc hmul x m₁ + b₁ = hmul x m₂ + (hmul x m₁ - hmul x m₂) + b₁ := by abel
          _ = hmul x m₂ + (b₂ - b₁) + b₁ := by rw [hx]
          _ = hmul x m₂ + b₂ := by abel
    | vert c => exact ⟨HPt.aff c (hmul c m₁ + b₁), rfl, rfl⟩
    | linf => exact ⟨HPt.inf m₁, rfl, trivial⟩
  | vert c₁ =>
    cases l₂ with
    | aff m₂ b₂ => exact ⟨HPt.aff c₁ (hmul c₁ m₂ + b₂), rfl, rfl⟩
    | vert _ => exact ⟨HPt.infV, trivial, trivial⟩
    | linf => exact ⟨HPt.infV, trivial, trivial⟩
  | linf =>
    cases l₂ with
    | aff m₂ _ => exact ⟨HPt.inf m₂, trivial, rfl⟩
    | vert _ => exact ⟨HPt.infV, trivial, trivial⟩
    | linf => exact absurd rfl hl

noncomputable instance : Configuration.ProjectivePlane HPt HLine :=
  { hNondegenerate with
    mkPoint := fun {l₁ l₂} hl => Classical.choose (exists_point_on l₁ l₂ hl)
    mkPoint_ax := fun {l₁ l₂} hl => Classical.choose_spec (exists_point_on l₁ l₂ hl)
    mkLine := fun {p₁ p₂} hp => Classical.choose (exists_line_through p₁ p₂ hp)
    mkLine_ax := fun {p₁ p₂} hp => Classical.choose_spec (exists_line_through p₁ p₂ hp)
    exists_config :=
      ⟨HPt.aff (1, 0) (1, 0), HPt.aff (0, 0) (0, 0), HPt.aff (0, 0) (1, 0),
       HLine.linf, HLine.vert (0, 0), HLine.aff (0, 0) (0, 0), by simp only [hInc_iff]; decide⟩ }

/-- Purely incidence-defined Little Desargues axis property (preserved by every collineation). -/
def IsDesarguesAxis {P L : Type} (inc : P → L → Prop) (l : L) : Prop :=
  ∀ (a b : Fin 3 ↪ P) (s t c : Fin 3 ↪ L) (o : P),
    inc o l →
    (∀ i, ¬ inc (a i) l ∧ ¬ inc (b i) l) →
    (∀ i j, inc (a i) (s j) ↔ i ≠ j) →
    (∀ i j, inc (b i) (t j) ↔ i ≠ j) →
    (∀ i, o ≠ a i ∧ o ≠ b i ∧ a i ≠ b i ∧ inc o (c i) ∧ inc (a i) (c i) ∧ inc (b i) (c i) ∧ s i ≠ t i) →
    (∃ d0, inc d0 l ∧ inc d0 (s 0) ∧ inc d0 (t 0)) →
    (∃ d1, inc d1 l ∧ inc d1 (s 1) ∧ inc d1 (t 1)) →
    ∃ d2, inc d2 l ∧ inc d2 (s 2) ∧ inc d2 (t 2)

private lemma isDesarguesAxis_transport {P L : Type} {inc : P → L → Prop}
    (e : Equiv.Perm P) (f : Equiv.Perm L)
    (hef : ∀ p l, inc p l ↔ inc (e p) (f l)) {l : L}
    (hl : IsDesarguesAxis inc l) : IsDesarguesAxis inc (f l) := by
  intro a b s t c o ho hab has hbt hpers ⟨d0, hd0l, hd0s, hd0t⟩ ⟨d1, hd1l, hd1s, hd1t⟩
  have hinv : ∀ p l', inc (e.symm p) (f.symm l') ↔ inc p l' := fun p l' => by
    have h := hef (e.symm p) (f.symm l')
    simp only [Equiv.apply_symm_apply] at h
    exact h
  let a' : Fin 3 ↪ P := a.trans e.symm.toEmbedding
  let b' : Fin 3 ↪ P := b.trans e.symm.toEmbedding
  let s' : Fin 3 ↪ L := s.trans f.symm.toEmbedding
  let t' : Fin 3 ↪ L := t.trans f.symm.toEmbedding
  let c' : Fin 3 ↪ L := c.trans f.symm.toEmbedding
  let o' : P := e.symm o
  have ho' : inc o' l := by
    have := (hef o' l).mpr (by simpa [o'] using ho)
    exact this
  have hab' : ∀ i, ¬ inc (a' i) l ∧ ¬ inc (b' i) l := fun i => by
    constructor
    · intro h; exact (hab i).1 (by simpa [a'] using (hef (a' i) l).mp h)
    · intro h; exact (hab i).2 (by simpa [b'] using (hef (b' i) l).mp h)
  have has' : ∀ i j, inc (a' i) (s' j) ↔ i ≠ j := fun i j => by
    change inc (e.symm (a i)) (f.symm (s j)) ↔ i ≠ j
    rw [hinv]; exact has i j
  have hbt' : ∀ i j, inc (b' i) (t' j) ↔ i ≠ j := fun i j => by
    change inc (e.symm (b i)) (f.symm (t j)) ↔ i ≠ j
    rw [hinv]; exact hbt i j
  have hpers' : ∀ i, o' ≠ a' i ∧ o' ≠ b' i ∧ a' i ≠ b' i ∧
      inc o' (c' i) ∧ inc (a' i) (c' i) ∧ inc (b' i) (c' i) ∧ s' i ≠ t' i := fun i => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hpers i
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact h1 (e.symm.injective h)
    · intro h; exact h2 (e.symm.injective h)
    · intro h; exact h3 (e.symm.injective h)
    · exact (hinv _ _).mpr h4
    · exact (hinv _ _).mpr h5
    · exact (hinv _ _).mpr h6
    · intro h; exact h7 (f.symm.injective h)
  have hd0' : ∃ d0', inc d0' l ∧ inc d0' (s' 0) ∧ inc d0' (t' 0) :=
    ⟨e.symm d0, (hef (e.symm d0) l).mpr (by simpa using hd0l),
      (hinv _ _).mpr hd0s, (hinv _ _).mpr hd0t⟩
  have hd1' : ∃ d1', inc d1' l ∧ inc d1' (s' 1) ∧ inc d1' (t' 1) :=
    ⟨e.symm d1, (hef (e.symm d1) l).mpr (by simpa using hd1l),
      (hinv _ _).mpr hd1s, (hinv _ _).mpr hd1t⟩
  obtain ⟨d2', hd2l, hd2s, hd2t⟩ := hl a' b' s' t' c' o' ho' hab' has' hbt' hpers' hd0' hd1'
  refine ⟨e d2', (hef d2' l).mp hd2l, ?_, ?_⟩
  · have h := (hef d2' (s' 2)).mp hd2s; simpa [s'] using h
  · have h := (hef d2' (t' 2)).mp hd2t; simpa [t'] using h

/-- Translation of H_9 by `(dx, dy)` on points. -/
def transP (dx dy : J9) : HPt → HPt
  | HPt.aff x y => HPt.aff (x + dx) (y + dy)
  | HPt.inf m => HPt.inf m
  | HPt.infV => HPt.infV

/-- Translation of H_9 by `(dx, dy)` on lines. -/
def transL (dx dy : J9) : HLine → HLine
  | HLine.aff m b => HLine.aff m (b + dy - hmul dx m)
  | HLine.vert c => HLine.vert (c + dx)
  | HLine.linf => HLine.linf

private lemma trans_inc (dx dy : J9) (p : HPt) (l : HLine) :
    hInc (transP dx dy p) (transL dx dy l) ↔ hInc p l := by
  cases p with
  | aff x y =>
    cases l with
    | aff m b =>
      simp only [transP, transL, hInc, hmul_add]
      constructor <;> intro h
      · calc y = y + dy - dy := by abel
          _ = (hmul x m + hmul dx m) + (b + dy - hmul dx m) - dy := by rw [h]
          _ = hmul x m + b := by abel
      · rw [h]; abel
    | vert c =>
      simp only [transP, transL, hInc]
      exact add_right_cancel_iff
    | linf => simp [transP, transL, hInc]
  | inf m => cases l <;> simp [transP, transL, hInc]
  | infV => cases l <;> simp [transP, transL, hInc]

private lemma transP_fix_linf (dx dy : J9) {p : HPt} (hp : hInc p HLine.linf) :
    transP dx dy p = p := by
  cases p with
  | aff _ _ => exact False.elim hp
  | inf _ => rfl
  | infV => rfl

/-- The line at infinity `HLine.linf` is a Little Desargues axis in H_9. -/
private lemma linf_isDesarguesAxis : IsDesarguesAxis hInc HLine.linf := by
  intro a b s t c o ho hab has hbt hpers ⟨d0, hd0l, hd0s, hd0t⟩ ⟨d1, hd1l, hd1s, hd1t⟩
  have ha2_aff : ∃ ax ay : J9, a 2 = HPt.aff ax ay := by
    cases h : a 2 with
    | aff x y => exact ⟨x, y, rfl⟩
    | inf m => exfalso; exact (hab 2).1 (by rw [h]; trivial)
    | infV => exfalso; exact (hab 2).1 (by rw [h]; trivial)
  have hb2_aff : ∃ bx by_ : J9, b 2 = HPt.aff bx by_ := by
    cases h : b 2 with
    | aff x y => exact ⟨x, y, rfl⟩
    | inf m => exfalso; exact (hab 2).2 (by rw [h]; trivial)
    | infV => exfalso; exact (hab 2).2 (by rw [h]; trivial)
  obtain ⟨ax, ay, hax⟩ := ha2_aff
  obtain ⟨bx, by_, hbx⟩ := hb2_aff
  let dx : J9 := bx - ax
  let dy : J9 := by_ - ay
  have hτa2 : transP dx dy (a 2) = b 2 := by
    rw [hax, hbx]; simp only [transP, dx, dy, add_sub_cancel]
  have hτ_fix_o_lines : ∀ l : HLine, hInc o l → transL dx dy l = l := by
    intro l hol
    cases ho_eq : o with
    | aff _ _ => exfalso; rw [ho_eq] at ho; exact ho
    | inf m₀ =>
      have hc2o : hInc (HPt.inf m₀) (c 2) := ho_eq ▸ (hpers 2).2.2.2.1
      have hc2a : hInc (HPt.aff ax ay) (c 2) := hax ▸ (hpers 2).2.2.2.2.1
      have hc2b : hInc (HPt.aff bx by_) (c 2) := hbx ▸ (hpers 2).2.2.2.2.2.1
      have hdy : dy = hmul dx m₀ := by
        cases hc2_eq : c 2 with
        | aff m b₀ =>
          rw [hc2_eq] at hc2o hc2a hc2b
          simp only [hInc] at hc2o hc2a hc2b
          subst hc2o
          dsimp [dx, dy]
          rw [hc2a, hc2b, hmul_sub]
          abel
        | vert _ => rw [hc2_eq] at hc2o; exact False.elim hc2o
        | linf => rw [hc2_eq] at hc2a; exact False.elim hc2a
      rw [ho_eq] at hol
      cases l with
      | aff m b' =>
        simp only [hInc] at hol
        subst hol
        simp only [transL, hdy, add_sub_cancel_right]
      | vert _ => exact False.elim hol
      | linf => rfl
    | infV =>
      have hc2o : hInc HPt.infV (c 2) := ho_eq ▸ (hpers 2).2.2.2.1
      have hc2a : hInc (HPt.aff ax ay) (c 2) := hax ▸ (hpers 2).2.2.2.2.1
      have hc2b : hInc (HPt.aff bx by_) (c 2) := hbx ▸ (hpers 2).2.2.2.2.2.1
      have hdx : dx = 0 := by
        cases hc2_eq : c 2 with
        | aff _ _ => rw [hc2_eq] at hc2o; exact False.elim hc2o
        | vert c₀ =>
          rw [hc2_eq] at hc2a hc2b
          simp only [hInc] at hc2a hc2b
          dsimp [dx]; rw [hc2a, hc2b, sub_self]
        | linf => rw [hc2_eq] at hc2a; exact False.elim hc2a
      rw [ho_eq] at hol
      cases l with
      | aff _ _ => exact False.elim hol
      | vert c' => simp only [transL, hdx, add_zero]
      | linf => rfl
  have hτs0 : transL dx dy (s 0) = t 0 := by
    have hd0_τs0 : hInc d0 (transL dx dy (s 0)) := by
      rw [← transP_fix_linf dx dy hd0l, trans_inc]; exact hd0s
    have hb2_τs0 : hInc (b 2) (transL dx dy (s 0)) := by
      rw [← hτa2, trans_inc]; exact (has 2 0).mpr (by decide)
    have hb2_t0 : hInc (b 2) (t 0) := (hbt 2 0).mpr (by decide)
    have hne : d0 ≠ b 2 := fun heq => (hab 2).2 (heq ▸ hd0l)
    exact (hNondegenerate.eq_or_eq hd0_τs0 hb2_τs0 hd0t hb2_t0).resolve_left hne
  have hτs1 : transL dx dy (s 1) = t 1 := by
    have hd1_τs1 : hInc d1 (transL dx dy (s 1)) := by
      rw [← transP_fix_linf dx dy hd1l, trans_inc]; exact hd1s
    have hb2_τs1 : hInc (b 2) (transL dx dy (s 1)) := by
      rw [← hτa2, trans_inc]; exact (has 2 1).mpr (by decide)
    have hb2_t1 : hInc (b 2) (t 1) := (hbt 2 1).mpr (by decide)
    have hne : d1 ≠ b 2 := fun heq => (hab 2).2 (heq ▸ hd1l)
    exact (hNondegenerate.eq_or_eq hd1_τs1 hb2_τs1 hd1t hb2_t1).resolve_left hne
  have hτa1 : transP dx dy (a 1) = b 1 := by
    have h1 : hInc (transP dx dy (a 1)) (t 0) := by
      rw [← hτs0, trans_inc]; exact (has 1 0).mpr (by decide)
    have h2 : hInc (transP dx dy (a 1)) (c 1) := by
      rw [← hτ_fix_o_lines (c 1) (hpers 1).2.2.2.1, trans_inc]; exact (hpers 1).2.2.2.2.1
    have h3 : hInc (b 1) (t 0) := (hbt 1 0).mpr (by decide)
    have h4 : hInc (b 1) (c 1) := (hpers 1).2.2.2.2.2.1
    have hne : t 0 ≠ c 1 := by
      intro heq
      have hb2_c1 : hInc (b 2) (c 1) := heq ▸ (hbt 2 0).mpr (by decide)
      have hc12 := (hNondegenerate.eq_or_eq (hpers 1).2.2.2.1 hb2_c1
        (hpers 2).2.2.2.1 (hpers 2).2.2.2.2.2.1).resolve_left (hpers 2).2.1
      exact (by decide : (1 : Fin 3) ≠ 2) (c.injective hc12)
    exact (hNondegenerate.eq_or_eq h1 h3 h2 h4).resolve_right hne
  have hτa0 : transP dx dy (a 0) = b 0 := by
    have h1 : hInc (transP dx dy (a 0)) (t 1) := by
      rw [← hτs1, trans_inc]; exact (has 0 1).mpr (by decide)
    have h2 : hInc (transP dx dy (a 0)) (c 0) := by
      rw [← hτ_fix_o_lines (c 0) (hpers 0).2.2.2.1, trans_inc]; exact (hpers 0).2.2.2.2.1
    have h3 : hInc (b 0) (t 1) := (hbt 0 1).mpr (by decide)
    have h4 : hInc (b 0) (c 0) := (hpers 0).2.2.2.2.2.1
    have hne : t 1 ≠ c 0 := by
      intro heq
      have hb2_c0 : hInc (b 2) (c 0) := heq ▸ (hbt 2 1).mpr (by decide)
      have hc02 := (hNondegenerate.eq_or_eq (hpers 0).2.2.2.1 hb2_c0
        (hpers 2).2.2.2.1 (hpers 2).2.2.2.2.2.1).resolve_left (hpers 2).2.1
      exact (by decide : (0 : Fin 3) ≠ 2) (c.injective hc02)
    exact (hNondegenerate.eq_or_eq h1 h3 h2 h4).resolve_right hne
  have hτs2 : transL dx dy (s 2) = t 2 := by
    have h0_τs2 : hInc (b 0) (transL dx dy (s 2)) := by
      rw [← hτa0, trans_inc]; exact (has 0 2).mpr (by decide)
    have h1_τs2 : hInc (b 1) (transL dx dy (s 2)) := by
      rw [← hτa1, trans_inc]; exact (has 1 2).mpr (by decide)
    have h0_t2 : hInc (b 0) (t 2) := (hbt 0 2).mpr (by decide)
    have h1_t2 : hInc (b 1) (t 2) := (hbt 1 2).mpr (by decide)
    have hne : b 0 ≠ b 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (b.injective h)
    exact (hNondegenerate.eq_or_eq h0_τs2 h1_τs2 h0_t2 h1_t2).resolve_left hne
  have hs2_ne : s 2 ≠ HLine.linf := fun h => (hab 0).1 (h ▸ (has 0 2).mpr (by decide))
  obtain ⟨d2, hd2s2, hd2l⟩ := exists_point_on (s 2) HLine.linf hs2_ne
  refine ⟨d2, hd2l, hd2s2, ?_⟩
  rw [← hτs2, ← transP_fix_linf dx dy hd2l, trans_inc]
  exact hd2s2

/-- A decidable certificate for a Little Desargues counterexample with axis `l`. -/
abbrev isCounterexample (l : HLine) (o : HPt) (a b : Fin 3 → HPt)
    (s t c : Fin 3 → HLine) (d : Fin 3 → HPt) : Prop :=
  (∀ i j : Fin 3, a i = a j → i = j) ∧
  (∀ i j : Fin 3, b i = b j → i = j) ∧
  (∀ i j : Fin 3, s i = s j → i = j) ∧
  (∀ i j : Fin 3, t i = t j → i = j) ∧
  (∀ i j : Fin 3, c i = c j → i = j) ∧
  (∀ i j : Fin 3, d i = d j → i = j) ∧
  hInc o l ∧
  (∀ i, ¬ hInc (a i) l ∧ ¬ hInc (b i) l) ∧
  (∀ i j, hInc (a i) (s j) ↔ i ≠ j) ∧
  (∀ i j, hInc (b i) (t j) ↔ i ≠ j) ∧
  (∀ i, o ≠ a i ∧ o ≠ b i ∧ a i ≠ b i ∧ hInc o (c i) ∧ hInc (a i) (c i) ∧
        hInc (b i) (c i) ∧ s i ≠ t i ∧ hInc (d i) (s i) ∧ hInc (d i) (t i)) ∧
  hInc (d 0) l ∧ hInc (d 1) l ∧ ¬ hInc (d 2) l

private lemma not_isDesarguesAxis_of_ce {l : HLine} {o : HPt} {a b : Fin 3 → HPt}
    {s t c : Fin 3 → HLine} {d : Fin 3 → HPt} (hce : isCounterexample l o a b s t c d) :
    ¬ IsDesarguesAxis hInc l := by
  intro hax
  obtain ⟨ha, hb, hs, ht, hc, hd, hol, habl, has, hbt, hpers, hd0l, hd1l, hd2nl⟩ := hce
  obtain ⟨d2', hd2'l, hd2's, hd2't⟩ := hax ⟨a, ha⟩ ⟨b, hb⟩ ⟨s, hs⟩ ⟨t, ht⟩ ⟨c, hc⟩ o hol habl
    has hbt (fun i => let p := hpers i; ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1⟩)
    ⟨d 0, hd0l, (hpers 0).2.2.2.2.2.2.2.1, (hpers 0).2.2.2.2.2.2.2.2⟩
    ⟨d 1, hd1l, (hpers 1).2.2.2.2.2.2.2.1, (hpers 1).2.2.2.2.2.2.2.2⟩
  have h2 := hpers 2
  have heq : d2' = d 2 :=
    (hNondegenerate.eq_or_eq hd2's h2.2.2.2.2.2.2.2.1 hd2't h2.2.2.2.2.2.2.2.2).resolve_right
      h2.2.2.2.2.2.2.1
  exact hd2nl (heq ▸ hd2'l)

private lemma failsDesargues_of_ce {l : HLine} {o : HPt} {a b : Fin 3 → HPt}
    {s t c : Fin 3 → HLine} {d : Fin 3 → HPt} (hce : isCounterexample l o a b s t c d) :
    OMA.S_mo_427957.failsDesargues hInc := by
  obtain ⟨ha, hb, hs, ht, hc, hd, _, _, has, hbt, hpers, hd0l, hd1l, hd2nl⟩ := hce
  refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨s, hs⟩, ⟨t, ht⟩, ⟨c, hc⟩, o, ⟨d, hd⟩, has, hbt, hpers, ?_⟩
  rintro ⟨l', hl'⟩
  have hne : d 0 ≠ d 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (hd 0 1 h)
  have hll' : l = l' := (hNondegenerate.eq_or_eq hd0l hd1l (hl' 0) (hl' 1)).resolve_left hne
  exact hd2nl (hll' ▸ hl' 2)

private lemma ce_aff_00 : isCounterexample (HLine.aff (0, 0) (0, 0)) (HPt.aff (0, 0) (0, 0))
    ![HPt.aff (2, 1) (2, 2), HPt.aff (2, 1) (1, 1), HPt.aff (1, 1) (1, 1)]
    ![HPt.aff (1, 1) (2, 1), HPt.aff (0, 1) (1, 0), HPt.aff (1, 0) (1, 0)]
    ![HLine.aff (0, 0) (1, 1), HLine.aff (1, 1) (2, 1), HLine.vert (2, 1)]
    ![HLine.aff (0, 0) (1, 0), HLine.aff (2, 1) (2, 2), HLine.aff (1, 1) (0, 1)]
    ![HLine.aff (0, 1) (0, 0), HLine.aff (0, 2) (0, 0), HLine.aff (1, 0) (0, 0)]
    ![HPt.inf (0, 0), HPt.aff (0, 1) (0, 0), HPt.aff (2, 1) (0, 2)] := by decide

private lemma ce_aff_01 : isCounterexample (HLine.aff (0, 1) (0, 0)) (HPt.aff (0, 0) (0, 0))
    ![HPt.aff (1, 1) (0, 0), HPt.aff (2, 1) (1, 1), HPt.aff (1, 1) (1, 1)]
    ![HPt.aff (2, 2) (0, 0), HPt.aff (0, 1) (1, 0), HPt.aff (0, 2) (0, 2)]
    ![HLine.aff (0, 0) (1, 1), HLine.vert (1, 1), HLine.aff (1, 1) (1, 0)]
    ![HLine.aff (1, 2) (2, 1), HLine.aff (0, 2) (1, 2), HLine.aff (2, 1) (0, 2)]
    ![HLine.aff (0, 0) (0, 0), HLine.aff (0, 2) (0, 0), HLine.aff (1, 0) (0, 0)]
    ![HPt.aff (1, 2) (1, 1), HPt.aff (1, 1) (2, 1), HPt.aff (1, 2) (1, 2)] := by decide

private lemma ce_aff_02 : isCounterexample (HLine.aff (0, 2) (0, 0)) (HPt.aff (0, 0) (0, 0))
    ![HPt.aff (1, 1) (0, 0), HPt.aff (2, 1) (2, 2), HPt.aff (2, 1) (2, 1)]
    ![HPt.aff (2, 2) (0, 0), HPt.aff (1, 2) (1, 1), HPt.aff (1, 1) (1, 1)]
    ![HLine.vert (2, 1), HLine.aff (2, 1) (0, 1), HLine.aff (2, 2) (2, 0)]
    ![HLine.aff (0, 0) (1, 1), HLine.aff (2, 0) (2, 2), HLine.aff (2, 2) (1, 0)]
    ![HLine.aff (0, 0) (0, 0), HLine.aff (0, 1) (0, 0), HLine.aff (1, 0) (0, 0)]
    ![HPt.aff (2, 1) (1, 1), HPt.aff (0, 2) (2, 0), HPt.inf (2, 2)] := by decide

private lemma ce_aff_10 : isCounterexample (HLine.aff (1, 0) (0, 0)) (HPt.aff (0, 0) (0, 0))
    ![HPt.aff (1, 1) (0, 0), HPt.aff (2, 1) (2, 2), HPt.aff (2, 1) (1, 1)]
    ![HPt.aff (2, 2) (0, 0), HPt.aff (2, 2) (1, 2), HPt.aff (0, 1) (1, 0)]
    ![HLine.vert (2, 1), HLine.aff (1, 1) (1, 0), HLine.aff (2, 2) (2, 0)]
    ![HLine.aff (2, 2) (2, 2), HLine.aff (2, 1) (0, 2), HLine.vert (2, 2)]
    ![HLine.aff (0, 0) (0, 0), HLine.aff (0, 1) (0, 0), HLine.aff (0, 2) (0, 0)]
    ![HPt.aff (2, 1) (2, 1), HPt.aff (1, 2) (1, 2), HPt.aff (2, 2) (1, 0)] := by decide

private lemma ce_aff_11 : isCounterexample (HLine.aff (1, 1) (0, 0)) (HPt.aff (0, 0) (0, 0))
    ![HPt.aff (1, 1) (0, 0), HPt.aff (2, 1) (2, 2), HPt.aff (2, 1) (1, 1)]
    ![HPt.aff (2, 2) (0, 0), HPt.aff (1, 1) (2, 1), HPt.aff (1, 2) (2, 2)]
    ![HLine.vert (2, 1), HLine.aff (1, 1) (1, 0), HLine.aff (2, 2) (2, 0)]
    ![HLine.aff (1, 0) (1, 0), HLine.aff (1, 1) (2, 0), HLine.aff (0, 2) (1, 2)]
    ![HLine.aff (0, 0) (0, 0), HLine.aff (0, 1) (0, 0), HLine.aff (0, 2) (0, 0)]
    ![HPt.aff (2, 1) (0, 1), HPt.inf (1, 1), HPt.aff (0, 2) (0, 2)] := by decide

private lemma ce_aff_12 : isCounterexample (HLine.aff (1, 2) (0, 0)) (HPt.aff (0, 0) (0, 0))
    ![HPt.aff (1, 1) (0, 0), HPt.aff (2, 1) (2, 2), HPt.aff (2, 1) (1, 1)]
    ![HPt.aff (2, 2) (0, 0), HPt.aff (1, 0) (0, 1), HPt.inf (0, 2)]
    ![HLine.vert (2, 1), HLine.aff (1, 1) (1, 0), HLine.aff (2, 2) (2, 0)]
    ![HLine.aff (0, 2) (0, 2), HLine.aff (0, 2) (1, 2), HLine.aff (1, 1) (2, 0)]
    ![HLine.aff (0, 0) (0, 0), HLine.aff (0, 1) (0, 0), HLine.aff (0, 2) (0, 0)]
    ![HPt.aff (2, 1) (1, 0), HPt.aff (0, 1) (2, 2), HPt.aff (0, 0) (2, 0)] := by decide

private lemma ce_aff_20 : isCounterexample (HLine.aff (2, 0) (0, 0)) (HPt.aff (0, 0) (0, 0))
    ![HPt.aff (1, 1) (0, 0), HPt.aff (2, 1) (2, 2), HPt.aff (2, 1) (1, 1)]
    ![HPt.aff (2, 2) (0, 0), HPt.aff (2, 2) (1, 2), HPt.aff (1, 1) (1, 2)]
    ![HLine.vert (2, 1), HLine.aff (1, 1) (1, 0), HLine.aff (2, 2) (2, 0)]
    ![HLine.aff (0, 0) (1, 2), HLine.aff (0, 1) (2, 1), HLine.vert (2, 2)]
    ![HLine.aff (0, 0) (0, 0), HLine.aff (0, 1) (0, 0), HLine.aff (0, 2) (0, 0)]
    ![HPt.aff (2, 1) (1, 2), HPt.aff (0, 2) (0, 1), HPt.aff (2, 2) (1, 0)] := by decide

private lemma ce_aff_21 : isCounterexample (HLine.aff (2, 1) (0, 0)) (HPt.aff (0, 0) (0, 0))
    ![HPt.aff (1, 1) (0, 0), HPt.aff (2, 1) (2, 2), HPt.aff (2, 1) (1, 1)]
    ![HPt.aff (2, 2) (0, 0), HPt.aff (2, 2) (1, 2), HPt.aff (2, 0) (0, 1)]
    ![HLine.vert (2, 1), HLine.aff (1, 1) (1, 0), HLine.aff (2, 2) (2, 0)]
    ![HLine.aff (1, 2) (1, 0), HLine.aff (1, 0) (1, 1), HLine.vert (2, 2)]
    ![HLine.aff (0, 0) (0, 0), HLine.aff (0, 1) (0, 0), HLine.aff (0, 2) (0, 0)]
    ![HPt.aff (2, 1) (2, 0), HPt.aff (1, 0) (2, 1), HPt.aff (2, 2) (1, 0)] := by decide

private lemma ce_aff_22 : isCounterexample (HLine.aff (2, 2) (0, 0)) (HPt.aff (0, 0) (0, 0))
    ![HPt.aff (1, 1) (0, 0), HPt.aff (2, 1) (2, 2), HPt.aff (2, 1) (1, 1)]
    ![HPt.aff (2, 2) (0, 0), HPt.aff (1, 0) (0, 1), HPt.aff (2, 2) (2, 1)]
    ![HLine.vert (2, 1), HLine.aff (1, 1) (1, 0), HLine.aff (2, 2) (2, 0)]
    ![HLine.aff (1, 2) (2, 2), HLine.vert (2, 2), HLine.aff (1, 1) (2, 0)]
    ![HLine.aff (0, 0) (0, 0), HLine.aff (0, 1) (0, 0), HLine.aff (0, 2) (0, 0)]
    ![HPt.aff (2, 1) (0, 2), HPt.aff (2, 2) (2, 0), HPt.aff (0, 0) (2, 0)] := by decide

private lemma ce_vert_0 : isCounterexample (HLine.vert (0, 0)) (HPt.aff (0, 0) (0, 0))
    ![HPt.aff (1, 1) (0, 0), HPt.aff (2, 1) (2, 2), HPt.aff (1, 1) (1, 2)]
    ![HPt.aff (2, 2) (0, 0), HPt.aff (0, 2) (1, 0), HPt.aff (2, 2) (2, 1)]
    ![HLine.aff (1, 0) (0, 1), HLine.vert (1, 1), HLine.aff (2, 2) (2, 0)]
    ![HLine.aff (2, 2) (0, 1), HLine.vert (2, 2), HLine.aff (1, 0) (1, 1)]
    ![HLine.aff (0, 0) (0, 0), HLine.aff (0, 1) (0, 0), HLine.aff (0, 2) (0, 0)]
    ![HPt.aff (0, 0) (0, 1), HPt.infV, HPt.aff (2, 0) (0, 1)] := by decide

private lemma origin_no_desargues_axis :
    ∀ l : HLine, hInc (HPt.aff (0, 0) (0, 0)) l → ¬ IsDesarguesAxis hInc l := by
  intro l hl
  cases l with
  | aff m b =>
    simp only [hInc] at hl
    have h0 : hmul (0, 0) m = (0, 0) := hmul_zero m
    rw [h0] at hl
    have hb : b = (0, 0) := by
      have : (0 : J9) + b = b := zero_add b
      change (0 : J9) = (0 : J9) + b at hl
      rw [this] at hl
      exact hl.symm
    subst hb
    rcases m with ⟨u, v⟩
    fin_cases u <;> fin_cases v
    · exact not_isDesarguesAxis_of_ce ce_aff_00
    · exact not_isDesarguesAxis_of_ce ce_aff_01
    · exact not_isDesarguesAxis_of_ce ce_aff_02
    · exact not_isDesarguesAxis_of_ce ce_aff_10
    · exact not_isDesarguesAxis_of_ce ce_aff_11
    · exact not_isDesarguesAxis_of_ce ce_aff_12
    · exact not_isDesarguesAxis_of_ce ce_aff_20
    · exact not_isDesarguesAxis_of_ce ce_aff_21
    · exact not_isDesarguesAxis_of_ce ce_aff_22
  | vert c =>
    simp only [hInc] at hl
    have hc : c = (0, 0) := hl.symm
    subst hc
    exact not_isDesarguesAxis_of_ce ce_vert_0
  | linf => exact False.elim hl

private def baseA : Fin 3 → HPt := ![HPt.infV, HPt.aff (0, 0) (0, 0), HPt.aff (1, 0) (0, 0)]
private def baseB : Fin 3 → HPt := ![HPt.aff (0, 0) (0, 0), HPt.infV, HPt.aff (1, 0) (0, 0)]

private lemma baseA_inj : Function.Injective baseA := by decide
private lemma baseB_inj : Function.Injective baseB := by decide

private lemma baseA_noThreeCollinear :
    ∀ (l : HLine), ¬ (hInc (baseA 0) l ∧ hInc (baseA 1) l ∧ hInc (baseA 2) l) := by
  intro l ⟨h0, h1, h2⟩
  cases l with
  | aff _ _ => exact h0
  | vert c =>
    simp only [baseA, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, hInc] at h1 h2
    exact (by decide : ((0 : ZMod 3), (0 : ZMod 3)) ≠ (1, 0)) (h1.trans h2.symm)
  | linf => exact h1

private lemma baseB_noThreeCollinear :
    ∀ (l : HLine), ¬ (hInc (baseB 0) l ∧ hInc (baseB 1) l ∧ hInc (baseB 2) l) := by
  intro l ⟨h0, h1, h2⟩
  exact baseA_noThreeCollinear l ⟨h1, h0, h2⟩

end OMA.Proof_mo_427957

theorem OMA.solution : type_of% @OMA.S_mo_427957.main := by
  intro n hn1 hn3 hAll
  let incFin : Fin n ↪ Fin 3 := ⟨fun j => ⟨j.val, by omega⟩, fun x y h => Fin.ext (by simpa using h)⟩
  let a : Fin n ↪ OMA.Proof_mo_427957.HPt := incFin.trans ⟨OMA.Proof_mo_427957.baseA, OMA.Proof_mo_427957.baseA_inj⟩
  let b : Fin n ↪ OMA.Proof_mo_427957.HPt := incFin.trans ⟨OMA.Proof_mo_427957.baseB, OMA.Proof_mo_427957.baseB_inj⟩
  have hncA : OMA.S_mo_427957.noThreeCollinear OMA.Proof_mo_427957.hInc a := by
    intro l i j k hij hjk hik hi hj hk
    have hset : ({incFin i, incFin j, incFin k} : Finset (Fin 3)) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      have h1 : incFin i ≠ incFin j := fun h => hij (incFin.injective h)
      have h2 : incFin j ≠ incFin k := fun h => hjk (incFin.injective h)
      have h3 : incFin i ≠ incFin k := fun h => hik (incFin.injective h)
      simp [Finset.card_insert_of_notMem, h1, h2, h3]
    have hmem : ∀ r : Fin 3, OMA.Proof_mo_427957.hInc (OMA.Proof_mo_427957.baseA r) l := by
      intro r
      have hr : r ∈ ({incFin i, incFin j, incFin k} : Finset (Fin 3)) := by rw [hset]; exact Finset.mem_univ r
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact hi
      · exact hj
      · exact hk
    exact OMA.Proof_mo_427957.baseA_noThreeCollinear l ⟨hmem 0, hmem 1, hmem 2⟩
  have hncB : OMA.S_mo_427957.noThreeCollinear OMA.Proof_mo_427957.hInc b := by
    intro l i j k hij hjk hik hi hj hk
    have hset : ({incFin i, incFin j, incFin k} : Finset (Fin 3)) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      have h1 : incFin i ≠ incFin j := fun h => hij (incFin.injective h)
      have h2 : incFin j ≠ incFin k := fun h => hjk (incFin.injective h)
      have h3 : incFin i ≠ incFin k := fun h => hik (incFin.injective h)
      simp [Finset.card_insert_of_notMem, h1, h2, h3]
    have hmem : ∀ r : Fin 3, OMA.Proof_mo_427957.hInc (OMA.Proof_mo_427957.baseB r) l := by
      intro r
      have hr : r ∈ ({incFin i, incFin j, incFin k} : Finset (Fin 3)) := by rw [hset]; exact Finset.mem_univ r
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact hi
      · exact hj
      · exact hk
    exact OMA.Proof_mo_427957.baseB_noThreeCollinear l ⟨hmem 0, hmem 1, hmem 2⟩
  have hfd : OMA.S_mo_427957.failsDesargues OMA.Proof_mo_427957.hInc :=
    OMA.Proof_mo_427957.failsDesargues_of_ce OMA.Proof_mo_427957.ce_aff_00
  obtain ⟨e, f, hef, hab⟩ := hAll OMA.Proof_mo_427957.HPt OMA.Proof_mo_427957.HLine hfd a b hncA hncB
  have h0 : e OMA.Proof_mo_427957.HPt.infV = OMA.Proof_mo_427957.HPt.aff (0, 0) (0, 0) := by
    have ha0 : a ⟨0, by omega⟩ = OMA.Proof_mo_427957.HPt.infV := rfl
    have hb0 : b ⟨0, by omega⟩ = OMA.Proof_mo_427957.HPt.aff (0, 0) (0, 0) := rfl
    have h := hab ⟨0, by omega⟩
    rw [ha0, hb0] at h
    exact h
  have hfl_ax : OMA.Proof_mo_427957.IsDesarguesAxis OMA.Proof_mo_427957.hInc (f OMA.Proof_mo_427957.HLine.linf) :=
    OMA.Proof_mo_427957.isDesarguesAxis_transport e f hef OMA.Proof_mo_427957.linf_isDesarguesAxis
  have hq_in : OMA.Proof_mo_427957.hInc (OMA.Proof_mo_427957.HPt.aff (0, 0) (0, 0))
      (f OMA.Proof_mo_427957.HLine.linf) := by
    rw [← h0]
    exact (hef OMA.Proof_mo_427957.HPt.infV OMA.Proof_mo_427957.HLine.linf).mp trivial
  exact OMA.Proof_mo_427957.origin_no_desargues_axis (f OMA.Proof_mo_427957.HLine.linf) hq_in hfl_ax
