import OMAStatements.S_mo_267811
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Data.Nat.Find

namespace OMA.S_mo_267811

variable {X : Type*} [LinearOrder X]

private theorem lex_append_prefix {x y : List X} (hy : y ≠ []) : x < x ++ y := by
  cases y with
  | nil => contradiction
  | cons a y =>
    simpa only [List.append_nil] using (List.append_left_lt (l₁ := x) (List.nil_lt_cons a y))

private theorem lex_le_append (x y : List X) : x ≤ x ++ y := by
  by_cases h : y = []
  · simp [h]
  · exact (lex_append_prefix h).le

private theorem lex_append_left_le {x y : List X} (h : x ≤ y) (p : List X) :
    p ++ x ≤ p ++ y := by
  rcases h.lt_or_eq with h | rfl
  · exact (List.append_left_lt h).le
  · exact le_rfl

private theorem lex_append_left_iff {x y z : List X} : x ++ y < x ++ z ↔ y < z := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    exact (List.lex_cons_iff (r := (· < ·))).trans ih

private theorem lex_prefix_or_uniform {x y : List X} (h : x < y) :
    (∃ r : List X, r ≠ [] ∧ y = x ++ r) ∨
      ∀ p q : List X, x ++ p < y ++ q := by
  change List.Lex (· < ·) x y at h
  induction h with
  | @nil a l =>
    exact Or.inl ⟨a :: l, List.cons_ne_nil _ _, rfl⟩
  | rel h =>
    exact Or.inr fun p q => List.Lex.rel h
  | @cons a l₁ l₂ h ih =>
    rcases ih with ⟨r, hr, he⟩ | hu
    · exact Or.inl ⟨r, hr, congrArg (List.cons a) he⟩
    · exact Or.inr fun p q => List.Lex.cons (hu p q)

private theorem lex_append_uniform {x y : List X} (h : x < y) (hl : y.length ≤ x.length)
    (p q : List X) : x ++ p < y ++ q := by
  rcases lex_prefix_or_uniform h with ⟨r, hr, he⟩ | hu
  · have hp := List.length_pos_iff.mpr hr
    simp only [he, List.length_append] at hl
    omega
  · exact hu p q

private theorem lex_append_right_le {x y : List X} (h : x ≤ y) (hl : y.length ≤ x.length)
    (p : List X) : x ++ p ≤ y ++ p := by
  rcases h.lt_or_eq with h | rfl
  · exact (lex_append_uniform h hl p p).le
  · exact le_rfl

omit [LinearOrder X] in
private theorem mem_properSuffixes {w s : List X} :
    s ∈ properSuffixes w ↔ ∃ p : List X, p ≠ [] ∧ s ≠ [] ∧ w = p ++ s := by
  cases w with
  | nil =>
      simp [properSuffixes]
  | cons a w =>
      simp only [properSuffixes, List.mem_filter, List.mem_tails, Bool.not_eq_true',
        List.isEmpty_eq_false_iff]
      constructor
      · rintro ⟨⟨p, rfl⟩, hs⟩
        exact ⟨a :: p, List.cons_ne_nil _ _, hs, rfl⟩
      · rintro ⟨p, hp, hs, he⟩
        cases p with
        | nil => contradiction
        | cons b p =>
          exact ⟨⟨p, (List.cons.inj he).2.symm⟩, hs⟩

private theorem split_spec {w a b : List X} (h : standardSplit w = some (a, b)) :
    a ≠ [] ∧ b ≠ [] ∧ w = a ++ b ∧ ∀ s ∈ properSuffixes w, b ≤ s := by
  unfold standardSplit at h
  cases hs : (properSuffixes w).min? with
  | none => simp [hs] at h
  | some s =>
    have hm := List.min?_eq_some_iff.mp hs
    simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨ha, rfl⟩
    obtain ⟨p, hp, hb, hw⟩ := mem_properSuffixes.mp hm.1
    have hpa : p = a := by simpa [hw, List.length_append, List.take_left] using ha
    subst p
    exact ⟨hp, hb, hw, hm.2⟩

private theorem standardSplit_lengths {w a b : List X} (h : standardSplit w = some (a, b)) :
    a.length < w.length ∧ b.length < w.length := by
  obtain ⟨ha, hb, hab, _⟩ := split_spec h
  have hpa := List.length_pos_iff.mpr ha
  have hpb := List.length_pos_iff.mpr hb
  simp only [hab, List.length_append]
  omega

private theorem split_of_min {a b : List X} (ha : a ≠ []) (hb : b ≠ [])
    (h : ∀ s ∈ properSuffixes (a ++ b), b ≤ s) :
    standardSplit (a ++ b) = some (a, b) := by
  have hm : (properSuffixes (a ++ b)).min? = some b :=
    List.min?_eq_some_iff.mpr ⟨mem_properSuffixes.mpr ⟨a, ha, hb, rfl⟩, h⟩
  simp [standardSplit, hm]

private theorem split_none {w : List X} (h : standardSplit w = none) :
    properSuffixes w = [] := by
  unfold standardSplit at h
  cases hm : (properSuffixes w).min? with
  | none => exact List.min?_eq_none_iff.mp hm
  | some b => simp [hm] at h

private theorem split_bracket {w a b : List X} (h : standardSplit w = some (a, b)) :
    standardBracket w = ⁅standardBracket a, standardBracket b⁆ := by
  rw [standardBracket, h]

private theorem split_lyndon {w a b : List X} (hw : IsLyndon w)
    (hs : standardSplit w = some (a, b)) :
    IsLyndon a ∧ IsLyndon b ∧ a < b := by
  obtain ⟨ha, hb, hab, hmin⟩ := split_spec hs
  have hwb : w < b := hw.2 _ (mem_properSuffixes.mpr ⟨a, ha, hb, hab⟩)
  refine ⟨⟨ha, ?_⟩, ⟨hb, ?_⟩, lt_of_le_of_lt ?_ hwb⟩
  · intro t ht
    obtain ⟨p, hp, ht, hat⟩ := mem_properSuffixes.mp ht
    have htb : t ++ b ≠ [] := by simp [hb]
    have hw' : w = p ++ (t ++ b) := by simp [hab, hat, List.append_assoc]
    have hlt := hw.2 _ (mem_properSuffixes.mpr ⟨p, hp, htb, hw'⟩)
    by_contra! hn
    rcases hn.lt_or_eq with hta | rfl
    · rcases lex_prefix_or_uniform hta with ⟨r, hr, har⟩ | huniform
      · have hrb : r ++ b ∈ properSuffixes w :=
          mem_properSuffixes.mpr ⟨t, ht, by simp [hb], by simp [hab, har, List.append_assoc]⟩
        have h' : r ++ b < b := lex_append_left_iff.mp
          (show t ++ (r ++ b) < t ++ b by simpa [hab, har, List.append_assoc] using hlt)
        exact (not_lt_of_ge (hmin _ hrb)) h'
      · exact (not_lt_of_ge (huniform b b).le) (hab ▸ hlt)
    · exact (lt_irrefl _) (hab ▸ hlt)
  · intro t ht
    obtain ⟨p, hp, ht, hbt⟩ := mem_properSuffixes.mp ht
    have hw' : w = (a ++ p) ++ t := by simp [hab, hbt, List.append_assoc]
    have hle := hmin _ (mem_properSuffixes.mpr ⟨a ++ p, by simp [ha], ht, hw'⟩)
    have hne : b ≠ t := by
      intro e
      have hh := congrArg List.length hbt
      simp [e, List.length_append, List.length_eq_zero_iff, hp] at hh
    exact lt_of_le_of_ne hle hne
  · rw [hab]; exact lex_le_append _ _

/-- The minimal proper suffix of a Lyndon word is its longest proper Lyndon suffix. -/
theorem standardSplit_longest {w a b : List X} (hw : IsLyndon w)
    (hs : standardSplit w = some (a, b)) :
    IsLyndon b ∧ ∀ t ∈ properSuffixes w, IsLyndon t → t.length ≤ b.length := by
  obtain ⟨ha, hb, hab, hmin⟩ := split_spec hs
  refine ⟨(split_lyndon hw hs).2.1, ?_⟩
  intro t ht htL
  by_contra! hlen
  obtain ⟨p, _, _, hpt⟩ := mem_properSuffixes.mp ht
  have hbt : b <:+ t := List.suffix_of_suffix_length_le ⟨a, hab.symm⟩ ⟨p, hpt.symm⟩ hlen.le
  obtain ⟨q, hq⟩ := hbt
  have hqn : q ≠ [] := by
    rintro rfl
    simp only [List.nil_append] at hq
    rw [hq] at hlen
    exact (lt_irrefl _) hlen
  exact (not_lt_of_ge (hmin t ht)) (htL.2 _ (mem_properSuffixes.mpr ⟨q, hqn, hb, hq.symm⟩))

private theorem concat_lt_right {u v : List X} (hu : IsLyndon u) (hv : IsLyndon v) (huv : u < v) :
    u ++ v < v := by
  rcases lex_prefix_or_uniform huv with ⟨r, hr, hvr⟩ | huniform
  · have hlt := hv.2 r (mem_properSuffixes.mpr ⟨u, hu.1, hr, hvr⟩)
    conv_rhs => rw [hvr]
    exact List.append_left_lt hlt
  · simpa using huniform v []

omit [LinearOrder X] in
private theorem suffix_cases {u v s : List X} (hs : s ∈ properSuffixes (u ++ v)) :
    s <:+ v ∨ ∃ t ∈ properSuffixes u, s = t ++ v := by
  obtain ⟨p, hp, hsn, hps⟩ := mem_properSuffixes.mp hs
  have h₁ : s <:+ u ++ v := ⟨p, hps.symm⟩
  have h₂ : v <:+ u ++ v := ⟨u, rfl⟩
  rcases List.suffix_or_suffix_of_suffix h₁ h₂ with h | ⟨t, ht⟩
  · exact Or.inl h
  · by_cases htn : t = []
    · subst t
      exact Or.inl (ht ▸ List.suffix_rfl)
    have hu : u = p ++ t := by
      apply List.append_cancel_right (bs := v)
      simpa [← ht, List.append_assoc] using hps
    exact Or.inr ⟨t, mem_properSuffixes.mpr ⟨p, hp, htn, hu⟩, ht.symm⟩

private theorem suffix_ge {s v : List X} (hv : IsLyndon v) (hsn : s ≠ []) (hs : s <:+ v) :
    v ≤ s := by
  obtain ⟨p, hp⟩ := hs
  by_cases h : p = []
  · simp [h] at hp
    exact hp.ge
  · exact (hv.2 _ (mem_properSuffixes.mpr ⟨p, h, hsn, hp.symm⟩)).le

private theorem lyndon_concat {u v : List X} (hu : IsLyndon u) (hv : IsLyndon v)
    (h : u < v) : IsLyndon (u ++ v) := by
  refine ⟨by simp [hu.1], ?_⟩
  intro s hs
  rcases suffix_cases hs with hv' | ⟨t, ht, rfl⟩
  · exact lt_of_lt_of_le (concat_lt_right hu hv h) (suffix_ge hv
      (mem_properSuffixes.mp hs).choose_spec.2.1 hv')
  · obtain ⟨p, _, _, hpu⟩ := mem_properSuffixes.mp ht
    have hl : t.length ≤ u.length := by simp [hpu]
    exact lex_append_uniform (hu.2 _ ht) hl v v

private theorem split_concat {u v : List X} (hu : IsLyndon u) (hv : IsLyndon v)
    (hmin : ∀ s ∈ properSuffixes u, v ≤ s) : standardSplit (u ++ v) = some (u, v) := by
  apply split_of_min hu.1 hv.1
  intro s hs
  rcases suffix_cases hs with hv' | ⟨t, ht, rfl⟩
  · exact suffix_ge hv (mem_properSuffixes.mp hs).choose_spec.2.1 hv'
  · exact le_trans (hmin _ ht) (lex_le_append _ _)


private theorem sparse_zip_add (a b : Coefficients X) :
    sparseZip (· + ·) rfl a b = a + b :=
  Finsupp.ext fun _ => rfl

private theorem sparse_zip_sub (a b : Coefficients X) :
    sparseZip (· - ·) rfl a b = a - b :=
  Finsupp.ext fun _ => rfl

omit [LinearOrder X] in
private theorem sparse_scale (k : ℤ) (a : Coefficients X) :
    sparseScale k a = k • a :=
  Finsupp.ext fun _ => rfl

private theorem sparse_word (w : List X) :
    sparseWord w = Finsupp.single w 1 := by
  ext t
  change (if t = w then 1 else 0) = Finsupp.single w 1 t
  rw [Finsupp.single_apply]
  by_cases h : t = w
  · simp [h]
  · simp [h, Ne.symm h]

private theorem collect_eq {c : Coefficients X} {f : List X → Option (Coefficients X)}
    {d : List X → Coefficients X} (h : ∀ w ∈ c.support, f w = some (d w)) :
    collect f c = some (∑ w ∈ c.support, c w • d w) := by
  have fold (l : List (List X)) (hl : ∀ w ∈ l, w ∈ c.support) :
      l.foldr (fun w acc => do
        let z ← f w
        let y ← acc
        pure (sparseZip (· + ·) rfl (sparseScale (c w) z) y)) (some 0) =
          some ((l.map fun w => c w • d w).sum) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.foldr_cons, h a (hl a (by simp)), ih (fun w hw => hl w (by simp [hw]))]
      simp [sparse_zip_add, sparse_scale]
  unfold collect
  rw [fold _ (by simp)]
  rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]

private theorem support_sub_cases {ι : Type*} {a b : ι →₀ ℤ} {w : ι}
    (hw : w ∈ (a - b).support) : w ∈ a.support ∨ w ∈ b.support := by
  rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hw
  by_contra! h
  rw [Finsupp.notMem_support_iff] at h
  simp [h.1, Finsupp.notMem_support_iff.mp h.2] at hw

private theorem support_weighted_sum {c : Coefficients X} {d : List X → Coefficients X}
    {w : List X} (hw : w ∈ (∑ a ∈ c.support, c a • d a).support) :
    ∃ a ∈ c.support, w ∈ (d a).support := by
  by_contra! h
  apply Finsupp.mem_support_iff.mp hw
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun a ha => by simp [Finsupp.notMem_support_iff.mp (h a ha)]

private def Returns (f : ℕ → Option (Coefficients X)) (P : Coefficients X → Prop) : Prop :=
  ∃ c, P c ∧ ∃ k : ℕ, ∀ n ≥ k, f n = some c

private def Expansion (u v : List X) (P : List X → Prop) (c : Coefficients X) : Prop :=
  evaluate c = ⁅standardBracket u, standardBracket v⁆ ∧ ∀ w ∈ c.support, P w

omit [LinearOrder X] in
private theorem Returns.mono {f : ℕ → Option (Coefficients X)} {P Q : Coefficients X → Prop}
    (h : Returns f P) (hPQ : ∀ c, P c → Q c) : Returns f Q := by
  obtain ⟨c, hc, hk⟩ := h
  exact ⟨c, hPQ c hc, hk⟩

private theorem orient_returns {f : ℕ → List X → List X → Option (Coefficients X)}
    {u v : List X} {P : List X → Prop}
    (h₁ : u < v → Returns (fun n => f n u v) (Expansion u v P))
    (h₂ : v < u → Returns (fun n => f n v u) (Expansion v u P)) :
    Returns (fun n => orient (f n) u v) (Expansion u v P) := by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · simpa [orient, huv] using h₁ huv
  · refine ⟨0, ⟨by simp, by simp⟩, 0, ?_⟩
    simp [orient]
  · obtain ⟨c, ⟨hc, hs⟩, k, hk⟩ := h₂ hvu
    refine ⟨-c, ⟨?_, ?_⟩, k, ?_⟩
    · rw [map_neg, hc, lie_skew]
    · simpa using hs
    · intro n hn
      simp [orient, hvu, hvu.not_gt, hk _ hn, sparse_scale]

private theorem collect_returns {c : Coefficients X}
    {f : ℕ → List X → Option (Coefficients X)} {z : List X → FreeLieAlgebra ℤ X}
    {P : List X → Prop}
    (h : ∀ a ∈ c.support, Returns (fun n => f n a)
      (fun d => evaluate d = z a ∧ ∀ w ∈ d.support, P w)) :
    Returns (fun n => collect (f n) c) (fun d =>
      evaluate d = ∑ a ∈ c.support, c a • z a ∧ ∀ w ∈ d.support, P w) := by
  classical
  choose d hd k hk using h
  let D : List X → Coefficients X := fun a => if ha : a ∈ c.support then d a ha else 0
  let K : List X → ℕ := fun a => if ha : a ∈ c.support then k a ha else 0
  refine ⟨∑ a ∈ c.support, c a • D a, ⟨?_, ?_⟩, c.support.sup K, ?_⟩
  · simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun a ha => by
      rw [show D a = d a ha from dif_pos ha, (hd a ha).1]
  · intro w hw
    obtain ⟨a, ha, hw⟩ := support_weighted_sum hw
    rw [show D a = d a ha from dif_pos ha] at hw
    exact (hd a ha).2 w hw
  · intro n hn
    apply collect_eq
    intro a ha
    have hka : K a ≤ n := (Finset.le_sup ha).trans hn
    rw [show K a = k a ha from dif_pos ha] at hka
    rw [show D a = d a ha from dif_pos ha]
    exact hk a ha n hka

private def Uses (A : Finset X) (w : List X) : Prop :=
  ∀ a ∈ w, a ∈ A

omit [LinearOrder X] in
private theorem uses_append {A : Finset X} {u v : List X} :
    Uses A (u ++ v) ↔ Uses A u ∧ Uses A v := by
  simp only [Uses, List.mem_append, or_imp, forall_and]

omit [LinearOrder X] in
private theorem Uses.of_perm {A : Finset X} {u v : List X}
    (h : Uses A u) (hp : v.Perm u) : Uses A v :=
  fun a ha => h a (hp.mem_iff.mp ha)

private def words (A : Finset X) : ℕ → Finset (List X)
  | 0 => {[]}
  | n + 1 => (A.product (words A n)).image fun p => p.1 :: p.2

private theorem mem_words (A : Finset X) (w : List X) (h : Uses A w) :
    w ∈ words A w.length := by
  induction w with
  | nil => simp [words]
  | cons a w ih =>
    exact Finset.mem_image.mpr ⟨(a, w), Finset.mem_product.mpr
      ⟨h a (by simp), ih (fun b hb => h b (by simp [hb]))⟩, rfl⟩

private def rank (A : Finset X) (w : List X) : ℕ :=
  ((words A w.length).filter fun t => w < t).card

private theorem rank_lt {A : Finset X} {u v : List X} (hu : Uses A u)
    (h : v < u) (hl : u.length = v.length) : rank A u < rank A v := by
  unfold rank
  have hm := mem_words A u hu
  rw [hl] at hm ⊢
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, h.trans hx.2⟩
  · intro he
    have hm' : u ∈ (words A v.length).filter fun t => v < t := Finset.mem_filter.mpr ⟨hm, h⟩
    rw [← he] at hm'
    exact (lt_irrefl u) (Finset.mem_filter.mp hm').2

private def measure (A : Finset X) (uv : List X × List X) : ℕ × ℕ × ℕ :=
  ((uv.1 ++ uv.2).length, rank A (uv.1 ++ uv.2), uv.1.length)

private def Precedes (A : Finset X) (p q : List X × List X) : Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (measure A p) (measure A q)

private theorem precedes_wf (A : Finset X) : WellFounded (Precedes A) :=
  InvImage.wf (measure A) (Prod.lex Nat.lt_wfRel
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf

private theorem precedes_length {A : Finset X} {a b u v : List X}
    (h : (a ++ b).length < (u ++ v).length) : Precedes A (a, b) (u, v) :=
  Prod.Lex.left _ _ h

private theorem precedes_lex {A : Finset X} {a b u v : List X}
    (hA : Uses A (a ++ b)) (hlen : (a ++ b).length = (u ++ v).length)
    (h : u ++ v < a ++ b) : Precedes A (a, b) (u, v) := by
  unfold Precedes measure
  rw [hlen]
  exact Prod.Lex.right _ (Prod.Lex.left _ _ (rank_lt hA h hlen))

private theorem precedes_left_length {A : Finset X} {a b u v : List X}
    (h : a ++ b = u ++ v) (hlen : a.length < u.length) :
    Precedes A (a, b) (u, v) := by
  unfold Precedes measure
  rw [h]
  exact Prod.Lex.right _ (Prod.Lex.right _ hlen)

private def WordSupport (u v w : List X) : Prop :=
  IsLyndon w ∧ w.Perm (u ++ v) ∧ u ++ v ≤ w

private theorem ordered_base {u v : List X} (hu : IsLyndon u) (hv : IsLyndon v) (h : u < v)
    (hmin : ∀ s ∈ properSuffixes u, v ≤ s)
    (he : ∀ n, normalizeOrdered (n + 1) u v = some (sparseWord (u ++ v))) :
    Returns (fun n => normalizeOrdered n u v) (Expansion u v (WordSupport u v)) := by
  refine ⟨sparseWord (u ++ v), ⟨?_, ?_⟩, 1, ?_⟩
  · rw [sparse_word, evaluate, Finsupp.linearCombination_single, one_smul]
    exact split_bracket (split_concat hu hv hmin)
  · intro w hw
    rw [sparse_word, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hw
    subst w
    exact ⟨lyndon_concat hu hv h, List.Perm.refl _, le_rfl⟩
  · intro n hn
    cases n with
    | zero => omega
    | succ n => exact he n


private theorem evaluate_bracket (u : List X) (c : Coefficients X) :
    ⁅standardBracket u, evaluate c⁆ = ∑ w ∈ c.support, c w • ⁅standardBracket u, standardBracket w⁆ := by
  simp [evaluate, Finsupp.linearCombination_apply, Finsupp.sum, lie_sum, lie_smul]

/-- Termination uses degree, reverse lexicographic rank of the concatenation, then the
length of the left word. The rank is used only for the proof. -/
private theorem ordered_terminates_on (A : Finset X) (p : List X × List X) :
    IsLyndon p.1 → IsLyndon p.2 → p.1 < p.2 → Uses A (p.1 ++ p.2) →
      Returns (fun n => normalizeOrdered n p.1 p.2) (Expansion p.1 p.2 (WordSupport p.1 p.2)) := by
  refine (precedes_wf A).induction (C := fun q =>
    IsLyndon q.1 → IsLyndon q.2 → q.1 < q.2 → Uses A (q.1 ++ q.2) →
      Returns (fun n => normalizeOrdered n q.1 q.2) (Expansion q.1 q.2 (WordSupport q.1 q.2))) p ?_
  rintro ⟨u, v⟩ ih hu hv huv hA
  change Returns (fun n => normalizeOrdered n u v) (Expansion u v (WordSupport u v))
  cases hs : standardSplit u with
  | none =>
    apply ordered_base hu hv huv
    · simp [split_none hs]
    · intro n
      simp [normalizeOrdered, hs]
  | some ab =>
    obtain ⟨a, b⟩ := ab
    obtain ⟨ha, hb, hab⟩ := split_lyndon hu hs
    obtain ⟨han, hbn, huab, hmin⟩ := split_spec hs
    by_cases hbv : b < v
    swap
    · apply ordered_base hu hv huv
      · exact fun w hw => (le_of_not_gt hbv).trans (hmin w hw)
      · intro n
        simp [normalizeOrdered, hs, hbv]
    have hap : a.length < u.length := (standardSplit_lengths hs).1
    have hbp : b.length < u.length := (standardSplit_lengths hs).2
    have haA : Uses A a := (uses_append.mp (huab ▸ (uses_append.mp hA).1)).1
    have hbA : Uses A b := (uses_append.mp (huab ▸ (uses_append.mp hA).1)).2
    have hvA : Uses A v := (uses_append.mp hA).2
    obtain ⟨c, hc, nc, hnc⟩ := ih (b, v)
      (precedes_length (by simpa using Nat.add_lt_add_right hbp v.length))
      hb hv hbv (uses_append.mpr ⟨hbA, hvA⟩)
    obtain ⟨d, hd, nd, hnd⟩ := ih (a, v)
      (precedes_length (by simpa using Nat.add_lt_add_right hap v.length))
      ha hv (hab.trans hbv) (uses_append.mpr ⟨haA, hvA⟩)
    have he : ∀ t ∈ c.support, Returns (fun n => normalizeOrdered n a t)
        (Expansion a t (WordSupport u v)) := by
      intro t ht
      obtain ⟨htL, htP, htQ⟩ := hc.2 t ht
      have hat : a < t := hab.trans_le ((lex_le_append b v).trans htQ)
      have hP : (a ++ t).Perm (u ++ v) := by
        simpa [huab, List.append_assoc] using htP.append_left a
      have hQ : u ++ v ≤ a ++ t := by
        simpa [huab, List.append_assoc] using lex_append_left_le htQ a
      have hAT : Uses A (a ++ t) := hA.of_perm hP
      have hdec : Precedes A (a, t) (u, v) := by
        rcases hQ.lt_or_eq with hlt | heq
        · exact precedes_lex hAT hP.length_eq hlt
        · exact precedes_left_length heq.symm hap
      exact (ih (a, t) hdec ha htL hat hAT).mono fun q hq =>
        ⟨hq.1, fun w hw => ⟨(hq.2 w hw).1, (hq.2 w hw).2.1.trans hP,
          hQ.trans (hq.2 w hw).2.2⟩⟩
    have hf : ∀ t ∈ d.support, Returns (fun n => orient (normalizeOrdered n) b t)
        (Expansion b t (WordSupport u v)) := by
      intro t ht
      obtain ⟨htL, htP, htQ⟩ := hd.2 t ht
      have hP₁ : (t ++ b).Perm (u ++ v) := (htP.append_right b).trans (by
        simpa [huab, List.append_assoc] using (List.perm_append_comm (l₁ := v) (l₂ := b)).append_left a)
      have hP₂ : (b ++ t).Perm (u ++ v) := List.perm_append_comm.trans hP₁
      have hQ₁ : u ++ v < t ++ b := by
        have hbt : b ++ v < v ++ b := (concat_lt_right hb hv hbv).trans (lex_append_prefix hbn)
        have hlt : u ++ v < (a ++ v) ++ b := by
          simpa [huab, List.append_assoc] using List.append_left_lt (l₁ := a) hbt
        have hle := lex_append_right_le htQ htP.length_eq.le b
        exact hlt.trans_le hle
      have hQ₂ : u ++ v < b ++ t := by
        have hub : u < b := hu.2 b (mem_properSuffixes.mpr ⟨a, han, hbn, huab⟩)
        exact lex_append_uniform hub hbp.le v t
      have hBT := hA.of_perm hP₂
      have hTB := hA.of_perm hP₁
      apply orient_returns
      · intro hbt
        exact (ih (b, t) (precedes_lex hBT hP₂.length_eq hQ₂) hb htL hbt hBT).mono fun q hq =>
          ⟨hq.1, fun w hw => ⟨(hq.2 w hw).1, (hq.2 w hw).2.1.trans hP₂,
            hQ₂.le.trans (hq.2 w hw).2.2⟩⟩
      · intro htb
        exact (ih (t, b) (precedes_lex hTB hP₁.length_eq hQ₁) htL hb htb hTB).mono fun q hq =>
          ⟨hq.1, fun w hw => ⟨(hq.2 w hw).1, (hq.2 w hw).2.1.trans hP₁,
            hQ₁.le.trans (hq.2 w hw).2.2⟩⟩
    obtain ⟨e, hE, ne, hne⟩ := collect_returns
      (z := fun t => ⁅standardBracket a, standardBracket t⁆) he
    obtain ⟨f, hF, nf, hnf⟩ := collect_returns
      (z := fun t => ⁅standardBracket b, standardBracket t⁆) hf
    let k := max (max nc nd) (max ne nf)
    refine ⟨e - f, ⟨?_, ?_⟩, k + 1, ?_⟩
    · rw [map_sub, hE.1, hF.1, ← evaluate_bracket, ← evaluate_bracket, hc.1, hd.1,
        ← lie_lie, ← split_bracket hs]
    · intro w hw
      exact (support_sub_cases hw).elim (hE.2 w) (hF.2 w)
    · intro n hn
      cases n with
      | zero => omega
      | succ n =>
        have hkn : k ≤ n := by omega
        have hcd : max nc nd ≤ n := (le_max_left _ _).trans hkn
        have hef : max ne nf ≤ n := (le_max_right _ _).trans hkn
        simp [normalizeOrdered, hs, hbv, hnc _ ((le_max_left _ _).trans hcd),
          hnd _ ((le_max_right _ _).trans hcd), hne _ ((le_max_left _ _).trans hef),
          hnf _ ((le_max_right _ _).trans hef), sparse_zip_sub]

private theorem ordered_terminates {u v : List X}
    (hu : IsLyndon u) (hv : IsLyndon v) (h : u < v) :
    Returns (fun n => normalizeOrdered n u v) (Expansion u v (WordSupport u v)) :=
  ordered_terminates_on (u ++ v).toFinset (u, v) hu hv h
    (fun _ ha => List.mem_toFinset.mpr ha)

private theorem normalization_terminates {u v : List X} (hu : IsLyndon u) (hv : IsLyndon v) :
    Returns (fun n => normalize n u v) (Expansion u v fun w =>
      IsLyndon w ∧ w.Perm (u ++ v) ∧ (u < v → u ++ v ≤ w)) := by
  apply orient_returns
  · exact fun h => (ordered_terminates hu hv h).mono fun _ hc =>
      ⟨hc.1, fun w hw => ⟨(hc.2 w hw).1, (hc.2 w hw).2.1, fun _ => (hc.2 w hw).2.2⟩⟩
  · exact fun h => (ordered_terminates hv hu h).mono fun _ hc =>
      ⟨hc.1, fun w hw => ⟨(hc.2 w hw).1, (hc.2 w hw).2.1.trans List.perm_append_comm,
        fun h' => (lt_asymm h h').elim⟩⟩


private def Preserves {α : Type*} (x y : Option α) : Prop :=
  ∀ a, x = some a → y = some a

private theorem Preserves.bind {α β : Type*} {x y : Option α} {f g : α → Option β}
    (h : Preserves x y) (hf : ∀ a, Preserves (f a) (g a)) :
    Preserves (x.bind f) (y.bind g) := by
  intro b hb
  obtain ⟨a, ha, hab⟩ := Option.bind_eq_some_iff.mp hb
  exact Option.bind_eq_some_iff.mpr ⟨a, h a ha, hf a b hab⟩

private theorem collect_preserves {f g : List X → Option (Coefficients X)}
    (h : ∀ w, Preserves (f w) (g w)) (c : Coefficients X) :
    Preserves (collect f c) (collect g c) := by
  unfold collect
  induction c.support.sort with
  | nil => exact fun _ h => h
  | cons w l ih =>
    exact (h w).bind fun _ => ih.bind fun _ _ he => he

private theorem orient_preserves {f g : List X → List X → Option (Coefficients X)}
    (h : ∀ u v, Preserves (f u v) (g u v)) (u v : List X) :
    Preserves (orient f u v) (orient g u v) := by
  by_cases huv : u < v
  · simpa only [orient, huv, if_true] using h u v
  by_cases hvu : v < u
  · simp only [orient, huv, if_false, hvu, if_true]
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ha
    rw [h v u b hb, Option.map_some]
  · simp only [orient, huv, hvu, if_false]
    exact fun _ h => h

private theorem ordered_preserves {m n : ℕ} (h : m ≤ n) (u v : List X) :
    Preserves (normalizeOrdered m u v) (normalizeOrdered n u v) := by
  induction m generalizing n u v with
  | zero =>
    intro c hc
    simp [normalizeOrdered] at hc
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hmn := Nat.le_of_succ_le_succ h
      cases hs : standardSplit u with
      | none =>
        simp only [normalizeOrdered, hs]
        exact fun _ h => h
      | some ab =>
        obtain ⟨a, b⟩ := ab
        by_cases hb : b < v
        · simp only [normalizeOrdered, hs, if_pos hb]
          exact (ih hmn b v).bind fun c => (ih hmn a v).bind fun d =>
            (collect_preserves (ih hmn a) c).bind fun _ =>
              (collect_preserves (orient_preserves (ih hmn) b) d).bind fun _ _ he => he
        · simp only [normalizeOrdered, hs, if_neg hb]
          exact fun _ h => h

private theorem normalize_preserves {m n : ℕ} (h : m ≤ n) (u v : List X) :
    Preserves (normalize m u v) (normalize n u v) :=
  orient_preserves (ordered_preserves h) u v

private theorem has_success (u v : List X) (hu : IsLyndon u) (hv : IsLyndon v) :
    ∃ i : ℕ, (normalize (2 ^ i) u v).isSome := by
  obtain ⟨c, _, k, hk⟩ := normalization_terminates hu hv
  change ∀ n ≥ k, normalize n u v = some c at hk
  exact ⟨k, by rw [hk _ Nat.lt_two_pow_self.le]; rfl⟩

/-- Compute the structure constants by doubling the recursion depth until a result is available. -/
def structureConstants (u v : List X) (hu : IsLyndon u) (hv : IsLyndon v) : Coefficients X :=
  let h := has_success u v hu hv
  (normalize (2 ^ Nat.find h) u v).get (Nat.find_spec h)

private abbrev WordRing (X : Type*) := MonoidAlgebra ℤ (FreeMonoid X)

noncomputable local instance : LieRing (WordRing X) := LieRing.ofAssociativeRing

private noncomputable def toWordRing : FreeLieAlgebra ℤ X →ₗ⁅ℤ⁆ WordRing X :=
  FreeLieAlgebra.lift ℤ fun x => MonoidAlgebra.single (FreeMonoid.of x) 1

private def Leading (p : WordRing X) (w : List X) : Prop :=
  p.coeff (FreeMonoid.ofList w) = 1 ∧
    ∀ t ∈ p.coeff.support, (FreeMonoid.toList t).length = w.length ∧ w ≤ FreeMonoid.toList t

private theorem leading_coeff_mem {p : WordRing X} {w : List X} (h : Leading p w) :
    FreeMonoid.ofList w ∈ p.coeff.support :=
  Finsupp.mem_support_iff.mpr (h.1 ▸ one_ne_zero)

private theorem leading_mul {p q : WordRing X} {u v : List X}
    (hp : Leading p u) (hq : Leading q v) : Leading (p * q) (u ++ v) := by
  classical
  constructor
  · rw [MonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_single_of_mem
      (FreeMonoid.ofList u) (leading_coeff_mem hp)]
    · rw [Finsupp.sum, Finset.sum_eq_single_of_mem (FreeMonoid.ofList v) (leading_coeff_mem hq)]
      · simp [hp.1, hq.1]
      · intro b _ hne
        have hb : FreeMonoid.ofList u * b ≠ FreeMonoid.ofList (u ++ v) := by
          rw [FreeMonoid.ofList_append]
          exact fun h => hne (mul_left_cancel h)
        exact if_neg hb
    · intro a ha hne
      unfold Finsupp.sum
      apply Finset.sum_eq_zero
      intro b _
      have hab : a * b ≠ FreeMonoid.ofList (u ++ v) := by
        intro he
        apply hne
        apply FreeMonoid.toList.injective
        have h := congrArg (fun t : FreeMonoid X => FreeMonoid.toList t) he
        rw [FreeMonoid.toList_mul, FreeMonoid.toList_ofList] at h
        rw [FreeMonoid.toList_ofList]
        exact List.append_inj_left h (hp.2 a ha).1
      exact if_neg hab
  · intro w hw
    have hpair : ∃ a ∈ p.coeff.support, ∃ b ∈ q.coeff.support, a * b = w := by
      by_contra! hn
      apply Finsupp.mem_support_iff.mp hw
      rw [MonoidAlgebra.coeff_mul]
      exact Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => by simp [hn a ha b hb]
    obtain ⟨a, ha, b, hb, rfl⟩ := hpair
    simp only [FreeMonoid.toList_mul, List.length_append]
    exact ⟨by rw [(hp.2 a ha).1, (hq.2 b hb).1],
      (lex_append_right_le (hp.2 a ha).2 (hp.2 a ha).1.le v).trans
        (lex_append_left_le (hq.2 b hb).2 a.toList)⟩

private theorem leading_sub {p q : WordRing X} {u v : List X} (hp : Leading p u)
    (hq : Leading q v) (h : u < v) (hlen : u.length = v.length) : Leading (p - q) u := by
  constructor
  · have hz : q.coeff (FreeMonoid.ofList u) = 0 := by
      by_contra hn
      have hle := (hq.2 _ (Finsupp.mem_support_iff.mpr hn)).2
      exact (not_le_of_gt h) (by simpa using hle)
    rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, hp.1, hz, sub_zero]
  · intro t ht
    rw [MonoidAlgebra.coeff_sub] at ht
    rcases support_sub_cases ht with ht | ht
    · exact hp.2 t ht
    · exact ⟨(hq.2 t ht).1.trans hlen.symm, h.le.trans (hq.2 t ht).2⟩

private theorem leading_bracket {u v : List X} (hu : IsLyndon u) (hv : IsLyndon v)
    (h : u < v) {p q : WordRing X} (hp : Leading p u) (hq : Leading q v) :
    Leading ⁅p, q⁆ (u ++ v) := by
  have h' := (concat_lt_right hu hv h).trans (lex_append_prefix hu.1)
  exact leading_sub (leading_mul hp hq) (leading_mul hq hp) h' (by simp [Nat.add_comm])

/-- Standard bracketings have their own word as the first associative monomial,
with coefficient one. -/
private theorem standard_leading (w : List X) (hw : IsLyndon w) :
    Leading (toWordRing (standardBracket w)) w := by
  induction w using (_root_.measure (fun w : List X => w.length)).wf.induction with
  | h w ih =>
    cases hs : standardSplit w with
    | some ab =>
      obtain ⟨a, b⟩ := ab
      obtain ⟨ha, hb, hab⟩ := split_lyndon hw hs
      have hlead := leading_bracket ha hb hab (ih a (standardSplit_lengths hs).1 ha)
        (ih b (standardSplit_lengths hs).2 hb)
      rw [split_bracket hs, LieHom.map_lie, (split_spec hs).2.2.1]
      exact hlead
    | none =>
      obtain ⟨x, rfl⟩ : ∃ x, w = [x] := by
        cases w with
        | nil => exact (hw.1 rfl).elim
        | cons x t =>
          cases t with
          | nil => exact ⟨x, rfl⟩
          | cons y t =>
            have hm : y :: t ∈ properSuffixes (x :: y :: t) :=
              mem_properSuffixes.mpr ⟨[x], by simp, by simp, rfl⟩
            rw [split_none hs] at hm
            exact (List.not_mem_nil hm).elim
      rw [standardBracket, hs]
      change Leading (toWordRing (FreeLieAlgebra.of ℤ x)) [x]
      have hg : toWordRing (FreeLieAlgebra.of ℤ x) =
          (MonoidAlgebra.single (FreeMonoid.of x) 1 : WordRing X) :=
        FreeLieAlgebra.lift_of_apply (R := ℤ)
          (fun y => (MonoidAlgebra.single (FreeMonoid.of y) 1 : WordRing X)) x
      rw [hg]
      constructor
      · simp
      · intro t ht
        rw [MonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at ht
        simp [ht]

private theorem coefficient_at_first {c : Coefficients X} {w : List X}
    (hw : IsLyndon w) (hL : ∀ a ∈ c.support, IsLyndon a)
    (hle : ∀ a ∈ c.support, w ≤ a) :
    (toWordRing (evaluate c)).coeff (FreeMonoid.ofList w) = c w := by
  classical
  have hsum : (toWordRing (evaluate c)).coeff (FreeMonoid.ofList w) =
      ∑ a ∈ c.support, c a • (toWordRing (standardBracket a)).coeff (FreeMonoid.ofList w) := by
    simp only [evaluate, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
      MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  rw [hsum, Finset.sum_eq_single w]
  · simp [(standard_leading w hw).1]
  · intro a ha hne
    have hlt : w < a := lt_of_le_of_ne (hle a ha) hne.symm
    have hz : (toWordRing (standardBracket a)).coeff (FreeMonoid.ofList w) = 0 := by
      by_contra hz
      have hb := (standard_leading a (hL a ha)).2 _ (Finsupp.mem_support_iff.mpr hz)
      exact (not_le_of_gt hlt) (by simpa using hb.2)
    simp [hz]
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

private theorem evaluate_injective_on_lyndon {c : Coefficients X}
    (h : ∀ w ∈ c.support, IsLyndon w) (he : evaluate c = 0) : c = 0 := by
  classical
  by_contra hn
  have hp := Finsupp.support_nonempty_iff.mpr hn
  let w := c.support.min' hp
  have hw : w ∈ c.support := Finset.min'_mem _ _
  have hcoeff := coefficient_at_first (h w hw) h (fun a ha => Finset.min'_le _ a ha)
  rw [he, map_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  exact Finsupp.mem_support_iff.mp hw hcoeff.symm

private theorem first_bracket_coefficient {u v : List X} {c : Coefficients X}
    (hu : IsLyndon u) (hv : IsLyndon v) (huv : u < v)
    (hL : ∀ w ∈ c.support, IsLyndon w) (hmin : ∀ w ∈ c.support, u ++ v ≤ w)
    (he : evaluate c = ⁅standardBracket u, standardBracket v⁆) : c (u ++ v) = 1 := by
  have hcoeff := coefficient_at_first (lyndon_concat hu hv huv) hL hmin
  have hlead := leading_bracket hu hv huv (standard_leading u hu) (standard_leading v hv)
  rw [he, LieHom.map_lie, hlead.1] at hcoeff
  exact hcoeff.symm

end OMA.S_mo_267811

open OMA.S_mo_267811 in
theorem OMA.solution : type_of% @OMA.S_mo_267811.main := by
  intro X _ u v hu hv
  obtain ⟨c, ⟨he, hs⟩, k, hk⟩ := normalization_terminates hu hv
  change ∀ n ≥ k, normalize n u v = some c at hk
  have hresult (n : ℕ) (d : Coefficients X) (hd : normalize n u v = some d) : d = c := by
    have h := normalize_preserves (le_max_left n k) u v d hd
    rw [hk _ (le_max_right n k), Option.some.injEq] at h
    exact h.symm
  have hfirst : structureConstants u v hu hv = c :=
    hresult _ _ (Option.eq_some_of_isSome (Nat.find_spec (has_success u v hu hv)))
  have hL : ∀ w ∈ c.support, IsLyndon w := fun w hw => (hs w hw).1
  refine ⟨structureConstants u v hu hv, ?_⟩
  rw [hfirst]
  refine ⟨hs, he, ?_, ?_, hresult, k, hk⟩
  · intro d hD hde
    apply sub_eq_zero.mp
    apply evaluate_injective_on_lyndon
    · intro w hw
      exact (support_sub_cases hw).elim (hD w) (hL w)
    · rw [map_sub, hde, he, sub_self]
  · intro huv
    exact first_bracket_coefficient hu hv huv hL (fun w hw => (hs w hw).2.2 huv) he
