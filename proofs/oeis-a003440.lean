import OMAStatements.S_oeis_a003440
import Mathlib

open scoped BigOperators

namespace OMA_Helpers

open OMA.S_oeis_a003440

def Good (l : List Bool) : Prop :=
  ∀ (i : ℕ) (b : Bool), l[i]? = some b →
    l[i + 1]? = some b → l[i + 2]? = some b → False

def Starts (b : Bool) (l : List Bool) : Prop :=
  ∀ x, l[0]? = some x → x = b

theorem good_cons (b : Bool) (l : List Bool) :
    Good (b :: l) ↔ (l[0]? = some b → l[1]? ≠ some b) ∧ Good l := by
  constructor
  · intro h
    refine ⟨fun h₀ h₁ => h 0 b (by simp) (by simpa using h₀) (by simpa using h₁), ?_⟩
    intro i x h₀ h₁ h₂
    exact h (i + 1) x (by simpa using h₀) (by simpa using h₁) (by simpa using h₂)
  · rintro ⟨h, ht⟩ i x h₀ h₁ h₂
    cases i with
    | zero =>
        have e : b = x := by simpa using h₀
        subst x
        exact h (by simpa using h₁) (by simpa using h₂)
    | succ i =>
        exact ht i x (by simpa using h₀) (by simpa using h₁) (by simpa using h₂)

theorem starts_not (b : Bool) (l : List Bool) :
    Starts (!b) l ↔ l[0]? ≠ some b := by
  cases l with
  | nil => simp [Starts]
  | cons x xs => cases b <;> cases x <;> simp [Starts]

def emit (b : Bool) : List Bool → List Bool
  | [] => []
  | d :: ds => b :: (if d then b :: emit (!b) ds else emit (!b) ds)

def parse : List Bool → List Bool
  | [] => []
  | [_] => [false]
  | b :: c :: l => if b = c then true :: parse l else false :: parse (c :: l)

theorem starts_emit (b : Bool) (ds : List Bool) : Starts b (emit b ds) := by
  cases ds <;> simp [emit, Starts]

theorem good_emit (b : Bool) (ds : List Bool) : Good (emit b ds) := by
  induction ds generalizing b with
  | nil => simp [emit, Good]
  | cons d ds ih =>
      have h := (starts_not b _).mp (starts_emit (!b) ds)
      have ht := ih (!b)
      have hs : Good (b :: emit (!b) ds) :=
        (good_cons _ _).mpr ⟨fun e => (h e).elim, ht⟩
      cases d
      · simpa [emit] using hs
      · simp only [emit, if_true]
        exact (good_cons _ _).mpr ⟨fun _ => by simpa using h, hs⟩

theorem parse_prefix (b : Bool) (l : List Bool) (h : Starts (!b) l) :
    parse (b :: l) = false :: parse l := by
  cases l with
  | nil => rfl
  | cons x xs =>
      have hne : b ≠ x := fun e => (starts_not b _).mp h (by simp [e])
      simp [parse, hne]

theorem parse_emit (b : Bool) (ds : List Bool) : parse (emit b ds) = ds := by
  induction ds generalizing b with
  | nil => rfl
  | cons d ds ih =>
      cases d
      · simp [emit, parse_prefix b _ (starts_emit (!b) ds), ih]
      · simp [emit, parse, ih]

theorem emit_parse (b : Bool) (l : List Bool) (hs : Starts b l) (hg : Good l) :
    emit b (parse l) = l := by
  match l with
  | [] => rfl
  | [x] =>
      have hx := hs x (by simp)
      subst x
      rfl
  | x :: y :: xs =>
      have hx := hs x (by simp)
      subst x
      have ht := (good_cons _ _).mp hg
      by_cases hy : b = y
      · subst y
        have hxs : Starts (!b) xs := (starts_not b _).mpr (by simpa using ht.1 (by simp))
        have e := emit_parse (!b) xs hxs ((good_cons _ _).mp ht.2).2
        simp [parse, emit, e]
      · have hys : Starts (!b) (y :: xs) := (starts_not b _).mpr (by simpa using Ne.symm hy)
        have e := emit_parse (!b) (y :: xs) hys ht.2
        simp [parse, emit, hy, e]
termination_by l.length

def splitRuns : List Bool → List Bool × List Bool
  | [] => ([], [])
  | d :: ds => (d :: (splitRuns ds).2, (splitRuns ds).1)

def joinRuns : List Bool → List Bool → List Bool
  | [], _ => []
  | x :: _, [] => [x]
  | x :: xs, y :: ys => x :: y :: joinRuns xs ys

def Shape (p : List Bool × List Bool) : Prop :=
  p.1.length = p.2.length ∨ p.1.length = p.2.length + 1

theorem shape_split (ds : List Bool) : Shape (splitRuns ds) := by
  induction ds with
  | nil => simp [Shape, splitRuns]
  | cons d ds ih =>
      simp only [Shape, splitRuns, List.length_cons] at *
      omega

theorem split_join (xs ys : List Bool) (h : Shape (xs, ys)) :
    splitRuns (joinRuns xs ys) = (xs, ys) := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => simp [Shape] at h
  | cons x xs ih =>
      cases ys with
      | nil =>
          have hx : xs.length = 0 := by
            simp only [Shape, List.length_cons, List.length_nil] at h
            omega
          have e : xs = [] := by simpa using hx
          subst xs
          rfl
      | cons y ys =>
          have hs : Shape (xs, ys) := by
            simp only [Shape, List.length_cons] at *
            omega
          simp [joinRuns, splitRuns, ih ys hs]

theorem split_injective : Function.Injective splitRuns := by
  intro ds
  induction ds with
  | nil =>
      intro es h
      cases es with
      | nil => rfl
      | cons e es =>
          have he := congrArg Prod.fst h
          simp [splitRuns] at he
  | cons d ds ih =>
      intro es h
      cases es with
      | nil =>
          have he := congrArg Prod.fst h
          simp [splitRuns] at he
      | cons e es =>
          have h₁ := congrArg Prod.fst h
          have h₂ := congrArg Prod.snd h
          simp only [splitRuns, List.cons.injEq] at h₁ h₂
          have h₃ : splitRuns ds = splitRuns es := Prod.ext h₂ h₁.2
          rw [h₁.1, ih h₃]

def weight (ds : List Bool) : ℕ := ds.length + ds.count true

theorem weight_cons (d : Bool) (ds : List Bool) :
    weight (d :: ds) = weight ds + (if d then 2 else 1) := by
  cases d <;> simp [weight] <;> omega

theorem counts_emit (b : Bool) (ds : List Bool) :
    (emit b ds).count b = weight (splitRuns ds).1 ∧
    (emit b ds).count (!b) = weight (splitRuns ds).2 := by
  induction ds generalizing b with
  | nil => simp [emit, splitRuns, weight]
  | cons d ds ih =>
      have h := ih (!b)
      cases b <;> cases d <;>
        simp_all [emit, splitRuns, weight_cons, Nat.add_comm] <;> omega

theorem sum_counts (l : List Bool) : l.count false + l.count true = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      cases b <;> simp <;> omega

def listEquiv (k : ℕ) : (Fin k → Bool) ≃ {l : List Bool // l.length = k} where
  toFun v := ⟨List.ofFn v, by simp⟩
  invFun l i := l.1[i.val]'(by simpa only [l.2] using i.isLt)
  left_inv v := by
    funext i
    simp [List.getElem_ofFn]
  right_inv l := by
    apply Subtype.ext
    apply List.ext_getElem
    · simpa using l.2.symm
    · intro i hi hj
      simp [List.getElem_ofFn]

theorem ofFn_get_some {k : ℕ} (v : Fin k → Bool) (i : ℕ) (b : Bool) :
    (List.ofFn v)[i]? = some b ↔ ∃ h : i < k, v ⟨i, h⟩ = b := by
  rw [List.getElem?_eq_some_iff]
  simp [List.getElem_ofFn]

theorem count_ofFn (k : ℕ) (v : Fin k → Bool) (b : Bool) :
    (List.ofFn v).count b = (Finset.univ.filter (fun i => v i = b)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.ofFn_succ, List.count_cons, Finset.card_filter, Fin.sum_univ_succ]
      rw [ih]
      simp only [Finset.card_filter]
      by_cases h : v 0 = b <;> simp [h, Ne.symm, Nat.add_comm]

def Words (n : ℕ) :=
  {l : List Bool // l.length = 2 * n ∧ l.count false = n ∧ Starts false l ∧ Good l}

theorem valid_list (n : ℕ) (v : Fin (2 * n) → Bool) :
    isValidVector n v ↔ (List.ofFn v).count false = n ∧
      Starts false (List.ofFn v) ∧ Good (List.ofFn v) := by
  rw [isValidVector, count_ofFn]
  constructor
  · rintro ⟨hc, hs, hg⟩
    refine ⟨hc, ?_, ?_⟩
    · intro b h
      obtain ⟨hi, hv⟩ := (ofFn_get_some v 0 b).mp h
      exact hv.symm.trans (hs ⟨0, hi⟩ rfl)
    · intro i b h₀ h₁ h₂
      obtain ⟨hi, e₀⟩ := (ofFn_get_some v i b).mp h₀
      obtain ⟨hj, e₁⟩ := (ofFn_get_some v (i + 1) b).mp h₁
      obtain ⟨hk, e₂⟩ := (ofFn_get_some v (i + 2) b).mp h₂
      exact hg ⟨i, hi⟩ ⟨i + 1, hj⟩ ⟨i + 2, hk⟩ rfl rfl
        ⟨e₀.trans e₁.symm, e₁.trans e₂.symm⟩
  · rintro ⟨hc, hs, hg⟩
    refine ⟨hc, ?_, ?_⟩
    · rintro ⟨i, hi⟩ e
      change i = 0 at e
      subst i
      exact hs _ ((ofFn_get_some v 0 _).mpr ⟨hi, rfl⟩)
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ e₁ e₂ ⟨h₁, h₂⟩
      change j = i + 1 at e₁
      change k = j + 1 at e₂
      subst j
      subst k
      exact hg i (v ⟨i, hi⟩) ((ofFn_get_some v i _).mpr ⟨hi, rfl⟩)
        ((ofFn_get_some v (i + 1) _).mpr ⟨hj, h₁.symm⟩)
        ((ofFn_get_some v (i + 2) _).mpr ⟨hk, (h₁.trans h₂).symm⟩)

def wordsEquiv (n : ℕ) : {v // isValidVector n v} ≃ Words n :=
  ((listEquiv (2 * n)).subtypeEquiv
    (q := fun l => l.1.count false = n ∧ Starts false l.1 ∧ Good l.1)
    (valid_list n)).trans
    { toFun := fun l => ⟨l.1.1, l.1.2, l.2⟩
      invFun := fun l => ⟨⟨l.1, l.2.1⟩, l.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def Pairs (n : ℕ) :=
  {p : List Bool × List Bool // weight p.1 = n ∧ weight p.2 = n ∧ Shape p}

def toPairs (n : ℕ) (l : Words n) : Pairs n := by
  have he := emit_parse false l.1 l.2.2.2.1 l.2.2.2.2
  have hc := counts_emit false (parse l.1)
  rw [he] at hc
  refine ⟨splitRuns (parse l.1), ?_, ?_, shape_split _⟩
  · exact hc.1.symm.trans l.2.2.1
  · have hs := sum_counts l.1
    have hl := l.2.1
    have h₀ := l.2.2.1
    have h₁ : l.1.count true = weight (splitRuns (parse l.1)).2 := hc.2
    omega

def fromPairs (n : ℕ) (p : Pairs n) : Words n := by
  let ds := joinRuns p.1.1 p.1.2
  have hds : splitRuns ds = p.1 := split_join _ _ p.2.2.2
  have h := counts_emit false ds
  rw [hds, p.2.1, p.2.2.1] at h
  refine ⟨emit false ds, ?_, h.1, starts_emit _ _, good_emit _ _⟩
  have h₁ : (emit false ds).count true = n := h.2
  have h₀ := h.1
  have hs := sum_counts (emit false ds)
  omega

def pairsEquiv (n : ℕ) : Words n ≃ Pairs n where
  toFun := toPairs n
  invFun := fromPairs n
  left_inv l := by
    apply Subtype.ext
    change emit false
      (joinRuns (splitRuns (parse l.1)).1 (splitRuns (parse l.1)).2) = l.1
    rw [split_injective (split_join _ _ (shape_split (parse l.1)))]
    exact emit_parse _ _ l.2.2.2.1 l.2.2.2.2
  right_inv p := by
    apply Subtype.ext
    change splitRuns (parse (emit false (joinRuns p.1.1 p.1.2))) = p.1
    rw [parse_emit]
    exact split_join _ _ p.2.2.2

def Runs (n k : ℕ) := {ds : List Bool // ds.length = k ∧ weight ds = n}

def Fiber (n k : ℕ) :=
  (Runs n k × Runs n k) ⊕ (Runs n (k + 1) × Runs n k)

def pack (n : ℕ) (p : Pairs n) : Σ k : Fin (n + 1), Fiber n k := by
  let k : Fin (n + 1) := ⟨p.1.2.length, by
    have h := p.2.2.1
    simp only [weight] at h
    omega⟩
  exact ⟨k, if h : p.1.1.length = p.1.2.length then
      Sum.inl (⟨p.1.1, h, p.2.1⟩, ⟨p.1.2, rfl, p.2.2.1⟩)
    else
      Sum.inr (⟨p.1.1, p.2.2.2.resolve_left h, p.2.1⟩, ⟨p.1.2, rfl, p.2.2.1⟩)⟩

def unpack (n : ℕ) : (Σ k : Fin (n + 1), Fiber n k) → Pairs n
  | ⟨_, Sum.inl (xs, ys)⟩ =>
      ⟨(xs.1, ys.1), xs.2.2, ys.2.2, Or.inl (xs.2.1.trans ys.2.1.symm)⟩
  | ⟨_, Sum.inr (xs, ys)⟩ =>
      ⟨(xs.1, ys.1), xs.2.2, ys.2.2, Or.inr (xs.2.1.trans (congrArg (· + 1) ys.2.1.symm))⟩

noncomputable def fiberEquiv (n : ℕ) : Pairs n ≃ (Σ k : Fin (n + 1), Fiber n k) where
  toFun := pack n
  invFun := unpack n
  left_inv p := by
    apply Subtype.ext
    by_cases h : p.1.1.length = p.1.2.length <;> simp [pack, unpack, h]
  right_inv s := by
    rcases s with ⟨⟨k, hk⟩, ⟨⟨xs, hx, hw⟩, ⟨ys, hy, hv⟩⟩ | ⟨⟨xs, hx, hw⟩, ⟨ys, hy, hv⟩⟩⟩
    · change ys.length = k at hy
      subst k
      simp [pack, unpack, hx]
    · change ys.length = k at hy
      subst k
      simp [pack, unpack, hx]

def RunVectors (n k : ℕ) :=
  {v : Fin k → Bool // k + (Finset.univ.filter (fun i => v i = true)).card = n}

def runVectorsEquiv (n k : ℕ) : RunVectors n k ≃ Runs n k :=
  ((listEquiv k).subtypeEquiv (q := fun l => weight l.1 = n) (by
    intro v
    change _ ↔ weight (List.ofFn v) = n
    rw [weight, List.length_ofFn, count_ofFn])).trans
    { toFun := fun l => ⟨l.1.1, l.1.2, l.2⟩
      invFun := fun l => ⟨⟨l.1, l.2.1⟩, l.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance runsFinite (n k : ℕ) : Finite (Runs n k) :=
  have : Finite (RunVectors n k) := by
    unfold RunVectors
    infer_instance
  Finite.of_equiv (RunVectors n k) (runVectorsEquiv n k)

def masksEquiv (k : ℕ) : (Fin k → Bool) ≃ Finset (Fin k) where
  toFun := fun v => Finset.univ.filter (fun i => v i = true)
  invFun := fun s i => decide (i ∈ s)
  left_inv v := by
    funext i
    cases h : v i <;> simp [h]
  right_inv s := by
    ext i
    simp

def runMasksEquiv (n k : ℕ) (h : k ≤ n) :
    RunVectors n k ≃ ↥((Finset.univ : Finset (Fin k)).powersetCard (n - k)) :=
  (masksEquiv k).subtypeEquiv (by
    intro v
    change k + (Finset.univ.filter (fun i => v i = true)).card = n ↔
      Finset.univ.filter (fun i => v i = true) ∈ Finset.univ.powersetCard (n - k)
    rw [Finset.mem_powersetCard]
    simp only [Finset.subset_univ, true_and]
    omega)

def coeff (n k : ℕ) : ℕ := if k ≤ n then Nat.choose k (n - k) else 0

theorem card_runs (n k : ℕ) : Nat.card (Runs n k) = coeff n k := by
  by_cases h : k ≤ n
  · rw [coeff, if_pos h, ← Nat.card_congr (runVectorsEquiv n k),
      Nat.card_congr (runMasksEquiv n k h), Nat.card_eq_fintype_card,
      Fintype.card_coe, Finset.card_powersetCard]
    simp
  · rw [coeff, if_neg h]
    apply Nat.card_eq_zero.mpr
    left
    refine ⟨fun l => ?_⟩
    have hl := l.2.1
    have hw := l.2.2
    simp only [weight] at hw
    omega

instance fiberFinite (n k : ℕ) : Finite (Fiber n k) := by
  unfold Fiber
  infer_instance

theorem a_count (n : ℕ) :
    a n = ∑ k ∈ Finset.range (n + 1),
      (coeff n k * coeff n k + coeff n (k + 1) * coeff n k) := by
  unfold a
  rw [Nat.card_congr (wordsEquiv n), Nat.card_congr (pairsEquiv n),
    Nat.card_congr (fiberEquiv n), Nat.card_sigma]
  simp only [Fiber, Nat.card_sum, Nat.card_prod, card_runs]
  exact Fin.sum_univ_eq_sum_range
    (fun k => coeff n k * coeff n k + coeff n (k + 1) * coeff n k) (n + 1)

theorem squares (n : ℕ) (hn : 0 < n) :
    2 * a n = ∑ k ∈ Finset.range (n + 1), (coeff n k + coeff n (k + 1)) ^ 2 := by
  let c := coeff n
  have hzero : c 0 = 0 := by simp [c, coeff, Nat.choose_eq_zero_of_lt hn]
  have hend : c (n + 1) = 0 := by simp [c, coeff]
  have hs : (∑ k ∈ Finset.range (n + 1), c (k + 1) ^ 2) =
      ∑ k ∈ Finset.range (n + 1), c k ^ 2 := by
    calc
      _ = ∑ k ∈ Finset.range ((n + 1) + 1), c k ^ 2 := by
        rw [Finset.sum_range_succ' (fun k => c k ^ 2) (n + 1)]
        simp [hzero]
      _ = _ := by
        rw [Finset.sum_range_succ (fun k => c k ^ 2) (n + 1)]
        simp [hend]
  symm
  calc
    (∑ k ∈ Finset.range (n + 1), (c k + c (k + 1)) ^ 2) =
        ∑ k ∈ Finset.range (n + 1), (c k ^ 2 + 2 * (c (k + 1) * c k) + c (k + 1) ^ 2) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = 2 * a n := by
      rw [a_count]
      change _ = 2 * ∑ k ∈ Finset.range (n + 1), (c k * c k + c (k + 1) * c k)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hs]
      simp only [pow_two]
      ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a003440.main := by
  open OMA_Helpers in
  constructor
  · rw [a_count]
    simp [coeff]
  · intro n hn
    rw [squares n hn]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := by
      have := Finset.mem_range.mp hk
      omega
    have hs : k + 1 ≤ n ↔ k < n := by omega
    simp only [coeff, if_pos hkn, hs]
