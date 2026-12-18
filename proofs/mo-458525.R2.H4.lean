import OMAReductions.R_mo_458525_R2
import Mathlib

-- Step mo-458525.R2.H4: hypothesis H4 of reduction mo-458525.R2
-- Credit: @para1lel

namespace StackedTriangulation

inductive TTree : Type
  | leaf : TTree
  | node : TTree → TTree → TTree → TTree
  deriving DecidableEq

def TTree.size : TTree → ℕ
  | .leaf => 0
  | .node a b c => 1 + a.size + b.size + c.size

def IVert : TTree → Type
  | .leaf => Empty
  | .node t1 t2 t3 => Unit ⊕ (IVert t1 ⊕ (IVert t2 ⊕ IVert t3))

instance instDecidableEqIVert : (t : TTree) → DecidableEq (IVert t)
  | .leaf => inferInstanceAs (DecidableEq Empty)
  | .node t1 t2 t3 =>
    letI := instDecidableEqIVert t1
    letI := instDecidableEqIVert t2
    letI := instDecidableEqIVert t3
    inferInstanceAs (DecidableEq (Unit ⊕ (IVert t1 ⊕ (IVert t2 ⊕ IVert t3))))

instance instFintypeIVert : (t : TTree) → Fintype (IVert t)
  | .leaf => inferInstanceAs (Fintype Empty)
  | .node t1 t2 t3 =>
    letI := instFintypeIVert t1
    letI := instFintypeIVert t2
    letI := instFintypeIVert t3
    inferInstanceAs (Fintype (Unit ⊕ (IVert t1 ⊕ (IVert t2 ⊕ IVert t3))))

lemma card_IVert : (t : TTree) → Fintype.card (IVert t) = t.size
  | .leaf => by
    change Fintype.card Empty = 0
    exact Fintype.card_empty
  | .node t1 t2 t3 => by
    change Fintype.card (Unit ⊕ (IVert t1 ⊕ (IVert t2 ⊕ IVert t3))) =
      1 + t1.size + t2.size + t3.size
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit,
      card_IVert t1, card_IVert t2, card_IVert t3]
    omega

abbrev V (t : TTree) : Type := Fin 3 ⊕ IVert t

lemma card_V (t : TTree) : Fintype.card (V t) = t.size + 3 := by
  rw [Fintype.card_sum, Fintype.card_fin, card_IVert]
  omega

noncomputable def vEquivFin (t : TTree) : V t ≃ Fin (t.size + 3) :=
  Fintype.equivFinOfCardEq (card_V t)

abbrev vRoot {t1 t2 t3 : TTree} : V (.node t1 t2 t3) := Sum.inr (Sum.inl ())
abbrev vIn1 {t1 t2 t3 : TTree} (x : IVert t1) : V (.node t1 t2 t3) := Sum.inr (Sum.inr (Sum.inl x))
abbrev vIn2 {t1 t2 t3 : TTree} (x : IVert t2) : V (.node t1 t2 t3) := Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))
abbrev vIn3 {t1 t2 t3 : TTree} (x : IVert t3) : V (.node t1 t2 t3) := Sum.inr (Sum.inr (Sum.inr (Sum.inr x)))

def emb1 {t1 t2 t3 : TTree} : V t1 → V (.node t1 t2 t3)
  | Sum.inl 0 => Sum.inl 0
  | Sum.inl 1 => Sum.inl 1
  | Sum.inl 2 => vRoot
  | Sum.inr x => vIn1 x

def emb2 {t1 t2 t3 : TTree} : V t2 → V (.node t1 t2 t3)
  | Sum.inl 0 => Sum.inl 1
  | Sum.inl 1 => Sum.inl 2
  | Sum.inl 2 => vRoot
  | Sum.inr x => vIn2 x

def emb3 {t1 t2 t3 : TTree} : V t3 → V (.node t1 t2 t3)
  | Sum.inl 0 => Sum.inl 2
  | Sum.inl 1 => Sum.inl 0
  | Sum.inl 2 => vRoot
  | Sum.inr x => vIn3 x

def SAdj : (t : TTree) → V t → V t → Prop
  | .leaf, Sum.inl i, Sum.inl j => i ≠ j
  | .leaf, Sum.inr x, _ => Empty.elim x
  | .leaf, _, Sum.inr x => Empty.elim x
  | .node t1 t2 t3, u, v =>
    match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inl _, Sum.inr (Sum.inl ()) => True
    | Sum.inr (Sum.inl ()), Sum.inl _ => True
    | Sum.inr (Sum.inl ()), Sum.inr (Sum.inl ()) => False
    | Sum.inr (Sum.inr (Sum.inl x)), Sum.inr (Sum.inr (Sum.inl y)) => SAdj t1 (Sum.inr x) (Sum.inr y)
    | Sum.inr (Sum.inr (Sum.inl x)), Sum.inl 0 => SAdj t1 (Sum.inr x) (Sum.inl 0)
    | Sum.inl 0, Sum.inr (Sum.inr (Sum.inl x)) => SAdj t1 (Sum.inl 0) (Sum.inr x)
    | Sum.inr (Sum.inr (Sum.inl x)), Sum.inl 1 => SAdj t1 (Sum.inr x) (Sum.inl 1)
    | Sum.inl 1, Sum.inr (Sum.inr (Sum.inl x)) => SAdj t1 (Sum.inl 1) (Sum.inr x)
    | Sum.inr (Sum.inr (Sum.inl x)), Sum.inr (Sum.inl ()) => SAdj t1 (Sum.inr x) (Sum.inl 2)
    | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr (Sum.inl x)) => SAdj t1 (Sum.inl 2) (Sum.inr x)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl x))), Sum.inr (Sum.inr (Sum.inr (Sum.inl y))) => SAdj t2 (Sum.inr x) (Sum.inr y)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl x))), Sum.inl 1 => SAdj t2 (Sum.inr x) (Sum.inl 0)
    | Sum.inl 1, Sum.inr (Sum.inr (Sum.inr (Sum.inl x))) => SAdj t2 (Sum.inl 0) (Sum.inr x)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl x))), Sum.inl 2 => SAdj t2 (Sum.inr x) (Sum.inl 1)
    | Sum.inl 2, Sum.inr (Sum.inr (Sum.inr (Sum.inl x))) => SAdj t2 (Sum.inl 1) (Sum.inr x)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl x))), Sum.inr (Sum.inl ()) => SAdj t2 (Sum.inr x) (Sum.inl 2)
    | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr (Sum.inr (Sum.inl x))) => SAdj t2 (Sum.inl 2) (Sum.inr x)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr x))), Sum.inr (Sum.inr (Sum.inr (Sum.inr y))) => SAdj t3 (Sum.inr x) (Sum.inr y)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr x))), Sum.inl 2 => SAdj t3 (Sum.inr x) (Sum.inl 0)
    | Sum.inl 2, Sum.inr (Sum.inr (Sum.inr (Sum.inr x))) => SAdj t3 (Sum.inl 0) (Sum.inr x)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr x))), Sum.inl 0 => SAdj t3 (Sum.inr x) (Sum.inl 1)
    | Sum.inl 0, Sum.inr (Sum.inr (Sum.inr (Sum.inr x))) => SAdj t3 (Sum.inl 1) (Sum.inr x)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr x))), Sum.inr (Sum.inl ()) => SAdj t3 (Sum.inr x) (Sum.inl 2)
    | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr (Sum.inr (Sum.inr x))) => SAdj t3 (Sum.inl 2) (Sum.inr x)
    | _, _ => False

lemma SAdj_symm (t : TTree) {u v : V t} : SAdj t u v → SAdj t v u := by
  induction t with
  | leaf =>
    rcases u with i | x; rcases v with j | y
    · exact Ne.symm
    · exact Empty.elim y
    · exact Empty.elim x
  | node t1 t2 t3 ih1 ih2 ih3 =>
    rcases u with i | (⟨⟩ | x | (x | x)) <;> rcases v with j | (⟨⟩ | y | (y | y))
    all_goals try exact Ne.symm
    all_goals try (fin_cases i <;> simp [SAdj] <;> first | exact ih1 | exact ih2 | exact ih3)
    all_goals try (fin_cases j <;> simp [SAdj] <;> first | exact ih1 | exact ih2 | exact ih3)
    all_goals try (simp [SAdj] <;> first | exact ih1 | exact ih2 | exact ih3)

lemma SAdj_loopless (t : TTree) (u : V t) : ¬ SAdj t u u := by
  induction t with
  | leaf =>
    rcases u with i | x
    · simp [SAdj]
    · exact Empty.elim x
  | node t1 t2 t3 ih1 ih2 ih3 =>
    rcases u with i | (⟨⟩ | x | (x | x))
    · simp [SAdj]
    · simp [SAdj]
    · exact ih1 (Sum.inr x)
    · exact ih2 (Sum.inr x)
    · exact ih3 (Sum.inr x)

def stackedGraph (t : TTree) : SimpleGraph (V t) where
  Adj := SAdj t
  symm := ⟨fun _ _ h => SAdj_symm t h⟩
  loopless := ⟨SAdj_loopless t⟩

noncomputable def stackedGraphFin (t : TTree) : SimpleGraph (Fin (t.size + 3)) :=
  (stackedGraph t).map (vEquivFin t).toEmbedding


def TTree.encode : TTree → List Bool
  | .leaf => [false]
  | .node a b c => true :: (a.encode ++ b.encode ++ c.encode)

def bwt (b : Bool) : ℤ :=
  if b then 2 else -1

def lwt : List Bool → ℤ
  | [] => 0
  | b :: l => bwt b + lwt l

lemma lwt_append (l₁ l₂ : List Bool) : lwt (l₁ ++ l₂) = lwt l₁ + lwt l₂ := by
  induction l₁ with
  | nil => simp [lwt]
  | cons b t ih =>
    simp [lwt, ih, add_assoc]

lemma lwt_eq (l : List Bool) : lwt l = 3 * (l.count true : ℤ) - (l.length : ℤ) := by
  induction l with
  | nil => simp [lwt]
  | cons b t ih =>
    cases b <;> simp [lwt, bwt, ih] <;> omega

lemma encode_length (t : TTree) : t.encode.length = 3 * t.size + 1 := by
  induction t with
  | leaf => simp [TTree.encode, TTree.size]
  | node a b c iha ihb ihc =>
    simp [TTree.encode, TTree.size, iha, ihb, ihc]
    omega

lemma encode_count_true (t : TTree) : t.encode.count true = t.size := by
  induction t with
  | leaf => simp [TTree.encode, TTree.size]
  | node a b c iha ihb ihc =>
    simp [TTree.encode, TTree.size, iha, ihb, ihc]
    omega

lemma encode_lwt (t : TTree) : lwt t.encode = -1 := by
  rw [lwt_eq, encode_count_true, encode_length]
  omega

lemma encode_prefix_nonneg (t : TTree) :
    ∀ n < t.encode.length, 0 ≤ lwt (t.encode.take n) := by
  induction t with
  | leaf =>
    intro n hn
    have hn0 : n = 0 := by
      simp [TTree.encode] at hn
      omega
    subst hn0
    simp [lwt]
  | node a b c iha ihb ihc =>
    intro n hn
    cases n with
    | zero => simp [lwt]
    | succ m =>
      simp only [TTree.encode, List.length_cons, List.length_append] at hn
      change 0 ≤ lwt ((true :: (a.encode ++ b.encode ++ c.encode)).take (m + 1))
      rw [List.take_succ_cons, lwt]
      simp only [bwt, ite_true]
      by_cases h1 : m < a.encode.length
      · rw [List.append_assoc, List.take_append_of_le_length (le_of_lt h1)]
        have ha := iha m h1
        omega
      · by_cases h2 : m < a.encode.length + b.encode.length
        · have h1' : a.encode.length ≤ m := by omega
          rw [List.append_assoc, List.take_append, List.take_of_length_le h1',
            List.take_append_of_le_length (by omega), lwt_append, encode_lwt]
          have hb := ihb (m - a.encode.length) (by omega)
          omega
        · have h1' : a.encode.length + b.encode.length ≤ m := by omega
          have hab : (a.encode ++ b.encode).length ≤ m := by
            simp only [List.length_append]
            exact h1'
          rw [List.take_append, List.take_of_length_le hab, lwt_append, lwt_append,
            encode_lwt, encode_lwt]
          have hc := ihc (m - (a.encode ++ b.encode).length) (by
            simp only [List.length_append]
            omega)
          omega

lemma encode_append_inj_left {a b : TTree} {s₁ s₂ : List Bool}
    (h : a.encode ++ s₁ = b.encode ++ s₂) : a.encode = b.encode ∧ s₁ = s₂ := by
  have hlen : a.encode.length = b.encode.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have htake : a.encode = b.encode.take a.encode.length := by
        have h1 := congrArg (List.take a.encode.length) h
        rw [List.take_left, List.take_append_of_le_length (le_of_lt hlt)] at h1
        exact h1
      have hnn := encode_prefix_nonneg b a.encode.length hlt
      rw [← htake, encode_lwt] at hnn
      omega
    · have htake : b.encode = a.encode.take b.encode.length := by
        have h1 := congrArg (List.take b.encode.length) h.symm
        rw [List.take_left, List.take_append_of_le_length (le_of_lt hgt)] at h1
        exact h1
      have hnn := encode_prefix_nonneg a b.encode.length hgt
      rw [← htake, encode_lwt] at hnn
      omega
  exact List.append_inj h hlen

lemma encode_injective : Function.Injective TTree.encode := by
  intro a
  induction a with
  | leaf =>
    intro b hb
    cases b with
    | leaf => rfl
    | node b1 b2 b3 => simp [TTree.encode] at hb
  | node a1 a2 a3 ih1 ih2 ih3 =>
    intro b hb
    cases b with
    | leaf => simp [TTree.encode] at hb
    | node b1 b2 b3 =>
      simp only [TTree.encode, List.cons.injEq, true_and] at hb
      rw [List.append_assoc, List.append_assoc] at hb
      obtain ⟨h1, hr⟩ := encode_append_inj_left hb
      obtain ⟨h2, h3⟩ := encode_append_inj_left hr
      rw [ih1 h1, ih2 h2, ih3 h3]

def encodeFin (k : ℕ) (t : {t : TTree // t.size = k}) : Fin (3 * k + 1) → Bool :=
  fun i => t.1.encode[i.val]'(by rw [encode_length, t.2]; exact i.isLt)

lemma encodeFin_injective (k : ℕ) : Function.Injective (encodeFin k) := by
  intro t₁ t₂ h
  apply Subtype.ext
  apply encode_injective
  apply List.ext_getElem
  · rw [encode_length, encode_length, t₁.2, t₂.2]
  · intro i hi₁ hi₂
    have hi : i < 3 * k + 1 := by
      rw [encode_length, t₁.2] at hi₁
      exact hi₁
    have hfun := congrFun h ⟨i, hi⟩
    exact hfun

noncomputable instance instFintypeTTreeSize (k : ℕ) : Fintype {t : TTree // t.size = k} :=
  Fintype.ofInjective (encodeFin k) (encodeFin_injective k)

def IsValidWord (l : List Bool) : Prop :=
  lwt l = -1 ∧ ∀ n < l.length, 0 ≤ lwt (l.take n)

lemma take_succ_eq_append (l : List Bool) {m : ℕ} (hm : m < l.length) :
    l.take (m + 1) = l.take m ++ [l[m]] := by
  induction l generalizing m with
  | nil => simp at hm
  | cons b t ih =>
    cases m with
    | zero => simp
    | succ m' =>
      simp only [List.length_cons] at hm
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      rw [ih (by omega)]

lemma exists_first_neg_one (u : List Bool) (hu : lwt u ≤ -1) :
    ∃ m ≤ u.length, lwt (u.take m) = -1 ∧ ∀ j < m, 0 ≤ lwt (u.take j) := by
  classical
  have hex : ∃ m, m ≤ u.length ∧ lwt (u.take m) ≤ -1 :=
    ⟨u.length, le_refl _, by rw [List.take_length]; exact hu⟩
  let m := Nat.find hex
  have hm : m ≤ u.length ∧ lwt (u.take m) ≤ -1 := Nat.find_spec hex
  have hmin : ∀ j < m, 0 ≤ lwt (u.take j) := by
    intro j hj
    have hnot := Nat.find_min hex hj
    have hjle : j ≤ u.length := le_trans (le_of_lt hj) hm.1
    omega
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hle := hm.2
    rw [hm0] at hle
    simp [lwt] at hle
  have hm_eq : lwt (u.take m) = -1 := by
    have hm1 : m - 1 < u.length := by omega
    have hprev : 0 ≤ lwt (u.take (m - 1)) := hmin (m - 1) (by omega)
    have hstep : u.take m = u.take (m - 1) ++ [u[m - 1]] := by
      have hm_eq' : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq']
      exact take_succ_eq_append u hm1
    have hwt_step : lwt (u.take m) = lwt (u.take (m - 1)) + bwt (u[m - 1]) := by
      rw [hstep, lwt_append, lwt, lwt, add_zero]
    have hbwt : -1 ≤ bwt (u[m - 1]) := by
      cases u[m - 1] <;> simp [bwt]
    omega
  exact ⟨m, hm.1, hm_eq, hmin⟩

lemma exists_tree_of_isValidWord_aux :
    ∀ n l, l.length = n → IsValidWord l → ∃ t : TTree, t.encode = l := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l hlen hval
    rcases hval with ⟨hlwt, hpref⟩
    cases l with
    | nil =>
      simp [lwt] at hlwt
    | cons b r =>
      cases b with
      | false =>
        cases r with
        | nil =>
          exact ⟨TTree.leaf, rfl⟩
        | cons b' r' =>
          have h1 := hpref 1 (by simp)
          simp [lwt, bwt] at h1
      | true =>
        have hr_lwt : lwt r = -3 := by
          simp [lwt, bwt] at hlwt
          omega
        have hr_pref : ∀ j < r.length, -2 ≤ lwt (r.take j) := by
          intro j hj
          have h1 := hpref (j + 1) (by simp; omega)
          rw [List.take_succ_cons, lwt] at h1
          simp only [bwt, ite_true] at h1
          omega
        obtain ⟨m₁, hm₁_le, hm₁_wt, hm₁_pref⟩ := exists_first_neg_one r (by omega)
        set u₁ := r.take m₁
        set r₁ := r.drop m₁
        have hr_split : r = u₁ ++ r₁ := (List.take_append_drop m₁ r).symm
        have hu₁_len : u₁.length = m₁ := List.length_take_of_le hm₁_le
        have hu₁_val : IsValidWord u₁ := by
          refine ⟨hm₁_wt, ?_⟩
          intro j hj
          rw [hu₁_len] at hj
          have htake : u₁.take j = r.take j := by
            simp only [u₁, List.take_take, Nat.min_eq_left (le_of_lt hj)]
          rw [htake]
          exact hm₁_pref j hj
        have hr₁_lwt : lwt r₁ = -2 := by
          have hsum : lwt r = lwt u₁ + lwt r₁ := by
            conv_lhs => rw [hr_split]
            exact lwt_append u₁ r₁
          omega
        obtain ⟨m₂, hm₂_le, hm₂_wt, hm₂_pref⟩ := exists_first_neg_one r₁ (by omega)
        set u₂ := r₁.take m₂
        set u₃ := r₁.drop m₂
        have hr₁_split : r₁ = u₂ ++ u₃ := (List.take_append_drop m₂ r₁).symm
        have hu₂_len : u₂.length = m₂ := List.length_take_of_le hm₂_le
        have hu₂_val : IsValidWord u₂ := by
          refine ⟨hm₂_wt, ?_⟩
          intro j hj
          rw [hu₂_len] at hj
          have htake : u₂.take j = r₁.take j := by
            simp only [u₂, List.take_take, Nat.min_eq_left (le_of_lt hj)]
          rw [htake]
          exact hm₂_pref j hj
        have hu₃_lwt : lwt u₃ = -1 := by
          have hsum : lwt r₁ = lwt u₂ + lwt u₃ := by
            conv_lhs => rw [hr₁_split]
            exact lwt_append u₂ u₃
          omega
        have hu₃_val : IsValidWord u₃ := by
          refine ⟨hu₃_lwt, ?_⟩
          intro j hj
          have hr_eq : r = u₁ ++ u₂ ++ u₃ := by
            rw [hr_split, hr₁_split, List.append_assoc]
          have hlen_r : r.length = m₁ + m₂ + u₃.length := by
            rw [hr_eq, List.length_append, List.length_append, hu₁_len, hu₂_len]
          have htake : r.take (m₁ + m₂ + j) = u₁ ++ u₂ ++ u₃.take j := by
            rw [hr_eq, List.take_append, List.take_of_length_le (by rw [List.length_append, hu₁_len, hu₂_len]; omega)]
            congr 1
            rw [List.length_append, hu₁_len, hu₂_len]
            have : m₁ + m₂ + j - (m₁ + m₂) = j := by omega
            rw [this]
          have hge := hr_pref (m₁ + m₂ + j) (by omega)
          rw [htake, lwt_append, lwt_append, hm₁_wt, hm₂_wt] at hge
          omega
        have hr_lt : r.length < n := by
          simp only [List.length_cons] at hlen
          omega
        have hu₁_lt : u₁.length < n := by
          have : u₁.length ≤ r.length := by simp [u₁]
          omega
        have hu₂_lt : u₂.length < n := by
          have h1 : u₂.length ≤ r₁.length := by simp [u₂]
          have h2 : r₁.length ≤ r.length := by simp [r₁]
          omega
        have hu₃_lt : u₃.length < n := by
          have h1 : u₃.length ≤ r₁.length := by simp [u₃]
          have h2 : r₁.length ≤ r.length := by simp [r₁]
          omega
        obtain ⟨t₁, ht₁⟩ := ih u₁.length hu₁_lt u₁ rfl hu₁_val
        obtain ⟨t₂, ht₂⟩ := ih u₂.length hu₂_lt u₂ rfl hu₂_val
        obtain ⟨t₃, ht₃⟩ := ih u₃.length hu₃_lt u₃ rfl hu₃_val
        refine ⟨TTree.node t₁ t₂ t₃, ?_⟩
        simp only [TTree.encode, ht₁, ht₂, ht₃]
        rw [hr_split, hr₁_split, List.append_assoc]

lemma exists_tree_of_isValidWord (l : List Bool) (h : IsValidWord l) :
    ∃ t : TTree, t.encode = l :=
  exists_tree_of_isValidWord_aux l.length l rfl h

lemma exists_first_min (P : ℕ → ℤ) :
    ∀ n, 0 < n → ∃ m < n, (∀ j < n, P m ≤ P j) ∧ (∀ j < m, P m < P j) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    cases n with
    | zero =>
      refine ⟨0, by omega, ?_, ?_⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        rw [hj0]
      · intro j hj
        omega
    | succ n' =>
      obtain ⟨m, hm_lt, hm_le, hm_strict⟩ := ih (by omega)
      by_cases hcmp : P (n' + 1) < P m
      · refine ⟨n' + 1, by omega, ?_, ?_⟩
        · intro j hj
          by_cases hjn : j < n' + 1
          · exact le_of_lt (lt_of_lt_of_le hcmp (hm_le j hjn))
          · have hjeq : j = n' + 1 := by omega
            subst hjeq
            exact le_refl _
        · intro j hj
          exact lt_of_lt_of_le hcmp (hm_le j hj)
      · refine ⟨m, by omega, ?_, hm_strict⟩
        intro j hj
        by_cases hjn : j < n' + 1
        · exact hm_le j hjn
        · have hjeq : j = n' + 1 := by omega
          subst hjeq
          omega

lemma exists_valid_rotation (l : List Bool) (hlwt : lwt l = -1) :
    ∃ m < l.length, IsValidWord (l.drop m ++ l.take m) := by
  have hlen_pos : 0 < l.length := by
    cases l with
    | nil => simp [lwt] at hlwt
    | cons _ _ => simp
  obtain ⟨m, hm_lt, hm_le, hm_strict⟩ := exists_first_min (fun j => lwt (l.take j)) l.length hlen_pos
  refine ⟨m, hm_lt, ?_, ?_⟩
  · have hsum : lwt (l.take m) + lwt (l.drop m) = -1 := by
      rw [← lwt_append, List.take_append_drop, hlwt]
    rw [lwt_append]
    omega
  · intro d hd
    have hrot_len : (l.drop m ++ l.take m).length = l.length := by
      rw [List.length_append, List.length_drop, List.length_take]
      omega
    rw [hrot_len] at hd
    have hdrop_len : (l.drop m).length = l.length - m := List.length_drop
    by_cases hle : d ≤ l.length - m
    · have htake_rot : (l.drop m ++ l.take m).take d = (l.drop m).take d := by
        rw [List.take_append_of_le_length (by omega)]
      have htake_sum : l.take (m + d) = l.take m ++ (l.drop m).take d := by
        conv_lhs => rw [← List.take_append_drop m l]
        rw [List.take_append, List.take_of_length_le (by rw [List.length_take]; omega)]
        congr 1
        rw [List.length_take_of_le (le_of_lt hm_lt)]
        have : m + d - m = d := by omega
        rw [this]
      have hwt_eq : lwt ((l.drop m ++ l.take m).take d) = lwt (l.take (m + d)) - lwt (l.take m) := by
        rw [htake_rot]
        have h1 : lwt (l.take (m + d)) = lwt (l.take m) + lwt ((l.drop m).take d) := by
          rw [htake_sum, lwt_append]
        omega
      rw [hwt_eq]
      by_cases hlt : m + d < l.length
      · have := hm_le (m + d) hlt
        omega
      · have heq : m + d = l.length := by omega
        have hm_pos : 0 < m := by omega
        have h0 := hm_strict 0 hm_pos
        simp only [List.take_zero, lwt] at h0
        rw [heq, List.take_length, hlwt]
        omega
    · have he_lt : m + d - l.length < m := by omega
      have htake_rot : (l.drop m ++ l.take m).take d = l.drop m ++ l.take (m + d - l.length) := by
        rw [List.take_append, List.take_of_length_le (by omega), hdrop_len, List.take_take]
        have hmin : min (d - (l.length - m)) m = m + d - l.length := by omega
        rw [hmin]
      have hdrop_wt : lwt (l.drop m) = -1 - lwt (l.take m) := by
        have hsum : lwt (l.take m) + lwt (l.drop m) = -1 := by
          rw [← lwt_append, List.take_append_drop, hlwt]
        omega
      rw [htake_rot, lwt_append, hdrop_wt]
      have hstr := hm_strict (m + d - l.length) he_lt
      omega

lemma count_true_ofFn {n : ℕ} (v : Fin n → Bool) :
    (List.ofFn v).count true = (Finset.univ.filter (fun i => v i = true)).card := by
  rw [Finset.card_filter]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih (fun i => v i.succ)]
    cases v 0 <;> simp [add_comm]

lemma fin_sub_val {n : ℕ} (i j : Fin (n + 1)) :
    (i - j).val = if j.val ≤ i.val then i.val - j.val else n + 1 + i.val - j.val := by
  rw [Fin.val_sub]
  split_ifs with h
  · have : n + 1 - j.val + i.val = (n + 1) + (i.val - j.val) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

lemma rot_getElem_sub {n : ℕ} (l : List Bool) (hl : l.length = n + 1)
    (i j : Fin (n + 1)) :
    (l.drop j.val ++ l.take j.val)[(i - j).val]'(by
      rw [List.length_append, List.length_drop, List.length_take, hl]
      have := i.isLt; have := j.isLt; have := (i - j).isLt; omega) =
      l[i.val]'(by rw [hl]; exact i.isLt) := by
  have hj : j.val < n + 1 := j.isLt
  have hi : i.val < n + 1 := i.isLt
  have hsub := fin_sub_val i j
  by_cases hle : j.val ≤ i.val
  · have hval : (i - j).val = i.val - j.val := by rw [hsub, if_pos hle]
    have hlt_drop : (i - j).val < (l.drop j.val).length := by
      rw [List.length_drop, hl, hval]; omega
    rw [List.getElem_append_left hlt_drop, List.getElem_drop]
    congr 1
    omega
  · have hval : (i - j).val = n + 1 + i.val - j.val := by rw [hsub, if_neg hle]
    have hge_drop : (l.drop j.val).length ≤ (i - j).val := by
      rw [List.length_drop, hl, hval]; omega
    rw [List.getElem_append_right hge_drop, List.getElem_take]
    congr 1
    rw [List.length_drop, hl, hval]
    omega

def shiftedSet (k : ℕ) (p : {t : TTree // t.size = k} × Fin (3 * k + 1)) :
    Finset (Fin (3 * k + 1)) :=
  Finset.univ.filter (fun i : Fin (3 * k + 1) => encodeFin k p.1 (i - p.2) = true)

lemma shiftedSet_card (k : ℕ) (p : {t : TTree // t.size = k} × Fin (3 * k + 1)) :
    (shiftedSet k p).card = k := by
  have hbij : (shiftedSet k p).card =
      (Finset.univ.filter (fun i : Fin (3 * k + 1) => encodeFin k p.1 i = true)).card := by
    simp only [shiftedSet, Finset.card_filter]
    exact Fintype.sum_equiv (Equiv.subRight p.2) _ _ (fun _ => rfl)
  rw [hbij, ← count_true_ofFn]
  have hof : List.ofFn (encodeFin k p.1) = p.1.1.encode := by
    apply List.ext_getElem
    · rw [List.length_ofFn, encode_length, p.1.2]
    · intro i hi₁ hi₂
      rw [List.getElem_ofFn]
      rfl
  rw [hof, encode_count_true, p.1.2]

def shiftedPowerset (k : ℕ) (p : {t : TTree // t.size = k} × Fin (3 * k + 1)) :
    {s : Finset (Fin (3 * k + 1)) // s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin (3 * k + 1)))} :=
  ⟨shiftedSet k p, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, shiftedSet_card k p⟩⟩

lemma shiftedPowerset_surjective (k : ℕ) : Function.Surjective (shiftedPowerset k) := by
  intro ⟨s, hs⟩
  have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
  let v : Fin (3 * k + 1) → Bool := fun i => decide (i ∈ s)
  let l : List Bool := List.ofFn v
  have hl_len : l.length = 3 * k + 1 := List.length_ofFn
  have hl_count : l.count true = k := by
    rw [count_true_ofFn]
    have hfilt : Finset.univ.filter (fun i : Fin (3 * k + 1) => v i = true) = s := by
      ext i
      simp [v]
    rw [hfilt, hcard]
  have hl_wt : lwt l = -1 := by
    rw [lwt_eq, hl_count, hl_len]
    omega
  obtain ⟨m, hm_lt, hval⟩ := exists_valid_rotation l hl_wt
  obtain ⟨t, ht_enc⟩ := exists_tree_of_isValidWord (l.drop m ++ l.take m) hval
  have ht_size : t.size = k := by
    have h1 := encode_length t
    rw [ht_enc, List.length_append, List.length_drop, List.length_take, hl_len] at h1
    omega
  have hm_lt' : m < 3 * k + 1 := by omega
  let j : Fin (3 * k + 1) := ⟨m, hm_lt'⟩
  refine ⟨(⟨t, ht_size⟩, j), ?_⟩
  apply Subtype.ext
  ext i
  change i ∈ shiftedSet k (⟨t, ht_size⟩, j) ↔ i ∈ s
  rw [shiftedSet, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  change t.encode[(i - j).val]'(by rw [encode_length, ht_size]; exact (i - j).isLt) = true ↔ i ∈ s
  have hget : t.encode[(i - j).val]'(by rw [encode_length, ht_size]; exact (i - j).isLt) =
      (l.drop j.val ++ l.take j.val)[(i - j).val]'(by
        rw [List.length_append, List.length_drop, List.length_take, hl_len]
        have := j.isLt; have := (i - j).isLt; omega) := by
    simp [ht_enc, j]
  rw [hget, rot_getElem_sub l hl_len i j]
  simp only [l, List.getElem_ofFn, Fin.eta, v, decide_eq_true_eq]

lemma succ_mul_choose_eq (n m : ℕ) :
    (n + 1) * n.choose m = (n + 1).choose (m + 1) * (m + 1) := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.choose_zero_succ, mul_zero]
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m =>
      have h1 := ih m
      have h2 := ih (m + 1)
      have h3 : (n + 1).choose (m + 1) = n.choose m + n.choose (m + 1) :=
        Nat.choose_succ_succ n m
      have h4 : (n + 1 + 1).choose (m + 1 + 1) =
          (n + 1).choose (m + 1) + (n + 1).choose (m + 1 + 1) :=
        Nat.choose_succ_succ (n + 1) (m + 1)
      calc (n + 1 + 1) * (n + 1).choose (m + 1)
          = (n + 1) * (n + 1).choose (m + 1) + (n + 1).choose (m + 1) := by ring
        _ = (n + 1) * (n.choose m + n.choose (m + 1)) + (n + 1).choose (m + 1) := by rw [h3]
        _ = (n + 1) * n.choose m + (n + 1) * n.choose (m + 1) + (n + 1).choose (m + 1) := by ring
        _ = (n + 1).choose (m + 1) * (m + 1) + (n + 1).choose (m + 1 + 1) * (m + 1 + 1) +
              (n + 1).choose (m + 1) := by rw [h1, h2]
        _ = ((n + 1).choose (m + 1) + (n + 1).choose (m + 1 + 1)) * (m + 1 + 1) := by ring
        _ = (n + 1 + 1).choose (m + 1 + 1) * (m + 1 + 1) := by rw [← h4]

theorem ttree_card_ge (k : ℕ) :
    (3 * k).choose k / (2 * k + 1) ≤ Fintype.card {t : TTree // t.size = k} := by
  have hsurj := Fintype.card_le_of_surjective (shiftedPowerset k) (shiftedPowerset_surjective k)
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_fin] at hsurj
  have hsymm1 : (3 * k).choose k = (3 * k).choose (2 * k) := by
    rw [← Nat.choose_symm (by omega : k ≤ 3 * k)]
    congr 1
    omega
  have hsymm2 : (3 * k + 1).choose k = (3 * k + 1).choose (2 * k + 1) := by
    rw [← Nat.choose_symm (by omega : k ≤ 3 * k + 1)]
    congr 1
    omega
  have hbinom : (3 * k + 1) * (3 * k).choose k = (2 * k + 1) * (3 * k + 1).choose k := by
    rw [hsymm1, hsymm2, succ_mul_choose_eq (3 * k) (2 * k), mul_comm]
  have hmul : (3 * k + 1) * (3 * k).choose k ≤
      (3 * k + 1) * ((2 * k + 1) * Fintype.card {t : TTree // t.size = k}) := by
    calc (3 * k + 1) * (3 * k).choose k
        = (2 * k + 1) * (3 * k + 1).choose k := hbinom
      _ ≤ (2 * k + 1) * (Fintype.card {t : TTree // t.size = k} * (3 * k + 1)) :=
          Nat.mul_le_mul_left _ hsurj
      _ = (3 * k + 1) * ((2 * k + 1) * Fintype.card {t : TTree // t.size = k}) := by ring
  have hle : (3 * k).choose k ≤ (2 * k + 1) * Fintype.card {t : TTree // t.size = k} :=
    Nat.le_of_mul_le_mul_left hmul (by omega)
  exact Nat.div_le_of_le_mul hle


private noncomputable def baryT1 : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun c := ![c 0 + c 2 / 3, c 1 + c 2 / 3, c 2 / 3]
  map_add' c d := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r c := by
    ext i
    fin_cases i <;> simp <;> ring

private noncomputable def baryT2 : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun c := ![c 2 / 3, c 0 + c 2 / 3, c 1 + c 2 / 3]
  map_add' c d := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r c := by
    ext i
    fin_cases i <;> simp <;> ring

private noncomputable def baryT3 : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun c := ![c 1 + c 2 / 3, c 2 / 3, c 0 + c 2 / 3]
  map_add' c d := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r c := by
    ext i
    fin_cases i <;> simp <;> ring

private lemma baryT1_0 (c : Fin 3 → ℝ) : baryT1 c 0 = c 0 + c 2 / 3 := rfl
private lemma baryT1_1 (c : Fin 3 → ℝ) : baryT1 c 1 = c 1 + c 2 / 3 := rfl
private lemma baryT1_2 (c : Fin 3 → ℝ) : baryT1 c 2 = c 2 / 3 := rfl

private lemma baryT2_0 (c : Fin 3 → ℝ) : baryT2 c 0 = c 2 / 3 := rfl
private lemma baryT2_1 (c : Fin 3 → ℝ) : baryT2 c 1 = c 0 + c 2 / 3 := rfl
private lemma baryT2_2 (c : Fin 3 → ℝ) : baryT2 c 2 = c 1 + c 2 / 3 := rfl

private lemma baryT3_0 (c : Fin 3 → ℝ) : baryT3 c 0 = c 1 + c 2 / 3 := rfl
private lemma baryT3_1 (c : Fin 3 → ℝ) : baryT3 c 1 = c 2 / 3 := rfl
private lemma baryT3_2 (c : Fin 3 → ℝ) : baryT3 c 2 = c 0 + c 2 / 3 := rfl

private lemma baryT1_injective : Function.Injective baryT1 := by
  intro c d h
  have h0 : baryT1 c 0 = baryT1 d 0 := congrArg (fun f => f 0) h
  have h1 : baryT1 c 1 = baryT1 d 1 := congrArg (fun f => f 1) h
  have h2 : baryT1 c 2 = baryT1 d 2 := congrArg (fun f => f 2) h
  simp only [baryT1_0, baryT1_1, baryT1_2] at h0 h1 h2
  ext i
  fin_cases i
  · change c 0 = d 0; linarith
  · change c 1 = d 1; linarith
  · change c 2 = d 2; linarith

private lemma baryT2_injective : Function.Injective baryT2 := by
  intro c d h
  have h0 : baryT2 c 0 = baryT2 d 0 := congrArg (fun f => f 0) h
  have h1 : baryT2 c 1 = baryT2 d 1 := congrArg (fun f => f 1) h
  have h2 : baryT2 c 2 = baryT2 d 2 := congrArg (fun f => f 2) h
  simp only [baryT2_0, baryT2_1, baryT2_2] at h0 h1 h2
  ext i
  fin_cases i
  · change c 0 = d 0; linarith
  · change c 1 = d 1; linarith
  · change c 2 = d 2; linarith

private lemma baryT3_injective : Function.Injective baryT3 := by
  intro c d h
  have h0 : baryT3 c 0 = baryT3 d 0 := congrArg (fun f => f 0) h
  have h1 : baryT3 c 1 = baryT3 d 1 := congrArg (fun f => f 1) h
  have h2 : baryT3 c 2 = baryT3 d 2 := congrArg (fun f => f 2) h
  simp only [baryT3_0, baryT3_1, baryT3_2] at h0 h1 h2
  ext i
  fin_cases i
  · change c 0 = d 0; linarith
  · change c 1 = d 1; linarith
  · change c 2 = d 2; linarith

private noncomputable def baryDraw : (t : TTree) → V t → (Fin 3 → ℝ)
  | _, Sum.inl 0 => ![1, 0, 0]
  | _, Sum.inl 1 => ![0, 1, 0]
  | _, Sum.inl 2 => ![0, 0, 1]
  | .leaf, Sum.inr x => Empty.elim x
  | .node _ _ _, Sum.inr (Sum.inl ()) => ![1 / 3, 1 / 3, 1 / 3]
  | .node t1 _ _, Sum.inr (Sum.inr (Sum.inl x)) => baryT1 (baryDraw t1 (Sum.inr x))
  | .node _ t2 _, Sum.inr (Sum.inr (Sum.inr (Sum.inl x))) => baryT2 (baryDraw t2 (Sum.inr x))
  | .node _ _ t3, Sum.inr (Sum.inr (Sum.inr (Sum.inr x))) => baryT3 (baryDraw t3 (Sum.inr x))

private lemma baryDraw_emb1 {t1 t2 t3 : TTree} (u : V t1) :
    baryDraw (.node t1 t2 t3) (emb1 u) = baryT1 (baryDraw t1 u) := by
  rcases u with i | x
  · fin_cases i <;> ext j <;> fin_cases j <;> simp [emb1, baryDraw, baryT1]
  · rfl

private lemma baryDraw_emb2 {t1 t2 t3 : TTree} (u : V t2) :
    baryDraw (.node t1 t2 t3) (emb2 u) = baryT2 (baryDraw t2 u) := by
  rcases u with i | x
  · fin_cases i <;> ext j <;> fin_cases j <;> simp [emb2, baryDraw, baryT2]
  · rfl

private lemma baryDraw_emb3 {t1 t2 t3 : TTree} (u : V t3) :
    baryDraw (.node t1 t2 t3) (emb3 u) = baryT3 (baryDraw t3 u) := by
  rcases u with i | x
  · fin_cases i <;> ext j <;> fin_cases j <;> simp [emb3, baryDraw, baryT3]
  · rfl

private lemma baryDraw_sum (t : TTree) (v : V t) :
    baryDraw t v 0 + baryDraw t v 1 + baryDraw t v 2 = 1 := by
  induction t with
  | leaf =>
    rcases v with i | x
    · fin_cases i <;> simp [baryDraw]
    · exact Empty.elim x
  | node t1 t2 t3 ih1 ih2 ih3 =>
    rcases v with i | (⟨⟩ | x | (x | x))
    · fin_cases i <;> simp [baryDraw]
    · simp [baryDraw]
      norm_num
    · have h := ih1 (Sum.inr x)
      simp only [baryDraw, baryT1_0, baryT1_1, baryT1_2]
      linarith
    · have h := ih2 (Sum.inr x)
      simp only [baryDraw, baryT2_0, baryT2_1, baryT2_2]
      linarith
    · have h := ih3 (Sum.inr x)
      simp only [baryDraw, baryT3_0, baryT3_1, baryT3_2]
      linarith

private lemma baryDraw_nonneg (t : TTree) : ∀ (v : V t) (k : Fin 3),
    0 ≤ baryDraw t v k := by
  induction t with
  | leaf =>
    intro v k
    rcases v with i | x
    · fin_cases i <;> fin_cases k <;> simp [baryDraw]
    · exact Empty.elim x
  | node t1 t2 t3 ih1 ih2 ih3 =>
    intro v k
    rcases v with i | (⟨⟩ | x | (x | x))
    · fin_cases i <;> fin_cases k <;> simp [baryDraw]
    · fin_cases k <;> simp [baryDraw]
    · have h0 := ih1 (Sum.inr x) 0
      have h1 := ih1 (Sum.inr x) 1
      have h2 := ih1 (Sum.inr x) 2
      fin_cases k <;> simp [baryDraw, baryT1] <;> linarith
    · have h0 := ih2 (Sum.inr x) 0
      have h1 := ih2 (Sum.inr x) 1
      have h2 := ih2 (Sum.inr x) 2
      fin_cases k <;> simp [baryDraw, baryT2] <;> linarith
    · have h0 := ih3 (Sum.inr x) 0
      have h1 := ih3 (Sum.inr x) 1
      have h2 := ih3 (Sum.inr x) 2
      fin_cases k <;> simp [baryDraw, baryT3] <;> linarith

private lemma baryDraw_pos_of_inr (t : TTree) : ∀ (x : IVert t) (k : Fin 3),
    0 < baryDraw t (Sum.inr x) k := by
  induction t with
  | leaf =>
    intro x
    exact Empty.elim x
  | node t1 t2 t3 ih1 ih2 ih3 =>
    intro x k
    rcases x with ⟨⟩ | x | (x | x)
    · fin_cases k <;> simp [baryDraw]
    · have h0 := ih1 x 0
      have h1 := ih1 x 1
      have h2 := ih1 x 2
      fin_cases k <;> simp [baryDraw, baryT1] <;> linarith
    · have h0 := ih2 x 0
      have h1 := ih2 x 1
      have h2 := ih2 x 2
      fin_cases k <;> simp [baryDraw, baryT2] <;> linarith
    · have h0 := ih3 x 0
      have h1 := ih3 x 1
      have h2 := ih3 x 2
      fin_cases k <;> simp [baryDraw, baryT3] <;> linarith

private lemma mem_openSegment_map_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F) (hf : Function.Injective f)
    {x y z : E} :
    f z ∈ openSegment ℝ (f x) (f y) ↔ z ∈ openSegment ℝ x y := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, h⟩
    refine ⟨a, b, ha, hb, hab, hf ?_⟩
    simpa [map_add, map_smul] using h
  · rintro ⟨a, b, ha, hb, hab, h⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    rw [← map_smul, ← map_smul, ← map_add, h]

private lemma openSegment_map_disjoint {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F) (hf : Function.Injective f)
    {x y u v : E} (h : Disjoint (openSegment ℝ x y) (openSegment ℝ u v)) :
    Disjoint (openSegment ℝ (f x) (f y)) (openSegment ℝ (f u) (f v)) := by
  rw [Set.disjoint_left] at h ⊢
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩ ⟨c, d, hc, hd, hcd, hEq⟩
  have h1 : f (a • x + b • y) = f (c • u + d • v) := by
    simpa [map_add, map_smul] using hEq.symm
  have h2 : a • x + b • y = c • u + d • v := hf h1
  exact h ⟨a, b, ha, hb, hab, rfl⟩ ⟨c, d, hc, hd, hcd, h2.symm⟩

private inductive BaryRegion : Type
  | O0 | O1 | O2 | R
  | E01 | E12 | E20
  | S0 | S1 | S2
  | R1 | R2 | R3
  deriving DecidableEq

private def InRegion : BaryRegion → (Fin 3 → ℝ) → Prop
  | .O0, c => 0 < c 0 ∧ c 1 = 0 ∧ c 2 = 0
  | .O1, c => c 0 = 0 ∧ 0 < c 1 ∧ c 2 = 0
  | .O2, c => c 0 = 0 ∧ c 1 = 0 ∧ 0 < c 2
  | .R, c => 0 < c 0 ∧ c 0 = c 1 ∧ c 1 = c 2
  | .E01, c => 0 < c 0 ∧ 0 < c 1 ∧ c 2 = 0
  | .E12, c => c 0 = 0 ∧ 0 < c 1 ∧ 0 < c 2
  | .E20, c => 0 < c 0 ∧ c 1 = 0 ∧ 0 < c 2
  | .S0, c => 0 < c 2 ∧ c 1 = c 2 ∧ c 2 < c 0
  | .S1, c => 0 < c 0 ∧ c 2 = c 0 ∧ c 0 < c 1
  | .S2, c => 0 < c 1 ∧ c 0 = c 1 ∧ c 1 < c 2
  | .R1, c => 0 < c 2 ∧ c 2 < c 0 ∧ c 2 < c 1
  | .R2, c => 0 < c 0 ∧ c 0 < c 1 ∧ c 0 < c 2
  | .R3, c => 0 < c 1 ∧ c 1 < c 2 ∧ c 1 < c 0

private noncomputable def classifyRegion (c : Fin 3 → ℝ) : BaryRegion :=
  if c 2 = 0 then
    if c 1 = 0 then .O0
    else if c 0 = 0 then .O1
    else .E01
  else if c 0 = 0 then
    if c 1 = 0 then .O2
    else .E12
  else if c 1 = 0 then .E20
  else if c 2 < c 0 ∧ c 2 < c 1 then .R1
  else if c 0 < c 1 ∧ c 0 < c 2 then .R2
  else if c 1 < c 2 ∧ c 1 < c 0 then .R3
  else if c 1 = c 2 ∧ c 2 < c 0 then .S0
  else if c 2 = c 0 ∧ c 0 < c 1 then .S1
  else if c 0 = c 1 ∧ c 1 < c 2 then .S2
  else .R

private lemma classifyRegion_of_InRegion {r : BaryRegion} {c : Fin 3 → ℝ}
    (h : InRegion r c) : classifyRegion c = r := by
  cases r <;> simp only [InRegion] at h <;> unfold classifyRegion
  · rw [if_pos h.2.2, if_pos h.2.1]
  · rw [if_pos h.2.2, if_neg (by linarith), if_pos h.1]
  · rw [if_neg (by linarith), if_pos h.1, if_pos h.2.1]
  · rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
      if_neg (by rintro ⟨h1, _⟩; linarith), if_neg (by rintro ⟨h1, _⟩; linarith),
      if_neg (by rintro ⟨h1, _⟩; linarith), if_neg (by rintro ⟨_, h2⟩; linarith),
      if_neg (by rintro ⟨_, h2⟩; linarith), if_neg (by rintro ⟨_, h2⟩; linarith)]
  · rw [if_pos h.2.2, if_neg (by linarith), if_neg (by linarith)]
  · rw [if_neg (by linarith), if_pos h.1, if_neg (by linarith)]
  · rw [if_neg (by linarith), if_neg (by linarith), if_pos h.2.1]
  · rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
      if_neg (by rintro ⟨_, h2⟩; linarith), if_neg (by rintro ⟨h1, _⟩; linarith),
      if_neg (by rintro ⟨h1, _⟩; linarith), if_pos ⟨h.2.1, h.2.2⟩]
  · rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
      if_neg (by rintro ⟨h1, _⟩; linarith), if_neg (by rintro ⟨_, h2⟩; linarith),
      if_neg (by rintro ⟨h1, _⟩; linarith), if_neg (by rintro ⟨_, h2⟩; linarith),
      if_pos ⟨h.2.1, h.2.2⟩]
  · rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
      if_neg (by rintro ⟨h1, _⟩; linarith), if_neg (by rintro ⟨h1, _⟩; linarith),
      if_neg (by rintro ⟨_, h2⟩; linarith), if_neg (by rintro ⟨_, h2⟩; linarith),
      if_neg (by rintro ⟨_, h2⟩; linarith), if_pos ⟨h.2.1, h.2.2⟩]
  · rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
      if_pos ⟨h.2.1, h.2.2⟩]
  · rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
      if_neg (by rintro ⟨h1, _⟩; linarith), if_pos ⟨h.2.1, h.2.2⟩]
  · rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
      if_neg (by rintro ⟨_, h2⟩; linarith), if_neg (by rintro ⟨h1, _⟩; linarith),
      if_pos ⟨h.2.1, h.2.2⟩]

private lemma InRegion_unique {r1 r2 : BaryRegion} {c : Fin 3 → ℝ}
    (h1 : InRegion r1 c) (h2 : InRegion r2 c) : r1 = r2 := by
  rw [← classifyRegion_of_InRegion h1, classifyRegion_of_InRegion h2]

private def vertRegion {t1 t2 t3 : TTree} : V (.node t1 t2 t3) → BaryRegion
  | Sum.inl 0 => .O0
  | Sum.inl 1 => .O1
  | Sum.inl 2 => .O2
  | Sum.inr (Sum.inl ()) => .R
  | Sum.inr (Sum.inr (Sum.inl _)) => .R1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => .R2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => .R3

private lemma baryDraw_in_vertRegion {t1 t2 t3 : TTree} (v : V (.node t1 t2 t3)) :
    InRegion (vertRegion v) (baryDraw (.node t1 t2 t3) v) := by
  rcases v with i | (⟨⟩ | x | (x | x))
  · fin_cases i <;> simp [vertRegion, InRegion, baryDraw]
  · simp [vertRegion, InRegion, baryDraw]
  · have h0 := baryDraw_pos_of_inr t1 x 0
    have h1 := baryDraw_pos_of_inr t1 x 1
    have h2 := baryDraw_pos_of_inr t1 x 2
    simp only [vertRegion, InRegion, baryDraw, baryT1_0, baryT1_1, baryT1_2]
    exact ⟨by linarith, by linarith, by linarith⟩
  · have h0 := baryDraw_pos_of_inr t2 x 0
    have h1 := baryDraw_pos_of_inr t2 x 1
    have h2 := baryDraw_pos_of_inr t2 x 2
    simp only [vertRegion, InRegion, baryDraw, baryT2_0, baryT2_1, baryT2_2]
    exact ⟨by linarith, by linarith, by linarith⟩
  · have h0 := baryDraw_pos_of_inr t3 x 0
    have h1 := baryDraw_pos_of_inr t3 x 1
    have h2 := baryDraw_pos_of_inr t3 x 2
    simp only [vertRegion, InRegion, baryDraw, baryT3_0, baryT3_1, baryT3_2]
    exact ⟨by linarith, by linarith, by linarith⟩

private def EdgeClass {t1 t2 t3 : TTree} (a b : V (.node t1 t2 t3)) : BaryRegion → Prop
  | .E01 => (a = Sum.inl 0 ∧ b = Sum.inl 1) ∨ (a = Sum.inl 1 ∧ b = Sum.inl 0)
  | .E12 => (a = Sum.inl 1 ∧ b = Sum.inl 2) ∨ (a = Sum.inl 2 ∧ b = Sum.inl 1)
  | .E20 => (a = Sum.inl 2 ∧ b = Sum.inl 0) ∨ (a = Sum.inl 0 ∧ b = Sum.inl 2)
  | .S0 => (a = Sum.inl 0 ∧ b = vRoot) ∨ (a = vRoot ∧ b = Sum.inl 0)
  | .S1 => (a = Sum.inl 1 ∧ b = vRoot) ∨ (a = vRoot ∧ b = Sum.inl 1)
  | .S2 => (a = Sum.inl 2 ∧ b = vRoot) ∨ (a = vRoot ∧ b = Sum.inl 2)
  | .R1 => ∃ u v : V t1, a = emb1 u ∧ b = emb1 v ∧ SAdj t1 u v ∧ (u.isRight ∨ v.isRight)
  | .R2 => ∃ u v : V t2, a = emb2 u ∧ b = emb2 v ∧ SAdj t2 u v ∧ (u.isRight ∨ v.isRight)
  | .R3 => ∃ u v : V t3, a = emb3 u ∧ b = emb3 v ∧ SAdj t3 u v ∧ (u.isRight ∨ v.isRight)
  | _ => False

private lemma edge_exists_region {t1 t2 t3 : TTree} {a b : V (.node t1 t2 t3)}
    (h : SAdj (.node t1 t2 t3) a b) : ∃ r : BaryRegion, EdgeClass a b r := by
  rcases a with i | (⟨⟩ | x | (x | x)) <;> rcases b with j | (⟨⟩ | y | (y | y))
  · fin_cases i <;> fin_cases j <;> simp [SAdj] at h
    · exact ⟨.E01, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨.E20, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨.E01, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨.E12, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨.E20, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨.E12, Or.inr ⟨rfl, rfl⟩⟩
  · fin_cases i
    · exact ⟨.S0, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨.S1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨.S2, Or.inl ⟨rfl, rfl⟩⟩
  · fin_cases i
    · exact ⟨.R1, Sum.inl 0, Sum.inr y, rfl, rfl, h, Or.inr rfl⟩
    · exact ⟨.R1, Sum.inl 1, Sum.inr y, rfl, rfl, h, Or.inr rfl⟩
    · exact False.elim h
  · fin_cases i
    · exact False.elim h
    · exact ⟨.R2, Sum.inl 0, Sum.inr y, rfl, rfl, h, Or.inr rfl⟩
    · exact ⟨.R2, Sum.inl 1, Sum.inr y, rfl, rfl, h, Or.inr rfl⟩
  · fin_cases i
    · exact ⟨.R3, Sum.inl 1, Sum.inr y, rfl, rfl, h, Or.inr rfl⟩
    · exact False.elim h
    · exact ⟨.R3, Sum.inl 0, Sum.inr y, rfl, rfl, h, Or.inr rfl⟩
  · fin_cases j
    · exact ⟨.S0, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨.S1, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨.S2, Or.inr ⟨rfl, rfl⟩⟩
  · exact False.elim h
  · exact ⟨.R1, Sum.inl 2, Sum.inr y, rfl, rfl, h, Or.inr rfl⟩
  · exact ⟨.R2, Sum.inl 2, Sum.inr y, rfl, rfl, h, Or.inr rfl⟩
  · exact ⟨.R3, Sum.inl 2, Sum.inr y, rfl, rfl, h, Or.inr rfl⟩
  · fin_cases j
    · exact ⟨.R1, Sum.inr x, Sum.inl 0, rfl, rfl, h, Or.inl rfl⟩
    · exact ⟨.R1, Sum.inr x, Sum.inl 1, rfl, rfl, h, Or.inl rfl⟩
    · exact False.elim h
  · exact ⟨.R1, Sum.inr x, Sum.inl 2, rfl, rfl, h, Or.inl rfl⟩
  · exact ⟨.R1, Sum.inr x, Sum.inr y, rfl, rfl, h, Or.inl rfl⟩
  · exact False.elim h
  · exact False.elim h
  · fin_cases j
    · exact False.elim h
    · exact ⟨.R2, Sum.inr x, Sum.inl 0, rfl, rfl, h, Or.inl rfl⟩
    · exact ⟨.R2, Sum.inr x, Sum.inl 1, rfl, rfl, h, Or.inl rfl⟩
  · exact ⟨.R2, Sum.inr x, Sum.inl 2, rfl, rfl, h, Or.inl rfl⟩
  · exact False.elim h
  · exact ⟨.R2, Sum.inr x, Sum.inr y, rfl, rfl, h, Or.inl rfl⟩
  · exact False.elim h
  · fin_cases j
    · exact ⟨.R3, Sum.inr x, Sum.inl 1, rfl, rfl, h, Or.inl rfl⟩
    · exact False.elim h
    · exact ⟨.R3, Sum.inr x, Sum.inl 0, rfl, rfl, h, Or.inl rfl⟩
  · exact ⟨.R3, Sum.inr x, Sum.inl 2, rfl, rfl, h, Or.inl rfl⟩
  · exact False.elim h
  · exact False.elim h
  · exact ⟨.R3, Sum.inr x, Sum.inr y, rfl, rfl, h, Or.inl rfl⟩

private lemma openSegment_pos_of_isRight {t : TTree} {u v : V t}
    (huv : u.isRight ∨ v.isRight) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (k : Fin 3) :
    0 < (s • baryDraw t u + r • baryDraw t v) k := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases huv with hu | hv
  · rcases u with _ | x
    · simp at hu
    · have h1 := baryDraw_pos_of_inr t x k
      have h2 := baryDraw_nonneg t v k
      nlinarith
  · rcases v with _ | y
    · simp at hv
    · have h1 := baryDraw_nonneg t u k
      have h2 := baryDraw_pos_of_inr t y k
      nlinarith

private lemma openSegment_in_edgeRegion {t1 t2 t3 : TTree} {a b : V (.node t1 t2 t3)}
    {r : BaryRegion} (hc : EdgeClass a b r) {z : Fin 3 → ℝ}
    (hz : z ∈ openSegment ℝ (baryDraw (.node t1 t2 t3) a) (baryDraw (.node t1 t2 t3) b)) :
    InRegion r z := by
  cases r
  · exact False.elim hc
  · exact False.elim hc
  · exact False.elim hc
  · exact False.elim hc
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz with ⟨s, p, hs, hp, _, rfl⟩ <;>
      simp [InRegion, baryDraw] <;> exact ⟨by linarith, by linarith⟩
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz with ⟨s, p, hs, hp, _, rfl⟩ <;>
      simp [InRegion, baryDraw] <;> exact ⟨by linarith, by linarith⟩
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz with ⟨s, p, hs, hp, _, rfl⟩ <;>
      simp [InRegion, baryDraw] <;> exact ⟨by linarith, by linarith⟩
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz with ⟨s, p, hs, hp, _, rfl⟩ <;>
      simp [InRegion, baryDraw] <;> exact ⟨by linarith, by linarith⟩
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz with ⟨s, p, hs, hp, _, rfl⟩ <;>
      simp [InRegion, baryDraw] <;> exact ⟨by linarith, by linarith⟩
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz with ⟨s, p, hs, hp, _, rfl⟩ <;>
      simp [InRegion, baryDraw] <;> exact ⟨by linarith, by linarith⟩
  · rcases hc with ⟨u, v, rfl, rfl, _, huv⟩
    rw [baryDraw_emb1, baryDraw_emb1] at hz
    rcases hz with ⟨s, p, hs, hp, _, rfl⟩
    rw [← map_smul, ← map_smul, ← map_add]
    have h0 := openSegment_pos_of_isRight huv hs hp 0
    have h1 := openSegment_pos_of_isRight huv hs hp 1
    have h2 := openSegment_pos_of_isRight huv hs hp 2
    simp only [InRegion, baryT1_0, baryT1_1, baryT1_2]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rcases hc with ⟨u, v, rfl, rfl, _, huv⟩
    rw [baryDraw_emb2, baryDraw_emb2] at hz
    rcases hz with ⟨s, p, hs, hp, _, rfl⟩
    rw [← map_smul, ← map_smul, ← map_add]
    have h0 := openSegment_pos_of_isRight huv hs hp 0
    have h1 := openSegment_pos_of_isRight huv hs hp 1
    have h2 := openSegment_pos_of_isRight huv hs hp 2
    simp only [InRegion, baryT2_0, baryT2_1, baryT2_2]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rcases hc with ⟨u, v, rfl, rfl, _, huv⟩
    rw [baryDraw_emb3, baryDraw_emb3] at hz
    rcases hz with ⟨s, p, hs, hp, _, rfl⟩
    rw [← map_smul, ← map_smul, ← map_add]
    have h0 := openSegment_pos_of_isRight huv hs hp 0
    have h1 := openSegment_pos_of_isRight huv hs hp 1
    have h2 := openSegment_pos_of_isRight huv hs hp 2
    simp only [InRegion, baryT3_0, baryT3_1, baryT3_2]
    exact ⟨by linarith, by linarith, by linarith⟩

private lemma baryDraw_injective (t : TTree) : Function.Injective (baryDraw t) := by
  induction t with
  | leaf =>
    intro u v h
    rcases u with i | x
    · rcases v with j | y
      · fin_cases i <;> fin_cases j
        all_goals try rfl
        all_goals
          have h0 := congrArg (fun f => f 0) h
          have h1 := congrArg (fun f => f 1) h
          simp [baryDraw] at h0 h1
      · exact Empty.elim y
    · exact Empty.elim x
  | node t1 t2 t3 ih1 ih2 ih3 =>
    intro u v h
    have hreg : vertRegion u = vertRegion v :=
      InRegion_unique (baryDraw_in_vertRegion u) (h ▸ baryDraw_in_vertRegion v)
    rcases u with i | (⟨⟩ | x | (x | x)) <;> rcases v with j | (⟨⟩ | y | (y | y))
    · fin_cases i <;> fin_cases j <;> simp [vertRegion] at hreg ⊢
    · fin_cases i <;> simp [vertRegion] at hreg
    · fin_cases i <;> simp [vertRegion] at hreg
    · fin_cases i <;> simp [vertRegion] at hreg
    · fin_cases i <;> simp [vertRegion] at hreg
    · fin_cases j <;> simp [vertRegion] at hreg
    · rfl
    · simp [vertRegion] at hreg
    · simp [vertRegion] at hreg
    · simp [vertRegion] at hreg
    · fin_cases j <;> simp [vertRegion] at hreg
    · simp [vertRegion] at hreg
    · have hxy : Sum.inr x = (Sum.inr y : V t1) := ih1 (baryT1_injective h)
      cases hxy
      rfl
    · simp [vertRegion] at hreg
    · simp [vertRegion] at hreg
    · fin_cases j <;> simp [vertRegion] at hreg
    · simp [vertRegion] at hreg
    · simp [vertRegion] at hreg
    · have hxy : Sum.inr x = (Sum.inr y : V t2) := ih2 (baryT2_injective h)
      cases hxy
      rfl
    · simp [vertRegion] at hreg
    · fin_cases j <;> simp [vertRegion] at hreg
    · simp [vertRegion] at hreg
    · simp [vertRegion] at hreg
    · simp [vertRegion] at hreg
    · have hxy : Sum.inr x = (Sum.inr y : V t3) := ih3 (baryT3_injective h)
      cases hxy
      rfl

private lemma baryDraw_leaf_apply (i k : Fin 3) :
    baryDraw .leaf (Sum.inl i) k = if k = i then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> simp [baryDraw]

private lemma baryDraw_not_mem_openSegment (t : TTree) :
    ∀ a b v, SAdj t a b → baryDraw t v ∉ openSegment ℝ (baryDraw t a) (baryDraw t b) := by
  induction t with
  | leaf =>
    intro a b v hab hmem
    rcases a with i | x
    · rcases b with j | y
      · rcases v with k | z
        · rcases hmem with ⟨s, p, hs, hp, hsp, hEq⟩
          have hi := congrArg (fun f => f i) hEq
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, baryDraw_leaf_apply] at hi
          have hij : i ≠ j := hab
          simp only [ite_true, hij, ite_false, mul_one, mul_zero, add_zero] at hi
          split_ifs at hi <;> linarith
        · exact Empty.elim z
      · exact Empty.elim y
    · exact Empty.elim x
  | node t1 t2 t3 ih1 ih2 ih3 =>
    intro a b v hab hmem
    obtain ⟨r, hrc⟩ := edge_exists_region hab
    have hr : vertRegion v = r :=
      InRegion_unique (baryDraw_in_vertRegion v) (openSegment_in_edgeRegion hrc hmem)
    rw [← hr] at hrc
    rcases v with i | (⟨⟩ | x | (x | x))
    · fin_cases i <;> exact hrc
    · exact hrc
    · rcases hrc with ⟨u, w, rfl, rfl, huw, _⟩
      change baryDraw (.node t1 t2 t3) (emb1 (Sum.inr x)) ∈ _ at hmem
      rw [baryDraw_emb1, baryDraw_emb1, baryDraw_emb1,
        mem_openSegment_map_iff baryT1 baryT1_injective] at hmem
      exact ih1 u w (Sum.inr x) huw hmem
    · rcases hrc with ⟨u, w, rfl, rfl, huw, _⟩
      change baryDraw (.node t1 t2 t3) (emb2 (Sum.inr x)) ∈ _ at hmem
      rw [baryDraw_emb2, baryDraw_emb2, baryDraw_emb2,
        mem_openSegment_map_iff baryT2 baryT2_injective] at hmem
      exact ih2 u w (Sum.inr x) huw hmem
    · rcases hrc with ⟨u, w, rfl, rfl, huw, _⟩
      change baryDraw (.node t1 t2 t3) (emb3 (Sum.inr x)) ∈ _ at hmem
      rw [baryDraw_emb3, baryDraw_emb3, baryDraw_emb3,
        mem_openSegment_map_iff baryT3 baryT3_injective] at hmem
      exact ih3 u w (Sum.inr x) huw hmem

private lemma baryDraw_openSegment_disjoint (t : TTree) :
    ∀ a b c d, SAdj t a b → SAdj t c d →
      ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      Disjoint (openSegment ℝ (baryDraw t a) (baryDraw t b))
        (openSegment ℝ (baryDraw t c) (baryDraw t d)) := by
  induction t with
  | leaf =>
    intro a b c d hab hcd hne
    rcases a with i | x
    · rcases b with j | y
      · rcases c with k | z
        · rcases d with l | w
          · rw [Set.disjoint_left]
            rintro _ ⟨s, p, hs, hp, _, rfl⟩ ⟨s', p', hs', hp', _, hEq⟩
            have hmem : ∀ m : Fin 3, (s • baryDraw .leaf (Sum.inl i) +
                p • baryDraw .leaf (Sum.inl j)) m > 0 → m = k ∨ m = l := by
              intro m hm
              rw [← hEq] at hm
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, baryDraw_leaf_apply] at hm
              by_contra hml
              have hmk : m ≠ k := fun h => hml (Or.inl h)
              have hml' : m ≠ l := fun h => hml (Or.inr h)
              simp only [hmk, hml', ite_false, mul_zero, add_zero] at hm
              linarith
            have hi : i = k ∨ i = l := by
              apply hmem i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, baryDraw_leaf_apply, ite_true]
              have hij : i ≠ j := hab
              simp only [hij, ite_false, mul_one, mul_zero, add_zero]
              exact hs
            have hj : j = k ∨ j = l := by
              apply hmem j
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, baryDraw_leaf_apply, ite_true]
              have hji : j ≠ i := Ne.symm hab
              simp only [hji, ite_false, mul_one, mul_zero, zero_add]
              exact hp
            rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
            · exact hab rfl
            · exact hne (Or.inl ⟨rfl, rfl⟩)
            · exact hne (Or.inr ⟨rfl, rfl⟩)
            · exact hab rfl
          · exact Empty.elim w
        · exact Empty.elim z
      · exact Empty.elim y
    · exact Empty.elim x
  | node t1 t2 t3 ih1 ih2 ih3 =>
    intro a b c d hab hcd hne
    obtain ⟨r1, hr1⟩ := edge_exists_region hab
    obtain ⟨r2, hr2⟩ := edge_exists_region hcd
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have hreg : r1 = r2 :=
      InRegion_unique (openSegment_in_edgeRegion hr1 hz1) (openSegment_in_edgeRegion hr2 hz2)
    subst hreg
    cases r1
    · exact False.elim hr1
    · exact False.elim hr1
    · exact False.elim hr1
    · exact False.elim hr1
    · rcases hr1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact hne (by simp)
    · rcases hr1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact hne (by simp)
    · rcases hr1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact hne (by simp)
    · rcases hr1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact hne (by simp)
    · rcases hr1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact hne (by simp)
    · rcases hr1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact hne (by simp)
    · rcases hr1 with ⟨a', b', rfl, rfl, hab', _⟩
      rcases hr2 with ⟨c', d', rfl, rfl, hcd', _⟩
      have hne' : ¬ ((a' = c' ∧ b' = d') ∨ (a' = d' ∧ b' = c')) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hne (Or.inl ⟨rfl, rfl⟩)
        · exact hne (Or.inr ⟨rfl, rfl⟩)
      rw [baryDraw_emb1, baryDraw_emb1] at hz1
      rw [baryDraw_emb1, baryDraw_emb1] at hz2
      exact Set.disjoint_left.mp
        (openSegment_map_disjoint baryT1 baryT1_injective (ih1 a' b' c' d' hab' hcd' hne')) hz1 hz2
    · rcases hr1 with ⟨a', b', rfl, rfl, hab', _⟩
      rcases hr2 with ⟨c', d', rfl, rfl, hcd', _⟩
      have hne' : ¬ ((a' = c' ∧ b' = d') ∨ (a' = d' ∧ b' = c')) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hne (Or.inl ⟨rfl, rfl⟩)
        · exact hne (Or.inr ⟨rfl, rfl⟩)
      rw [baryDraw_emb2, baryDraw_emb2] at hz1
      rw [baryDraw_emb2, baryDraw_emb2] at hz2
      exact Set.disjoint_left.mp
        (openSegment_map_disjoint baryT2 baryT2_injective (ih2 a' b' c' d' hab' hcd' hne')) hz1 hz2
    · rcases hr1 with ⟨a', b', rfl, rfl, hab', _⟩
      rcases hr2 with ⟨c', d', rfl, rfl, hcd', _⟩
      have hne' : ¬ ((a' = c' ∧ b' = d') ∨ (a' = d' ∧ b' = c')) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hne (Or.inl ⟨rfl, rfl⟩)
        · exact hne (Or.inr ⟨rfl, rfl⟩)
      rw [baryDraw_emb3, baryDraw_emb3] at hz1
      rw [baryDraw_emb3, baryDraw_emb3] at hz2
      exact Set.disjoint_left.mp
        (openSegment_map_disjoint baryT3 baryT3_injective (ih3 a' b' c' d' hab' hcd' hne')) hz1 hz2

private noncomputable def baryProj : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun c := WithLp.toLp 2 ![c 1, c 2]
  map_add' c d := by
    ext i
    fin_cases i <;> simp
  map_smul' r c := by
    ext i
    fin_cases i <;> simp

private lemma baryProj_inj_on_simplex {c d : Fin 3 → ℝ}
    (hc : c 0 + c 1 + c 2 = 1) (hd : d 0 + d 1 + d 2 = 1)
    (h : baryProj c = baryProj d) : c = d := by
  have h0 : (baryProj c).ofLp 0 = (baryProj d).ofLp 0 := congrArg (fun x => x.ofLp 0) h
  have h1 : (baryProj c).ofLp 1 = (baryProj d).ofLp 1 := congrArg (fun x => x.ofLp 1) h
  simp only [baryProj, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  ext i
  fin_cases i
  · change c 0 = d 0; linarith
  · change c 1 = d 1; linarith
  · change c 2 = d 2; linarith

private lemma openSegment_sum_one {x y : Fin 3 → ℝ}
    (hx : x 0 + x 1 + x 2 = 1) (hy : y 0 + y 1 + y 2 = 1)
    {s r : ℝ} (hsr : s + r = 1) :
    (s • x + r • y) 0 + (s • x + r • y) 1 + (s • x + r • y) 2 = 1 := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination s * hx + r * hy + hsr

theorem stackedGraph_plane_drawing (t : TTree) :
    ∃ p : V t ↪ EuclideanSpace ℝ (Fin 2),
      (∀ a b v, (stackedGraph t).Adj a b → p v ∉ openSegment ℝ (p a) (p b)) ∧
      ∀ a b c d, (stackedGraph t).Adj a b → (stackedGraph t).Adj c d →
        ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
        Disjoint (openSegment ℝ (p a) (p b)) (openSegment ℝ (p c) (p d)) := by
  refine ⟨⟨fun v => baryProj (baryDraw t v), ?_⟩, ?_, ?_⟩
  · intro u v h
    exact baryDraw_injective t (baryProj_inj_on_simplex (baryDraw_sum t u) (baryDraw_sum t v) h)
  · intro a b v hab hmem
    rcases hmem with ⟨s, r, hs, hr, hsr, hEq⟩
    have hEq' : baryProj (s • baryDraw t a + r • baryDraw t b) = baryProj (baryDraw t v) := by
      rw [map_add, map_smul, map_smul]
      exact hEq
    have hsum : (s • baryDraw t a + r • baryDraw t b) 0 +
        (s • baryDraw t a + r • baryDraw t b) 1 +
        (s • baryDraw t a + r • baryDraw t b) 2 = 1 :=
      openSegment_sum_one (baryDraw_sum t a) (baryDraw_sum t b) hsr
    have hpt : s • baryDraw t a + r • baryDraw t b = baryDraw t v :=
      baryProj_inj_on_simplex hsum (baryDraw_sum t v) hEq'
    exact baryDraw_not_mem_openSegment t a b v hab ⟨s, r, hs, hr, hsr, hpt⟩
  · intro a b c d hab hcd hne
    rw [Set.disjoint_left]
    rintro _ ⟨s, r, hs, hr, hsr, rfl⟩ ⟨s', r', hs', hr', hsr', hEq⟩
    have hEq' : baryProj (s • baryDraw t a + r • baryDraw t b) =
        baryProj (s' • baryDraw t c + r' • baryDraw t d) := by
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
      exact hEq.symm
    have hsum1 := openSegment_sum_one (baryDraw_sum t a) (baryDraw_sum t b) hsr
    have hsum2 := openSegment_sum_one (baryDraw_sum t c) (baryDraw_sum t d) hsr'
    have hpt := baryProj_inj_on_simplex hsum1 hsum2 hEq'
    exact Set.disjoint_left.mp (baryDraw_openSegment_disjoint t a b c d hab hcd hne)
      ⟨s, r, hs, hr, hsr, rfl⟩ ⟨s', r', hs', hr', hsr', hpt.symm⟩


/-! ### Section 1: Basic embedding properties -/

lemma emb1_injective {t1 t2 t3 : TTree} : Function.Injective (emb1 (t1 := t1) (t2 := t2) (t3 := t3)) := by
  intro u v h
  rcases u with i | x <;> rcases v with j | y
  · fin_cases i <;> fin_cases j <;> simp [emb1, vRoot] at h ⊢
  · fin_cases i <;> cases h
  · fin_cases j <;> cases h
  · cases h; rfl

lemma emb2_injective {t1 t2 t3 : TTree} : Function.Injective (emb2 (t1 := t1) (t2 := t2) (t3 := t3)) := by
  intro u v h
  rcases u with i | x <;> rcases v with j | y
  · fin_cases i <;> fin_cases j <;> simp [emb2, vRoot] at h ⊢
  · fin_cases i <;> cases h
  · fin_cases j <;> cases h
  · cases h; rfl

lemma emb3_injective {t1 t2 t3 : TTree} : Function.Injective (emb3 (t1 := t1) (t2 := t2) (t3 := t3)) := by
  intro u v h
  rcases u with i | x <;> rcases v with j | y
  · fin_cases i <;> fin_cases j <;> simp [emb3, vRoot] at h ⊢
  · fin_cases i <;> cases h
  · fin_cases j <;> cases h
  · cases h; rfl

lemma SAdj_inl_inl (t : TTree) (i j : Fin 3) : SAdj t (Sum.inl i) (Sum.inl j) ↔ i ≠ j := by
  cases t <;> rfl

lemma emb1_adj {t1 t2 t3 : TTree} (u v : V t1) :
    SAdj (.node t1 t2 t3) (emb1 u) (emb1 v) ↔ SAdj t1 u v := by
  rcases u with i | x <;> rcases v with j | y
  · rw [SAdj_inl_inl]
    fin_cases i <;> fin_cases j <;> simp [emb1, SAdj]
  · fin_cases i <;> simp [emb1, SAdj]
  · fin_cases j <;> simp [emb1, SAdj]
  · simp [emb1, SAdj]

lemma emb2_adj {t1 t2 t3 : TTree} (u v : V t2) :
    SAdj (.node t1 t2 t3) (emb2 u) (emb2 v) ↔ SAdj t2 u v := by
  rcases u with i | x <;> rcases v with j | y
  · rw [SAdj_inl_inl]
    fin_cases i <;> fin_cases j <;> simp [emb2, SAdj]
  · fin_cases i <;> simp [emb2, SAdj]
  · fin_cases j <;> simp [emb2, SAdj]
  · simp [emb2, SAdj]

lemma emb3_adj {t1 t2 t3 : TTree} (u v : V t3) :
    SAdj (.node t1 t2 t3) (emb3 u) (emb3 v) ↔ SAdj t3 u v := by
  rcases u with i | x <;> rcases v with j | y
  · rw [SAdj_inl_inl]
    fin_cases i <;> fin_cases j <;> simp [emb3, SAdj]
  · fin_cases i <;> simp [emb3, SAdj]
  · fin_cases j <;> simp [emb3, SAdj]
  · simp [emb3, SAdj]

lemma vIn1_adj_mem_range_emb1 {t1 t2 t3 : TTree} (x : IVert t1) (w : V (.node t1 t2 t3))
    (h : SAdj (.node t1 t2 t3) (vIn1 x) w) : ∃ y : V t1, emb1 y = w ∧ SAdj t1 (Sum.inr x) y := by
  rcases w with i | (⟨⟩ | y | (y | y))
  · fin_cases i
    · exact ⟨Sum.inl 0, rfl, h⟩
    · exact ⟨Sum.inl 1, rfl, h⟩
    · simp [SAdj] at h
  · exact ⟨Sum.inl 2, rfl, h⟩
  · exact ⟨Sum.inr y, rfl, h⟩
  · simp [SAdj] at h
  · simp [SAdj] at h

lemma vIn2_adj_mem_range_emb2 {t1 t2 t3 : TTree} (x : IVert t2) (w : V (.node t1 t2 t3))
    (h : SAdj (.node t1 t2 t3) (vIn2 x) w) : ∃ y : V t2, emb2 y = w ∧ SAdj t2 (Sum.inr x) y := by
  rcases w with i | (⟨⟩ | y | (y | y))
  · fin_cases i
    · simp [SAdj] at h
    · exact ⟨Sum.inl 0, rfl, h⟩
    · exact ⟨Sum.inl 1, rfl, h⟩
  · exact ⟨Sum.inl 2, rfl, h⟩
  · simp [SAdj] at h
  · exact ⟨Sum.inr y, rfl, h⟩
  · simp [SAdj] at h

lemma vIn3_adj_mem_range_emb3 {t1 t2 t3 : TTree} (x : IVert t3) (w : V (.node t1 t2 t3))
    (h : SAdj (.node t1 t2 t3) (vIn3 x) w) : ∃ y : V t3, emb3 y = w ∧ SAdj t3 (Sum.inr x) y := by
  rcases w with i | (⟨⟩ | y | (y | y))
  · fin_cases i
    · exact ⟨Sum.inl 1, rfl, h⟩
    · simp [SAdj] at h
    · exact ⟨Sum.inl 0, rfl, h⟩
  · exact ⟨Sum.inl 2, rfl, h⟩
  · simp [SAdj] at h
  · simp [SAdj] at h
  · exact ⟨Sum.inr y, rfl, h⟩

/-! ### Section 2: Edge count = 3 * t.size + 3 -/

open scoped Classical

noncomputable def innerDirEdges (t : TTree) : Finset (V t × V t) :=
  Finset.univ.filter fun p => SAdj t p.1 p.2 ∧ (p.1.isRight ∨ p.2.isRight)

lemma card_innerDirEdges : (t : TTree) → (innerDirEdges t).card = 6 * t.size
  | .leaf => by
    have h : innerDirEdges .leaf = ∅ := by
      ext ⟨u, v⟩
      simp only [innerDirEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rcases u with i | x <;> rcases v with j | y
      · simp
      · exact Empty.elim y
      · exact Empty.elim x
      · exact Empty.elim x
    rw [h, Finset.card_empty, TTree.size]
  | .node t1 t2 t3 => by
    let e1 : V t1 → V (.node t1 t2 t3) := emb1
    let e2 : V t2 → V (.node t1 t2 t3) := emb2
    let e3 : V t3 → V (.node t1 t2 t3) := emb3
    let P0 : Finset (V (.node t1 t2 t3) × V (.node t1 t2 t3)) :=
      (Finset.univ : Finset (Fin 3)).image (fun i => (Sum.inl i, vRoot)) ∪
      (Finset.univ : Finset (Fin 3)).image (fun i => (vRoot, Sum.inl i))
    let P1 : Finset (V (.node t1 t2 t3) × V (.node t1 t2 t3)) :=
      (innerDirEdges t1).image (Prod.map e1 e1)
    let P2 : Finset (V (.node t1 t2 t3) × V (.node t1 t2 t3)) :=
      (innerDirEdges t2).image (Prod.map e2 e2)
    let P3 : Finset (V (.node t1 t2 t3) × V (.node t1 t2 t3)) :=
      (innerDirEdges t3).image (Prod.map e3 e3)
    have hEq : innerDirEdges (.node t1 t2 t3) = P0 ∪ (P1 ∪ (P2 ∪ P3)) := by
      ext ⟨u, v⟩
      simp only [innerDirEdges, P0, P1, P2, P3, e1, e2, e3, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hadj, hlr⟩
        rcases u with i | (⟨⟩ | x | (x | x)) <;> rcases v with j | (⟨⟩ | y | (y | y))
        · simp at hlr
        · left; left; exact ⟨i, rfl⟩
        · right; left
          fin_cases i
          · exact ⟨⟨Sum.inl 0, Sum.inr y⟩, ⟨hadj, Or.inr rfl⟩, rfl⟩
          · exact ⟨⟨Sum.inl 1, Sum.inr y⟩, ⟨hadj, Or.inr rfl⟩, rfl⟩
          · simp [SAdj] at hadj
        · right; right; left
          fin_cases i
          · simp [SAdj] at hadj
          · exact ⟨⟨Sum.inl 0, Sum.inr y⟩, ⟨hadj, Or.inr rfl⟩, rfl⟩
          · exact ⟨⟨Sum.inl 1, Sum.inr y⟩, ⟨hadj, Or.inr rfl⟩, rfl⟩
        · right; right; right
          fin_cases i
          · exact ⟨⟨Sum.inl 1, Sum.inr y⟩, ⟨hadj, Or.inr rfl⟩, rfl⟩
          · simp [SAdj] at hadj
          · exact ⟨⟨Sum.inl 0, Sum.inr y⟩, ⟨hadj, Or.inr rfl⟩, rfl⟩
        · left; right; exact ⟨j, rfl⟩
        · simp [SAdj] at hadj
        · right; left; exact ⟨⟨Sum.inl 2, Sum.inr y⟩, ⟨hadj, Or.inr rfl⟩, rfl⟩
        · right; right; left; exact ⟨⟨Sum.inl 2, Sum.inr y⟩, ⟨hadj, Or.inr rfl⟩, rfl⟩
        · right; right; right; exact ⟨⟨Sum.inl 2, Sum.inr y⟩, ⟨hadj, Or.inr rfl⟩, rfl⟩
        · right; left
          fin_cases j
          · exact ⟨⟨Sum.inr x, Sum.inl 0⟩, ⟨hadj, Or.inl rfl⟩, rfl⟩
          · exact ⟨⟨Sum.inr x, Sum.inl 1⟩, ⟨hadj, Or.inl rfl⟩, rfl⟩
          · simp [SAdj] at hadj
        · right; left; exact ⟨⟨Sum.inr x, Sum.inl 2⟩, ⟨hadj, Or.inl rfl⟩, rfl⟩
        · right; left; exact ⟨⟨Sum.inr x, Sum.inr y⟩, ⟨hadj, Or.inl rfl⟩, rfl⟩
        · simp [SAdj] at hadj
        · simp [SAdj] at hadj
        · right; right; left
          fin_cases j
          · simp [SAdj] at hadj
          · exact ⟨⟨Sum.inr x, Sum.inl 0⟩, ⟨hadj, Or.inl rfl⟩, rfl⟩
          · exact ⟨⟨Sum.inr x, Sum.inl 1⟩, ⟨hadj, Or.inl rfl⟩, rfl⟩
        · right; right; left; exact ⟨⟨Sum.inr x, Sum.inl 2⟩, ⟨hadj, Or.inl rfl⟩, rfl⟩
        · simp [SAdj] at hadj
        · right; right; left; exact ⟨⟨Sum.inr x, Sum.inr y⟩, ⟨hadj, Or.inl rfl⟩, rfl⟩
        · simp [SAdj] at hadj
        · right; right; right
          fin_cases j
          · exact ⟨⟨Sum.inr x, Sum.inl 1⟩, ⟨hadj, Or.inl rfl⟩, rfl⟩
          · simp [SAdj] at hadj
          · exact ⟨⟨Sum.inr x, Sum.inl 0⟩, ⟨hadj, Or.inl rfl⟩, rfl⟩
        · right; right; right; exact ⟨⟨Sum.inr x, Sum.inl 2⟩, ⟨hadj, Or.inl rfl⟩, rfl⟩
        · simp [SAdj] at hadj
        · simp [SAdj] at hadj
        · right; right; right; exact ⟨⟨Sum.inr x, Sum.inr y⟩, ⟨hadj, Or.inl rfl⟩, rfl⟩
      · rintro ((⟨i, h⟩ | ⟨i, h⟩) | ⟨⟨a, b⟩, ⟨hab, hlr⟩, h⟩ |
          ⟨⟨a, b⟩, ⟨hab, hlr⟩, h⟩ | ⟨⟨a, b⟩, ⟨hab, hlr⟩, h⟩)
        · cases h; exact ⟨by simp [SAdj], Or.inr rfl⟩
        · cases h; exact ⟨by simp [SAdj], Or.inl rfl⟩
        · cases h
          refine ⟨(emb1_adj a b).mpr hab, ?_⟩
          rcases hlr with ha | hb
          · rcases a with _ | x; simp at ha; exact Or.inl rfl
          · rcases b with _ | y; simp at hb; exact Or.inr rfl
        · cases h
          refine ⟨(emb2_adj a b).mpr hab, ?_⟩
          rcases hlr with ha | hb
          · rcases a with _ | x; simp at ha; exact Or.inl rfl
          · rcases b with _ | y; simp at hb; exact Or.inr rfl
        · cases h
          refine ⟨(emb3_adj a b).mpr hab, ?_⟩
          rcases hlr with ha | hb
          · rcases a with _ | x; simp at ha; exact Or.inl rfl
          · rcases b with _ | y; simp at hb; exact Or.inr rfl
    have hasIn1 : ∀ p ∈ P1, (∃ x, p.1 = vIn1 x) ∨ (∃ x, p.2 = vIn1 x) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨⟨a, b⟩, hab, rfl⟩
      rcases (Finset.mem_filter.mp hab).2.2 with ha | hb
      · rcases a with _ | x; simp at ha; exact Or.inl ⟨x, rfl⟩
      · rcases b with _ | y; simp at hb; exact Or.inr ⟨y, rfl⟩
    have hasIn2 : ∀ p ∈ P2, (∃ x, p.1 = vIn2 x) ∨ (∃ x, p.2 = vIn2 x) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨⟨a, b⟩, hab, rfl⟩
      rcases (Finset.mem_filter.mp hab).2.2 with ha | hb
      · rcases a with _ | x; simp at ha; exact Or.inl ⟨x, rfl⟩
      · rcases b with _ | y; simp at hb; exact Or.inr ⟨y, rfl⟩
    have hasIn3 : ∀ p ∈ P3, (∃ x, p.1 = vIn3 x) ∨ (∃ x, p.2 = vIn3 x) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨⟨a, b⟩, hab, rfl⟩
      rcases (Finset.mem_filter.mp hab).2.2 with ha | hb
      · rcases a with _ | x; simp at ha; exact Or.inl ⟨x, rfl⟩
      · rcases b with _ | y; simp at hb; exact Or.inr ⟨y, rfl⟩
    have noIn1_P2 : ∀ p ∈ P2, (∀ x, p.1 ≠ vIn1 x) ∧ (∀ x, p.2 ≠ vIn1 x) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨⟨a, b⟩, _, rfl⟩
      constructor <;> intro x h
      · rcases a with i | y
        · fin_cases i <;> cases h
        · cases h
      · rcases b with i | y
        · fin_cases i <;> cases h
        · cases h
    have noIn1_P3 : ∀ p ∈ P3, (∀ x, p.1 ≠ vIn1 x) ∧ (∀ x, p.2 ≠ vIn1 x) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨⟨a, b⟩, _, rfl⟩
      constructor <;> intro x h
      · rcases a with i | y
        · fin_cases i <;> cases h
        · cases h
      · rcases b with i | y
        · fin_cases i <;> cases h
        · cases h
    have noIn2_P3 : ∀ p ∈ P3, (∀ x, p.1 ≠ vIn2 x) ∧ (∀ x, p.2 ≠ vIn2 x) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨⟨a, b⟩, _, rfl⟩
      constructor <;> intro x h
      · rcases a with i | y
        · fin_cases i <;> cases h
        · cases h
      · rcases b with i | y
        · fin_cases i <;> cases h
        · cases h
    have d23 : Disjoint P2 P3 := Finset.disjoint_left.mpr fun p hp2 hp3 => by
      rcases hasIn2 p hp2 with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact (noIn2_P3 p hp3).1 x hx
      · exact (noIn2_P3 p hp3).2 x hx
    have d123 : Disjoint P1 (P2 ∪ P3) := Finset.disjoint_left.mpr fun p hp1 hp23 => by
      rcases Finset.mem_union.mp hp23 with hp2 | hp3
      · rcases hasIn1 p hp1 with ⟨x, hx⟩ | ⟨x, hx⟩
        · exact (noIn1_P2 p hp2).1 x hx
        · exact (noIn1_P2 p hp2).2 x hx
      · rcases hasIn1 p hp1 with ⟨x, hx⟩ | ⟨x, hx⟩
        · exact (noIn1_P3 p hp3).1 x hx
        · exact (noIn1_P3 p hp3).2 x hx
    have d0 : Disjoint P0 (P1 ∪ (P2 ∪ P3)) := Finset.disjoint_left.mpr fun p hp0 hp123 => by
      have noIn : (∀ x, p.1 ≠ vIn1 x) ∧ (∀ x, p.2 ≠ vIn1 x) ∧
          (∀ x, p.1 ≠ vIn2 x) ∧ (∀ x, p.2 ≠ vIn2 x) ∧
          (∀ x, p.1 ≠ vIn3 x) ∧ (∀ x, p.2 ≠ vIn3 x) := by
        rcases Finset.mem_union.mp hp0 with h | h <;>
          rcases Finset.mem_image.mp h with ⟨i, _, rfl⟩ <;>
          exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
            (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
      rcases Finset.mem_union.mp hp123 with hp1 | hp23
      · rcases hasIn1 p hp1 with ⟨x, hx⟩ | ⟨x, hx⟩
        · exact noIn.1 x hx
        · exact noIn.2.1 x hx
      · rcases Finset.mem_union.mp hp23 with hp2 | hp3
        · rcases hasIn2 p hp2 with ⟨x, hx⟩ | ⟨x, hx⟩
          · exact noIn.2.2.1 x hx
          · exact noIn.2.2.2.1 x hx
        · rcases hasIn3 p hp3 with ⟨x, hx⟩ | ⟨x, hx⟩
          · exact noIn.2.2.2.2.1 x hx
          · exact noIn.2.2.2.2.2 x hx
    have c0 : P0.card = 6 := by
      have dj : Disjoint
          ((Finset.univ : Finset (Fin 3)).image (fun i => (Sum.inl i, vRoot (t1 := t1) (t2 := t2) (t3 := t3))))
          ((Finset.univ : Finset (Fin 3)).image (fun i => (vRoot (t1 := t1) (t2 := t2) (t3 := t3), Sum.inl i))) := by
        refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
        rcases Finset.mem_image.mp hp1 with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨j, _, h⟩
        cases h
      rw [Finset.card_union_of_disjoint dj, Finset.card_image_of_injective, Finset.card_image_of_injective]
      · simp
      · intro i j h; simpa using h
      · intro i j h; simpa using h
    rw [hEq, Finset.card_union_of_disjoint d0, Finset.card_union_of_disjoint d123,
      Finset.card_union_of_disjoint d23, c0,
      Finset.card_image_of_injective _ (emb1_injective.prodMap emb1_injective),
      Finset.card_image_of_injective _ (emb2_injective.prodMap emb2_injective),
      Finset.card_image_of_injective _ (emb3_injective.prodMap emb3_injective),
      card_innerDirEdges t1, card_innerDirEdges t2, card_innerDirEdges t3]
    simp only [TTree.size]
    omega

lemma stackedGraph_edge_card (t : TTree) :
    (stackedGraph t).edgeSet.ncard = 3 * t.size + 3 := by
  have hsum : ∑ v : V t, (stackedGraph t).degree v = 2 * (stackedGraph t).edgeFinset.card :=
    (stackedGraph t).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : V t, (stackedGraph t).degree v =
      (Finset.univ.filter fun p : V t × V t => SAdj t p.1 p.2).card := by
    simp_rw [← SimpleGraph.card_neighborFinset_eq_degree]
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun (p : Σ _ : V t, V t) _ => (p.1, p.2)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, SimpleGraph.mem_neighborFinset, true_and] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
      simp only [Prod.mk.injEq] at h
      cases h.1; cases h.2; rfl
    · intro ⟨u, v⟩ hp
      refine ⟨⟨u, v⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (SimpleGraph.mem_neighborFinset _ _ _).mpr hp⟩
  let outerDir : Finset (V t × V t) :=
    ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p => p.1 ≠ p.2).image
      (Prod.map Sum.inl Sum.inl)
  have hpart : (Finset.univ.filter fun p : V t × V t => SAdj t p.1 p.2) =
      outerDir ∪ innerDirEdges t := by
    ext ⟨u, v⟩
    simp only [outerDir, innerDirEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image]
    constructor
    · intro h
      rcases u with i | x <;> rcases v with j | y
      · left; exact ⟨(i, j), (SAdj_inl_inl t i j).mp h, rfl⟩
      · right; exact ⟨h, Or.inr rfl⟩
      · right; exact ⟨h, Or.inl rfl⟩
      · right; exact ⟨h, Or.inl rfl⟩
    · rintro (⟨⟨i, j⟩, hij, heq⟩ | ⟨h, _⟩)
      · cases heq; exact (SAdj_inl_inl t i j).mpr hij
      · exact h
  have hdisj : Disjoint outerDir (innerDirEdges t) := Finset.disjoint_left.mpr fun p ho hi => by
    rcases Finset.mem_image.mp ho with ⟨⟨i, j⟩, _, rfl⟩
    rcases (Finset.mem_filter.mp hi).2.2 with h | h <;> simp at h
  have houter : outerDir.card = 6 := by
    rw [Finset.card_image_of_injective _ (Sum.inl_injective.prodMap Sum.inl_injective)]
    decide
  have htot : 2 * (stackedGraph t).edgeFinset.card = 6 * t.size + 6 := by
    rw [← hsum, hdeg, hpart, Finset.card_union_of_disjoint hdisj, houter, card_innerDirEdges t]
    omega
  have hncard : (stackedGraph t).edgeSet.ncard = (stackedGraph t).edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  omega

noncomputable def stackedGraphEquivFin (t : TTree) : (stackedGraph t) ≃g (stackedGraphFin t) where
  toEquiv := vEquivFin t
  map_rel_iff' := by
    intro u v
    simp only [stackedGraphFin, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, a, b, hab, ha, hb⟩
      rw [← (vEquivFin t).injective ha, ← (vEquivFin t).injective hb]
      exact hab
    · intro h
      exact ⟨(vEquivFin t).injective.ne h.ne, u, v, h, rfl, rfl⟩

lemma stackedGraphFin_edge_card (t : TTree) :
    (stackedGraphFin t).edgeSet.ncard = 3 * (t.size + 3) - 6 := by
  rw [← Set.ncard_congr' (stackedGraphEquivFin t).mapEdgeSet, stackedGraph_edge_card t]
  omega

/-! ### Section 3: Three-connectivity and interior connectivity -/

lemma reach_outer : ∀ (t : TTree) (S : Finset (V t)), S.card ≤ 2 →
    ∀ (x : V t) (hx : x ∉ S),
      ∃ (i : Fin 3) (hi : Sum.inl i ∉ S),
        ((stackedGraph t).induce (S : Set (V t))ᶜ).Reachable ⟨x, hx⟩ ⟨Sum.inl i, hi⟩ := by
  intro t
  induction t with
  | leaf =>
    intro S _ x hx
    rcases x with i | y
    · exact ⟨i, hx, SimpleGraph.Reachable.refl _⟩
    · exact Empty.elim y
  | node t1 t2 t3 ih1 ih2 ih3 =>
    intro S hS x hx
    have exists_outer : ∃ i : Fin 3, Sum.inl i ∉ S := by
      by_contra h
      push Not at h
      have hsub : (Finset.univ : Finset (Fin 3)).image (Sum.inl (β := IVert (.node t1 t2 t3))) ⊆ S := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
        exact h i
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin] at hc
      omega
    have root_reach : ∀ hr : vRoot (t1 := t1) (t2 := t2) (t3 := t3) ∉ S,
        ∃ (i : Fin 3) (hi : Sum.inl i ∉ S),
          ((stackedGraph (.node t1 t2 t3)).induce (S : Set _)ᶜ).Reachable ⟨vRoot, hr⟩ ⟨Sum.inl i, hi⟩ := by
      intro hr
      obtain ⟨i, hi⟩ := exists_outer
      refine ⟨i, hi, SimpleGraph.Adj.reachable ?_⟩
      change SAdj (.node t1 t2 t3) vRoot (Sum.inl i)
      simp [SAdj]
    rcases x with i | (⟨⟩ | y | (y | y))
    · exact ⟨i, hx, SimpleGraph.Reachable.refl _⟩
    · exact root_reach hx
    · let S1 : Finset (V t1) := Finset.univ.filter fun u => emb1 (t2 := t2) (t3 := t3) u ∈ S
      have hS1 : S1.card ≤ 2 := by
        have hsub : S1.image (emb1 (t2 := t2) (t3 := t3)) ⊆ S := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
          exact (Finset.mem_filter.mp hu).2
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ emb1_injective] at hc
        omega
      have hy : Sum.inr y ∉ S1 := fun hm => hx (Finset.mem_filter.mp hm).2
      obtain ⟨j, hj, hreach⟩ := ih1 S1 hS1 (Sum.inr y) hy
      have hj' : emb1 (t2 := t2) (t3 := t3) (Sum.inl j) ∉ S := fun hm =>
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      have hmap : ((stackedGraph (.node t1 t2 t3)).induce (S : Set _)ᶜ).Reachable
          ⟨vIn1 y, hx⟩ ⟨emb1 (Sum.inl j), hj'⟩ := by
        let f : ((stackedGraph t1).induce (S1 : Set _)ᶜ) →g
            ((stackedGraph (.node t1 t2 t3)).induce (S : Set _)ᶜ) :=
          { toFun := fun u => ⟨emb1 u.1, fun hm => u.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩
            map_rel' := fun {a b} hab => (emb1_adj a.1 b.1).mpr hab }
        exact hreach.map f
      fin_cases j
      · exact ⟨0, hj', hmap⟩
      · exact ⟨1, hj', hmap⟩
      · obtain ⟨k, hk, hrk⟩ := root_reach hj'
        exact ⟨k, hk, hmap.trans hrk⟩
    · let S2 : Finset (V t2) := Finset.univ.filter fun u => emb2 (t1 := t1) (t3 := t3) u ∈ S
      have hS2 : S2.card ≤ 2 := by
        have hsub : S2.image (emb2 (t1 := t1) (t3 := t3)) ⊆ S := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
          exact (Finset.mem_filter.mp hu).2
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ emb2_injective] at hc
        omega
      have hy : Sum.inr y ∉ S2 := fun hm => hx (Finset.mem_filter.mp hm).2
      obtain ⟨j, hj, hreach⟩ := ih2 S2 hS2 (Sum.inr y) hy
      have hj' : emb2 (t1 := t1) (t3 := t3) (Sum.inl j) ∉ S := fun hm =>
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      have hmap : ((stackedGraph (.node t1 t2 t3)).induce (S : Set _)ᶜ).Reachable
          ⟨vIn2 y, hx⟩ ⟨emb2 (Sum.inl j), hj'⟩ := by
        let f : ((stackedGraph t2).induce (S2 : Set _)ᶜ) →g
            ((stackedGraph (.node t1 t2 t3)).induce (S : Set _)ᶜ) :=
          { toFun := fun u => ⟨emb2 u.1, fun hm => u.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩
            map_rel' := fun {a b} hab => (emb2_adj a.1 b.1).mpr hab }
        exact hreach.map f
      fin_cases j
      · exact ⟨1, hj', hmap⟩
      · exact ⟨2, hj', hmap⟩
      · obtain ⟨k, hk, hrk⟩ := root_reach hj'
        exact ⟨k, hk, hmap.trans hrk⟩
    · let S3 : Finset (V t3) := Finset.univ.filter fun u => emb3 (t1 := t1) (t2 := t2) u ∈ S
      have hS3 : S3.card ≤ 2 := by
        have hsub : S3.image (emb3 (t1 := t1) (t2 := t2)) ⊆ S := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
          exact (Finset.mem_filter.mp hu).2
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ emb3_injective] at hc
        omega
      have hy : Sum.inr y ∉ S3 := fun hm => hx (Finset.mem_filter.mp hm).2
      obtain ⟨j, hj, hreach⟩ := ih3 S3 hS3 (Sum.inr y) hy
      have hj' : emb3 (t1 := t1) (t2 := t2) (Sum.inl j) ∉ S := fun hm =>
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      have hmap : ((stackedGraph (.node t1 t2 t3)).induce (S : Set _)ᶜ).Reachable
          ⟨vIn3 y, hx⟩ ⟨emb3 (Sum.inl j), hj'⟩ := by
        let f : ((stackedGraph t3).induce (S3 : Set _)ᶜ) →g
            ((stackedGraph (.node t1 t2 t3)).induce (S : Set _)ᶜ) :=
          { toFun := fun u => ⟨emb3 u.1, fun hm => u.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩
            map_rel' := fun {a b} hab => (emb3_adj a.1 b.1).mpr hab }
        exact hreach.map f
      fin_cases j
      · exact ⟨2, hj', hmap⟩
      · exact ⟨0, hj', hmap⟩
      · obtain ⟨k, hk, hrk⟩ := root_reach hj'
        exact ⟨k, hk, hmap.trans hrk⟩

lemma stackedGraph_threeConnected (t : TTree) (ht : 1 ≤ t.size)
    (S : Finset (V t)) (hS : S.card < 3) :
    ((stackedGraph t).induce (S : Set (V t))ᶜ).Connected := by
  have hne : Nonempty ((S : Set (V t))ᶜ : Set (V t)) := by
    have hc : S.card < Fintype.card (V t) := by rw [card_V]; omega
    obtain ⟨v, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := S) (t := Finset.univ) (by simpa using hc)
    exact ⟨⟨v, hv.2⟩⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨i, hi, hu⟩ := reach_outer t S (by omega) u.1 u.2
  obtain ⟨j, hj, hv⟩ := reach_outer t S (by omega) v.1 v.2
  by_cases hij : i = j
  · subst hij
    exact hu.trans hv.symm
  · have hadj : ((stackedGraph t).induce (S : Set (V t))ᶜ).Adj ⟨Sum.inl i, hi⟩ ⟨Sum.inl j, hj⟩ :=
      (SAdj_inl_inl t i j).mpr hij
    exact (hu.trans hadj.reachable).trans hv.symm

def outerTri (t : TTree) : Finset (V t) := {Sum.inl 0, Sum.inl 1, Sum.inl 2}

lemma card_outerTri (t : TTree) : (outerTri t).card = 3 := by
  simp [outerTri]

lemma mem_outerTri_iff (t : TTree) (v : V t) : v ∈ outerTri t ↔ v.isLeft := by
  rcases v with i | x
  · fin_cases i <;> simp [outerTri]
  · simp [outerTri]

lemma inr_notMem_outerTri (t : TTree) (x : IVert t) : (Sum.inr x : V t) ∉ (outerTri t : Set (V t)) := by
  rw [Finset.mem_coe, mem_outerTri_iff]; simp

lemma interior_reach_root : ∀ (t1 t2 t3 : TTree) (x : IVert (.node t1 t2 t3)),
    ((stackedGraph (.node t1 t2 t3)).induce ((outerTri (.node t1 t2 t3) : Set (V (.node t1 t2 t3)))ᶜ)).Reachable
      ⟨Sum.inr x, inr_notMem_outerTri (.node t1 t2 t3) x⟩
      ⟨vRoot, inr_notMem_outerTri (.node t1 t2 t3) (Sum.inl ())⟩ := by
  intro t1 t2 t3
  have aux : ∀ (t : TTree), ∀ (u v : IVert t),
      ((stackedGraph t).induce ((outerTri t : Set (V t))ᶜ)).Reachable
        ⟨Sum.inr u, inr_notMem_outerTri t u⟩
        ⟨Sum.inr v, inr_notMem_outerTri t v⟩ := by
    intro t
    induction t with
    | leaf => intro u; exact Empty.elim u
    | node a b c iha ihb ihc =>
      have toRoot : ∀ x : IVert (.node a b c),
          ((stackedGraph (.node a b c)).induce ((outerTri (.node a b c) : Set (V (.node a b c)))ᶜ)).Reachable
            ⟨Sum.inr x, inr_notMem_outerTri (.node a b c) x⟩
            ⟨vRoot, inr_notMem_outerTri (.node a b c) (Sum.inl ())⟩ := by
        intro x
        rcases x with ⟨⟩ | (x | (x | x))
        · exact SimpleGraph.Reachable.refl _
        · cases a with
          | leaf => exact Empty.elim x
          | node a1 a2 a3 =>
            have h1 := iha x (Sum.inl ())
            let f : ((stackedGraph (.node a1 a2 a3)).induce ((outerTri (.node a1 a2 a3) : Set (V (.node a1 a2 a3)))ᶜ)) →g
                ((stackedGraph (.node (.node a1 a2 a3) b c)).induce ((outerTri (.node (.node a1 a2 a3) b c) : Set (V (.node (.node a1 a2 a3) b c)))ᶜ)) :=
              { toFun := fun z => ⟨emb1 z.1, by
                  rcases z with ⟨w, hw⟩
                  rcases w with i | y
                  · exfalso; exact hw ((mem_outerTri_iff _ _).mpr rfl)
                  · exact inr_notMem_outerTri (.node (.node a1 a2 a3) b c) (Sum.inr (Sum.inl y))⟩
                map_rel' := fun {p q} hpq => (emb1_adj p.1 q.1).mpr hpq }
            have h2 := h1.map f
            have hadj : ((stackedGraph (.node (.node a1 a2 a3) b c)).induce ((outerTri (.node (.node a1 a2 a3) b c) : Set (V (.node (.node a1 a2 a3) b c)))ᶜ)).Adj
                ⟨vIn1 (Sum.inl ()), inr_notMem_outerTri (.node (.node a1 a2 a3) b c) (Sum.inr (Sum.inl (Sum.inl ())))⟩
                ⟨vRoot, inr_notMem_outerTri (.node (.node a1 a2 a3) b c) (Sum.inl ())⟩ := by
              change SAdj (.node (.node a1 a2 a3) b c) (vIn1 (Sum.inl ())) vRoot
              simp [SAdj]
            exact h2.trans hadj.reachable
        · cases b with
          | leaf => exact Empty.elim x
          | node b1 b2 b3 =>
            have h1 := ihb x (Sum.inl ())
            let f : ((stackedGraph (.node b1 b2 b3)).induce ((outerTri (.node b1 b2 b3) : Set (V (.node b1 b2 b3)))ᶜ)) →g
                ((stackedGraph (.node a (.node b1 b2 b3) c)).induce ((outerTri (.node a (.node b1 b2 b3) c) : Set (V (.node a (.node b1 b2 b3) c)))ᶜ)) :=
              { toFun := fun z => ⟨emb2 z.1, by
                  rcases z with ⟨w, hw⟩
                  rcases w with i | y
                  · exfalso; exact hw ((mem_outerTri_iff _ _).mpr rfl)
                  · exact inr_notMem_outerTri (.node a (.node b1 b2 b3) c) (Sum.inr (Sum.inr (Sum.inl y)))⟩
                map_rel' := fun {p q} hpq => (emb2_adj p.1 q.1).mpr hpq }
            have h2 := h1.map f
            have hadj : ((stackedGraph (.node a (.node b1 b2 b3) c)).induce ((outerTri (.node a (.node b1 b2 b3) c) : Set (V (.node a (.node b1 b2 b3) c)))ᶜ)).Adj
                ⟨vIn2 (Sum.inl ()), inr_notMem_outerTri (.node a (.node b1 b2 b3) c) (Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))⟩
                ⟨vRoot, inr_notMem_outerTri (.node a (.node b1 b2 b3) c) (Sum.inl ())⟩ := by
              change SAdj (.node a (.node b1 b2 b3) c) (vIn2 (Sum.inl ())) vRoot
              simp [SAdj]
            exact h2.trans hadj.reachable
        · cases c with
          | leaf => exact Empty.elim x
          | node c1 c2 c3 =>
            have h1 := ihc x (Sum.inl ())
            let f : ((stackedGraph (.node c1 c2 c3)).induce ((outerTri (.node c1 c2 c3) : Set (V (.node c1 c2 c3)))ᶜ)) →g
                ((stackedGraph (.node a b (.node c1 c2 c3))).induce ((outerTri (.node a b (.node c1 c2 c3)) : Set (V (.node a b (.node c1 c2 c3))))ᶜ)) :=
              { toFun := fun z => ⟨emb3 z.1, by
                  rcases z with ⟨w, hw⟩
                  rcases w with i | y
                  · exfalso; exact hw ((mem_outerTri_iff _ _).mpr rfl)
                  · exact inr_notMem_outerTri (.node a b (.node c1 c2 c3)) (Sum.inr (Sum.inr (Sum.inr y)))⟩
                map_rel' := fun {p q} hpq => (emb3_adj p.1 q.1).mpr hpq }
            have h2 := h1.map f
            have hadj : ((stackedGraph (.node a b (.node c1 c2 c3))).induce ((outerTri (.node a b (.node c1 c2 c3)) : Set (V (.node a b (.node c1 c2 c3))))ᶜ)).Adj
                ⟨vIn3 (Sum.inl ()), inr_notMem_outerTri (.node a b (.node c1 c2 c3)) (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))⟩
                ⟨vRoot, inr_notMem_outerTri (.node a b (.node c1 c2 c3)) (Sum.inl ())⟩ := by
              change SAdj (.node a b (.node c1 c2 c3)) (vIn3 (Sum.inl ())) vRoot
              simp [SAdj]
            exact h2.trans hadj.reachable
      intro u v
      exact (toRoot u).trans (toRoot v).symm
  intro x
  exact aux (.node t1 t2 t3) x (Sum.inl ())

/-! ### Section 4: Non-separating triangles count <= 2 * t.size + 2 -/

def IsNSTriangle (t : TTree) (T : Finset (V t)) : Prop :=
  T.card = 3 ∧ (stackedGraph t).IsClique (T : Set (V t)) ∧
    ((stackedGraph t).induce (T : Set (V t))ᶜ).Connected

lemma outerTri_isNSTriangle (t : TTree) (ht : 1 ≤ t.size) :
    IsNSTriangle t (outerTri t) := by
  cases t with
  | leaf => simp [TTree.size] at ht
  | node t1 t2 t3 =>
    refine ⟨card_outerTri _, ?_, ?_⟩
    · intro u hu v hv huv
      rw [Finset.mem_coe, mem_outerTri_iff] at hu hv
      rcases u with i | x; swap; simp at hu
      rcases v with j | y; swap; simp at hv
      exact (SAdj_inl_inl _ i j).mpr (fun h => huv (congrArg Sum.inl h))
    · have : Nonempty (((outerTri (.node t1 t2 t3) : Set (V (.node t1 t2 t3)))ᶜ) : Set (V (.node t1 t2 t3))) :=
        ⟨⟨vRoot, inr_notMem_outerTri (.node t1 t2 t3) (Sum.inl ())⟩⟩
      refine ⟨fun u v => ?_⟩
      rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
      rcases u with i | x
      · exfalso; exact hu ((mem_outerTri_iff _ _).mpr rfl)
      rcases v with j | y
      · exfalso; exact hv ((mem_outerTri_iff _ _).mpr rfl)
      exact (interior_reach_root t1 t2 t3 x).trans (interior_reach_root t1 t2 t3 y).symm

lemma emb1_outerTri_not_isNSTriangle (t1 t2 t3 : TTree) (ht1 : 1 ≤ t1.size) :
    ¬ IsNSTriangle (.node t1 t2 t3) ((outerTri t1).image emb1) := by
  cases t1 with
  | leaf => simp [TTree.size] at ht1
  | node a b c =>
    intro hns
    let T : Finset (V (.node (.node a b c) t2 t3)) := (outerTri (.node a b c)).image emb1
    have hTmem : ∀ v, v ∈ T ↔ v = Sum.inl 0 ∨ v = Sum.inl 1 ∨ v = vRoot := by
      intro v
      simp only [T, outerTri, Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton, emb1]
    have hstart : vIn1 (t1 := .node a b c) (t2 := t2) (t3 := t3) (Sum.inl ()) ∉ (T : Set (V (.node (.node a b c) t2 t3))) := by
      rw [Finset.mem_coe, hTmem]
      rintro (h | h | h) <;> cases h
    have hend : (Sum.inl 2 : V (.node (.node a b c) t2 t3)) ∉ (T : Set (V (.node (.node a b c) t2 t3))) := by
      rw [Finset.mem_coe, hTmem]
      rintro (h | h | h)
      · cases h
      · cases h
      · cases h
    obtain ⟨w⟩ := hns.2.2.preconnected ⟨vIn1 (Sum.inl ()), hstart⟩ ⟨Sum.inl 2, hend⟩
    have stay : ∀ {u v : ((T : Set (V (.node (.node a b c) t2 t3)))ᶜ : Set _)},
        ((stackedGraph (.node (.node a b c) t2 t3)).induce ((T : Set (V (.node (.node a b c) t2 t3)))ᶜ)).Walk u v →
        (∃ x, u.1 = vIn1 x) → ∃ y, v.1 = vIn1 y := by
      intro u v w
      induction w with
      | nil => exact id
      | @cons u m v hadj _ ih =>
        rintro ⟨x, hx⟩
        apply ih
        have hstep : SAdj (.node (.node a b c) t2 t3) (vIn1 x) m.1 := by
          change SAdj (.node (.node a b c) t2 t3) u.1 m.1 at hadj
          rwa [← hx]
        obtain ⟨z, hz, _⟩ := vIn1_adj_mem_range_emb1 x m.1 hstep
        rcases z with i | y
        · exfalso
          have hmem : emb1 (t2 := t2) (t3 := t3) (Sum.inl i) ∈ T := by
            fin_cases i <;> rw [hTmem] <;> simp [emb1]
          exact m.2 (hz ▸ hmem)
        · exact ⟨y, hz.symm⟩
    obtain ⟨y, hy⟩ := stay w ⟨Sum.inl (), rfl⟩
    cases hy

lemma emb2_outerTri_not_isNSTriangle (t1 t2 t3 : TTree) (ht2 : 1 ≤ t2.size) :
    ¬ IsNSTriangle (.node t1 t2 t3) ((outerTri t2).image emb2) := by
  cases t2 with
  | leaf => simp [TTree.size] at ht2
  | node a b c =>
    intro hns
    let T : Finset (V (.node t1 (.node a b c) t3)) := (outerTri (.node a b c)).image emb2
    have hTmem : ∀ v, v ∈ T ↔ v = Sum.inl 1 ∨ v = Sum.inl 2 ∨ v = vRoot := by
      intro v
      simp only [T, outerTri, Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton, emb2]
    have hstart : vIn2 (t1 := t1) (t2 := .node a b c) (t3 := t3) (Sum.inl ()) ∉ (T : Set (V (.node t1 (.node a b c) t3))) := by
      rw [Finset.mem_coe, hTmem]
      rintro (h | h | h) <;> cases h
    have hend : (Sum.inl 0 : V (.node t1 (.node a b c) t3)) ∉ (T : Set (V (.node t1 (.node a b c) t3))) := by
      rw [Finset.mem_coe, hTmem]
      rintro (h | h | h)
      · cases h
      · cases h
      · cases h
    obtain ⟨w⟩ := hns.2.2.preconnected ⟨vIn2 (Sum.inl ()), hstart⟩ ⟨Sum.inl 0, hend⟩
    have stay : ∀ {u v : ((T : Set (V (.node t1 (.node a b c) t3)))ᶜ : Set _)},
        ((stackedGraph (.node t1 (.node a b c) t3)).induce ((T : Set (V (.node t1 (.node a b c) t3)))ᶜ)).Walk u v →
        (∃ x, u.1 = vIn2 x) → ∃ y, v.1 = vIn2 y := by
      intro u v w
      induction w with
      | nil => exact id
      | @cons u m v hadj _ ih =>
        rintro ⟨x, hx⟩
        apply ih
        have hstep : SAdj (.node t1 (.node a b c) t3) (vIn2 x) m.1 := by
          change SAdj (.node t1 (.node a b c) t3) u.1 m.1 at hadj
          rwa [← hx]
        obtain ⟨z, hz, _⟩ := vIn2_adj_mem_range_emb2 x m.1 hstep
        rcases z with i | y
        · exfalso
          have hmem : emb2 (t1 := t1) (t3 := t3) (Sum.inl i) ∈ T := by
            fin_cases i <;> rw [hTmem] <;> simp [emb2]
          exact m.2 (hz ▸ hmem)
        · exact ⟨y, hz.symm⟩
    obtain ⟨y, hy⟩ := stay w ⟨Sum.inl (), rfl⟩
    cases hy

lemma emb3_outerTri_not_isNSTriangle (t1 t2 t3 : TTree) (ht3 : 1 ≤ t3.size) :
    ¬ IsNSTriangle (.node t1 t2 t3) ((outerTri t3).image emb3) := by
  cases t3 with
  | leaf => simp [TTree.size] at ht3
  | node a b c =>
    intro hns
    let T : Finset (V (.node t1 t2 (.node a b c))) := (outerTri (.node a b c)).image emb3
    have hTmem : ∀ v, v ∈ T ↔ v = Sum.inl 2 ∨ v = Sum.inl 0 ∨ v = vRoot := by
      intro v
      simp only [T, outerTri, Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton, emb3]
    have hstart : vIn3 (t1 := t1) (t2 := t2) (t3 := .node a b c) (Sum.inl ()) ∉ (T : Set (V (.node t1 t2 (.node a b c)))) := by
      rw [Finset.mem_coe, hTmem]
      rintro (h | h | h) <;> cases h
    have hend : (Sum.inl 1 : V (.node t1 t2 (.node a b c))) ∉ (T : Set (V (.node t1 t2 (.node a b c)))) := by
      rw [Finset.mem_coe, hTmem]
      rintro (h | h | h)
      · cases h
      · cases h
      · cases h
    obtain ⟨w⟩ := hns.2.2.preconnected ⟨vIn3 (Sum.inl ()), hstart⟩ ⟨Sum.inl 1, hend⟩
    have stay : ∀ {u v : ((T : Set (V (.node t1 t2 (.node a b c))))ᶜ : Set _)},
        ((stackedGraph (.node t1 t2 (.node a b c))).induce ((T : Set (V (.node t1 t2 (.node a b c))))ᶜ)).Walk u v →
        (∃ x, u.1 = vIn3 x) → ∃ y, v.1 = vIn3 y := by
      intro u v w
      induction w with
      | nil => exact id
      | @cons u m v hadj _ ih =>
        rintro ⟨x, hx⟩
        apply ih
        have hstep : SAdj (.node t1 t2 (.node a b c)) (vIn3 x) m.1 := by
          change SAdj (.node t1 t2 (.node a b c)) u.1 m.1 at hadj
          rwa [← hx]
        obtain ⟨z, hz, _⟩ := vIn3_adj_mem_range_emb3 x m.1 hstep
        rcases z with i | y
        · exfalso
          have hmem : emb3 (t1 := t1) (t2 := t2) (Sum.inl i) ∈ T := by
            fin_cases i <;> rw [hTmem] <;> simp [emb3]
          exact m.2 (hz ▸ hmem)
        · exact ⟨y, hz.symm⟩
    obtain ⟨y, hy⟩ := stay w ⟨Sum.inl (), rfl⟩
    cases hy

lemma isNSTriangle_pullback_generic {t t' : TTree} (emb : V t' → V t)
    (hinj : Function.Injective emb)
    (hadj : ∀ u v, SAdj t (emb u) (emb v) ↔ SAdj t' u v)
    (hint : ∀ (x : IVert t') (w : V t), SAdj t (emb (Sum.inr x)) w →
      ∃ y : V t', emb y = w ∧ SAdj t' (Sum.inr x) y)
    (ht' : 1 ≤ t'.size) (T' : Finset (V t'))
    (hns : IsNSTriangle t (T'.image emb)) :
    IsNSTriangle t' T' := by
  have hcard : T'.card = 3 := by
    have := hns.1
    rwa [Finset.card_image_of_injective _ hinj] at this
  have hclq : (stackedGraph t').IsClique (T' : Set (V t')) := by
    intro u hu v hv huv
    have := hns.2.1 (Finset.mem_image_of_mem emb hu) (Finset.mem_image_of_mem emb hv)
      (fun h => huv (hinj h))
    exact (hadj u v).mp this
  refine ⟨hcard, hclq, ?_⟩
  have hne : Nonempty ((T' : Set (V t'))ᶜ : Set (V t')) := by
    have hc : T'.card < Fintype.card (V t') := by rw [card_V, hcard]; omega
    obtain ⟨v, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := T') (t := Finset.univ) (by simpa using hc)
    exact ⟨⟨v, hv.2⟩⟩
  refine ⟨fun u v => ?_⟩
  by_contra hnr
  let G' := (stackedGraph t').induce (T' : Set (V t'))ᶜ
  let G := (stackedGraph t).induce ((T'.image emb : Finset (V t)) : Set (V t))ᶜ
  have exists_disj : ∃ (w other : ((T' : Set (V t'))ᶜ : Set (V t'))),
      ¬ G'.Reachable w other ∧
      ∀ (i : Fin 3) (hi : Sum.inl i ∉ T'), ¬ G'.Reachable w ⟨Sum.inl i, hi⟩ := by
    by_cases hu : ∃ (i : Fin 3) (hi : Sum.inl i ∉ T'), G'.Reachable u ⟨Sum.inl i, hi⟩
    · refine ⟨v, u, fun h => hnr h.symm, ?_⟩
      intro j hj hvj
      obtain ⟨i, hi, hui⟩ := hu
      by_cases hij : i = j
      · subst hij; exact hnr (hui.trans hvj.symm)
      · have hijAdj : G'.Adj ⟨Sum.inl i, hi⟩ ⟨Sum.inl j, hj⟩ := (SAdj_inl_inl t' i j).mpr hij
        exact hnr ((hui.trans hijAdj.reachable).trans hvj.symm)
    · push Not at hu
      exact ⟨u, v, hnr, hu⟩
  obtain ⟨w, other, hwo, hnoOuter⟩ := exists_disj
  have hw' : emb w.1 ∉ ((T'.image emb : Finset (V t)) : Set (V t)) := fun hm => by
    rw [Finset.mem_coe] at hm
    rcases Finset.mem_image.mp hm with ⟨z, hz, heq⟩
    exact w.2 (hinj heq ▸ hz)
  have ho' : emb other.1 ∉ ((T'.image emb : Finset (V t)) : Set (V t)) := fun hm => by
    rw [Finset.mem_coe] at hm
    rcases Finset.mem_image.mp hm with ⟨z, hz, heq⟩
    exact other.2 (hinj heq ▸ hz)
  obtain ⟨walk⟩ := hns.2.2.preconnected ⟨emb w.1, hw'⟩ ⟨emb other.1, ho'⟩
  have stay : ∀ {a b : (((T'.image emb : Finset (V t)) : Set (V t))ᶜ : Set (V t))},
      G.Walk a b →
      (∃ x : ((T' : Set (V t'))ᶜ : Set (V t')), emb x.1 = a.1 ∧ G'.Reachable w x) →
      ∃ y : ((T' : Set (V t'))ᶜ : Set (V t')), emb y.1 = b.1 ∧ G'.Reachable w y := by
    intro a b walk
    induction walk with
    | nil => exact id
    | @cons a m b hadjStep _ ih =>
      rintro ⟨x, hx, hwx⟩
      apply ih
      rcases x with ⟨x0, hx0⟩
      rcases x0 with i | x'
      · exfalso; exact hnoOuter i hx0 hwx
      · have hstep : SAdj t (emb (Sum.inr x')) m.1 := by
          change SAdj t a.1 m.1 at hadjStep
          rwa [← hx] at hadjStep
        obtain ⟨y0, hy0, hxy⟩ := hint x' m.1 hstep
        have hyNot : y0 ∉ T' := fun hm => m.2 (by rw [Finset.mem_coe, ← hy0]; exact Finset.mem_image_of_mem emb hm)
        exact ⟨⟨y0, hyNot⟩, hy0, hwx.trans (SimpleGraph.Adj.reachable hxy)⟩
  obtain ⟨y, hy, hwy⟩ := stay walk ⟨w, rfl, SimpleGraph.Reachable.refl _⟩
  have hyeq : y = other := Subtype.ext (hinj hy)
  exact hwo (hyeq ▸ hwy)

lemma triangle_partition (t1 t2 t3 : TTree) (T : Finset (V (.node t1 t2 t3)))
    (hcard : T.card = 3) (hclq : (stackedGraph (.node t1 t2 t3)).IsClique (T : Set _)) :
    T = outerTri (.node t1 t2 t3) ∨
    (∃ T1 : Finset (V t1), T = T1.image emb1) ∨
    (∃ T2 : Finset (V t2), T = T2.image emb2) ∨
    (∃ T3 : Finset (V t3), T = T3.image emb3) := by
  by_cases h1 : ∃ x : IVert t1, vIn1 (t2 := t2) (t3 := t3) x ∈ T
  · right; left
    obtain ⟨x, hx⟩ := h1
    have hrange : ∀ w ∈ T, ∃ y : V t1, emb1 (t2 := t2) (t3 := t3) y = w := by
      intro w hw
      by_cases heq : w = vIn1 x
      · exact ⟨Sum.inr x, heq.symm⟩
      · have hadj := hclq hx hw (Ne.symm heq)
        obtain ⟨y, hy, _⟩ := vIn1_adj_mem_range_emb1 x w hadj
        exact ⟨y, hy⟩
    refine ⟨Finset.univ.filter (fun y : V t1 => emb1 (t2 := t2) (t3 := t3) y ∈ T), ?_⟩
    ext w
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hw; obtain ⟨y, hy⟩ := hrange w hw; exact ⟨y, hy.symm ▸ hw, hy⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
  by_cases h2 : ∃ x : IVert t2, vIn2 (t1 := t1) (t3 := t3) x ∈ T
  · right; right; left
    obtain ⟨x, hx⟩ := h2
    have hrange : ∀ w ∈ T, ∃ y : V t2, emb2 (t1 := t1) (t3 := t3) y = w := by
      intro w hw
      by_cases heq : w = vIn2 x
      · exact ⟨Sum.inr x, heq.symm⟩
      · have hadj := hclq hx hw (Ne.symm heq)
        obtain ⟨y, hy, _⟩ := vIn2_adj_mem_range_emb2 x w hadj
        exact ⟨y, hy⟩
    refine ⟨Finset.univ.filter (fun y : V t2 => emb2 (t1 := t1) (t3 := t3) y ∈ T), ?_⟩
    ext w
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hw; obtain ⟨y, hy⟩ := hrange w hw; exact ⟨y, hy.symm ▸ hw, hy⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
  by_cases h3 : ∃ x : IVert t3, vIn3 (t1 := t1) (t2 := t2) x ∈ T
  · right; right; right
    obtain ⟨x, hx⟩ := h3
    have hrange : ∀ w ∈ T, ∃ y : V t3, emb3 (t1 := t1) (t2 := t2) y = w := by
      intro w hw
      by_cases heq : w = vIn3 x
      · exact ⟨Sum.inr x, heq.symm⟩
      · have hadj := hclq hx hw (Ne.symm heq)
        obtain ⟨y, hy, _⟩ := vIn3_adj_mem_range_emb3 x w hadj
        exact ⟨y, hy⟩
    refine ⟨Finset.univ.filter (fun y : V t3 => emb3 (t1 := t1) (t2 := t2) y ∈ T), ?_⟩
    ext w
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hw; obtain ⟨y, hy⟩ := hrange w hw; exact ⟨y, hy.symm ▸ hw, hy⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
  push Not at h1 h2 h3
  let K4 : Finset (V (.node t1 t2 t3)) := {Sum.inl 0, Sum.inl 1, Sum.inl 2, vRoot}
  have hsub : T ⊆ K4 := by
    intro w hw
    rcases w with i | (⟨⟩ | x | (x | x))
    · fin_cases i <;> simp [K4]
    · simp [K4]
    · exact (h1 x hw).elim
    · exact (h2 x hw).elim
    · exact (h3 x hw).elim
  have hK4card : K4.card = 4 := by simp [K4, vRoot]
  have hsdiff : (K4 \ T).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hK4card, hcard]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hsdiff
  have hzK4 : z ∈ K4 := (Finset.mem_sdiff.mp (hz ▸ Finset.mem_singleton_self z)).1
  have hTeq : T = K4.erase z := by
    ext w
    constructor
    · intro hw
      refine Finset.mem_erase.mpr ⟨?_, hsub hw⟩
      intro hzw
      have := Finset.mem_sdiff.mp (hz ▸ Finset.mem_singleton_self z)
      exact this.2 (hzw ▸ hw)
    · intro hw
      have ⟨hwz, hwK⟩ := Finset.mem_erase.mp hw
      by_contra hwT
      have hmem : w ∈ K4 \ T := Finset.mem_sdiff.mpr ⟨hwK, hwT⟩
      rw [hz, Finset.mem_singleton] at hmem
      exact hwz hmem
  simp only [K4, Finset.mem_insert, Finset.mem_singleton] at hzK4
  rcases hzK4 with rfl | rfl | rfl | rfl
  · right; right; left
    refine ⟨outerTri t2, ?_⟩
    rw [hTeq]
    ext w
    simp only [K4, outerTri, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
      Finset.image_insert, Finset.image_singleton, emb2]
    constructor
    · rintro ⟨hw0, rfl | rfl | rfl | rfl⟩
      · exact (hw0 rfl).elim
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨by simp, Or.inr (Or.inl rfl)⟩
      · exact ⟨by simp, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨by simp [vRoot], Or.inr (Or.inr (Or.inr rfl))⟩
  · right; right; right
    refine ⟨outerTri t3, ?_⟩
    rw [hTeq]
    ext w
    simp only [K4, outerTri, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
      Finset.image_insert, Finset.image_singleton, emb3]
    constructor
    · rintro ⟨hw1, rfl | rfl | rfl | rfl⟩
      · right; left; rfl
      · exact (hw1 rfl).elim
      · left; rfl
      · right; right; rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨by simp, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨by simp, Or.inl rfl⟩
      · exact ⟨by simp [vRoot], Or.inr (Or.inr (Or.inr rfl))⟩
  · right; left
    refine ⟨outerTri t1, ?_⟩
    rw [hTeq]
    ext w
    simp only [K4, outerTri, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
      Finset.image_insert, Finset.image_singleton, emb1]
    constructor
    · rintro ⟨hw2, rfl | rfl | rfl | rfl⟩
      · left; rfl
      · right; left; rfl
      · exact (hw2 rfl).elim
      · right; right; rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨by simp, Or.inl rfl⟩
      · exact ⟨by simp, Or.inr (Or.inl rfl)⟩
      · exact ⟨by simp [vRoot], Or.inr (Or.inr (Or.inr rfl))⟩
  · left
    rw [hTeq]
    ext w
    simp only [K4, outerTri, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hwr, rfl | rfl | rfl | rfl⟩
      · left; rfl
      · right; left; rfl
      · right; right; rfl
      · exact (hwr rfl).elim
    · rintro (rfl | rfl | rfl)
      · exact ⟨by simp [vRoot], Or.inl rfl⟩
      · exact ⟨by simp [vRoot], Or.inr (Or.inl rfl)⟩
      · exact ⟨by simp [vRoot], Or.inr (Or.inr (Or.inl rfl))⟩

noncomputable def nsTris (t : TTree) : Finset (Finset (V t)) :=
  Finset.univ.filter (IsNSTriangle t)

lemma child_nsTris_bound {t t' : TTree} (emb : V t' → V t)
    (hinj : Function.Injective emb)
    (hadj : ∀ u v, SAdj t (emb u) (emb v) ↔ SAdj t' u v)
    (hint : ∀ (x : IVert t') (w : V t), SAdj t (emb (Sum.inr x)) w →
      ∃ y : V t', emb y = w ∧ SAdj t' (Sum.inr x) y)
    (hnot : 1 ≤ t'.size → ¬ IsNSTriangle t ((outerTri t').image emb))
    (hih : 1 ≤ t'.size → (nsTris t').card ≤ 2 * t'.size + 2) :
    ((nsTris t).filter fun T => ∃ T' : Finset (V t'), T = T'.image emb).card ≤ 2 * t'.size + 1 := by
  cases t' with
  | leaf =>
    have hsub : ((nsTris t).filter fun T => ∃ T' : Finset (V .leaf), T = T'.image emb) ⊆
        {(outerTri .leaf).image emb} := by
      intro T hT
      rcases (Finset.mem_filter.mp hT).2 with ⟨T', rfl⟩
      have hns := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
      have hcard : T'.card = 3 := by
        have := hns.1
        rwa [Finset.card_image_of_injective _ hinj] at this
      have hT'eq : T' = outerTri .leaf := by
        apply Finset.eq_of_subset_of_card_le
        · intro u _
          rcases u with i | x
          · exact (mem_outerTri_iff _ _).mpr rfl
          · exact Empty.elim x
        · rw [hcard, card_outerTri]
      simp [hT'eq]
    exact (Finset.card_le_card hsub).trans (by simp [TTree.size])
  | node a b c =>
    have hpos : 1 ≤ (TTree.node a b c).size := by simp [TTree.size]; omega
    have hsub : ((nsTris t).filter fun T => ∃ T' : Finset (V (.node a b c)), T = T'.image emb) ⊆
        ((nsTris (.node a b c)).erase (outerTri (.node a b c))).image (Finset.image emb) := by
      intro T hT
      rcases (Finset.mem_filter.mp hT).2 with ⟨T', rfl⟩
      have hns := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
      have hne : T' ≠ outerTri (.node a b c) := fun heq => hnot hpos (heq ▸ hns)
      have hns' : IsNSTriangle (.node a b c) T' :=
        isNSTriangle_pullback_generic emb hinj hadj hint hpos T' hns
      exact Finset.mem_image_of_mem _
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hns'⟩⟩)
    have hmem : outerTri (.node a b c) ∈ nsTris (.node a b c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, outerTri_isNSTriangle _ hpos⟩
    have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem hmem] at hc
    have hposCard : 1 ≤ (nsTris (.node a b c)).card := Finset.card_pos.mpr ⟨_, hmem⟩
    have hle := hih hpos
    omega

lemma nsTris_card_le : ∀ (t : TTree), 1 ≤ t.size → (nsTris t).card ≤ 2 * t.size + 2 := by
  intro t
  induction t with
  | leaf => intro h; simp [TTree.size] at h
  | node t1 t2 t3 ih1 ih2 ih3 =>
    intro _
    let S1 := (nsTris (.node t1 t2 t3)).filter fun T => ∃ T1 : Finset (V t1), T = T1.image emb1
    let S2 := (nsTris (.node t1 t2 t3)).filter fun T => ∃ T2 : Finset (V t2), T = T2.image emb2
    let S3 := (nsTris (.node t1 t2 t3)).filter fun T => ∃ T3 : Finset (V t3), T = T3.image emb3
    have hcov : nsTris (.node t1 t2 t3) ⊆ {outerTri (.node t1 t2 t3)} ∪ (S1 ∪ (S2 ∪ S3)) := by
      intro T hT
      have hns := (Finset.mem_filter.mp hT).2
      rcases triangle_partition t1 t2 t3 T hns.1 hns.2.1 with h0 | h1 | h2 | h3
      · simp [h0]
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, h1⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, h2⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, h3⟩)))
    have hS1 : S1.card ≤ 2 * t1.size + 1 :=
      child_nsTris_bound emb1 emb1_injective emb1_adj vIn1_adj_mem_range_emb1
        (emb1_outerTri_not_isNSTriangle t1 t2 t3) ih1
    have hS2 : S2.card ≤ 2 * t2.size + 1 :=
      child_nsTris_bound emb2 emb2_injective emb2_adj vIn2_adj_mem_range_emb2
        (emb2_outerTri_not_isNSTriangle t1 t2 t3) ih2
    have hS3 : S3.card ≤ 2 * t3.size + 1 :=
      child_nsTris_bound emb3 emb3_injective emb3_adj vIn3_adj_mem_range_emb3
        (emb3_outerTri_not_isNSTriangle t1 t2 t3) ih3
    have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have hle2 := Finset.card_union_le S1 (S2 ∪ S3)
    have hle3 := Finset.card_union_le S2 S3
    simp only [Finset.card_singleton, TTree.size] at hle ⊢
    omega

noncomputable def nsTriples (t : TTree) : Finset (V t × V t × V t) :=
  Finset.univ.filter fun p =>
    p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧ IsNSTriangle t {p.1, p.2.1, p.2.2}

lemma nsTriples_card_le (t : TTree) (ht : 1 ≤ t.size) :
    (nsTriples t).card ≤ 12 * (t.size + 1) := by
  have hfiber : ∀ T ∈ nsTris t,
      ((nsTriples t).filter fun p => ({p.1, p.2.1, p.2.2} : Finset (V t)) = T).card ≤ 6 := by
    intro T hT
    have hcard : T.card = 3 := (Finset.mem_filter.mp hT).2.1
    let e : T ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])
    let distFin3 : Finset (Fin 3 × Fin 3 × Fin 3) :=
      Finset.univ.filter fun q => q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2
    have hdist : distFin3.card = 6 := by decide
    let F := (nsTriples t).filter fun p => ({p.1, p.2.1, p.2.2} : Finset (V t)) = T
    change F.card ≤ 6
    have hle : F.card ≤ distFin3.card := by
      refine Finset.card_le_card_of_injOn
        (fun p => if h : p.1 ∈ T ∧ p.2.1 ∈ T ∧ p.2.2 ∈ T then
          (e ⟨p.1, h.1⟩, e ⟨p.2.1, h.2.1⟩, e ⟨p.2.2, h.2.2⟩) else (0, 0, 0)) ?_ ?_
      · intro p hp
        dsimp only
        have hp1 := Finset.mem_filter.mp hp
        have hp2 := (Finset.mem_filter.mp hp1.1).2
        have hmem : p.1 ∈ T ∧ p.2.1 ∈ T ∧ p.2.2 ∈ T := by
          rw [← hp1.2]; simp
        rw [dif_pos hmem]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
        · intro he; exact hp2.1 (congrArg Subtype.val (e.injective he))
        · intro he; exact hp2.2.1 (congrArg Subtype.val (e.injective he))
        · intro he; exact hp2.2.2.1 (congrArg Subtype.val (e.injective he))
      · intro p hp q hq heq
        dsimp only at heq
        have hm1 : p.1 ∈ T ∧ p.2.1 ∈ T ∧ p.2.2 ∈ T := by rw [← (Finset.mem_filter.mp hp).2]; simp
        have hm2 : q.1 ∈ T ∧ q.2.1 ∈ T ∧ q.2.2 ∈ T := by rw [← (Finset.mem_filter.mp hq).2]; simp
        rw [dif_pos hm1, dif_pos hm2] at heq
        simp only [Prod.mk.injEq] at heq
        have h1 : p.1 = q.1 := congrArg Subtype.val (e.injective heq.1)
        have h2 : p.2.1 = q.2.1 := congrArg Subtype.val (e.injective heq.2.1)
        have h3 : p.2.2 = q.2.2 := congrArg Subtype.val (e.injective heq.2.2)
        rcases p with ⟨a, b, c⟩; rcases q with ⟨a', b', c'⟩
        simp only at h1 h2 h3
        subst h1; subst h2; subst h3; rfl
    omega
  have hmaps : ∀ p ∈ nsTriples t, ({p.1, p.2.1, p.2.2} : Finset (V t)) ∈ nsTris t := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2.2.2⟩
  have htot := Finset.card_le_mul_card_image (nsTriples t) 6
    (f := fun p : V t × V t × V t => ({p.1, p.2.1, p.2.2} : Finset (V t)))
    (fun T hT => by
      rcases Finset.mem_image.mp hT with ⟨p, hp, rfl⟩
      exact hfiber _ (hmaps p hp))
  have himg : (nsTriples t).image (fun p => ({p.1, p.2.1, p.2.2} : Finset (V t))) ⊆ nsTris t := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨p, hp, rfl⟩
    exact hmaps p hp
  have hle1 := htot.trans (Nat.mul_le_mul_left 6 (Finset.card_le_card himg))
  have hle2 := nsTris_card_le t ht
  omega

/-! ### Section 5: Tree reconstruction from graph isomorphism fixing outer triangle -/

lemma only_vRoot_adj_all_outer (t1 t2 t3 : TTree) (v : V (.node t1 t2 t3))
    (h0 : SAdj (.node t1 t2 t3) v (Sum.inl 0))
    (h1 : SAdj (.node t1 t2 t3) v (Sum.inl 1))
    (h2 : SAdj (.node t1 t2 t3) v (Sum.inl 2)) :
    v = vRoot := by
  rcases v with i | (⟨⟩ | x | (x | x))
  · fin_cases i
    · simp [SAdj] at h0
    · simp [SAdj] at h1
    · simp [SAdj] at h2
  · rfl
  · simp [SAdj] at h2
  · simp [SAdj] at h0
  · simp [SAdj] at h1

def remSet (t1 t2 t3 : TTree) : Set (V (.node t1 t2 t3)) :=
  {v | v ≠ Sum.inl 0 ∧ v ≠ Sum.inl 1 ∧ v ≠ Sum.inl 2 ∧ v ≠ vRoot}

lemma vIn1_mem_remSet {t1 t2 t3 : TTree} (x : IVert t1) :
    vIn1 (t2 := t2) (t3 := t3) x ∈ remSet t1 t2 t3 :=
  ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩

lemma vIn2_mem_remSet {t1 t2 t3 : TTree} (x : IVert t2) :
    vIn2 (t1 := t1) (t3 := t3) x ∈ remSet t1 t2 t3 :=
  ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩

lemma vIn3_mem_remSet {t1 t2 t3 : TTree} (x : IVert t3) :
    vIn3 (t1 := t1) (t2 := t2) x ∈ remSet t1 t2 t3 :=
  ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩

lemma vIn1_stay_rem (t1 t2 t3 : TTree) {u v : (remSet t1 t2 t3 : Set _)}
    (w : ((stackedGraph (.node t1 t2 t3)).induce (remSet t1 t2 t3)).Walk u v)
    (hu : ∃ x, u.1 = vIn1 x) : ∃ y, v.1 = vIn1 y := by
  induction w with
  | nil => exact hu
  | @cons u m v hadj _ ih =>
    apply ih
    rcases hu with ⟨x, hx⟩
    have hstep : SAdj (.node t1 t2 t3) (vIn1 x) m.1 := by
      change SAdj (.node t1 t2 t3) u.1 m.1 at hadj
      rwa [← hx]
    obtain ⟨z, hz, _⟩ := vIn1_adj_mem_range_emb1 x m.1 hstep
    rcases z with i | y
    · exfalso
      fin_cases i
      · exact m.2.1 (hz.symm)
      · exact m.2.2.1 (hz.symm)
      · exact m.2.2.2.2 (hz.symm)
    · exact ⟨y, hz.symm⟩

lemma vIn2_reach_adj_inl2 (t1 t2 t3 : TTree) (x : IVert t2) :
    ∃ (z : (remSet t1 t2 t3 : Set _)),
      ((stackedGraph (.node t1 t2 t3)).induce (remSet t1 t2 t3)).Reachable
        ⟨vIn2 x, vIn2_mem_remSet x⟩ z ∧
      SAdj (.node t1 t2 t3) z.1 (Sum.inl 2) := by
  cases t2 with
  | leaf => exact Empty.elim x
  | node a b c =>
    have hreach := interior_reach_root a b c x
    let f : ((stackedGraph (.node a b c)).induce ((outerTri (.node a b c) : Set (V (.node a b c)))ᶜ)) →g
        ((stackedGraph (.node t1 (.node a b c) t3)).induce (remSet t1 (.node a b c) t3)) :=
      { toFun := fun u => ⟨emb2 u.1, by
          rcases u with ⟨w, hw⟩
          rcases w with i | y
          · exfalso; exact hw ((mem_outerTri_iff _ _).mpr rfl)
          · exact vIn2_mem_remSet y⟩
        map_rel' := fun {p q} hpq => (emb2_adj p.1 q.1).mpr hpq }
    refine ⟨⟨vIn2 (Sum.inl ()), vIn2_mem_remSet (t1 := t1) (t2 := .node a b c) (t3 := t3) (Sum.inl ())⟩, hreach.map f, ?_⟩
    change SAdj (.node t1 (.node a b c) t3) (vIn2 (Sum.inl ())) (Sum.inl 2)
    trivial

lemma vIn3_reach_adj_inl2 (t1 t2 t3 : TTree) (x : IVert t3) :
    ∃ (z : (remSet t1 t2 t3 : Set _)),
      ((stackedGraph (.node t1 t2 t3)).induce (remSet t1 t2 t3)).Reachable
        ⟨vIn3 x, vIn3_mem_remSet x⟩ z ∧
      SAdj (.node t1 t2 t3) z.1 (Sum.inl 2) := by
  cases t3 with
  | leaf => exact Empty.elim x
  | node a b c =>
    have hreach := interior_reach_root a b c x
    let f : ((stackedGraph (.node a b c)).induce ((outerTri (.node a b c) : Set (V (.node a b c)))ᶜ)) →g
        ((stackedGraph (.node t1 t2 (.node a b c))).induce (remSet t1 t2 (.node a b c))) :=
      { toFun := fun u => ⟨emb3 u.1, by
          rcases u with ⟨w, hw⟩
          rcases w with i | y
          · exfalso; exact hw ((mem_outerTri_iff _ _).mpr rfl)
          · exact vIn3_mem_remSet y⟩
        map_rel' := fun {p q} hpq => (emb3_adj p.1 q.1).mpr hpq }
    refine ⟨⟨vIn3 (Sum.inl ()), vIn3_mem_remSet (t1 := t1) (t2 := t2) (t3 := .node a b c) (Sum.inl ())⟩, hreach.map f, ?_⟩
    change SAdj (.node t1 t2 (.node a b c)) (vIn3 (Sum.inl ())) (Sum.inl 2)
    trivial

lemma vIn2_stay_rem (t1 t2 t3 : TTree) {u v : (remSet t1 t2 t3 : Set _)}
    (w : ((stackedGraph (.node t1 t2 t3)).induce (remSet t1 t2 t3)).Walk u v)
    (hu : ∃ x, u.1 = vIn2 x) : ∃ y, v.1 = vIn2 y := by
  induction w with
  | nil => exact hu
  | @cons u m v hadj _ ih =>
    apply ih
    rcases hu with ⟨x, hx⟩
    have hstep : SAdj (.node t1 t2 t3) (vIn2 x) m.1 := by
      change SAdj (.node t1 t2 t3) u.1 m.1 at hadj
      rwa [← hx]
    obtain ⟨z, hz, _⟩ := vIn2_adj_mem_range_emb2 x m.1 hstep
    rcases z with i | y
    · exfalso
      fin_cases i
      · exact m.2.2.1 (hz.symm)
      · exact m.2.2.2.1 (hz.symm)
      · exact m.2.2.2.2 (hz.symm)
    · exact ⟨y, hz.symm⟩

lemma vIn1_reach_adj_inl0 (t1 t2 t3 : TTree) (x : IVert t1) :
    ∃ (z : (remSet t1 t2 t3 : Set _)),
      ((stackedGraph (.node t1 t2 t3)).induce (remSet t1 t2 t3)).Reachable
        ⟨vIn1 x, vIn1_mem_remSet x⟩ z ∧
      SAdj (.node t1 t2 t3) z.1 (Sum.inl 0) := by
  cases t1 with
  | leaf => exact Empty.elim x
  | node a b c =>
    have hreach := interior_reach_root a b c x
    let f : ((stackedGraph (.node a b c)).induce ((outerTri (.node a b c) : Set (V (.node a b c)))ᶜ)) →g
        ((stackedGraph (.node (.node a b c) t2 t3)).induce (remSet (.node a b c) t2 t3)) :=
      { toFun := fun u => ⟨emb1 u.1, by
          rcases u with ⟨w, hw⟩
          rcases w with i | y
          · exfalso; exact hw ((mem_outerTri_iff _ _).mpr rfl)
          · exact vIn1_mem_remSet y⟩
        map_rel' := fun {p q} hpq => (emb1_adj p.1 q.1).mpr hpq }
    refine ⟨⟨vIn1 (Sum.inl ()), vIn1_mem_remSet (t1 := .node a b c) (t2 := t2) (t3 := t3) (Sum.inl ())⟩, hreach.map f, ?_⟩
    change SAdj (.node (.node a b c) t2 t3) (vIn1 (Sum.inl ())) (Sum.inl 0)
    trivial

lemma vIn3_reach_adj_inl0 (t1 t2 t3 : TTree) (x : IVert t3) :
    ∃ (z : (remSet t1 t2 t3 : Set _)),
      ((stackedGraph (.node t1 t2 t3)).induce (remSet t1 t2 t3)).Reachable
        ⟨vIn3 x, vIn3_mem_remSet x⟩ z ∧
      SAdj (.node t1 t2 t3) z.1 (Sum.inl 0) := by
  cases t3 with
  | leaf => exact Empty.elim x
  | node a b c =>
    have hreach := interior_reach_root a b c x
    let f : ((stackedGraph (.node a b c)).induce ((outerTri (.node a b c) : Set (V (.node a b c)))ᶜ)) →g
        ((stackedGraph (.node t1 t2 (.node a b c))).induce (remSet t1 t2 (.node a b c))) :=
      { toFun := fun u => ⟨emb3 u.1, by
          rcases u with ⟨w, hw⟩
          rcases w with i | y
          · exfalso; exact hw ((mem_outerTri_iff _ _).mpr rfl)
          · exact vIn3_mem_remSet y⟩
        map_rel' := fun {p q} hpq => (emb3_adj p.1 q.1).mpr hpq }
    refine ⟨⟨vIn3 (Sum.inl ()), vIn3_mem_remSet (t1 := t1) (t2 := t2) (t3 := .node a b c) (Sum.inl ())⟩, hreach.map f, ?_⟩
    change SAdj (.node t1 t2 (.node a b c)) (vIn3 (Sum.inl ())) (Sum.inl 0)
    trivial

lemma vIn3_stay_rem (t1 t2 t3 : TTree) {u v : (remSet t1 t2 t3 : Set _)}
    (w : ((stackedGraph (.node t1 t2 t3)).induce (remSet t1 t2 t3)).Walk u v)
    (hu : ∃ x, u.1 = vIn3 x) : ∃ y, v.1 = vIn3 y := by
  induction w with
  | nil => exact hu
  | @cons u m v hadj _ ih =>
    apply ih
    rcases hu with ⟨x, hx⟩
    have hstep : SAdj (.node t1 t2 t3) (vIn3 x) m.1 := by
      change SAdj (.node t1 t2 t3) u.1 m.1 at hadj
      rwa [← hx]
    obtain ⟨z, hz, _⟩ := vIn3_adj_mem_range_emb3 x m.1 hstep
    rcases z with i | y
    · exfalso
      fin_cases i
      · exact m.2.2.2.1 (hz.symm)
      · exact m.2.1 (hz.symm)
      · exact m.2.2.2.2 (hz.symm)
    · exact ⟨y, hz.symm⟩

lemma vIn1_reach_adj_inl1 (t1 t2 t3 : TTree) (x : IVert t1) :
    ∃ (z : (remSet t1 t2 t3 : Set _)),
      ((stackedGraph (.node t1 t2 t3)).induce (remSet t1 t2 t3)).Reachable
        ⟨vIn1 x, vIn1_mem_remSet x⟩ z ∧
      SAdj (.node t1 t2 t3) z.1 (Sum.inl 1) := by
  cases t1 with
  | leaf => exact Empty.elim x
  | node a b c =>
    have hreach := interior_reach_root a b c x
    let f : ((stackedGraph (.node a b c)).induce ((outerTri (.node a b c) : Set (V (.node a b c)))ᶜ)) →g
        ((stackedGraph (.node (.node a b c) t2 t3)).induce (remSet (.node a b c) t2 t3)) :=
      { toFun := fun u => ⟨emb1 u.1, by
          rcases u with ⟨w, hw⟩
          rcases w with i | y
          · exfalso; exact hw ((mem_outerTri_iff _ _).mpr rfl)
          · exact vIn1_mem_remSet y⟩
        map_rel' := fun {p q} hpq => (emb1_adj p.1 q.1).mpr hpq }
    refine ⟨⟨vIn1 (Sum.inl ()), vIn1_mem_remSet (t1 := .node a b c) (t2 := t2) (t3 := t3) (Sum.inl ())⟩, hreach.map f, ?_⟩
    change SAdj (.node (.node a b c) t2 t3) (vIn1 (Sum.inl ())) (Sum.inl 1)
    trivial

lemma vIn2_reach_adj_inl1 (t1 t2 t3 : TTree) (x : IVert t2) :
    ∃ (z : (remSet t1 t2 t3 : Set _)),
      ((stackedGraph (.node t1 t2 t3)).induce (remSet t1 t2 t3)).Reachable
        ⟨vIn2 x, vIn2_mem_remSet x⟩ z ∧
      SAdj (.node t1 t2 t3) z.1 (Sum.inl 1) := by
  cases t2 with
  | leaf => exact Empty.elim x
  | node a b c =>
    have hreach := interior_reach_root a b c x
    let f : ((stackedGraph (.node a b c)).induce ((outerTri (.node a b c) : Set (V (.node a b c)))ᶜ)) →g
        ((stackedGraph (.node t1 (.node a b c) t3)).induce (remSet t1 (.node a b c) t3)) :=
      { toFun := fun u => ⟨emb2 u.1, by
          rcases u with ⟨w, hw⟩
          rcases w with i | y
          · exfalso; exact hw ((mem_outerTri_iff _ _).mpr rfl)
          · exact vIn2_mem_remSet y⟩
        map_rel' := fun {p q} hpq => (emb2_adj p.1 q.1).mpr hpq }
    refine ⟨⟨vIn2 (Sum.inl ()), vIn2_mem_remSet (t1 := t1) (t2 := .node a b c) (t3 := t3) (Sum.inl ())⟩, hreach.map f, ?_⟩
    change SAdj (.node t1 (.node a b c) t3) (vIn2 (Sum.inl ())) (Sum.inl 1)
    trivial

lemma iso_fixing_outer_eq : ∀ (t1 t2 : TTree) (φ : stackedGraph t1 ≃g stackedGraph t2),
    (∀ i : Fin 3, φ (Sum.inl i) = Sum.inl i) → t1 = t2 := by
  intro t1
  induction t1 with
  | leaf =>
    intro t2 φ _
    have hcard := Fintype.card_congr φ.toEquiv
    rw [card_V, card_V] at hcard
    cases t2 with
    | leaf => rfl
    | node a b c => simp [TTree.size] at hcard
  | node a1 b1 c1 iha ihb ihc =>
    intro t2 φ hfix
    cases t2 with
    | leaf =>
      have hcard := Fintype.card_congr φ.toEquiv
      rw [card_V, card_V] at hcard
      simp [TTree.size] at hcard
    | node a2 b2 c2 =>
      have hroot : φ vRoot = vRoot := by
        apply only_vRoot_adj_all_outer
        · change (stackedGraph _).Adj (φ vRoot) (Sum.inl 0)
          rw [← hfix 0, φ.map_rel_iff]; trivial
        · change (stackedGraph _).Adj (φ vRoot) (Sum.inl 1)
          rw [← hfix 1, φ.map_rel_iff]; trivial
        · change (stackedGraph _).Adj (φ vRoot) (Sum.inl 2)
          rw [← hfix 2, φ.map_rel_iff]; trivial
      have hfixInv : ∀ i : Fin 3, φ.symm (Sum.inl i) = Sum.inl i := fun i => by
        rw [← hfix i, φ.symm_apply_apply]
      have hrootInv : φ.symm vRoot = vRoot := by
        rw [← hroot, φ.symm_apply_apply]
      let φrem : ((stackedGraph (.node a1 b1 c1)).induce (remSet a1 b1 c1)) ≃g
          ((stackedGraph (.node a2 b2 c2)).induce (remSet a2 b2 c2)) :=
        { toFun := fun u => ⟨φ u.1, by
            refine ⟨fun h => u.2.1 (φ.injective (h.trans (hfix 0).symm)),
              fun h => u.2.2.1 (φ.injective (h.trans (hfix 1).symm)),
              fun h => u.2.2.2.1 (φ.injective (h.trans (hfix 2).symm)),
              fun h => u.2.2.2.2 (φ.injective (h.trans hroot.symm))⟩⟩
          invFun := fun u => ⟨φ.symm u.1, by
            refine ⟨fun h => u.2.1 (φ.symm.injective (h.trans (hfixInv 0).symm)),
              fun h => u.2.2.1 (φ.symm.injective (h.trans (hfixInv 1).symm)),
              fun h => u.2.2.2.1 (φ.symm.injective (h.trans (hfixInv 2).symm)),
              fun h => u.2.2.2.2 (φ.symm.injective (h.trans hrootInv.symm))⟩⟩
          left_inv := fun u => Subtype.ext (φ.symm_apply_apply u.1)
          right_inv := fun u => Subtype.ext (φ.apply_symm_apply u.1)
          map_rel_iff' := fun {u v} => φ.map_rel_iff }
      have pullBack : ∀ {u1 : (remSet a1 b1 c1 : Set _)} {u2 z : (remSet a2 b2 c2 : Set _)},
          φ u1.1 = u2.1 →
          ((stackedGraph (.node a2 b2 c2)).induce (remSet a2 b2 c2)).Reachable u2 z →
          ((stackedGraph (.node a1 b1 c1)).induce (remSet a1 b1 c1)).Reachable u1 (φrem.symm z) := by
        intro u1 u2 z heq hreach
        have h1 := hreach.map φrem.symm.toHom
        have h2 : φrem.symm.toHom u2 = u1 := by
          apply Subtype.ext
          change φ.symm u2.1 = u1.1
          rw [← heq, φ.symm_apply_apply]
        rwa [h2] at h1
      have pushFwd : ∀ {u2 : (remSet a2 b2 c2 : Set _)} {u1 z : (remSet a1 b1 c1 : Set _)},
          φ.symm u2.1 = u1.1 →
          ((stackedGraph (.node a1 b1 c1)).induce (remSet a1 b1 c1)).Reachable u1 z →
          ((stackedGraph (.node a2 b2 c2)).induce (remSet a2 b2 c2)).Reachable u2 (φrem z) := by
        intro u2 u1 z heq hreach
        have h1 := hreach.map φrem.toHom
        have h2 : φrem.toHom u1 = u2 := by
          apply Subtype.ext
          change φ u1.1 = u2.1
          rw [← heq, φ.apply_symm_apply]
        rwa [h2] at h1
      have map1 : ∀ x : IVert a1, ∃ y : IVert a2, φ (vIn1 x) = vIn1 y := by
        intro x
        have hrem : φ (vIn1 x) ∈ remSet a2 b2 c2 := (φrem ⟨vIn1 x, vIn1_mem_remSet x⟩).2
        rcases hval : φ (vIn1 x) with i | (⟨⟩ | y | (y | y))
        · fin_cases i
          · exact (hrem.1 hval).elim
          · exact (hrem.2.1 hval).elim
          · exact (hrem.2.2.1 hval).elim
        · exact (hrem.2.2.2 hval).elim
        · exact ⟨y, rfl⟩
        · exfalso
          obtain ⟨z, hzReach, hzAdj⟩ := vIn2_reach_adj_inl2 a2 b2 c2 y
          obtain ⟨w⟩ := pullBack (u1 := ⟨vIn1 x, vIn1_mem_remSet x⟩)
            (u2 := ⟨vIn2 y, vIn2_mem_remSet y⟩) hval hzReach
          obtain ⟨x', hx'⟩ := vIn1_stay_rem a1 b1 c1 w ⟨x, rfl⟩
          have hadj1 : SAdj (.node a1 b1 c1) (vIn1 x') (Sum.inl 2) := by
            rw [← hx']
            change (stackedGraph (.node a1 b1 c1)).Adj (φ.symm z.1) (Sum.inl 2)
            rw [← hfixInv 2, φ.symm.map_rel_iff]
            exact hzAdj
          simp [SAdj] at hadj1
        · exfalso
          obtain ⟨z, hzReach, hzAdj⟩ := vIn3_reach_adj_inl2 a2 b2 c2 y
          obtain ⟨w⟩ := pullBack (u1 := ⟨vIn1 x, vIn1_mem_remSet x⟩)
            (u2 := ⟨vIn3 y, vIn3_mem_remSet y⟩) hval hzReach
          obtain ⟨x', hx'⟩ := vIn1_stay_rem a1 b1 c1 w ⟨x, rfl⟩
          have hadj1 : SAdj (.node a1 b1 c1) (vIn1 x') (Sum.inl 2) := by
            rw [← hx']
            change (stackedGraph (.node a1 b1 c1)).Adj (φ.symm z.1) (Sum.inl 2)
            rw [← hfixInv 2, φ.symm.map_rel_iff]
            exact hzAdj
          simp [SAdj] at hadj1
      have map1Inv : ∀ y : IVert a2, ∃ x : IVert a1, φ.symm (vIn1 y) = vIn1 x := by
        intro y
        have hrem : φ.symm (vIn1 y) ∈ remSet a1 b1 c1 := (φrem.symm ⟨vIn1 y, vIn1_mem_remSet y⟩).2
        rcases hval : φ.symm (vIn1 y) with i | (⟨⟩ | x | (x | x))
        · fin_cases i
          · exact (hrem.1 hval).elim
          · exact (hrem.2.1 hval).elim
          · exact (hrem.2.2.1 hval).elim
        · exact (hrem.2.2.2 hval).elim
        · exact ⟨x, rfl⟩
        · exfalso
          obtain ⟨z, hzReach, hzAdj⟩ := vIn2_reach_adj_inl2 a1 b1 c1 x
          obtain ⟨w⟩ := pushFwd (u2 := ⟨vIn1 y, vIn1_mem_remSet y⟩)
            (u1 := ⟨vIn2 x, vIn2_mem_remSet x⟩) hval hzReach
          obtain ⟨y', hy'⟩ := vIn1_stay_rem a2 b2 c2 w ⟨y, rfl⟩
          have hadj2 : SAdj (.node a2 b2 c2) (vIn1 y') (Sum.inl 2) := by
            rw [← hy']
            change (stackedGraph (.node a2 b2 c2)).Adj (φ z.1) (Sum.inl 2)
            rw [← hfix 2, φ.map_rel_iff]
            exact hzAdj
          simp [SAdj] at hadj2
        · exfalso
          obtain ⟨z, hzReach, hzAdj⟩ := vIn3_reach_adj_inl2 a1 b1 c1 x
          obtain ⟨w⟩ := pushFwd (u2 := ⟨vIn1 y, vIn1_mem_remSet y⟩)
            (u1 := ⟨vIn3 x, vIn3_mem_remSet x⟩) hval hzReach
          obtain ⟨y', hy'⟩ := vIn1_stay_rem a2 b2 c2 w ⟨y, rfl⟩
          have hadj2 : SAdj (.node a2 b2 c2) (vIn1 y') (Sum.inl 2) := by
            rw [← hy']
            change (stackedGraph (.node a2 b2 c2)).Adj (φ z.1) (Sum.inl 2)
            rw [← hfix 2, φ.map_rel_iff]
            exact hzAdj
          simp [SAdj] at hadj2
      have map2 : ∀ x : IVert b1, ∃ y : IVert b2, φ (vIn2 x) = vIn2 y := by
        intro x
        have hrem : φ (vIn2 x) ∈ remSet a2 b2 c2 := (φrem ⟨vIn2 x, vIn2_mem_remSet x⟩).2
        rcases hval : φ (vIn2 x) with i | (⟨⟩ | y | (y | y))
        · fin_cases i
          · exact (hrem.1 hval).elim
          · exact (hrem.2.1 hval).elim
          · exact (hrem.2.2.1 hval).elim
        · exact (hrem.2.2.2 hval).elim
        · exfalso
          obtain ⟨z, hzReach, hzAdj⟩ := vIn1_reach_adj_inl0 a2 b2 c2 y
          obtain ⟨w⟩ := pullBack (u1 := ⟨vIn2 x, vIn2_mem_remSet x⟩)
            (u2 := ⟨vIn1 y, vIn1_mem_remSet y⟩) hval hzReach
          obtain ⟨x', hx'⟩ := vIn2_stay_rem a1 b1 c1 w ⟨x, rfl⟩
          have hadj1 : SAdj (.node a1 b1 c1) (vIn2 x') (Sum.inl 0) := by
            rw [← hx']
            change (stackedGraph (.node a1 b1 c1)).Adj (φ.symm z.1) (Sum.inl 0)
            rw [← hfixInv 0, φ.symm.map_rel_iff]
            exact hzAdj
          simp [SAdj] at hadj1
        · exact ⟨y, rfl⟩
        · exfalso
          obtain ⟨z, hzReach, hzAdj⟩ := vIn3_reach_adj_inl0 a2 b2 c2 y
          obtain ⟨w⟩ := pullBack (u1 := ⟨vIn2 x, vIn2_mem_remSet x⟩)
            (u2 := ⟨vIn3 y, vIn3_mem_remSet y⟩) hval hzReach
          obtain ⟨x', hx'⟩ := vIn2_stay_rem a1 b1 c1 w ⟨x, rfl⟩
          have hadj1 : SAdj (.node a1 b1 c1) (vIn2 x') (Sum.inl 0) := by
            rw [← hx']
            change (stackedGraph (.node a1 b1 c1)).Adj (φ.symm z.1) (Sum.inl 0)
            rw [← hfixInv 0, φ.symm.map_rel_iff]
            exact hzAdj
          simp [SAdj] at hadj1
      have map2Inv : ∀ y : IVert b2, ∃ x : IVert b1, φ.symm (vIn2 y) = vIn2 x := by
        intro y
        have hrem : φ.symm (vIn2 y) ∈ remSet a1 b1 c1 := (φrem.symm ⟨vIn2 y, vIn2_mem_remSet y⟩).2
        rcases hval : φ.symm (vIn2 y) with i | (⟨⟩ | x | (x | x))
        · fin_cases i
          · exact (hrem.1 hval).elim
          · exact (hrem.2.1 hval).elim
          · exact (hrem.2.2.1 hval).elim
        · exact (hrem.2.2.2 hval).elim
        · exfalso
          obtain ⟨z, hzReach, hzAdj⟩ := vIn1_reach_adj_inl0 a1 b1 c1 x
          obtain ⟨w⟩ := pushFwd (u2 := ⟨vIn2 y, vIn2_mem_remSet y⟩)
            (u1 := ⟨vIn1 x, vIn1_mem_remSet x⟩) hval hzReach
          obtain ⟨y', hy'⟩ := vIn2_stay_rem a2 b2 c2 w ⟨y, rfl⟩
          have hadj2 : SAdj (.node a2 b2 c2) (vIn2 y') (Sum.inl 0) := by
            rw [← hy']
            change (stackedGraph (.node a2 b2 c2)).Adj (φ z.1) (Sum.inl 0)
            rw [← hfix 0, φ.map_rel_iff]
            exact hzAdj
          simp [SAdj] at hadj2
        · exact ⟨x, rfl⟩
        · exfalso
          obtain ⟨z, hzReach, hzAdj⟩ := vIn3_reach_adj_inl0 a1 b1 c1 x
          obtain ⟨w⟩ := pushFwd (u2 := ⟨vIn2 y, vIn2_mem_remSet y⟩)
            (u1 := ⟨vIn3 x, vIn3_mem_remSet x⟩) hval hzReach
          obtain ⟨y', hy'⟩ := vIn2_stay_rem a2 b2 c2 w ⟨y, rfl⟩
          have hadj2 : SAdj (.node a2 b2 c2) (vIn2 y') (Sum.inl 0) := by
            rw [← hy']
            change (stackedGraph (.node a2 b2 c2)).Adj (φ z.1) (Sum.inl 0)
            rw [← hfix 0, φ.map_rel_iff]
            exact hzAdj
          simp [SAdj] at hadj2
      have map3 : ∀ x : IVert c1, ∃ y : IVert c2, φ (vIn3 x) = vIn3 y := by
        intro x
        have hrem : φ (vIn3 x) ∈ remSet a2 b2 c2 := (φrem ⟨vIn3 x, vIn3_mem_remSet x⟩).2
        rcases hval : φ (vIn3 x) with i | (⟨⟩ | y | (y | y))
        · fin_cases i
          · exact (hrem.1 hval).elim
          · exact (hrem.2.1 hval).elim
          · exact (hrem.2.2.1 hval).elim
        · exact (hrem.2.2.2 hval).elim
        · exfalso
          obtain ⟨z, hzReach, hzAdj⟩ := vIn1_reach_adj_inl1 a2 b2 c2 y
          obtain ⟨w⟩ := pullBack (u1 := ⟨vIn3 x, vIn3_mem_remSet x⟩)
            (u2 := ⟨vIn1 y, vIn1_mem_remSet y⟩) hval hzReach
          obtain ⟨x', hx'⟩ := vIn3_stay_rem a1 b1 c1 w ⟨x, rfl⟩
          have hadj1 : SAdj (.node a1 b1 c1) (vIn3 x') (Sum.inl 1) := by
            rw [← hx']
            change (stackedGraph (.node a1 b1 c1)).Adj (φ.symm z.1) (Sum.inl 1)
            rw [← hfixInv 1, φ.symm.map_rel_iff]
            exact hzAdj
          simp [SAdj] at hadj1
        · exfalso
          obtain ⟨z, hzReach, hzAdj⟩ := vIn2_reach_adj_inl1 a2 b2 c2 y
          obtain ⟨w⟩ := pullBack (u1 := ⟨vIn3 x, vIn3_mem_remSet x⟩)
            (u2 := ⟨vIn2 y, vIn2_mem_remSet y⟩) hval hzReach
          obtain ⟨x', hx'⟩ := vIn3_stay_rem a1 b1 c1 w ⟨x, rfl⟩
          have hadj1 : SAdj (.node a1 b1 c1) (vIn3 x') (Sum.inl 1) := by
            rw [← hx']
            change (stackedGraph (.node a1 b1 c1)).Adj (φ.symm z.1) (Sum.inl 1)
            rw [← hfixInv 1, φ.symm.map_rel_iff]
            exact hzAdj
          simp [SAdj] at hadj1
        · exact ⟨y, rfl⟩
      have map3Inv : ∀ y : IVert c2, ∃ x : IVert c1, φ.symm (vIn3 y) = vIn3 x := by
        intro y
        have hrem : φ.symm (vIn3 y) ∈ remSet a1 b1 c1 := (φrem.symm ⟨vIn3 y, vIn3_mem_remSet y⟩).2
        rcases hval : φ.symm (vIn3 y) with i | (⟨⟩ | x | (x | x))
        · fin_cases i
          · exact (hrem.1 hval).elim
          · exact (hrem.2.1 hval).elim
          · exact (hrem.2.2.1 hval).elim
        · exact (hrem.2.2.2 hval).elim
        · exfalso
          obtain ⟨z, hzReach, hzAdj⟩ := vIn1_reach_adj_inl1 a1 b1 c1 x
          obtain ⟨w⟩ := pushFwd (u2 := ⟨vIn3 y, vIn3_mem_remSet y⟩)
            (u1 := ⟨vIn1 x, vIn1_mem_remSet x⟩) hval hzReach
          obtain ⟨y', hy'⟩ := vIn3_stay_rem a2 b2 c2 w ⟨y, rfl⟩
          have hadj2 : SAdj (.node a2 b2 c2) (vIn3 y') (Sum.inl 1) := by
            rw [← hy']
            change (stackedGraph (.node a2 b2 c2)).Adj (φ z.1) (Sum.inl 1)
            rw [← hfix 1, φ.map_rel_iff]
            exact hzAdj
          simp [SAdj] at hadj2
        · exfalso
          obtain ⟨z, hzReach, hzAdj⟩ := vIn2_reach_adj_inl1 a1 b1 c1 x
          obtain ⟨w⟩ := pushFwd (u2 := ⟨vIn3 y, vIn3_mem_remSet y⟩)
            (u1 := ⟨vIn2 x, vIn2_mem_remSet x⟩) hval hzReach
          obtain ⟨y', hy'⟩ := vIn3_stay_rem a2 b2 c2 w ⟨y, rfl⟩
          have hadj2 : SAdj (.node a2 b2 c2) (vIn3 y') (Sum.inl 1) := by
            rw [← hy']
            change (stackedGraph (.node a2 b2 c2)).Adj (φ z.1) (Sum.inl 1)
            rw [← hfix 1, φ.map_rel_iff]
            exact hzAdj
          simp [SAdj] at hadj2
        · exact ⟨x, rfl⟩
      choose f1 hf1 using map1
      choose g1 hg1 using map1Inv
      let toF1 : V a1 → V a2 := fun u => match u with | Sum.inl i => Sum.inl i | Sum.inr x => Sum.inr (f1 x)
      let φ1 : stackedGraph a1 ≃g stackedGraph a2 :=
        { toFun := toF1
          invFun := fun u => match u with | Sum.inl i => Sum.inl i | Sum.inr y => Sum.inr (g1 y)
          left_inv := fun u => by
            rcases u with i | x
            · rfl
            · have h := hg1 (f1 x)
              rw [← hf1 x, φ.symm_apply_apply] at h
              exact emb1_injective (by simpa [emb1] using h.symm)
          right_inv := fun u => by
            rcases u with i | y
            · rfl
            · have h := hf1 (g1 y)
              rw [← hg1 y, φ.apply_symm_apply] at h
              exact emb1_injective (by simpa [emb1] using h.symm)
          map_rel_iff' := fun {u v} => by
            have heq : ∀ z : V a1, emb1 (toF1 z) = φ (emb1 z) := by
              intro z
              rcases z with i | x
              · fin_cases i
                · exact (hfix 0).symm
                · exact (hfix 1).symm
                · exact hroot.symm
              · exact (hf1 x).symm
            change SAdj a2 (toF1 u) (toF1 v) ↔ SAdj a1 u v
            rw [← emb1_adj (t2 := b2) (t3 := c2), heq u, heq v]
            exact φ.map_rel_iff.trans (emb1_adj u v) }
      choose f2 hf2 using map2
      choose g2 hg2 using map2Inv
      let toF2 : V b1 → V b2 := fun u => match u with | Sum.inl i => Sum.inl i | Sum.inr x => Sum.inr (f2 x)
      let φ2 : stackedGraph b1 ≃g stackedGraph b2 :=
        { toFun := toF2
          invFun := fun u => match u with | Sum.inl i => Sum.inl i | Sum.inr y => Sum.inr (g2 y)
          left_inv := fun u => by
            rcases u with i | x
            · rfl
            · have h := hg2 (f2 x)
              rw [← hf2 x, φ.symm_apply_apply] at h
              exact emb2_injective (by simpa [emb2] using h.symm)
          right_inv := fun u => by
            rcases u with i | y
            · rfl
            · have h := hf2 (g2 y)
              rw [← hg2 y, φ.apply_symm_apply] at h
              exact emb2_injective (by simpa [emb2] using h.symm)
          map_rel_iff' := fun {u v} => by
            have heq : ∀ z : V b1, emb2 (toF2 z) = φ (emb2 z) := by
              intro z
              rcases z with i | x
              · fin_cases i
                · exact (hfix 1).symm
                · exact (hfix 2).symm
                · exact hroot.symm
              · exact (hf2 x).symm
            change SAdj b2 (toF2 u) (toF2 v) ↔ SAdj b1 u v
            rw [← emb2_adj (t1 := a2) (t3 := c2), heq u, heq v]
            exact φ.map_rel_iff.trans (emb2_adj u v) }
      choose f3 hf3 using map3
      choose g3 hg3 using map3Inv
      let toF3 : V c1 → V c2 := fun u => match u with | Sum.inl i => Sum.inl i | Sum.inr x => Sum.inr (f3 x)
      let φ3 : stackedGraph c1 ≃g stackedGraph c2 :=
        { toFun := toF3
          invFun := fun u => match u with | Sum.inl i => Sum.inl i | Sum.inr y => Sum.inr (g3 y)
          left_inv := fun u => by
            rcases u with i | x
            · rfl
            · have h := hg3 (f3 x)
              rw [← hf3 x, φ.symm_apply_apply] at h
              exact emb3_injective (by simpa [emb3] using h.symm)
          right_inv := fun u => by
            rcases u with i | y
            · rfl
            · have h := hf3 (g3 y)
              rw [← hg3 y, φ.apply_symm_apply] at h
              exact emb3_injective (by simpa [emb3] using h.symm)
          map_rel_iff' := fun {u v} => by
            have heq : ∀ z : V c1, emb3 (toF3 z) = φ (emb3 z) := by
              intro z
              rcases z with i | x
              · fin_cases i
                · exact (hfix 2).symm
                · exact (hfix 0).symm
                · exact hroot.symm
              · exact (hf3 x).symm
            change SAdj c2 (toF3 u) (toF3 v) ↔ SAdj c1 u v
            rw [← emb3_adj (t1 := a2) (t2 := b2), heq u, heq v]
            exact φ.map_rel_iff.trans (emb3_adj u v) }
      have ha : a1 = a2 := iha a2 φ1 (fun _ => rfl)
      have hb : b1 = b2 := ihb b2 φ2 (fun _ => rfl)
      have hc : c1 = c2 := ihc c2 φ3 (fun _ => rfl)
      rw [ha, hb, hc]

/-! ### Section 6: Equivalence class bound <= 12 * (k + 1) -/

lemma iso_preserves_isNSTriangle {t1 t2 : TTree} (φ : stackedGraph t1 ≃g stackedGraph t2)
    (T : Finset (V t1)) (h : IsNSTriangle t1 T) :
    IsNSTriangle t2 (T.image φ) := by
  refine ⟨by rw [Finset.card_image_of_injective _ φ.injective, h.1], ?_, ?_⟩
  · intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
    exact φ.map_rel_iff.mpr (h.2.1 ha hb (fun hab => huv (congrArg φ hab)))
  · let e : ((stackedGraph t1).induce (T : Set (V t1))ᶜ) ≃g
        ((stackedGraph t2).induce ((T.image φ : Finset (V t2)) : Set (V t2))ᶜ) :=
      { toFun := fun u => ⟨φ u.1, fun hm => by
          rw [Finset.mem_coe] at hm
          rcases Finset.mem_image.mp hm with ⟨a, ha, heq⟩
          exact u.2 (φ.injective heq ▸ ha)⟩
        invFun := fun v => ⟨φ.symm v.1, fun hm =>
          v.2 (by rw [Finset.mem_coe]; simpa only [φ.apply_symm_apply] using Finset.mem_image_of_mem φ hm)⟩
        left_inv := fun u => Subtype.ext (φ.symm_apply_apply u.1)
        right_inv := fun v => Subtype.ext (φ.apply_symm_apply v.1)
        map_rel_iff' := fun {u v} => φ.map_rel_iff }
    have := h.2.2.nonempty
    have : Nonempty ((((T.image φ : Finset (V t2)) : Set (V t2))ᶜ) : Set (V t2)) :=
      ⟨e (Classical.arbitrary _)⟩
    refine ⟨fun u v => ?_⟩
    have hreach := (h.2.2.preconnected (e.symm u) (e.symm v)).map e.toHom
    have hu : e.toHom (e.symm u) = u := e.apply_symm_apply u
    have hv : e.toHom (e.symm v) = v := e.apply_symm_apply v
    rwa [hu, hv] at hreach

lemma iso_class_card_le (k : ℕ) (hk : 1 ≤ k) [Fintype {t : TTree // t.size = k}]
    (t0 : {t : TTree // t.size = k}) :
    (Finset.univ.filter fun t : {t : TTree // t.size = k} =>
      Nonempty (stackedGraph t0.1 ≃g stackedGraph t.1)).card ≤ 12 * (k + 1) := by
  let C := Finset.univ.filter fun t : {t : TTree // t.size = k} =>
    Nonempty (stackedGraph t0.1 ≃g stackedGraph t.1)
  have hle : C.card ≤ (nsTriples t0.1).card := by
    let f : {t : TTree // t.size = k} → V t0.1 × V t0.1 × V t0.1 := fun t =>
      if h : Nonempty (stackedGraph t0.1 ≃g stackedGraph t.1) then
        let φ := Classical.choice h
        (φ.symm (Sum.inl 0), φ.symm (Sum.inl 1), φ.symm (Sum.inl 2))
      else (Sum.inl 0, Sum.inl 0, Sum.inl 0)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro t ht
      have hne : Nonempty (stackedGraph t0.1 ≃g stackedGraph t.1) := (Finset.mem_filter.mp ht).2
      dsimp only [f]
      rw [dif_pos hne]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      set φ := Classical.choice hne
      refine ⟨fun h => by simpa using φ.symm.injective h,
        fun h => by simpa using φ.symm.injective h,
        fun h => by simpa using φ.symm.injective h, ?_⟩
      have hns := iso_preserves_isNSTriangle φ.symm (outerTri t.1)
        (outerTri_isNSTriangle t.1 (t.2.symm ▸ hk))
      have heq : (outerTri t.1).image φ.symm =
          {φ.symm (Sum.inl 0), φ.symm (Sum.inl 1), φ.symm (Sum.inl 2)} := by
        simp [outerTri]
      rwa [heq] at hns
    · intro t1 ht1 t2 ht2 heq
      have hne1 : Nonempty (stackedGraph t0.1 ≃g stackedGraph t1.1) := (Finset.mem_filter.mp ht1).2
      have hne2 : Nonempty (stackedGraph t0.1 ≃g stackedGraph t2.1) := (Finset.mem_filter.mp ht2).2
      simp only [f, hne1, hne2, dite_true, Prod.mk.injEq] at heq
      set φ1 := Classical.choice hne1
      set φ2 := Classical.choice hne2
      let ψ : stackedGraph t1.1 ≃g stackedGraph t2.1 := φ1.symm.trans φ2
      have hfix : ∀ i : Fin 3, ψ (Sum.inl i) = Sum.inl i := by
        intro i
        fin_cases i
        · show φ2 (φ1.symm (Sum.inl 0)) = Sum.inl 0
          rw [heq.1, φ2.apply_symm_apply]
        · show φ2 (φ1.symm (Sum.inl 1)) = Sum.inl 1
          rw [heq.2.1, φ2.apply_symm_apply]
        · show φ2 (φ1.symm (Sum.inl 2)) = Sum.inl 2
          rw [heq.2.2, φ2.apply_symm_apply]
      exact Subtype.ext (iso_fixing_outer_eq t1.1 t2.1 ψ hfix)
  have hbound := nsTriples_card_le t0.1 (t0.2.symm ▸ hk)
  rw [t0.2] at hbound
  exact hle.trans hbound


/-! ### Section 7: Final pigeonhole assembly for mo-458525.R2.H4 -/

private lemma h4_proof : OMA.R_mo_458525_R2.H4 := by
  intro n hn
  let k : ℕ := n - 3
  have hk1 : 1 ≤ k := by omega
  have hkn : k + 3 = n := by omega
  have hk2 : k + 1 = n - 2 := by omega
  let T := {t : TTree // t.size = k}
  let _ : Fintype T := instFintypeTTreeSize k
  let s : Setoid T :=
    { r := fun t1 t2 => Nonempty (stackedGraph t1.1 ≃g stackedGraph t2.1)
      iseqv :=
        { refl := fun t => ⟨SimpleGraph.Iso.refl⟩
          symm := fun ⟨φ⟩ => ⟨φ.symm⟩
          trans := fun ⟨φ⟩ ⟨ψ⟩ => ⟨φ.trans ψ⟩ } }
  let _ : Setoid T := s
  let Q := Quotient s
  let _ : Fintype Q := Quotient.fintype s
  have hfiber : ∀ q ∈ (Finset.univ : Finset T).image (Quotient.mk s),
      ((Finset.univ : Finset T).filter fun t => Quotient.mk s t = q).card ≤ 12 * (k + 1) := by
    intro q _
    obtain ⟨t0, rfl⟩ := Quotient.exists_rep q
    have hEq : ((Finset.univ : Finset T).filter fun t => Quotient.mk s t = Quotient.mk s t0) =
        ((Finset.univ : Finset T).filter fun t => Nonempty (stackedGraph t0.1 ≃g stackedGraph t.1)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        have hr : s.r t t0 := Quotient.exact h
        obtain ⟨φ⟩ := hr
        exact ⟨φ.symm⟩
      · rintro ⟨φ⟩
        exact Quotient.sound ⟨φ.symm⟩
    rw [hEq]
    exact iso_class_card_le k hk1 t0
  have hcardT : Fintype.card T ≤ 12 * (k + 1) * Fintype.card Q := by
    have h1 := Finset.card_le_mul_card_image (Finset.univ : Finset T) (12 * (k + 1))
      (f := Quotient.mk s) hfiber
    have h2 : ((Finset.univ : Finset T).image (Quotient.mk s)).card ≤ Fintype.card Q :=
      Finset.card_le_univ _
    have h3 : (Finset.univ : Finset T).card = Fintype.card T := Finset.card_univ
    rw [h3] at h1
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  have hcount : (3 * k).choose k / (2 * k + 1) ≤ Fintype.card T := ttree_card_ge k
  have hdiv : (3 * k).choose k / (2 * k + 1) / (12 * (k + 1)) ≤ Fintype.card Q := by
    apply Nat.div_le_of_le_mul
    exact hcount.trans hcardT
  have hdiv' : (3 * (n - 3)).choose (n - 3) / (2 * (n - 3) + 1) / (12 * (n - 2)) ≤ Fintype.card Q := by
    simpa only [k, hk2] using hdiv
  let eQ : Fin ((3 * (n - 3)).choose (n - 3) / (2 * (n - 3) + 1) / (12 * (n - 2))) ↪ Q :=
    (Fin.castLEEmb hdiv').trans (Fintype.equivFin Q).symm.toEmbedding
  let rep : Q → T := fun q => Classical.choose (Quotient.exists_rep q)
  have hrep : ∀ q : Q, Quotient.mk s (rep q) = q := fun q =>
    Classical.choose_spec (Quotient.exists_rep q)
  let eV : (t : T) → V t.1 ≃ Fin n := fun t =>
    Fintype.equivFinOfCardEq (by rw [card_V, t.2, hkn])
  let graphOf : T → SimpleGraph (Fin n) := fun t =>
    (stackedGraph t.1).map (eV t).toEmbedding
  let isoOf : (t : T) → stackedGraph t.1 ≃g graphOf t := fun t =>
    { toEquiv := eV t
      map_rel_iff' := by
        intro u v
        simp only [graphOf, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨_, a, b, hab, ha, hb⟩
          rw [← (eV t).injective ha, ← (eV t).injective hb]
          exact hab
        · intro h
          exact ⟨(eV t).injective.ne h.ne, u, v, h, rfl, rfl⟩ }
  refine ⟨fun i => graphOf (rep (eQ i)), ?_, ?_⟩
  · intro i
    let t := rep (eQ i)
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨by omega, fun S hS => ?_⟩
      let S' : Finset (V t.1) := S.image (eV t).symm
      have hS' : S'.card < 3 := by
        rw [Finset.card_image_of_injective _ (eV t).symm.injective]
        exact hS
      have hconn := stackedGraph_threeConnected t.1 (by rw [t.2]; exact hk1) S' hS'
      let eInd : ((stackedGraph t.1).induce (S' : Set (V t.1))ᶜ) ≃g
          ((graphOf t).induce (S : Set (Fin n))ᶜ) :=
        { toFun := fun u => ⟨eV t u.1, fun hm => u.2 (by
            rw [Finset.mem_coe]
            simpa only [Equiv.symm_apply_apply] using Finset.mem_image_of_mem (eV t).symm hm)⟩
          invFun := fun v => ⟨(eV t).symm v.1, fun hm => by
            rw [Finset.mem_coe] at hm
            rcases Finset.mem_image.mp hm with ⟨a, ha, heq⟩
            exact v.2 ((eV t).symm.injective heq ▸ ha)⟩
          left_inv := fun u => Subtype.ext ((eV t).symm_apply_apply u.1)
          right_inv := fun v => Subtype.ext ((eV t).apply_symm_apply v.1)
          map_rel_iff' := fun {u v} => (isoOf t).map_rel_iff }
      have := hconn.nonempty
      have : Nonempty ((S : Set (Fin n))ᶜ : Set (Fin n)) := ⟨eInd (Classical.arbitrary _)⟩
      refine ⟨fun u v => ?_⟩
      have hreach := (hconn.preconnected (eInd.symm u) (eInd.symm v)).map eInd.toHom
      have hu : eInd.toHom (eInd.symm u) = u := eInd.apply_symm_apply u
      have hv : eInd.toHom (eInd.symm v) = v := eInd.apply_symm_apply v
      rwa [hu, hv] at hreach
    · obtain ⟨p, hp1, hp2⟩ := stackedGraph_plane_drawing t.1
      let p' : Fin n ↪ EuclideanSpace ℝ (Fin 2) := (eV t).symm.toEmbedding.trans p
      refine ⟨p', ?_, ?_⟩
      · intro a b v hab
        have hab' : (stackedGraph t.1).Adj ((eV t).symm a) ((eV t).symm b) := by
          rw [← (isoOf t).map_rel_iff]
          change (graphOf t).Adj (eV t ((eV t).symm a)) (eV t ((eV t).symm b))
          simpa only [Equiv.apply_symm_apply] using hab
        exact hp1 _ _ ((eV t).symm v) hab'
      · intro a b c d hab hcd hne
        have hab' : (stackedGraph t.1).Adj ((eV t).symm a) ((eV t).symm b) := by
          rw [← (isoOf t).map_rel_iff]
          change (graphOf t).Adj (eV t ((eV t).symm a)) (eV t ((eV t).symm b))
          simpa only [Equiv.apply_symm_apply] using hab
        have hcd' : (stackedGraph t.1).Adj ((eV t).symm c) ((eV t).symm d) := by
          rw [← (isoOf t).map_rel_iff]
          change (graphOf t).Adj (eV t ((eV t).symm c)) (eV t ((eV t).symm d))
          simpa only [Equiv.apply_symm_apply] using hcd
        have hne' : ¬ (((eV t).symm a = (eV t).symm c ∧ (eV t).symm b = (eV t).symm d) ∨
            ((eV t).symm a = (eV t).symm d ∧ (eV t).symm b = (eV t).symm c)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact hne (Or.inl ⟨(eV t).symm.injective h1, (eV t).symm.injective h2⟩)
          · exact hne (Or.inr ⟨(eV t).symm.injective h1, (eV t).symm.injective h2⟩)
        exact hp2 _ _ _ _ hab' hcd' hne'
    · rw [← Set.ncard_congr' (isoOf t).mapEdgeSet, stackedGraph_edge_card t.1, t.2]
      omega
  · intro i j ⟨φ⟩
    let ψ : stackedGraph (rep (eQ i)).1 ≃g stackedGraph (rep (eQ j)).1 :=
      ((isoOf (rep (eQ i))).trans φ).trans (isoOf (rep (eQ j))).symm
    have hq : Quotient.mk s (rep (eQ i)) = Quotient.mk s (rep (eQ j)) :=
      Quotient.sound ⟨ψ⟩
    rw [hrep, hrep] at hq
    exact eQ.injective hq

end StackedTriangulation

theorem OMA.solution : OMA.R_mo_458525_R2.H4 :=
  StackedTriangulation.h4_proof
