import OMAStatements.S_mo_312427

/-!
# Proof of MathOverflow 312427

For `n ≥ 1` and `t ≥ 2`, we construct a finite-dimensional monomial quiver algebra `A` over
`k = ULift ℚ` on `t` vertices with `m = n + (t - 2)` arrows:
- arrows `0, …, n - 1` alternate between vertices `0` and `1`: `s(k) = k % 2`, `t(k) = (k + 1) % 2`;
- arrows `n, …, n + t - 3` go from vertex `v` (`2 ≤ v < t`) to vertex `n % 2`.

Multiplication of paths imposes the monomial relations `a_j * a_k = 0` whenever `j ≤ k`, so a
basis of `A` consists of the `t` trivial paths `e_v` together with all valid paths whose arrow
indices are strictly decreasing from left to right.

For each arrow `k`, right multiplication by `a_k` yields a short exact sequence
`0 → ∏_{j < k, s(j) = t(k)} M_j → P_{t(k)} → M_k → 0`,
and for each vertex `v`, `0 → ∏_{s(k) = v} M_k → P_v → S_v → 0`, where `M_k` (resp. `S_v`) is
non-projective whenever the kernel is nonempty. Using `ShortExact.hasProjectiveDimensionLT_X₃_iff`,
induction yields `pd(S_{n%2}) = n - 1` and `pd(S_v) = n` for all `v ≠ n % 2`, so
`∑ pd(S_v) = n * t - 1`. Finally, the nilpotent radical filtration on an arbitrary left `A`-module
shows `globalDimension A = n`.
-/

namespace OMA.Mo312427

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped BigOperators

universe u

/-- Base field in universe `u`. -/
abbrev K : Type u := ULift.{u} ℚ

/-- A finite loopless quiver with indexed vertices and arrows. -/
structure QuiverData where
  V : ℕ
  m : ℕ
  src : Fin m → Fin V
  tgt : Fin m → Fin V
  loopless : ∀ k, src k ≠ tgt k

/-- Adjacent arrows in a list compose compatibly (left-to-right composition `a * b`). -/
def ValidChain (Q : QuiverData) : List (Fin Q.m) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => Q.src a = Q.tgt b ∧ ValidChain Q (b :: rest)

lemma validChain_append {Q : QuiverData} {l₁ l₂ : List (Fin Q.m)}
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (hv₁ : ValidChain Q l₁) (hv₂ : ValidChain Q l₂)
    (hmid : Q.src (l₁.getLast h₁) = Q.tgt (l₂.head h₂)) :
    ValidChain Q (l₁ ++ l₂) := by
  induction l₁ with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases l₂ with
      | nil => contradiction
      | cons b rest₂ =>
        simpa [ValidChain] using ⟨hmid, hv₂⟩
    | cons c rest' =>
      simp only [List.cons_append, ValidChain]
      exact ⟨hv₁.1, ih (List.cons_ne_nil c rest') hv₁.2 (by simpa using hmid)⟩

lemma validChain_append_left {Q : QuiverData} {l₁ l₂ : List (Fin Q.m)}
    (hv : ValidChain Q (l₁ ++ l₂)) : ValidChain Q l₁ := by
  induction l₁ with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b rest' =>
      simp only [List.cons_append, ValidChain] at hv ⊢
      exact ⟨hv.1, ih hv.2⟩

lemma validChain_append_right {Q : QuiverData} {l₁ l₂ : List (Fin Q.m)}
    (hv : ValidChain Q (l₁ ++ l₂)) : ValidChain Q l₂ := by
  induction l₁ with
  | nil => simpa using hv
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases l₂ with
      | nil => trivial
      | cons b rest₂ => exact hv.2
    | cons b rest' => exact ih hv.2

lemma pairwise_gt_append {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (hp₁ : l₁.Pairwise (· > ·)) (hp₂ : l₂.Pairwise (· > ·))
    (hmid : l₁.getLast h₁ > l₂.head h₂) :
    (l₁ ++ l₂).Pairwise (· > ·) := by
  rw [List.pairwise_append]
  refine ⟨hp₁, hp₂, fun a ha b hb => ?_⟩
  have ha_ge : a ≥ l₁.getLast h₁ := by
    clear hmid
    induction l₁ with
    | nil => contradiction
    | cons x rest ih =>
      cases rest with
      | nil =>
        simp only [List.mem_singleton] at ha
        subst ha; simp
      | cons y rest' =>
        have hne : y :: rest' ≠ [] := List.cons_ne_nil y rest'
        rw [List.getLast_cons hne]
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact le_of_lt ((List.pairwise_cons.mp hp₁).1 _ (List.getLast_mem hne))
        · exact ih hne (List.pairwise_cons.mp hp₁).2 ha'
  have hb_le : b ≤ l₂.head h₂ := by
    cases l₂ with
    | nil => contradiction
    | cons y rest =>
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hp₂).1 _ hb')
  exact lt_of_le_of_lt hb_le (lt_of_lt_of_le hmid ha_ge)

/-- Basis paths of the strictly-decreasing monomial path algebra of `Q`. -/
inductive Path (Q : QuiverData) : Type
  | id (v : Fin Q.V) : Path Q
  | chain (l : List (Fin Q.m))
      (hne : l ≠ [])
      (hdec : l.Pairwise (· > ·))
      (hcomp : ValidChain Q l) : Path Q

instance {Q : QuiverData} : DecidableEq (Path Q) := fun p q =>
  match p, q with
  | .id v, .id w =>
    if h : v = w then isTrue (by subst h; rfl) else isFalse (by intro h'; cases h'; exact h rfl)
  | .id _, .chain .. => isFalse (by intro h; cases h)
  | .chain .., .id _ => isFalse (by intro h; cases h)
  | .chain l₁ _ _ _, .chain l₂ _ _ _ =>
    if h : l₁ = l₂ then isTrue (by subst h; rfl)
    else isFalse (by intro h'; cases h'; exact h rfl)

namespace Path

variable {Q : QuiverData}

def arrow (k : Fin Q.m) : Path Q :=
  .chain [k] (List.cons_ne_nil k []) (by simp) trivial

def src : Path Q → Fin Q.V
  | .id v => v
  | .chain l hne _ _ => Q.src (l.getLast hne)

def tgt : Path Q → Fin Q.V
  | .id v => v
  | .chain l hne _ _ => Q.tgt (l.head hne)

def len : Path Q → ℕ
  | .id _ => 0
  | .chain l _ _ _ => l.length

@[simp] lemma arrow_src (k : Fin Q.m) : (arrow (Q := Q) k).src = Q.src k := rfl
@[simp] lemma arrow_tgt (k : Fin Q.m) : (arrow (Q := Q) k).tgt = Q.tgt k := rfl
@[simp] lemma arrow_len (k : Fin Q.m) : (arrow (Q := Q) k).len = 1 := rfl

def startsWith (k : Fin Q.m) : Path Q → Prop
  | .id _ => False
  | .chain l hne _ _ => l.getLast hne = k

instance (k : Fin Q.m) (p : Path Q) : Decidable (p.startsWith k) := by
  cases p <;> unfold startsWith <;> infer_instance

lemma len_le_m (p : Path Q) : p.len ≤ Q.m := by
  cases p with
  | id _ => exact Nat.zero_le _
  | chain l _ hdec _ =>
    have hnodup : l.Nodup := hdec.imp (fun h => ne_of_gt h)
    calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ Fintype.card (Fin Q.m) := Finset.card_le_univ _
      _ = Q.m := Fintype.card_fin Q.m

def toKey : Path Q → Fin Q.V ⊕ Finset (Fin Q.m)
  | .id v => Sum.inl v
  | .chain l _ _ _ => Sum.inr l.toFinset

lemma toKey_injective : Function.Injective (toKey (Q := Q)) := by
  intro p q h
  cases p with
  | id v =>
    cases q with
    | id w => simp [toKey] at h; subst h; rfl
    | chain _ _ _ _ => simp [toKey] at h
  | chain l₁ hne₁ hdec₁ hcomp₁ =>
    cases q with
    | id _ => simp [toKey] at h
    | chain l₂ hne₂ hdec₂ hcomp₂ =>
      simp only [toKey, Sum.inr.injEq] at h
      have hnd₁ : l₁.Nodup := hdec₁.imp (fun h => ne_of_gt h)
      have hnd₂ : l₂.Nodup := hdec₂.imp (fun h => ne_of_gt h)
      have hperm : l₁.Perm l₂ := (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr fun a => by
        simpa [List.mem_toFinset] using Finset.ext_iff.mp h a
      have heq : l₁ = l₂ := hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd h1 (not_lt_of_gt h2)) hdec₁ hdec₂
      subst heq
      rfl

instance : Finite (Path Q) := Finite.of_injective toKey toKey_injective

noncomputable instance : Fintype (Path Q) := Fintype.ofFinite (Path Q)

/-- Composition of basis paths: strictly decreasing concatenation, or `none` if zero. -/
def mul? : Path Q → Path Q → Option (Path Q)
  | .id v, p => if v = p.tgt then some p else none
  | p@(.chain ..), .id w => if p.src = w then some p else none
  | .chain l₁ hne₁ hdec₁ hcomp₁, .chain l₂ hne₂ hdec₂ hcomp₂ =>
    if h : l₁.getLast hne₁ > l₂.head hne₂ ∧ Q.src (l₁.getLast hne₁) = Q.tgt (l₂.head hne₂) then
      some (.chain (l₁ ++ l₂) (List.append_ne_nil_of_left_ne_nil hne₁ l₂)
        (pairwise_gt_append hne₁ hne₂ hdec₁ hdec₂ h.1)
        (validChain_append hne₁ hne₂ hcomp₁ hcomp₂ h.2))
    else none

lemma mul?_id_left (v : Fin Q.V) (p : Path Q) :
    (Path.id v).mul? p = if v = p.tgt then some p else none := rfl

lemma mul?_id_right (p : Path Q) (w : Fin Q.V) :
    p.mul? (.id w) = if p.src = w then some p else none := by
  cases p with
  | id v =>
    simp only [mul?_id_left, src, tgt]
    by_cases h : v = w
    · subst h; simp
    · simp [h]
  | chain _ _ _ _ => rfl

lemma mul?_src {p₁ p₂ p : Path Q} (h : p₁.mul? p₂ = some p) : p.src = p₂.src := by
  cases p₁ with
  | id v =>
    simp only [mul?_id_left] at h
    split_ifs at h; cases h; rfl
  | chain l₁ hne₁ hdec₁ hcomp₁ =>
    cases p₂ with
    | id w =>
      simp only [mul?_id_right] at h
      split_ifs at h with hsw; cases h; exact hsw
    | chain l₂ hne₂ hdec₂ hcomp₂ =>
      simp only [mul?] at h
      split_ifs at h; cases h
      simp [src, List.getLast_append_of_ne_nil _ hne₂]

lemma mul?_tgt {p₁ p₂ p : Path Q} (h : p₁.mul? p₂ = some p) : p.tgt = p₁.tgt := by
  cases p₁ with
  | id v =>
    simp only [mul?_id_left] at h
    split_ifs at h with hvt; cases h; exact hvt.symm
  | chain l₁ hne₁ hdec₁ hcomp₁ =>
    cases p₂ with
    | id w =>
      simp only [mul?_id_right] at h
      split_ifs at h; cases h; rfl
    | chain l₂ hne₂ hdec₂ hcomp₂ =>
      simp only [mul?] at h
      split_ifs at h; cases h
      simp [tgt, List.head_append_of_ne_nil hne₁]

lemma mul?_len {p₁ p₂ p : Path Q} (h : p₁.mul? p₂ = some p) : p.len = p₁.len + p₂.len := by
  cases p₁ with
  | id v =>
    simp only [mul?_id_left] at h
    split_ifs at h; cases h; simp [len]
  | chain l₁ hne₁ hdec₁ hcomp₁ =>
    cases p₂ with
    | id w =>
      simp only [mul?_id_right] at h
      split_ifs at h; cases h; simp [len]
    | chain l₂ hne₂ hdec₂ hcomp₂ =>
      simp only [mul?] at h
      split_ifs at h; cases h; simp [len]

lemma mul?_startsWith {p₁ p₂ p : Path Q} {k : Fin Q.m}
    (h : p₁.mul? p₂ = some p) (hs : p₂.startsWith k) : p.startsWith k := by
  cases p₂ with
  | id _ => cases hs
  | chain l₂ hne₂ hdec₂ hcomp₂ =>
    cases p₁ with
    | id v =>
      simp only [mul?_id_left] at h
      split_ifs at h; cases h; exact hs
    | chain l₁ hne₁ hdec₁ hcomp₁ =>
      simp only [mul?] at h
      split_ifs at h; cases h
      simpa [startsWith, List.getLast_append_of_ne_nil _ hne₂] using hs

lemma mul?_eq_id_iff {p₁ p₂ : Path Q} {v : Fin Q.V} :
    p₁.mul? p₂ = some (.id v) ↔ p₁ = .id v ∧ p₂ = .id v := by
  constructor
  · intro h
    cases p₁ with
    | id w =>
      simp only [mul?_id_left] at h
      split_ifs at h with hwt
      cases h; simp [tgt] at hwt; exact ⟨by rw [hwt], rfl⟩
    | chain l₁ hne₁ hdec₁ hcomp₁ =>
      cases p₂ with
      | id w =>
        simp only [mul?_id_right] at h
        split_ifs at h; cases h
      | chain l₂ hne₂ hdec₂ hcomp₂ =>
        simp only [mul?] at h
        split_ifs at h; cases h
  · rintro ⟨rfl, rfl⟩
    simp [mul?_id_left, tgt]

lemma mul?_assoc (p₁ p₂ p₃ : Path Q) :
    (p₁.mul? p₂).bind (fun p => p.mul? p₃) = (p₂.mul? p₃).bind (fun p => p₁.mul? p) := by
  cases p₁ with
  | id v =>
    cases p₂ with
    | id w =>
      cases p₃ with
      | id u =>
        by_cases h1 : v = w <;> by_cases h2 : w = u
        · subst h1; subst h2; simp [mul?_id_left, tgt]
        · subst h1; simp [mul?_id_left, tgt, h2]
        · subst h2; simp [mul?_id_left, tgt, h1]
        · simp [mul?_id_left, tgt, h1, h2]
      | chain l₃ hne₃ hdec₃ hcomp₃ =>
        by_cases h1 : v = w <;> by_cases h2 : w = Q.tgt (l₃.head hne₃)
        · subst h1; simp [mul?_id_left, tgt, h2]
        · subst h1; simp [mul?_id_left, tgt, h2]
        · rw [h2] at h1; simp [mul?_id_left, tgt, h1, h2]
        · simp [mul?_id_left, tgt, h1, h2]
    | chain l₂ hne₂ hdec₂ hcomp₂ =>
      cases p₃ with
      | id u =>
        simp only [mul?_id_left, mul?_id_right, src, tgt]
        by_cases h1 : v = Q.tgt (l₂.head hne₂) <;> by_cases h2 : Q.src (l₂.getLast hne₂) = u <;>
          simp [h1, h2]
      | chain l₃ hne₃ hdec₃ hcomp₃ =>
        simp only [mul?_id_left]
        by_cases h1 : v = (Path.chain l₂ hne₂ hdec₂ hcomp₂).tgt
        · rw [if_pos h1, Option.bind_some]
          cases h23 : (Path.chain l₂ hne₂ hdec₂ hcomp₂).mul? (Path.chain l₃ hne₃ hdec₃ hcomp₃) with
          | none => rfl
          | some p =>
            simp only [Option.bind_some]
            rw [mul?_tgt h23, if_pos h1]
        · rw [if_neg h1, Option.bind_none]
          cases h23 : (Path.chain l₂ hne₂ hdec₂ hcomp₂).mul? (Path.chain l₃ hne₃ hdec₃ hcomp₃) with
          | none => rfl
          | some p =>
            simp only [Option.bind_some]
            rw [mul?_tgt h23, if_neg h1]
  | chain l₁ hne₁ hdec₁ hcomp₁ =>
    cases p₂ with
    | id w =>
      cases p₃ with
      | id u =>
        simp only [mul?_id_right, src]
        by_cases h1 : Q.src (l₁.getLast hne₁) = w <;> by_cases h2 : w = u <;>
          simp [h1, h2, mul?_id_right, src]
        subst h2; simp [h1]
      | chain l₃ hne₃ hdec₃ hcomp₃ =>
        simp only [mul?_id_right, mul?_id_left]
        by_cases h1 : (Path.chain l₁ hne₁ hdec₁ hcomp₁).src = w
        · by_cases h2 : w = (Path.chain l₃ hne₃ hdec₃ hcomp₃).tgt
          · simp [h1, h2]
          · rw [if_pos h1, if_neg h2, Option.bind_some, Option.bind_none]
            simp only [mul?]
            rw [dif_neg]
            intro ⟨_, hst⟩
            exact h2 (h1.symm.trans hst)
        · by_cases h2 : w = (Path.chain l₃ hne₃ hdec₃ hcomp₃).tgt
          · rw [if_neg h1, if_pos h2, Option.bind_none, Option.bind_some]
            simp only [mul?]
            rw [dif_neg]
            intro ⟨_, hst⟩
            exact h1 (hst.trans h2.symm)
          · simp [h1, h2]
    | chain l₂ hne₂ hdec₂ hcomp₂ =>
      cases p₃ with
      | id u =>
        simp only [mul?_id_right]
        by_cases h2 : (Path.chain l₂ hne₂ hdec₂ hcomp₂).src = u
        · rw [if_pos h2, Option.bind_some]
          cases h12 : (Path.chain l₁ hne₁ hdec₁ hcomp₁).mul? (Path.chain l₂ hne₂ hdec₂ hcomp₂) with
          | none => rfl
          | some p =>
            simp only [Option.bind_some]
            rw [mul?_src h12, if_pos h2]
        · rw [if_neg h2, Option.bind_none]
          cases h12 : (Path.chain l₁ hne₁ hdec₁ hcomp₁).mul? (Path.chain l₂ hne₂ hdec₂ hcomp₂) with
          | none => rfl
          | some p =>
            simp only [Option.bind_some]
            rw [mul?_src h12, if_neg h2]
      | chain l₃ hne₃ hdec₃ hcomp₃ =>
        simp only [mul?]
        by_cases h12 : l₁.getLast hne₁ > l₂.head hne₂ ∧ Q.src (l₁.getLast hne₁) = Q.tgt (l₂.head hne₂)
        · by_cases h23 : l₂.getLast hne₂ > l₃.head hne₃ ∧ Q.src (l₂.getLast hne₂) = Q.tgt (l₃.head hne₃)
          · rw [dif_pos h12, dif_pos h23]
            simp only [Option.bind_some]
            have h12' : (l₁ ++ l₂).getLast (List.append_ne_nil_of_left_ne_nil hne₁ l₂) > l₃.head hne₃ ∧
                Q.src ((l₁ ++ l₂).getLast (List.append_ne_nil_of_left_ne_nil hne₁ l₂)) = Q.tgt (l₃.head hne₃) := by
              simpa [List.getLast_append_of_ne_nil _ hne₂] using h23
            have h23' : l₁.getLast hne₁ > (l₂ ++ l₃).head (List.append_ne_nil_of_left_ne_nil hne₂ l₃) ∧
                Q.src (l₁.getLast hne₁) = Q.tgt ((l₂ ++ l₃).head (List.append_ne_nil_of_left_ne_nil hne₂ l₃)) := by
              simpa [List.head_append_of_ne_nil hne₂] using h12
            rw [dif_pos h12', dif_pos h23']
            congr 1
            simp only [List.append_assoc]
          · rw [dif_pos h12, dif_neg h23]
            simp only [Option.bind_some, Option.bind_none]
            rw [dif_neg]
            simpa [List.getLast_append_of_ne_nil _ hne₂] using h23
        · by_cases h23 : l₂.getLast hne₂ > l₃.head hne₃ ∧ Q.src (l₂.getLast hne₂) = Q.tgt (l₃.head hne₃)
          · rw [dif_neg h12, dif_pos h23]
            simp only [Option.bind_none, Option.bind_some]
            rw [dif_neg]
            simpa [List.head_append_of_ne_nil hne₂] using h12
          · rw [dif_neg h12, dif_neg h23]; rfl

end Path

/-- The strictly-decreasing monomial path algebra of `Q` over `K`. -/
structure Alg (Q : QuiverData) : Type u where
  coeff : Path Q → K.{u}

namespace Alg

variable {Q : QuiverData}

lemma ext_coeff {x y : Alg.{u} Q} (h : ∀ p, x.coeff p = y.coeff p) : x = y := by
  cases x; cases y; congr; funext p; exact h p

instance : Zero (Alg.{u} Q) := ⟨⟨fun _ => 0⟩⟩
instance : Add (Alg.{u} Q) := ⟨fun x y => ⟨fun p => x.coeff p + y.coeff p⟩⟩
instance : Neg (Alg.{u} Q) := ⟨fun x => ⟨fun p => -x.coeff p⟩⟩
instance : Sub (Alg.{u} Q) := ⟨fun x y => ⟨fun p => x.coeff p - y.coeff p⟩⟩
instance : SMul K.{u} (Alg.{u} Q) := ⟨fun c x => ⟨fun p => c * x.coeff p⟩⟩

@[simp] lemma zero_coeff (p : Path Q) : (0 : Alg.{u} Q).coeff p = 0 := rfl
@[simp] lemma add_coeff (x y : Alg.{u} Q) (p : Path Q) : (x + y).coeff p = x.coeff p + y.coeff p := rfl
@[simp] lemma neg_coeff (x : Alg.{u} Q) (p : Path Q) : (-x).coeff p = -x.coeff p := rfl
@[simp] lemma sub_coeff (x y : Alg.{u} Q) (p : Path Q) : (x - y).coeff p = x.coeff p - y.coeff p := rfl
@[simp] lemma smul_coeff (c : K.{u}) (x : Alg.{u} Q) (p : Path Q) : (c • x).coeff p = c * x.coeff p := rfl

instance : AddCommGroup (Alg.{u} Q) where
  add_assoc a b c := ext_coeff fun p => by simp [add_assoc]
  zero_add a := ext_coeff fun p => by simp
  add_zero a := ext_coeff fun p => by simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext_coeff fun p => by simp
  add_comm a b := ext_coeff fun p => by simp [add_comm]
  sub_eq_add_neg a b := ext_coeff fun p => by simp [sub_eq_add_neg]

lemma sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Alg.{u} Q) (p : Path Q) :
    (∑ i ∈ s, f i).coeff p = ∑ i ∈ s, (f i).coeff p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

instance : Module K.{u} (Alg.{u} Q) where
  one_smul a := ext_coeff fun p => by simp
  mul_smul c d a := ext_coeff fun p => by simp [mul_assoc]
  smul_zero c := ext_coeff fun p => by simp
  smul_add c a b := ext_coeff fun p => by simp [mul_add]
  add_smul c d a := ext_coeff fun p => by simp [add_mul]
  zero_smul a := ext_coeff fun p => by simp

noncomputable instance : One (Alg.{u} Q) :=
  ⟨⟨fun p => match p with | .id _ => 1 | .chain .. => 0⟩⟩

noncomputable instance : Mul (Alg.{u} Q) :=
  ⟨fun x y => ⟨fun p => ∑ p₁ : Path Q, ∑ p₂ : Path Q,
    if p₁.mul? p₂ = some p then x.coeff p₁ * y.coeff p₂ else 0⟩⟩

lemma one_coeff_id (v : Fin Q.V) : (1 : Alg.{u} Q).coeff (.id v) = 1 := rfl
lemma one_coeff_chain (l : List (Fin Q.m)) (hne hdec hcomp) :
    (1 : Alg.{u} Q).coeff (.chain l hne hdec hcomp) = 0 := rfl

lemma mul_coeff (x y : Alg.{u} Q) (p : Path Q) :
    (x * y).coeff p = ∑ p₁ : Path Q, ∑ p₂ : Path Q,
      if p₁.mul? p₂ = some p then x.coeff p₁ * y.coeff p₂ else 0 := rfl

lemma one_mul_alg (x : Alg.{u} Q) : (1 : Alg.{u} Q) * x = x := by
  refine ext_coeff fun p => ?_
  rw [mul_coeff]
  have h1 : ∀ p₁ : Path Q,
      (∑ p₂ : Path Q, if p₁.mul? p₂ = some p then (1 : Alg.{u} Q).coeff p₁ * x.coeff p₂ else 0) =
      if p₁ = .id p.tgt then x.coeff p else 0 := by
    intro p₁
    cases p₁ with
    | id v =>
      simp only [one_coeff_id, one_mul, Path.mul?_id_left]
      by_cases hv : v = p.tgt
      · rw [if_pos (by rw [hv])]
        have hsum : (∑ p₂ : Path Q, if (if v = p₂.tgt then some p₂ else none) = some p then x.coeff p₂ else 0) =
            ∑ p₂ : Path Q, if p₂ = p then x.coeff p₂ else 0 := by
          refine Finset.sum_congr rfl fun p₂ _ => ?_
          by_cases hp : p₂ = p
          · subst hp; simp [hv]
          · by_cases hvt : v = p₂.tgt
            · simp [hvt, hp]
            · simp [hvt, hp]
        rw [hsum]; simp
      · rw [if_neg (by intro h; cases h; exact hv rfl)]
        refine Finset.sum_eq_zero fun p₂ _ => ?_
        by_cases hvt : v = p₂.tgt
        · have hp : p₂ ≠ p := fun h => hv (by rw [← h, hvt])
          simp [hvt, hp]
        · simp [hvt]
    | chain _ _ _ _ =>
      simp [one_coeff_chain]
  simp_rw [h1]
  simp

lemma mul_one_alg (x : Alg.{u} Q) : x * (1 : Alg.{u} Q) = x := by
  refine ext_coeff fun p => ?_
  rw [mul_coeff, Finset.sum_comm]
  have h1 : ∀ p₂ : Path Q,
      (∑ p₁ : Path Q, if p₁.mul? p₂ = some p then x.coeff p₁ * (1 : Alg.{u} Q).coeff p₂ else 0) =
      if p₂ = .id p.src then x.coeff p else 0 := by
    intro p₂
    cases p₂ with
    | id w =>
      simp only [one_coeff_id, mul_one, Path.mul?_id_right]
      by_cases hw : w = p.src
      · rw [if_pos (by rw [hw])]
        have hsum : (∑ p₁ : Path Q, if (if p₁.src = w then some p₁ else none) = some p then x.coeff p₁ else 0) =
            ∑ p₁ : Path Q, if p₁ = p then x.coeff p₁ else 0 := by
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          by_cases hp : p₁ = p
          · subst hp; simp [hw]
          · by_cases hsw : p₁.src = w
            · simp [hsw, hp]
            · simp [hsw, hp]
        rw [hsum]; simp
      · rw [if_neg (by intro h; cases h; exact hw rfl)]
        refine Finset.sum_eq_zero fun p₁ _ => ?_
        by_cases hsw : p₁.src = w
        · have hp : p₁ ≠ p := fun h => hw (by rw [← h, hsw])
          simp [hsw, hp]
        · simp [hsw]
    | chain _ _ _ _ =>
      simp [one_coeff_chain]
  simp_rw [h1]
  simp

lemma mul_assoc_alg (x y z : Alg.{u} Q) : (x * y) * z = x * (y * z) := by
  refine ext_coeff fun p => ?_
  rw [mul_coeff, mul_coeff]
  have hL : (∑ p₁₂ : Path Q, ∑ p₃ : Path Q,
      if p₁₂.mul? p₃ = some p then
        (∑ p₁ : Path Q, ∑ p₂ : Path Q,
          if p₁.mul? p₂ = some p₁₂ then x.coeff p₁ * y.coeff p₂ else 0) * z.coeff p₃
      else 0) =
      ∑ p₁ : Path Q, ∑ p₂ : Path Q, ∑ p₃ : Path Q,
        if (p₁.mul? p₂).bind (fun q => q.mul? p₃) = some p then
          x.coeff p₁ * y.coeff p₂ * z.coeff p₃
        else 0 := by
    have hstep1 : ∀ p₁₂ p₃ : Path Q,
        (if p₁₂.mul? p₃ = some p then
          (∑ p₁ : Path Q, ∑ p₂ : Path Q,
            if p₁.mul? p₂ = some p₁₂ then x.coeff p₁ * y.coeff p₂ else 0) * z.coeff p₃
        else 0) =
        ∑ p₁ : Path Q, ∑ p₂ : Path Q,
          if p₁.mul? p₂ = some p₁₂ ∧ p₁₂.mul? p₃ = some p then
            x.coeff p₁ * y.coeff p₂ * z.coeff p₃
          else 0 := by
      intro p₁₂ p₃
      by_cases h : p₁₂.mul? p₃ = some p
      · rw [if_pos h, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        by_cases h' : p₁.mul? p₂ = some p₁₂ <;> simp [h, h']
      · rw [if_neg h]
        symm
        refine Finset.sum_eq_zero fun p₁ _ => Finset.sum_eq_zero fun p₂ _ => by simp [h]
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    calc ∑ p₃ : Path Q, ∑ p₁₂ : Path Q, ∑ p₁ : Path Q, ∑ p₂ : Path Q,
          (if p₁.mul? p₂ = some p₁₂ ∧ p₁₂.mul? p₃ = some p then
            x.coeff p₁ * y.coeff p₂ * z.coeff p₃ else 0)
        = ∑ p₁ : Path Q, ∑ p₂ : Path Q, ∑ p₃ : Path Q, ∑ p₁₂ : Path Q,
          (if p₁.mul? p₂ = some p₁₂ ∧ p₁₂.mul? p₃ = some p then
            x.coeff p₁ * y.coeff p₂ * z.coeff p₃ else 0) := by
          conv_lhs =>
            arg 2; ext p₃
            rw [Finset.sum_comm]
            arg 2; ext p₁
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ =>
            Finset.sum_congr rfl fun p₃ _ => ?_
          cases h12 : p₁.mul? p₂ with
          | none => simp
          | some q =>
            simp only [Option.bind_some, Option.some.injEq]
            rw [Finset.sum_eq_single q]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro h; exact absurd (Finset.mem_univ q) h
  have hR : (∑ p₁ : Path Q, ∑ p₂₃ : Path Q,
      if p₁.mul? p₂₃ = some p then
        x.coeff p₁ * (∑ p₂ : Path Q, ∑ p₃ : Path Q,
          if p₂.mul? p₃ = some p₂₃ then y.coeff p₂ * z.coeff p₃ else 0)
      else 0) =
      ∑ p₁ : Path Q, ∑ p₂ : Path Q, ∑ p₃ : Path Q,
        if (p₂.mul? p₃).bind (fun q => p₁.mul? q) = some p then
          x.coeff p₁ * y.coeff p₂ * z.coeff p₃
        else 0 := by
    have hstep1 : ∀ p₁ p₂₃ : Path Q,
        (if p₁.mul? p₂₃ = some p then
          x.coeff p₁ * (∑ p₂ : Path Q, ∑ p₃ : Path Q,
            if p₂.mul? p₃ = some p₂₃ then y.coeff p₂ * z.coeff p₃ else 0)
        else 0) =
        ∑ p₂ : Path Q, ∑ p₃ : Path Q,
          if p₂.mul? p₃ = some p₂₃ ∧ p₁.mul? p₂₃ = some p then
            x.coeff p₁ * y.coeff p₂ * z.coeff p₃
          else 0 := by
      intro p₁ p₂₃
      by_cases h : p₁.mul? p₂₃ = some p
      · rw [if_pos h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₃ _ => ?_
        by_cases h' : p₂.mul? p₃ = some p₂₃ <;> simp [h, h', mul_assoc]
      · rw [if_neg h]
        symm
        refine Finset.sum_eq_zero fun p₂ _ => Finset.sum_eq_zero fun p₃ _ => by simp [h]
    simp_rw [hstep1]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_comm]
    calc ∑ p₂ : Path Q, ∑ p₂₃ : Path Q, ∑ p₃ : Path Q,
          (if p₂.mul? p₃ = some p₂₃ ∧ p₁.mul? p₂₃ = some p then
            x.coeff p₁ * y.coeff p₂ * z.coeff p₃ else 0)
        = ∑ p₂ : Path Q, ∑ p₃ : Path Q, ∑ p₂₃ : Path Q,
          (if p₂.mul? p₃ = some p₂₃ ∧ p₁.mul? p₂₃ = some p then
            x.coeff p₁ * y.coeff p₂ * z.coeff p₃ else 0) := by
          refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun p₃ _ => ?_
          cases h23 : p₂.mul? p₃ with
          | none => simp
          | some q =>
            simp only [Option.bind_some, Option.some.injEq]
            rw [Finset.sum_eq_single q]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro h; exact absurd (Finset.mem_univ q) h
  rw [show (∑ p₁ : Path Q, ∑ p₂ : Path Q,
      if p₁.mul? p₂ = some p then (x * y).coeff p₁ * z.coeff p₂ else 0) = _ from hL]
  rw [show (∑ p₁ : Path Q, ∑ p₂ : Path Q,
      if p₁.mul? p₂ = some p then x.coeff p₁ * (y * z).coeff p₂ else 0) = _ from hR]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ =>
    Finset.sum_congr rfl fun p₃ _ => ?_
  rw [Path.mul?_assoc]

lemma left_distrib_alg (x y z : Alg.{u} Q) : x * (y + z) = x * y + x * z := by
  refine ext_coeff fun p => ?_
  simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
  split_ifs <;> simp [mul_add]

lemma right_distrib_alg (x y z : Alg.{u} Q) : (x + y) * z = x * z + y * z := by
  refine ext_coeff fun p => ?_
  simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
  split_ifs <;> simp [add_mul]

lemma zero_mul_alg (x : Alg.{u} Q) : (0 : Alg.{u} Q) * x = 0 := by
  refine ext_coeff fun p => ?_
  simp [mul_coeff]

lemma mul_zero_alg (x : Alg.{u} Q) : x * (0 : Alg.{u} Q) = 0 := by
  refine ext_coeff fun p => ?_
  simp [mul_coeff]

lemma smul_mul_assoc_alg (c : K.{u}) (x y : Alg.{u} Q) : (c • x) * y = c • (x * y) := by
  refine ext_coeff fun p => ?_
  simp only [mul_coeff, smul_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
  split_ifs <;> simp [mul_assoc]

lemma mul_smul_comm_alg (c : K.{u}) (x y : Alg.{u} Q) : x * (c • y) = c • (x * y) := by
  refine ext_coeff fun p => ?_
  simp only [mul_coeff, smul_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
  split_ifs <;> simp [mul_left_comm]

noncomputable instance : Ring (Alg.{u} Q) where
  mul_assoc := mul_assoc_alg
  one_mul := one_mul_alg
  mul_one := mul_one_alg
  left_distrib := left_distrib_alg
  right_distrib := right_distrib_alg
  zero_mul := zero_mul_alg
  mul_zero := mul_zero_alg

noncomputable instance : Algebra K.{u} (Alg.{u} Q) where
  algebraMap :=
    { toFun := fun c => c • (1 : Alg.{u} Q)
      map_one' := one_smul _ _
      map_mul' := fun c d => by
        rw [smul_mul_assoc_alg, mul_smul_comm_alg, one_mul, ← mul_smul]
      map_zero' := zero_smul _ _
      map_add' := fun c d => add_smul c d 1 }
  commutes' c x := by
    change (c • (1 : Alg.{u} Q)) * x = x * (c • (1 : Alg.{u} Q))
    rw [smul_mul_assoc_alg, mul_smul_comm_alg, one_mul, mul_one]
  smul_def' c x := by
    change c • x = (c • (1 : Alg.{u} Q)) * x
    rw [smul_mul_assoc_alg, one_mul]

/-- Linear equivalence `Alg Q ≃ₗ[K] (Path Q → K)`, giving finite-dimensionality. -/
def equivFun (Q : QuiverData) : Alg.{u} Q ≃ₗ[K.{u}] (Path Q → K.{u}) where
  toFun := Alg.coeff
  invFun := Alg.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : Module.Finite K.{u} (Alg.{u} Q) :=
  Module.Finite.equiv (equivFun Q).symm

/-- Basis element corresponding to a path `p`. -/
def basis (p : Path Q) : Alg.{u} Q :=
  ⟨fun q => if q = p then 1 else 0⟩

/-- Vertex idempotent `e v`. -/
def e (v : Fin Q.V) : Alg.{u} Q := basis (.id v)

/-- Arrow generator `arr k`. -/
def arr (k : Fin Q.m) : Alg.{u} Q := basis (.arrow k)

@[simp] lemma basis_coeff (p q : Path Q) :
    (basis.{u} (Q := Q) p).coeff q = if q = p then 1 else 0 := rfl

lemma algebraMap_coeff_id (c : K.{u}) (v : Fin Q.V) :
    (algebraMap K.{u} (Alg.{u} Q) c).coeff (.id v) = c := by
  change (c • (1 : Alg.{u} Q)).coeff (.id v) = c
  simp [one_coeff_id]

lemma mul_coeff_id (x y : Alg.{u} Q) (v : Fin Q.V) :
    (x * y).coeff (.id v) = x.coeff (.id v) * y.coeff (.id v) := by
  rw [mul_coeff]
  rw [Finset.sum_eq_single (.id v)]
  · rw [Finset.sum_eq_single (.id v)]
    · simp [Path.mul?_id_left, Path.tgt]
    · intro p₂ _ hp₂
      have h : (Path.id v).mul? p₂ ≠ some (.id v) := by
        rw [ne_eq, Path.mul?_eq_id_iff]; tauto
      simp [h]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro p₁ _ hp₁
    refine Finset.sum_eq_zero fun p₂ _ => ?_
    have h : p₁.mul? p₂ ≠ some (.id v) := by
      rw [ne_eq, Path.mul?_eq_id_iff]; tauto
    simp [h]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_basis_coeff (x : Alg.{u} Q) (q p : Path Q) :
    (x * basis q).coeff p = ∑ p₁ : Path Q, if p₁.mul? q = some p then x.coeff p₁ else 0 := by
  rw [mul_coeff]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [Finset.sum_eq_single q]
  · simp [basis_coeff]
  · intro p₂ _ hp₂; simp [basis_coeff, hp₂]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma basis_mul_coeff (q : Path Q) (x : Alg.{u} Q) (p : Path Q) :
    (basis q * x).coeff p = ∑ p₂ : Path Q, if q.mul? p₂ = some p then x.coeff p₂ else 0 := by
  rw [mul_coeff]
  rw [Finset.sum_eq_single q]
  · refine Finset.sum_congr rfl fun p₂ _ => by simp [basis_coeff]
  · intro p₁ _ hp₁
    refine Finset.sum_eq_zero fun p₂ _ => by simp [basis_coeff, hp₁]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma basis_mul_basis (p₁ p₂ : Path Q) :
    basis.{u} p₁ * basis.{u} p₂ = match p₁.mul? p₂ with | some p => basis.{u} p | none => 0 := by
  refine ext_coeff fun p => ?_
  rw [basis_mul_coeff]
  rw [Finset.sum_eq_single p₂]
  · cases h : p₁.mul? p₂ with
    | none => simp
    | some q => simp [basis_coeff, eq_comm]
  · intro q _ hq; simp [basis_coeff, hq]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_e_coeff (x : Alg.{u} Q) (v : Fin Q.V) (p : Path Q) :
    (x * e v).coeff p = if p.src = v then x.coeff p else 0 := by
  rw [e, mul_basis_coeff]
  by_cases hp : p.src = v
  · rw [if_pos hp, Finset.sum_eq_single p]
    · simp [Path.mul?_id_right, hp]
    · intro p₁ _ hp₁
      split_ifs with h
      · rw [Path.mul?_id_right] at h
        split_ifs at h
        cases h; exact absurd rfl hp₁
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hp]
    refine Finset.sum_eq_zero fun p₁ _ => ?_
    split_ifs with h
    · rw [Path.mul?_id_right] at h
      split_ifs at h with hs
      cases h; exact absurd hs hp
    · rfl

lemma e_mul_e (v w : Fin Q.V) : e.{u} (Q := Q) v * e.{u} w = if v = w then e.{u} v else 0 := by
  rw [e, e, basis_mul_basis, Path.mul?_id_left]
  by_cases h : v = w
  · subst h; simp [Path.tgt]
  · simp [Path.tgt, h]

lemma sum_e : (∑ v : Fin Q.V, e.{u} (Q := Q) v) = 1 := by
  refine ext_coeff fun p => ?_
  rw [sum_coeff]
  cases p with
  | id v =>
    rw [one_coeff_id, Finset.sum_eq_single v]
    · simp [e]
    · intro w _ hw; simp [e, Ne.symm hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  | chain _ _ _ _ =>
    rw [one_coeff_chain]
    refine Finset.sum_eq_zero fun w _ => by simp [e]

lemma arr_ne_zero (k : Fin Q.m) : arr.{u} (Q := Q) k ≠ 0 := by
  intro h
  have := congr_arg (fun x : Alg.{u} Q => x.coeff (.arrow k)) h
  simp [arr] at this

/-- An element has minimum path length `≥ r` (forms the `r`-th power of the radical). -/
def hasMinLen (r : ℕ) (a : Alg.{u} Q) : Prop :=
  ∀ p : Path Q, p.len < r → a.coeff p = 0

lemma hasMinLen_zero (a : Alg.{u} Q) : hasMinLen 0 a := fun _ h => absurd h (Nat.not_lt_zero _)

lemma hasMinLen_mono {r s : ℕ} (hrs : r ≤ s) {a : Alg.{u} Q} (h : hasMinLen s a) :
    hasMinLen r a := fun p hp => h p (lt_of_lt_of_le hp hrs)

lemma hasMinLen_mul {r s : ℕ} {a b : Alg.{u} Q} (ha : hasMinLen r a) (hb : hasMinLen s b) :
    hasMinLen (r + s) (a * b) := by
  intro p hp
  rw [mul_coeff]
  refine Finset.sum_eq_zero fun p₁ _ => Finset.sum_eq_zero fun p₂ _ => ?_
  split_ifs with hmul
  · have hlen := Path.mul?_len hmul
    by_cases h1 : p₁.len < r
    · simp [ha p₁ h1]
    · have h2 : p₂.len < s := by omega
      simp [hb p₂ h2]
  · rfl

lemma eq_zero_of_hasMinLen_m_succ {a : Alg.{u} Q} (h : hasMinLen (Q.m + 1) a) : a = 0 :=
  ext_coeff fun p => h p (Nat.lt_succ_of_le p.len_le_m)

lemma hasMinLen_one_iff (a : Alg.{u} Q) :
    hasMinLen 1 a ↔ ∀ v : Fin Q.V, a.coeff (.id v) = 0 := by
  constructor
  · intro h v; exact h (.id v) (by simp [Path.len])
  · intro h p hp
    cases p with
    | id v => exact h v
    | chain l hne _ _ =>
      have : 0 < l.length := List.length_pos_of_ne_nil hne
      simp [Path.len] at hp
      exact absurd hp hne

lemma mul_arr_coeff_arrow (x : Alg.{u} Q) (k : Fin Q.m) :
    (x * arr.{u} k).coeff (.arrow k) = x.coeff (.id (Q.tgt k)) := by
  rw [arr, mul_basis_coeff]
  rw [Finset.sum_eq_single (.id (Q.tgt k))]
  · simp [Path.mul?_id_left]
  · intro p₁ _ hp₁
    split_ifs with h
    · have hlen := Path.mul?_len h
      cases p₁ with
      | id v =>
        rw [Path.mul?_id_left, Path.arrow_tgt] at h
        by_cases hv : v = Q.tgt k
        · exact absurd (by rw [hv]) hp₁
        · rw [if_neg hv] at h; cases h
      | chain l₁ hne₁ _ _ =>
        have hpos : 0 < l₁.length := List.length_pos_of_ne_nil hne₁
        change 1 = l₁.length + 1 at hlen
        omega
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

lemma arr_mul_coeff_arrow (k : Fin Q.m) (x : Alg.{u} Q) :
    (arr.{u} k * x).coeff (.arrow k) = x.coeff (.id (Q.src k)) := by
  rw [arr, basis_mul_coeff]
  rw [Finset.sum_eq_single (.id (Q.src k))]
  · simp [Path.mul?_id_right]
  · intro p₂ _ hp₂
    split_ifs with h
    · have hlen := Path.mul?_len h
      cases p₂ with
      | id w =>
        rw [Path.mul?_id_right, Path.arrow_src] at h
        by_cases hw : Q.src k = w
        · exact absurd (by rw [← hw]) hp₂
        · rw [if_neg hw] at h; cases h
      | chain l₂ hne₂ _ _ =>
        have hpos : 0 < l₂.length := List.length_pos_of_ne_nil hne₂
        change 1 = 1 + l₂.length at hlen
        omega
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

lemma arr_mul_arr_eq_zero_of_le {j k : Fin Q.m} (hjk : j ≤ k) :
    arr.{u} (Q := Q) j * arr.{u} k = 0 := by
  rw [arr, arr, basis_mul_basis]
  simp only [Path.arrow, Path.mul?]
  rw [dif_neg]
  intro ⟨hgt, _⟩
  exact not_lt_of_ge hjk hgt

end Alg

/-! ### Path factorization lemmas for right multiplication by an arrow -/

namespace Path

variable {Q : QuiverData}

lemma validChain_append_singleton_src {l : List (Fin Q.m)} {k : Fin Q.m}
    (hl : l ≠ []) (hv : ValidChain Q (l ++ [k])) :
    Q.src (l.getLast hl) = Q.tgt k := by
  induction l with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil => simpa [ValidChain] using hv.1
    | cons b rest' =>
      exact ih (List.cons_ne_nil b rest') hv.2

lemma mul?_arrow_injective {p₁ p₂ p : Path Q} {k : Fin Q.m}
    (h₁ : p₁.mul? (.arrow k) = some p) (h₂ : p₂.mul? (.arrow k) = some p) : p₁ = p₂ := by
  cases p₁ with
  | id v =>
    rw [mul?_id_left, arrow_tgt] at h₁
    by_cases hv : v = Q.tgt k
    · rw [if_pos hv] at h₁
      injection h₁ with hp
      subst hp
      cases p₂ with
      | id w =>
        rw [mul?_id_left, arrow_tgt] at h₂
        by_cases hw : w = Q.tgt k
        · rw [hv, hw]
        · rw [if_neg hw] at h₂; cases h₂
      | chain l₂ hne₂ _ _ =>
        have hlen := mul?_len h₂
        have hpos : 0 < l₂.length := List.length_pos_of_ne_nil hne₂
        change 1 = l₂.length + 1 at hlen
        omega
    · rw [if_neg hv] at h₁; cases h₁
  | chain l₁ hne₁ hdec₁ hcomp₁ =>
    simp only [arrow, mul?] at h₁
    by_cases hc₁ : l₁.getLast hne₁ > ([k].head (List.cons_ne_nil k [])) ∧
        Q.src (l₁.getLast hne₁) = Q.tgt ([k].head (List.cons_ne_nil k []))
    · rw [dif_pos hc₁] at h₁
      injection h₁ with hp
      subst hp
      cases p₂ with
      | id w =>
        have hlen := mul?_len h₂
        have hpos : 0 < l₁.length := List.length_pos_of_ne_nil hne₁
        change (l₁ ++ [k]).length = 0 + 1 at hlen
        rw [List.length_append] at hlen
        change l₁.length + 1 = 0 + 1 at hlen
        omega
      | chain l₂ hne₂ hdec₂ hcomp₂ =>
        simp only [arrow, mul?] at h₂
        by_cases hc₂ : l₂.getLast hne₂ > ([k].head (List.cons_ne_nil k [])) ∧
            Q.src (l₂.getLast hne₂) = Q.tgt ([k].head (List.cons_ne_nil k []))
        · rw [dif_pos hc₂] at h₂
          injection h₂ with h₂'
          injection h₂' with heq
          have h12 : l₁ = l₂ := List.append_cancel_right heq.symm
          subst h12; rfl
        · rw [dif_neg hc₂] at h₂; cases h₂
    · rw [dif_neg hc₁] at h₁; cases h₁

lemma exists_mul?_arrow_eq {p : Path Q} {k : Fin Q.m} (h : p.startsWith k) :
    ∃ p₁ : Path Q, p₁.mul? (.arrow k) = some p := by
  cases p with
  | id _ => cases h
  | chain l hne hdec hcomp =>
    simp only [startsWith] at h
    have hsplit : l.dropLast ++ [k] = l := by
      rw [← h]
      exact List.dropLast_append_getLast hne
    by_cases hdl : l.dropLast = []
    · refine ⟨.id (Q.tgt k), ?_⟩
      rw [mul?_id_left, arrow_tgt, if_pos rfl]
      congr 1
      have hl : l = [k] := by simpa [hdl] using hsplit.symm
      subst hl; rfl
    · have hdec1 : l.dropLast.Pairwise (· > ·) := by
        rw [← hsplit, List.pairwise_append] at hdec
        exact hdec.1
      have hcomp1 : ValidChain Q l.dropLast := by
        rw [← hsplit] at hcomp
        exact validChain_append_left hcomp
      have hgt : l.dropLast.getLast hdl > k := by
        rw [← hsplit, List.pairwise_append] at hdec
        exact hdec.2.2 _ (List.getLast_mem hdl) k (by simp)
      have hst : Q.src (l.dropLast.getLast hdl) = Q.tgt k := by
        rw [← hsplit] at hcomp
        exact validChain_append_singleton_src hdl hcomp
      refine ⟨.chain l.dropLast hdl hdec1 hcomp1, ?_⟩
      simp only [arrow, mul?]
      rw [dif_pos ⟨hgt, hst⟩]
      congr 1
      simp only [chain.injEq]
      exact hsplit

lemma mul?_arrow_eq_none_of_src_ne {p₁ : Path Q} {k : Fin Q.m} (h : p₁.src ≠ Q.tgt k) :
    p₁.mul? (.arrow k) = none := by
  cases p₁ with
  | id v =>
    simp only [src] at h
    rw [mul?_id_left, arrow_tgt, if_neg h]
  | chain l₁ hne₁ _ _ =>
    simp only [src] at h
    simp only [arrow, mul?]
    rw [dif_neg]
    intro ⟨_, hst⟩
    exact h hst

end Path

/-! ### Projective dimension helpers in `ModuleCat` -/

section PDHelpers

variable {R : Type u} [Ring R]

/-- Promote a linear equivalence to an isomorphism in `ModuleCat`. -/
def linearEquivToIso {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    ModuleCat.of R M ≅ ModuleCat.of R N where
  hom := ModuleCat.ofHom e.toLinearMap
  inv := ModuleCat.ofHom e.symm.toLinearMap
  hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun x => e.symm_apply_apply x)
  inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun y => e.apply_symm_apply y)

lemma hasProjectiveDimensionLT_of_linearEquiv {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (d : ℕ)
    [HasProjectiveDimensionLT (ModuleCat.of R M) d] :
    HasProjectiveDimensionLT (ModuleCat.of R N) d :=
  hasProjectiveDimensionLT_of_iso (linearEquivToIso e) d

lemma hasProjectiveDimensionLT_of_retract {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (i : M →ₗ[R] N) (r : N →ₗ[R] M)
    (hri : r.comp i = LinearMap.id) (d : ℕ)
    [HasProjectiveDimensionLT (ModuleCat.of R N) d] :
    HasProjectiveDimensionLT (ModuleCat.of R M) d :=
  (Retract.mk (ModuleCat.ofHom i) (ModuleCat.ofHom r) (ModuleCat.hom_ext hri)).hasProjectiveDimensionLT d

lemma projective_of_retract_linear {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (i : M →ₗ[R] N) (r : N →ₗ[R] M)
    (hri : r.comp i = LinearMap.id) [Projective (ModuleCat.of R N)] :
    Projective (ModuleCat.of R M) := by
  have : HasProjectiveDimensionLT (ModuleCat.of R M) 1 :=
    hasProjectiveDimensionLT_of_retract i r hri 1
  exact projective_iff_hasProjectiveDimensionLT_one.mpr this

lemma isZero_of_subsingleton (M : Type u) [AddCommGroup M] [Module R M] [Subsingleton M] :
    Limits.IsZero (ModuleCat.of R M) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)

lemma hasProjectiveDimensionLT_of_subsingleton (M : Type u) [AddCommGroup M] [Module R M]
    [Subsingleton M] (d : ℕ) :
    HasProjectiveDimensionLT (ModuleCat.of R M) d := by
  have : HasProjectiveDimensionLT (ModuleCat.of R M) 0 :=
    (isZero_of_subsingleton (R := R) M).hasProjectiveDimensionLT_zero
  exact hasProjectiveDimensionLT_of_ge _ 0 d (Nat.zero_le d)

lemma mk_shortExact {A B C : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hfg : g.comp f = 0)
    (hinj : Function.Injective f) (hsurj : Function.Surjective g)
    (hex : ∀ b, g b = 0 → ∃ a, f a = b) :
    (ShortComplex.moduleCatMk f g hfg).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).mpr hex
  mono_f := (ModuleCat.mono_iff_injective _).mpr hinj
  epi_g := (ModuleCat.epi_iff_surjective _).mpr hsurj

lemma hasProjectiveDimensionLT_prod (M N : Type u) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (d : ℕ)
    [hM : HasProjectiveDimensionLT (ModuleCat.of R M) d]
    [hN : HasProjectiveDimensionLT (ModuleCat.of R N) d] :
    HasProjectiveDimensionLT (ModuleCat.of R (M × N)) d := by
  have hS : (ShortComplex.moduleCatMk (LinearMap.inl R M N) (LinearMap.snd R M N)
      (by ext; simp)).ShortExact :=
    mk_shortExact _ _ _
      (fun _ _ h => congr_arg Prod.fst h)
      (fun y => ⟨(0, y), rfl⟩)
      (fun ⟨x, y⟩ hy => ⟨x, Prod.ext rfl hy.symm⟩)
  exact hS.hasProjectiveDimensionLT_X₂ d hM hN

lemma hasProjectiveDimensionLT_pi_fin (n : ℕ) (M : Fin n → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (d : ℕ)
    (hM : ∀ i, HasProjectiveDimensionLT (ModuleCat.of R (M i)) d) :
    HasProjectiveDimensionLT (ModuleCat.of R ((i : Fin n) → M i)) d := by
  induction n with
  | zero => exact hasProjectiveDimensionLT_of_subsingleton _ d
  | succ n ih =>
    have : HasProjectiveDimensionLT (ModuleCat.of R (M 0)) d := hM 0
    have : HasProjectiveDimensionLT (ModuleCat.of R ((i : Fin n) → M i.succ)) d :=
      ih (fun i => M i.succ) (fun i => hM i.succ)
    have : HasProjectiveDimensionLT (ModuleCat.of R (M 0 × ((i : Fin n) → M i.succ))) d :=
      hasProjectiveDimensionLT_prod (R := R) _ _ d
    let e : (M 0 × ((i : Fin n) → M i.succ)) ≃ₗ[R] ((i : Fin (n + 1)) → M i) :=
      { toFun := fun p i => Fin.cases p.1 p.2 i
        invFun := fun f => (f 0, fun i => f i.succ)
        left_inv := fun ⟨a, g⟩ => by ext <;> rfl
        right_inv := fun f => by
          funext i
          refine Fin.cases rfl (fun _ => rfl) i
        map_add' := fun p q => by
          funext i
          refine Fin.cases rfl (fun _ => rfl) i
        map_smul' := fun r p => by
          funext i
          refine Fin.cases rfl (fun _ => rfl) i }
    exact hasProjectiveDimensionLT_of_linearEquiv e d

/-- Transport along equality of indices in a family of `R`-modules. -/
def piCastEquiv {α : Type} {M : α → Type u} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {a b : α} (h : a = b) : M a ≃ₗ[R] M b := by
  subst h; exact LinearEquiv.refl R (M a)

lemma piCastEquiv_apply_eq {α : Type} {M : α → Type u} [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] (g : (i : α) → M i) {a b : α} (h : a = b) :
    piCastEquiv (R := R) h (g a) = g b := by
  subst h; rfl

lemma hasProjectiveDimensionLT_pi_of_forall {ι : Type} [Fintype ι] (M : ι → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (d : ℕ)
    (hM : ∀ i, HasProjectiveDimensionLT (ModuleCat.of R (M i)) d) :
    HasProjectiveDimensionLT (ModuleCat.of R ((i : ι) → M i)) d := by
  let eqv := Fintype.equivFin ι
  have : HasProjectiveDimensionLT (ModuleCat.of R ((j : Fin (Fintype.card ι)) → M (eqv.symm j))) d :=
    hasProjectiveDimensionLT_pi_fin (Fintype.card ι) (fun j => M (eqv.symm j)) d (fun j => hM (eqv.symm j))
  let e : ((j : Fin (Fintype.card ι)) → M (eqv.symm j)) ≃ₗ[R] ((i : ι) → M i) :=
    { toFun := fun f i => piCastEquiv (R := R) (eqv.symm_apply_apply i) (f (eqv i))
      invFun := fun g j => g (eqv.symm j)
      left_inv := fun f => by
        funext j
        change piCastEquiv (R := R) (eqv.symm_apply_apply (eqv.symm j))
          (f (eqv (eqv.symm j))) = f j
        have hj : eqv (eqv.symm j) = j := eqv.apply_symm_apply j
        have hstep : piCastEquiv (R := R) (congr_arg eqv.symm hj) (f (eqv (eqv.symm j))) = f j := by
          generalize eqv (eqv.symm j) = j' at hj ⊢
          subst hj; rfl
        exact hstep
      right_inv := fun g => by
        funext i
        exact piCastEquiv_apply_eq (R := R) g (eqv.symm_apply_apply i)
      map_add' := fun f₁ f₂ => by
        funext i
        exact (piCastEquiv (R := R) (eqv.symm_apply_apply i)).map_add (f₁ (eqv i)) (f₂ (eqv i))
      map_smul' := fun r f => by
        funext i
        exact (piCastEquiv (R := R) (eqv.symm_apply_apply i)).map_smul r (f (eqv i)) }
  exact hasProjectiveDimensionLT_of_linearEquiv e d

lemma hasProjectiveDimensionLT_of_pi {ι : Type} [DecidableEq ι] (M : ι → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (i : ι) (d : ℕ)
    [HasProjectiveDimensionLT (ModuleCat.of R ((j : ι) → M j)) d] :
    HasProjectiveDimensionLT (ModuleCat.of R (M i)) d :=
  hasProjectiveDimensionLT_of_retract
    (LinearMap.single R M i) (LinearMap.proj i)
    (LinearMap.ext fun x => by simp) d

/-- Pushing a short exact sequence through `I →₀ -` preserves exactness. -/
lemma shortExact_finsupp {A B C : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (I : Type u) (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hfg : g.comp f = 0)
    (hinj : Function.Injective f) (hsurj : Function.Surjective g)
    (hex : ∀ b, g b = 0 → ∃ a, f a = b) :
    (ShortComplex.moduleCatMk
      (Finsupp.mapRange.linearMap (α := I) f)
      (Finsupp.mapRange.linearMap (α := I) g)
      (LinearMap.ext fun x => Finsupp.ext fun i => by
        change g (f (x i)) = 0
        exact LinearMap.congr_fun hfg (x i))).ShortExact := by
  classical
  refine mk_shortExact _ _ _ ?_ ?_ ?_
  · intro x₁ x₂ h
    ext i
    apply hinj
    have := Finsupp.ext_iff.mp h i
    simpa using this
  · intro z
    let y : I →₀ B := Finsupp.onFinset z.support
      (fun i => if h : z i = 0 then 0 else Classical.choose (hsurj (z i)))
      (fun i hi => by
        by_contra hnot
        have hz : z i = 0 := by simpa [Finsupp.mem_support_iff] using hnot
        exact hi (by simp [hz]))
    refine ⟨y, ?_⟩
    ext i
    change g (if h : z i = 0 then 0 else Classical.choose (hsurj (z i))) = z i
    split_ifs with h
    · rw [map_zero, h]
    · exact Classical.choose_spec (hsurj (z i))
  · intro y hy
    have hyi : ∀ i, g (y i) = 0 := fun i => by
      have := Finsupp.ext_iff.mp hy i
      simpa using this
    let x : I →₀ A := Finsupp.onFinset y.support
      (fun i => if h : y i = 0 then 0 else Classical.choose (hex (y i) (hyi i)))
      (fun i hi => by
        by_contra hnot
        have hy0 : y i = 0 := by simpa [Finsupp.mem_support_iff] using hnot
        exact hi (by simp [hy0]))
    refine ⟨x, ?_⟩
    ext i
    change f (if h : y i = 0 then 0 else Classical.choose (hex (y i) (hyi i))) = y i
    split_ifs with h
    · rw [map_zero, h]
    · exact Classical.choose_spec (hex (y i) (hyi i))

/-- `I →₀ ((j : ι) → M j)` distributes over a finite product `ι`. -/
noncomputable def finsuppPiEquiv {ι : Type} [Fintype ι] (I : Type u) (M : ι → Type u)
    [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)] :
    (I →₀ ((j : ι) → M j)) ≃ₗ[R] ((j : ι) → (I →₀ M j)) := by
  classical
  exact
    { toFun := fun f j => Finsupp.mapRange.linearMap (LinearMap.proj (R := R) j) f
      invFun := fun g =>
        Finsupp.onFinset (Finset.univ.biUnion fun j : ι => (g j).support)
          (fun i j => g j i)
          (fun i hi => by
            have ⟨j, hj⟩ : ∃ j, g j i ≠ 0 := by
              by_contra hall
              push Not at hall
              exact hi (funext hall)
            exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finsupp.mem_support_iff.mpr hj⟩)
      left_inv := fun f => by
        ext i j; rfl
      right_inv := fun g => by
        funext j; ext i; rfl
      map_add' := fun f₁ f₂ => by
        funext j; ext i; rfl
      map_smul' := fun r f => by
        funext j; ext i; rfl }

end PDHelpers

/-! ### Simple modules, radical filtration, and classification -/

section Simples

variable (Q : QuiverData)

/-- The 1-dimensional simple left `Alg Q`-module at vertex `v`. -/
structure SimpleMod (_v : Fin Q.V) : Type u where
  val : K.{u}

namespace SimpleMod

lemma ext_val {v : Fin Q.V} {x y : SimpleMod.{u} Q v} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance (v : Fin Q.V) : Zero (SimpleMod.{u} Q v) := ⟨⟨0⟩⟩
instance (v : Fin Q.V) : Add (SimpleMod.{u} Q v) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance (v : Fin Q.V) : Neg (SimpleMod.{u} Q v) := ⟨fun x => ⟨-x.val⟩⟩
instance (v : Fin Q.V) : Sub (SimpleMod.{u} Q v) := ⟨fun x y => ⟨x.val - y.val⟩⟩

@[simp] lemma zero_val (v : Fin Q.V) : (0 : SimpleMod.{u} Q v).val = 0 := rfl
@[simp] lemma add_val {v : Fin Q.V} (x y : SimpleMod.{u} Q v) : (x + y).val = x.val + y.val := rfl
@[simp] lemma neg_val {v : Fin Q.V} (x : SimpleMod.{u} Q v) : (-x).val = -x.val := rfl
@[simp] lemma sub_val {v : Fin Q.V} (x y : SimpleMod.{u} Q v) : (x - y).val = x.val - y.val := rfl

instance (v : Fin Q.V) : AddCommGroup (SimpleMod.{u} Q v) where
  add_assoc a b c := ext_val Q (add_assoc _ _ _)
  zero_add a := ext_val Q (zero_add _)
  add_zero a := ext_val Q (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext_val Q (neg_add_cancel _)
  add_comm a b := ext_val Q (add_comm _ _)
  sub_eq_add_neg a b := ext_val Q (sub_eq_add_neg _ _)

noncomputable instance (v : Fin Q.V) : Module (Alg.{u} Q) (SimpleMod.{u} Q v) where
  smul a c := ⟨a.coeff (.id v) * c.val⟩
  one_smul c := ext_val Q (by show (1 : Alg.{u} Q).coeff (.id v) * c.val = c.val; simp [Alg.one_coeff_id])
  mul_smul a b c := ext_val Q (by
    show (a * b).coeff (.id v) * c.val = a.coeff (.id v) * (b.coeff (.id v) * c.val)
    rw [Alg.mul_coeff_id, mul_assoc])
  smul_zero a := ext_val Q (mul_zero _)
  smul_add a c d := ext_val Q (mul_add _ _ _)
  add_smul a b c := ext_val Q (by
    show (a + b).coeff (.id v) * c.val = a.coeff (.id v) * c.val + b.coeff (.id v) * c.val
    rw [Alg.add_coeff, add_mul])
  zero_smul c := ext_val Q (by show (0 : Alg.{u} Q).coeff (.id v) * c.val = 0; simp)

@[simp] lemma smul_val {v : Fin Q.V} (a : Alg.{u} Q) (c : SimpleMod.{u} Q v) :
    (a • c).val = a.coeff (.id v) * c.val := rfl

end SimpleMod

/-- `SimpleMod Q v` as an object of `ModuleCat (Alg Q)`. -/
noncomputable abbrev S (v : Fin Q.V) : ModuleCat.{u} (Alg.{u} Q) :=
  ModuleCat.of (Alg.{u} Q) (SimpleMod.{u} Q v)

lemma simple_S (v : Fin Q.V) : Simple (S.{u} Q v) := by
  rw [S, _root_.simple_iff_isSimpleModule, isSimpleModule_iff]
  have : Nontrivial (Submodule (Alg.{u} Q) (SimpleMod.{u} Q v)) := by
    refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
    have h1 : (⟨1⟩ : SimpleMod.{u} Q v) ∈ (⊥ : Submodule (Alg.{u} Q) (SimpleMod.{u} Q v)) := by
      rw [h]; trivial
    have hv := congr_arg SimpleMod.val ((Submodule.mem_bot _).mp h1)
    exact one_ne_zero hv
  refine ⟨fun N => ?_⟩
  by_cases hbot : N = ⊥
  · left; exact hbot
  · right
    rw [eq_top_iff]
    have ⟨c, hcN, hc0⟩ : ∃ c ∈ N, c.val ≠ 0 := by
      by_contra h
      push Not at h
      apply hbot
      ext x
      simp only [Submodule.mem_bot]
      exact ⟨fun hx => SimpleMod.ext_val Q (h x hx), fun hx => by rw [hx]; exact N.zero_mem⟩
    intro d _
    have hd : (algebraMap K.{u} (Alg.{u} Q) (d.val * c.val⁻¹)) • c = d := by
      apply SimpleMod.ext_val Q
      rw [SimpleMod.smul_val, Alg.algebraMap_coeff_id, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    rw [← hd]
    exact N.smul_mem _ hcN

lemma S_not_iso_of_ne {v w : Fin Q.V} (h : v ≠ w) : IsEmpty (S.{u} Q v ≅ S.{u} Q w) := by
  refine ⟨fun iso => ?_⟩
  let f : SimpleMod.{u} Q v →ₗ[Alg.{u} Q] SimpleMod.{u} Q w := iso.hom.hom
  let g : SimpleMod.{u} Q w →ₗ[Alg.{u} Q] SimpleMod.{u} Q v := iso.inv.hom
  let oneV : SimpleMod.{u} Q v := ⟨1⟩
  have h1 : g (f oneV) = oneV :=
    LinearMap.congr_fun (congr_arg ModuleCat.Hom.hom iso.hom_inv_id) oneV
  have hf0 : f oneV = 0 := by
    have he1 : Alg.e.{u} (Q := Q) v • oneV = oneV := by
      apply SimpleMod.ext_val Q
      simp [oneV, Alg.e]
    apply SimpleMod.ext_val Q
    calc (f oneV).val = (f (Alg.e.{u} v • oneV)).val := by rw [he1]
      _ = (Alg.e.{u} v • f oneV).val := by rw [f.map_smul]
      _ = (Alg.e.{u} v).coeff (.id w) * (f oneV).val := rfl
      _ = 0 := by
        have hne : Path.id (Q := Q) w ≠ Path.id v := fun heq => h (by cases heq; rfl)
        simp [Alg.e, hne]
  rw [hf0, map_zero] at h1
  exact zero_ne_one (congr_arg SimpleMod.val h1)

/-- The `r`-th radical filtration submodule `J^r M`. -/
noncomputable def radPow (M : Type u) [AddCommGroup M] [Module (Alg.{u} Q) M] (r : ℕ) :
    Submodule (Alg.{u} Q) M :=
  Submodule.span (Alg.{u} Q) { y : M | ∃ (a : Alg.{u} Q) (x : M), Alg.hasMinLen r a ∧ y = a • x }

lemma radPow_zero (M : Type u) [AddCommGroup M] [Module (Alg.{u} Q) M] :
    radPow Q M 0 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  exact Submodule.subset_span ⟨1, x, Alg.hasMinLen_zero 1, (one_smul _ x).symm⟩

lemma radPow_m_succ (M : Type u) [AddCommGroup M] [Module (Alg.{u} Q) M] :
    radPow Q M (Q.m + 1) = ⊥ := by
  rw [radPow, Submodule.span_eq_bot]
  rintro y ⟨a, x, ha, rfl⟩
  rw [Alg.eq_zero_of_hasMinLen_m_succ ha, zero_smul]

lemma radPow_antitone (M : Type u) [AddCommGroup M] [Module (Alg.{u} Q) M] (r : ℕ) :
    radPow Q M (r + 1) ≤ radPow Q M r := by
  refine Submodule.span_mono ?_
  rintro y ⟨a, x, ha, rfl⟩
  exact ⟨a, x, Alg.hasMinLen_mono (Nat.le_succ r) ha, rfl⟩

lemma radPow_smul_mem {M : Type u} [AddCommGroup M] [Module (Alg.{u} Q) M] {r : ℕ}
    {a : Alg.{u} Q} (ha : Alg.hasMinLen 1 a) {y : M} (hy : y ∈ radPow Q M r) :
    a • y ∈ radPow Q M (r + 1) := by
  let T : Submodule (Alg.{u} Q) M :=
    { carrier := { z : M | ∀ b : Alg.{u} Q, Alg.hasMinLen 1 b → b • z ∈ radPow Q M (r + 1) }
      zero_mem' := fun b _ => by simp
      add_mem' := fun {z₁ z₂} hz₁ hz₂ b hb => by
        rw [smul_add]; exact Submodule.add_mem _ (hz₁ b hb) (hz₂ b hb)
      smul_mem' := fun c {z} hz b hb => by
        rw [← mul_smul]
        have hbc : Alg.hasMinLen 1 (b * c) := by
          simpa using Alg.hasMinLen_mul hb (Alg.hasMinLen_zero c)
        exact hz (b * c) hbc }
  have hle : radPow Q M r ≤ T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨c, x, hc, rfl⟩ b hb
    rw [← mul_smul]
    refine Submodule.subset_span ⟨b * c, x, ?_, rfl⟩
    simpa [Nat.add_comm] using Alg.hasMinLen_mul hb hc
  exact hle hy a ha

lemma rad_annihilates_of_simple (M : ModuleCat.{u} (Alg.{u} Q)) (hM : Simple M) :
    ∀ a : Alg.{u} Q, Alg.hasMinLen 1 a → ∀ x : M, a • x = 0 := by
  have : IsSimpleModule (Alg.{u} Q) M := (_root_.simple_iff_isSimpleModule' M).mp hM
  have hbot : radPow Q M 1 = ⊥ := by
    rcases (isSimpleModule_iff (Alg.{u} Q) M).mp this |>.eq_bot_or_eq_top (radPow Q M 1) with h | htop
    · exact h
    · exfalso
      have hall : ∀ r, radPow Q M r = ⊤ := by
        intro r
        induction r with
        | zero => exact radPow_zero Q M
        | succ r ih =>
          rw [eq_top_iff, ← htop]
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨a, x, ha, rfl⟩
          exact radPow_smul_mem Q ha (by rw [ih]; trivial)
      have hcontr : (⊤ : Submodule (Alg.{u} Q) M) = ⊥ := by
        rw [← hall (Q.m + 1), radPow_m_succ]
      exact (isSimpleModule_iff (Alg.{u} Q) M).mp this |>.bot_ne_top hcontr.symm
  intro a ha x
  have hmem : a • x ∈ radPow Q M 1 := Submodule.subset_span ⟨a, x, ha, rfl⟩
  rw [hbot] at hmem
  exact (Submodule.mem_bot _).mp hmem

/-- Helper: in any `rad`-annihilated module, `e v • x = x` implies `a • x = algebraMap(a.coeff (.id v)) • x`. -/
lemma rad_annihilated_smul_of_e {N : Type u} [AddCommGroup N] [Module (Alg.{u} Q) N]
    (hN : ∀ a : Alg.{u} Q, Alg.hasMinLen 1 a → ∀ x : N, a • x = 0)
    {v : Fin Q.V} {x : N} (hx : Alg.e.{u} v • x = x) (a : Alg.{u} Q) :
    a • x = (algebraMap K.{u} (Alg.{u} Q) (a.coeff (.id v))) • x := by
  have hdiff : Alg.hasMinLen 1 (a * Alg.e.{u} v - algebraMap K.{u} (Alg.{u} Q) (a.coeff (.id v)) * Alg.e.{u} v) := by
    rw [Alg.hasMinLen_one_iff]
    intro w
    rw [Alg.sub_coeff, Alg.mul_coeff_id, Alg.mul_coeff_id, Alg.algebraMap_coeff_id]
    by_cases hvw : w = v
    · subst hvw; simp [Alg.e]
    · have hne : Path.id (Q := Q) w ≠ Path.id v := fun h => hvw (by cases h; rfl)
      simp [Alg.e, hne]
  have h0 := hN _ hdiff x
  rw [sub_smul, sub_eq_zero, mul_smul, mul_smul, hx] at h0
  exact h0

lemma simple_iso_S (M : ModuleCat.{u} (Alg.{u} Q)) (hM : Simple M) :
    ∃ v : Fin Q.V, Nonempty (M ≅ S.{u} Q v) := by
  have hsimpM : IsSimpleModule (Alg.{u} Q) M := (_root_.simple_iff_isSimpleModule' M).mp hM
  have hrad := rad_annihilates_of_simple Q M hM
  have hne : ∃ x : M, x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hcontr : (⊥ : Submodule (Alg.{u} Q) M) = ⊤ := by
      ext x; simp [hall x]
    exact (isSimpleModule_iff (Alg.{u} Q) M).mp hsimpM |>.bot_ne_top hcontr
  obtain ⟨x, hx0⟩ := hne
  have hsum : (∑ v : Fin Q.V, Alg.e.{u} (Q := Q) v • x) = x := by
    rw [← Finset.sum_smul, Alg.sum_e, one_smul]
  have ⟨v, hv⟩ : ∃ v : Fin Q.V, Alg.e.{u} (Q := Q) v • x ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [Finset.sum_eq_zero (fun v _ => hall v)] at hsum
    exact hx0 hsum.symm
  let y : M := Alg.e.{u} v • x
  have hy_e : Alg.e.{u} v • y = y := by
    show Alg.e.{u} v • (Alg.e.{u} v • x) = Alg.e.{u} v • x
    rw [← mul_smul, Alg.e_mul_e, if_pos rfl]
  let φ : SimpleMod.{u} Q v →ₗ[Alg.{u} Q] M :=
    { toFun := fun c => (algebraMap K.{u} (Alg.{u} Q) c.val) • y
      map_add' := fun c d => by rw [SimpleMod.add_val, map_add, add_smul]
      map_smul' := fun a c => by
        simp only [RingHom.id_apply, SimpleMod.smul_val, map_mul, mul_smul]
        have hcy_e : Alg.e.{u} v • ((algebraMap K.{u} (Alg.{u} Q) c.val) • y) =
            (algebraMap K.{u} (Alg.{u} Q) c.val) • y := by
          rw [← mul_smul, ← Algebra.commutes, mul_smul, hy_e]
        exact (rad_annihilated_smul_of_e Q hrad hcy_e a).symm }
  let oneV : SimpleMod.{u} Q v := ⟨1⟩
  have hφ1 : φ oneV = y := by
    change (algebraMap K.{u} (Alg.{u} Q) 1) • y = y
    rw [map_one, one_smul]
  have hker : LinearMap.ker φ = ⊥ := by
    have hsimpS : IsSimpleModule (Alg.{u} Q) (SimpleMod.{u} Q v) :=
      _root_.simple_iff_isSimpleModule.mp (simple_S Q v)
    rcases (isSimpleModule_iff (Alg.{u} Q) (SimpleMod.{u} Q v)).mp hsimpS
        |>.eq_bot_or_eq_top (LinearMap.ker φ) with h | htop
    · exact h
    · exfalso
      have h1 : oneV ∈ LinearMap.ker φ := by rw [htop]; trivial
      rw [LinearMap.mem_ker, hφ1] at h1
      exact hv h1
  have hrange : LinearMap.range φ = ⊤ := by
    rcases (isSimpleModule_iff (Alg.{u} Q) M).mp hsimpM
        |>.eq_bot_or_eq_top (LinearMap.range φ) with hbot | h
    · exfalso
      have hy : y ∈ LinearMap.range φ := ⟨oneV, hφ1⟩
      rw [hbot, Submodule.mem_bot] at hy
      exact hv hy
    · exact h
  have hbij : Function.Bijective φ :=
    ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩
  exact ⟨v, ⟨(linearEquivToIso (LinearEquiv.ofBijective φ hbij)).symm⟩⟩

/-- Any `rad`-annihilated `Alg Q`-module decomposes as a finite product of direct sums of simples. -/
lemma rad_annihilated_equiv (N : Type u) [AddCommGroup N] [Module (Alg.{u} Q) N]
    (hN : ∀ a : Alg.{u} Q, Alg.hasMinLen 1 a → ∀ x : N, a • x = 0) :
    ∃ (I : Fin Q.V → Type u),
      Nonempty (N ≃ₗ[Alg.{u} Q] ((v : Fin Q.V) → (I v →₀ SimpleMod.{u} Q v))) := by
  let Nv : Fin Q.V → Submodule (Alg.{u} Q) N := fun v =>
    { carrier := { x : N | Alg.e.{u} v • x = x }
      add_mem' := fun {x y} hx hy => by
        show Alg.e.{u} v • (x + y) = x + y
        rw [smul_add, hx, hy]
      zero_mem' := by show Alg.e.{u} v • (0 : N) = 0; simp
      smul_mem' := fun a {x} hx => by
        show Alg.e.{u} v • (a • x) = a • x
        rw [rad_annihilated_smul_of_e Q hN hx a, ← mul_smul, ← Algebra.commutes, mul_smul, hx] }
  have hdecomp : N ≃ₗ[Alg.{u} Q] ((v : Fin Q.V) → Nv v) :=
    { toFun := fun x v => ⟨Alg.e.{u} v • x, by
        show Alg.e.{u} v • (Alg.e.{u} v • x) = Alg.e.{u} v • x
        rw [← mul_smul, Alg.e_mul_e, if_pos rfl]⟩
      invFun := fun f => ∑ v : Fin Q.V, (f v).1
      left_inv := fun x => by
        change (∑ v : Fin Q.V, Alg.e.{u} v • x) = x
        rw [← Finset.sum_smul, Alg.sum_e, one_smul]
      right_inv := fun f => by
        funext w
        apply Subtype.ext
        change Alg.e.{u} w • (∑ v : Fin Q.V, (f v).1) = (f w).1
        rw [Finset.smul_sum, Finset.sum_eq_single w]
        · exact (f w).2
        · intro v _ hvw
          have hfv : Alg.e.{u} v • (f v).1 = (f v).1 := (f v).2
          rw [← hfv, ← mul_smul, Alg.e_mul_e, if_neg (Ne.symm hvw), zero_smul]
        · intro h; exact absurd (Finset.mem_univ w) h
      map_add' := fun x y => by
        funext v; apply Subtype.ext; exact smul_add _ x y
      map_smul' := fun a x => by
        funext v; apply Subtype.ext
        change Alg.e.{u} v • (a • x) = a • (Alg.e.{u} v • x)
        rw [← mul_smul, ← mul_smul]
        have hcomm : Alg.hasMinLen 1 (Alg.e.{u} v * a - a * Alg.e.{u} v) := by
          rw [Alg.hasMinLen_one_iff]
          intro w
          rw [Alg.sub_coeff, Alg.mul_coeff_id, Alg.mul_coeff_id, mul_comm, sub_self]
        have h0 := hN _ hcomm x
        rw [sub_smul, sub_eq_zero] at h0
        exact h0 }
  have hcomp : ∀ v : Fin Q.V, ∃ (Iv : Type u),
      Nonempty ((Nv v) ≃ₗ[Alg.{u} Q] (Iv →₀ SimpleMod.{u} Q v)) := by
    intro v
    let _ : Module K.{u} (Nv v) := Module.compHom (Nv v) (algebraMap K.{u} (Alg.{u} Q))
    let b := Module.Basis.ofVectorSpace K.{u} (Nv v)
    let Iv : Type u := Module.Basis.ofVectorSpaceIndex K.{u} (Nv v)
    refine ⟨Iv, ⟨?_⟩⟩
    exact
      { toFun := fun x => (b.repr x).mapRange SimpleMod.mk rfl
        invFun := fun f => b.repr.symm (f.mapRange SimpleMod.val rfl)
        left_inv := fun x => by
          dsimp only
          have hcomp : ((b.repr x).mapRange (SimpleMod.mk (Q := Q) (_v := v)) rfl).mapRange
              (SimpleMod.val (Q := Q) (_v := v)) rfl = b.repr x := by
            ext i; rfl
          rw [hcomp, b.repr.symm_apply_apply]
        right_inv := fun f => by
          dsimp only
          rw [b.repr.apply_symm_apply]
          ext i; rfl
        map_add' := fun x y => by
          ext i
          apply SimpleMod.ext_val Q
          simp [map_add]
        map_smul' := fun a x => by
          have hx : a • x = (a.coeff (.id v)) • x := by
            apply Subtype.ext
            exact rad_annihilated_smul_of_e Q hN x.2 a
          rw [hx, b.repr.map_smul]
          ext i
          apply SimpleMod.ext_val Q
          change (a.coeff (.id v) * (b.repr x) i) = a.coeff (.id v) * (b.repr x) i
          rfl }
  choose I hI using hcomp
  let eqvs : ∀ v : Fin Q.V, (Nv v) ≃ₗ[Alg.{u} Q] (I v →₀ SimpleMod.{u} Q v) :=
    fun v => Classical.choice (hI v)
  let e2 : ((v : Fin Q.V) → Nv v) ≃ₗ[Alg.{u} Q] ((v : Fin Q.V) → (I v →₀ SimpleMod.{u} Q v)) :=
    { toFun := fun f v => eqvs v (f v)
      invFun := fun g v => (eqvs v).symm (g v)
      left_inv := fun f => by funext v; exact (eqvs v).left_inv (f v)
      right_inv := fun g => by funext v; exact (eqvs v).right_inv (g v)
      map_add' := fun f₁ f₂ => by funext v; exact (eqvs v).map_add _ _
      map_smul' := fun a f => by funext v; exact (eqvs v).map_smul a (f v) }
  exact ⟨I, ⟨hdecomp.trans e2⟩⟩

end Simples

/-! ### Indecomposable projectives `P_v`, arrow modules `M_k`, and exact sequences -/

section ExactSeqs

variable (Q : QuiverData)

/-- Left ideal `A * e_v`: elements supported on paths with source `v`. -/
noncomputable def PSub (v : Fin Q.V) : Submodule (Alg.{u} Q) (Alg.{u} Q) where
  carrier := { a : Alg.{u} Q | ∀ p : Path Q, p.src ≠ v → a.coeff p = 0 }
  add_mem' {a b} ha hb p hp := by simp [ha p hp, hb p hp]
  zero_mem' p _ := rfl
  smul_mem' c {a} ha p hp := by
    change (c * a).coeff p = 0
    rw [Alg.mul_coeff]
    refine Finset.sum_eq_zero fun p₁ _ => Finset.sum_eq_zero fun p₂ _ => ?_
    split_ifs with hmul
    · have hsrc : p₂.src ≠ v := by rw [← Path.mul?_src hmul]; exact hp
      simp [ha p₂ hsrc]
    · rfl

/-- `PSub Q v` as an object of `ModuleCat (Alg Q)`. -/
noncomputable abbrev P (v : Fin Q.V) : ModuleCat.{u} (Alg.{u} Q) :=
  ModuleCat.of (Alg.{u} Q) (PSub.{u} Q v)

/-- Right multiplication by `e_v` projects `Alg Q` onto `PSub Q v`. -/
noncomputable def projP (v : Fin Q.V) : Alg.{u} Q →ₗ[Alg.{u} Q] PSub.{u} Q v where
  toFun a := ⟨a * Alg.e.{u} v, fun p hp => by rw [Alg.mul_e_coeff, if_neg hp]⟩
  map_add' a b := by apply Subtype.ext; exact add_mul a b _
  map_smul' c a := by apply Subtype.ext; exact mul_assoc c a _

lemma projP_comp_subtype (v : Fin Q.V) :
    (projP.{u} Q v).comp (PSub.{u} Q v).subtype = LinearMap.id := by
  refine LinearMap.ext fun ⟨a, ha⟩ => Subtype.ext (Alg.ext_coeff fun p => ?_)
  change (a * Alg.e.{u} v).coeff p = a.coeff p
  rw [Alg.mul_e_coeff]
  by_cases hp : p.src = v
  · rw [if_pos hp]
  · rw [if_neg hp, ha p hp]

lemma projective_P (v : Fin Q.V) : Projective (P.{u} Q v) := by
  have : Projective (ModuleCat.of (Alg.{u} Q) (Alg.{u} Q)) :=
    ModuleCat.projective_of_free (Module.Basis.singleton Unit (Alg.{u} Q))
  exact projective_of_retract_linear (PSub.{u} Q v).subtype (projP.{u} Q v) (projP_comp_subtype Q v)

lemma projective_finsupp_P (v : Fin Q.V) (I : Type u) :
    Projective (ModuleCat.of (Alg.{u} Q) (I →₀ PSub.{u} Q v)) := by
  have : Projective (ModuleCat.of (Alg.{u} Q) (I →₀ Alg.{u} Q)) :=
    ModuleCat.projective_of_free (Finsupp.basisSingleOne : Module.Basis I (Alg.{u} Q) (I →₀ Alg.{u} Q))
  refine projective_of_retract_linear
    (Finsupp.mapRange.linearMap (α := I) (PSub.{u} Q v).subtype)
    (Finsupp.mapRange.linearMap (α := I) (projP.{u} Q v)) ?_
  refine LinearMap.ext fun f => Finsupp.ext fun i => ?_
  have h := LinearMap.congr_fun (projP_comp_subtype.{u} Q v) (f i)
  simpa using h

/-- Left ideal `A * a_k`: elements supported on paths ending (on the right) with arrow `k`. -/
noncomputable def MSub (k : Fin Q.m) : Submodule (Alg.{u} Q) (Alg.{u} Q) where
  carrier := { a : Alg.{u} Q | ∀ p : Path Q, ¬ p.startsWith k → a.coeff p = 0 }
  add_mem' {a b} ha hb p hp := by simp [ha p hp, hb p hp]
  zero_mem' p _ := rfl
  smul_mem' c {a} ha p hp := by
    change (c * a).coeff p = 0
    rw [Alg.mul_coeff]
    refine Finset.sum_eq_zero fun p₁ _ => Finset.sum_eq_zero fun p₂ _ => ?_
    split_ifs with hmul
    · have hns : ¬ p₂.startsWith k := fun hs => hp (Path.mul?_startsWith hmul hs)
      simp [ha p₂ hns]
    · rfl

/-- `MSub Q k` as an object of `ModuleCat (Alg Q)`. -/
noncomputable abbrev M (k : Fin Q.m) : ModuleCat.{u} (Alg.{u} Q) :=
  ModuleCat.of (Alg.{u} Q) (MSub.{u} Q k)

/-- Arrows `j < k` with `src j = tgt k` (generators of `ker(P_{tgt k} → M_k)`). -/
abbrev Prev (k : Fin Q.m) : Type := { j : Fin Q.m // j < k ∧ Q.src j = Q.tgt k }

/-- Arrows `k` with `src k = v` (generators of `ker(P_v → S_v)`). -/
abbrev Out (v : Fin Q.V) : Type := { k : Fin Q.m // Q.src k = v }

lemma path_src_of_startsWith {p : Path Q} {k : Fin Q.m} (h : p.startsWith k) :
    p.src = Q.src k := by
  cases p with
  | id _ => cases h
  | chain l hne _ _ =>
    simp only [Path.startsWith] at h
    simp [Path.src, h]

lemma startsWith_unique {p : Path Q} {k₁ k₂ : Fin Q.m}
    (h₁ : p.startsWith k₁) (h₂ : p.startsWith k₂) : k₁ = k₂ := by
  cases p with
  | id _ => cases h₁
  | chain l hne _ _ =>
    simp only [Path.startsWith] at h₁ h₂
    exact h₁.symm.trans h₂

/-- Inclusion `∏_{j : Prev k} M_j → P_{tgt k}`. -/
noncomputable def ιM (k : Fin Q.m) :
    ((j : Prev Q k) → MSub.{u} Q j.1) →ₗ[Alg.{u} Q] PSub.{u} Q (Q.tgt k) where
  toFun f := ⟨∑ j : Prev Q k, (f j).1, fun p hp => by
    rw [Alg.sum_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hns : ¬ p.startsWith j.1 := fun hs =>
      hp ((path_src_of_startsWith Q hs).trans j.2.2)
    exact (f j).2 p hns⟩
  map_add' f g := by apply Subtype.ext; simp [Finset.sum_add_distrib]
  map_smul' c f := by apply Subtype.ext; exact (Finset.mul_sum Finset.univ (fun j : Prev Q k => (f j).1) c).symm

/-- Surjection `P_{tgt k} → M_k` via right multiplication by `arr k`. -/
noncomputable def πM (k : Fin Q.m) :
    PSub.{u} Q (Q.tgt k) →ₗ[Alg.{u} Q] MSub.{u} Q k where
  toFun a := ⟨a.1 * Alg.arr.{u} k, fun p hp => by
    rw [Alg.arr, Alg.mul_basis_coeff]
    refine Finset.sum_eq_zero fun p₁ _ => ?_
    split_ifs with hmul
    · exact absurd (Path.mul?_startsWith hmul (by simp [Path.arrow, Path.startsWith])) hp
    · rfl⟩
  map_add' a b := by apply Subtype.ext; exact add_mul a.1 b.1 _
  map_smul' c a := by apply Subtype.ext; exact mul_assoc c a.1 _

lemma πM_comp_ιM (k : Fin Q.m) : (πM.{u} Q k).comp (ιM.{u} Q k) = 0 := by
  refine LinearMap.ext fun f => Subtype.ext (Alg.ext_coeff fun p => ?_)
  change ((∑ j : Prev Q k, (f j).1) * Alg.arr.{u} k).coeff p = 0
  rw [Finset.sum_mul, Alg.sum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Alg.arr, Alg.mul_basis_coeff]
  refine Finset.sum_eq_zero fun p₁ _ => ?_
  split_ifs with hmul
  · by_cases hs : p₁.startsWith j.1
    · cases p₁ with
      | id _ => cases hs
      | chain l₁ hne₁ _ _ =>
        simp only [Path.startsWith] at hs
        simp only [Path.arrow, Path.mul?] at hmul
        by_cases hc : l₁.getLast hne₁ > ([k].head (List.cons_ne_nil k [])) ∧
            Q.src (l₁.getLast hne₁) = Q.tgt ([k].head (List.cons_ne_nil k []))
        · rw [hs] at hc
          exact absurd hc.1 (not_lt_of_gt j.2.1)
        · rw [dif_neg hc] at hmul; cases hmul
    · exact (f j).2 p₁ hs
  · rfl

lemma ιM_injective (k : Fin Q.m) : Function.Injective (ιM.{u} Q k) := by
  intro f g h
  funext j₀
  apply Subtype.ext
  refine Alg.ext_coeff fun p => ?_
  by_cases hs : p.startsWith j₀.1
  · have hcoeff : (∑ j : Prev Q k, (f j).1).coeff p = (∑ j : Prev Q k, (g j).1).coeff p :=
      congr_arg (fun x : PSub.{u} Q (Q.tgt k) => x.1.coeff p) h
    rw [Alg.sum_coeff, Alg.sum_coeff] at hcoeff
    rw [Finset.sum_eq_single j₀] at hcoeff
    · rw [Finset.sum_eq_single j₀] at hcoeff
      · exact hcoeff
      · intro j _ hj
        exact (g j).2 p fun hs' => hj (Subtype.ext (startsWith_unique Q hs' hs))
      · intro h'; exact absurd (Finset.mem_univ j₀) h'
    · intro j _ hj
      exact (f j).2 p fun hs' => hj (Subtype.ext (startsWith_unique Q hs' hs))
    · intro h'; exact absurd (Finset.mem_univ j₀) h'
  · rw [(f j₀).2 p hs, (g j₀).2 p hs]

lemma πM_surjective (k : Fin Q.m) : Function.Surjective (πM.{u} Q k) := by
  intro ⟨b, hb⟩
  let a : Alg.{u} Q :=
    ⟨fun p₁ => match p₁.mul? (.arrow k) with | some p => b.coeff p | none => 0⟩
  have ha : a ∈ PSub.{u} Q (Q.tgt k) := by
    intro p₁ hp₁
    simp only [a, Path.mul?_arrow_eq_none_of_src_ne hp₁]
  refine ⟨⟨a, ha⟩, ?_⟩
  apply Subtype.ext
  refine Alg.ext_coeff fun p => ?_
  change (a * Alg.arr.{u} k).coeff p = b.coeff p
  by_cases hs : p.startsWith k
  · obtain ⟨p₁, hp₁⟩ := Path.exists_mul?_arrow_eq hs
    rw [Alg.arr, Alg.mul_basis_coeff, Finset.sum_eq_single p₁]
    · simp [a, hp₁]
    · intro q _ hq
      split_ifs with hq'
      · exact absurd (Path.mul?_arrow_injective hq' hp₁) hq
      · rfl
    · intro h; exact absurd (Finset.mem_univ p₁) h
  · rw [hb p hs, Alg.arr, Alg.mul_basis_coeff]
    refine Finset.sum_eq_zero fun p₁ _ => ?_
    split_ifs with hmul
    · exact absurd (Path.mul?_startsWith hmul (by simp [Path.arrow, Path.startsWith])) hs
    · rfl

lemma exact_M (k : Fin Q.m) :
    ∀ a : PSub.{u} Q (Q.tgt k), πM.{u} Q k a = 0 → ∃ f, ιM.{u} Q k f = a := by
  intro ⟨a, ha⟩ hzero
  have hmul0 : a * Alg.arr.{u} k = 0 := congr_arg Subtype.val hzero
  have hvanish : ∀ p₁ p : Path Q, p₁.mul? (.arrow k) = some p → a.coeff p₁ = 0 := by
    intro p₁ p hp₁
    have hcoeff : (a * Alg.arr.{u} k).coeff p = 0 := by rw [hmul0]; rfl
    rw [Alg.arr, Alg.mul_basis_coeff, Finset.sum_eq_single p₁] at hcoeff
    · simpa [hp₁] using hcoeff
    · intro q _ hq
      split_ifs with hq'
      · exact absurd (Path.mul?_arrow_injective hq' hp₁) hq
      · rfl
    · intro h; exact absurd (Finset.mem_univ p₁) h
  let f : (j : Prev Q k) → MSub.{u} Q j.1 := fun j =>
    ⟨⟨fun p => if p.startsWith j.1 then a.coeff p else 0⟩, fun p hp => by simp [hp]⟩
  refine ⟨f, ?_⟩
  apply Subtype.ext
  refine Alg.ext_coeff fun p => ?_
  change (∑ j : Prev Q k, (f j).1).coeff p = a.coeff p
  rw [Alg.sum_coeff]
  cases p with
  | id v =>
    have hsum0 : (∑ j : Prev Q k, (f j).1.coeff (.id v)) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [f, Path.startsWith]
    rw [hsum0]
    by_cases hv : v = Q.tgt k
    · subst hv
      symm
      exact hvanish (.id (Q.tgt k)) (.arrow k) (by simp [Path.mul?_id_left])
    · exact (ha (.id v) hv).symm
  | chain l hne hdec hcomp =>
    set j₀ : Fin Q.m := l.getLast hne
    by_cases hsrc : Q.src j₀ = Q.tgt k
    · by_cases hlt : j₀ < k
      · let j : Prev Q k := ⟨j₀, hlt, hsrc⟩
        rw [Finset.sum_eq_single j]
        · simp [f, j, j₀, Path.startsWith]
        · intro j' _ hj'
          have hne' : j₀ ≠ j'.1 := fun heq => hj' (Subtype.ext heq.symm)
          simp [f, Path.startsWith, j₀, hne']
        · intro h; exact absurd (Finset.mem_univ j) h
      · have hgt : j₀ > k := by
          have hne_k : j₀ ≠ k := fun heq => Q.loopless k (heq ▸ hsrc)
          exact lt_of_le_of_ne (not_lt.mp hlt) hne_k.symm
        have hsum0 : (∑ j : Prev Q k, (f j).1.coeff (.chain l hne hdec hcomp)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne' : j₀ ≠ j.1 := ne_of_gt (lt_trans j.2.1 hgt)
          simp [f, Path.startsWith, j₀, hne']
        rw [hsum0]
        symm
        have hmul : (Path.chain l hne hdec hcomp).mul? (.arrow k) =
            some (.chain (l ++ [k]) (List.append_ne_nil_of_left_ne_nil hne [k])
              (pairwise_gt_append hne (List.cons_ne_nil k []) hdec (by simp) (by simpa using hgt))
              (validChain_append hne (List.cons_ne_nil k []) hcomp trivial (by simpa using hsrc))) := by
          simp only [Path.arrow, Path.mul?]
          rw [dif_pos ⟨by simpa using hgt, by simpa using hsrc⟩]
        exact hvanish _ _ hmul
    · have hsum0 : (∑ j : Prev Q k, (f j).1.coeff (.chain l hne hdec hcomp)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne' : j₀ ≠ j.1 := fun heq => hsrc (by rw [heq, j.2.2])
        simp [f, Path.startsWith, j₀, hne']
      rw [hsum0]
      exact (ha (.chain l hne hdec hcomp) hsrc).symm

lemma shortExact_M (k : Fin Q.m) :
    (ShortComplex.moduleCatMk (ιM.{u} Q k) (πM.{u} Q k) (πM_comp_ιM Q k)).ShortExact :=
  mk_shortExact _ _ _ (ιM_injective Q k) (πM_surjective Q k) (exact_M Q k)

/-- Inclusion `∏_{k : Out v} M_k → P_v`. -/
noncomputable def ιS (v : Fin Q.V) :
    ((k : Out Q v) → MSub.{u} Q k.1) →ₗ[Alg.{u} Q] PSub.{u} Q v where
  toFun f := ⟨∑ k : Out Q v, (f k).1, fun p hp => by
    rw [Alg.sum_coeff]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hns : ¬ p.startsWith k.1 := fun hs =>
      hp ((path_src_of_startsWith Q hs).trans k.2)
    exact (f k).2 p hns⟩
  map_add' f g := by apply Subtype.ext; simp [Finset.sum_add_distrib]
  map_smul' c f := by apply Subtype.ext; exact (Finset.mul_sum Finset.univ (fun k : Out Q v => (f k).1) c).symm

/-- Surjection `P_v → S_v` extracting the coefficient of `e_v`. -/
noncomputable def πS (v : Fin Q.V) :
    PSub.{u} Q v →ₗ[Alg.{u} Q] SimpleMod.{u} Q v where
  toFun a := ⟨a.1.coeff (.id v)⟩
  map_add' a b := SimpleMod.ext_val Q (Alg.add_coeff a.1 b.1 (.id v))
  map_smul' c a := SimpleMod.ext_val Q (Alg.mul_coeff_id c a.1 v)

lemma πS_comp_ιS (v : Fin Q.V) : (πS.{u} Q v).comp (ιS.{u} Q v) = 0 := by
  refine LinearMap.ext fun f => SimpleMod.ext_val Q ?_
  change (∑ k : Out Q v, (f k).1).coeff (.id v) = 0
  rw [Alg.sum_coeff]
  refine Finset.sum_eq_zero fun k _ => (f k).2 (.id v) (by simp [Path.startsWith])

lemma ιS_injective (v : Fin Q.V) : Function.Injective (ιS.{u} Q v) := by
  intro f g h
  funext k₀
  apply Subtype.ext
  refine Alg.ext_coeff fun p => ?_
  by_cases hs : p.startsWith k₀.1
  · have hcoeff : (∑ k : Out Q v, (f k).1).coeff p = (∑ k : Out Q v, (g k).1).coeff p :=
      congr_arg (fun x : PSub.{u} Q v => x.1.coeff p) h
    rw [Alg.sum_coeff, Alg.sum_coeff] at hcoeff
    rw [Finset.sum_eq_single k₀] at hcoeff
    · rw [Finset.sum_eq_single k₀] at hcoeff
      · exact hcoeff
      · intro k _ hk
        exact (g k).2 p fun hs' => hk (Subtype.ext (startsWith_unique Q hs' hs))
      · intro h'; exact absurd (Finset.mem_univ k₀) h'
    · intro k _ hk
      exact (f k).2 p fun hs' => hk (Subtype.ext (startsWith_unique Q hs' hs))
    · intro h'; exact absurd (Finset.mem_univ k₀) h'
  · rw [(f k₀).2 p hs, (g k₀).2 p hs]

lemma πS_surjective (v : Fin Q.V) : Function.Surjective (πS.{u} Q v) := by
  intro c
  refine ⟨⟨c.val • Alg.e.{u} v, fun p hp => ?_⟩, SimpleMod.ext_val Q ?_⟩
  · have hne : p ≠ .id v := fun heq => hp (by rw [heq]; rfl)
    simp [Alg.e, hne]
  · change (c.val • Alg.e.{u} v).coeff (.id v) = c.val
    simp [Alg.e]

lemma exact_S (v : Fin Q.V) :
    ∀ a : PSub.{u} Q v, πS.{u} Q v a = 0 → ∃ f, ιS.{u} Q v f = a := by
  intro ⟨a, ha⟩ hzero
  have hid : a.coeff (.id v) = 0 := congr_arg SimpleMod.val hzero
  let f : (k : Out Q v) → MSub.{u} Q k.1 := fun k =>
    ⟨⟨fun p => if p.startsWith k.1 then a.coeff p else 0⟩, fun p hp => by simp [hp]⟩
  refine ⟨f, ?_⟩
  apply Subtype.ext
  refine Alg.ext_coeff fun p => ?_
  change (∑ k : Out Q v, (f k).1).coeff p = a.coeff p
  rw [Alg.sum_coeff]
  cases p with
  | id w =>
    have hsum0 : (∑ k : Out Q v, (f k).1.coeff (.id w)) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [f, Path.startsWith]
    rw [hsum0]
    by_cases hw : w = v
    · subst hw; exact hid.symm
    · exact (ha (.id w) hw).symm
  | chain l hne hdec hcomp =>
    set k₀ : Fin Q.m := l.getLast hne
    by_cases hsrc : Q.src k₀ = v
    · let k : Out Q v := ⟨k₀, hsrc⟩
      rw [Finset.sum_eq_single k]
      · simp [f, k, k₀, Path.startsWith]
      · intro k' _ hk'
        have hne' : k₀ ≠ k'.1 := fun heq => hk' (Subtype.ext heq.symm)
        simp [f, Path.startsWith, k₀, hne']
      · intro h; exact absurd (Finset.mem_univ k) h
    · have hsum0 : (∑ k : Out Q v, (f k).1.coeff (.chain l hne hdec hcomp)) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne' : k₀ ≠ k.1 := fun heq => hsrc (by rw [heq, k.2])
        simp [f, Path.startsWith, k₀, hne']
      rw [hsum0]
      exact (ha (.chain l hne hdec hcomp) hsrc).symm

lemma shortExact_S (v : Fin Q.V) :
    (ShortComplex.moduleCatMk (ιS.{u} Q v) (πS.{u} Q v) (πS_comp_ιS Q v)).ShortExact :=
  mk_shortExact _ _ _ (ιS_injective Q v) (πS_surjective Q v) (exact_S Q v)

/-- If `Prev Q k` is nonempty, `M Q k` is not projective (splitting contradiction). -/
lemma not_projective_M_of_nonempty_prev {k : Fin Q.m} (j₀ : Prev Q k) :
    ¬ Projective (M.{u} Q k) := by
  intro hP
  have : Projective (M.{u} Q k) := hP
  have : Epi (ModuleCat.ofHom (πM.{u} Q k)) :=
    (ModuleCat.epi_iff_surjective _).mpr (πM_surjective Q k)
  let sHom : M.{u} Q k ⟶ P.{u} Q (Q.tgt k) :=
    Projective.factorThru (𝟙 (M.{u} Q k)) (ModuleCat.ofHom (πM.{u} Q k))
  have hs : ∀ y : MSub.{u} Q k, πM.{u} Q k (sHom.hom y) = y := fun y =>
    LinearMap.congr_fun (congr_arg ModuleCat.Hom.hom
      (Projective.factorThru_comp (𝟙 (M.{u} Q k)) (ModuleCat.ofHom (πM.{u} Q k)))) y
  let y₀ : MSub.{u} Q k := ⟨Alg.arr.{u} k, fun p hp => by
    have hne : p ≠ .arrow k := fun h => hp (by rw [h]; simp [Path.arrow, Path.startsWith])
    simp [Alg.arr, hne]⟩
  let x : Alg.{u} Q := (sHom.hom y₀).1
  have hx1 : x.coeff (.id (Q.tgt k)) = 1 := by
    have hmul : x * Alg.arr.{u} k = Alg.arr.{u} k := congr_arg Subtype.val (hs y₀)
    have hc := congr_arg (fun a : Alg.{u} Q => a.coeff (.arrow k)) hmul
    rw [Alg.mul_arr_coeff_arrow] at hc
    simpa [Alg.arr] using hc
  have hy0 : Alg.arr.{u} j₀.1 • y₀ = 0 := by
    apply Subtype.ext
    exact Alg.arr_mul_arr_eq_zero_of_le (le_of_lt j₀.2.1)
  have hmul0 : Alg.arr.{u} j₀.1 * x = 0 := by
    have h := congr_arg Subtype.val (sHom.hom.map_smul (Alg.arr.{u} j₀.1) y₀)
    rw [hy0, map_zero] at h
    exact h.symm
  have hc0 := congr_arg (fun a : Alg.{u} Q => a.coeff (.arrow j₀.1)) hmul0
  rw [Alg.arr_mul_coeff_arrow, j₀.2.2, hx1] at hc0
  exact one_ne_zero hc0

/-- If `Out Q v` is nonempty, `S Q v` is not projective (splitting contradiction). -/
lemma not_projective_S_of_nonempty_out {v : Fin Q.V} (k₀ : Out Q v) :
    ¬ Projective (S.{u} Q v) := by
  intro hP
  have : Projective (S.{u} Q v) := hP
  have : Epi (ModuleCat.ofHom (πS.{u} Q v)) :=
    (ModuleCat.epi_iff_surjective _).mpr (πS_surjective Q v)
  let sHom : S.{u} Q v ⟶ P.{u} Q v :=
    Projective.factorThru (𝟙 (S.{u} Q v)) (ModuleCat.ofHom (πS.{u} Q v))
  have hs : ∀ c : SimpleMod.{u} Q v, πS.{u} Q v (sHom.hom c) = c := fun c =>
    LinearMap.congr_fun (congr_arg ModuleCat.Hom.hom
      (Projective.factorThru_comp (𝟙 (S.{u} Q v)) (ModuleCat.ofHom (πS.{u} Q v)))) c
  let oneV : SimpleMod.{u} Q v := ⟨1⟩
  let x : Alg.{u} Q := (sHom.hom oneV).1
  have hx1 : x.coeff (.id v) = 1 := congr_arg SimpleMod.val (hs oneV)
  have hy0 : Alg.arr.{u} k₀.1 • oneV = 0 := by
    apply SimpleMod.ext_val Q
    change (Alg.arr.{u} k₀.1).coeff (.id v) * 1 = 0
    simp [Alg.arr, Path.arrow]
  have hmul0 : Alg.arr.{u} k₀.1 * x = 0 := by
    have h := congr_arg Subtype.val (sHom.hom.map_smul (Alg.arr.{u} k₀.1) oneV)
    rw [hy0, map_zero] at h
    exact h.symm
  have hc0 := congr_arg (fun a : Alg.{u} Q => a.coeff (.arrow k₀.1)) hmul0
  rw [Alg.arr_mul_coeff_arrow, k₀.2, hx1] at hc0
  exact one_ne_zero hc0

end ExactSeqs

/-! ### Exact projective dimensions and global dimension -/

section GlobalDim

open Classical

variable (Q : QuiverData)

/-- Exact projective dimension of `M Q k`. -/
noncomputable def pdM (k : Fin Q.m) : ℕ :=
  if Nonempty (Prev Q k) then
    1 + (Finset.univ : Finset (Prev Q k)).sup (fun j => pdM j.1)
  else 0
termination_by k.val
decreasing_by exact j.2.1

/-- Exact projective dimension of `S Q v`. -/
noncomputable def pdS (v : Fin Q.V) : ℕ :=
  if Nonempty (Out Q v) then
    1 + (Finset.univ : Finset (Out Q v)).sup (fun k => pdM Q k.1)
  else 0

lemma pdM_spec (k : Fin Q.m) :
    HasProjectiveDimensionLT (M.{u} Q k) (pdM Q k + 1) ∧
      ¬ HasProjectiveDimensionLT (M.{u} Q k) (pdM Q k) := by
  induction hk : k.val using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rw [pdM]
    by_cases hne : Nonempty (Prev Q k)
    · rw [if_pos hne]
      set d := (Finset.univ : Finset (Prev Q k)).sup (fun j => pdM Q j.1)
      have hSE := shortExact_M.{u} Q k
      have hP : Projective (P.{u} Q (Q.tgt k)) := projective_P Q (Q.tgt k)
      have hIH : ∀ j : Prev Q k,
          HasProjectiveDimensionLT (M.{u} Q j.1) (pdM Q j.1 + 1) ∧
            ¬ HasProjectiveDimensionLT (M.{u} Q j.1) (pdM Q j.1) :=
        fun j => ih j.1.val (hk ▸ j.2.1) j.1 rfl
      constructor
      · have hker : HasProjectiveDimensionLT
            (ModuleCat.of (Alg.{u} Q) ((j : Prev Q k) → MSub.{u} Q j.1)) (d + 1) := by
          refine hasProjectiveDimensionLT_pi_of_forall _ (d + 1) fun j => ?_
          have hj_le : pdM Q j.1 ≤ d :=
            Finset.le_sup (f := fun j : Prev Q k => pdM Q j.1) (Finset.mem_univ j)
          have := (hIH j).1
          exact hasProjectiveDimensionLT_of_ge _ (pdM Q j.1 + 1) (d + 1) (Nat.add_le_add_right hj_le 1)
        have hX3 : HasProjectiveDimensionLT (M.{u} Q k) (d + 2) :=
          (hSE.hasProjectiveDimensionLT_X₃_iff d hP).mpr hker
        have heq : 1 + d + 1 = d + 2 := by omega
        rw [heq]; exact hX3
      · cases hd : d with
        | zero =>
          intro hlt
          have hproj : Projective (M.{u} Q k) :=
            projective_iff_hasProjectiveDimensionLT_one.mpr (by simpa using hlt)
          exact not_projective_M_of_nonempty_prev Q (Classical.choice hne) hproj
        | succ d' =>
          intro hlt
          have hlt' : HasProjectiveDimensionLT (M.{u} Q k) (d' + 2) := by
            have heq : 1 + (d' + 1) = d' + 2 := by omega
            rwa [heq] at hlt
          have hker : HasProjectiveDimensionLT
              (ModuleCat.of (Alg.{u} Q) ((j : Prev Q k) → MSub.{u} Q j.1)) (d' + 1) :=
            (hSE.hasProjectiveDimensionLT_X₃_iff d' hP).mp hlt'
          have ⟨j₀, hj₀⟩ : ∃ j₀ : Prev Q k, pdM Q j₀.1 = d' + 1 := by
            by_contra hall
            push Not at hall
            have hle : d ≤ d' := Finset.sup_le fun j _ => by
              have hj_le : pdM Q j.1 ≤ d :=
                Finset.le_sup (f := fun j : Prev Q k => pdM Q j.1) (Finset.mem_univ j)
              have hj_ne := hall j
              omega
            omega
          have hcomp : HasProjectiveDimensionLT (M.{u} Q j₀.1) (d' + 1) :=
            hasProjectiveDimensionLT_of_pi (fun j : Prev Q k => MSub.{u} Q j.1) j₀ (d' + 1)
          rw [← hj₀] at hcomp
          exact (hIH j₀).2 hcomp
    · rw [if_neg hne]
      constructor
      · have hinj : Function.Injective (πM.{u} Q k) := by
          rw [← LinearMap.ker_eq_bot, eq_bot_iff]
          intro a ha
          obtain ⟨f, rfl⟩ := exact_M Q k a ha
          have hf0 : f = 0 := funext fun j => absurd ⟨j⟩ hne
          rw [hf0, map_zero]
          rfl
        let e : PSub.{u} Q (Q.tgt k) ≃ₗ[Alg.{u} Q] MSub.{u} Q k :=
          LinearEquiv.ofBijective (πM.{u} Q k) ⟨hinj, πM_surjective Q k⟩
        have : Projective (P.{u} Q (Q.tgt k)) := projective_P Q (Q.tgt k)
        exact hasProjectiveDimensionLT_of_linearEquiv e 1
      · intro hlt
        have hzero : Limits.IsZero (M.{u} Q k) := isZero_of_hasProjectiveDimensionLT_zero _
        have hid : 𝟙 (M.{u} Q k) = 0 := hzero.eq_of_src (𝟙 (M.{u} Q k)) 0
        let y₀ : MSub.{u} Q k := ⟨Alg.arr.{u} k, fun p hp => by
          have hne' : p ≠ .arrow k := fun h => hp (by rw [h]; simp [Path.arrow, Path.startsWith])
          simp [Alg.arr, hne']⟩
        have hy0 : y₀ = 0 := by
          have := LinearMap.congr_fun (congr_arg ModuleCat.Hom.hom hid) y₀
          simpa using this
        exact Alg.arr_ne_zero k (congr_arg Subtype.val hy0)

lemma pdS_spec (v : Fin Q.V) :
    HasProjectiveDimensionLT (S.{u} Q v) (pdS Q v + 1) ∧
      ¬ HasProjectiveDimensionLT (S.{u} Q v) (pdS Q v) := by
  rw [pdS]
  by_cases hne : Nonempty (Out Q v)
  · rw [if_pos hne]
    set d := (Finset.univ : Finset (Out Q v)).sup (fun k => pdM Q k.1)
    have hSE := shortExact_S.{u} Q v
    have hP : Projective (P.{u} Q v) := projective_P Q v
    constructor
    · have hker : HasProjectiveDimensionLT
          (ModuleCat.of (Alg.{u} Q) ((k : Out Q v) → MSub.{u} Q k.1)) (d + 1) := by
        refine hasProjectiveDimensionLT_pi_of_forall _ (d + 1) fun k => ?_
        have hk_le : pdM Q k.1 ≤ d :=
          Finset.le_sup (f := fun k : Out Q v => pdM Q k.1) (Finset.mem_univ k)
        have := (pdM_spec.{u} Q k.1).1
        exact hasProjectiveDimensionLT_of_ge _ (pdM Q k.1 + 1) (d + 1) (Nat.add_le_add_right hk_le 1)
      have hX3 : HasProjectiveDimensionLT (S.{u} Q v) (d + 2) :=
        (hSE.hasProjectiveDimensionLT_X₃_iff d hP).mpr hker
      have heq : 1 + d + 1 = d + 2 := by omega
      rw [heq]; exact hX3
    · cases hd : d with
      | zero =>
        intro hlt
        have hproj : Projective (S.{u} Q v) :=
          projective_iff_hasProjectiveDimensionLT_one.mpr (by simpa using hlt)
        exact not_projective_S_of_nonempty_out Q (Classical.choice hne) hproj
      | succ d' =>
        intro hlt
        have hlt' : HasProjectiveDimensionLT (S.{u} Q v) (d' + 2) := by
          have heq : 1 + (d' + 1) = d' + 2 := by omega
          rwa [heq] at hlt
        have hker : HasProjectiveDimensionLT
            (ModuleCat.of (Alg.{u} Q) ((k : Out Q v) → MSub.{u} Q k.1)) (d' + 1) :=
          (hSE.hasProjectiveDimensionLT_X₃_iff d' hP).mp hlt'
        have ⟨k₀, hk₀⟩ : ∃ k₀ : Out Q v, pdM Q k₀.1 = d' + 1 := by
          by_contra hall
          push Not at hall
          have hle : d ≤ d' := Finset.sup_le fun k _ => by
            have hk_le : pdM Q k.1 ≤ d :=
              Finset.le_sup (f := fun k : Out Q v => pdM Q k.1) (Finset.mem_univ k)
            have hk_ne := hall k
            omega
          omega
        have hcomp : HasProjectiveDimensionLT (M.{u} Q k₀.1) (d' + 1) :=
          hasProjectiveDimensionLT_of_pi (fun k : Out Q v => MSub.{u} Q k.1) k₀ (d' + 1)
        rw [← hk₀] at hcomp
        exact (pdM_spec.{u} Q k₀.1).2 hcomp
  · rw [if_neg hne]
    constructor
    · have hinj : Function.Injective (πS.{u} Q v) := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro a ha
        obtain ⟨f, rfl⟩ := exact_S Q v a ha
        have hf0 : f = 0 := funext fun k => absurd ⟨k⟩ hne
        rw [hf0, map_zero]
        rfl
      let e : PSub.{u} Q v ≃ₗ[Alg.{u} Q] SimpleMod.{u} Q v :=
        LinearEquiv.ofBijective (πS.{u} Q v) ⟨hinj, πS_surjective Q v⟩
      have : Projective (P.{u} Q v) := projective_P Q v
      exact hasProjectiveDimensionLT_of_linearEquiv e 1
    · intro hlt
      have hzero : Limits.IsZero (S.{u} Q v) := isZero_of_hasProjectiveDimensionLT_zero _
      have hid : 𝟙 (S.{u} Q v) = 0 := hzero.eq_of_src (𝟙 (S.{u} Q v)) 0
      let oneV : SimpleMod.{u} Q v := ⟨1⟩
      have h1 : oneV = 0 := by
        have := LinearMap.congr_fun (congr_arg ModuleCat.Hom.hom hid) oneV
        simpa using this
      exact one_ne_zero (congr_arg SimpleMod.val h1)

lemma projectiveDimension_S (v : Fin Q.V) :
    projectiveDimension (S.{u} Q v) = (pdS Q v : WithBot ℕ∞) := by
  apply le_antisymm
  · exact (projectiveDimension_le_iff _ _).mpr (pdS_spec.{u} Q v).1
  · exact (projectiveDimension_ge_iff _ _).mpr (pdS_spec.{u} Q v).2

lemma hasProjectiveDimensionLT_finsupp_M (I : Type u) (k : Fin Q.m) :
    HasProjectiveDimensionLT (ModuleCat.of (Alg.{u} Q) (I →₀ MSub.{u} Q k)) (pdM Q k + 1) := by
  induction hk : k.val using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rw [pdM]
    by_cases hne : Nonempty (Prev Q k)
    · rw [if_pos hne]
      set d := (Finset.univ : Finset (Prev Q k)).sup (fun j => pdM Q j.1)
      have hSE := shortExact_finsupp I (ιM.{u} Q k) (πM.{u} Q k) (πM_comp_ιM Q k)
        (ιM_injective Q k) (πM_surjective Q k) (exact_M Q k)
      have hP : Projective (ModuleCat.of (Alg.{u} Q) (I →₀ PSub.{u} Q (Q.tgt k))) :=
        projective_finsupp_P Q (Q.tgt k) I
      have hpi : HasProjectiveDimensionLT
          (ModuleCat.of (Alg.{u} Q) ((j : Prev Q k) → (I →₀ MSub.{u} Q j.1))) (d + 1) := by
        refine hasProjectiveDimensionLT_pi_of_forall _ (d + 1) fun j => ?_
        have hj_le : pdM Q j.1 ≤ d :=
          Finset.le_sup (f := fun j : Prev Q k => pdM Q j.1) (Finset.mem_univ j)
        have := ih j.1.val (hk ▸ j.2.1) j.1 rfl
        exact hasProjectiveDimensionLT_of_ge _ (pdM Q j.1 + 1) (d + 1) (Nat.add_le_add_right hj_le 1)
      have hker : HasProjectiveDimensionLT
          (ModuleCat.of (Alg.{u} Q) (I →₀ ((j : Prev Q k) → MSub.{u} Q j.1))) (d + 1) :=
        hasProjectiveDimensionLT_of_linearEquiv
          (finsuppPiEquiv (R := Alg.{u} Q) I (fun j : Prev Q k => MSub.{u} Q j.1)).symm (d + 1)
      have hX3 : HasProjectiveDimensionLT (ModuleCat.of (Alg.{u} Q) (I →₀ MSub.{u} Q k)) (d + 2) :=
        (hSE.hasProjectiveDimensionLT_X₃_iff d hP).mpr hker
      have heq : 1 + d + 1 = d + 2 := by omega
      rw [heq]; exact hX3
    · rw [if_neg hne]
      have hinj : Function.Injective (πM.{u} Q k) := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro a ha
        obtain ⟨f, rfl⟩ := exact_M Q k a ha
        have hf0 : f = 0 := funext fun j => absurd ⟨j⟩ hne
        rw [hf0, map_zero]; rfl
      let e : PSub.{u} Q (Q.tgt k) ≃ₗ[Alg.{u} Q] MSub.{u} Q k :=
        LinearEquiv.ofBijective (πM.{u} Q k) ⟨hinj, πM_surjective Q k⟩
      have : Projective (ModuleCat.of (Alg.{u} Q) (I →₀ PSub.{u} Q (Q.tgt k))) :=
        projective_finsupp_P Q (Q.tgt k) I
      exact hasProjectiveDimensionLT_of_linearEquiv
        (Finsupp.mapRange.linearEquiv (α := I) e) 1

lemma hasProjectiveDimensionLT_finsupp_S (I : Type u) (v : Fin Q.V) :
    HasProjectiveDimensionLT (ModuleCat.of (Alg.{u} Q) (I →₀ SimpleMod.{u} Q v)) (pdS Q v + 1) := by
  rw [pdS]
  by_cases hne : Nonempty (Out Q v)
  · rw [if_pos hne]
    set d := (Finset.univ : Finset (Out Q v)).sup (fun k => pdM Q k.1)
    have hSE := shortExact_finsupp I (ιS.{u} Q v) (πS.{u} Q v) (πS_comp_ιS Q v)
      (ιS_injective Q v) (πS_surjective Q v) (exact_S Q v)
    have hP : Projective (ModuleCat.of (Alg.{u} Q) (I →₀ PSub.{u} Q v)) :=
      projective_finsupp_P Q v I
    have hpi : HasProjectiveDimensionLT
        (ModuleCat.of (Alg.{u} Q) ((k : Out Q v) → (I →₀ MSub.{u} Q k.1))) (d + 1) := by
      refine hasProjectiveDimensionLT_pi_of_forall _ (d + 1) fun k => ?_
      have hk_le : pdM Q k.1 ≤ d :=
        Finset.le_sup (f := fun k : Out Q v => pdM Q k.1) (Finset.mem_univ k)
      have := hasProjectiveDimensionLT_finsupp_M Q I k.1
      exact hasProjectiveDimensionLT_of_ge _ (pdM Q k.1 + 1) (d + 1) (Nat.add_le_add_right hk_le 1)
    have hker : HasProjectiveDimensionLT
        (ModuleCat.of (Alg.{u} Q) (I →₀ ((k : Out Q v) → MSub.{u} Q k.1))) (d + 1) :=
      hasProjectiveDimensionLT_of_linearEquiv
        (finsuppPiEquiv (R := Alg.{u} Q) I (fun k : Out Q v => MSub.{u} Q k.1)).symm (d + 1)
    have hX3 : HasProjectiveDimensionLT (ModuleCat.of (Alg.{u} Q) (I →₀ SimpleMod.{u} Q v)) (d + 2) :=
      (hSE.hasProjectiveDimensionLT_X₃_iff d hP).mpr hker
    have heq : 1 + d + 1 = d + 2 := by omega
    rw [heq]; exact hX3
  · rw [if_neg hne]
    have hinj : Function.Injective (πS.{u} Q v) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro a ha
      obtain ⟨f, rfl⟩ := exact_S Q v a ha
      have hf0 : f = 0 := funext fun k => absurd ⟨k⟩ hne
      rw [hf0, map_zero]; rfl
    let e : PSub.{u} Q v ≃ₗ[Alg.{u} Q] SimpleMod.{u} Q v :=
      LinearEquiv.ofBijective (πS.{u} Q v) ⟨hinj, πS_surjective Q v⟩
    have : Projective (ModuleCat.of (Alg.{u} Q) (I →₀ PSub.{u} Q v)) :=
      projective_finsupp_P Q v I
    exact hasProjectiveDimensionLT_of_linearEquiv
      (Finsupp.mapRange.linearEquiv (α := I) e) 1

lemma hasProjectiveDimensionLT_of_rad_annihilated (d : ℕ) (hd : ∀ v : Fin Q.V, pdS Q v ≤ d)
    (N : Type u) [AddCommGroup N] [Module (Alg.{u} Q) N]
    (hN : ∀ a : Alg.{u} Q, Alg.hasMinLen 1 a → ∀ x : N, a • x = 0) :
    HasProjectiveDimensionLT (ModuleCat.of (Alg.{u} Q) N) (d + 1) := by
  obtain ⟨I, ⟨e⟩⟩ := rad_annihilated_equiv Q N hN
  have : HasProjectiveDimensionLT
      (ModuleCat.of (Alg.{u} Q) ((v : Fin Q.V) → (I v →₀ SimpleMod.{u} Q v))) (d + 1) := by
    refine hasProjectiveDimensionLT_pi_of_forall _ (d + 1) fun v => ?_
    have := hasProjectiveDimensionLT_finsupp_S Q (I v) v
    exact hasProjectiveDimensionLT_of_ge _ (pdS Q v + 1) (d + 1) (Nat.add_le_add_right (hd v) 1)
  exact hasProjectiveDimensionLT_of_linearEquiv e.symm (d + 1)

lemma hasProjectiveDimensionLT_all_modules (d : ℕ) (hd : ∀ v : Fin Q.V, pdS Q v ≤ d)
    (X : ModuleCat.{u} (Alg.{u} Q)) :
    HasProjectiveDimensionLT X (d + 1) := by
  have hfilt : ∀ j : ℕ,
      HasProjectiveDimensionLT (ModuleCat.of (Alg.{u} Q) (radPow Q X (Q.m + 1 - j))) (d + 1) := by
    intro j
    induction j with
    | zero =>
      have hsub : Subsingleton (radPow Q X (Q.m + 1)) := by
        refine ⟨fun a b => Subtype.ext ?_⟩
        have ha : a.1 ∈ (⊥ : Submodule (Alg.{u} Q) X) := by rw [← radPow_m_succ Q X]; exact a.2
        have hb : b.1 ∈ (⊥ : Submodule (Alg.{u} Q) X) := by rw [← radPow_m_succ Q X]; exact b.2
        rw [(Submodule.mem_bot _).mp ha, (Submodule.mem_bot _).mp hb]
      exact hasProjectiveDimensionLT_of_subsingleton _ (d + 1)
    | succ j ih =>
      by_cases hj : Q.m + 1 ≤ j
      · have heq : Q.m + 1 - (j + 1) = Q.m + 1 - j := by omega
        rw [heq]; exact ih
      · set r := Q.m - j
        have hr1 : Q.m + 1 - (j + 1) = r := by omega
        have hr2 : Q.m + 1 - j = r + 1 := by omega
        rw [hr1]
        rw [hr2] at ih
        let F := radPow Q X r
        let G : Submodule (Alg.{u} Q) F := Submodule.comap F.subtype (radPow Q X (r + 1))
        have hle : radPow Q X (r + 1) ≤ F := radPow_antitone Q X r
        let eG : radPow Q X (r + 1) ≃ₗ[Alg.{u} Q] G :=
          { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
            invFun := fun y => ⟨y.1.1, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hG : HasProjectiveDimensionLT (ModuleCat.of (Alg.{u} Q) G) (d + 1) :=
          hasProjectiveDimensionLT_of_linearEquiv eG (d + 1)
        have hQ_ann : ∀ a : Alg.{u} Q, Alg.hasMinLen 1 a → ∀ q : (F ⧸ G), a • q = 0 := by
          intro a ha q
          induction q using Submodule.Quotient.induction_on with
          | H y =>
            rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
            exact radPow_smul_mem Q ha y.2
        have hQ : HasProjectiveDimensionLT (ModuleCat.of (Alg.{u} Q) (F ⧸ G)) (d + 1) :=
          hasProjectiveDimensionLT_of_rad_annihilated Q d hd (F ⧸ G) hQ_ann
        have hSE : (ShortComplex.moduleCatMk G.subtype G.mkQ (by
            refine LinearMap.ext fun y => ?_
            exact (Submodule.Quotient.mk_eq_zero G).mpr y.2)).ShortExact :=
          mk_shortExact _ _ _
            G.injective_subtype
            (Submodule.mkQ_surjective G)
            (fun y hy => ⟨⟨y, (Submodule.Quotient.mk_eq_zero G).mp hy⟩, rfl⟩)
        exact hSE.hasProjectiveDimensionLT_X₂ (d + 1) hG hQ
  have h0 : HasProjectiveDimensionLT (ModuleCat.of (Alg.{u} Q) (radPow Q X 0)) (d + 1) := by
    have := hfilt (Q.m + 1)
    rwa [Nat.sub_self] at this
  let eTop : radPow Q X 0 ≃ₗ[Alg.{u} Q] X :=
    { toFun := fun y => y.1
      invFun := fun x => ⟨x, by rw [radPow_zero]; trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact hasProjectiveDimensionLT_of_linearEquiv eTop (d + 1)

lemma globalDimension_eq (d : ℕ) (hd : ∀ v : Fin Q.V, pdS Q v ≤ d)
    (hmax : ∃ v₀ : Fin Q.V, pdS Q v₀ = d) :
    OMA.S_mo_312427.globalDimension (Alg.{u} Q) = (d : WithBot ℕ∞) := by
  rw [OMA.S_mo_312427.globalDimension]
  apply le_antisymm
  · refine iSup_le fun X => ?_
    exact (projectiveDimension_le_iff X d).mpr (hasProjectiveDimensionLT_all_modules Q d hd X)
  · obtain ⟨v₀, hv₀⟩ := hmax
    calc (d : WithBot ℕ∞) = (pdS Q v₀ : WithBot ℕ∞) := by rw [hv₀]
      _ = projectiveDimension (S.{u} Q v₀) := (projectiveDimension_S Q v₀).symm
      _ ≤ ⨆ (X : ModuleCat.{u} (Alg.{u} Q)), projectiveDimension X := le_iSup _ (S.{u} Q v₀)

end GlobalDim

/-! ### The target quiver `targetQuiver n t` and main theorem -/

section TargetQuiver

/-- The explicit quiver realizing `gldim = n` and `∑ pd(S_v) = n * t - 1` for all `n ≥ 1, t ≥ 2`. -/
abbrev targetQuiver (n t : ℕ) (_hn : 1 ≤ n) (ht : 2 ≤ t) : QuiverData where
  V := t
  m := n + (t - 2)
  src k := if h : k.val < n then ⟨k.val % 2, by omega⟩ else ⟨k.val - n + 2, by have := k.isLt; omega⟩
  tgt k := if k.val < n then ⟨(k.val + 1) % 2, by omega⟩ else ⟨n % 2, by omega⟩
  loopless k := by
    by_cases h : k.val < n
    · rw [dif_pos h, if_pos h]
      intro heq
      have hv := congr_arg Fin.val heq
      dsimp only at hv
      omega
    · rw [dif_neg h, if_neg h]
      intro heq
      have hv := congr_arg Fin.val heq
      dsimp only at hv
      omega

lemma targetQuiver_src_val {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t) (k : Fin (n + (t - 2))) :
    ((targetQuiver n t hn ht).src k).val = if k.val < n then k.val % 2 else k.val - n + 2 := by
  dsimp [targetQuiver]
  by_cases h : k.val < n
  · rw [dif_pos h, if_pos h]
  · rw [dif_neg h, if_neg h]

lemma targetQuiver_tgt_val {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t) (k : Fin (n + (t - 2))) :
    ((targetQuiver n t hn ht).tgt k).val = if k.val < n then (k.val + 1) % 2 else n % 2 := by
  dsimp [targetQuiver]
  by_cases h : k.val < n
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

lemma pdM_targetQuiver_lt {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t)
    (k : Fin (n + (t - 2))) (hk : k.val < n) :
    pdM (targetQuiver n t hn ht) k = k.val := by
  let Q := targetQuiver n t hn ht
  induction hc : k.val using Nat.strong_induction_on generalizing k hk with
  | h c ih =>
    rw [pdM]
    cases c with
    | zero =>
      have hemp : ¬ Nonempty (Prev Q k) := by
        rintro ⟨⟨j, hlt, _⟩⟩
        have : j.val < k.val := hlt
        omega
      rw [if_neg hemp]
    | succ c' =>
      let j₀ : Fin (n + (t - 2)) := ⟨c', by omega⟩
      have hj₀_prev : j₀ < k ∧ Q.src j₀ = Q.tgt k := by
        refine ⟨?_, ?_⟩
        · change c' < k.val; omega
        · apply Fin.ext
          rw [targetQuiver_src_val, targetQuiver_tgt_val]
          rw [if_pos (by dsimp [j₀]; omega), if_pos hk]
          dsimp [j₀]
          omega
      have hne : Nonempty (Prev Q k) := ⟨⟨j₀, hj₀_prev⟩⟩
      rw [if_pos hne]
      have hsup : (Finset.univ : Finset (Prev Q k)).sup (fun j => pdM Q j.1) = c' := by
        apply le_antisymm
        · refine Finset.sup_le fun j _ => ?_
          have hj_lt : j.1.val < c' + 1 := by
            have : j.1.val < k.val := j.2.1
            omega
          have hval : pdM Q j.1 = j.1.val := ih j.1.val hj_lt j.1 (by omega) rfl
          omega
        · have hval : pdM Q j₀ = c' := ih c' (Nat.lt_succ_self c') j₀ (by omega) rfl
          calc c' = pdM Q j₀ := hval.symm
            _ ≤ (Finset.univ : Finset (Prev Q k)).sup (fun j => pdM Q j.1) :=
              Finset.le_sup (f := fun j : Prev Q k => pdM Q j.1) (Finset.mem_univ ⟨j₀, hj₀_prev⟩)
      rw [hsup]
      omega

lemma pdM_targetQuiver_ge {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t)
    (k : Fin (n + (t - 2))) (hk : n ≤ k.val) :
    pdM (targetQuiver n t hn ht) k = n - 1 := by
  let Q := targetQuiver n t hn ht
  have hknot : ¬ k.val < n := by omega
  rw [pdM]
  by_cases hn1 : n = 1
  · have hemp : ¬ Nonempty (Prev Q k) := by
      rintro ⟨⟨j, _, hst⟩⟩
      have hval := congr_arg Fin.val hst
      rw [targetQuiver_src_val, targetQuiver_tgt_val, if_neg hknot] at hval
      split_ifs at hval <;> omega
    rw [if_neg hemp]
    omega
  · let j₀ : Fin (n + (t - 2)) := ⟨n - 2, by omega⟩
    have hj₀_prev : j₀ < k ∧ Q.src j₀ = Q.tgt k := by
      refine ⟨?_, ?_⟩
      · change n - 2 < k.val; omega
      · apply Fin.ext
        rw [targetQuiver_src_val, targetQuiver_tgt_val]
        rw [if_pos (by dsimp [j₀]; omega), if_neg hknot]
        dsimp [j₀]
        omega
    have hne : Nonempty (Prev Q k) := ⟨⟨j₀, hj₀_prev⟩⟩
    rw [if_pos hne]
    have hsup : (Finset.univ : Finset (Prev Q k)).sup (fun j => pdM Q j.1) = n - 2 := by
      apply le_antisymm
      · refine Finset.sup_le fun j _ => ?_
        have hval := congr_arg Fin.val j.2.2
        rw [targetQuiver_src_val, targetQuiver_tgt_val, if_neg hknot] at hval
        have hj_lt : j.1.val < n := by
          by_contra hge
          rw [if_neg hge] at hval
          omega
        rw [if_pos hj_lt] at hval
        rw [pdM_targetQuiver_lt hn ht j.1 hj_lt]
        omega
      · calc n - 2 = pdM Q j₀ := (pdM_targetQuiver_lt hn ht j₀ (by dsimp [j₀]; omega)).symm
          _ ≤ (Finset.univ : Finset (Prev Q k)).sup (fun j => pdM Q j.1) :=
            Finset.le_sup (f := fun j : Prev Q k => pdM Q j.1) (Finset.mem_univ ⟨j₀, hj₀_prev⟩)
    rw [hsup]
    omega

lemma pdS_targetQuiver {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t) (v : Fin t) :
    pdS (targetQuiver n t hn ht) v = if v.val = n % 2 then n - 1 else n := by
  let Q := targetQuiver n t hn ht
  rw [pdS]
  by_cases hv2 : 2 ≤ v.val
  · have hvne : v.val ≠ n % 2 := by omega
    rw [if_neg hvne]
    let k₀ : Fin (n + (t - 2)) := ⟨n + (v.val - 2), by have := v.isLt; omega⟩
    have hk₀_out : Q.src k₀ = v := by
      apply Fin.ext
      rw [targetQuiver_src_val, if_neg (by dsimp [k₀]; omega)]
      dsimp [k₀]
      omega
    have hne : Nonempty (Out Q v) := ⟨⟨k₀, hk₀_out⟩⟩
    rw [if_pos hne]
    have hsup : (Finset.univ : Finset (Out Q v)).sup (fun k => pdM Q k.1) = n - 1 := by
      apply le_antisymm
      · refine Finset.sup_le fun k _ => ?_
        have hval := congr_arg Fin.val k.2
        rw [targetQuiver_src_val] at hval
        have hk_ge : n ≤ k.1.val := by
          by_contra hlt
          push Not at hlt
          rw [if_pos hlt] at hval
          omega
        rw [pdM_targetQuiver_ge hn ht k.1 hk_ge]
      · calc n - 1 = pdM Q k₀ := (pdM_targetQuiver_ge hn ht k₀ (by dsimp [k₀]; omega)).symm
          _ ≤ (Finset.univ : Finset (Out Q v)).sup (fun k => pdM Q k.1) :=
            Finset.le_sup (f := fun k : Out Q v => pdM Q k.1) (Finset.mem_univ ⟨k₀, hk₀_out⟩)
    rw [hsup]
    omega
  · by_cases hv0 : v.val = 0
    · let k₀ : Fin (n + (t - 2)) := ⟨0, by omega⟩
      have hk₀_out : Q.src k₀ = v := by
        apply Fin.ext
        rw [targetQuiver_src_val, if_pos (by dsimp [k₀]; omega)]
        dsimp [k₀]
        omega
      have hne : Nonempty (Out Q v) := ⟨⟨k₀, hk₀_out⟩⟩
      rw [if_pos hne]
      by_cases hpar : n % 2 = 0
      · rw [if_pos (by omega)]
        let kmax : Fin (n + (t - 2)) := ⟨n - 2, by omega⟩
        have hkmax_out : Q.src kmax = v := by
          apply Fin.ext
          rw [targetQuiver_src_val, if_pos (by dsimp [kmax]; omega)]
          dsimp [kmax]
          omega
        have hsup : (Finset.univ : Finset (Out Q v)).sup (fun k => pdM Q k.1) = n - 2 := by
          apply le_antisymm
          · refine Finset.sup_le fun k _ => ?_
            have hval := congr_arg Fin.val k.2
            rw [targetQuiver_src_val] at hval
            have hk_lt : k.1.val < n := by
              by_contra hge
              rw [if_neg hge] at hval
              omega
            rw [if_pos hk_lt] at hval
            rw [pdM_targetQuiver_lt hn ht k.1 hk_lt]
            omega
          · calc n - 2 = pdM Q kmax := (pdM_targetQuiver_lt hn ht kmax (by dsimp [kmax]; omega)).symm
              _ ≤ (Finset.univ : Finset (Out Q v)).sup (fun k => pdM Q k.1) :=
                Finset.le_sup (f := fun k : Out Q v => pdM Q k.1) (Finset.mem_univ ⟨kmax, hkmax_out⟩)
        rw [hsup]; omega
      · rw [if_neg (by omega)]
        let kmax : Fin (n + (t - 2)) := ⟨n - 1, by omega⟩
        have hkmax_out : Q.src kmax = v := by
          apply Fin.ext
          rw [targetQuiver_src_val, if_pos (by dsimp [kmax]; omega)]
          dsimp [kmax]
          omega
        have hsup : (Finset.univ : Finset (Out Q v)).sup (fun k => pdM Q k.1) = n - 1 := by
          apply le_antisymm
          · refine Finset.sup_le fun k _ => ?_
            have hval := congr_arg Fin.val k.2
            rw [targetQuiver_src_val] at hval
            have hk_lt : k.1.val < n := by
              by_contra hge
              rw [if_neg hge] at hval
              omega
            rw [pdM_targetQuiver_lt hn ht k.1 hk_lt]
            omega
          · calc n - 1 = pdM Q kmax := (pdM_targetQuiver_lt hn ht kmax (by dsimp [kmax]; omega)).symm
              _ ≤ (Finset.univ : Finset (Out Q v)).sup (fun k => pdM Q k.1) :=
                Finset.le_sup (f := fun k : Out Q v => pdM Q k.1) (Finset.mem_univ ⟨kmax, hkmax_out⟩)
        rw [hsup]; omega
    · have hv1 : v.val = 1 := by omega
      by_cases hn1 : n = 1
      · have hemp : ¬ Nonempty (Out Q v) := by
          rintro ⟨⟨k, hk⟩⟩
          have hval := congr_arg Fin.val hk
          rw [targetQuiver_src_val] at hval
          split_ifs at hval <;> omega
        rw [if_neg hemp, if_pos (by omega)]
        omega
      · let k₀ : Fin (n + (t - 2)) := ⟨1, by omega⟩
        have hk₀_out : Q.src k₀ = v := by
          apply Fin.ext
          rw [targetQuiver_src_val, if_pos (by dsimp [k₀]; omega)]
          dsimp [k₀]
          omega
        have hne : Nonempty (Out Q v) := ⟨⟨k₀, hk₀_out⟩⟩
        rw [if_pos hne]
        by_cases hpar : n % 2 = 1
        · rw [if_pos (by omega)]
          let kmax : Fin (n + (t - 2)) := ⟨n - 2, by omega⟩
          have hkmax_out : Q.src kmax = v := by
            apply Fin.ext
            rw [targetQuiver_src_val, if_pos (by dsimp [kmax]; omega)]
            dsimp [kmax]
            omega
          have hsup : (Finset.univ : Finset (Out Q v)).sup (fun k => pdM Q k.1) = n - 2 := by
            apply le_antisymm
            · refine Finset.sup_le fun k _ => ?_
              have hval := congr_arg Fin.val k.2
              rw [targetQuiver_src_val] at hval
              have hk_lt : k.1.val < n := by
                by_contra hge
                rw [if_neg hge] at hval
                omega
              rw [if_pos hk_lt] at hval
              rw [pdM_targetQuiver_lt hn ht k.1 hk_lt]
              omega
            · calc n - 2 = pdM Q kmax := (pdM_targetQuiver_lt hn ht kmax (by dsimp [kmax]; omega)).symm
                _ ≤ (Finset.univ : Finset (Out Q v)).sup (fun k => pdM Q k.1) :=
                  Finset.le_sup (f := fun k : Out Q v => pdM Q k.1) (Finset.mem_univ ⟨kmax, hkmax_out⟩)
          rw [hsup]; omega
        · rw [if_neg (by omega)]
          let kmax : Fin (n + (t - 2)) := ⟨n - 1, by omega⟩
          have hkmax_out : Q.src kmax = v := by
            apply Fin.ext
            rw [targetQuiver_src_val, if_pos (by dsimp [kmax]; omega)]
            dsimp [kmax]
            omega
          have hsup : (Finset.univ : Finset (Out Q v)).sup (fun k => pdM Q k.1) = n - 1 := by
            apply le_antisymm
            · refine Finset.sup_le fun k _ => ?_
              have hval := congr_arg Fin.val k.2
              rw [targetQuiver_src_val] at hval
              have hk_lt : k.1.val < n := by
                by_contra hge
                rw [if_neg hge] at hval
                omega
              rw [pdM_targetQuiver_lt hn ht k.1 hk_lt]
              omega
            · calc n - 1 = pdM Q kmax := (pdM_targetQuiver_lt hn ht kmax (by dsimp [kmax]; omega)).symm
                _ ≤ (Finset.univ : Finset (Out Q v)).sup (fun k => pdM Q k.1) :=
                  Finset.le_sup (f := fun k : Out Q v => pdM Q k.1) (Finset.mem_univ ⟨kmax, hkmax_out⟩)
          rw [hsup]; omega

lemma sum_pdS_targetQuiver {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t) :
    (∑ v : Fin t, pdS (targetQuiver n t hn ht) v) = n * t - 1 := by
  let w : Fin t := ⟨n % 2, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
  have hw : pdS (targetQuiver n t hn ht) w = n - 1 := by
    rw [pdS_targetQuiver hn ht w]; simp [w]
  have hrest : (∑ v ∈ Finset.univ.erase w, pdS (targetQuiver n t hn ht) v) = (t - 1) * n := by
    have hcongr : (∑ v ∈ Finset.univ.erase w, pdS (targetQuiver n t hn ht) v) =
        ∑ _v ∈ Finset.univ.erase w, n := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hne : v ≠ w := Finset.ne_of_mem_erase hv
      have hne_val : v.val ≠ n % 2 := fun h => hne (Fin.ext h)
      rw [pdS_targetQuiver hn ht v, if_neg hne_val]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ w),
      Finset.card_fin, smul_eq_mul]
  rw [hw, hrest]
  have hmul : (t - 1) * n + n = n * t := by
    calc (t - 1) * n + n = (t - 1 + 1) * n := by rw [add_mul, one_mul]
      _ = t * n := by rw [Nat.sub_add_cancel (by omega)]
      _ = n * t := mul_comm t n
  omega

theorem main_proof :
    ∀ (n t : ℕ), 1 ≤ n → 2 ≤ t →
      ∃ (k A : Type u) (_ : Field k) (_ : Ring A) (_ : Algebra k A)
        (_ : Module.Finite k A),
        OMA.S_mo_312427.globalDimension A = n ∧
          ∃ (S : Fin t → ModuleCat.{u} A),
            (∀ i, Simple (S i)) ∧
              (∀ i j, i ≠ j → IsEmpty (S i ≅ S j)) ∧
                (∀ (M : ModuleCat.{u} A), Simple M → ∃ i, Nonempty (M ≅ S i)) ∧
                  ∃ (p : Fin t → ℕ),
                    (∀ i, projectiveDimension (S i) = p i) ∧
                      ∑ i, p i = n * t - 1 := by
  intro n t hn ht
  let Q := targetQuiver n t hn ht
  refine ⟨K.{u}, Alg.{u} Q, inferInstance, inferInstance, inferInstance, inferInstance,
    ?_, S.{u} Q, ?_, ?_, ?_, pdS Q, ?_, ?_⟩
  · refine globalDimension_eq Q n (fun v => ?_) ?_
    · rw [pdS_targetQuiver hn ht v]; split_ifs <;> omega
    · refine ⟨(⟨(n + 1) % 2, by omega⟩ : Fin t), ?_⟩
      rw [pdS_targetQuiver hn ht (⟨(n + 1) % 2, by omega⟩ : Fin t)]
      rw [if_neg (by dsimp; omega)]
  · exact fun v => simple_S Q v
  · exact fun v w h => S_not_iso_of_ne Q h
  · exact fun X hX => simple_iso_S Q X hX
  · exact fun v => projectiveDimension_S Q v
  · exact sum_pdS_targetQuiver hn ht

end TargetQuiver

end OMA.Mo312427

theorem OMA.solution : type_of% @OMA.S_mo_312427.main :=
  OMA.Mo312427.main_proof
