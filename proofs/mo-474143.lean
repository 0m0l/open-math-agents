import OMAStatements.S_mo_474143
import Mathlib

namespace OMA.P474143

open OMA.S_mo_474143 Finset

/-! List-based model of walks, bridged to the statement at the end. -/

def words {α : Type} [DecidableEq α] (A : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n+1 => (A ×ˢ words A n).image (fun p => p.1 :: p.2)

def finish {H : Type} [Group H] (w : List (Move H)) : Grp H := (w.map mv).prod

noncomputable def radius {H : Type} [Group H] (x : Grp H) : ℕ :=
  sInf {n | ∃ w, finish w = x ∧ w.length = n}

section defs

variable (H : Type) [Group H] [Fintype H] [DecidableEq H]

def paths (n : ℕ) := words (Finset.univ : Finset (Move H)) n

noncomputable def shell (l : ℕ) : Finset (Grp H) :=
  ((paths H l).image finish).filter (fun x => radius x = l)

noncomputable def hit (n l : ℕ) :=
  (paths H n).filter (fun w => radius (finish w) = l)

noncomputable def mean (n : ℕ) : ℝ :=
  (∑ w ∈ paths H n, (radius (finish w) : ℝ)) / (paths H n).card

end defs

section basics

variable {H : Type} [Group H]

lemma toWord_letter (a : Alph) (b : Bool) : (ltr a b).toWord = [(a, b)] := by
  simp [ltr, FreeGroup.toWord_mk]

lemma letter_ne_one (a : Alph) (b : Bool) : ltr a b ≠ 1 := by
  intro h
  have := congrArg FreeGroup.toWord h
  rw [toWord_letter, FreeGroup.toWord_one] at this
  simp at this

lemma letter_inj {a a' : Alph} {b b' : Bool} (h : ltr a b = ltr a' b') : a = a' ∧ b = b' := by
  have := congrArg FreeGroup.toWord h
  rw [toWord_letter, toWord_letter] at this
  simpa using this

lemma letter_inv (a : Alph) (b : Bool) : (ltr a b)⁻¹ = ltr a (!b) := by
  simp [ltr, FreeGroup.inv_mk, FreeGroup.invRev]

lemma step_injective : Function.Injective (mv (H := H)) := by
  intro d1 d2 h
  rcases d1 with ⟨⟨a, b⟩, h1⟩ | ⟨a, b⟩ | h1 <;> rcases d2 with ⟨⟨a', b'⟩, h2⟩ | ⟨a', b'⟩ | h2 <;>
    simp only [mv, Prod.mk.injEq] at h
  · obtain ⟨e1, e2⟩ := letter_inj h.1
    simp only [Sum.inl.injEq] at e1
    rw [e1, e2, h.2]
  · have := (letter_inj h.1).1; simp at this
  · exact absurd h.1 (letter_ne_one _ _)
  · have := (letter_inj h.1).1; simp at this
  · obtain ⟨e1, e2⟩ := letter_inj h.1
    simp only [Sum.inr.injEq] at e1
    rw [e1, e2]
  · exact absurd h.1 (letter_ne_one _ _)
  · exact absurd h.1.symm (letter_ne_one _ _)
  · exact absurd h.1.symm (letter_ne_one _ _)
  · rw [Subtype.ext h.2]

lemma step_ne_one (d : Move H) : mv d ≠ 1 := by
  rcases d with ⟨⟨a, b⟩, h1⟩ | ⟨a, b⟩ | ⟨h1, hh⟩
  · intro h; exact letter_ne_one _ _ (congrArg Prod.fst h)
  · intro h; exact letter_ne_one _ _ (congrArg Prod.fst h)
  · intro h; exact hh (congrArg Prod.snd h)

lemma step_inv (d : Move H) : ∃ e, mv e = (mv d)⁻¹ := by
  rcases d with ⟨⟨a, b⟩, h1⟩ | ⟨a, b⟩ | ⟨h1, hh⟩
  · exact ⟨Sum.inl ((a, !b), h1⁻¹), by simp [mv, letter_inv]⟩
  · exact ⟨Sum.inr (Sum.inl (a, !b)), by simp [mv, letter_inv]⟩
  · exact ⟨Sum.inr (Sum.inr ⟨h1⁻¹, by simpa using hh⟩), by simp [mv]⟩

lemma finish_nil : finish ([] : List (Move H)) = 1 := rfl

lemma finish_cons (d : Move H) (w : List (Move H)) : finish (d :: w) = mv d * finish w := by
  simp [finish]

lemma finish_append (w w' : List (Move H)) : finish (w ++ w') = finish w * finish w' := by
  simp [finish]

def toD (x : Alph × Bool) : Move H :=
  match x with
  | (Sum.inl a, b) => Sum.inl ((a, b), 1)
  | (Sum.inr a, b) => Sum.inr (Sum.inl (a, b))

lemma step_toD (x : Alph × Bool) : mv (toD x : Move H) = (FreeGroup.mk [x], 1) := by
  rcases x with ⟨a | a, b⟩ <;> rfl

lemma finish_map_toD (L : List (Alph × Bool)) :
    finish (L.map toD : List (Move H)) = (FreeGroup.mk L, 1) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons, finish_cons, ih, step_toD]
    simp [FreeGroup.mul_mk]

lemma generate (x : Grp H) : ∃ w : List (Move H), finish w = x := by
  obtain ⟨g, h⟩ := x
  by_cases hh : h = 1
  · refine ⟨(FreeGroup.toWord g).map toD, ?_⟩
    rw [finish_map_toD, FreeGroup.mk_toWord, hh]
  · refine ⟨(FreeGroup.toWord g).map toD ++ [Sum.inr (Sum.inr ⟨h, hh⟩)], ?_⟩
    rw [finish_append, finish_map_toD, FreeGroup.mk_toWord, finish_cons, finish_nil]
    simp [mv]

def lets : Move H → List (Alph × Bool)
  | Sum.inl ((a, b), _) => [(Sum.inl a, b)]
  | Sum.inr (Sum.inl (a, b)) => [(Sum.inr a, b)]
  | Sum.inr (Sum.inr _) => []

lemma step_fst (d : Move H) : (mv d).1 = FreeGroup.mk (lets d) := by
  rcases d with ⟨⟨a, b⟩, h1⟩ | ⟨a, b⟩ | h1 <;> rfl

lemma finish_fst (w : List (Move H)) : (finish w).1 = FreeGroup.mk (w.flatMap lets) := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [finish_cons, Prod.fst_mul, ih, step_fst, List.flatMap_cons, FreeGroup.mul_mk]

lemma lets_length (d : Move H) : (lets d).length ≤ 1 := by
  rcases d with ⟨⟨a, b⟩, h1⟩ | ⟨a, b⟩ | h1 <;> simp [lets]

lemma flatMap_length (w : List (Move H)) : (w.flatMap lets).length ≤ w.length := by
  induction w with
  | nil => simp
  | cons d w ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := lets_length d
    omega

lemma norm_finish_le (w : List (Move H)) : FreeGroup.norm (finish w).1 ≤ w.length := by
  rw [finish_fst]
  exact le_trans FreeGroup.norm_mk_le (flatMap_length w)

lemma radius_le (w : List (Move H)) : radius (finish w) ≤ w.length :=
  Nat.sInf_le ⟨w, rfl, rfl⟩

lemma radius_spec (x : Grp H) : ∃ w : List (Move H), finish w = x ∧ w.length = radius x := by
  obtain ⟨w, hw⟩ := generate x
  exact Nat.sInf_mem (s := {n | ∃ w : List (Move H), finish w = x ∧ w.length = n}) ⟨w.length, w, hw, rfl⟩

lemma norm_le_radius (x : Grp H) : FreeGroup.norm x.1 ≤ radius x := by
  obtain ⟨w, hw, hl⟩ := radius_spec x
  rw [← hl, ← hw]
  exact norm_finish_le w

end basics

section words

variable {α : Type} [DecidableEq α]

lemma mem_words (A : Finset α) : ∀ (n : ℕ) (w : List α),
    w ∈ words A n ↔ w.length = n ∧ ∀ x ∈ w, x ∈ A
  | 0, w => by
    simp only [words, Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, _⟩; exact List.eq_nil_of_length_eq_zero h
  | n+1, w => by
    simp only [words, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩
      rw [mem_words A n v] at hv
      refine ⟨by simp [hv.1], ?_⟩
      intro y hy
      rcases List.mem_cons.1 hy with h | h
      · rw [h]; exact hx
      · exact hv.2 y h
    · rintro ⟨hl, hA⟩
      cases w with
      | nil => simp at hl
      | cons x v =>
        refine ⟨⟨x, v⟩, ⟨hA x (by simp), ?_⟩, rfl⟩
        rw [mem_words A n v]
        exact ⟨by simpa using hl, fun y hy => hA y (by simp [hy])⟩

lemma sum_words_succ {R : Type} [AddCommMonoid R] (A : Finset α) (n : ℕ) (f : List α → R) :
    ∑ w ∈ words A (n+1), f w = ∑ x ∈ A, ∑ w ∈ words A n, f (x :: w) := by
  show ∑ w ∈ (A ×ˢ words A n).image (fun p => p.1 :: p.2), f w = _
  rw [Finset.sum_image, Finset.sum_product]
  rintro ⟨x, v⟩ _ ⟨x', v'⟩ _ h
  simp only [List.cons.injEq] at h
  rw [h.1, h.2]

lemma card_words (A : Finset α) : ∀ n, (words A n).card = A.card ^ n
  | 0 => by simp [words]
  | n+1 => by
    rw [Finset.card_eq_sum_ones, sum_words_succ]
    simp only [← Finset.card_eq_sum_ones, card_words A n]
    rw [Finset.sum_const, smul_eq_mul, pow_succ, mul_comm]

end words

section paths

variable (H : Type) [Group H] [Fintype H] [DecidableEq H]

lemma mem_paths (n : ℕ) (w : List (Move H)) : w ∈ paths H n ↔ w.length = n := by
  simp [paths, mem_words]

lemma card_D : Fintype.card (Move H) = 5 * Fintype.card H + 2047 := by
  have h1 : Fintype.card {h : H // h ≠ 1} = Fintype.card H - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hpos : 0 < Fintype.card H := Fintype.card_pos
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, h1]
  omega

lemma card_paths (n : ℕ) : (paths H n).card = Fintype.card (Move H) ^ n := by
  simp [paths, card_words]

end paths

section drift

noncomputable def II (W : List (Alph × Bool)) (x : Alph × Bool) : ℝ :=
  if W.head? = some (x.1, !x.2) then 1 else 0

lemma II_nonneg (W : List (Alph × Bool)) (x : Alph × Bool) : 0 ≤ II W x := by
  unfold II; split_ifs <;> norm_num

lemma len_reduce_cons (x : Alph × Bool) (W : List (Alph × Bool)) (hW : FreeGroup.reduce W = W) :
    ((FreeGroup.reduce (x :: W)).length : ℝ) = W.length + 1 - 2 * II W x := by
  cases W with
  | nil => simp [II]
  | cons hd tl =>
    rw [FreeGroup.reduce.cons, hW]
    rcases hd with ⟨h1, h2⟩
    rcases x with ⟨x1, x2⟩
    simp only [II, List.head?_cons, Option.some.injEq, Prod.mk.injEq]
    by_cases hc : x1 = h1 ∧ x2 = !h2
    · obtain ⟨rfl, rfl⟩ := hc
      simp <;> ring
    · have hc' : ¬ (h1 = x1 ∧ h2 = !x2) := by
        rintro ⟨rfl, rfl⟩; exact hc ⟨rfl, by simp⟩
      simp only [if_neg hc, if_neg hc']
      simp <;> ring

lemma sum_II (W : List (Alph × Bool)) : ∑ x : Alph × Bool, II W x ≤ 1 := by
  cases h : W.head? with
  | none => simp [II, h]
  | some hd =>
    have e : ∀ x : Alph × Bool, II W x = if x = (hd.1, !hd.2) then 1 else 0 := by
      intro x
      simp only [II, h, Option.some.injEq]
      rcases x with ⟨x1, x2⟩
      rcases hd with ⟨h1, h2⟩
      simp only [Prod.mk.injEq]
      by_cases hc : h1 = x1 ∧ h2 = !x2
      · obtain ⟨rfl, rfl⟩ := hc; simp
      · have hc' : ¬ (x1 = h1 ∧ x2 = !h2) := by
          rintro ⟨rfl, rfl⟩; exact hc ⟨rfl, by simp⟩
        rw [if_neg hc, if_neg hc']
    simp only [e, Fintype.sum_ite_eq']
    exact le_refl _

lemma norm_mk_cons (x : Alph × Bool) (g : FreeGroup Alph) :
    FreeGroup.norm (FreeGroup.mk [x] * g) = (FreeGroup.reduce (x :: g.toWord)).length := by
  simp only [FreeGroup.norm, FreeGroup.toWord_mul, FreeGroup.toWord_mk, FreeGroup.reduce_singleton]
  rfl

variable (H : Type) [Group H] [Fintype H] [DecidableEq H]

theorem drift (g : FreeGroup Alph) :
    (Fintype.card (Move H) : ℝ) * FreeGroup.norm g + (2 * Fintype.card H + 2048) ≤
      ∑ d : Move H, (FreeGroup.norm ((mv d).1 * g) : ℝ) := by
  set W := g.toWord with hW
  have hred : FreeGroup.reduce W = W := FreeGroup.reduce_toWord g
  have hn : ∀ x : Alph × Bool,
      (FreeGroup.norm (FreeGroup.mk [x] * g) : ℝ) = W.length + 1 - 2 * II W x := by
    intro x; rw [norm_mk_cons, len_reduce_cons x W hred]
  have hnorm : (FreeGroup.norm g : ℝ) = W.length := rfl
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  have e1 : ∀ (a : Fin 2) (b : Bool) (h : H),
      (FreeGroup.norm ((mv (Sum.inl ((a, b), h) : Move H)).1 * g) : ℝ) =
        W.length + 1 - 2 * II W (Sum.inl a, b) := fun a b h => hn _
  have e2 : ∀ (a : Fin 1024) (b : Bool),
      (FreeGroup.norm ((mv (Sum.inr (Sum.inl (a, b)) : Move H)).1 * g) : ℝ) =
        W.length + 1 - 2 * II W (Sum.inr a, b) := fun a b => hn _
  have e3 : ∀ h : {h : H // h ≠ 1},
      (FreeGroup.norm ((mv (Sum.inr (Sum.inr h) : Move H)).1 * g) : ℝ) = W.length := by
    intro h; simp [mv]; rfl
  simp only [e1, e2, e3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hq1 : Fintype.card {h : H // h ≠ 1} = Fintype.card H - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hqpos : 1 ≤ Fintype.card H := Fintype.card_pos
  rw [hq1, card_D, Nat.cast_sub hqpos]
  have hS := sum_II W
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type] at hS
  set q : ℝ := (Fintype.card H : ℝ) with hq
  have hq1' : (1:ℝ) ≤ q := by rw [hq]; exact_mod_cast hqpos
  set S1 := ∑ a : Fin 2, ∑ b : Bool, II W (Sum.inl a, b) with hS1
  set S2 := ∑ a : Fin 1024, ∑ b : Bool, II W (Sum.inr a, b) with hS2
  have hS1n : 0 ≤ S1 := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => II_nonneg _ _))
  have hS2n : 0 ≤ S2 := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => II_nonneg _ _))
  have hA : ∑ a : Fin 2, ∑ b : Bool, q * ((W.length : ℝ) + 1 - 2 * II W (Sum.inl a, b)) =
      q * (4 * (W.length + 1) - 2 * S1) := by
    rw [hS1]
    simp only [Fin.sum_univ_two, Fintype.sum_bool]
    ring
  have hB : ∑ a : Fin 1024, ∑ b : Bool, ((W.length : ℝ) + 1 - 2 * II W (Sum.inr a, b)) =
      2048 * (W.length + 1) - 2 * S2 := by
    rw [hS2]
    simp only [Fintype.sum_bool, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      Fintype.card_bool]
    push_cast
    ring
  rw [hA, hB, hnorm]
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hq1') hS2n]

end drift

section mean

variable (H : Type) [Group H] [Fintype H] [DecidableEq H]

lemma sum_paths_succ {R : Type} [AddCommMonoid R] (n : ℕ) (f : List (Move H) → R) :
    ∑ w ∈ paths H (n+1), f w = ∑ d : Move H, ∑ w ∈ paths H n, f (d :: w) :=
  sum_words_succ _ n f

noncomputable def Snorm (n : ℕ) : ℝ := ∑ w ∈ paths H n, (FreeGroup.norm (finish w).1 : ℝ)

lemma Snorm_succ (n : ℕ) :
    (Fintype.card (Move H) : ℝ) * Snorm H n +
      (Fintype.card (Move H) : ℝ)^n * (2 * Fintype.card H + 2048) ≤ Snorm H (n+1) := by
  simp only [Snorm]
  rw [sum_paths_succ, Finset.sum_comm]
  simp only [finish_cons, Prod.fst_mul]
  calc _ = ∑ w ∈ paths H n, ((Fintype.card (Move H) : ℝ) * FreeGroup.norm (finish w).1 +
          (2 * Fintype.card H + 2048)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_paths, nsmul_eq_mul]
        push_cast; ring
    _ ≤ _ := Finset.sum_le_sum (fun w _ => drift H (finish w).1)

lemma Snorm_ge : ∀ n : ℕ, (n : ℝ) * ((2 * Fintype.card H + 2048) / Fintype.card (Move H)) *
    (Fintype.card (Move H) : ℝ)^n ≤ Snorm H n
  | 0 => by
    simp only [Snorm, paths, words, Finset.sum_singleton, CharP.cast_eq_zero, zero_mul]
    exact Nat.cast_nonneg _
  | n+1 => by
    have ih := Snorm_ge n
    have hs := Snorm_succ H n
    have hN : (0:ℝ) < Fintype.card (Move H) := by exact_mod_cast Fintype.card_pos
    set N : ℝ := (Fintype.card (Move H) : ℝ)
    set c : ℝ := 2 * (Fintype.card H : ℝ) + 2048
    calc ((n+1 : ℕ) : ℝ) * (c / N) * N^(n+1) = N * (n * (c / N) * N^n) + N^n * c := by
          push_cast; field_simp; ring
      _ ≤ N * Snorm H n + N^n * c := by gcongr
      _ ≤ Snorm H (n+1) := hs

theorem mean_bounds (n : ℕ) : (n:ℝ) / 3 ≤ mean H n ∧ mean H n ≤ n := by
  have hN : (0:ℝ) < Fintype.card (Move H) := by exact_mod_cast Fintype.card_pos
  have hcard : ((paths H n).card : ℝ) = (Fintype.card (Move H) : ℝ)^n := by
    rw [card_paths]; push_cast; ring
  have hpos : (0:ℝ) < (Fintype.card (Move H) : ℝ)^n := pow_pos hN n
  have hrad : ∀ w ∈ paths H n, radius (finish w) ≤ n := fun w hw => by
    have := radius_le w; rw [(mem_paths H n w).1 hw] at this; exact this
  have hnr : ∀ w ∈ paths H n, (FreeGroup.norm (finish w).1 : ℝ) ≤ radius (finish w) :=
    fun w _ => by exact_mod_cast norm_le_radius _
  constructor
  · simp only [mean]
    rw [hcard, le_div_iff₀ hpos]
    have hc : (1:ℝ)/3 ≤ (2 * Fintype.card H + 2048) / Fintype.card (Move H) := by
      rw [card_D, div_le_div_iff₀ (by norm_num) (by positivity)]
      push_cast; nlinarith
    calc (n:ℝ) / 3 * (Fintype.card (Move H) : ℝ)^n
        ≤ (n : ℝ) * ((2 * Fintype.card H + 2048) / Fintype.card (Move H)) *
            (Fintype.card (Move H) : ℝ)^n := by
          apply mul_le_mul_of_nonneg_right _ hpos.le
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n)
      _ ≤ Snorm H n := Snorm_ge H n
      _ ≤ _ := Finset.sum_le_sum hnr
  · simp only [mean]
    rw [hcard, div_le_iff₀ hpos]
    calc ∑ w ∈ paths H n, (radius (finish w) : ℝ) ≤ ∑ w ∈ paths H n, (n : ℝ) :=
          Finset.sum_le_sum (fun w hw => by exact_mod_cast hrad w hw)
      _ = n * (Fintype.card (Move H) : ℝ)^n := by
          rw [Finset.sum_const, card_paths, nsmul_eq_mul]; push_cast; ring

end mean

section count

variable {H : Type} [Group H]

def isF : Move H → Bool
  | Sum.inr (Sum.inl _) => true
  | _ => false

def cntD (w : List (Move H)) : ℕ := w.countP isF

def isR (x : Alph × Bool) : Bool := x.1.isRight

def cntG (g : FreeGroup Alph) : ℕ := g.toWord.countP isR

lemma countP_lets (d : Move H) : (lets d).countP isR = if isF d then 1 else 0 := by
  rcases d with ⟨⟨a, b⟩, h1⟩ | ⟨a, b⟩ | h1 <;> simp [lets, isR, isF]

lemma countP_flatMap (w : List (Move H)) : (w.flatMap lets).countP isR = cntD w := by
  induction w with
  | nil => simp [cntD]
  | cons d w ih =>
    rw [List.flatMap_cons, List.countP_append, ih, countP_lets]
    simp only [cntD, List.countP_cons]
    ring

lemma cntG_le (w : List (Move H)) : cntG (finish w).1 ≤ cntD w := by
  rw [cntG, finish_fst, FreeGroup.toWord_mk, ← countP_flatMap]
  exact List.Sublist.countP_le (FreeGroup.Red.sublist FreeGroup.reduce.red)

lemma reduce_pos : ∀ L : List (Alph × Bool), (∀ x ∈ L, x.2 = true) → FreeGroup.reduce L = L
  | [], _ => rfl
  | x :: L, h => by
    rw [FreeGroup.reduce.cons, reduce_pos L (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    cases L with
    | nil => rfl
    | cons y L' =>
      have hx : x.2 = true := h x (by simp)
      have hy : y.2 = true := h y (by simp)
      show (if x.1 = y.1 ∧ x.2 = !y.2 then L' else x :: y :: L') = _
      rw [if_neg]
      rw [hx, hy]; simp

abbrev X : Alph × Bool := (Sum.inl 0, true)

lemma flat1 (L : List H) :
    (L.map (fun h => (Sum.inl ((0, true), h) : Move H))).flatMap lets = List.replicate L.length X := by
  induction L with
  | nil => rfl
  | cons h L ih =>
    rw [List.map_cons, List.flatMap_cons, ih, List.length_cons, List.replicate_succ]
    rfl

lemma flat2 (L : List {h : H // h ≠ 1}) :
    (L.map (fun h => (Sum.inr (Sum.inr h) : Move H))).flatMap lets = [] := by
  induction L with
  | nil => rfl
  | cons h L ih =>
    rw [List.map_cons, List.flatMap_cons, ih]
    rfl

lemma norm_rep (k : ℕ) : FreeGroup.norm (FreeGroup.mk (List.replicate k X)) = k := by
  simp [FreeGroup.norm, FreeGroup.toWord_mk]

def uu : Move H := Sum.inl ((0, true), 1)

lemma finish_rep (k : ℕ) : finish (List.replicate k (uu : Move H)) = (FreeGroup.mk (List.replicate k X), 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, finish_cons, ih]
    show ((ltr (Sum.inl 0) true, (1:H)) * (FreeGroup.mk (List.replicate k X), 1)) = _
    rw [Prod.mk_mul_mk, ltr, FreeGroup.mul_mk, mul_one]
    rfl

lemma radius_rep (k : ℕ) (h : H) : radius ((FreeGroup.mk (List.replicate (k+1) X), h) : Grp H) ≤ k + 1 := by
  have e : finish ((Sum.inl ((0, true), h) : Move H) :: List.replicate k uu) =
      (FreeGroup.mk (List.replicate (k+1) X), h) := by
    rw [finish_cons, finish_rep]
    show ((ltr (Sum.inl 0) true, h) * (FreeGroup.mk (List.replicate k X), 1)) = _
    rw [Prod.mk_mul_mk, ltr, FreeGroup.mul_mk, mul_one]
    rfl
  have := radius_le ((Sum.inl ((0, true), h) : Move H) :: List.replicate k uu)
  rw [e] at this
  simpa using this

end count

section gen

variable (H : Type) [Group H] [Fintype H] [DecidableEq H]

lemma ZD (t : ℝ) : ∀ n, ∑ w ∈ paths H n, t ^ (cntD w) =
    (∑ d : Move H, t ^ (if isF d then 1 else 0)) ^ n
  | 0 => by simp [paths, words, cntD]
  | n+1 => by
    rw [sum_paths_succ, pow_succ, ← ZD t n, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    simp only [cntD, List.countP_cons, pow_add]

lemma bad_bound (t : ℝ) (ht : 1 ≤ t) (n k : ℕ) :
    (((paths H n).filter (fun w => k ≤ cntD w)).card : ℝ) * t ^ k ≤
      (∑ d : Move H, t ^ (if isF d then 1 else 0)) ^ n := by
  rw [← ZD H t n, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  calc ∑ w ∈ (paths H n).filter (fun w => k ≤ cntD w), ((1:ℕ):ℝ) * t ^ k
      ≤ ∑ w ∈ (paths H n).filter (fun w => k ≤ cntD w), t ^ cntD w := by
        refine Finset.sum_le_sum (fun w hw => ?_)
        rw [Finset.mem_filter] at hw
        rw [Nat.cast_one, one_mul]
        exact pow_le_pow_right₀ ht hw.2
    _ ≤ ∑ w ∈ paths H n, t ^ cntD w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => pow_nonneg (by linarith) _)

lemma sum_weight_D (t : ℝ) : ∑ d : Move H, t ^ (if isF d then 1 else 0) =
    4 * Fintype.card H + 2048 * t + Fintype.card {h : H // h ≠ 1} := by
  simp [Fintype.sum_sum_type, isF, Fintype.sum_prod_type]
  ring

lemma ZG : ∀ k, ∑ L ∈ words (univ : Finset (Alph × Bool)) k, (1/2048 : ℝ) ^ (L.countP isR) = 5 ^ k
  | 0 => by simp [words]
  | k+1 => by
    rw [sum_words_succ, pow_succ, ← ZG k]
    have e : ∀ x : Alph × Bool, ∑ L ∈ words (univ : Finset (Alph × Bool)) k,
        (1/2048 : ℝ) ^ ((x :: L).countP isR) =
        (∑ L ∈ words (univ : Finset (Alph × Bool)) k, (1/2048 : ℝ) ^ (L.countP isR)) *
          (1/2048 : ℝ) ^ (if isR x then 1 else 0) := by
      intro x
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun L _ => ?_)
      simp only [List.countP_cons, pow_add]
    have e5 : ∑ x : Alph × Bool, (1/2048 : ℝ) ^ (if isR x then 1 else 0) = 5 := by
      simp [Fintype.sum_prod_type, Fintype.sum_sum_type, isR]
      norm_num
    simp only [e, ← Finset.mul_sum, e5]

lemma ccount (k j : ℕ) :
    (((words (univ : Finset (Alph × Bool)) k).filter (fun L => L.countP isR ≤ j)).card : ℝ) ≤
      5 ^ k * 2048 ^ j := by
  rw [← ZG k, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  calc ∑ L ∈ (words (univ : Finset (Alph × Bool)) k).filter (fun L => L.countP isR ≤ j), ((1:ℕ):ℝ)
      ≤ ∑ L ∈ (words (univ : Finset (Alph × Bool)) k).filter (fun L => L.countP isR ≤ j),
          (1/2048 : ℝ) ^ (L.countP isR) * 2048 ^ j := by
        refine Finset.sum_le_sum (fun L hL => ?_)
        rw [Finset.mem_filter] at hL
        rw [Nat.cast_one, one_div_pow, one_div_mul_eq_div]
        rw [one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) hL.2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)

def hitw {l m : ℕ} (p : (Fin l → H) × (Fin m → {h : H // h ≠ 1})) : List (Move H) :=
  (List.ofFn p.1).map (fun h => (Sum.inl ((0, true), h) : Move H)) ++
    (List.ofFn p.2).map (fun h => (Sum.inr (Sum.inr h) : Move H))

lemma hitw_fst {l m : ℕ} (p : (Fin l → H) × (Fin m → {h : H // h ≠ 1})) :
    (finish (hitw H p)).1 = FreeGroup.mk (List.replicate l X) := by
  rw [finish_fst, hitw, List.flatMap_append, flat1, flat2, List.append_nil, List.length_ofFn]

lemma hitw_len {l m : ℕ} (p : (Fin l → H) × (Fin m → {h : H // h ≠ 1})) :
    (hitw H p).length = l + m := by
  simp [hitw]

lemma hitw_radius {l m : ℕ} (hl : 0 < l) (p : (Fin l → H) × (Fin m → {h : H // h ≠ 1})) :
    radius (finish (hitw H p)) = l := by
  apply le_antisymm
  · obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    have e : finish (hitw H p) = (FreeGroup.mk (List.replicate (k+1) X), (finish (hitw H p)).2) := by
      rw [← hitw_fst H p]
    rw [e]
    exact radius_rep k _
  · have := norm_le_radius (finish (hitw H p))
    rw [hitw_fst, norm_rep] at this
    exact this

lemma hitw_inj {l m : ℕ} : Function.Injective (hitw H (l := l) (m := m)) := by
  intro p p' h
  simp only [hitw] at h
  obtain ⟨h1, h2⟩ := List.append_inj' h (by simp)
  have i1 : Function.Injective (fun h => (Sum.inl ((0, true), h) : Move H)) := by
    intro a b hab; simpa using hab
  have i2 : Function.Injective (fun h => (Sum.inr (Sum.inr h) : Move H)) := by
    intro a b hab; simpa using hab
  have e1 := List.ofFn_injective (List.map_injective_iff.2 i1 h1)
  have e2 := List.ofFn_injective (List.map_injective_iff.2 i2 h2)
  exact Prod.ext e1 e2

lemma hit_card (l m : ℕ) (hl : 0 < l) :
    Fintype.card H ^ l * (Fintype.card H - 1) ^ m ≤ (hit H (l + m) l).card := by
  have hc : Fintype.card ((Fin l → H) × (Fin m → {h : H // h ≠ 1})) =
      Fintype.card H ^ l * (Fintype.card H - 1) ^ m := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [← hc, ← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (hitw H)
  · intro p _
    simp only [hit, Finset.mem_coe, Finset.mem_filter, mem_paths]
    exact ⟨hitw_len H p, hitw_radius H hl p⟩
  · intro p _ p' _ h
    exact hitw_inj H h

def shw {l : ℕ} (a : Fin l → Fin 1024) : List (Alph × Bool) :=
  List.ofFn (fun i => ((Sum.inr (a i) : Alph), true))

lemma shw_red {l : ℕ} (a : Fin l → Fin 1024) : FreeGroup.reduce (shw a) = shw a :=
  reduce_pos _ (fun x hx => by
    simp only [shw, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    rfl)

lemma shw_mem {l : ℕ} (a : Fin l → Fin 1024) :
    ((FreeGroup.mk (shw a), (1:H)) : Grp H) ∈ shell H l := by
  have hf : finish ((shw a).map toD : List (Move H)) = (FreeGroup.mk (shw a), 1) := finish_map_toD _
  have hlen : ((shw a).map toD : List (Move H)).length = l := by simp [shw]
  simp only [shell, Finset.mem_filter, Finset.mem_image]
  refine ⟨⟨(shw a).map toD, (mem_paths H l _).2 hlen, hf⟩, ?_⟩
  apply le_antisymm
  · have := radius_le ((shw a).map toD : List (Move H))
    rw [hf, hlen] at this
    exact this
  · have := norm_le_radius ((FreeGroup.mk (shw a), (1:H)) : Grp H)
    simp only [FreeGroup.norm, FreeGroup.toWord_mk, shw_red] at this
    simpa [shw] using this

lemma shell_card (l : ℕ) : 1024 ^ l ≤ (shell H l).card := by
  have hc : Fintype.card (Fin l → Fin 1024) = 1024 ^ l := by simp
  rw [← hc, ← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (fun a => ((FreeGroup.mk (shw a), (1:H)) : Grp H))
  · intro a _
    exact shw_mem H a
  · intro a _ b _ h
    simp only [Prod.mk.injEq, and_true] at h
    have h2 := congrArg FreeGroup.toWord h
    rw [FreeGroup.toWord_mk, FreeGroup.toWord_mk, shw_red, shw_red] at h2
    have h3 := List.ofFn_injective h2
    funext i
    have := congrFun h3 i
    simpa using this

lemma A_card (l j : ℕ) :
    ((((shell H l).filter (fun x => cntG x.1 ≤ j)).card : ℕ) : ℝ) ≤
      Fintype.card H * ((l + 1) * (5 ^ l * 2048 ^ j)) := by
  set T := (range (l+1)).biUnion
    (fun k => (words (univ : Finset (Alph × Bool)) k).filter (fun L => L.countP isR ≤ j)) with hT
  have hsub : (shell H l).filter (fun x => cntG x.1 ≤ j) ⊆
      (T ×ˢ (univ : Finset H)).image (fun p => ((FreeGroup.mk p.1, p.2) : Grp H)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hx1, hx2⟩ := hx
    simp only [shell, Finset.mem_filter] at hx1
    rw [Finset.mem_image]
    refine ⟨(x.1.toWord, x.2), ?_, by rw [FreeGroup.mk_toWord]⟩
    rw [Finset.mem_product, hT, Finset.mem_biUnion]
    refine ⟨⟨x.1.toWord.length, ?_, ?_⟩, Finset.mem_univ _⟩
    · rw [Finset.mem_range]
      have := norm_le_radius x
      rw [hx1.2] at this
      exact Nat.lt_succ_of_le this
    · rw [Finset.mem_filter, mem_words]
      simp only [Finset.mem_univ, implies_true, and_true, true_and]
      exact hx2
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_product, Finset.card_univ] at h1
  have h2 := (Finset.card_biUnion_le (s := range (l+1))
    (t := fun k => (words (univ : Finset (Alph × Bool)) k).filter (fun L => L.countP isR ≤ j)))
  rw [← hT] at h2
  have h3 : ((T.card : ℕ) : ℝ) ≤ (l + 1) * (5 ^ l * 2048 ^ j) := by
    calc ((T.card : ℕ) : ℝ) ≤ ∑ k ∈ range (l+1),
        (((words (univ : Finset (Alph × Bool)) k).filter (fun L => L.countP isR ≤ j)).card : ℝ) := by
          exact_mod_cast h2
      _ ≤ ∑ k ∈ range (l+1), (5 ^ l * 2048 ^ j : ℝ) := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          rw [Finset.mem_range] at hk
          refine (ccount k j).trans ?_
          gcongr
          · norm_num
          · omega
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  calc ((((shell H l).filter (fun x => cntG x.1 ≤ j)).card : ℕ) : ℝ)
      ≤ ((T.card * Fintype.card H : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (T.card : ℝ) * Fintype.card H := by push_cast; ring
    _ ≤ (l + 1) * (5 ^ l * 2048 ^ j) * Fintype.card H :=
        mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)
    _ = _ := by ring

lemma nat_fact (l j : ℕ) (h : 3 * j ≤ l) : (l + 1) * 2048 ^ j ≤ 64 ^ l := by
  rw [← Nat.pow_le_pow_iff_left (by norm_num : 3 ≠ 0)]
  calc ((l + 1) * 2048 ^ j) ^ 3 = (l + 1) ^ 3 * 2048 ^ (3 * j) := by
        rw [mul_pow, ← pow_mul, mul_comm j 3]
    _ ≤ (2 ^ l) ^ 3 * 2048 ^ l :=
        Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_two_pow_self 3)
          (Nat.pow_le_pow_right (by norm_num) h)
    _ = 2 ^ (14 * l) := by
        rw [show (2048:ℕ) = 2 ^ 11 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1; ring
    _ ≤ 2 ^ (18 * l) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = (64 ^ l) ^ 3 := by
        rw [show (64:ℕ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_mul]
        congr 1; ring

theorem last (hq : 2 ^ 80 ≤ Fintype.card H) (n l : ℕ) (hl : 0 < l) (hnl : n ≤ 4 * l)
    (hln : l ≤ n) :
    0 < (hit H n l).card ∧ 0 < (shell H l).card ∧
      ∃ A : Finset (Grp H), A ⊆ shell H l ∧
        1 - (1/2:ℝ)^n ≤
          (((hit H n l).filter (fun w => finish w ∈ A)).card : ℝ) / (hit H n l).card ∧
        (A.card : ℝ) / (shell H l).card ≤ Fintype.card H * (1/2:ℝ)^l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hln
  set q := Fintype.card H with hqdef
  set j := (l + m) / 12 with hj
  have hq2 : 2 ≤ q := le_trans (by norm_num) hq
  have hqR : (2:ℝ) ^ 80 ≤ q := by exact_mod_cast hq
  have hhit := hit_card H l m hl
  have hhitpos : 0 < (hit H (l + m) l).card :=
    lt_of_lt_of_le (Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)) hhit
  have hsh := shell_card H l
  have hshpos : 0 < (shell H l).card := lt_of_lt_of_le (pow_pos (by norm_num) _) hsh
  refine ⟨hhitpos, hshpos, (shell H l).filter (fun x => cntG x.1 ≤ j), Finset.filter_subset _ _, ?_, ?_⟩
  · -- the hitting side
    set A := (shell H l).filter (fun x => cntG x.1 ≤ j) with hA
    set hitS := hit H (l + m) l with hhitS
    set Bad := (paths H (l + m)).filter (fun w => j + 1 ≤ cntD w) with hBad
    have hsplit := Finset.card_filter_add_card_filter_not (s := hitS) (fun w => finish w ∈ A)
    have hsubB : hitS.filter (fun w => ¬ finish w ∈ A) ⊆ Bad := by
      intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨hw1, hw2⟩ := hw
      rw [hhitS] at hw1
      simp only [hit, Finset.mem_filter] at hw1
      rw [hBad, Finset.mem_filter]
      refine ⟨hw1.1, ?_⟩
      have hsh : finish w ∈ shell H l := by
        simp only [shell, Finset.mem_filter, Finset.mem_image]
        refine ⟨?_, hw1.2⟩
        obtain ⟨w', hw', hl'⟩ := radius_spec (finish w)
        exact ⟨w', (mem_paths H l w').2 (hl'.trans hw1.2), hw'⟩
      have hnot : ¬ cntG (finish w).1 ≤ j := by
        intro hc; apply hw2; rw [hA, Finset.mem_filter]; exact ⟨hsh, hc⟩
      have := cntG_le w
      omega
    have hB1 := Finset.card_le_card hsubB
    -- generating function bound
    set t : ℝ := (q : ℝ) / 2048 with ht
    have ht1 : (24:ℝ) ^ 12 ≤ t := by
      rw [ht, le_div_iff₀ (by norm_num)]
      nlinarith
    have ht0 : 1 ≤ t := le_trans (by norm_num) ht1
    have hS : ∑ d : Move H, t ^ (if isF d then 1 else 0) ≤ 6 * q := by
      rw [sum_weight_D]
      have : (Fintype.card {h : H // h ≠ 1} : ℝ) ≤ q := by
        exact_mod_cast Fintype.card_subtype_le _
      rw [ht]
      linarith
    have hS0 : 0 ≤ ∑ d : Move H, t ^ (if isF d then 1 else 0) :=
      Finset.sum_nonneg (fun _ _ => pow_nonneg (by linarith) _)
    have hbad := bad_bound H t ht0 (l + m) (j + 1)
    rw [← hBad] at hbad
    have hbad2 : (Bad.card : ℝ) * t ^ (j + 1) ≤ (6 * q) ^ (l + m) :=
      hbad.trans (pow_le_pow_left₀ hS0 hS _)
    have h24 : (24:ℝ) ^ (l + m) ≤ t ^ (j + 1) := by
      calc (24:ℝ) ^ (l + m) ≤ 24 ^ (12 * (j + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = (24 ^ 12) ^ (j + 1) := by rw [pow_mul]
        _ ≤ t ^ (j + 1) := pow_le_pow_left₀ (by norm_num) ht1 _
    have hqn : (q : ℝ) ^ (l + m) ≤ (hitS.card : ℝ) * 2 ^ (l + m) := by
      have hc : ((q ^ l * (q - 1) ^ m : ℕ) : ℝ) ≤ hitS.card := by exact_mod_cast hhit
      have hcast : ((q ^ l * (q - 1) ^ m : ℕ) : ℝ) = (q:ℝ) ^ l * ((q:ℝ) - 1) ^ m := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast] at hc
      have hq2R : (2:ℝ) ≤ q := by exact_mod_cast hq2
      calc (q:ℝ) ^ (l + m) = q ^ l * q ^ m := pow_add _ _ _
        _ ≤ (q ^ l * 2 ^ l) * (((q:ℝ) - 1) * 2) ^ m := by
          apply mul_le_mul
          · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
          · exact pow_le_pow_left₀ (by linarith) (by linarith) m
          · positivity
          · have : (0:ℝ) ≤ ((q:ℝ) - 1) * 2 := by nlinarith
            positivity
        _ = ((q:ℝ) ^ l * ((q:ℝ) - 1) ^ m) * 2 ^ (l + m) := by rw [mul_pow, pow_add]; ring
        _ ≤ hitS.card * 2 ^ (l + m) := mul_le_mul_of_nonneg_right hc (by positivity)
    have hkey : (Bad.card : ℝ) * 2 ^ (l + m) ≤ hitS.card := by
      have h12 : (0:ℝ) < 12 ^ (l + m) := by positivity
      refine le_of_mul_le_mul_right ?_ h12
      calc (Bad.card : ℝ) * 2 ^ (l + m) * 12 ^ (l + m) = Bad.card * 24 ^ (l + m) := by
            rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ Bad.card * t ^ (j + 1) := mul_le_mul_of_nonneg_left h24 (Nat.cast_nonneg _)
        _ ≤ (6 * q) ^ (l + m) := hbad2
        _ = 6 ^ (l + m) * (q:ℝ) ^ (l + m) := mul_pow _ _ _
        _ ≤ 6 ^ (l + m) * (hitS.card * 2 ^ (l + m)) :=
            mul_le_mul_of_nonneg_left hqn (by positivity)
        _ = hitS.card * 12 ^ (l + m) := by
            rw [show (12:ℝ) = 6 * 2 by norm_num, mul_pow]; ring
    have hpos : (0:ℝ) < hitS.card := by exact_mod_cast hhitpos
    rw [le_div_iff₀ hpos]
    have hsplitR : ((hitS.filter (fun w => finish w ∈ A)).card : ℝ) +
        (hitS.filter (fun w => ¬ finish w ∈ A)).card = hitS.card := by exact_mod_cast hsplit
    have hB1R : ((hitS.filter (fun w => ¬ finish w ∈ A)).card : ℝ) ≤ Bad.card := by
      exact_mod_cast hB1
    have hhalf : (1/2:ℝ) ^ (l + m) * 2 ^ (l + m) = 1 := by
      rw [← mul_pow]; norm_num
    have hpow : 0 ≤ (1/2:ℝ) ^ (l + m) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hkey hpow]
  · -- the uniform side
    have hshR : (0:ℝ) < (shell H l).card := by exact_mod_cast hshpos
    rw [div_le_iff₀ hshR]
    have hAc := A_card H l j
    have h3 : 3 * j ≤ l := by omega
    have hnat := nat_fact l j h3
    have hnatR : ((l:ℝ) + 1) * 2048 ^ j ≤ 64 ^ l := by exact_mod_cast hnat
    have hshl : ((1024 ^ l : ℕ) : ℝ) ≤ (shell H l).card := by exact_mod_cast hsh
    push_cast at hshl
    have hqpos : (0:ℝ) ≤ q := Nat.cast_nonneg _
    calc ((((shell H l).filter (fun x => cntG x.1 ≤ j)).card : ℕ) : ℝ)
        ≤ q * ((l + 1) * (5 ^ l * 2048 ^ j)) := hAc
      _ = q * (5 ^ l * ((l + 1) * 2048 ^ j)) := by ring
      _ ≤ q * (5 ^ l * 64 ^ l) := by gcongr
      _ ≤ q * ((1/2) ^ l * 1024 ^ l) := by
          refine mul_le_mul_of_nonneg_left ?_ hqpos
          rw [← mul_pow, ← mul_pow]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) l
      _ ≤ q * ((1/2) ^ l * (shell H l).card) := by gcongr
      _ = q * (1/2) ^ l * (shell H l).card := by ring

end gen

section bridge

lemma endpt_eq {H : Type} [Group H] {n : ℕ} (p : Fin n → Move H) :
    endpt p = finish (List.ofFn p) := by
  rw [finish, List.map_ofFn]; rfl

lemma wordLen_eq {H : Type} [Group H] (x : Grp H) : wordLen x = radius x := by
  unfold wordLen radius
  congr 1
  ext k
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨List.ofFn p, by rw [← endpt_eq]; exact hp, by simp⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.get, by rw [endpt_eq, List.ofFn_get]; exact hw⟩

variable (H : Type) [Group H] [Fintype H] [DecidableEq H]

lemma paths_eq_image (n : ℕ) :
    paths H n = (Finset.univ : Finset (Fin n → Move H)).image List.ofFn := by
  ext w
  rw [mem_paths, Finset.mem_image]
  constructor
  · rintro rfl
    exact ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩
  · rintro ⟨p, _, rfl⟩
    simp

lemma sum_paths_eq {R : Type} [AddCommMonoid R] (n : ℕ) (f : List (Move H) → R) :
    ∑ p : Fin n → Move H, f (List.ofFn p) = ∑ w ∈ paths H n, f w := by
  rw [paths_eq_image, Finset.sum_image (fun p _ q _ h => List.ofFn_injective h)]

lemma card_filter_eq (n : ℕ) (P : List (Move H) → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (Fin n → Move H)).filter (fun p => P (List.ofFn p))).card =
      ((paths H n).filter P).card := by
  rw [paths_eq_image, Finset.filter_image,
    Finset.card_image_of_injective _ List.ofFn_injective]

lemma sphere_eq (l : ℕ) : sphere H l = shell H l := by
  unfold sphere shell
  rw [paths_eq_image, Finset.image_image]
  have e : (fun p : Fin l → Move H => endpt p) = finish ∘ List.ofFn := funext endpt_eq
  rw [e]
  ext x
  simp only [Finset.mem_filter, wordLen_eq]

lemma meanLen_eq (n : ℕ) : meanLen H n = mean H n := by
  unfold meanLen mean
  rw [card_paths]
  push_cast
  congr 1
  rw [← sum_paths_eq]
  simp only [endpt_eq, wordLen_eq]

lemma walksOn_card (n l : ℕ) : (walksOn H n l).card = (hit H n l).card := by
  unfold walksOn hit
  simp only [endpt_eq, wordLen_eq]
  exact card_filter_eq H n (fun w => radius (finish w) = l)

lemma walksOn_A_card (n l : ℕ) (A : Finset (Grp H)) :
    ((walksOn H n l).filter fun p => endpt p ∈ A).card =
      ((hit H n l).filter fun w => finish w ∈ A).card := by
  unfold walksOn hit
  rw [Finset.filter_filter, Finset.filter_filter]
  simp only [endpt_eq, wordLen_eq]
  exact card_filter_eq H n (fun w => radius (finish w) = l ∧ finish w ∈ A)

lemma closure_top : Subgroup.closure (Set.range (mv (H := H))) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨w, rfl⟩ := generate x
  unfold finish
  apply Subgroup.list_prod_mem
  intro y hy
  obtain ⟨d, _, rfl⟩ := List.mem_map.1 hy
  exact Subgroup.subset_closure ⟨d, rfl⟩

end bridge

end OMA.P474143

theorem OMA.solution : type_of% @OMA.S_mo_474143.main := by
  intro H _ _ _ hq
  refine ⟨OMA.P474143.step_injective, fun d => ⟨OMA.P474143.step_ne_one d, ?_⟩,
    OMA.P474143.closure_top H,
    fun n => by rw [OMA.P474143.meanLen_eq]; exact OMA.P474143.mean_bounds H n, ?_⟩
  · obtain ⟨e, he⟩ := OMA.P474143.step_inv d
    exact ⟨e, he⟩
  · intro n l hl hln hnl
    obtain ⟨h1, h2, A, hA, h3, h4⟩ := OMA.P474143.last H hq n l hl hnl hln
    refine ⟨by rw [OMA.P474143.walksOn_card]; exact h1,
      by rw [OMA.P474143.sphere_eq]; exact Finset.card_pos.1 h2, A,
      by rw [OMA.P474143.sphere_eq]; exact hA, ?_, by rw [OMA.P474143.sphere_eq]; exact h4⟩
    unfold OMA.S_mo_474143.condProb
    rw [OMA.P474143.walksOn_A_card, OMA.P474143.walksOn_card]
    exact h3
