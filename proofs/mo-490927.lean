import OMAStatements.S_mo_490927

namespace Mathoverflow490927

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open OMA.S_mo_490927

/-! ### Part 1: Finite-set parity and Ky Fan alternating labels -/

section Parity

/-- If a finite set admits a fixed-point-free involution, its cardinality is even. -/
private lemma even_card_of_fpf_involution {α : Type*} (S : Finset α)
    (τ : α → α) (hmem : ∀ x ∈ S, τ x ∈ S) (hinv : ∀ x ∈ S, τ (τ x) = x)
    (hne : ∀ x ∈ S, τ x ≠ x) : Even S.card := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    subst hn
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hτx : τ x ∈ S := hmem x hx
      have hne' : τ x ≠ x := hne x hx
      let S' : Finset α := (S.erase x).erase (τ x)
      have hx_er : τ x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne', hτx⟩
      have hcard : S.card = S'.card + 2 := by
        have h1 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        have h2 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hx_er
        omega
      have hmem' : ∀ y ∈ S', τ y ∈ S' := by
        intro y hy
        have hy1 : y ≠ τ x := (Finset.mem_erase.mp hy).1
        have hy2 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        have hyS : y ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hyS⟩⟩
        · intro h
          exact hy2 (by rw [← hinv y hyS, h, hinv x hx])
        · intro h
          exact hy1 (by rw [← hinv y hyS, h])
      have hsub : ∀ y ∈ S', y ∈ S := fun y hy =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
      have hev : Even S'.card := ih S'.card (by omega) S'
        hmem' (fun y hy => hinv y (hsub y hy)) (fun y hy => hne y (hsub y hy)) rfl
      rw [hcard]
      exact hev.add even_two

/-- Modulo-2 sum of filtered cardinalities over a product `A ×ˢ B`. -/
private lemma odd_card_filter_product_iff {α β : Type*} (A : Finset α)
    (B : Finset β) (P : α → β → Prop) :
    open scoped Classical in
    Odd ((A ×ˢ B).filter (fun p => P p.1 p.2)).card ↔
      Odd (A.filter (fun a => Odd (B.filter (P a)).card)).card := by
  classical
  have hsum : ((A ×ˢ B).filter (fun p => P p.1 p.2)).card =
      ∑ a ∈ A, (B.filter (P a)).card := by
    simp only [Finset.card_filter, Finset.sum_product]
  rw [hsum]
  clear hsum
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    by_cases ho : Odd (B.filter (P a)).card
    · rw [if_pos ho, Finset.card_insert_of_notMem (by simp [ha]),
        Nat.odd_add, Nat.odd_add, ← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even]
      have h1 : Odd 1 := odd_one
      tauto
    · rw [if_neg ho, Nat.odd_add, ← Nat.not_odd_iff_even]
      tauto

/-- A tuple of integer labels is Ky Fan `+`-alternating if after sorting by strictly increasing
absolute value, the signs strictly alternate starting with `+`. -/
private def IsFanPosAlt {m : ℕ} (a : Fin m → ℤ) : Prop :=
  ∃ σ : Equiv.Perm (Fin m),
    (∀ i j : Fin m, i < j → (a (σ i)).natAbs < (a (σ j)).natAbs) ∧
    (∀ i : Fin m, Even i.val ↔ 0 < a (σ i))

/-- A tuple of integer labels is Ky Fan `-`-alternating if `-a` is `+`-alternating. -/
private def IsFanNegAlt {m : ℕ} (a : Fin m → ℤ) : Prop :=
  IsFanPosAlt (fun i => -a i)

private lemma isFanPosAlt_comp_perm {m : ℕ} (a : Fin m → ℤ) (τ : Equiv.Perm (Fin m)) :
    IsFanPosAlt (a ∘ τ) ↔ IsFanPosAlt a := by
  constructor
  · rintro ⟨σ, hlt, hsgn⟩
    exact ⟨σ.trans τ, hlt, hsgn⟩
  · rintro ⟨σ, hlt, hsgn⟩
    exact ⟨σ.trans τ.symm, fun i j hij => by simpa using hlt i j hij,
      fun i => by simpa using hsgn i⟩

private lemma isFanNegAlt_comp_perm {m : ℕ} (a : Fin m → ℤ) (τ : Equiv.Perm (Fin m)) :
    IsFanNegAlt (a ∘ τ) ↔ IsFanNegAlt a :=
  isFanPosAlt_comp_perm (fun i => -a i) τ

private lemma not_isFanPosAlt_and_negAlt {m : ℕ} (hm : 0 < m) (a : Fin m → ℤ) :
    ¬ (IsFanPosAlt a ∧ IsFanNegAlt a) := by
  rintro ⟨⟨σ₁, hlt₁, hsgn₁⟩, ⟨σ₂, hlt₂, hsgn₂⟩⟩
  have hlt₂' : ∀ i j : Fin m, i < j → (a (σ₂ i)).natAbs < (a (σ₂ j)).natAbs := by
    intro i j hij
    simpa only [Int.natAbs_neg] using hlt₂ i j hij
  have hmono₁ : StrictMono (fun i => (a (σ₁ i)).natAbs) := fun _ _ h => hlt₁ _ _ h
  have hmono₂ : StrictMono (fun i => (a (σ₂ i)).natAbs) := fun _ _ h => hlt₂' _ _ h
  let z : Fin m := ⟨0, hm⟩
  have hmin : σ₁ z = σ₂ z := by
    have h1 : (a (σ₁ z)).natAbs ≤ (a (σ₂ z)).natAbs := by
      have hk : z ≤ σ₁.symm (σ₂ z) := Fin.mk_le_mk.mpr (Nat.zero_le _)
      simpa using hmono₁.monotone hk
    have h2 : (a (σ₂ z)).natAbs ≤ (a (σ₁ z)).natAbs := by
      have hk : z ≤ σ₂.symm (σ₁ z) := Fin.mk_le_mk.mpr (Nat.zero_le _)
      simpa using hmono₂.monotone hk
    have heq : (a (σ₁ z)).natAbs = (a (σ₁ (σ₁.symm (σ₂ z)))).natAbs := by
      simp [le_antisymm h1 h2]
    exact (congrArg σ₁ (hmono₁.injective heq)).trans (σ₁.apply_symm_apply _)
  have hp : 0 < a (σ₁ z) := (hsgn₁ z).mp (by simp [z])
  have hn : 0 < -a (σ₂ z) := (hsgn₂ z).mp (by simp [z])
  rw [← hmin] at hn
  omega

/-- If `b` is strictly increasing in `natAbs`, `IsFanPosAlt b` holds iff signs alternate. -/
private lemma isFanPosAlt_of_strictMono {m : ℕ} {b : Fin m → ℤ}
    (hmono : StrictMono (fun i => (b i).natAbs)) :
    IsFanPosAlt b ↔ ∀ i : Fin m, Even i.val ↔ 0 < b i := by
  constructor
  · rintro ⟨σ, hlt, hsgn⟩
    have hσ : σ = Equiv.refl (Fin m) := by
      have hsm : StrictMono σ := fun i j hij => by
        by_contra h
        have hle : σ j ≤ σ i := le_of_not_gt h
        exact absurd (hlt i j hij) (not_lt_of_ge (hmono.monotone hle))
      exact Equiv.ext fun i => congrFun ((StrictMono.range_inj hsm strictMono_id).mp
        (by rw [Set.range_id, Equiv.range_eq_univ])) i
    subst hσ
    exact hsgn
  · intro hsgn
    exact ⟨Equiv.refl _, fun i j hij => hmono hij, hsgn⟩

/-- Deleting `k.castSucc` or `k.succ` when `P k.castSucc = P k.succ` gives the same tuple. -/
private lemma comp_succAbove_eq_of_adj {n : ℕ} {α : Type*} (f : Fin (n + 2) → α)
    (k : Fin (n + 1)) (h : f k.castSucc = f k.succ) :
    f ∘ k.castSucc.succAbove = f ∘ k.succ.succAbove := by
  ext r
  by_cases hr : r.val < k.val
  · have h1 : r.castSucc < k.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hr
    have h2 : r.castSucc < k.succ := lt_trans h1 k.castSucc_lt_succ
    simp [Fin.succAbove, h1, h2]
  · by_cases heq : r.val = k.val
    · have hkr : r = k := Fin.ext heq
      subst hkr
      have h2 : r.castSucc < r.succ := r.castSucc_lt_succ
      simp [Fin.succAbove, h2, h]
    · have hgt : k.val < r.val := by omega
      have h1 : ¬ (r.castSucc < k.castSucc) := by
        simp only [Fin.lt_def, Fin.val_castSucc]; omega
      have h2 : ¬ (r.castSucc < k.succ) := by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
      simp [Fin.succAbove, h1, h2]

/-- If `t` is neither `k.castSucc` nor `k.succ`, both `k.castSucc` and `k.succ` appear as
adjacent values `t.succAbove r.castSucc` and `t.succAbove r.succ`. -/
private lemma exists_adj_succAbove {n : ℕ} (k : Fin (n + 1)) (t : Fin (n + 2))
    (h1 : t ≠ k.castSucc) (h2 : t ≠ k.succ) :
    ∃ r : Fin n, t.succAbove r.castSucc = k.castSucc ∧ t.succAbove r.succ = k.succ := by
  by_cases hlt : t.val < k.val
  · have hkpos : 0 < k.val := by omega
    refine ⟨⟨k.val - 1, by omega⟩, ?_, ?_⟩
    · have hnc : ¬ ((⟨k.val - 1, by omega⟩ : Fin n).castSucc.castSucc < t) := by
        simp only [Fin.lt_def, Fin.val_castSucc]; omega
      simp only [Fin.succAbove, hnc, ↓reduceIte]
      ext; simp; omega
    · have hnc : ¬ ((⟨k.val - 1, by omega⟩ : Fin n).succ.castSucc < t) := by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
      simp only [Fin.succAbove, hnc, ↓reduceIte]
      ext; simp; omega
  · have hgt : k.val + 1 < t.val := by
      have hv1 : t.val ≠ k.val := fun h => h1 (Fin.ext h)
      have hv2 : t.val ≠ k.val + 1 := fun h => h2 (Fin.ext h)
      omega
    refine ⟨⟨k.val, by omega⟩, ?_, ?_⟩
    · have hc : (⟨k.val, by omega⟩ : Fin n).castSucc.castSucc < t := by
        simp only [Fin.lt_def, Fin.val_castSucc]; omega
      simp only [Fin.succAbove, hc, ↓reduceIte]
      rfl
    · have hc : (⟨k.val, by omega⟩ : Fin n).succ.castSucc < t := by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
      simp only [Fin.succAbove, hc, ↓reduceIte]
      ext; simp

/-- A filter contained in `{u, v}` with `u ≠ v` and `P u ↔ P v` has even cardinality. -/
private lemma not_odd_card_filter_pair {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (u v : α) (huv : u ≠ v) (hiff : P u ↔ P v)
    (honly : ∀ t, P t → t = u ∨ t = v) :
    ¬ Odd (Finset.univ.filter P).card := by
  classical
  by_cases hpu : P u
  · have heq : Finset.univ.filter P = {u, v} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨honly t, by rintro (rfl | rfl); exacts [hpu, hiff.mp hpu]⟩
    rw [heq, Finset.card_pair huv]
    exact Nat.not_odd_iff_even.mpr even_two
  · have heq : Finset.univ.filter P = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hpt
      rcases honly t hpt with rfl | rfl
      · exact hpu hpt
      · exact hpu (hiff.mpr hpt)
    rw [heq, Finset.card_empty]
    simp

/-- Permuting the index of a simplex preserves the number of `+`-alternating facets. -/
private lemma card_filter_fanPosAlt_perm {n : ℕ} (a : Fin (n + 2) → ℤ)
    (σ : Equiv.Perm (Fin (n + 2))) [DecidablePred (fun t : Fin (n + 2) =>
      IsFanPosAlt (a ∘ t.succAbove))]
    [DecidablePred (fun t : Fin (n + 2) => IsFanPosAlt ((a ∘ σ) ∘ t.succAbove))] :
    (Finset.univ.filter (fun t : Fin (n + 2) => IsFanPosAlt (a ∘ t.succAbove))).card =
      (Finset.univ.filter (fun t : Fin (n + 2) =>
        IsFanPosAlt ((a ∘ σ) ∘ t.succAbove))).card := by
  refine Finset.card_bij (fun t _ => σ.symm t) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    -- Permute `Fin (n + 1)` so `σ ∘ (σ.symm t).succAbove = t.succAbove ∘ τ`.
    have himg : ∀ r : Fin (n + 1), σ ((σ.symm t).succAbove r) ≠ t := by
      intro r h
      exact Fin.succAbove_ne (σ.symm t) r (σ.injective (by simpa using h))
    let f : Fin (n + 1) → Fin (n + 1) := fun r =>
      (Fin.exists_succAbove_eq (himg r)).choose
    have hf : ∀ r, t.succAbove (f r) = σ ((σ.symm t).succAbove r) := fun r =>
      (Fin.exists_succAbove_eq (himg r)).choose_spec
    have hinj : Function.Injective f := fun r₁ r₂ h =>
      Fin.succAbove_right_injective (σ.injective (by rw [← hf r₁, ← hf r₂, h]))
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective f
      ((Finite.injective_iff_bijective).mp hinj)
    have hcomp : (a ∘ σ) ∘ (σ.symm t).succAbove = (a ∘ t.succAbove) ∘ τ := by
      ext r; simp [Function.comp, τ, hf r]
    rw [hcomp, isFanPosAlt_comp_perm]
    exact ht
  · intro t₁ _ t₂ _ h
    exact σ.symm.injective h
  · intro t ht
    refine ⟨σ t, ?_, σ.symm_apply_apply t⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    have himg : ∀ r : Fin (n + 1), σ.symm ((σ t).succAbove r) ≠ t := by
      intro r h
      exact Fin.succAbove_ne (σ t) r (σ.symm.injective (by simpa using h))
    let f : Fin (n + 1) → Fin (n + 1) := fun r =>
      (Fin.exists_succAbove_eq (himg r)).choose
    have hf : ∀ r, t.succAbove (f r) = σ.symm ((σ t).succAbove r) := fun r =>
      (Fin.exists_succAbove_eq (himg r)).choose_spec
    have hinj : Function.Injective f := fun r₁ r₂ h =>
      Fin.succAbove_right_injective (σ.symm.injective (by rw [← hf r₁, ← hf r₂, h]))
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective f
      ((Finite.injective_iff_bijective).mp hinj)
    have hcomp : a ∘ (σ t).succAbove = ((a ∘ σ) ∘ t.succAbove) ∘ τ := by
      ext r; simp [Function.comp, τ, hf r]
    rw [hcomp, isFanPosAlt_comp_perm]
    exact ht

/-- Single-simplex Ky Fan parity lemma: for a complementary-free nonzero `(n + 2)`-tuple `a`,
the number of `+`-alternating `(n + 1)`-subtuples is odd iff `a` is `+`- or `-`-alternating. -/
private lemma odd_card_fanPosAlt_facets_iff {n : ℕ} (a : Fin (n + 2) → ℤ)
    (hnz : ∀ i, a i ≠ 0) (hcomp : ∀ i j, a i ≠ -a j)
    [DecidablePred (fun t : Fin (n + 2) => IsFanPosAlt (a ∘ t.succAbove))] :
    Odd (Finset.univ.filter (fun t : Fin (n + 2) => IsFanPosAlt (a ∘ t.succAbove))).card ↔
      (IsFanPosAlt a ∨ IsFanNegAlt a) := by
  classical
  let σ : Equiv.Perm (Fin (n + 2)) := Tuple.sort (fun i => (a i).natAbs)
  let b : Fin (n + 2) → ℤ := a ∘ σ
  have hmono : Monotone (fun i => (b i).natAbs) := Tuple.monotone_sort (fun i => (a i).natAbs)
  have hcard := card_filter_fanPosAlt_perm a σ
  convert_to Odd (Finset.univ.filter (fun t : Fin (n + 2) =>
      IsFanPosAlt (b ∘ t.succAbove))).card ↔ (IsFanPosAlt b ∨ IsFanNegAlt b) using 1
  · simp only [b]
    rw [← hcard]
  · rw [isFanPosAlt_comp_perm, isFanNegAlt_comp_perm]
  by_cases hdup : ∃ k : Fin (n + 1), (b k.castSucc).natAbs = (b k.succ).natAbs
  · obtain ⟨k, hk⟩ := hdup
    have hbk : b k.castSucc = b k.succ := by
      rcases Int.natAbs_eq_natAbs_iff.mp hk with h | h
      · exact h
      · exact absurd h (hcomp (σ k.castSucc) (σ k.succ))
    have hno_pos : ¬ IsFanPosAlt b := by
      rintro ⟨τ, hlt, _⟩
      have hsm : StrictMono (fun i => (b (τ i)).natAbs) := fun _ _ h => hlt _ _ h
      have hinj : Function.Injective (fun i => (b i).natAbs) := fun i j h => by
        exact τ.apply_symm_apply i ▸ τ.apply_symm_apply j ▸
          congrArg τ (hsm.injective (by simpa using h))
      exact Fin.ne_of_lt k.castSucc_lt_succ (hinj hk)
    have hno_neg : ¬ IsFanNegAlt b := by
      rintro ⟨τ, hlt, _⟩
      have hsm : StrictMono (fun i => (b (τ i)).natAbs) := fun _ _ h => by
        simpa only [Int.natAbs_neg] using hlt _ _ h
      have hinj : Function.Injective (fun i => (b i).natAbs) := fun i j h =>
        τ.apply_symm_apply i ▸ τ.apply_symm_apply j ▸
          congrArg τ (hsm.injective (by simpa using h))
      exact Fin.ne_of_lt k.castSucc_lt_succ (hinj hk)
    refine iff_of_false ?_ (by tauto)
    refine not_odd_card_filter_pair _ k.castSucc k.succ (Fin.ne_of_lt k.castSucc_lt_succ) ?_ ?_
    · rw [comp_succAbove_eq_of_adj b k hbk]
    · intro t ht
      by_contra hne
      push Not at hne
      obtain ⟨r, hr1, hr2⟩ := exists_adj_succAbove k t hne.1 hne.2
      rcases ht with ⟨τ, hlt, _⟩
      have hsm : StrictMono (fun i => ((b ∘ t.succAbove) (τ i)).natAbs) := fun _ _ h => hlt _ _ h
      have hinj : Function.Injective (fun i => ((b ∘ t.succAbove) i).natAbs) := fun i j h =>
        τ.apply_symm_apply i ▸ τ.apply_symm_apply j ▸
          congrArg τ (hsm.injective (by simpa using h))
      have heq : ((b ∘ t.succAbove) r.castSucc).natAbs = ((b ∘ t.succAbove) r.succ).natAbs := by
        simp [Function.comp, hr1, hr2, hk]
      exact Fin.ne_of_lt r.castSucc_lt_succ (hinj heq)
  · push Not at hdup
    have hsm : StrictMono (fun i => (b i).natAbs) := Fin.strictMono_iff_lt_succ.mpr fun k =>
      lt_of_le_of_ne (hmono (le_of_lt k.castSucc_lt_succ)) (hdup k)
    have hsm_neg : StrictMono (fun i => (-b i).natAbs) := by
      simpa only [Int.natAbs_neg] using hsm
    have hsub : ∀ t : Fin (n + 2), IsFanPosAlt (b ∘ t.succAbove) ↔
        ∀ r : Fin (n + 1), Even r.val ↔ 0 < b (t.succAbove r) := fun t =>
      isFanPosAlt_of_strictMono (hsm.comp (Fin.strictMono_succAbove t))
    have hbnz : ∀ i, b i ≠ 0 := fun i => hnz (σ i)
    by_cases hsamesgn : ∃ k : Fin (n + 1), (0 < b k.castSucc ↔ 0 < b k.succ)
    · obtain ⟨k, hk⟩ := hsamesgn
      have hno_pos : ¬ IsFanPosAlt b := by
        rw [isFanPosAlt_of_strictMono hsm]
        intro hsgn
        have h1 := (hsgn k.castSucc).trans (hk.trans (hsgn k.succ).symm)
        simp only [Fin.val_castSucc, Fin.val_succ, Nat.even_add_one] at h1
        tauto
      have hno_neg : ¬ IsFanNegAlt b := by
        dsimp only [IsFanNegAlt]
        rw [isFanPosAlt_of_strictMono hsm_neg]
        intro hsgn
        have hk' : 0 < -b k.castSucc ↔ 0 < -b k.succ := by
          have h1 := hbnz k.castSucc
          have h2 := hbnz k.succ
          omega
        have h1 := (hsgn k.castSucc).trans (hk'.trans (hsgn k.succ).symm)
        simp only [Fin.val_castSucc, Fin.val_succ, Nat.even_add_one] at h1
        tauto
      refine iff_of_false ?_ (by tauto)
      refine not_odd_card_filter_pair _ k.castSucc k.succ (Fin.ne_of_lt k.castSucc_lt_succ) ?_ ?_
      · rw [hsub, hsub]
        let sgn : Fin (n + 2) → Prop := fun i => 0 < b i
        have hadj := comp_succAbove_eq_of_adj sgn k (propext hk)
        exact forall_congr' fun r => iff_congr Iff.rfl (by simpa [sgn] using congrFun hadj r)
      · intro t ht
        rw [hsub] at ht
        by_contra hne
        push Not at hne
        obtain ⟨r, hr1, hr2⟩ := exists_adj_succAbove k t hne.1 hne.2
        have h1 := ht r.castSucc
        have h2 := ht r.succ
        rw [hr1] at h1
        rw [hr2] at h2
        have h3 := h1.trans (hk.trans h2.symm)
        simp only [Fin.val_castSucc, Fin.val_succ, Nat.even_add_one] at h3
        tauto
    · push Not at hsamesgn
      have halt : ∀ i : Fin (n + 2), 0 < b i ↔ (Even i.val ↔ 0 < b 0) := by
        intro ⟨m, hm⟩
        induction m with
        | zero => simp
        | succ m ih =>
          let km : Fin (n + 1) := ⟨m, by omega⟩
          have hstep : ¬ (0 < b km.castSucc ↔ 0 < b km.succ) := by
            rcases hsamesgn km with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> intro hiff
            · have := hiff.mp h1; omega
            · have := hiff.mpr h2; omega
          have hih : 0 < b km.castSucc ↔ (Even m ↔ 0 < b 0) := ih (by omega)
          have hsucc : b ⟨m + 1, hm⟩ = b km.succ := rfl
          rw [hsucc, Nat.even_add_one]
          tauto
      by_cases hb0 : 0 < b 0
      · have hpos : IsFanPosAlt b := (isFanPosAlt_of_strictMono hsm).mpr fun i => by
          have hi := halt i; tauto
        refine iff_of_true ?_ (Or.inl hpos)
        have heq : Finset.univ.filter (fun t : Fin (n + 2) => IsFanPosAlt (b ∘ t.succAbove)) =
            {Fin.last (n + 1)} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hsub]
          constructor
          · intro ht
            by_contra hne
            have hlt : t.val < n + 1 := by
              have := t.isLt
              have : t.val ≠ n + 1 := fun h => hne (Fin.ext h)
              omega
            let r : Fin (n + 1) := ⟨t.val, hlt⟩
            have hnc : ¬ (r.castSucc < t) := by simp [r]
            have htr := ht r
            simp only [Fin.succAbove, hnc, ↓reduceIte] at htr
            have hal := halt r.succ
            simp only [r, Fin.val_succ, Nat.even_add_one] at htr hal
            tauto
          · rintro rfl r
            rw [Fin.succAbove_last]
            have hal := halt r.castSucc
            simp only [Fin.val_castSucc] at hal
            tauto
        rw [heq, Finset.card_singleton]
        exact odd_one
      · have hneg : IsFanNegAlt b := by
          dsimp only [IsFanNegAlt]
          rw [isFanPosAlt_of_strictMono hsm_neg]
          intro i
          have hal := halt i
          have hbi : 0 < -b i ↔ ¬ (0 < b i) := by have := hbnz i; omega
          rw [hbi]
          tauto
        refine iff_of_true ?_ (Or.inr hneg)
        have heq : Finset.univ.filter (fun t : Fin (n + 2) => IsFanPosAlt (b ∘ t.succAbove)) =
            {0} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hsub]
          constructor
          · intro ht
            by_contra hne
            have hpos_t : (0 : Fin (n + 1)).castSucc < t :=
              Fin.pos_of_ne_zero hne
            have ht0 := (ht 0).mp Even.zero
            simp only [Fin.succAbove, hpos_t, ↓reduceIte] at ht0
            exact hb0 ht0
          · rintro rfl r
            rw [Fin.succAbove_zero]
            have hal := halt r.succ
            simp only [Fin.val_succ, Nat.even_add_one] at hal
            tauto
        rw [heq, Finset.card_singleton]
        exact odd_one

end Parity

/-! ### Part 2: Self-contained combinatorial Cubical Ky Fan / Tucker theorem -/

section CubicalKyFan

/-- The three-element signed chain `{-1 < 0 < +1}`. -/
private inductive Sign3 : Type
  | neg : Sign3
  | zero : Sign3
  | pos : Sign3
  deriving DecidableEq

private def Sign3.toInt : Sign3 → ℤ
  | .neg => -1
  | .zero => 0
  | .pos => 1

private lemma Sign3.toInt_injective : Function.Injective Sign3.toInt := by
  intro a b h
  cases a <;> cases b <;> simp [Sign3.toInt] at h <;> rfl

private instance : LinearOrder Sign3 :=
  LinearOrder.lift' Sign3.toInt Sign3.toInt_injective

private def Sign3.negOp : Sign3 → Sign3
  | .neg => .pos
  | .zero => .zero
  | .pos => .neg

private def ofStep (b inPref : Bool) : Sign3 :=
  match b, inPref with
  | false, false => .neg
  | false, true => .zero
  | true, false => .zero
  | true, true => .pos

private lemma ofStep_mono (b : Bool) {p q : Bool} (h : p → q) :
    ofStep b p ≤ ofStep b q := by
  change (ofStep b p).toInt ≤ (ofStep b q).toInt
  cases b <;> cases p <;> cases q
  all_goals first
    | exact le_refl _
    | exact absurd (h rfl) Bool.false_ne_true
    | (dsimp only [ofStep, Sign3.toInt]; omega)

private lemma negOp_ofStep (b p : Bool) :
    (ofStep b p).negOp = ofStep (!b) (!p) := by
  cases b <;> cases p <;> rfl

/-- The `k`-th vertex of the Kuhn `d`-simplex in orthant `ε` with step order `π`. -/
private def kuhnVert {d : ℕ} (ε : Fin d → Bool) (π : Equiv.Perm (Fin d))
    (k : Fin (d + 1)) (i : Fin d) : Sign3 :=
  ofStep (ε i) (decide ((π.symm i).val < k.val))

private lemma kuhnVert_mono {d : ℕ} (ε : Fin d → Bool) (π : Equiv.Perm (Fin d))
    {k₁ k₂ : Fin (d + 1)} (hk : k₁ ≤ k₂) :
    kuhnVert ε π k₁ ≤ kuhnVert ε π k₂ := fun i =>
  ofStep_mono (ε i) (by simp only [decide_eq_true_eq]; have : k₁.val ≤ k₂.val := hk; omega)

/-- Order-reversing involution on `Fin d` as a permutation. -/
private def finRevPerm (d : ℕ) : Equiv.Perm (Fin d) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

/-- Parameter space of Kuhn boundary `(d - 1)`-simplices of `[-1, 1]^d`. -/
private abbrev BdrySimp (d : ℕ) := Bool × (Fin d → Bool) × Equiv.Perm (Fin d)

private def isBdry {n : ℕ} (s : BdrySimp (n + 1)) : Bool :=
  if s.1 then s.2.1 (s.2.2 0) else !s.2.1 (s.2.2 (Fin.last n))

private def isHplus {n : ℕ} (s : BdrySimp (n + 1)) : Bool :=
  isBdry s && s.2.1 (Fin.last n)

private def simpVert {n : ℕ} (s : BdrySimp (n + 1)) (t : Fin (n + 1)) :
    Fin (n + 1) → Sign3 :=
  kuhnVert s.2.1 s.2.2 (if s.1 then t.succ else t.castSucc)

private lemma simpVert_mono {n : ℕ} (s : BdrySimp (n + 1)) {t₁ t₂ : Fin (n + 1)}
    (ht : t₁ ≤ t₂) : simpVert s t₁ ≤ simpVert s t₂ := by
  dsimp only [simpVert]
  split_ifs
  · exact kuhnVert_mono _ _ (Fin.succ_le_succ_iff.mpr ht)
  · exact kuhnVert_mono _ _ (Fin.castSucc_le_castSucc_iff.mpr ht)

private lemma simpVert_common_nonzero {n : ℕ} {s : BdrySimp (n + 1)} (hs : isBdry s = true)
    (t₁ t₂ : Fin (n + 1)) :
    ∃ i : Fin (n + 1), simpVert s t₁ i = simpVert s t₂ i ∧ simpVert s t₁ i ≠ .zero := by
  rcases s with ⟨_ | _, ε, π⟩
  · simp only [isBdry, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hs
    have h1 : ¬ (n < t₁.val) := by have := t₁.isLt; omega
    have h2 : ¬ (n < t₂.val) := by have := t₂.isLt; omega
    refine ⟨π (Fin.last n), ?_, ?_⟩
    · simp [simpVert, kuhnVert, hs, Fin.val_last, h1, h2]
    · simp [simpVert, kuhnVert, hs, Fin.val_last, h1, ofStep]
  · simp only [isBdry, ↓reduceIte] at hs
    refine ⟨π 0, ?_, ?_⟩ <;> simp [simpVert, kuhnVert, hs, ofStep]

/-- Antipodal involution on `BdrySimp (n + 1)`. -/
private def antiSimp {n : ℕ} (s : BdrySimp (n + 1)) : BdrySimp (n + 1) :=
  (!s.1, (fun i => !s.2.1 i), (finRevPerm (n + 1)).trans s.2.2)

private lemma antiSimp_invol {n : ℕ} (s : BdrySimp (n + 1)) : antiSimp (antiSimp s) = s := by
  rcases s with ⟨b, ε, π⟩
  refine Prod.ext (Bool.not_not b) (Prod.ext (funext fun i => Bool.not_not (ε i)) ?_)
  ext x
  simp [antiSimp, finRevPerm]

private lemma isBdry_antiSimp {n : ℕ} (s : BdrySimp (n + 1)) :
    isBdry (antiSimp s) = isBdry s := by
  rcases s with ⟨_ | _, ε, π⟩ <;> simp [isBdry, antiSimp, finRevPerm]

private lemma simpVert_antiSimp {n : ℕ} (s : BdrySimp (n + 1)) (t : Fin (n + 1))
    (i : Fin (n + 1)) :
    simpVert (antiSimp s) t i = (simpVert s t.rev i).negOp := by
  rcases s with ⟨_ | _, ε, π⟩ <;>
    simp only [simpVert, antiSimp, kuhnVert, negOp_ofStep, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.not_true, Equiv.symm_trans_apply]
  · congr 1
    have hrev : ((finRevPerm (n + 1)).symm (π.symm i)).val = n - (π.symm i).val := by
      change (π.symm i).rev.val = _; rw [Fin.val_rev]; omega
    have htr : t.rev.val = n - t.val := by rw [Fin.val_rev]; omega
    rw [hrev, Fin.val_succ, Fin.val_castSucc, htr, ← decide_not, decide_eq_decide]
    have := (π.symm i).isLt
    have := t.isLt
    omega
  · congr 1
    have hrev : ((finRevPerm (n + 1)).symm (π.symm i)).val = n - (π.symm i).val := by
      change (π.symm i).rev.val = _; rw [Fin.val_rev]; omega
    have htr : t.rev.val = n - t.val := by rw [Fin.val_rev]; omega
    rw [hrev, Fin.val_castSucc, Fin.val_succ, htr, ← decide_not, decide_eq_decide]
    have := (π.symm i).isLt
    have := t.isLt
    omega

/-- The `t`-th codimension-1 face of a boundary `(n + 1)`-simplex of `[-1, 1]^{n+2}`. -/
private def faceVert {n : ℕ} (s : BdrySimp (n + 2)) (t : Fin (n + 2))
    (r : Fin (n + 1)) : Fin (n + 2) → Sign3 :=
  simpVert s (t.succAbove r)

/-- Equator predicate for a facet `(s, t)` of the upper hemisphere `H⁺`. -/
private def isEquator {n : ℕ} (s : BdrySimp (n + 2)) (t : Fin (n + 2)) : Bool :=
  (t == Fin.last (n + 1)) &&
    if s.1 then s.2.2 (Fin.last (n + 1)) == Fin.last (n + 1)
    else s.2.2 (Fin.castSucc (Fin.last n)) == Fin.last (n + 1)

/-- Left cyclic shift on interval `[a, b]` in `Fin d` (`a ↦ a+1, …, b-1 ↦ b, b ↦ a`). -/
private def shiftLeft {d : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < d) : Equiv.Perm (Fin d) where
  toFun x :=
    if h1 : a ≤ x.val ∧ x.val < b then ⟨x.val + 1, by omega⟩
    else if x.val = b then ⟨a, by omega⟩
    else x
  invFun x :=
    if h1 : a < x.val ∧ x.val ≤ b then ⟨x.val - 1, by omega⟩
    else if x.val = a then ⟨b, hb⟩
    else x
  left_inv x := by
    by_cases h1 : a ≤ x.val ∧ x.val < b
    · have h2 : a < x.val + 1 ∧ x.val + 1 ≤ b := by omega
      simp [h1, h2]
    · by_cases h2 : x.val = b
      · simp [h2, Fin.ext_iff]
      · have h3 : ¬ (a < x.val ∧ x.val ≤ b) := by omega
        have h4 : x.val ≠ a := by omega
        simp [h1, h2, h3, h4]
  right_inv x := by
    by_cases h1 : a < x.val ∧ x.val ≤ b
    · have h2 : a ≤ x.val - 1 ∧ x.val - 1 < b := by omega
      simp [h1, h2, Fin.ext_iff]; omega
    · by_cases h2 : x.val = a
      · simp [h2, Fin.ext_iff]
      · have h3 : ¬ (a ≤ x.val ∧ x.val < b) := by omega
        have h4 : x.val ≠ b := by omega
        simp [h1, h2, h3, h4]

private def flipAt {d : ℕ} (ε : Fin d → Bool) (j : Fin d) : Fin d → Bool :=
  Function.update ε j (!ε j)

private lemma flipAt_invol {d : ℕ} (ε : Fin d → Bool) (j : Fin d) :
    flipAt (flipAt ε j) j = ε := by
  ext i
  by_cases h : i = j
  · subst h; simp [flipAt]
  · simp [flipAt, h]

/-- Explicit fixed-point-free involution pairing all non-equator facets of `H⁺`. -/
private def hemiTau {n : ℕ} : BdrySimp (n + 2) × Fin (n + 2) → BdrySimp (n + 2) × Fin (n + 2)
  | ((true, ε, π), t) =>
    let i1 : Fin (n + 2) := ⟨1, by omega⟩
    let lst : Fin (n + 2) := Fin.last (n + 1)
    let rotTop : Equiv.Perm (Fin (n + 2)) := shiftLeft 1 (n + 1) (by omega) (by omega)
    if t.val = 0 then
      if ε (π i1) = true then ((true, ε, (Equiv.swap 0 i1).trans π), 0)
      else ((true, flipAt ε (π i1), rotTop.trans π), lst)
    else if htl : t.val < n + 1 then
      ((true, ε, (Equiv.swap ⟨t.val, by omega⟩ ⟨t.val + 1, by omega⟩).trans π), t)
    else
      if ε (π lst) = false then ((false, ε, π), 0)
      else ((true, flipAt ε (π lst), rotTop.symm.trans π), 0)
  | ((false, ε, π), t) =>
    let pen : Fin (n + 2) := ⟨n, by omega⟩
    let lst : Fin (n + 2) := Fin.last (n + 1)
    let rotBot : Equiv.Perm (Fin (n + 2)) := shiftLeft 0 n (by omega) (by omega)
    if t.val = 0 then
      if ε (π 0) = true then ((true, ε, π), lst)
      else ((false, flipAt ε (π 0), rotBot.trans π), lst)
    else if htl : t.val < n + 1 then
      ((false, ε, (Equiv.swap ⟨t.val - 1, by omega⟩ ⟨t.val, by omega⟩).trans π), t)
    else
      if ε (π pen) = false then ((false, ε, (Equiv.swap pen lst).trans π), lst)
      else ((false, flipAt ε (π pen), rotBot.symm.trans π), 0)

private lemma shiftLeft_apply_hi {d : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < d) :
    shiftLeft a b hab hb ⟨b, hb⟩ = ⟨a, by omega⟩ := by
  simp [shiftLeft]

private lemma shiftLeft_symm_apply_lo {d : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < d) :
    (shiftLeft a b hab hb).symm ⟨a, by omega⟩ = ⟨b, hb⟩ := by
  simp [shiftLeft, Equiv.symm]

private lemma shiftLeft_apply_out {d : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < d)
    (x : Fin d) (hx : x.val < a ∨ b < x.val) :
    shiftLeft a b hab hb x = x := by
  have h1 : ¬ (a ≤ x.val ∧ x.val < b) := by omega
  have h2 : x.val ≠ b := by omega
  simp [shiftLeft, h1, h2]

private lemma shiftLeft_symm_apply_out {d : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < d)
    (x : Fin d) (hx : x.val < a ∨ b < x.val) :
    (shiftLeft a b hab hb).symm x = x := by
  have h1 : ¬ (a < x.val ∧ x.val ≤ b) := by omega
  have h2 : x.val ≠ a := by omega
  simp [shiftLeft, Equiv.symm, h1, h2]

private lemma shiftLeft_symm_apply_mid {d : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < d)
    (x : Fin d) (hx : a < x.val ∧ x.val ≤ b) :
    ((shiftLeft a b hab hb).symm x).val = x.val - 1 := by
  simp [shiftLeft, Equiv.symm, hx]

/-- `hemiTau` preserves the set of non-equator upper-hemisphere facets. -/
private lemma hemiTau_mem {n : ℕ} {p : BdrySimp (n + 2) × Fin (n + 2)}
    (hp : isHplus p.1 = true) (heq : isEquator p.1 p.2 = false) :
    isHplus (hemiTau p).1 = true ∧ isEquator (hemiTau p).1 (hemiTau p).2 = false := by
  let i1 : Fin (n + 2) := ⟨1, by omega⟩
  let pen : Fin (n + 2) := ⟨n, by omega⟩
  let lst : Fin (n + 2) := Fin.last (n + 1)
  have h01 : (0 : Fin (n + 2)) ≠ i1 := fun h => absurd (congrArg Fin.val h) (by simp [i1])
  have h0l : (0 : Fin (n + 2)) ≠ lst := fun h => absurd (congrArg Fin.val h) (by simp [lst])
  have hpl : pen ≠ lst := fun h => absurd (congrArg Fin.val h) (by simp [pen, lst])
  have hnot_eq_zero : ∀ s, isEquator s 0 = false := fun s => by
    dsimp only [isEquator]; rw [beq_eq_false_iff_ne.mpr h0l]; rfl
  rcases p with ⟨⟨_ | _, ε, π⟩, t⟩
  · let rotBot : Equiv.Perm (Fin (n + 2)) := shiftLeft 0 n (by omega) (by omega)
    simp only [isHplus, isBdry, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      Bool.not_eq_true'] at hp
    rcases hp with ⟨hπl, hεl⟩
    by_cases ht0 : t.val = 0
    · cases hε0 : ε (π 0)
      · have hτ : hemiTau ((false, ε, π), t) =
            ((false, flipAt ε (π 0), rotBot.trans π), lst) := by
          dsimp only [hemiTau]; rw [if_pos ht0, if_neg (by rw [hε0]; exact Bool.false_ne_true)]
        rw [hτ]
        have h0_ne : π 0 ≠ lst := fun h => by rw [h, hεl] at hε0; cases hε0
        have hrl : rotBot lst = lst :=
          shiftLeft_apply_out 0 n (by omega) (by omega) lst (Or.inr (by simp [lst]))
        have hrp : rotBot (Fin.castSucc (Fin.last n)) = 0 :=
          shiftLeft_apply_hi 0 n (by omega) (by omega)
        have hπ_ne : π lst ≠ π 0 := fun h => h0l (π.injective h.symm)
        refine ⟨?_, ?_⟩
        · change (!flipAt ε (π 0) (π (rotBot lst)) && flipAt ε (π 0) lst) = true
          rw [hrl]; dsimp only [flipAt]
          rw [Function.update_of_ne hπ_ne, Function.update_of_ne h0_ne.symm, hπl, hεl]; rfl
        · change ((lst == lst) && (π (rotBot (Fin.castSucc (Fin.last n))) == lst)) = false
          rw [hrp, beq_self_eq_true, Bool.true_and, beq_eq_false_iff_ne]; exact h0_ne
      · have hτ : hemiTau ((false, ε, π), t) = ((true, ε, π), lst) := by
          dsimp only [hemiTau]; rw [if_pos ht0, if_pos hε0]
        rw [hτ]
        have hne : π lst ≠ lst := fun h => by rw [h, hεl] at hπl; cases hπl
        refine ⟨by change (ε (π 0) && ε lst) = true; rw [hε0, hεl]; rfl, ?_⟩
        change ((lst == lst) && (π lst == lst)) = false
        rw [beq_self_eq_true, Bool.true_and, beq_eq_false_iff_ne]; exact hne
    · by_cases htl : t.val < n + 1
      · have hτ : hemiTau ((false, ε, π), t) =
            ((false, ε, (Equiv.swap ⟨t.val - 1, by omega⟩ ⟨t.val, by omega⟩).trans π), t) := by
          dsimp only [hemiTau]; rw [if_neg ht0, dif_pos htl]
        rw [hτ]
        have htl' : t ≠ lst := fun h => by simp [h, lst] at htl
        have hal : lst ≠ ⟨t.val - 1, by omega⟩ := fun h => by
          simp [Fin.ext_iff, lst] at h; omega
        have hbl : lst ≠ ⟨t.val, by omega⟩ := fun h => by
          simp [Fin.ext_iff, lst] at h; omega
        refine ⟨?_, by dsimp only [isEquator]; rw [beq_eq_false_iff_ne.mpr htl']; rfl⟩
        change (!ε (π (Equiv.swap _ _ lst)) && ε lst) = true
        rw [Equiv.swap_apply_of_ne_of_ne hal hbl, hπl, hεl]; rfl
      · have hteq : t = lst := Fin.ext (by have := t.isLt; simp [lst]; omega)
        have hpen_ne : π pen ≠ lst := by
          rw [hteq] at heq
          change ((lst == lst) && (π pen == lst)) = false at heq
          rwa [beq_self_eq_true, Bool.true_and, beq_eq_false_iff_ne] at heq
        cases hεp : ε (π pen)
        · have hτ : hemiTau ((false, ε, π), t) =
              ((false, ε, (Equiv.swap pen lst).trans π), lst) := by
            dsimp only [hemiTau]; rw [if_neg ht0, dif_neg htl, if_pos hεp]
          rw [hτ]
          have hl_ne : π lst ≠ lst := fun h => by rw [h, hεl] at hπl; cases hπl
          refine ⟨?_, ?_⟩
          · change (!ε (π (Equiv.swap pen lst lst)) && ε lst) = true
            rw [Equiv.swap_apply_right, hεp, hεl]; rfl
          · change ((lst == lst) && (π (Equiv.swap pen lst pen) == lst)) = false
            rw [Equiv.swap_apply_left, beq_self_eq_true, Bool.true_and, beq_eq_false_iff_ne]
            exact hl_ne
        · have hτ : hemiTau ((false, ε, π), t) =
              ((false, flipAt ε (π pen), rotBot.symm.trans π), 0) := by
            dsimp only [hemiTau]
            rw [if_neg ht0, dif_neg htl, if_neg (by rw [hεp]; exact Bool.false_ne_true.symm)]
          rw [hτ]
          have hrl : rotBot.symm lst = lst :=
            shiftLeft_symm_apply_out 0 n (by omega) (by omega) lst (Or.inr (by simp [lst]))
          have hπ_ne : π lst ≠ π pen := fun h => hpl (π.injective h.symm)
          refine ⟨?_, hnot_eq_zero _⟩
          change (!flipAt ε (π pen) (π (rotBot.symm lst)) && flipAt ε (π pen) lst) = true
          rw [hrl]; dsimp only [flipAt]
          rw [Function.update_of_ne hπ_ne, Function.update_of_ne hpen_ne.symm, hπl, hεl]; rfl
  · let rotTop : Equiv.Perm (Fin (n + 2)) := shiftLeft 1 (n + 1) (by omega) (by omega)
    simp only [isHplus, isBdry, ↓reduceIte, Bool.and_eq_true] at hp
    rcases hp with ⟨hπ0, hεl⟩
    by_cases ht0 : t.val = 0
    · cases hε1 : ε (π i1)
      · have hτ : hemiTau ((true, ε, π), t) =
            ((true, flipAt ε (π i1), rotTop.trans π), lst) := by
          dsimp only [hemiTau]; rw [if_pos ht0, if_neg (by rw [hε1]; exact Bool.false_ne_true)]
        rw [hτ]
        have h1_ne : π i1 ≠ lst := fun h => by rw [h, hεl] at hε1; cases hε1
        have hr0 : rotTop 0 = 0 :=
          shiftLeft_apply_out 1 (n + 1) (by omega) (by omega) 0 (Or.inl (by simp))
        have hrl : rotTop lst = i1 := shiftLeft_apply_hi 1 (n + 1) (by omega) (by omega)
        have hπ_ne : π 0 ≠ π i1 := fun h => h01 (π.injective h)
        refine ⟨?_, ?_⟩
        · change (flipAt ε (π i1) (π (rotTop 0)) && flipAt ε (π i1) lst) = true
          rw [hr0]; dsimp only [flipAt]
          rw [Function.update_of_ne hπ_ne, Function.update_of_ne h1_ne.symm, hπ0, hεl]; rfl
        · change ((lst == lst) && (π (rotTop lst) == lst)) = false
          rw [hrl, beq_self_eq_true, Bool.true_and, beq_eq_false_iff_ne]; exact h1_ne
      · have hτ : hemiTau ((true, ε, π), t) =
            ((true, ε, (Equiv.swap 0 i1).trans π), 0) := by
          dsimp only [hemiTau]; rw [if_pos ht0, if_pos hε1]
        rw [hτ]
        refine ⟨?_, hnot_eq_zero _⟩
        change (ε (π (Equiv.swap 0 i1 0)) && ε lst) = true
        rw [Equiv.swap_apply_left, hε1, hεl]; rfl
    · by_cases htl : t.val < n + 1
      · have hτ : hemiTau ((true, ε, π), t) =
            ((true, ε, (Equiv.swap ⟨t.val, by omega⟩ ⟨t.val + 1, by omega⟩).trans π), t) := by
          dsimp only [hemiTau]; rw [if_neg ht0, dif_pos htl]
        rw [hτ]
        have htl' : t ≠ lst := fun h => by simp [h, lst] at htl
        have h0a : (0 : Fin (n + 2)) ≠ ⟨t.val, by omega⟩ := fun h => by
          simp [Fin.ext_iff] at h; omega
        have h0b : (0 : Fin (n + 2)) ≠ ⟨t.val + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only [Fin.val_zero] at this; omega
        refine ⟨?_, by dsimp only [isEquator]; rw [beq_eq_false_iff_ne.mpr htl']; rfl⟩
        change (ε (π (Equiv.swap _ _ 0)) && ε lst) = true
        rw [Equiv.swap_apply_of_ne_of_ne h0a h0b, hπ0, hεl]; rfl
      · have hteq : t = lst := Fin.ext (by have := t.isLt; simp [lst]; omega)
        have hlst_ne : π lst ≠ lst := by
          rw [hteq] at heq
          change ((lst == lst) && (π lst == lst)) = false at heq
          rwa [beq_self_eq_true, Bool.true_and, beq_eq_false_iff_ne] at heq
        cases hεp : ε (π lst)
        · have hτ : hemiTau ((true, ε, π), t) = ((false, ε, π), 0) := by
            dsimp only [hemiTau]; rw [if_neg ht0, dif_neg htl, if_pos hεp]
          rw [hτ]
          exact ⟨by change (!ε (π lst) && ε lst) = true; rw [hεp, hεl]; rfl, hnot_eq_zero _⟩
        · have hτ : hemiTau ((true, ε, π), t) =
              ((true, flipAt ε (π lst), rotTop.symm.trans π), 0) := by
            dsimp only [hemiTau]
            rw [if_neg ht0, dif_neg htl, if_neg (by rw [hεp]; exact Bool.false_ne_true.symm)]
          rw [hτ]
          have hr0 : rotTop.symm 0 = 0 :=
            shiftLeft_symm_apply_out 1 (n + 1) (by omega) (by omega) 0 (Or.inl (by simp))
          have hπ_ne : π 0 ≠ π lst := fun h => h0l (π.injective h)
          refine ⟨?_, hnot_eq_zero _⟩
          change (flipAt ε (π lst) (π (rotTop.symm 0)) && flipAt ε (π lst) lst) = true
          rw [hr0]; dsimp only [flipAt]
          rw [Function.update_of_ne hπ_ne, Function.update_of_ne hlst_ne.symm, hπ0, hεl]; rfl

/-- `hemiTau` is self-inverse on all non-equator upper-hemisphere facets. -/
private lemma hemiTau_invol {n : ℕ} {p : BdrySimp (n + 2) × Fin (n + 2)}
    (hp : isHplus p.1 = true) :
    hemiTau (hemiTau p) = p := by
  have swap_invol : ∀ (u v : Fin (n + 2)) (π : Equiv.Perm (Fin (n + 2))),
      (Equiv.swap u v).trans ((Equiv.swap u v).trans π) = π := fun u v π => by
    ext x; simp
  let i1 : Fin (n + 2) := ⟨1, by omega⟩
  let pen : Fin (n + 2) := ⟨n, by omega⟩
  let lst : Fin (n + 2) := Fin.last (n + 1)
  have hlst0 : lst.val ≠ 0 := by simp [lst]
  have hlst_nlt : ¬ (lst.val < n + 1) := by simp [lst]
  have hz0 : (0 : Fin (n + 2)).val = 0 := rfl
  rcases p with ⟨⟨_ | _, ε, π⟩, t⟩
  · let rotBot : Equiv.Perm (Fin (n + 2)) := shiftLeft 0 n (by omega) (by omega)
    simp only [isHplus, isBdry, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      Bool.not_eq_true'] at hp
    by_cases ht0 : t.val = 0
    · have htz : t = 0 := Fin.ext ht0; subst htz
      cases hε0 : ε (π 0)
      · have h1 : hemiTau ((false, ε, π), 0) =
            ((false, flipAt ε (π 0), rotBot.trans π), lst) := by
          dsimp only [hemiTau]; rw [if_pos hz0, if_neg (by rw [hε0]; exact Bool.false_ne_true)]
        have hrp : (rotBot.trans π) pen = π 0 :=
          congrArg π (shiftLeft_apply_hi 0 n (by omega) (by omega))
        have hfl : flipAt ε (π 0) (π 0) ≠ false := by simp [flipAt, hε0]
        rw [h1]; dsimp only [hemiTau]
        rw [if_neg hlst0, dif_neg hlst_nlt, if_neg (by rwa [hrp]), hrp, flipAt_invol]
        refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
        ext x; simp [rotBot]
      · have h1 : hemiTau ((false, ε, π), 0) = ((true, ε, π), lst) := by
          dsimp only [hemiTau]; rw [if_pos hz0, if_pos hε0]
        rw [h1]; dsimp only [hemiTau]
        rw [if_neg hlst0, dif_neg hlst_nlt, if_pos hp.1]
    · by_cases htl : t.val < n + 1
      · have h1 : hemiTau ((false, ε, π), t) =
            ((false, ε, (Equiv.swap ⟨t.val - 1, by omega⟩ ⟨t.val, by omega⟩).trans π), t) := by
          dsimp only [hemiTau]; rw [if_neg ht0, dif_pos htl]
        rw [h1]; dsimp only [hemiTau]
        rw [if_neg ht0, dif_pos htl, swap_invol]
      · have htz : t = lst := Fin.ext (by have := t.isLt; simp [lst]; omega); subst htz
        cases hεp : ε (π pen)
        · have h1 : hemiTau ((false, ε, π), lst) =
              ((false, ε, (Equiv.swap pen lst).trans π), lst) := by
            dsimp only [hemiTau]; rw [if_neg hlst0, dif_neg hlst_nlt, if_pos hεp]
          have hc : ε (((Equiv.swap pen lst).trans π) pen) = false := by
            rw [Equiv.trans_apply, Equiv.swap_apply_left]; exact hp.1
          rw [h1]; dsimp only [hemiTau]
          rw [if_neg hlst0, dif_neg hlst_nlt, if_pos hc, swap_invol]
        · have h1 : hemiTau ((false, ε, π), lst) =
              ((false, flipAt ε (π pen), rotBot.symm.trans π), 0) := by
            dsimp only [hemiTau]
            rw [if_neg hlst0, dif_neg hlst_nlt, if_neg (by rw [hεp]; exact Bool.false_ne_true.symm)]
          have hr0 : (rotBot.symm.trans π) 0 = π pen :=
            congrArg π (shiftLeft_symm_apply_lo 0 n (by omega) (by omega))
          have hfl : flipAt ε (π pen) (π pen) ≠ true := by simp [flipAt, hεp]
          rw [h1]; dsimp only [hemiTau]
          rw [if_pos hz0, if_neg (by rwa [hr0]), hr0, flipAt_invol]
          refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
          ext x; simp [rotBot]
  · let rotTop : Equiv.Perm (Fin (n + 2)) := shiftLeft 1 (n + 1) (by omega) (by omega)
    simp only [isHplus, isBdry, ↓reduceIte, Bool.and_eq_true] at hp
    by_cases ht0 : t.val = 0
    · have htz : t = 0 := Fin.ext ht0; subst htz
      cases hε1 : ε (π i1)
      · have h1 : hemiTau ((true, ε, π), 0) =
            ((true, flipAt ε (π i1), rotTop.trans π), lst) := by
          dsimp only [hemiTau]; rw [if_pos hz0, if_neg (by rw [hε1]; exact Bool.false_ne_true)]
        have hrl : (rotTop.trans π) lst = π i1 :=
          congrArg π (shiftLeft_apply_hi 1 (n + 1) (by omega) (by omega))
        have hfl : flipAt ε (π i1) (π i1) ≠ false := by simp [flipAt, hε1]
        rw [h1]; dsimp only [hemiTau]
        rw [if_neg hlst0, dif_neg hlst_nlt, if_neg (by rwa [hrl]), hrl, flipAt_invol]
        refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
        ext x; simp [rotTop]
      · have h1 : hemiTau ((true, ε, π), 0) =
            ((true, ε, (Equiv.swap 0 i1).trans π), 0) := by
          dsimp only [hemiTau]; rw [if_pos hz0, if_pos hε1]
        have hc : ε (((Equiv.swap 0 i1).trans π) i1) = true := by
          rw [Equiv.trans_apply, Equiv.swap_apply_right]; exact hp.1
        rw [h1]; dsimp only [hemiTau]
        rw [if_pos hz0, if_pos hc, swap_invol]
    · by_cases htl : t.val < n + 1
      · have h1 : hemiTau ((true, ε, π), t) =
            ((true, ε, (Equiv.swap ⟨t.val, by omega⟩ ⟨t.val + 1, by omega⟩).trans π), t) := by
          dsimp only [hemiTau]; rw [if_neg ht0, dif_pos htl]
        rw [h1]; dsimp only [hemiTau]
        rw [if_neg ht0, dif_pos htl, swap_invol]
      · have htz : t = lst := Fin.ext (by have := t.isLt; simp [lst]; omega); subst htz
        cases hεp : ε (π lst)
        · have h1 : hemiTau ((true, ε, π), lst) = ((false, ε, π), 0) := by
            dsimp only [hemiTau]; rw [if_neg hlst0, dif_neg hlst_nlt, if_pos hεp]
          rw [h1]; dsimp only [hemiTau]
          rw [if_pos hz0, if_pos hp.1]
        · have h1 : hemiTau ((true, ε, π), lst) =
              ((true, flipAt ε (π lst), rotTop.symm.trans π), 0) := by
            dsimp only [hemiTau]
            rw [if_neg hlst0, dif_neg hlst_nlt, if_neg (by rw [hεp]; exact Bool.false_ne_true.symm)]
          have hr1 : (rotTop.symm.trans π) i1 = π lst :=
            congrArg π (shiftLeft_symm_apply_lo 1 (n + 1) (by omega) (by omega))
          have hfl : flipAt ε (π lst) (π lst) ≠ true := by simp [flipAt, hεp]
          rw [h1]; dsimp only [hemiTau]
          rw [if_pos hz0, if_neg (by rwa [hr1]), hr1, flipAt_invol]
          refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
          ext x; simp [rotTop]

/-- `hemiTau` has no fixed points. -/
private lemma hemiTau_ne {n : ℕ} (p : BdrySimp (n + 2) × Fin (n + 2)) :
    hemiTau p ≠ p := by
  have swap_ne : ∀ {u v : Fin (n + 2)} (huv : u ≠ v) (π : Equiv.Perm (Fin (n + 2))),
      (Equiv.swap u v).trans π ≠ π := fun {u v} huv π h => by
    have := congrArg (fun q : Equiv.Perm (Fin (n + 2)) => q u) h
    simp only [Equiv.trans_apply, Equiv.swap_apply_left] at this
    exact huv (π.injective this).symm
  have h0l : (Fin.last (n + 1)).val ≠ 0 := by simp
  rcases p with ⟨⟨_ | _, ε, π⟩, t⟩
  · dsimp only [hemiTau]
    split_ifs with ht0 _ htl _
    · exact fun h => h0l (by rw [← ht0]; exact congrArg (fun q => q.2.val) h)
    · exact fun h => h0l (by rw [← ht0]; exact congrArg (fun q => q.2.val) h)
    · refine fun h => swap_ne ?_ π (congrArg (fun q => q.1.2.2) h)
      intro he; have := congrArg Fin.val he; dsimp only at this; omega
    · refine fun h => swap_ne ?_ π (congrArg (fun q => q.1.2.2) h)
      intro he; have := congrArg Fin.val he; simp at this
    · exact fun h => ht0 (congrArg (fun q => q.2.val) h).symm
  · dsimp only [hemiTau]
    split_ifs with ht0 _ htl _
    · refine fun h => swap_ne ?_ π (congrArg (fun q => q.1.2.2) h)
      intro he; have := congrArg Fin.val he; simp at this
    · exact fun h => h0l (by rw [← ht0]; exact congrArg (fun q => q.2.val) h)
    · refine fun h => swap_ne ?_ π (congrArg (fun q => q.1.2.2) h)
      intro he; have := congrArg Fin.val he; simp at this
    · exact fun h => ht0 (congrArg (fun q => q.2.val) h).symm
    · exact fun h => ht0 (congrArg (fun q => q.2.val) h).symm

/-- Adjacent transposition of `⟨m, _⟩` and `⟨m + 1, _⟩` preserves `kuhnVert` at `k ≠ m + 1`. -/
private lemma kuhnVert_swap_adj {d : ℕ} (ε : Fin d → Bool) (π : Equiv.Perm (Fin d))
    (m : ℕ) (hm : m + 1 < d) (k : Fin (d + 1)) (hk : k.val ≠ m + 1) :
    kuhnVert ε ((Equiv.swap ⟨m, by omega⟩ ⟨m + 1, hm⟩).trans π) k = kuhnVert ε π k := by
  ext i
  let u : Fin d := ⟨m, by omega⟩
  let v : Fin d := ⟨m + 1, hm⟩
  let x : Fin d := π.symm i
  change ofStep (ε i) (decide ((Equiv.swap u v x).val < k.val)) =
    ofStep (ε i) (decide (x.val < k.val))
  congr 1
  rw [decide_eq_decide]
  by_cases h1 : x = u
  · rw [h1, Equiv.swap_apply_left]; change m + 1 < k.val ↔ m < k.val; omega
  · by_cases h2 : x = v
    · rw [h2, Equiv.swap_apply_right]; change m < k.val ↔ m + 1 < k.val; omega
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- `shiftLeft` cyclic step identity for `faceVert` in the four sign-flip cases. -/
private lemma kuhnVert_shiftLeft {d : ℕ} (ε : Fin d → Bool) (π : Equiv.Perm (Fin d))
    (a b : ℕ) (hab : a ≤ b) (hb : b < d) (hε : ε (π ⟨a, by omega⟩) = false)
    (k : Fin (d + 1)) (hk : a < k.val ∧ k.val ≤ b + 1) :
    kuhnVert (flipAt ε (π ⟨a, by omega⟩)) ((shiftLeft a b hab hb).trans π)
        ⟨k.val - 1, by omega⟩ =
      kuhnVert ε π k := by
  ext i
  let ja : Fin d := ⟨a, by omega⟩
  let rot := shiftLeft a b hab hb
  by_cases hi : i = π ja
  · subst hi
    have hsym : (rot.trans π).symm (π ja) = ⟨b, hb⟩ := by
      rw [Equiv.symm_trans_apply, Equiv.symm_apply_apply]
      exact shiftLeft_symm_apply_lo a b hab hb
    have hfl : flipAt ε (π ja) (π ja) = true := by
      dsimp only [flipAt]; rw [Function.update_self, hε]; rfl
    have hd1 : decide (b < k.val - 1) = false := decide_eq_false (by omega)
    have hd2 : decide (a < k.val) = true := decide_eq_true hk.1
    dsimp only [kuhnVert]
    rw [hfl, hsym, hε, Equiv.symm_apply_apply]
    change ofStep true (decide (b < k.val - 1)) = ofStep false (decide (a < k.val))
    rw [hd1, hd2]; rfl
  · have hfl : flipAt ε (π ja) i = ε i := Function.update_of_ne hi _ _
    let x : Fin d := π.symm i
    have hne : x ≠ ja := fun h => hi (by rw [← h, π.apply_symm_apply])
    have hxa : x.val ≠ a := fun h => hne (Fin.ext h)
    dsimp only [kuhnVert]
    rw [hfl, Equiv.symm_trans_apply]
    congr 1
    rw [decide_eq_decide]
    change (rot.symm x).val < k.val - 1 ↔ x.val < k.val
    by_cases hmid : a < x.val ∧ x.val ≤ b
    · rw [shiftLeft_symm_apply_mid a b hab hb x hmid]; omega
    · rw [shiftLeft_symm_apply_out a b hab hb x (by omega)]; omega

/-- `hemiTau` preserves the exact `(n + 1)`-tuple of facet vertices `faceVert`. -/
private lemma hemiTau_faceVert {n : ℕ} {p : BdrySimp (n + 2) × Fin (n + 2)}
    (hp : isHplus p.1 = true) :
    faceVert (hemiTau p).1 (hemiTau p).2 = faceVert p.1 p.2 := by
  have hz0 : (0 : Fin (n + 2)).val = 0 := rfl
  have bot_zero_neg : ∀ (ε : Fin (n + 2) → Bool) (π : Equiv.Perm (Fin (n + 2))),
      ε (π 0) = false →
      faceVert (hemiTau ((false, ε, π), 0)).1 (hemiTau ((false, ε, π), 0)).2 =
        faceVert (false, ε, π) 0 := fun ε π hε0 => by
    have hτ : hemiTau ((false, ε, π), 0) =
        ((false, flipAt ε (π 0), (shiftLeft 0 n (by omega) (by omega)).trans π),
          Fin.last (n + 1)) := by
      dsimp only [hemiTau]; rw [if_pos hz0, if_neg (by rw [hε0]; exact Bool.false_ne_true)]
    rw [hτ]; ext r i
    dsimp only [faceVert, simpVert]
    rw [Fin.succAbove_last, Fin.succAbove_zero]
    have hk : 0 < (r.succ.castSucc : Fin (n + 3)).val ∧
        (r.succ.castSucc : Fin (n + 3)).val ≤ n + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]; have := r.isLt; omega
    exact congrFun (kuhnVert_shiftLeft ε π 0 n (by omega) (by omega) hε0 r.succ.castSucc hk) i
  have top_zero_neg : ∀ (ε : Fin (n + 2) → Bool) (π : Equiv.Perm (Fin (n + 2))),
      ε (π ⟨1, by omega⟩) = false →
      faceVert (hemiTau ((true, ε, π), 0)).1 (hemiTau ((true, ε, π), 0)).2 =
        faceVert (true, ε, π) 0 := fun ε π hε1 => by
    have hτ : hemiTau ((true, ε, π), 0) =
        ((true, flipAt ε (π ⟨1, by omega⟩),
          (shiftLeft 1 (n + 1) (by omega) (by omega)).trans π), Fin.last (n + 1)) := by
      dsimp only [hemiTau]; rw [if_pos hz0, if_neg (by rw [hε1]; exact Bool.false_ne_true)]
    rw [hτ]; ext r i
    dsimp only [faceVert, simpVert]
    rw [Fin.succAbove_last, Fin.succAbove_zero]
    have hk : 1 < (r.succ.succ : Fin (n + 3)).val ∧
        (r.succ.succ : Fin (n + 3)).val ≤ n + 2 := by
      simp only [Fin.val_succ]; have := r.isLt; omega
    exact congrFun (kuhnVert_shiftLeft ε π 1 (n + 1) (by omega) (by omega) hε1 r.succ.succ hk) i
  let lst : Fin (n + 2) := Fin.last (n + 1)
  have hlst0 : lst.val ≠ 0 := by simp [lst]
  have hlst_nlt : ¬ (lst.val < n + 1) := by simp [lst]
  rcases p with ⟨⟨_ | _, ε, π⟩, t⟩
  · by_cases ht0 : t.val = 0
    · have htz : t = 0 := Fin.ext ht0; subst htz
      cases hε0 : ε (π 0)
      · exact bot_zero_neg ε π hε0
      · have hτ : hemiTau ((false, ε, π), 0) = ((true, ε, π), lst) := by
          dsimp only [hemiTau]; rw [if_pos hz0, if_pos hε0]
        rw [hτ]; ext r i
        dsimp only [faceVert, simpVert, lst]
        rw [Fin.succAbove_last, Fin.succAbove_zero]; rfl
    · by_cases htl : t.val < n + 1
      · obtain ⟨m, hm⟩ : ∃ m, t.val = m + 1 := ⟨t.val - 1, by omega⟩
        have hm' : t.val - 1 = m := by omega
        have hτ : hemiTau ((false, ε, π), t) =
            ((false, ε, (Equiv.swap ⟨m, by omega⟩ ⟨m + 1, by omega⟩).trans π), t) := by
          dsimp only [hemiTau]; rw [if_neg ht0, dif_pos htl]
          have h1 : (⟨t.val - 1, by omega⟩ : Fin (n + 2)) = ⟨m, by omega⟩ := Fin.ext hm'
          have h2 : (⟨t.val, by omega⟩ : Fin (n + 2)) = ⟨m + 1, by omega⟩ := Fin.ext hm
          rw [h1, h2]
        rw [hτ]; ext r i
        dsimp only [faceVert, simpVert]
        have hne : ((t.succAbove r).castSucc : Fin (n + 3)).val ≠ m + 1 := fun h =>
          Fin.succAbove_ne t r (Fin.ext (h.trans hm.symm))
        exact congrFun (kuhnVert_swap_adj ε π m (by omega) (t.succAbove r).castSucc hne) i
      · have htz : t = lst := Fin.ext (by have := t.isLt; simp [lst]; omega); subst htz
        cases hεp : ε (π ⟨n, by omega⟩)
        · have hτ : hemiTau ((false, ε, π), lst) =
              ((false, ε, (Equiv.swap ⟨n, by omega⟩ lst).trans π), lst) := by
            dsimp only [hemiTau]; rw [if_neg hlst0, dif_neg hlst_nlt, if_pos hεp]
          rw [hτ]; ext r i
          dsimp only [faceVert, simpVert, lst]
          rw [Fin.succAbove_last]
          have hne : (r.castSucc.castSucc : Fin (n + 3)).val ≠ n + 1 := by
            simp only [Fin.val_castSucc]; have := r.isLt; omega
          exact congrFun (kuhnVert_swap_adj ε π n (by omega) r.castSucc.castSucc hne) i
        · let ε' := flipAt ε (π ⟨n, by omega⟩)
          let π' := (shiftLeft (d := n + 2) 0 n (by omega) (by omega)).symm.trans π
          have hτ : hemiTau ((false, ε, π), lst) = ((false, ε', π'), 0) := by
            dsimp only [hemiTau]
            rw [if_neg hlst0, dif_neg hlst_nlt, if_neg (by rw [hεp]; exact Bool.false_ne_true.symm)]
          have hε'0 : ε' (π' 0) = false := by
            have hr0 : π' 0 = π ⟨n, by omega⟩ :=
              congrArg π (shiftLeft_symm_apply_lo 0 n (by omega) (by omega))
            rw [hr0]; dsimp only [ε', flipAt]; rw [Function.update_self, hεp]; rfl
          have hinv : hemiTau ((false, ε', π'), 0) = ((false, ε, π), lst) := by
            rw [← hτ]; exact hemiTau_invol hp
          have hsym := bot_zero_neg ε' π' hε'0
          rw [hinv] at hsym; rw [hτ]; exact hsym.symm
  · by_cases ht0 : t.val = 0
    · have htz : t = 0 := Fin.ext ht0; subst htz
      cases hε1 : ε (π ⟨1, by omega⟩)
      · exact top_zero_neg ε π hε1
      · have hτ : hemiTau ((true, ε, π), 0) =
            ((true, ε, (Equiv.swap 0 ⟨1, by omega⟩).trans π), 0) := by
          dsimp only [hemiTau]; rw [if_pos hz0, if_pos hε1]
        rw [hτ]; ext r i
        dsimp only [faceVert, simpVert]
        rw [Fin.succAbove_zero]
        have hne : (r.succ.succ : Fin (n + 3)).val ≠ 1 := by simp only [Fin.val_succ]; omega
        exact congrFun (kuhnVert_swap_adj ε π 0 (by omega) r.succ.succ hne) i
    · by_cases htl : t.val < n + 1
      · have hτ : hemiTau ((true, ε, π), t) =
            ((true, ε, (Equiv.swap ⟨t.val, by omega⟩ ⟨t.val + 1, by omega⟩).trans π), t) := by
          dsimp only [hemiTau]; rw [if_neg ht0, dif_pos htl]
        rw [hτ]; ext r i
        dsimp only [faceVert, simpVert]
        have hne : ((t.succAbove r).succ : Fin (n + 3)).val ≠ t.val + 1 := fun h =>
          Fin.succAbove_ne t r (Fin.ext (by simp only [Fin.val_succ] at h; omega))
        exact congrFun (kuhnVert_swap_adj ε π t.val (by omega) (t.succAbove r).succ hne) i
      · have htz : t = lst := Fin.ext (by have := t.isLt; simp [lst]; omega); subst htz
        cases hεp : ε (π lst)
        · have hτ : hemiTau ((true, ε, π), lst) = ((false, ε, π), 0) := by
            dsimp only [hemiTau]; rw [if_neg hlst0, dif_neg hlst_nlt, if_pos hεp]
          rw [hτ]; ext r i
          dsimp only [faceVert, simpVert, lst]
          rw [Fin.succAbove_zero, Fin.succAbove_last]; rfl
        · let ε' := flipAt ε (π lst)
          let π' := (shiftLeft (d := n + 2) 1 (n + 1) (by omega) (by omega)).symm.trans π
          have hτ : hemiTau ((true, ε, π), lst) = ((true, ε', π'), 0) := by
            dsimp only [hemiTau]
            rw [if_neg hlst0, dif_neg hlst_nlt, if_neg (by rw [hεp]; exact Bool.false_ne_true.symm)]
          have hε'1 : ε' (π' ⟨1, by omega⟩) = false := by
            have hr1 : π' ⟨1, by omega⟩ = π lst :=
              congrArg π (shiftLeft_symm_apply_lo 1 (n + 1) (by omega) (by omega))
            rw [hr1]; dsimp only [ε', flipAt]; rw [Function.update_self, hεp]; rfl
          have hinv : hemiTau ((true, ε', π'), 0) = ((true, ε, π), lst) := by
            rw [← hτ]; exact hemiTau_invol hp
          have hsym := top_zero_neg ε' π' hε'1
          rw [hinv] at hsym; rw [hτ]; exact hsym.symm

/-- Embedding `(Fin (n + 1) → Sign3) ↪ (Fin (n + 2) → Sign3)` by appending `.zero`. -/
private def padZero {n : ℕ} (v : Fin (n + 1) → Sign3) : Fin (n + 2) → Sign3 :=
  Fin.snoc v .zero

/-- Extend a permutation of `Fin (n + 1)` to `Fin (n + 2)` fixing `Fin.last (n + 1)`. -/
private def extPerm {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin (n + 2)) where
  toFun := Fin.lastCases (Fin.last (n + 1)) (fun x => (π x).castSucc)
  invFun := Fin.lastCases (Fin.last (n + 1)) (fun x => (π.symm x).castSucc)
  left_inv y := Fin.lastCases (by simp) (fun x => by simp) y
  right_inv y := Fin.lastCases (by simp) (fun x => by simp) y

@[simp]
private lemma extPerm_castSucc {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1)) :
    extPerm π x.castSucc = (π x).castSucc := by
  simp [extPerm]

@[simp]
private lemma extPerm_last {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    extPerm π (Fin.last (n + 1)) = Fin.last (n + 1) := by
  simp [extPerm]

@[simp]
private lemma extPerm_symm {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    (extPerm π).symm = extPerm π.symm := rfl

/-- Lifting a boundary simplex of `[-1, 1]^{n+1}` to an equator facet of `H⁺_{n+2}`. -/
private def liftEquator {n : ℕ} (s : BdrySimp (n + 1)) : BdrySimp (n + 2) × Fin (n + 2) :=
  let ε' : Fin (n + 2) → Bool := Fin.snoc s.2.1 true
  let π0 : Equiv.Perm (Fin (n + 2)) := extPerm s.2.2
  if s.1 then
    ((true, ε', π0), Fin.last (n + 1))
  else
    let sw := Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n + 1))
    ((false, ε', sw.trans π0), Fin.last (n + 1))

private lemma liftEquator_mem {n : ℕ} {s : BdrySimp (n + 1)} (hs : isBdry s = true) :
    isHplus (liftEquator s).1 = true ∧ isEquator (liftEquator s).1 (liftEquator s).2 = true := by
  rcases s with ⟨_ | _, ε, π⟩
  · simp only [isBdry, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hs
    refine ⟨?_, ?_⟩
    · simp [liftEquator, isHplus, isBdry, hs]
    · simp [liftEquator, isEquator]
  · simp only [isBdry, ↓reduceIte] at hs
    have h0 : extPerm π 0 = (π 0).castSucc := extPerm_castSucc π 0
    let ε' : Fin (n + 2) → Bool := Fin.snoc ε true
    have h1 : ε' (extPerm π 0) = true := by rw [h0]; simpa [ε'] using hs
    have h2 : ε' (Fin.last (n + 1)) = true := by simp [ε']
    refine ⟨?_, ?_⟩
    · change (ε' (extPerm π 0) && ε' (Fin.last (n + 1))) = true
      rw [h1, h2]; rfl
    · simp [liftEquator, isEquator]

private lemma liftEquator_injective {n : ℕ} : Function.Injective (liftEquator (n := n)) := by
  rintro ⟨_ | _, ε₁, π₁⟩ ⟨_ | _, ε₂, π₂⟩ h
  · dsimp only [liftEquator] at h
    have hε : @Fin.snoc (n + 1) (fun _ => Bool) ε₁ true =
        @Fin.snoc (n + 1) (fun _ => Bool) ε₂ true := congrArg (fun p => p.1.2.1) h
    have hπ := congrArg (fun p => p.1.2.2) h
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext i; simpa [Fin.snoc_castSucc] using congrFun hε i.castSucc
    · exact Equiv.ext fun x => by
        let sw := Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n + 1))
        have hsw : extPerm π₁ x.castSucc = extPerm π₂ x.castSucc := by
          simpa [sw] using congrArg (fun q : Equiv.Perm (Fin (n + 2)) => q (sw x.castSucc)) hπ
        exact Fin.castSucc_injective _ (by simpa using hsw)
  · exact absurd (congrArg (fun p => p.1.1) h) Bool.false_ne_true
  · exact absurd (congrArg (fun p => p.1.1) h) Bool.false_ne_true.symm
  · dsimp only [liftEquator] at h
    have hε : @Fin.snoc (n + 1) (fun _ => Bool) ε₁ true =
        @Fin.snoc (n + 1) (fun _ => Bool) ε₂ true := congrArg (fun p => p.1.2.1) h
    have hπ : extPerm π₁ = extPerm π₂ := congrArg (fun p => p.1.2.2) h
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext i; simpa [Fin.snoc_castSucc] using congrFun hε i.castSucc
    · exact Equiv.ext fun x => by
        have hsw := congrArg (fun q : Equiv.Perm (Fin (n + 2)) => q x.castSucc) hπ
        exact Fin.castSucc_injective _ (by simpa using hsw)

private lemma liftEquator_surj {n : ℕ} {p : BdrySimp (n + 2) × Fin (n + 2)}
    (hp : isHplus p.1 = true) (heq : isEquator p.1 p.2 = true) :
    ∃ s : BdrySimp (n + 1), isBdry s = true ∧ liftEquator s = p := by
  let restrictPerm : ∀ (q : Equiv.Perm (Fin (n + 2))),
      q (Fin.last (n + 1)) = Fin.last (n + 1) → Equiv.Perm (Fin (n + 1)) := fun q hq =>
    have hlt : ∀ x : Fin (n + 1), (q x.castSucc).val < n + 1 := fun x => by
      have hne : q x.castSucc ≠ Fin.last (n + 1) := fun h =>
        Fin.castSucc_ne_last x (q.injective (h.trans hq.symm))
      have := (q x.castSucc).isLt
      have : (q x.castSucc).val ≠ n + 1 := fun h => hne (Fin.ext h)
      omega
    let f : Fin (n + 1) → Fin (n + 1) := fun x => ⟨(q x.castSucc).val, hlt x⟩
    have hinj : Function.Injective f := fun x y h =>
      Fin.castSucc_injective _ (q.injective (Fin.ext (show (f x).val = (f y).val by rw [h])))
    Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj)
  have hrest_eq : ∀ (q : Equiv.Perm (Fin (n + 2)))
      (hq : q (Fin.last (n + 1)) = Fin.last (n + 1)),
      extPerm (restrictPerm q hq) = q := fun q hq => by
    ext y
    refine Fin.lastCases (by rw [extPerm_last, hq]) (fun x => by rw [extPerm_castSucc]; rfl) y
  rcases p with ⟨⟨_ | _, ε, π⟩, t⟩
  · simp only [isHplus, isBdry, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      Bool.not_eq_true', isEquator, beq_iff_eq] at hp heq
    rcases hp with ⟨hπl, hεl⟩
    rcases heq with ⟨rfl, hpen⟩
    let sw := Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n + 1))
    let q := sw.trans π
    have hql : q (Fin.last (n + 1)) = Fin.last (n + 1) := by simp [q, sw, hpen]
    let πs := restrictPerm q hql
    let εs : Fin (n + 1) → Bool := fun i => ε i.castSucc
    have hsnoc : Fin.snoc εs true = ε := by
      ext y; refine Fin.lastCases (by simp [hεl]) (fun i => by simp [εs]) y
    have hbd : isBdry (false, εs, πs) = true := by
      simp only [isBdry, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true']
      have happ : (πs (Fin.last n)).castSucc = π (Fin.last (n + 1)) := by
        have := congrArg (fun r : Equiv.Perm (Fin (n + 2)) => r (Fin.last n).castSucc)
          (hrest_eq q hql)
        rw [extPerm_castSucc] at this
        exact this.trans (by simp [q, sw])
      change ε (πs (Fin.last n)).castSucc = false
      rw [happ]; exact hπl
    refine ⟨(false, εs, πs), hbd, ?_⟩
    dsimp only [liftEquator]
    have hperm_eq : sw.trans (extPerm πs) = π := by
      rw [hrest_eq q hql]; ext y; simp [q, sw]
    exact Prod.ext (Prod.ext rfl (Prod.ext hsnoc hperm_eq)) rfl
  · simp only [isHplus, isBdry, ↓reduceIte, Bool.and_eq_true, isEquator, beq_iff_eq] at hp heq
    rcases hp with ⟨hπ0, hεl⟩
    rcases heq with ⟨rfl, hlst⟩
    let πs := restrictPerm π hlst
    let εs : Fin (n + 1) → Bool := fun i => ε i.castSucc
    have hsnoc : Fin.snoc εs true = ε := by
      ext y; refine Fin.lastCases (by simp [hεl]) (fun i => by simp [εs]) y
    have hbd : isBdry (true, εs, πs) = true := by
      have happ : (πs 0).castSucc = π 0 := by
        have := congrArg (fun r : Equiv.Perm (Fin (n + 2)) => r (0 : Fin (n + 1)).castSucc)
          (hrest_eq π hlst)
        rwa [extPerm_castSucc] at this
      change ε (πs 0).castSucc = true
      rw [happ]; exact hπ0
    refine ⟨(true, εs, πs), hbd, ?_⟩
    dsimp only [liftEquator]
    exact Prod.ext (Prod.ext rfl (Prod.ext hsnoc (hrest_eq π hlst))) rfl

private lemma liftEquator_faceVert {n : ℕ} (s : BdrySimp (n + 1)) (r : Fin (n + 1)) :
    faceVert (liftEquator s).1 (liftEquator s).2 r = padZero (simpVert s r) := by
  rcases s with ⟨_ | _, ε, π⟩
  · ext y
    refine Fin.lastCases ?_ ?_ y
    · have hd : decide (n < r.val) = false := decide_eq_false (by have := r.isLt; omega)
      simp only [liftEquator, Bool.false_eq_true, ↓reduceIte, faceVert, simpVert,
        Fin.succAbove_last, kuhnVert, Fin.snoc_last, Equiv.symm_trans_apply, extPerm_symm,
        extPerm_last, Equiv.symm_swap, Equiv.swap_apply_right, Fin.val_castSucc, Fin.val_last,
        padZero]
      rw [hd]; rfl
    · intro i
      simp only [liftEquator, Bool.false_eq_true, ↓reduceIte, faceVert, simpVert,
        Fin.succAbove_last, kuhnVert, Fin.snoc_castSucc, Equiv.symm_trans_apply, extPerm_symm,
        extPerm_castSucc, Equiv.symm_swap, padZero]
      congr 1
      rw [decide_eq_decide]
      by_cases hi : π.symm i = Fin.last n
      · rw [hi, Equiv.swap_apply_left]
        simp only [Fin.val_last, Fin.val_castSucc]
        have : r.val < n + 1 := r.isLt
        omega
      · have h1 : (π.symm i).castSucc ≠ (Fin.last n).castSucc := fun h =>
          hi (Fin.castSucc_injective _ h)
        have h2 : (π.symm i).castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last _
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; rfl
  · ext y
    refine Fin.lastCases ?_ ?_ y
    · have hd : decide (n + 1 < r.val + 1) = false := decide_eq_false (by have := r.isLt; omega)
      simp only [liftEquator, ↓reduceIte, faceVert, simpVert, Fin.succAbove_last, kuhnVert,
        Fin.snoc_last, extPerm_symm, extPerm_last, Fin.val_last, Fin.val_succ,
        Fin.val_castSucc, padZero]
      rw [hd]; rfl
    · intro i
      simp only [liftEquator, ↓reduceIte, faceVert, simpVert, Fin.succAbove_last, kuhnVert,
        Fin.snoc_castSucc, extPerm_symm, extPerm_castSucc, Fin.val_succ, Fin.val_castSucc, padZero]

/-- Combinatorial Cubical Ky Fan Theorem: for any antipodal nonzero labeling `F` of the
subdivided boundary of `[-1, 1]^{n+1}` with no complementary comparable pair sharing a nonzero
coordinate, the number of Ky Fan `+`-alternating boundary `n`-simplices is odd. -/
private theorem odd_card_bdry_fanPosAlt :
    ∀ (n : ℕ) (F : (Fin (n + 1) → Sign3) → ℤ),
      (∀ x, (∃ i, x i ≠ .zero) → F x ≠ 0 ∧ F (fun i => (x i).negOp) = -F x) →
      (∀ x y, x ≤ y → (∃ i, x i = y i ∧ x i ≠ .zero) → F x ≠ -F y) →
      (open scoped Classical in
        Odd (Finset.univ.filter (fun s : BdrySimp (n + 1) =>
          isBdry s = true ∧ IsFanPosAlt (F ∘ simpVert s))).card)
  | 0, F, hanti, _ => by
    classical
    let xPos : Fin 1 → Sign3 := fun _ => .pos
    let xNeg : Fin 1 → Sign3 := fun _ => .neg
    have hpos_nz : ∃ i, xPos i ≠ .zero := ⟨0, by simp [xPos]⟩
    obtain ⟨hFnz, hFneg⟩ := hanti xPos hpos_nz
    have hxneg : (fun i => (xPos i).negOp) = xNeg := rfl
    rw [hxneg] at hFneg
    have hperm : ∀ π : Equiv.Perm (Fin 1), π = Equiv.refl (Fin 1) := fun π =>
      Subsingleton.elim _ _
    have hfun : ∀ ε : Fin 1 → Bool, ε = (fun _ => true) ∨ ε = (fun _ => false) := fun ε => by
      cases h : ε 0
      · exact Or.inr (funext fun i => by rw [Subsingleton.elim i 0, h])
      · exact Or.inl (funext fun i => by rw [Subsingleton.elim i 0, h])
    let sPos : BdrySimp 1 := (true, (fun _ => true), Equiv.refl _)
    let sNeg : BdrySimp 1 := (false, (fun _ => false), Equiv.refl _)
    have hsPos_v : simpVert sPos 0 = xPos := by ext i; simp [simpVert, sPos, kuhnVert, ofStep, xPos]
    have hsNeg_v : simpVert sNeg 0 = xNeg := by ext i; simp [simpVert, sNeg, kuhnVert, ofStep, xNeg]
    have hfan1 : ∀ a : Fin 1 → ℤ, IsFanPosAlt a ↔ 0 < a 0 := fun a => by
      constructor
      · rintro ⟨σ, _, hs⟩; simpa [Subsingleton.elim (σ 0) 0] using (hs 0).mp Even.zero
      · intro ha; exact ⟨Equiv.refl _, fun i j h => absurd h (by simp [Subsingleton.elim i j]),
          fun i => by rw [Subsingleton.elim i 0]; exact ⟨fun _ => ha, fun _ => Even.zero⟩⟩
    have hbdry_cases : ∀ s : BdrySimp 1, isBdry s = true ↔ s = sPos ∨ s = sNeg := by
      rintro ⟨_ | _, ε, π⟩
      · rw [hperm π]
        rcases hfun ε with rfl | rfl
        · constructor
          · intro h; cases h
          · rintro (h | h)
            · exact absurd (congrArg Prod.fst h) Bool.false_ne_true
            · exact absurd (congrFun (congrArg (fun s => s.2.1) h) 0) Bool.false_ne_true.symm
        · exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
      · rw [hperm π]
        rcases hfun ε with rfl | rfl
        · exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
        · constructor
          · intro h; cases h
          · rintro (h | h)
            · exact absurd (congrFun (congrArg (fun s => s.2.1) h) 0) Bool.false_ne_true
            · exact absurd (congrArg Prod.fst h) Bool.false_ne_true.symm
    by_cases hp : 0 < F xPos
    · have heq : Finset.univ.filter (fun s : BdrySimp 1 =>
          isBdry s = true ∧ IsFanPosAlt (F ∘ simpVert s)) = {sPos} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          hbdry_cases, hfan1, Function.comp_apply]
        constructor
        · rintro ⟨rfl | rfl, hf⟩
          · rfl
          · rw [hsNeg_v, hFneg] at hf; omega
        · rintro rfl; exact ⟨Or.inl rfl, by rwa [hsPos_v]⟩
      rw [heq, Finset.card_singleton]; exact odd_one
    · have hn : 0 < F xNeg := by rw [hFneg]; omega
      have heq : Finset.univ.filter (fun s : BdrySimp 1 =>
          isBdry s = true ∧ IsFanPosAlt (F ∘ simpVert s)) = {sNeg} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          hbdry_cases, hfan1, Function.comp_apply]
        constructor
        · rintro ⟨rfl | rfl, hf⟩
          · rw [hsPos_v] at hf; exact absurd hf hp
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, by rwa [hsNeg_v]⟩
      rw [heq, Finset.card_singleton]; exact odd_one
  | n + 1, F, hanti, hcomp => by
    classical
    -- Restrict F to the equator `[-1, 1]^{n+1} × {0}` and apply the induction hypothesis.
    let F₀ : (Fin (n + 1) → Sign3) → ℤ := fun v => F (padZero v)
    have hanti₀ : ∀ v, (∃ i, v i ≠ .zero) →
        F₀ v ≠ 0 ∧ F₀ (fun i => (v i).negOp) = -F₀ v := by
      intro v ⟨i, hi⟩
      have hnz : ∃ j, padZero v j ≠ .zero := ⟨i.castSucc, by simpa [padZero] using hi⟩
      have hneg : (fun j => (padZero v j).negOp) = padZero (fun i => (v i).negOp) := by
        ext j; refine Fin.lastCases (by simp [padZero, Sign3.negOp])
          (fun i => by simp [padZero]) j
      obtain ⟨h1, h2⟩ := hanti (padZero v) hnz
      exact ⟨h1, by simpa [F₀, hneg] using h2⟩
    have hcomp₀ : ∀ u v, u ≤ v → (∃ i, u i = v i ∧ u i ≠ .zero) → F₀ u ≠ -F₀ v := by
      intro u v huv ⟨i, hi1, hi2⟩
      refine hcomp (padZero u) (padZero v) ?_ ⟨i.castSucc, by simp [padZero, hi1],
        by simpa [padZero] using hi2⟩
      intro j; refine Fin.lastCases (by simp [padZero]) (fun k => by simpa [padZero] using huv k) j
    have hIH : Odd (Finset.univ.filter (fun s : BdrySimp (n + 1) =>
        isBdry s = true ∧ IsFanPosAlt (F₀ ∘ simpVert s))).card :=
      odd_card_bdry_fanPosAlt n F₀ hanti₀ hcomp₀
    -- Count `+`-alternating facets `(s, t)` over `H⁺ ×ˢ univ`.
    let Hp : Finset (BdrySimp (n + 2)) := Finset.univ.filter (fun s => isHplus s = true)
    let Q : BdrySimp (n + 2) → Fin (n + 2) → Prop :=
      fun s t => IsFanPosAlt (F ∘ faceVert s t)
    let AllPairs := (Hp ×ˢ (Finset.univ : Finset (Fin (n + 2)))).filter (fun p => Q p.1 p.2)
    let EqPairs := AllPairs.filter (fun p => isEquator p.1 p.2 = true)
    let IntPairs := AllPairs.filter (fun p => isEquator p.1 p.2 = false)
    have hsplit : AllPairs.card = EqPairs.card + IntPairs.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext p
        simp only [EqPairs, IntPairs, Finset.mem_union, Finset.mem_filter]
        cases isEquator p.1 p.2 <;> simp
      · rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [EqPairs, IntPairs, Finset.mem_filter] at h1 h2
        rw [h1.2] at h2; cases h2.2
    -- Interior pairs have even cardinality via `hemiTau`.
    have hInt_even : Even IntPairs.card := by
      refine even_card_of_fpf_involution IntPairs hemiTau ?_ ?_ (fun p _ => hemiTau_ne p)
      · intro p hp
        simp only [IntPairs, AllPairs, Hp, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, and_true, true_and] at hp ⊢
        obtain ⟨hm1, hm2⟩ := hemiTau_mem hp.1.1 hp.2
        have hfv : Q (hemiTau p).1 (hemiTau p).2 := by
          dsimp only [Q]; rw [hemiTau_faceVert hp.1.1]; exact hp.1.2
        exact ⟨⟨hm1, hfv⟩, hm2⟩
      · intro p hp
        simp only [IntPairs, AllPairs, Hp, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, and_true, true_and] at hp
        exact hemiTau_invol hp.1.1
    -- Equator pairs biject with `+`-alternating boundary simplices of `[-1, 1]^{n+1}`.
    have hEq_card : EqPairs.card = (Finset.univ.filter (fun s : BdrySimp (n + 1) =>
        isBdry s = true ∧ IsFanPosAlt (F₀ ∘ simpVert s))).card := by
      symm
      refine Finset.card_bij (fun s _ => liftEquator s) ?_
        (fun _ _ _ _ h => liftEquator_injective h) ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        obtain ⟨hm1, hm2⟩ := liftEquator_mem hs.1
        simp only [EqPairs, AllPairs, Hp, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, and_true, true_and]
        have hfn : F ∘ faceVert (liftEquator s).1 (liftEquator s).2 = F₀ ∘ simpVert s := by
          ext r; simp [Function.comp, liftEquator_faceVert, F₀]
        have hq : Q (liftEquator s).1 (liftEquator s).2 := by
          change IsFanPosAlt (F ∘ faceVert (liftEquator s).1 (liftEquator s).2)
          rw [hfn]; exact hs.2
        exact ⟨⟨hm1, hq⟩, hm2⟩
      · intro p hp
        simp only [EqPairs, AllPairs, Hp, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, and_true, true_and] at hp
        obtain ⟨s, hs, rfl⟩ := liftEquator_surj hp.1.1 hp.2
        refine ⟨s, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hfn : F ∘ faceVert (liftEquator s).1 (liftEquator s).2 = F₀ ∘ simpVert s := by
          ext r; simp [Function.comp, liftEquator_faceVert, F₀]
        exact ⟨hs, by rw [← hfn]; exact hp.1.2⟩
    have hAll_odd : Odd AllPairs.card := by
      rw [hsplit, hEq_card, Nat.odd_add]
      have := Nat.not_odd_iff_even.mpr hInt_even
      tauto
    -- Apply single-simplex parity to each `s ∈ Hp`.
    have hHp_odd : Odd (Hp.filter (fun s =>
        IsFanPosAlt (F ∘ simpVert s) ∨ IsFanNegAlt (F ∘ simpVert s))).card := by
      rw [odd_card_filter_product_iff] at hAll_odd
      convert hAll_odd using 2
      ext s
      simp only [Finset.mem_filter]
      refine and_congr_right fun hs => ?_
      have hbd : isBdry s = true := by
        simp only [Hp, Finset.mem_filter, Finset.mem_univ, true_and, isHplus,
          Bool.and_eq_true] at hs
        exact hs.1
      have hnz : ∀ t, (F ∘ simpVert s) t ≠ 0 := fun t => by
        obtain ⟨i, _, hi⟩ := simpVert_common_nonzero hbd t t
        exact (hanti _ ⟨i, hi⟩).1
      have hcf : ∀ t₁ t₂, (F ∘ simpVert s) t₁ ≠ -(F ∘ simpVert s) t₂ := fun t₁ t₂ => by
        rcases le_total t₁ t₂ with h | h
        · exact hcomp _ _ (simpVert_mono s h) (simpVert_common_nonzero hbd t₁ t₂)
        · intro heq
          refine hcomp _ _ (simpVert_mono s h) (simpVert_common_nonzero hbd t₂ t₁) ?_
          dsimp only [Function.comp] at heq ⊢; omega
      exact (odd_card_fanPosAlt_facets_iff (F ∘ simpVert s) hnz hcf).symm
    -- Split `Hp` into `+`-alt and `-`-alt, and map `-`-alt in `H⁺` bijectively to `+`-alt in `H⁻`.
    let HpPos := Hp.filter (fun s => IsFanPosAlt (F ∘ simpVert s))
    let HpNeg := Hp.filter (fun s => IsFanNegAlt (F ∘ simpVert s))
    have hHp_split : (Hp.filter (fun s =>
        IsFanPosAlt (F ∘ simpVert s) ∨ IsFanNegAlt (F ∘ simpVert s))).card =
        HpPos.card + HpNeg.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext s
        simp only [HpPos, HpNeg, Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]
        intro s h1 h2
        simp only [HpPos, HpNeg, Finset.mem_filter] at h1 h2
        exact not_isFanPosAlt_and_negAlt (by omega) (F ∘ simpVert s) ⟨h1.2, h2.2⟩
    let HmPos := Finset.univ.filter (fun s : BdrySimp (n + 2) =>
      isBdry s = true ∧ s.2.1 (Fin.last (n + 1)) = false ∧ IsFanPosAlt (F ∘ simpVert s))
    have hNeg_bij : HpNeg.card = HmPos.card := by
      refine Finset.card_bij (fun s _ => antiSimp s) ?_
        (fun s₁ _ s₂ _ h => by rw [← antiSimp_invol s₁, ← antiSimp_invol s₂, h]) ?_
      · intro s hs
        simp only [HpNeg, Hp, isHplus, Bool.and_eq_true, Finset.mem_filter, Finset.mem_univ,
          true_and] at hs
        simp only [HmPos, Finset.mem_filter, Finset.mem_univ, true_and, isBdry_antiSimp]
        refine ⟨hs.1.1, by simp [antiSimp, hs.1.2], ?_⟩
        have hfn : F ∘ simpVert (antiSimp s) =
            (fun t => -(F (simpVert s t))) ∘ finRevPerm (n + 2) := by
          ext t
          have hv : simpVert (antiSimp s) t = fun i => (simpVert s t.rev i).negOp :=
            funext (simpVert_antiSimp s t)
          obtain ⟨i, _, hi⟩ := simpVert_common_nonzero hs.1.1 t.rev t.rev
          simp [Function.comp, hv, (hanti _ ⟨i, hi⟩).2, finRevPerm]
        rw [hfn, isFanPosAlt_comp_perm]
        exact hs.2
      · intro s hs
        simp only [HmPos, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        refine ⟨antiSimp s, ?_, antiSimp_invol s⟩
        simp only [HpNeg, Hp, isHplus, Bool.and_eq_true, Finset.mem_filter, Finset.mem_univ,
          true_and, isBdry_antiSimp]
        refine ⟨⟨hs.1, by simp [antiSimp, hs.2.1]⟩, ?_⟩
        change IsFanPosAlt (fun t => -F (simpVert (antiSimp s) t))
        have hfn : (fun t => -F (simpVert (antiSimp s) t)) =
            (F ∘ simpVert s) ∘ finRevPerm (n + 2) := by
          ext t
          have hv : simpVert (antiSimp s) t = fun i => (simpVert s t.rev i).negOp :=
            funext (simpVert_antiSimp s t)
          obtain ⟨i, _, hi⟩ := simpVert_common_nonzero hs.1 t.rev t.rev
          simp [Function.comp, hv, (hanti _ ⟨i, hi⟩).2, finRevPerm]
        rw [hfn, isFanPosAlt_comp_perm]
        exact hs.2.2
    have htot : (Finset.univ.filter (fun s : BdrySimp (n + 2) =>
        isBdry s = true ∧ IsFanPosAlt (F ∘ simpVert s))).card =
        HpPos.card + HmPos.card := by
      have hconv : Finset.univ.filter (fun s : BdrySimp (n + 2) =>
          isBdry s = true ∧ IsFanPosAlt (F ∘ simpVert s)) = HpPos ∪ HmPos := by
        ext s
        simp only [HpPos, HmPos, Hp, isHplus, Bool.and_eq_true, Finset.mem_union,
          Finset.mem_filter, Finset.mem_univ, true_and]
        cases s.2.1 (Fin.last (n + 1)) <;> simp
      rw [hconv, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro s h1 h2
      simp only [HpPos, HmPos, Hp, isHplus, Bool.and_eq_true, Finset.mem_filter,
        Finset.mem_univ, true_and] at h1 h2
      rw [h1.1.2] at h2; cases h2.2.1
    rwa [htot, ← hNeg_bij, ← hHp_split]

/-- Cubical Tucker Corollary: there is no antipodal labeling of `(Fin (k + 1) → Sign3) \ {0}`
with values in `{±1, …, ±k}` avoiding complementary comparable pairs on a common facet. -/
private theorem no_antipodal_labeling (k : ℕ) (F : (Fin (k + 1) → Sign3) → ℤ)
    (hbnd : ∀ x, (∃ i, x i ≠ .zero) → 1 ≤ (F x).natAbs ∧ (F x).natAbs ≤ k)
    (hanti : ∀ x, (∃ i, x i ≠ .zero) → F (fun i => (x i).negOp) = -F x)
    (hcomp : ∀ x y, x ≤ y → (∃ i, x i = y i ∧ x i ≠ .zero) → F x ≠ -F y) : False := by
  classical
  have hodd := odd_card_bdry_fanPosAlt k F
    (fun x hx => ⟨Int.natAbs_ne_zero.mp (by have := (hbnd x hx).1; omega), hanti x hx⟩) hcomp
  obtain ⟨s, hs⟩ : (Finset.univ.filter (fun s : BdrySimp (k + 1) =>
      isBdry s = true ∧ IsFanPosAlt (F ∘ simpVert s))).Nonempty := by
    rcases hodd with ⟨m, hm⟩; exact Finset.card_pos.mp (by omega)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  rcases hs with ⟨hbd, ⟨σ, hlt, _⟩⟩
  have hstep : ∀ m : ℕ, (hm : m < k + 1) →
      m + 1 ≤ (F (simpVert s (σ ⟨m, hm⟩))).natAbs := by
    intro m
    induction m with
    | zero =>
      intro hm
      obtain ⟨i, _, hi⟩ := simpVert_common_nonzero hbd (σ ⟨0, hm⟩) (σ ⟨0, hm⟩)
      exact (hbnd _ ⟨i, hi⟩).1
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hinc := hlt ⟨m, by omega⟩ ⟨m + 1, hm⟩ (by simp [Fin.lt_def])
      simp only [Function.comp_apply] at hinc
      omega
  have htop := hstep k (by omega)
  obtain ⟨i, _, hi⟩ := simpVert_common_nonzero hbd (σ (Fin.last k)) (σ (Fin.last k))
  have hmax := (hbnd _ ⟨i, hi⟩).2
  change k + 1 ≤ (F (simpVert s (σ (Fin.last k)))).natAbs at htop
  omega

end CubicalKyFan

/-! ### Part 3: Partial-sum antipodal labeling on mixed De Morgan cubes -/

section MixedCubes

private abbrev vBot : Bool × Bool := (false, false)
private abbrev vMid0 : Bool × Bool := (false, true)
private abbrev vMid1 : Bool × Bool := (true, false)
private abbrev vTop : Bool × Bool := (true, true)

/-- A vertex `x ∈ 4^d` is mixed (`x ∈ M_d`) if it contains both `(false, false)` and
`(true, true)`. -/
private def IsMixed {d : ℕ} (x : Vertices ⟨d⟩) : Prop :=
  (∃ i, x i = vBot) ∧ (∃ j, x j = vTop)

private lemma isMixed_reverse {d : ℕ} {x : Vertices ⟨d⟩} (hx : IsMixed x) :
    IsMixed (reverse ⟨d⟩ x) := by
  rcases hx with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  exact ⟨⟨j, by simp [reverse, hj]⟩, ⟨i, by simp [reverse, hi]⟩⟩

private lemma eq_vTop_of_le {u : Bool × Bool} (h : vTop ≤ u) : u = vTop := by
  rcases u with ⟨_ | _, _ | _⟩
  · exact absurd h.1 (by simp)
  · exact absurd h.1 (by simp)
  · exact absurd h.2 (by simp)
  · rfl

private lemma eq_vBot_of_le {u : Bool × Bool} (h : u ≤ vBot) : u = vBot := by
  rcases u with ⟨_ | _, _ | _⟩
  · rfl
  · exact absurd h.2 (by simp)
  · exact absurd h.1 (by simp)
  · exact absurd h.1 (by simp)

private def zeroSet {d : ℕ} (y : Vertices ⟨d⟩) : Finset (Fin d) :=
  Finset.univ.filter (fun i => y i = vBot)

private def oneSet {d : ℕ} (y : Vertices ⟨d⟩) : Finset (Fin d) :=
  Finset.univ.filter (fun i => y i = vTop)

private def prefZero {d : ℕ} (y : Vertices ⟨d⟩) (len : ℕ) : Finset (Fin d) :=
  (zeroSet y).filter (fun i => i.val < len)

private def prefOne {d : ℕ} (y : Vertices ⟨d⟩) (len : ℕ) : Finset (Fin d) :=
  (oneSet y).filter (fun i => i.val < len)

/-- Scaled partial sum `|O ∩ [0, j]| · |Z| - |Z ∩ [0, j]| · |O|` for `j : Fin (k - 1)`. -/
private def scaledSum {k : ℕ} (y : Vertices ⟨k⟩) (j : Fin (k - 1)) : ℤ :=
  ((prefOne y (j.val + 1)).card * (zeroSet y).card : ℤ) -
    ((prefZero y (j.val + 1)).card * (oneSet y).card : ℤ)

private lemma zeroSet_reverse {k : ℕ} (y : Vertices ⟨k⟩) :
    zeroSet (reverse ⟨k⟩ y) = oneSet y := by
  ext i
  simp only [zeroSet, oneSet, Finset.mem_filter, Finset.mem_univ, true_and]
  change (!(y i).2, !(y i).1) = vBot ↔ y i = vTop
  rcases y i with ⟨_ | _, _ | _⟩ <;> simp [vBot, vTop]

private lemma oneSet_reverse {k : ℕ} (y : Vertices ⟨k⟩) :
    oneSet (reverse ⟨k⟩ y) = zeroSet y := by
  ext i
  simp only [zeroSet, oneSet, Finset.mem_filter, Finset.mem_univ, true_and]
  change (!(y i).2, !(y i).1) = vTop ↔ y i = vBot
  rcases y i with ⟨_ | _, _ | _⟩ <;> simp [vBot, vTop]

private lemma scaledSum_reverse {k : ℕ} (y : Vertices ⟨k⟩) (j : Fin (k - 1)) :
    scaledSum (reverse ⟨k⟩ y) j = -scaledSum y j := by
  simp only [scaledSum, prefOne, prefZero, oneSet_reverse, zeroSet_reverse]
  omega

private lemma exists_scaledSum_ne_zero {k : ℕ} (hk : 2 ≤ k) {y : Vertices ⟨k⟩}
    (hy : IsMixed y) : ∃ j : Fin (k - 1), scaledSum y j ≠ 0 := by
  rcases hy with ⟨⟨iz, hiz⟩, ⟨io, hio⟩⟩
  have hne : iz ≠ io := fun h => by rw [h, hio] at hiz; cases hiz
  let S : Finset (Fin k) := Finset.univ.filter (fun i => y i = vBot ∨ y i = vTop)
  have hS : S.Nonempty := ⟨iz, by simp [S, hiz]⟩
  let m : Fin k := S.min' hS
  have hm_lt : m.val < k - 1 := by
    have hiz_le : m ≤ iz := Finset.min'_le S iz (by simp [S, hiz])
    have hio_le : m ≤ io := Finset.min'_le S io (by simp [S, hio])
    have : iz.val ≠ io.val := fun h => hne (Fin.ext h)
    have : iz.val < k := iz.isLt
    have : io.val < k := io.isLt
    change m.val ≤ iz.val at hiz_le
    change m.val ≤ io.val at hio_le
    omega
  have hz_pos : 0 < (zeroSet y).card := Finset.card_pos.mpr ⟨iz, by simp [zeroSet, hiz]⟩
  have ho_pos : 0 < (oneSet y).card := Finset.card_pos.mpr ⟨io, by simp [oneSet, hio]⟩
  have hm_mem : y m = vBot ∨ y m = vTop := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  refine ⟨⟨m.val, hm_lt⟩, ?_⟩
  rcases hm_mem with hmb | hmt
  · have hp1 : prefOne y (m.val + 1) = ∅ := by
      ext i
      simp only [prefOne, oneSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      intro hi hlt
      have hle : m.val ≤ i.val := Finset.min'_le S i (by simp [S, hi])
      have heq : i = m := Fin.ext (by omega)
      rw [heq, hmb] at hi; cases hi
    have hp0 : 0 < (prefZero y (m.val + 1)).card :=
      Finset.card_pos.mpr ⟨m, by simp [prefZero, zeroSet, hmb]⟩
    dsimp only [scaledSum]
    rw [hp1, Finset.card_empty]
    have h1 : (prefZero y (m.val + 1)).card ≠ 0 := Nat.pos_iff_ne_zero.mp hp0
    have h2 : (oneSet y).card ≠ 0 := Nat.pos_iff_ne_zero.mp ho_pos
    have hm_pos : 0 < (prefZero y (m.val + 1)).card * (oneSet y).card := Nat.mul_pos hp0 ho_pos
    have _ := h1; have _ := h2
    omega
  · have hp0 : prefZero y (m.val + 1) = ∅ := by
      ext i
      simp only [prefZero, zeroSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      intro hi hlt
      have hle : m.val ≤ i.val := Finset.min'_le S i (by simp [S, hi])
      have heq : i = m := Fin.ext (by omega)
      rw [heq, hmt] at hi; cases hi
    have hp1 : 0 < (prefOne y (m.val + 1)).card :=
      Finset.card_pos.mpr ⟨m, by simp [prefOne, oneSet, hmt]⟩
    dsimp only [scaledSum]
    rw [hp0, Finset.card_empty]
    have hm_pos : 0 < (prefOne y (m.val + 1)).card * (zeroSet y).card := Nat.mul_pos hp1 hz_pos
    omega

/-- The set of indices `j : Fin (k - 1)` maximizing `(scaledSum y j).natAbs` is nonempty. -/
private lemma maxIdxSet_nonempty {k : ℕ} (hk : 2 ≤ k) (y : Vertices ⟨k⟩) :
    (Finset.univ.filter (fun j : Fin (k - 1) =>
      ∀ j' : Fin (k - 1), (scaledSum y j').natAbs ≤ (scaledSum y j).natAbs)).Nonempty := by
  have hne : (Finset.univ : Finset (Fin (k - 1))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j => (scaledSum y j).natAbs) hne
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j' => hj j' (Finset.mem_univ _)⟩⟩

/-- Antipodal labeling `M_k → {±1, …, ±(k - 1)}` via maximal scaled partial sum. -/
private def mixedLabel {k : ℕ} (hk : 2 ≤ k) (y : Vertices ⟨k⟩) : ℤ :=
  let j := (Finset.univ.filter (fun j : Fin (k - 1) =>
    ∀ j' : Fin (k - 1), (scaledSum y j').natAbs ≤ (scaledSum y j).natAbs)).min'
    (maxIdxSet_nonempty hk y)
  if 0 < scaledSum y j then (j.val + 1 : ℤ) else -((j.val + 1 : ℤ))

private lemma mixedLabel_bounds {k : ℕ} (hk : 2 ≤ k) (y : Vertices ⟨k⟩) :
    1 ≤ (mixedLabel hk y).natAbs ∧ (mixedLabel hk y).natAbs ≤ k - 1 := by
  dsimp only [mixedLabel]
  set j := (Finset.univ.filter (fun j : Fin (k - 1) =>
    ∀ j' : Fin (k - 1), (scaledSum y j').natAbs ≤ (scaledSum y j).natAbs)).min'
    (maxIdxSet_nonempty hk y)
  have := j.isLt
  split_ifs <;> omega

private lemma mixedLabel_reverse {k : ℕ} (hk : 2 ≤ k) {y : Vertices ⟨k⟩} (hy : IsMixed y) :
    mixedLabel hk (reverse ⟨k⟩ y) = -mixedLabel hk y := by
  have hset : Finset.univ.filter (fun j : Fin (k - 1) =>
      ∀ j' : Fin (k - 1), (scaledSum (reverse ⟨k⟩ y) j').natAbs ≤
        (scaledSum (reverse ⟨k⟩ y) j).natAbs) =
      Finset.univ.filter (fun j : Fin (k - 1) =>
        ∀ j' : Fin (k - 1), (scaledSum y j').natAbs ≤ (scaledSum y j).natAbs) := by
    ext j; simp only [scaledSum_reverse, Int.natAbs_neg]
  dsimp only [mixedLabel]
  have hmin : (Finset.univ.filter (fun j : Fin (k - 1) =>
      ∀ j' : Fin (k - 1), (scaledSum (reverse ⟨k⟩ y) j').natAbs ≤
        (scaledSum (reverse ⟨k⟩ y) j).natAbs)).min'
        (maxIdxSet_nonempty hk (reverse ⟨k⟩ y)) =
      (Finset.univ.filter (fun j : Fin (k - 1) =>
        ∀ j' : Fin (k - 1), (scaledSum y j').natAbs ≤ (scaledSum y j).natAbs)).min'
        (maxIdxSet_nonempty hk y) := by
    simp only [hset]
  rw [hmin]
  set j := (Finset.univ.filter (fun j : Fin (k - 1) =>
    ∀ j' : Fin (k - 1), (scaledSum y j').natAbs ≤ (scaledSum y j).natAbs)).min'
    (maxIdxSet_nonempty hk y)
  have hjmax : ∀ j', (scaledSum y j').natAbs ≤ (scaledSum y j).natAbs :=
    (Finset.mem_filter.mp (Finset.min'_mem _ (maxIdxSet_nonempty hk y))).2
  obtain ⟨j₀, hj₀⟩ := exists_scaledSum_ne_zero hk hy
  have hne : scaledSum y j ≠ 0 := by
    have := hjmax j₀; omega
  rw [scaledSum_reverse]
  split_ifs <;> omega

/-- For `y ≤ y'` in `M_k`, the labels satisfy `mixedLabel hk y ≠ -mixedLabel hk y'`. -/
private lemma mixedLabel_no_comp {k : ℕ} (hk : 2 ≤ k) {y y' : Vertices ⟨k⟩}
    (hy : IsMixed y) (hy' : IsMixed y') (hle : y ≤ y') :
    mixedLabel hk y ≠ -mixedLabel hk y' := by
  have core : ∀ {a b : Vertices ⟨k⟩}, IsMixed a → IsMixed b → a ≤ b →
      ∀ j : Fin (k - 1),
        scaledSum a j < 0 → (∀ j', (scaledSum a j').natAbs ≤ (scaledSum a j).natAbs) →
        0 < scaledSum b j → (∀ j', (scaledSum b j').natAbs ≤ (scaledSum b j).natAbs) → False := by
    intro a b ha hb hab j hna hmaxa hpb hmaxb
    have hZsub : zeroSet b ⊆ zeroSet a := fun i hi => by
      simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact eq_vBot_of_le (hi ▸ hab i)
    have hOsub : oneSet a ⊆ oneSet b := fun i hi => by
      simp only [oneSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact eq_vTop_of_le (hi ▸ hab i)
    -- `zeroSet b` cannot lie entirely in `[0, j]` (since `0 < scaledSum b j`).
    let tailZb := (zeroSet b).filter (fun i => j.val + 1 ≤ i.val)
    have hZb_ne : tailZb.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have hall : prefZero b (j.val + 1) = zeroSet b := by
        ext i
        simp only [prefZero, Finset.mem_filter, and_iff_left_iff_imp]
        intro hi
        by_contra hge
        have : i ∈ tailZb := Finset.mem_filter.mpr ⟨hi, by omega⟩
        rw [hem] at this; exact Finset.notMem_empty i this
      have hle1 : (prefOne b (j.val + 1)).card ≤ (oneSet b).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hmul : (prefOne b (j.val + 1)).card * (zeroSet b).card ≤
          (zeroSet b).card * (oneSet b).card := by
        rw [Nat.mul_comm (zeroSet b).card]
        exact Nat.mul_le_mul_right _ hle1
      dsimp only [scaledSum] at hpb
      rw [hall] at hpb
      have hmul' : ((prefOne b (j.val + 1)).card * (zeroSet b).card : ℤ) ≤
          ((zeroSet b).card * (oneSet b).card : ℤ) := by exact_mod_cast hmul
      omega
    -- `oneSet a` cannot lie entirely in `[0, j]` (since `scaledSum a j < 0`).
    let tailOa := (oneSet a).filter (fun i => j.val + 1 ≤ i.val)
    have hOa_ne : tailOa.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have hall : prefOne a (j.val + 1) = oneSet a := by
        ext i
        simp only [prefOne, Finset.mem_filter, and_iff_left_iff_imp]
        intro hi
        by_contra hge
        have : i ∈ tailOa := Finset.mem_filter.mpr ⟨hi, by omega⟩
        rw [hem] at this; exact Finset.notMem_empty i this
      have hle0 : (prefZero a (j.val + 1)).card ≤ (zeroSet a).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hmul : (prefZero a (j.val + 1)).card * (oneSet a).card ≤
          (oneSet a).card * (zeroSet a).card := by
        rw [Nat.mul_comm (oneSet a).card]
        exact Nat.mul_le_mul_right _ hle0
      dsimp only [scaledSum] at hna
      rw [hall] at hna
      have hmul' : ((prefZero a (j.val + 1)).card * (oneSet a).card : ℤ) ≤
          ((oneSet a).card * (zeroSet a).card : ℤ) := by exact_mod_cast hmul
      omega
    let r₁ : Fin k := tailZb.min' hZb_ne
    let r₂ : Fin k := tailOa.min' hOa_ne
    have hr₁_mem := Finset.mem_filter.mp (Finset.min'_mem tailZb hZb_ne)
    have hr₂_mem := Finset.mem_filter.mp (Finset.min'_mem tailOa hOa_ne)
    have hr₁_Za : r₁ ∈ zeroSet a := hZsub hr₁_mem.1
    have hr₂_Ob : r₂ ∈ oneSet b := hOsub hr₂_mem.1
    have hne : r₁ ≠ r₂ := by
      intro heq
      have h1 : a r₁ = vBot := (Finset.mem_filter.mp hr₁_Za).2
      have h2 : a r₁ = vTop := heq ▸ (Finset.mem_filter.mp hr₂_mem.1).2
      rw [h1] at h2; cases h2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · -- `r₁ < r₂ < k`, so `r₁.val < k - 1`, and `scaledSum a ⟨r₁, _⟩ < scaledSum a j < 0`.
      have hr₁_lt : r₁.val < k - 1 := by
        have : r₁.val < r₂.val := hlt; have : r₂.val < k := r₂.isLt; omega
      let j' : Fin (k - 1) := ⟨r₁.val, hr₁_lt⟩
      have hOa_eq : prefOne a (r₁.val + 1) = prefOne a (j.val + 1) := by
        ext i
        simp only [prefOne, Finset.mem_filter]
        refine ⟨fun ⟨hi, hil⟩ => ⟨hi, ?_⟩, fun ⟨hi, hil⟩ => ⟨hi, by omega⟩⟩
        by_contra hge
        have : r₂.val ≤ i.val :=
          Finset.min'_le tailOa i (Finset.mem_filter.mpr ⟨hi, by omega⟩)
        have : r₁.val < r₂.val := hlt
        omega
      have hZa_ssub : prefZero a (j.val + 1) ⊂ prefZero a (r₁.val + 1) := by
        rw [Finset.ssubset_iff_of_subset
          (fun i hi => by
            simp only [prefZero, Finset.mem_filter] at hi ⊢
            exact ⟨hi.1, by omega⟩)]
        exact ⟨r₁, Finset.mem_filter.mpr ⟨hr₁_Za, by omega⟩,
          fun h => by have := (Finset.mem_filter.mp h).2; omega⟩
      have hZa_lt : (prefZero a (j.val + 1)).card < (prefZero a (r₁.val + 1)).card :=
        Finset.card_lt_card hZa_ssub
      have ho_pos : 0 < (oneSet a).card := by
        rcases ha.2 with ⟨io, hio⟩
        exact Finset.card_pos.mpr ⟨io, by simp [oneSet, hio]⟩
      have hmul_lt : ((prefZero a (j.val + 1)).card * (oneSet a).card : ℤ) <
          ((prefZero a (r₁.val + 1)).card * (oneSet a).card : ℤ) := by
        exact_mod_cast Nat.mul_lt_mul_of_pos_right hZa_lt ho_pos
      have hss_lt : scaledSum a j' < scaledSum a j := by
        dsimp only [scaledSum, j']; rw [hOa_eq]; omega
      have habs := hmaxa j'
      omega
    · -- `r₂ < r₁ < k`, so `r₂.val < k - 1`, and `scaledSum b ⟨r₂, _⟩ > scaledSum b j > 0`.
      have hr₂_lt : r₂.val < k - 1 := by
        have : r₂.val < r₁.val := hlt; have : r₁.val < k := r₁.isLt; omega
      let j' : Fin (k - 1) := ⟨r₂.val, hr₂_lt⟩
      have hZb_eq : prefZero b (r₂.val + 1) = prefZero b (j.val + 1) := by
        ext i
        simp only [prefZero, Finset.mem_filter]
        refine ⟨fun ⟨hi, hil⟩ => ⟨hi, ?_⟩, fun ⟨hi, hil⟩ => ⟨hi, by omega⟩⟩
        by_contra hge
        have : r₁.val ≤ i.val :=
          Finset.min'_le tailZb i (Finset.mem_filter.mpr ⟨hi, by omega⟩)
        have : r₂.val < r₁.val := hlt
        omega
      have hOb_ssub : prefOne b (j.val + 1) ⊂ prefOne b (r₂.val + 1) := by
        rw [Finset.ssubset_iff_of_subset
          (fun i hi => by
            simp only [prefOne, Finset.mem_filter] at hi ⊢
            exact ⟨hi.1, by omega⟩)]
        exact ⟨r₂, Finset.mem_filter.mpr ⟨hr₂_Ob, by omega⟩,
          fun h => by have := (Finset.mem_filter.mp h).2; omega⟩
      have hOb_lt : (prefOne b (j.val + 1)).card < (prefOne b (r₂.val + 1)).card :=
        Finset.card_lt_card hOb_ssub
      have hz_pos : 0 < (zeroSet b).card := by
        rcases hb.1 with ⟨iz, hiz⟩
        exact Finset.card_pos.mpr ⟨iz, by simp [zeroSet, hiz]⟩
      have hmul_lt : ((prefOne b (j.val + 1)).card * (zeroSet b).card : ℤ) <
          ((prefOne b (r₂.val + 1)).card * (zeroSet b).card : ℤ) := by
        exact_mod_cast Nat.mul_lt_mul_of_pos_right hOb_lt hz_pos
      have hss_gt : scaledSum b j < scaledSum b j' := by
        dsimp only [scaledSum, j']; rw [hZb_eq]; omega
      have habs := hmaxb j'
      omega
  intro heq
  dsimp only [mixedLabel] at heq
  set jy := (Finset.univ.filter (fun j : Fin (k - 1) =>
    ∀ j' : Fin (k - 1), (scaledSum y j').natAbs ≤ (scaledSum y j).natAbs)).min'
    (maxIdxSet_nonempty hk y)
  set jy' := (Finset.univ.filter (fun j : Fin (k - 1) =>
    ∀ j' : Fin (k - 1), (scaledSum y' j').natAbs ≤ (scaledSum y' j).natAbs)).min'
    (maxIdxSet_nonempty hk y')
  have hmaxy : ∀ j', (scaledSum y j').natAbs ≤ (scaledSum y jy).natAbs :=
    (Finset.mem_filter.mp (Finset.min'_mem _ (maxIdxSet_nonempty hk y))).2
  have hmaxy' : ∀ j', (scaledSum y' j').natAbs ≤ (scaledSum y' jy').natAbs :=
    (Finset.mem_filter.mp (Finset.min'_mem _ (maxIdxSet_nonempty hk y'))).2
  have hney : scaledSum y jy ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := exists_scaledSum_ne_zero hk hy
    have := hmaxy j₀; omega
  have hney' : scaledSum y' jy' ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := exists_scaledSum_ne_zero hk hy'
    have := hmaxy' j₀; omega
  split_ifs at heq with hy_pos hy'_pos hy'_pos
  · omega
  · have hj_eq : jy = jy' := Fin.ext (by omega)
    rw [← hj_eq] at hy'_pos hmaxy' hney'
    have hy'_neg : scaledSum y' jy < 0 := lt_of_le_of_ne (le_of_not_gt hy'_pos) hney'
    -- Reverse coordinate order `i ↦ i.rev`: preserves `≤` and negates `scaledSum` at `j.rev`.
    let rc : Vertices ⟨k⟩ → Vertices ⟨k⟩ := fun z i => z i.rev
    have hrc_mixed : ∀ {z}, IsMixed z → IsMixed (rc z) := by
      rintro z ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      exact ⟨⟨i.rev, by simpa [rc] using hi⟩, ⟨j.rev, by simpa [rc] using hj⟩⟩
    have hrc_ss : ∀ (z : Vertices ⟨k⟩) (j : Fin (k - 1)),
        scaledSum (rc z) j.rev = -scaledSum z j := fun z j => by
      have hjl : j.val < k - 1 := j.isLt
      have hcard : ∀ (v : Bool × Bool) (m : ℕ), m ≤ k →
          ((Finset.univ.filter (fun i : Fin k => rc z i = v)).filter
              (fun i => i.val < k - m)).card +
            ((Finset.univ.filter (fun i : Fin k => z i = v)).filter
              (fun i => i.val < m)).card =
            (Finset.univ.filter (fun i : Fin k => z i = v)).card := fun v m hm => by
        let S := Finset.univ.filter (fun i : Fin k => z i = v)
        have hbij : ((Finset.univ.filter (fun i : Fin k => rc z i = v)).filter
            (fun i => i.val < k - m)).card =
            (S.filter (fun i => ¬ i.val < m)).card := by
          refine Finset.card_bij (fun i _ => i.rev) ?_ ?_ ?_
          · intro i hi
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, rc, Fin.val_rev] at hi ⊢
            have : i.val < k := i.isLt
            exact ⟨hi.1, by omega⟩
          · intro i₁ _ i₂ _ h; exact Fin.rev_injective h
          · intro i hi
            refine ⟨i.rev, ?_, Fin.rev_rev i⟩
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, rc, Fin.rev_rev,
              Fin.val_rev] at hi ⊢
            have : i.val < k := i.isLt
            exact ⟨hi.1, by omega⟩
        rw [hbij, add_comm]
        exact Finset.card_filter_add_card_filter_not (s := S) (p := fun i => i.val < m)
      have hlen : j.rev.val + 1 = k - (j.val + 1) := by
        simp only [Fin.val_rev]; omega
      have h1 : (prefOne (rc z) (k - (j.val + 1))).card + (prefOne z (j.val + 1)).card =
          (oneSet z).card := hcard vTop (j.val + 1) (by omega)
      have h0 : (prefZero (rc z) (k - (j.val + 1))).card + (prefZero z (j.val + 1)).card =
          (zeroSet z).card := hcard vBot (j.val + 1) (by omega)
      have hc1 : (oneSet (rc z)).card = (oneSet z).card := by
        simpa [oneSet] using hcard vTop 0 (Nat.zero_le k)
      have hc0 : (zeroSet (rc z)).card = (zeroSet z).card := by
        simpa [zeroSet] using hcard vBot 0 (Nat.zero_le k)
      dsimp only [scaledSum]
      rw [hlen, hc0, hc1]
      have h1z : ((prefOne (rc z) (k - (j.val + 1))).card : ℤ) =
          (oneSet z).card - (prefOne z (j.val + 1)).card := by omega
      have h0z : ((prefZero (rc z) (k - (j.val + 1))).card : ℤ) =
          (zeroSet z).card - (prefZero z (j.val + 1)).card := by omega
      rw [h1z, h0z, Int.sub_mul, Int.sub_mul,
        Int.mul_comm ((zeroSet z).card : ℤ) ((oneSet z).card : ℤ)]
      omega
    exact core (hrc_mixed hy) (hrc_mixed hy') (fun i => hle i.rev) jy.rev
      (by rw [hrc_ss]; omega)
      (fun j' => by
        rw [← Fin.rev_rev j', hrc_ss, hrc_ss, Int.natAbs_neg, Int.natAbs_neg]
        exact hmaxy j'.rev)
      (by rw [hrc_ss]; omega)
      (fun j' => by
        rw [← Fin.rev_rev j', hrc_ss, hrc_ss, Int.natAbs_neg, Int.natAbs_neg]
        exact hmaxy' j'.rev)
  · have hj_eq : jy = jy' := Fin.ext (by omega)
    rw [← hj_eq] at hy'_pos hmaxy'
    exact core hy hy' hle jy (by omega) hmaxy hy'_pos hmaxy'
  · omega

/-- Embedding `Sign3 ↪ Bool × Bool` sending `-1 ↦ 00`, `0 ↦ 01`, `+1 ↦ 11`. -/
private def sign3ToVert : Sign3 → Bool × Bool
  | .neg => vBot
  | .zero => vMid0
  | .pos => vTop

private lemma sign3ToVert_mono {a b : Sign3} (h : a ≤ b) : sign3ToVert a ≤ sign3ToVert b := by
  change a.toInt ≤ b.toInt at h
  cases a <;> cases b <;> first
    | exact le_refl _
    | (exfalso; dsimp only [Sign3.toInt] at h; omega)
    | exact ⟨Bool.false_le _, Bool.false_le _⟩
    | exact ⟨Bool.false_le _, le_refl _⟩

private lemma sign3ToVert_neg (a : Sign3) :
    sign3ToVert a.negOp = (!(sign3ToVert a).2, !(sign3ToVert a).1) := by
  cases a <;> rfl

/-- Dimension obstruction: for `k ≥ 2`, there is no `CubeMap ⟨k + 1⟩ ⟨k⟩` mapping mixed
vertices to mixed vertices. -/
private theorem no_mixed_cubeMap {k : ℕ} (hk : 2 ≤ k) (φ : (⟨k + 1⟩ : Cube) ⟶ ⟨k⟩)
    (hmix : ∀ x : Vertices ⟨k + 1⟩, IsMixed x → IsMixed (φ.map x)) : False := by
  classical
  let emb : (Fin (k + 1) → Sign3) → Vertices ⟨k + 1⟩ := fun x i => sign3ToVert (x i)
  let F : (Fin (k + 1) → Sign3) → ℤ := fun x =>
    if (∃ i, x i = .neg) ∧ (∃ j, x j = .pos) then
      mixedLabel hk (φ.map (emb x))
    else if ∃ i, x i = .neg then -(k : ℤ)
    else (k : ℤ)
  have hsmix : ∀ {x : Fin (k + 1) → Sign3},
      (∃ i, x i = .neg) ∧ (∃ j, x j = .pos) → IsMixed (emb x) := by
    rintro x ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨⟨i, by simp [emb, hi, sign3ToVert]⟩, ⟨j, by simp [emb, hj, sign3ToVert]⟩⟩
  refine no_antipodal_labeling k F ?_ ?_ ?_
  · intro x _
    dsimp only [F]
    split_ifs
    · have hb := mixedLabel_bounds hk (φ.map (emb x))
      exact ⟨hb.1, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  · intro x ⟨i₀, hi₀⟩
    let nx : Fin (k + 1) → Sign3 := fun i => (x i).negOp
    have hneg_iff : (∃ i, nx i = .neg) ↔ (∃ i, x i = .pos) :=
      exists_congr fun i => by dsimp only [nx]; cases x i <;> simp [Sign3.negOp]
    have hpos_iff : (∃ i, nx i = .pos) ↔ (∃ i, x i = .neg) :=
      exists_congr fun i => by dsimp only [nx]; cases x i <;> simp [Sign3.negOp]
    have hemb : emb nx = reverse ⟨k + 1⟩ (emb x) := funext fun i => sign3ToVert_neg (x i)
    change F nx = -F x
    by_cases hxn : ∃ i, x i = .neg
    · by_cases hxp : ∃ j, x j = .pos
      · have h1 : (∃ i, nx i = .neg) ∧ (∃ j, nx j = .pos) :=
          ⟨hneg_iff.mpr hxp, hpos_iff.mpr hxn⟩
        simp only [F, h1, hxn, hxp, and_self, ↓reduceIte, hemb, φ.respects]
        exact mixedLabel_reverse hk (hmix _ (hsmix ⟨hxn, hxp⟩))
      · have h1 : ¬ (∃ i, nx i = .neg) := mt hneg_iff.mp hxp
        simp [F, hxn, hxp, h1]
    · have hxp : ∃ j, x j = .pos := by
        cases h : x i₀
        · exact absurd ⟨i₀, h⟩ hxn
        · exact absurd h hi₀
        · exact ⟨i₀, h⟩
      have h1 : ∃ i, nx i = .neg := hneg_iff.mpr hxp
      have h2 : ¬ (∃ j, nx j = .pos) := mt hpos_iff.mp hxn
      simp [F, hxn, h1, h2]
  · intro x y hxy ⟨i₀, hi_eq, hi_nz⟩
    by_cases hxm : (∃ i, x i = .neg) ∧ (∃ j, x j = .pos)
    · by_cases hym : (∃ i, y i = .neg) ∧ (∃ j, y j = .pos)
      · simp only [F, hxm, hym, ↓reduceIte]
        have hemb_le : emb x ≤ emb y := fun i => sign3ToVert_mono (hxy i)
        exact mixedLabel_no_comp hk (hmix _ (hsmix hxm)) (hmix _ (hsmix hym))
          (φ.map.monotone hemb_le)
      · have hbx := (mixedLabel_bounds hk (φ.map (emb x))).2
        have hfy : (F y).natAbs = k := by
          simp only [F, hym, ↓reduceIte]; split_ifs <;> simp
        intro heq
        have habs : (F x).natAbs = k := by rw [heq, Int.natAbs_neg, hfy]
        have hfx : F x = mixedLabel hk (φ.map (emb x)) := if_pos hxm
        rw [hfx] at habs; omega
    · by_cases hym : (∃ i, y i = .neg) ∧ (∃ j, y j = .pos)
      · have hby := (mixedLabel_bounds hk (φ.map (emb y))).2
        have hfx : (F x).natAbs = k := by
          dsimp only [F]; rw [if_neg hxm]; split_ifs <;> simp
        intro heq
        have habs : (F y).natAbs = k := by rw [← Int.natAbs_neg, ← heq, hfx]
        have hfy : F y = mixedLabel hk (φ.map (emb y)) := if_pos hym
        rw [hfy] at habs; omega
      · cases h : x i₀
        · have hxn : ∃ i, x i = .neg := ⟨i₀, h⟩
          have hyn : ∃ i, y i = .neg := ⟨i₀, hi_eq.symm.trans h⟩
          have hfx : F x = -(k : ℤ) := by dsimp only [F]; rw [if_neg hxm, if_pos hxn]
          have hfy : F y = -(k : ℤ) := by dsimp only [F]; rw [if_neg hym, if_pos hyn]
          rw [hfx, hfy]; omega
        · exact absurd h hi_nz
        · have hxp : ¬ (∃ i, x i = .neg) := fun hn => hxm ⟨hn, ⟨i₀, h⟩⟩
          have hyp : ¬ (∃ i, y i = .neg) := fun hn => hym ⟨hn, ⟨i₀, hi_eq.symm.trans h⟩⟩
          have hfx : F x = (k : ℤ) := by dsimp only [F]; rw [if_neg hxm, if_neg hxp]
          have hfy : F y = (k : ℤ) := by dsimp only [F]; rw [if_neg hym, if_neg hyp]
          rw [hfx, hfy]; omega

end MixedCubes

/-! ### Part 4: The 5-element De Morgan pentagon `P₅` and non-factorization -/

section Pentagon

private def p5Bot : Vertices ⟨2⟩ := ![vBot, vBot]
private def p5A : Vertices ⟨2⟩ := ![vBot, vMid0]
private def p5B : Vertices ⟨2⟩ := ![vTop, vMid0]
private def p5M : Vertices ⟨2⟩ := ![vMid0, vMid1]
private def p5Top : Vertices ⟨2⟩ := ![vTop, vTop]

private def IsP5 (y : Vertices ⟨2⟩) : Prop :=
  y = p5Bot ∨ y = p5A ∨ y = p5B ∨ y = p5M ∨ y = p5Top

private lemma bool_or_mono {a b c d : Bool} (h1 : a ≤ c) (h2 : b ≤ d) : (a || b) ≤ (c || d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | exact le_refl _ | exact h1 | exact h2

private lemma bool_and_mono {a b c d : Bool} (h1 : a ≤ c) (h2 : b ≤ d) : (a && b) ≤ (c && d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | exact le_refl _ | exact h1 | exact h2

/-- First defining morphism `fMap : ⟨2⟩ ⟶ ⟨2⟩` cutting out the De Morgan pentagon `P₅`. -/
def fMap : (⟨2⟩ : Cube) ⟶ ⟨2⟩ where
  map :=
    { toFun := fun y =>
        ![((y 0).1 || (y 1).1, (y 0).2 && (y 1).2),
          ((y 1).1 && (y 1).2, (y 1).1 || (y 1).2)]
      monotone' := fun x y h i => by
        rcases i with ⟨_ | _ | m, hm⟩
        · exact ⟨bool_or_mono (h 0).1 (h 1).1, bool_and_mono (h 0).2 (h 1).2⟩
        · exact ⟨bool_and_mono (h 1).1 (h 1).2, bool_or_mono (h 1).1 (h 1).2⟩
        · change m + 2 < 2 at hm; omega }
  respects := fun y => funext fun ⟨i, hi⟩ => by
    rcases i with _ | _ | m
    · change ((!(y 0).2 || !(y 1).2), (!(y 0).1 && !(y 1).1)) =
        (!((y 0).2 && (y 1).2), !((y 0).1 || (y 1).1))
      cases (y 0).1 <;> cases (y 0).2 <;> cases (y 1).1 <;> cases (y 1).2 <;> rfl
    · change ((!(y 1).2 && !(y 1).1), (!(y 1).2 || !(y 1).1)) =
        (!((y 1).1 || (y 1).2), !((y 1).1 && (y 1).2))
      cases (y 1).1 <;> cases (y 1).2 <;> rfl
    · change m + 2 < 2 at hi; omega

/-- Second defining morphism `gMap : ⟨2⟩ ⟶ ⟨2⟩` cutting out the De Morgan pentagon `P₅`. -/
def gMap : (⟨2⟩ : Cube) ⟶ ⟨2⟩ where
  map :=
    { toFun := fun y =>
        ![((y 0).2, (y 0).1),
          ((y 0).1 && (y 1).1, (y 0).2 || (y 1).2)]
      monotone' := fun x y h i => by
        rcases i with ⟨_ | _ | m, hm⟩
        · exact ⟨(h 0).2, (h 0).1⟩
        · exact ⟨bool_and_mono (h 0).1 (h 1).1, bool_or_mono (h 0).2 (h 1).2⟩
        · change m + 2 < 2 at hm; omega }
  respects := fun y => funext fun ⟨i, hi⟩ => by
    rcases i with _ | _ | m
    · rfl
    · change ((!(y 0).2 && !(y 1).2), (!(y 0).1 || !(y 1).1)) =
        (!((y 0).2 || (y 1).2), !((y 0).1 && (y 1).1))
      cases (y 0).1 <;> cases (y 0).2 <;> cases (y 1).1 <;> cases (y 1).2 <;> rfl
    · change m + 2 < 2 at hi; omega

private lemma vert2_ext {u v : Vertices ⟨2⟩} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v :=
  funext fun ⟨i, hi⟩ => by
    rcases i with _ | _ | m
    · exact h0
    · exact h1
    · change m + 2 < 2 at hi; omega

private lemma vert2_ext_iff {u v : Vertices ⟨2⟩} : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 :=
  ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ => vert2_ext h0 h1⟩

private lemma fMap_eq_gMap_iff (y : Vertices ⟨2⟩) :
    fMap.map y = gMap.map y ↔ IsP5 y := by
  simp only [IsP5, vert2_ext_iff]
  change (((y 0).1 || (y 1).1, (y 0).2 && (y 1).2) = ((y 0).2, (y 0).1) ∧
      ((y 1).1 && (y 1).2, (y 1).1 || (y 1).2) = ((y 0).1 && (y 1).1, (y 0).2 || (y 1).2)) ↔
    (y 0 = vBot ∧ y 1 = vBot) ∨ (y 0 = vBot ∧ y 1 = vMid0) ∨
      (y 0 = vTop ∧ y 1 = vMid0) ∨ (y 0 = vMid0 ∧ y 1 = vMid1) ∨ (y 0 = vTop ∧ y 1 = vTop)
  generalize y 0 = a; generalize y 1 = b
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;>
    simp [vBot, vMid0, vMid1, vTop]

/-- Any `r : ⟨k⟩ ⟶ ⟨2⟩` with image in `P₅` sends only mixed vertices to `{p5A, p5B}`. -/
private lemma isMixed_of_map_eq_p5AB {k : ℕ} {r : (⟨k⟩ : Cube) ⟶ ⟨2⟩}
    (hr : r ≫ fMap = r ≫ gMap) {y : Vertices ⟨k⟩} (hy : r.map y = p5A ∨ r.map y = p5B) :
    IsMixed y := by
  have hP5 : ∀ z, IsP5 (r.map z) := fun z =>
    (fMap_eq_gMap_iff (r.map z)).mp (congrArg (fun q : (⟨k⟩ : Cube) ⟶ ⟨2⟩ => q.map z) hr)
  have hasTop : ∀ {z : Vertices ⟨k⟩}, r.map z = p5A ∨ r.map z = p5B → ∃ j, z j = vTop := by
    intro z hz
    by_contra hno
    push Not at hno
    let u : Vertices ⟨k⟩ := fun j => if z j = vBot then vMid0 else z j
    have hzu : z ≤ u := fun j => by
      dsimp only [u]; split_ifs with h
      · rw [h]; exact ⟨Bool.false_le _, Bool.false_le _⟩
      · exact le_refl _
    have hfix : reverse ⟨k⟩ u = u := by
      refine funext fun j => ?_
      have hnt : z j ≠ vTop := hno j
      change (!(u j).2, !(u j).1) = u j
      dsimp only [u]
      generalize z j = w at hnt ⊢
      rcases w with ⟨_ | _, _ | _⟩ <;> simp_all [vBot, vMid0, vTop]
    have hrfix : reverse ⟨2⟩ (r.map u) = r.map u := by rw [← r.respects, hfix]
    have hru : r.map u = p5M := by
      rcases hP5 u with h | h | h | h | h
      · exfalso; have := congrArg (fun w => (w 0).1) hrfix; simp [h, p5Bot, vBot, reverse] at this
      · exfalso; have := congrArg (fun w => (w 0).1) hrfix; simp [h, p5A, vBot, reverse] at this
      · exfalso; have := congrArg (fun w => (w 0).1) hrfix; simp [h, p5B, vTop, reverse] at this
      · exact h
      · exfalso; have := congrArg (fun w => (w 0).1) hrfix; simp [h, p5Top, vTop, reverse] at this
    have hle : r.map z ≤ p5M := hru ▸ r.map.monotone hzu
    rcases hz with h | h
    · have : true ≤ false := by simpa [h, p5A, p5M, vMid0, vMid1] using (hle 1).2
      exact absurd this (by simp)
    · have : true ≤ false := by simpa [h, p5B, p5M, vMid0, vMid1] using (hle 1).2
      exact absurd this (by simp)
  refine ⟨?_, hasTop hy⟩
  have hrev_ab : r.map (reverse ⟨k⟩ y) = p5A ∨ r.map (reverse ⟨k⟩ y) = p5B := by
    rw [r.respects]
    rcases hy with h | h
    · right; rw [h]; exact vert2_ext rfl rfl
    · left; rw [h]; exact vert2_ext rfl rfl
  obtain ⟨i, hi⟩ := hasTop hrev_ab
  refine ⟨i, ?_⟩
  simp only [reverse] at hi
  rcases h : y i with ⟨_ | _, _ | _⟩ <;> simp_all [vTop, vBot]

private lemma vert2_le_iff {u v : Vertices ⟨2⟩} : u ≤ v ↔ u 0 ≤ v 0 ∧ u 1 ≤ v 1 :=
  ⟨fun h => ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ ⟨i, hi⟩ => by
    rcases i with _ | _ | m; exacts [h0, h1, by change m + 2 < 2 at hi; omega]⟩

private def extSet {n : ℕ} (x : Vertices ⟨n⟩) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => x i = vBot ∨ x i = vTop)

private lemma extSet_nonempty {n : ℕ} {x : Vertices ⟨n⟩} (hx : IsMixed x) :
    (extSet x).Nonempty := by
  rcases hx.1 with ⟨i, hi⟩; exact ⟨i, by simp [extSet, hi]⟩

private noncomputable def firstExtFn (n : ℕ) (x : Vertices ⟨n⟩) : Vertices ⟨2⟩ :=
  open scoped Classical in
  if h : IsMixed x then
    if x ((extSet x).min' (extSet_nonempty h)) = vBot then p5A else p5B
  else if ∃ i, x i = vBot then p5Bot
  else if ∃ j, x j = vTop then p5Top
  else p5M

/-- The first-extremal De Morgan cube morphism `firstExtMap n : ⟨n⟩ ⟶ ⟨2⟩` taking values in `P₅`
and sending all mixed vertices to `{p5A, p5B}`. -/
private noncomputable def firstExtMap (n : ℕ) : (⟨n⟩ : Cube) ⟶ ⟨2⟩ where
  map :=
    { toFun := firstExtFn n
      monotone' := by
        classical
        have bot_le : ∀ w, IsP5 w → p5Bot ≤ w := by
          rintro _ (rfl | rfl | rfl | rfl | rfl) <;>
            exact vert2_le_iff.mpr ⟨⟨Bool.false_le _, Bool.false_le _⟩,
              ⟨Bool.false_le _, Bool.false_le _⟩⟩
        have le_top : ∀ w, IsP5 w → w ≤ p5Top := by
          rintro _ (rfl | rfl | rfl | rfl | rfl) <;>
            exact vert2_le_iff.mpr ⟨⟨Bool.le_true _, Bool.le_true _⟩,
              ⟨Bool.le_true _, Bool.le_true _⟩⟩
        have ha_le_b : p5A ≤ p5B :=
          vert2_le_iff.mpr ⟨⟨Bool.false_le _, Bool.false_le _⟩, le_refl _⟩
        intro x y hxy
        have htop_imp : ∀ j, x j = vTop → y j = vTop := fun j hj =>
          eq_vTop_of_le (hj ▸ hxy j)
        have hbot_imp : ∀ i, y i = vBot → x i = vBot := fun i hi =>
          eq_vBot_of_le (hi ▸ hxy i)
        dsimp only [firstExtFn]
        by_cases hmx : IsMixed x
        · rw [dif_pos hmx]
          by_cases hmy : IsMixed y
          · rw [dif_pos hmy]
            split_ifs with hx0 hy0 hy0
            · exact le_refl _
            · exact ha_le_b
            · exfalso
              let ix := (extSet x).min' (extSet_nonempty hmx)
              let iy := (extSet y).min' (extSet_nonempty hmy)
              have hix_top : x ix = vTop := by
                rcases (Finset.mem_filter.mp
                  (Finset.min'_mem (extSet x) (extSet_nonempty hmx))).2 with h | h
                · exact absurd h hx0
                · exact h
              have hiy_le : iy ≤ ix :=
                Finset.min'_le (extSet y) ix (by simp [extSet, htop_imp ix hix_top])
              have hix_le : ix ≤ iy :=
                Finset.min'_le (extSet x) iy (by simp [extSet, hbot_imp iy hy0])
              have heq : ix = iy := le_antisymm hix_le hiy_le
              have := hbot_imp iy hy0
              rw [← heq, hix_top] at this; cases this
            · exact le_refl _
          · have hyt : ∃ j, y j = vTop := by
              rcases hmx.2 with ⟨j, hj⟩; exact ⟨j, htop_imp j hj⟩
            have hyb : ¬ (∃ i, y i = vBot) := fun hb => hmy ⟨hb, hyt⟩
            rw [dif_neg hmy, if_neg hyb, if_pos hyt]
            split_ifs
            · exact le_top p5A (Or.inr (Or.inl rfl))
            · exact le_top p5B (Or.inr (Or.inr (Or.inl rfl)))
        · rw [dif_neg hmx]
          by_cases hxb : ∃ i, x i = vBot
          · rw [if_pos hxb]
            apply bot_le
            split_ifs <;> simp [IsP5]
          · rw [if_neg hxb]
            have hyb : ¬ (∃ i, y i = vBot) := fun ⟨i, hi⟩ => hxb ⟨i, hbot_imp i hi⟩
            have hmy : ¬ IsMixed y := fun hm => hyb hm.1
            rw [dif_neg hmy, if_neg hyb]
            by_cases hxt : ∃ j, x j = vTop
            · have hyt : ∃ j, y j = vTop := by
                rcases hxt with ⟨j, hj⟩; exact ⟨j, htop_imp j hj⟩
              rw [if_pos hxt, if_pos hyt]
            · rw [if_neg hxt]
              split_ifs
              · exact le_top p5M (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · exact le_refl _ }
  respects := by
    classical
    intro x
    have hbot_rev : ∀ i, reverse ⟨n⟩ x i = vBot ↔ x i = vTop := fun i => by
      change (!(x i).2, !(x i).1) = vBot ↔ x i = vTop
      rcases x i with ⟨_ | _, _ | _⟩ <;> simp [vBot, vTop]
    have htop_rev : ∀ i, reverse ⟨n⟩ x i = vTop ↔ x i = vBot := fun i => by
      change (!(x i).2, !(x i).1) = vTop ↔ x i = vBot
      rcases x i with ⟨_ | _, _ | _⟩ <;> simp [vBot, vTop]
    have hmix_rev : IsMixed (reverse ⟨n⟩ x) ↔ IsMixed x :=
      ⟨fun h => by simpa [IsMixed, hbot_rev, htop_rev] using And.symm h, isMixed_reverse⟩
    have hrA : reverse ⟨2⟩ p5A = p5B := vert2_ext rfl rfl
    have hrB : reverse ⟨2⟩ p5B = p5A := vert2_ext rfl rfl
    have hrBot : reverse ⟨2⟩ p5Bot = p5Top := vert2_ext rfl rfl
    have hrTop : reverse ⟨2⟩ p5Top = p5Bot := vert2_ext rfl rfl
    have hrM : reverse ⟨2⟩ p5M = p5M := vert2_ext rfl rfl
    change firstExtFn n (reverse ⟨n⟩ x) = reverse ⟨2⟩ (firstExtFn n x)
    dsimp only [firstExtFn]
    by_cases hmx : IsMixed x
    · have hmrx : IsMixed (reverse ⟨n⟩ x) := hmix_rev.mpr hmx
      have hset : extSet (reverse ⟨n⟩ x) = extSet x := by
        ext i; simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and, hbot_rev,
          htop_rev, or_comm]
      have hmin : (extSet (reverse ⟨n⟩ x)).min' (extSet_nonempty hmrx) =
          (extSet x).min' (extSet_nonempty hmx) := by
        congr 1
      have h1 : (if h : IsMixed (reverse ⟨n⟩ x) then
          if reverse ⟨n⟩ x ((extSet (reverse ⟨n⟩ x)).min' (extSet_nonempty h)) = vBot
            then p5A else p5B
          else if ∃ i, reverse ⟨n⟩ x i = vBot then p5Bot
          else if ∃ j, reverse ⟨n⟩ x j = vTop then p5Top else p5M) =
          if reverse ⟨n⟩ x ((extSet (reverse ⟨n⟩ x)).min' (extSet_nonempty hmrx)) = vBot
            then p5A else p5B := dif_pos hmrx
      have h2 : (if h : IsMixed x then
          if x ((extSet x).min' (extSet_nonempty h)) = vBot then p5A else p5B
          else if ∃ i, x i = vBot then p5Bot
          else if ∃ j, x j = vTop then p5Top else p5M) =
          if x ((extSet x).min' (extSet_nonempty hmx)) = vBot then p5A else p5B := dif_pos hmx
      refine (h1.trans ?_).trans (congrArg (reverse ⟨2⟩) h2.symm)
      rw [hmin]
      rcases (Finset.mem_filter.mp
        (Finset.min'_mem (extSet x) (extSet_nonempty hmx))).2 with h | h
      · have hnt : reverse ⟨n⟩ x ((extSet x).min' (extSet_nonempty hmx)) ≠ vBot := fun h' => by
          rw [(hbot_rev _).mp h'] at h; cases h
        rw [if_neg hnt, if_pos h, hrA]
      · have hnb : x ((extSet x).min' (extSet_nonempty hmx)) ≠ vBot := by rw [h]; simp [vBot, vTop]
        have hrb : reverse ⟨n⟩ x ((extSet x).min' (extSet_nonempty hmx)) = vBot :=
          (hbot_rev _).mpr h
        rw [if_pos hrb, if_neg hnb, hrB]
    · have hmrx : ¬ IsMixed (reverse ⟨n⟩ x) := mt hmix_rev.mp hmx
      convert_to (if ∃ i, reverse ⟨n⟩ x i = vBot then p5Bot
          else if ∃ j, reverse ⟨n⟩ x j = vTop then p5Top else p5M) =
        reverse ⟨2⟩ (if ∃ i, x i = vBot then p5Bot else if ∃ j, x j = vTop then p5Top else p5M)
      · exact dif_neg hmrx
      · exact congrArg (reverse ⟨2⟩) (dif_neg hmx)
      simp only [hbot_rev, htop_rev]
      by_cases hxb : ∃ i, x i = vBot
      · have hxt : ¬ (∃ j, x j = vTop) := fun ht => hmx ⟨hxb, ht⟩
        rw [if_neg hxt, if_pos hxb, if_pos hxb, hrBot]
      · by_cases hxt : ∃ j, x j = vTop
        · rw [if_pos hxt, if_neg hxb, if_pos hxt, hrTop]
        · rw [if_neg hxt, if_neg hxb, if_neg hxb, if_neg hxt, hrM]

private lemma firstExtMap_comp (n : ℕ) :
    firstExtMap n ≫ fMap = firstExtMap n ≫ gMap := by
  suffices ∀ x, fMap.map (firstExtFn n x) = gMap.map (firstExtFn n x) by
    have hmk : ∀ (p q : CubeMap ⟨n⟩ ⟨2⟩), (∀ x, p.map x = q.map x) → p = q := by
      rintro ⟨pm, _⟩ ⟨qm, _⟩ hpq; cases DFunLike.ext pm qm hpq; rfl
    exact hmk (firstExtMap n ≫ fMap) (firstExtMap n ≫ gMap) this
  intro x
  rw [fMap_eq_gMap_iff]
  classical
  dsimp only [firstExtFn]
  by_cases hm : IsMixed x
  · convert_to IsP5 (if x ((extSet x).min' (extSet_nonempty hm)) = vBot then p5A else p5B)
    · exact dif_pos hm
    split_ifs <;> simp [IsP5]
  · convert_to IsP5 (if ∃ i, x i = vBot then p5Bot else if ∃ j, x j = vTop then p5Top else p5M)
    · exact dif_neg hm
    split_ifs <;> simp [IsP5]

private lemma firstExtMap_mixed {n : ℕ} {x : Vertices ⟨n⟩} (hx : IsMixed x) :
    (firstExtMap n).map x = p5A ∨ (firstExtMap n).map x = p5B := by
  classical
  change firstExtFn n x = p5A ∨ firstExtFn n x = p5B
  dsimp only [firstExtFn]
  have h : (if h : IsMixed x then
      if x ((extSet x).min' (extSet_nonempty h)) = vBot then p5A else p5B
      else if ∃ i, x i = vBot then p5Bot
      else if ∃ j, x j = vTop then p5Top else p5M) =
      if x ((extSet x).min' (extSet_nonempty hx)) = vBot then p5A else p5B := dif_pos hx
  rw [h]
  split_ifs <;> simp

/-- Inclusion `⟨m⟩ ⟶ ⟨n⟩` for `m ≤ n` padding extra coordinates with `(false, true)`. -/
private def padMidMap {m n : ℕ} (_ : m ≤ n) : (⟨m⟩ : Cube) ⟶ ⟨n⟩ where
  map :=
    { toFun := fun x i => if h : i.val < m then x ⟨i.val, h⟩ else vMid0
      monotone' := fun x y hxy i => by
        dsimp only; split_ifs with h
        · exact hxy ⟨i.val, h⟩
        · exact le_refl _ }
  respects := fun x => by
    refine funext fun i => ?_
    by_cases h : i.val < m
    · change (if h' : i.val < m then (!(x ⟨i.val, h'⟩).2, !(x ⟨i.val, h'⟩).1) else vMid0) =
        (!(if h' : i.val < m then x ⟨i.val, h'⟩ else vMid0).2,
         !(if h' : i.val < m then x ⟨i.val, h'⟩ else vMid0).1)
      rw [dif_pos h, dif_pos h]
    · change (if h' : i.val < m then (!(x ⟨i.val, h'⟩).2, !(x ⟨i.val, h'⟩).1) else vMid0) =
        (!(if h' : i.val < m then x ⟨i.val, h'⟩ else vMid0).2,
         !(if h' : i.val < m then x ⟨i.val, h'⟩ else vMid0).1)
      rw [dif_neg h, dif_neg h]; rfl

/-- `firstExtMap n` cannot factor through any `r : ⟨k⟩ ⟶ ⟨2⟩` equalizing `fMap, gMap` when
`2 ≤ n` and `k < n`. -/
private theorem no_factor_firstExtMap {n k : ℕ} (hn : 2 ≤ n) (hkn : k < n)
    (φ : (⟨n⟩ : Cube) ⟶ ⟨k⟩) (r : (⟨k⟩ : Cube) ⟶ ⟨2⟩)
    (hr : r ≫ fMap = r ≫ gMap) (hfac : φ ≫ r = firstExtMap n) : False := by
  have hmix : ∀ x : Vertices ⟨n⟩, IsMixed x → IsMixed (φ.map x) := fun x hx => by
    have heq : r.map (φ.map x) = (firstExtMap n).map x :=
      congrArg (fun q : (⟨n⟩ : Cube) ⟶ ⟨2⟩ => q.map x) hfac
    exact isMixed_of_map_eq_p5AB hr (heq ▸ firstExtMap_mixed hx)
  by_cases hk2 : 2 ≤ k
  · let ψ : (⟨k + 1⟩ : Cube) ⟶ ⟨k⟩ := padMidMap hkn ≫ φ
    refine no_mixed_cubeMap hk2 ψ fun x ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => hmix _ ?_
    have hil : i.val < k + 1 := i.isLt
    have hjl : j.val < k + 1 := j.isLt
    refine ⟨⟨⟨i.val, show i.val < n by omega⟩, ?_⟩, ⟨⟨j.val, show j.val < n by omega⟩, ?_⟩⟩
    · change (if h : i.val < k + 1 then x ⟨i.val, h⟩ else vMid0) = vBot
      rw [dif_pos hil]; exact hi
    · change (if h : j.val < k + 1 then x ⟨j.val, h⟩ else vMid0) = vTop
      rw [dif_pos hjl]; exact hj
  · let x₀ : Vertices ⟨n⟩ := fun i => if i.val = 0 then vBot else vTop
    have hx₀ : IsMixed x₀ :=
      ⟨⟨⟨0, show 0 < n by omega⟩, rfl⟩, ⟨⟨1, show 1 < n by omega⟩, rfl⟩⟩
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hmix x₀ hx₀
    have hil : i.val < k := i.isLt
    have hjl : j.val < k := j.isLt
    have : i = j := Fin.ext (by omega)
    rw [this, hj] at hi; cases hi

end Pentagon

/-! ### Part 5: Finitely presentable De Morgan cubical sets `X`, `Y` and main disproof -/

section Presheaves

private lemma cubeMap_ext {a b : Cube} {f g : a ⟶ b} (h : ∀ x, f.map x = g.map x) : f = g := by
  have hmk : ∀ (p q : CubeMap a b), (∀ x, p.map x = q.map x) → p = q := by
    rintro ⟨pm, _⟩ ⟨qm, _⟩ hpq; cases DFunLike.ext pm qm hpq; rfl
  exact hmk f g h

/-- Filtered colimit characterization in `Type 0`: if a cocone is jointly surjective and locally
identifies equal images, then it is a colimit cocone. -/
private lemma isColimit_types_of_filtered {J : Type} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ Type} (c : Cocone F)
    (hsurj : ∀ y : c.pt, ∃ (j : J) (x : F.obj j), c.ι.app j x = y)
    (hinj : ∀ {j₁ j₂ : J} (x₁ : F.obj j₁) (x₂ : F.obj j₂),
      c.ι.app j₁ x₁ = c.ι.app j₂ x₂ →
        ∃ (k : J) (u₁ : j₁ ⟶ k) (u₂ : j₂ ⟶ k), F.map u₁ x₁ = F.map u₂ x₂) :
    Nonempty (IsColimit c) := by
  rw [Types.isColimit_iff_coconeTypesIsColimit]
  refine ⟨fun q₁ q₂ => ?_, fun y => ?_⟩
  · refine Quot.inductionOn q₁ fun ⟨j₁, x₁⟩ => Quot.inductionOn q₂ fun ⟨j₂, x₂⟩ h => ?_
    obtain ⟨k, u₁, u₂, hu⟩ := hinj x₁ x₂ h
    have e1 : (Quot.mk (Functor.ColimitTypeRel F) ⟨j₁, x₁⟩) = Quot.mk _ ⟨k, F.map u₁ x₁⟩ :=
      Quot.sound ⟨u₁, rfl⟩
    have e2 : (Quot.mk (Functor.ColimitTypeRel F) ⟨j₂, x₂⟩) = Quot.mk _ ⟨k, F.map u₂ x₂⟩ :=
      Quot.sound ⟨u₂, rfl⟩
    rw [e1, e2, hu]
  · obtain ⟨j, x, hx⟩ := hsurj y
    exact ⟨Quot.mk _ ⟨j, x⟩, hx⟩

/-- Every representable De Morgan cubical set is finitely presentable. -/
private lemma isFinitelyPresentable_yoneda (c : Cube) :
    IsFinitelyPresentable.{0} (yoneda.obj c) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  let e : coyoneda.obj (op (yoneda.obj c)) ≅ (evaluation Cubeᵒᵖ Type).obj (op c) :=
    NatIso.ofComponents (fun _ => yonedaEquiv.toIso) (by
      intro _ _ _
      ext f
      rfl)
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso e.symm⟩

/-- Pointwise `Sum` of two cubical sets (their binary coproduct). -/
def sumPresheaf (A B : CubicalSet) : CubicalSet where
  obj u := A.obj u ⊕ B.obj u
  map φ := TypeCat.ofHom (Sum.map (A.map φ) (B.map φ))
  map_id _ := by ext (_ | _) <;> simp
  map_comp _ _ := by ext (_ | _) <;> simp

private lemma isFinitelyPresentable_sumPresheaf {A B : CubicalSet}
    (hA : IsFinitelyPresentable.{0} A) (hB : IsFinitelyPresentable.{0} B) :
    IsFinitelyPresentable.{0} (sumPresheaf A B) := by
  have : IsFinitelyPresentable.{0} A := hA
  have : IsFinitelyPresentable.{0} B := hB
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  refine ⟨fun J _ _ => ⟨fun {D} => ⟨fun {coc} hcoc => ?_⟩⟩⟩
  let inl : A ⟶ sumPresheaf A B := { app := fun _ => TypeCat.ofHom Sum.inl }
  let inr : B ⟶ sumPresheaf A B := { app := fun _ => TypeCat.ofHom Sum.inr }
  refine isColimit_types_of_filtered _ (fun f => ?_) (fun {j₁ j₂} f₁ f₂ hf => ?_)
  · obtain ⟨jA, gA, hgA⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hcoc (inl ≫ f)
    obtain ⟨jB, gB, hgB⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hcoc (inr ≫ f)
    let j := IsFiltered.max jA jB
    let uA : jA ⟶ j := IsFiltered.leftToMax jA jB
    let uB : jB ⟶ j := IsFiltered.rightToMax jA jB
    let g : sumPresheaf A B ⟶ D.obj j :=
      { app := fun c => TypeCat.ofHom (Sum.elim ((gA ≫ D.map uA).app c) ((gB ≫ D.map uB).app c))
        naturality := fun _ _ φ => by
          ext (_ | _)
          · exact ConcreteCategory.congr_hom ((gA ≫ D.map uA).naturality φ) _
          · exact ConcreteCategory.congr_hom ((gB ≫ D.map uB).naturality φ) _ }
    refine ⟨j, g, ?_⟩
    change g ≫ coc.ι.app j = f
    ext c (x | x)
    · have := ConcreteCategory.congr_hom (NatTrans.congr_app hgA c) x
      rw [← coc.w uA] at this; exact this
    · have := ConcreteCategory.congr_hom (NatTrans.congr_app hgB c) x
      rw [← coc.w uB] at this; exact this
  · have hf' : f₁ ≫ coc.ι.app j₁ = f₂ ≫ coc.ι.app j₂ := hf
    obtain ⟨kA, uA, vA, hAv⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hcoc
      (inl ≫ f₁) (inl ≫ f₂) (by rw [Category.assoc, hf', Category.assoc])
    obtain ⟨kB, uB, vB, hBv⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hcoc
      (inr ≫ f₁) (inr ≫ f₂) (by rw [Category.assoc, hf', Category.assoc])
    let m := IsFiltered.max kA kB
    let iA : kA ⟶ m := IsFiltered.leftToMax kA kB
    let iB : kB ⟶ m := IsFiltered.rightToMax kA kB
    let m₁ := IsFiltered.coeq (uA ≫ iA) (uB ≫ iB)
    let e₁ : m ⟶ m₁ := IsFiltered.coeqHom (uA ≫ iA) (uB ≫ iB)
    have he₁ : (uA ≫ iA) ≫ e₁ = (uB ≫ iB) ≫ e₁ := IsFiltered.coeq_condition _ _
    let m₂ := IsFiltered.coeq ((vA ≫ iA) ≫ e₁) ((vB ≫ iB) ≫ e₁)
    let e₂ : m₁ ⟶ m₂ := IsFiltered.coeqHom ((vA ≫ iA) ≫ e₁) ((vB ≫ iB) ≫ e₁)
    have he₂ : ((vA ≫ iA) ≫ e₁) ≫ e₂ = ((vB ≫ iB) ≫ e₁) ≫ e₂ := IsFiltered.coeq_condition _ _
    let w₁ : j₁ ⟶ m₂ := ((uA ≫ iA) ≫ e₁) ≫ e₂
    let w₂ : j₂ ⟶ m₂ := ((vA ≫ iA) ≫ e₁) ≫ e₂
    refine ⟨m₂, w₁, w₂, ?_⟩
    have hL : inl ≫ f₁ ≫ D.map w₁ = inl ≫ f₂ ≫ D.map w₂ := by
      have : (inl ≫ f₁) ≫ D.map w₁ = (inl ≫ f₂) ≫ D.map w₂ := by
        dsimp only [w₁, w₂]
        simpa only [D.map_comp, Category.assoc] using hAv =≫ D.map (iA ≫ e₁ ≫ e₂)
      simpa only [Category.assoc] using this
    have hR : inr ≫ f₁ ≫ D.map w₁ = inr ≫ f₂ ≫ D.map w₂ := by
      have : (inr ≫ f₁) ≫ D.map w₁ = (inr ≫ f₂) ≫ D.map w₂ := by
        dsimp only [w₁, w₂]; rw [he₁, he₂]
        simpa only [D.map_comp, Category.assoc] using hBv =≫ D.map (iB ≫ e₁ ≫ e₂)
      simpa only [Category.assoc] using this
    change f₁ ≫ D.map w₁ = f₂ ≫ D.map w₂
    ext c (x | x)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hL c) x
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hR c) x

/-- Pointwise quotient `Quot` coequalizer of `u, v : A ⟶ B` in `CubicalSet`. -/
def quotPresheaf {A B : CubicalSet} (u v : A ⟶ B) : CubicalSet where
  obj c := Quot (fun b₁ b₂ : B.obj c => ∃ a : A.obj c, u.app c a = b₁ ∧ v.app c a = b₂)
  map φ := TypeCat.ofHom <| Quot.lift
    (fun b => Quot.mk _ (B.map φ b))
    (by
      rintro _ _ ⟨a, rfl, rfl⟩
      refine Quot.sound ⟨A.map φ a, ?_, ?_⟩
      · exact ConcreteCategory.congr_hom (u.naturality φ) a
      · exact ConcreteCategory.congr_hom (v.naturality φ) a)
  map_id _ := by ext q; refine Quot.inductionOn q fun _ => ?_; simp
  map_comp _ _ := by ext q; refine Quot.inductionOn q fun _ => ?_; simp

private lemma isFinitelyPresentable_quotPresheaf {A B : CubicalSet} (u v : A ⟶ B)
    (hA : IsFinitelyPresentable.{0} A) (hB : IsFinitelyPresentable.{0} B) :
    IsFinitelyPresentable.{0} (quotPresheaf u v) := by
  have : IsFinitelyPresentable.{0} A := hA
  have : IsFinitelyPresentable.{0} B := hB
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  refine ⟨fun J _ _ => ⟨fun {D} => ⟨fun {coc} hcoc => ?_⟩⟩⟩
  let π : B ⟶ quotPresheaf u v := { app := fun _ => TypeCat.ofHom (Quot.mk _) }
  have hw : u ≫ π = v ≫ π := by ext c a; exact Quot.sound ⟨a, rfl, rfl⟩
  refine isColimit_types_of_filtered _ (fun f => ?_) (fun {j₁ j₂} f₁ f₂ hf => ?_)
  · obtain ⟨j, g, hg⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hcoc (π ≫ f)
    have hg_eq : g ≫ coc.ι.app j = π ≫ f := hg
    have hcond : (u ≫ g) ≫ coc.ι.app j = (v ≫ g) ≫ coc.ι.app j := by
      rw [Category.assoc, Category.assoc, hg_eq, ← Category.assoc, hw, Category.assoc]
    obtain ⟨k, w₁, w₂, hww⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hcoc
      (u ≫ g) (v ≫ g) hcond
    let m := IsFiltered.coeq w₁ w₂
    let e : k ⟶ m := IsFiltered.coeqHom w₁ w₂
    have he : w₁ ≫ e = w₂ ≫ e := IsFiltered.coeq_condition w₁ w₂
    let g' : B ⟶ D.obj m := g ≫ D.map (w₁ ≫ e)
    have hg' : u ≫ g' = v ≫ g' := by
      dsimp only [g']
      have := hww =≫ D.map e
      simp only [Category.assoc, ← D.map_comp, he] at this ⊢
      exact this
    let qHom : quotPresheaf u v ⟶ D.obj m :=
      { app := fun c => TypeCat.ofHom <| Quot.lift (g'.app c) (by
          rintro _ _ ⟨a, rfl, rfl⟩
          exact ConcreteCategory.congr_hom (NatTrans.congr_app hg' c) a)
        naturality := fun _ _ φ => by
          ext q; refine Quot.inductionOn q fun b => ?_
          exact ConcreteCategory.congr_hom (g'.naturality φ) b }
    refine ⟨m, qHom, ?_⟩
    change qHom ≫ coc.ι.app m = f
    ext c q; refine Quot.inductionOn q fun b => ?_
    have := ConcreteCategory.congr_hom (NatTrans.congr_app hg_eq c) b
    rw [← coc.w (w₁ ≫ e)] at this; exact this
  · have hf' : f₁ ≫ coc.ι.app j₁ = f₂ ≫ coc.ι.app j₂ := hf
    obtain ⟨k, w₁, w₂, hww⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hcoc
      (π ≫ f₁) (π ≫ f₂) (by rw [Category.assoc, hf', Category.assoc])
    refine ⟨k, w₁, w₂, ?_⟩
    change f₁ ≫ D.map w₁ = f₂ ≫ D.map w₂
    ext c q; refine Quot.inductionOn q fun b => ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hww c) b

/-- Every finitely presentable De Morgan cubical set is generated in bounded dimension `N`. -/
private theorem exists_dim_bound_of_isFinitelyPresentable (P : CubicalSet)
    (hP : IsFinitelyPresentable.{0} P) :
    ∃ N : ℕ, ∀ (n : ℕ) (z : P.obj (op ⟨n⟩)),
      ∃ (k : ℕ), k ≤ N ∧ ∃ (φ : (⟨n⟩ : Cube) ⟶ ⟨k⟩) (w : P.obj (op ⟨k⟩)),
        z = P.map φ.op w := by
  have : IsFinitelyPresentable.{0} P := hP
  let genPred : ℕ → ∀ c : Cubeᵒᵖ, P.obj c → Prop := fun N c z =>
    ∃ (k : ℕ), k ≤ N ∧ ∃ (φ : unop c ⟶ ⟨k⟩) (w : P.obj (op ⟨k⟩)), z = P.map φ.op w
  have hgen_mono : ∀ {N₁ N₂ : ℕ}, N₁ ≤ N₂ → ∀ {c} {z}, genPred N₁ c z → genPred N₂ c z := by
    rintro N₁ N₂ hle c z ⟨k, hk, φ, w, hz⟩
    exact ⟨k, le_trans hk hle, φ, w, hz⟩
  have hgen_map : ∀ N {c₁ c₂ : Cubeᵒᵖ} (ψ : c₁ ⟶ c₂) {z},
      genPred N c₁ z → genPred N c₂ (P.map ψ z) := by
    rintro N c₁ c₂ ψ z ⟨k, hk, φ, w, rfl⟩
    refine ⟨k, hk, ψ.unop ≫ φ, w, ?_⟩
    rw [op_comp, P.map_comp]; rfl
  let D : ℕ ⥤ CubicalSet :=
    { obj := fun N =>
        { obj := fun c => {z : P.obj c // genPred N c z}
          map := fun ψ => TypeCat.ofHom fun z => ⟨P.map ψ z.1, hgen_map N ψ z.2⟩ }
      map := fun h =>
        { app := fun _ => TypeCat.ofHom fun z => ⟨z.1, hgen_mono (leOfHom h) z.2⟩ } }
  let coc : Cocone D :=
    { pt := P
      ι := { app := fun _ => { app := fun _ => TypeCat.ofHom Subtype.val } } }
  have hcoc : IsColimit coc := by
    refine evaluationJointlyReflectsColimits _ fun c =>
      Nonempty.some (isColimit_types_of_filtered _ (fun z => ?_) (fun {N₁ N₂} z₁ z₂ heq => ?_))
    · refine ⟨(unop c).dim, ⟨z, (unop c).dim, le_refl _, 𝟙 (unop c), z, ?_⟩, rfl⟩
      simp
    · exact ⟨max N₁ N₂, homOfLE (le_max_left _ _), homOfLE (le_max_right _ _), Subtype.ext heq⟩
  obtain ⟨N, u, hu⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hcoc (𝟙 P)
  refine ⟨N, fun n z => ?_⟩
  have hz : (u.app (op ⟨n⟩) z).1 = z := by
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hu (op ⟨n⟩)) z
  rcases (u.app (op ⟨n⟩) z).2 with ⟨k, hk, φ, w, hzw⟩
  exact ⟨k, hk, φ, w, hz.symm.trans hzw⟩

/-- Bonus theorem (refuting bullet 3 of MathOverflow 490927): the equalizer of the two
representable morphisms `yoneda.map fMap, yoneda.map gMap : yoneda.obj ⟨2⟩ ⟶ yoneda.obj ⟨2⟩`
is not finitely presentable. -/
theorem not_isFinitelyPresentable_equalizer :
    ¬ IsFinitelyPresentable.{0} (equalizer (yoneda.map fMap) (yoneda.map gMap)) := by
  intro hfp
  obtain ⟨N, hN⟩ := exists_dim_bound_of_isFinitelyPresentable _ hfp
  let n : ℕ := max (N + 1) 2
  let ι := equalizer.ι (yoneda.map fMap) (yoneda.map gMap)
  let hNat : yoneda.obj (⟨n⟩ : Cube) ⟶ yoneda.obj (⟨2⟩ : Cube) := yoneda.map (firstExtMap n)
  have hcond : hNat ≫ yoneda.map fMap = hNat ≫ yoneda.map gMap := by
    rw [← yoneda.map_comp, ← yoneda.map_comp, firstExtMap_comp]
  let liftMap : yoneda.obj (⟨n⟩ : Cube) ⟶ equalizer (yoneda.map fMap) (yoneda.map gMap) :=
    equalizer.lift hNat hcond
  let z := liftMap.app (op (⟨n⟩ : Cube)) (𝟙 (⟨n⟩ : Cube))
  obtain ⟨k, hk, φ, w, hzw⟩ := hN n z
  let r : (⟨k⟩ : Cube) ⟶ ⟨2⟩ := ι.app (op (⟨k⟩ : Cube)) w
  have hr : r ≫ fMap = r ≫ gMap :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (equalizer.condition (yoneda.map fMap) (yoneda.map gMap)) (op (⟨k⟩ : Cube))) w
  have hfac : φ ≫ r = firstExtMap n := by
    have h1 : ι.app (op (⟨n⟩ : Cube)) z = firstExtMap n := by
      have hli : liftMap ≫ ι = hNat := equalizer.lift_ι hNat hcond
      have := ConcreteCategory.congr_hom (NatTrans.congr_app hli (op (⟨n⟩ : Cube)))
        (𝟙 (⟨n⟩ : Cube))
      exact this.trans (Category.id_comp (firstExtMap n))
    have h2 : ι.app (op (⟨n⟩ : Cube)) z = φ ≫ r := by
      rw [hzw]
      exact ConcreteCategory.congr_hom (ι.naturality φ.op) w
    exact h2.symm.trans h1
  exact no_factor_firstExtMap (le_max_right _ _) (by omega) φ r hr hfac

/-! #### Explicit compact De Morgan cubical sets `circleSet` and `pentagonGlueSet` -/

/-- Constant `CubeMap` into `⟨1⟩` at `(false, true)`. -/
def constD0 (c : Cube) : c ⟶ ⟨1⟩ where
  map := { toFun := fun _ _ => (false, true), monotone' := fun _ _ _ _ => le_refl _ }
  respects := fun _ => rfl

/-- Constant `CubeMap` into `⟨1⟩` at `(true, false)`. -/
def constD1 (c : Cube) : c ⟶ ⟨1⟩ where
  map := { toFun := fun _ _ => (true, false), monotone' := fun _ _ _ _ => le_refl _ }
  respects := fun _ => rfl

/-- First endpoint morphism `y⟨0⟩ ⟶ y⟨1⟩` of the De Morgan interval. -/
def d0Nat : yoneda.obj (⟨0⟩ : Cube) ⟶ yoneda.obj (⟨1⟩ : Cube) := yoneda.map (constD0 ⟨0⟩)

/-- Second endpoint morphism `y⟨0⟩ ⟶ y⟨1⟩` of the De Morgan interval. -/
def d1Nat : yoneda.obj (⟨0⟩ : Cube) ⟶ yoneda.obj (⟨1⟩ : Cube) := yoneda.map (constD1 ⟨0⟩)

/-- The compact De Morgan cubical circle `X = coeq(d₀, d₁ : y⟨0⟩ ⇉ y⟨1⟩)`. -/
def circleSet : CubicalSet := quotPresheaf d0Nat d1Nat

theorem isFinitelyPresentable_circleSet : IsFinitelyPresentable.{0} circleSet :=
  isFinitelyPresentable_quotPresheaf d0Nat d1Nat
    (isFinitelyPresentable_yoneda ⟨0⟩) (isFinitelyPresentable_yoneda ⟨1⟩)

/-- Binary product pairing `c ⟶ ⟨a + b⟩` of `u : c ⟶ ⟨a⟩` and `v : c ⟶ ⟨b⟩`. -/
def pairMap {c : Cube} {a b : ℕ} (u : c ⟶ ⟨a⟩) (v : c ⟶ ⟨b⟩) : c ⟶ ⟨a + b⟩ where
  map :=
    { toFun := fun x i =>
        if h : i.val < a then u.map x ⟨i.val, h⟩
        else v.map x ⟨i.val - a, show i.val - a < b by have : i.val < a + b := i.isLt; omega⟩
      monotone' := fun _ _ hxy i => by
        dsimp only; split_ifs with h
        · exact u.map.monotone hxy ⟨i.val, h⟩
        · exact v.map.monotone hxy
            ⟨i.val - a, show i.val - a < b by have : i.val < a + b := i.isLt; omega⟩ }
  respects := fun x => by
    refine funext fun i => ?_
    have hb : ¬ i.val < a → i.val - a < b := fun _ => by
      have : i.val < a + b := i.isLt; omega
    by_cases h : i.val < a
    · have h1 : (if h' : i.val < a then u.map (reverse c x) ⟨i.val, h'⟩
          else v.map (reverse c x) ⟨i.val - a, hb h'⟩) =
          u.map (reverse c x) ⟨i.val, h⟩ := dif_pos h
      have h2 : (if h' : i.val < a then u.map x ⟨i.val, h'⟩
          else v.map x ⟨i.val - a, hb h'⟩) = u.map x ⟨i.val, h⟩ := dif_pos h
      exact h1.trans ((congrFun (u.respects x) ⟨i.val, h⟩).trans
        (congrArg (fun p : Bool × Bool => (!p.2, !p.1)) h2.symm))
    · have h1 : (if h' : i.val < a then u.map (reverse c x) ⟨i.val, h'⟩
          else v.map (reverse c x) ⟨i.val - a, hb h'⟩) =
          v.map (reverse c x) ⟨i.val - a, hb h⟩ := dif_neg h
      have h2 : (if h' : i.val < a then u.map x ⟨i.val, h'⟩
          else v.map x ⟨i.val - a, hb h'⟩) = v.map x ⟨i.val - a, hb h⟩ := dif_neg h
      exact h1.trans ((congrFun (v.respects x) ⟨i.val - a, hb h⟩).trans
        (congrArg (fun p : Bool × Bool => (!p.2, !p.1)) h2.symm))

private def fstMap (a b : ℕ) : (⟨a + b⟩ : Cube) ⟶ ⟨a⟩ where
  map :=
    { toFun := fun x i => x ⟨i.val, show i.val < a + b by have : i.val < a := i.isLt; omega⟩
      monotone' := fun _ _ hxy i =>
        hxy ⟨i.val, show i.val < a + b by have : i.val < a := i.isLt; omega⟩ }
  respects := fun _ => rfl

private def sndMap (a b : ℕ) : (⟨a + b⟩ : Cube) ⟶ ⟨b⟩ where
  map :=
    { toFun := fun x i =>
        x ⟨a + i.val, show a + i.val < a + b by have : i.val < b := i.isLt; omega⟩
      monotone' := fun _ _ hxy i =>
        hxy ⟨a + i.val, show a + i.val < a + b by have : i.val < b := i.isLt; omega⟩ }
  respects := fun _ => rfl

private lemma comp_pairMap {c₁ c₂ : Cube} {a b : ℕ} (ξ : c₁ ⟶ c₂)
    (u : c₂ ⟶ ⟨a⟩) (v : c₂ ⟶ ⟨b⟩) :
    ξ ≫ pairMap u v = pairMap (ξ ≫ u) (ξ ≫ v) :=
  cubeMap_ext fun x => funext fun i => by
    change (pairMap u v).map (ξ.map x) i = (pairMap (ξ ≫ u) (ξ ≫ v)).map x i
    by_cases h : i.val < a
    · simp only [pairMap, OrderHom.coe_mk, dif_pos h]; rfl
    · simp only [pairMap, OrderHom.coe_mk, dif_neg h]; rfl

private lemma pairMap_fst {c : Cube} {a b : ℕ} (u : c ⟶ ⟨a⟩) (v : c ⟶ ⟨b⟩) :
    pairMap u v ≫ fstMap a b = u :=
  cubeMap_ext fun x => funext fun i => by
    have hi : i.val < a := i.isLt
    let idx : Fin (a + b) := ⟨i.val, by omega⟩
    change (pairMap u v).map x idx = u.map x i
    have hidx : idx.val < a := hi
    exact dif_pos hidx

private lemma pairMap_snd {c : Cube} {a b : ℕ} (u : c ⟶ ⟨a⟩) (v : c ⟶ ⟨b⟩) :
    pairMap u v ≫ sndMap a b = v :=
  cubeMap_ext fun x => funext fun i => by
    have hi : i.val < b := i.isLt
    let idx : Fin (a + b) := ⟨a + i.val, by omega⟩
    change (pairMap u v).map x idx = v.map x i
    have hlt : ¬ idx.val < a := by change ¬ a + i.val < a; omega
    have hsub : idx.val - a < b := by change a + i.val - a < b; omega
    refine (dif_neg hlt).trans ?_
    exact congrArg (v.map x) (Fin.ext (show a + i.val - a = i.val by omega))

private lemma comp_constD0 {c₁ c₂ : Cube} (ξ : c₁ ⟶ c₂) : ξ ≫ constD0 c₂ = constD0 c₁ :=
  cubeMap_ext fun _ => rfl

private lemma comp_constD1 {c₁ c₂ : Cube} (ξ : c₁ ⟶ c₂) : ξ ≫ constD1 c₂ = constD1 c₁ :=
  cubeMap_ext fun _ => rfl

private lemma constD0_ne_constD1 (c : Cube) : constD0 c ≠ constD1 c := by
  intro h
  have := congrArg (fun q : c ⟶ ⟨1⟩ => (q.map (fun _ => vMid0) 0).1) h
  simp [constD0, constD1] at this

/-- Source `y⟨2⟩ ⊔ y⟨2⟩` of the gluing presentation of `pentagonGlueSet`. -/
def glueSrc : CubicalSet := sumPresheaf (yoneda.obj (⟨2⟩ : Cube)) (yoneda.obj (⟨2⟩ : Cube))

/-- Target `y⟨4⟩ ⊔ y⟨3⟩` of the gluing presentation of `pentagonGlueSet`. -/
def glueTgt : CubicalSet := sumPresheaf (yoneda.obj (⟨4⟩ : Cube)) (yoneda.obj (⟨3⟩ : Cube))

/-- Cylinder-endpoint attachment morphism for `pentagonGlueSet`. -/
def glueLeft : glueSrc ⟶ glueTgt where
  app c := TypeCat.ofHom fun
    | Sum.inl u => Sum.inr (pairMap u (constD0 (unop c)))
    | Sum.inr u => Sum.inr (pairMap u (constD1 (unop c)))
  naturality _ _ φ := by
    ext (u | u)
    · dsimp [glueSrc, glueTgt, sumPresheaf]
      exact congrArg Sum.inr ((comp_pairMap φ.unop u _).trans
        (congrArg (pairMap (φ.unop ≫ u)) (comp_constD0 φ.unop)))
    · dsimp [glueSrc, glueTgt, sumPresheaf]
      exact congrArg Sum.inr ((comp_pairMap φ.unop u _).trans
        (congrArg (pairMap (φ.unop ≫ u)) (comp_constD1 φ.unop)))

/-- Graph-attachment morphism along `(id, fMap)` and `(id, gMap)` for `pentagonGlueSet`. -/
def glueRight : glueSrc ⟶ glueTgt where
  app c := TypeCat.ofHom fun
    | Sum.inl u => Sum.inl (pairMap u (u ≫ fMap))
    | Sum.inr u => Sum.inl (pairMap u (u ≫ gMap))
  naturality _ _ φ := by
    ext (u | u)
    · dsimp [glueSrc, glueTgt, sumPresheaf]
      exact congrArg Sum.inl ((comp_pairMap φ.unop u _).trans
        (congrArg (pairMap (φ.unop ≫ u)) (Category.assoc φ.unop u fMap).symm))
    · dsimp [glueSrc, glueTgt, sumPresheaf]
      exact congrArg Sum.inl ((comp_pairMap φ.unop u _).trans
        (congrArg (pairMap (φ.unop ≫ u)) (Category.assoc φ.unop u gMap).symm))

/-- The compact De Morgan cubical set `Y = coeq(y⟨2⟩ ⊔ y⟨2⟩ ⇉ y⟨4⟩ ⊔ y⟨3⟩)` gluing the two
endpoints of `y⟨2⟩ × y⟨1⟩` to the graphs of `fMap` and `gMap`. -/
def pentagonGlueSet : CubicalSet := quotPresheaf glueLeft glueRight

theorem isFinitelyPresentable_pentagonGlueSet : IsFinitelyPresentable.{0} pentagonGlueSet :=
  isFinitelyPresentable_quotPresheaf glueLeft glueRight
    (isFinitelyPresentable_sumPresheaf
      (isFinitelyPresentable_yoneda ⟨2⟩) (isFinitelyPresentable_yoneda ⟨2⟩))
    (isFinitelyPresentable_sumPresheaf
      (isFinitelyPresentable_yoneda ⟨4⟩) (isFinitelyPresentable_yoneda ⟨3⟩))

/-- Normal-form invariant classifying quotient classes in `pentagonGlueSet.obj (op c)`. -/
private noncomputable def glueNorm (c : Cube) :
    (c ⟶ ⟨4⟩) ⊕ (c ⟶ ⟨3⟩) → (c ⟶ ⟨4⟩) ⊕ (c ⟶ ⟨3⟩)
  | Sum.inl v => Sum.inl v
  | Sum.inr w =>
    by
      classical
      let u : c ⟶ ⟨2⟩ := w ≫ fstMap 2 1
      let τ : c ⟶ ⟨1⟩ := w ≫ sndMap 2 1
      exact
        if τ = constD0 c then Sum.inl (pairMap u (u ≫ fMap))
        else if τ = constD1 c then Sum.inl (pairMap u (u ≫ gMap))
        else Sum.inr w

private lemma glueNorm_eq_of_quot_eq {c : Cube} {p q : (c ⟶ ⟨4⟩) ⊕ (c ⟶ ⟨3⟩)}
    (h : (Quot.mk _ p : pentagonGlueSet.obj (op c)) = Quot.mk _ q) :
    glueNorm c p = glueNorm c q := by
  let liftFn : pentagonGlueSet.obj (op c) → (c ⟶ ⟨4⟩) ⊕ (c ⟶ ⟨3⟩) :=
    Quot.lift (glueNorm c) (by
      rintro _ _ ⟨u | u, rfl, rfl⟩
      · change glueNorm c (Sum.inr (pairMap u (constD0 c))) =
          glueNorm c (Sum.inl (pairMap u (u ≫ fMap)))
        simp [glueNorm, pairMap_fst, pairMap_snd]
      · change glueNorm c (Sum.inr (pairMap u (constD1 c))) =
          glueNorm c (Sum.inl (pairMap u (u ≫ gMap)))
        simp [glueNorm, pairMap_fst, pairMap_snd, (constD0_ne_constD1 c).symm])
  exact congrArg liftFn h

/-- Evaluating an `n`-cell `η : circleSet ⊗ yoneda.obj ⟨n⟩ ⟶ pentagonGlueSet` on the generic
cylinder cell in dimension `n + 1`. -/
private def evalLoop {n : ℕ} (η : circleSet ⊗ yoneda.obj ⟨n⟩ ⟶ pentagonGlueSet) :
    pentagonGlueSet.obj (op ⟨n + 1⟩) :=
  η.app (op ⟨n + 1⟩) (Quot.mk _ (sndMap n 1), fstMap n 1)

private lemma evalLoop_boundary {k : ℕ} (η : circleSet ⊗ yoneda.obj ⟨k⟩ ⟶ pentagonGlueSet) :
    pentagonGlueSet.map (pairMap (𝟙 (⟨k⟩ : Cube)) (constD0 ⟨k⟩)).op (evalLoop η) =
      pentagonGlueSet.map (pairMap (𝟙 (⟨k⟩ : Cube)) (constD1 ⟨k⟩)).op (evalLoop η) := by
  have nat_eval : ∀ τ : (⟨k⟩ : Cube) ⟶ ⟨1⟩,
      pentagonGlueSet.map (pairMap (𝟙 (⟨k⟩ : Cube)) τ).op (evalLoop η) =
        η.app (op ⟨k⟩) (Quot.mk _ τ, 𝟙 (⟨k⟩ : Cube)) := fun τ => by
    let p : (circleSet ⊗ yoneda.obj ⟨k⟩).obj (op ⟨k + 1⟩) :=
      (Quot.mk _ (sndMap k 1), fstMap k 1)
    have hn := (ConcreteCategory.congr_hom
      (η.naturality (pairMap (𝟙 (⟨k⟩ : Cube)) τ).op) p).symm
    refine hn.trans ?_
    have h1 : pairMap (𝟙 (⟨k⟩ : Cube)) τ ≫ sndMap k 1 = τ := pairMap_snd _ _
    have h2 : pairMap (𝟙 (⟨k⟩ : Cube)) τ ≫ fstMap k 1 = 𝟙 (⟨k⟩ : Cube) := pairMap_fst _ _
    exact congrArg (η.app (op ⟨k⟩)) (Prod.ext (congrArg (Quot.mk _) h1) h2)
  rw [nat_eval, nat_eval]
  have hq : (Quot.mk _ (constD0 ⟨k⟩) : circleSet.obj (op ⟨k⟩)) = Quot.mk _ (constD1 ⟨k⟩) :=
    Quot.sound ⟨(⟨OrderHom.const _ (fun i => Fin.elim0 i), fun _ => funext fun i => Fin.elim0 i⟩ :
      (⟨k⟩ : Cube) ⟶ ⟨0⟩), comp_constD0 _, comp_constD1 _⟩
  rw [hq]

private lemma evalLoop_whisker {n k : ℕ} (φ : (⟨n⟩ : Cube) ⟶ ⟨k⟩)
    (η : circleSet ⊗ yoneda.obj ⟨k⟩ ⟶ pentagonGlueSet) :
    evalLoop ((circleSet ◁ yoneda.map φ) ≫ η) =
      pentagonGlueSet.map (pairMap (fstMap n 1 ≫ φ) (sndMap n 1)).op (evalLoop η) := by
  let ψ : (⟨n + 1⟩ : Cube) ⟶ ⟨k + 1⟩ := pairMap (fstMap n 1 ≫ φ) (sndMap n 1)
  let p : (circleSet ⊗ yoneda.obj ⟨k⟩).obj (op ⟨k + 1⟩) :=
    (Quot.mk _ (sndMap k 1), fstMap k 1)
  have hn := ConcreteCategory.congr_hom (η.naturality ψ.op) p
  refine Eq.trans ?_ hn
  have h1 : sndMap n 1 = ψ ≫ sndMap k 1 := (pairMap_snd _ _).symm
  have h2 : fstMap n 1 ≫ φ = ψ ≫ fstMap k 1 := (pairMap_fst _ _).symm
  exact congrArg (η.app (op ⟨n + 1⟩)) (Prod.ext (congrArg (Quot.mk _) h1) h2)

/-- Constructing the standard `n`-loop in `circleSet ⊗ yoneda.obj ⟨n⟩ ⟶ pentagonGlueSet` from
`firstExtMap n`. -/
private noncomputable def mkStdLoopHom (n : ℕ) :
    circleSet ⊗ yoneda.obj ⟨n⟩ ⟶ pentagonGlueSet where
  app c := TypeCat.ofHom fun p =>
    let mkG : glueTgt.obj c → pentagonGlueSet.obj c := Quot.mk _
    Quot.lift
      (fun τ : unop c ⟶ ⟨1⟩ => mkG (Sum.inr (pairMap (p.2 ≫ firstExtMap n) τ)))
      (by
        rintro _ _ ⟨a, rfl, rfl⟩
        dsimp only
        have h0 : a ≫ constD0 ⟨0⟩ = constD0 (unop c) := comp_constD0 a
        have h1 : a ≫ constD1 ⟨0⟩ = constD1 (unop c) := comp_constD1 a
        let u : unop c ⟶ ⟨2⟩ := p.2 ≫ firstExtMap n
        have e0 : mkG (Sum.inr (pairMap u (d0Nat.app c a))) =
            mkG (Sum.inr (pairMap u (constD0 (unop c)))) :=
          congrArg (fun t => mkG (Sum.inr (pairMap u t))) h0
        have e1 : mkG (Sum.inr (pairMap u (d1Nat.app c a))) =
            mkG (Sum.inr (pairMap u (constD1 (unop c)))) :=
          congrArg (fun t => mkG (Sum.inr (pairMap u t))) h1
        have hs1 : mkG (Sum.inr (pairMap u (constD0 (unop c)))) =
            mkG (Sum.inl (pairMap u (u ≫ fMap))) :=
          Quot.sound ⟨Sum.inl u, rfl, rfl⟩
        have hs2 : mkG (Sum.inr (pairMap u (constD1 (unop c)))) =
            mkG (Sum.inl (pairMap u (u ≫ gMap))) :=
          Quot.sound ⟨Sum.inr u, rfl, rfl⟩
        have hfg : u ≫ fMap = u ≫ gMap := by
          dsimp only [u]; rw [Category.assoc, Category.assoc, firstExtMap_comp]
        have emid : mkG (Sum.inl (pairMap u (u ≫ fMap))) =
            mkG (Sum.inl (pairMap u (u ≫ gMap))) :=
          congrArg (fun t => mkG (Sum.inl (pairMap u t))) hfg
        exact e0.trans (hs1.trans (emid.trans (hs2.symm.trans e1.symm))))
      p.1
  naturality c₁ c₂ ξ := by
    ext ⟨q, ψ⟩
    refine Quot.inductionOn q fun τ => ?_
    let mkG : glueTgt.obj c₂ → pentagonGlueSet.obj c₂ := Quot.mk _
    have hpair : pairMap ((ξ.unop ≫ ψ) ≫ firstExtMap n) (ξ.unop ≫ τ) =
        ξ.unop ≫ pairMap (ψ ≫ firstExtMap n) τ := by
      rw [comp_pairMap, Category.assoc]
    exact congrArg (fun t => mkG (Sum.inr t)) hpair

private lemma evalLoop_mkStdLoopHom (n : ℕ) :
    evalLoop (mkStdLoopHom n) =
      Quot.mk _ (Sum.inr (pairMap (fstMap n 1 ≫ firstExtMap n) (sndMap n 1))) :=
  rfl

/-- Equivalence `((ihom X).obj Y).obj (op c) ≃ (X ⊗ yoneda.obj c ⟶ Y)`, natural in `c`. -/
private noncomputable def ihomCellEquiv (X Y : CubicalSet) (c : Cube) :
    ((ihom X).obj Y).obj (op c) ≃ (X ⊗ yoneda.obj c ⟶ Y) :=
  yonedaEquiv.symm.trans ((ihom.adjunction X).homEquiv (yoneda.obj c) Y).symm

private lemma ihomCellEquiv_naturality (X Y : CubicalSet) {c₁ c₂ : Cube} (φ : c₁ ⟶ c₂)
    (w : ((ihom X).obj Y).obj (op c₂)) :
    ihomCellEquiv X Y c₁ (((ihom X).obj Y).map φ.op w) =
      (X ◁ yoneda.map φ) ≫ ihomCellEquiv X Y c₂ w := by
  have hyon : yonedaEquiv.symm (((ihom X).obj Y).map φ.op w) =
      yoneda.map φ ≫ yonedaEquiv.symm w := by
    ext c ψ
    let ηw : yoneda.obj c₂ ⟶ (ihom X).obj Y := yonedaEquiv.symm w
    have h1 := (ConcreteCategory.congr_hom (ηw.naturality (ψ ≫ φ).op) (𝟙 c₂)).symm
    change ((ihom X).obj Y).map ψ.op (((ihom X).obj Y).map φ.op w) = ηw.app c (ψ ≫ φ)
    have hmap : ((ihom X).obj Y).map ψ.op (((ihom X).obj Y).map φ.op w) =
        ((ihom X).obj Y).map (ψ ≫ φ).op w := by
      rw [op_comp, ((ihom X).obj Y).map_comp]; rfl
    have hw : yonedaEquiv ηw = w := yonedaEquiv.apply_symm_apply w
    change ((ihom X).obj Y).map (ψ ≫ φ).op (yonedaEquiv ηw) = ηw.app c (ψ ≫ φ ≫ 𝟙 c₂) at h1
    rw [hw, Category.comp_id] at h1
    exact hmap.trans h1
  dsimp only [ihomCellEquiv, Equiv.trans_apply]
  rw [hyon]
  exact Adjunction.homEquiv_naturality_left_symm (ihom.adjunction X) (yoneda.map φ)
    (yonedaEquiv.symm w)

/-- The exponential `((ihom circleSet).obj pentagonGlueSet)` of two finitely presentable
De Morgan cubical sets is not finitely presentable. -/
theorem not_isFinitelyPresentable_ihom :
    ¬ IsFinitelyPresentable.{0} ((ihom circleSet).obj pentagonGlueSet) := by
  intro hfp
  let P : CubicalSet := (ihom circleSet).obj pentagonGlueSet
  obtain ⟨N, hN⟩ := exists_dim_bound_of_isFinitelyPresentable P hfp
  let n : ℕ := max (N + 1) 2
  have hn2 : 2 ≤ n := le_max_right _ _
  let z : P.obj (op ⟨n⟩) := (ihomCellEquiv circleSet pentagonGlueSet ⟨n⟩).symm (mkStdLoopHom n)
  obtain ⟨k, hk, φ, w, hzw⟩ := hN n z
  let η : circleSet ⊗ yoneda.obj ⟨k⟩ ⟶ pentagonGlueSet :=
    ihomCellEquiv circleSet pentagonGlueSet ⟨k⟩ w
  have hη : mkStdLoopHom n = (circleSet ◁ yoneda.map φ) ≫ η := by
    calc mkStdLoopHom n
        = ihomCellEquiv circleSet pentagonGlueSet ⟨n⟩ z :=
            ((ihomCellEquiv circleSet pentagonGlueSet ⟨n⟩).apply_symm_apply _).symm
      _ = ihomCellEquiv circleSet pentagonGlueSet ⟨n⟩ (P.map φ.op w) := by rw [hzw]
      _ = (circleSet ◁ yoneda.map φ) ≫ η :=
            ihomCellEquiv_naturality circleSet pentagonGlueSet φ w
  let ψ : (⟨n + 1⟩ : Cube) ⟶ ⟨k + 1⟩ := pairMap (fstMap n 1 ≫ φ) (sndMap n 1)
  have hcell : evalLoop (mkStdLoopHom n) = pentagonGlueSet.map ψ.op (evalLoop η) := by
    rw [hη, evalLoop_whisker]
  -- Pick a representative of `evalLoop η` in `(⟨k + 1⟩ ⟶ ⟨4⟩) ⊕ (⟨k + 1⟩ ⟶ ⟨3⟩)`.
  obtain ⟨rep, hrep⟩ := Quot.exists_rep (evalLoop η)
  rw [← hrep, evalLoop_mkStdLoopHom] at hcell
  have hnorm := glueNorm_eq_of_quot_eq hcell
  have hsnd_ne0 : sndMap n 1 ≠ constD0 ⟨n + 1⟩ := by
    intro h
    have := congrArg (fun q : (⟨n + 1⟩ : Cube) ⟶ ⟨1⟩ => (q.map (fun _ => vBot) 0).2) h
    simp [sndMap, constD0, vBot] at this
  have hsnd_ne1 : sndMap n 1 ≠ constD1 ⟨n + 1⟩ := by
    intro h
    have := congrArg (fun q : (⟨n + 1⟩ : Cube) ⟶ ⟨1⟩ => (q.map (fun _ => vBot) 0).1) h
    simp [sndMap, constD1, vBot] at this
  have hlhs : glueNorm ⟨n + 1⟩
      (Sum.inr (pairMap (fstMap n 1 ≫ firstExtMap n) (sndMap n 1))) =
      Sum.inr (pairMap (fstMap n 1 ≫ firstExtMap n) (sndMap n 1)) := by
    simp [glueNorm, pairMap_snd, hsnd_ne0, hsnd_ne1]
  rw [hlhs] at hnorm
  -- `rep` cannot be `Sum.inl _`, so `rep = Sum.inr γ` with `ψ ≫ γ = pairMap (...) (sndMap n 1)`.
  rcases rep with v | γ
  · change Sum.inr _ = glueNorm ⟨n + 1⟩ (Sum.inl (ψ ≫ v)) at hnorm
    simp [glueNorm] at hnorm
  · change Sum.inr _ = glueNorm ⟨n + 1⟩ (Sum.inr (ψ ≫ γ)) at hnorm
    have hγ : pairMap (fstMap n 1 ≫ firstExtMap n) (sndMap n 1) = ψ ≫ γ := by
      classical
      dsimp only [glueNorm] at hnorm
      by_cases hc0 : (ψ ≫ γ) ≫ sndMap 2 1 = constD0 ⟨n + 1⟩
      · rw [if_pos hc0] at hnorm; exact absurd hnorm (by simp)
      · rw [if_neg hc0] at hnorm
        by_cases hc1 : (ψ ≫ γ) ≫ sndMap 2 1 = constD1 ⟨n + 1⟩
        · rw [if_pos hc1] at hnorm; exact absurd hnorm (by simp)
        · rw [if_neg hc1] at hnorm; exact Sum.inr.inj hnorm
    -- Apply boundary compatibility of `evalLoop η` in dimension `k`.
    have hbd := evalLoop_boundary η
    rw [← hrep] at hbd
    let i0 : (⟨k⟩ : Cube) ⟶ ⟨k + 1⟩ := pairMap (𝟙 (⟨k⟩ : Cube)) (constD0 ⟨k⟩)
    let i1 : (⟨k⟩ : Cube) ⟶ ⟨k + 1⟩ := pairMap (𝟙 (⟨k⟩ : Cube)) (constD1 ⟨k⟩)
    have hbd_norm : glueNorm ⟨k⟩ (Sum.inr (i0 ≫ γ)) = glueNorm ⟨k⟩ (Sum.inr (i1 ≫ γ)) :=
      glueNorm_eq_of_quot_eq hbd
    let r : (⟨k⟩ : Cube) ⟶ ⟨2⟩ := i0 ≫ γ ≫ fstMap 2 1
    let r' : (⟨k⟩ : Cube) ⟶ ⟨2⟩ := i1 ≫ γ ≫ fstMap 2 1
    let τ0 : (⟨k⟩ : Cube) ⟶ ⟨1⟩ := i0 ≫ γ ≫ sndMap 2 1
    let τ1 : (⟨k⟩ : Cube) ⟶ ⟨1⟩ := i1 ≫ γ ≫ sndMap 2 1
    -- Evaluate `τ0, τ1` at `φ.map x₀` using `ψ ≫ γ ≫ sndMap 2 1 = sndMap n 1`.
    have hφ_i0 : pairMap (𝟙 (⟨n⟩ : Cube)) (constD0 ⟨n⟩) ≫ ψ = φ ≫ i0 := by
      simp only [ψ, i0, comp_pairMap, ← Category.assoc, pairMap_fst, pairMap_snd,
        Category.id_comp, Category.comp_id, comp_constD0]
    have hφ_i1 : pairMap (𝟙 (⟨n⟩ : Cube)) (constD1 ⟨n⟩) ≫ ψ = φ ≫ i1 := by
      simp only [ψ, i1, comp_pairMap, ← Category.assoc, pairMap_fst, pairMap_snd,
        Category.id_comp, Category.comp_id, comp_constD1]
    have hψγ_snd : (ψ ≫ γ) ≫ sndMap 2 1 = sndMap n 1 := by
      rw [← hγ, pairMap_snd]
    have hψγ_fst : (ψ ≫ γ) ≫ fstMap 2 1 = fstMap n 1 ≫ firstExtMap n := by
      rw [← hγ, pairMap_fst]
    have hφ_τ0 : φ ≫ τ0 = constD0 ⟨n⟩ := by
      calc φ ≫ τ0 = (φ ≫ i0) ≫ γ ≫ sndMap 2 1 := by simp only [τ0, Category.assoc]
        _ = (pairMap (𝟙 (⟨n⟩ : Cube)) (constD0 ⟨n⟩) ≫ ψ) ≫ γ ≫ sndMap 2 1 := by rw [← hφ_i0]
        _ = pairMap (𝟙 (⟨n⟩ : Cube)) (constD0 ⟨n⟩) ≫ ((ψ ≫ γ) ≫ sndMap 2 1) := by
              simp only [Category.assoc]
        _ = pairMap (𝟙 (⟨n⟩ : Cube)) (constD0 ⟨n⟩) ≫ sndMap n 1 := by rw [hψγ_snd]
        _ = constD0 ⟨n⟩ := pairMap_snd _ _
    have hφ_τ1 : φ ≫ τ1 = constD1 ⟨n⟩ := by
      calc φ ≫ τ1 = (φ ≫ i1) ≫ γ ≫ sndMap 2 1 := by simp only [τ1, Category.assoc]
        _ = (pairMap (𝟙 (⟨n⟩ : Cube)) (constD1 ⟨n⟩) ≫ ψ) ≫ γ ≫ sndMap 2 1 := by rw [← hφ_i1]
        _ = pairMap (𝟙 (⟨n⟩ : Cube)) (constD1 ⟨n⟩) ≫ ((ψ ≫ γ) ≫ sndMap 2 1) := by
              simp only [Category.assoc]
        _ = pairMap (𝟙 (⟨n⟩ : Cube)) (constD1 ⟨n⟩) ≫ sndMap n 1 := by rw [hψγ_snd]
        _ = constD1 ⟨n⟩ := pairMap_snd _ _
    have hτ0_ne1 : τ0 ≠ constD1 ⟨k⟩ := fun h =>
      constD0_ne_constD1 ⟨n⟩ (by rw [← hφ_τ0, h, comp_constD1])
    have hτ1_ne0 : τ1 ≠ constD0 ⟨k⟩ := fun h =>
      (constD0_ne_constD1 ⟨n⟩).symm (by rw [← hφ_τ1, h, comp_constD0])
    have hτ0_ne_τ1 : τ0 ≠ τ1 := fun h =>
      constD0_ne_constD1 ⟨n⟩ (by rw [← hφ_τ0, h, hφ_τ1])
    have hr_eq : r ≫ fMap = r ≫ gMap := by
      classical
      dsimp only [glueNorm] at hbd_norm
      have ht0 : (i0 ≫ γ) ≫ sndMap 2 1 = τ0 := Category.assoc i0 γ (sndMap 2 1)
      have ht1 : (i1 ≫ γ) ≫ sndMap 2 1 = τ1 := Category.assoc i1 γ (sndMap 2 1)
      have hr0 : (i0 ≫ γ) ≫ fstMap 2 1 = r := Category.assoc i0 γ (fstMap 2 1)
      have hr1 : (i1 ≫ γ) ≫ fstMap 2 1 = r' := Category.assoc i1 γ (fstMap 2 1)
      simp only [ht0, ht1, hr0, hr1, hτ0_ne1, hτ1_ne0, ↓reduceIte] at hbd_norm
      by_cases h0 : τ0 = constD0 ⟨k⟩
      · rw [if_pos h0] at hbd_norm
        by_cases h1 : τ1 = constD1 ⟨k⟩
        · rw [if_pos h1] at hbd_norm
          have hp := Sum.inl.inj hbd_norm
          have hrr : r = r' := by
            have := congrArg (fun q => q ≫ fstMap 2 2) hp
            simpa only [pairMap_fst] using this
          have hfg : r ≫ fMap = r' ≫ gMap := by
            have := congrArg (fun q => q ≫ sndMap 2 2) hp
            simpa only [pairMap_snd] using this
          rwa [← hrr] at hfg
        · rw [if_neg h1] at hbd_norm; exact absurd hbd_norm (by simp)
      · rw [if_neg h0] at hbd_norm
        by_cases h1 : τ1 = constD1 ⟨k⟩
        · rw [if_pos h1] at hbd_norm; exact absurd hbd_norm (by simp)
        · rw [if_neg h1] at hbd_norm
          have hγeq := Sum.inr.inj hbd_norm
          exact absurd (by dsimp only [τ0, τ1]; simp only [← Category.assoc, hγeq]) hτ0_ne_τ1
    have hfac : φ ≫ r = firstExtMap n := by
      calc φ ≫ r = (φ ≫ i0) ≫ γ ≫ fstMap 2 1 := by simp only [r, Category.assoc]
        _ = (pairMap (𝟙 (⟨n⟩ : Cube)) (constD0 ⟨n⟩) ≫ ψ) ≫ γ ≫ fstMap 2 1 := by rw [← hφ_i0]
        _ = pairMap (𝟙 (⟨n⟩ : Cube)) (constD0 ⟨n⟩) ≫ ((ψ ≫ γ) ≫ fstMap 2 1) := by
              simp only [Category.assoc]
        _ = (pairMap (𝟙 (⟨n⟩ : Cube)) (constD0 ⟨n⟩) ≫ fstMap n 1) ≫ firstExtMap n := by
              rw [hψγ_fst, Category.assoc]
        _ = firstExtMap n := by rw [pairMap_fst, Category.id_comp]
    exact no_factor_firstExtMap hn2 (by omega) φ r hr_eq hfac

/-- Main theorem (MathOverflow 490927): finitely presentable De Morgan cubical sets are not
closed under presheaf exponentiation. -/
theorem mathoverflow_490927 :
    ¬ (∀ X Y : CubicalSet, IsFinitelyPresentable.{0} X →
      IsFinitelyPresentable.{0} Y → IsFinitelyPresentable.{0} ((ihom X).obj Y)) := fun h =>
  not_isFinitelyPresentable_ihom
    (h circleSet pentagonGlueSet isFinitelyPresentable_circleSet
      isFinitelyPresentable_pentagonGlueSet)

end Presheaves

end Mathoverflow490927


/-- Disproof of MathOverflow 490927 (`OMA.S_mo_490927.main`). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490927.main) :=
  Mathoverflow490927.mathoverflow_490927
