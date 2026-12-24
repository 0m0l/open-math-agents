import OMAStatements.S_mo_477462

-- Problem: Continuous maps between Peano continua
-- Upstream: formal-conjectures statements/mo-477462.lean:0 (declaration OMA.S_mo_477462.main)
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Ported from the Apache-2.0 formalization github.com/shubhamphal/mathoverflow-477462
-- (Shubham Milind Phal and Gemini), adapted to this Lean/Mathlib toolchain.
section Helpers

open Finset (mem_univ mem_image mem_image_of_mem mem_filter mem_insert mem_singleton)

/-! ### Section 1: Oriented simplicial 3-pseudomanifolds and ordered cochains -/
private lemma memSetOf {α : Type*} {p : α → Prop} {x : α} : x ∈ {y | p y} ↔ p x := Iff.rfl
private def boolSgn (R : Type*) [Ring R] (b : Bool) : R := if b then 1 else -1
private lemma boolSgn_mul_self (R : Type*) [Ring R] (b : Bool) :
    boolSgn R b * boolSgn R b = 1 := by
  cases b <;> simp [boolSgn]
private lemma boolSgn_not (R : Type*) [Ring R] (b : Bool) :
    boolSgn R (!b) = -boolSgn R b := by
  cases b <;> simp [boolSgn]
private lemma boolSgn_bne (R : Type*) [Ring R] (a b : Bool) :
    boolSgn R (a == b) = boolSgn R a * boolSgn R b := by
  cases a <;> cases b <;> simp [boolSgn]
private def face3 {V : Type} (t : Fin 4 → V) (i : Fin 4) : Fin 3 → V := t ∘ i.succAbove
private lemma face3_strictMono {V : Type} [LinearOrder V] {t : Fin 4 → V}
    (ht : StrictMono t) (i : Fin 4) : StrictMono (face3 t i) :=
  ht.comp (Fin.strictMono_succAbove i)
private lemma strictMono_eq_of_image_eq {V : Type} [LinearOrder V] {n : ℕ}
    {f g : Fin n → V} (hf : StrictMono f) (hg : StrictMono g)
    (h : Finset.univ.image f = Finset.univ.image g) : f = g := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    have hmem_f : ∀ i, ∃ j, f i = g j := fun i => by
      have : f i ∈ Finset.univ.image g := h ▸ mem_image_of_mem f (mem_univ i)
      rcases mem_image.mp this with ⟨j, _, hj⟩; exact ⟨j, hj.symm⟩
    have hmem_g : ∀ j, ∃ i, g j = f i := fun j => by
      have : g j ∈ Finset.univ.image f := h.symm ▸ mem_image_of_mem g (mem_univ j)
      rcases mem_image.mp this with ⟨i, _, hi⟩; exact ⟨i, hi.symm⟩
    have h0 : f 0 = g 0 := by
      rcases hmem_f 0 with ⟨j, hj⟩; rcases hmem_g 0 with ⟨i, hi⟩
      exact le_antisymm (hi ▸ hf.monotone (Fin.zero_le i)) (hj ▸ hg.monotone (Fin.zero_le j))
    have htail : f ∘ Fin.succ = g ∘ Fin.succ := by
      refine ih (hf.comp Fin.strictMono_succ) (hg.comp Fin.strictMono_succ) ?_
      ext x; simp only [mem_image, mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨i, rfl⟩
        rcases hmem_f i.succ with ⟨j, hj⟩; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exfalso; exact absurd (hj.trans h0.symm) (hf (Fin.succ_pos i)).ne'
        · exact ⟨j', hj.symm⟩
      · rintro ⟨j, rfl⟩
        rcases hmem_g j.succ with ⟨i, hi⟩; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · exfalso; exact absurd (hi.trans h0) (hg (Fin.succ_pos j)).ne'
        · exact ⟨i', hi.symm⟩
    funext i; exact Fin.cases h0 (fun i' => congrFun htail i') i
private def faceSign (b : Bool) (i : Fin 4) : Bool := b == (i.1 % 2 == 0)
private lemma faceSign_to_ring (R : Type*) [Ring R] (b : Bool) (i : Fin 4) :
    boolSgn R (faceSign b i) = boolSgn R b * (-1 : R) ^ (i : ℕ) := by
  rw [faceSign, boolSgn_bne]; congr 1
  fin_cases i <;> (simp [boolSgn]; try norm_num)
private structure PMan3 (V : Type) [LinearOrder V] [Fintype V] where
  tets : Finset (Fin 4 → V)
  sgn : (Fin 4 → V) → Bool
  nonempty : tets.Nonempty
  mono : ∀ t ∈ tets, StrictMono t
  partner : (Fin 4 → V) × Fin 4 → (Fin 4 → V) × Fin 4
  partner_mem : ∀ p, p.1 ∈ tets → (partner p).1 ∈ tets
  partner_inv : ∀ p, p.1 ∈ tets → partner (partner p) = p
  partner_face : ∀ p, p.1 ∈ tets → face3 (partner p).1 (partner p).2 = face3 p.1 p.2
  partner_unique : ∀ t₁ ∈ tets, ∀ i₁ : Fin 4, ∀ t₂ ∈ tets, ∀ i₂ : Fin 4,
    face3 t₁ i₁ = face3 t₂ i₂ → (t₂, i₂) = (t₁, i₁) ∨ (t₂, i₂) = partner (t₁, i₁)
  partner_sgn : ∀ p, p.1 ∈ tets →
    faceSign (sgn (partner p).1) (partner p).2 = !(faceSign (sgn p.1) p.2)
  dual_conn : ∀ t₁ ∈ tets, ∀ t₂ ∈ tets,
    Relation.ReflTransGen (fun a b => a ∈ tets ∧ ∃ i : Fin 4, (partner (a, i)).1 = b) t₁ t₂
private lemma PMan3.partner_ne {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V)
    (p : (Fin 4 → V) × Fin 4) (hp : p.1 ∈ M.tets) : M.partner p ≠ p := by
  intro heq
  have hs := M.partner_sgn p hp; rw [heq] at hs; cases faceSign (M.sgn p.1) p.2 <;> simp at hs
private lemma PMan3.closed {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V)
    (R : Type) [CommRing R] (f : Fin 3 → V) :
    ∑ t ∈ M.tets, ∑ i : Fin 4,
      (if face3 t i = f then boolSgn R (M.sgn t) * (-1 : R) ^ (i : ℕ) else 0) = 0 := by
  rw [← Finset.sum_product']; refine Finset.sum_involution (fun p _ => M.partner p) ?_ ?_ ?_ ?_
  · intro p hp
    have ht : p.1 ∈ M.tets := (Finset.mem_product.mp hp).1
    rw [← faceSign_to_ring, ← faceSign_to_ring, M.partner_face p ht, M.partner_sgn p ht,
      boolSgn_not]
    split_ifs <;> ring
  · intro p hp _; exact M.partner_ne p (Finset.mem_product.mp hp).1
  · intro p hp
    exact Finset.mem_product.mpr ⟨M.partner_mem p (Finset.mem_product.mp hp).1, mem_univ _⟩
  · intro p hp; exact M.partner_inv p (Finset.mem_product.mp hp).1
private def isSimplex {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V) (s : Finset V) : Prop :=
  ∃ t ∈ M.tets, s ⊆ Finset.univ.image t
private lemma isSimplex_mono {V : Type} [LinearOrder V] [Fintype V]
    {M : PMan3 V} {s s' : Finset V} (hs : isSimplex M s) (h : s' ⊆ s) : isSimplex M s' :=
  let ⟨t, ht, hst⟩ := hs; ⟨t, ht, h.trans hst⟩
private lemma isSimplex_empty {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V) :
    isSimplex M ∅ :=
  let ⟨t, ht⟩ := M.nonempty; ⟨t, ht, Finset.empty_subset _⟩
private lemma isSimplex_card_le {V : Type} [LinearOrder V] [Fintype V]
    {M : PMan3 V} {s : Finset V} (hs : isSimplex M s) : s.card ≤ 4 := by
  rcases hs with ⟨t, _, hst⟩
  exact (Finset.card_le_card hst).trans (Finset.card_image_le.trans (by simp))
private lemma isSimplex_tet {V : Type} [LinearOrder V] [Fintype V]
    {M : PMan3 V} {t : Fin 4 → V} (ht : t ∈ M.tets) :
    isSimplex M (Finset.univ.image t) :=
  ⟨t, ht, Finset.Subset.rfl⟩
private def isTuple {V : Type} [LinearOrder V] [Fintype V]
    (M : PMan3 V) {k : ℕ} (w : Fin k → V) : Prop :=
  isSimplex M (Finset.univ.image w)
private lemma isTuple_comp {V : Type} [LinearOrder V] [Fintype V]
    {M : PMan3 V} {k l : ℕ} {w : Fin k → V} (hw : isTuple M w) (g : Fin l → Fin k) :
    isTuple M (w ∘ g) :=
  isSimplex_mono hw fun _ hx => by
    rcases mem_image.mp hx with ⟨j, _, rfl⟩
    exact mem_image_of_mem w (mem_univ (g j))
private abbrev Cochain (V : Type) (k : ℕ) (R : Type) := (Fin (k + 1) → V) → R
private def cobound {V R : Type} [CommRing R] {k : ℕ} (u : Cochain V k R) : Cochain V (k + 1) R :=
  fun w => ∑ i : Fin (k + 2), (-1 : R) ^ (i : ℕ) * u (w ∘ i.succAbove)
private lemma fin_sum_succ {R : Type*} [AddCommMonoid R] {n : ℕ} (f : Fin (n + 1) → R) :
    ∑ i : Fin (n + 1), f i = f 0 + ∑ j : Fin n, f j.succ := by
  have huniv : (Finset.univ : Finset (Fin (n + 1))) = insert 0 (Finset.univ.image Fin.succ) := by
    ext i; simp only [mem_univ, mem_insert, mem_image, true_and, true_iff]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j, rfl⟩
  have hnot : (0 : Fin (n + 1)) ∉ Finset.univ.image (Fin.succ : Fin n → Fin (n + 1)) := by simp
  rw [huniv, Finset.sum_insert hnot, Finset.sum_image fun _ _ _ _ h => Fin.succ_injective _ h]
private lemma cobound0_apply {V R : Type} [CommRing R] (f : Cochain V 0 R) (w : Fin 2 → V) :
    cobound f w = f (fun _ => w 1) - f (fun _ => w 0) := by
  simp only [cobound]
  rw [fin_sum_succ, fin_sum_succ]; simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  have h0 : w ∘ (0 : Fin 2).succAbove = fun _ => w 1 := by funext i; fin_cases i; rfl
  have h1 : w ∘ (Fin.succ (0 : Fin 1)).succAbove = fun _ => w 0 := by funext i; fin_cases i; rfl
  rw [h0, h1]; simp; ring
private lemma cobound1_apply {V R : Type} [CommRing R] (u : Cochain V 1 R) (w : Fin 3 → V) :
    cobound u w = u ![w 1, w 2] - u ![w 0, w 2] + u ![w 0, w 1] := by
  simp only [cobound]; rw [fin_sum_succ, fin_sum_succ, fin_sum_succ]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  have h0 : w ∘ (0 : Fin 3).succAbove = ![w 1, w 2] := by funext i; fin_cases i <;> rfl
  have h1 : w ∘ (1 : Fin 3).succAbove = ![w 0, w 2] := by funext i; fin_cases i <;> rfl
  have h2 : w ∘ (2 : Fin 3).succAbove = ![w 0, w 1] := by funext i; fin_cases i <;> rfl
  change (-1 : R) ^ (0 : ℕ) * u (w ∘ (0 : Fin 3).succAbove) +
    ((-1 : R) ^ (1 : ℕ) * u (w ∘ (1 : Fin 3).succAbove) +
      (-1 : R) ^ (2 : ℕ) * u (w ∘ (2 : Fin 3).succAbove)) = _
  rw [h0, h1, h2]; ring
private lemma cobound2_apply {V R : Type} [CommRing R] (u : Cochain V 2 R) (w : Fin 4 → V) :
    cobound u w =
      u ![w 1, w 2, w 3] - u ![w 0, w 2, w 3] + u ![w 0, w 1, w 3] - u ![w 0, w 1, w 2] := by
  simp only [cobound]; rw [fin_sum_succ, fin_sum_succ, fin_sum_succ, fin_sum_succ]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  have h0 : w ∘ (0 : Fin 4).succAbove = ![w 1, w 2, w 3] := by funext i; fin_cases i <;> rfl
  have h1 : w ∘ (1 : Fin 4).succAbove = ![w 0, w 2, w 3] := by funext i; fin_cases i <;> rfl
  have h2 : w ∘ (2 : Fin 4).succAbove = ![w 0, w 1, w 3] := by funext i; fin_cases i <;> rfl
  have h3 : w ∘ (3 : Fin 4).succAbove = ![w 0, w 1, w 2] := by funext i; fin_cases i <;> rfl
  change (-1 : R) ^ (0 : ℕ) * u (w ∘ (0 : Fin 4).succAbove) +
    ((-1 : R) ^ (1 : ℕ) * u (w ∘ (1 : Fin 4).succAbove) +
      ((-1 : R) ^ (2 : ℕ) * u (w ∘ (2 : Fin 4).succAbove) +
        (-1 : R) ^ (3 : ℕ) * u (w ∘ (3 : Fin 4).succAbove))) = _
  rw [h0, h1, h2, h3]; ring
private lemma cobound3_apply {V R : Type} [CommRing R] (u : Cochain V 3 R) (w : Fin 5 → V) :
    cobound u w = u ![w 1, w 2, w 3, w 4] - u ![w 0, w 2, w 3, w 4] + u ![w 0, w 1, w 3, w 4]
        - u ![w 0, w 1, w 2, w 4] + u ![w 0, w 1, w 2, w 3] := by
  simp only [cobound]; rw [fin_sum_succ, fin_sum_succ, fin_sum_succ, fin_sum_succ, fin_sum_succ]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  have h0 : w ∘ (0 : Fin 5).succAbove = ![w 1, w 2, w 3, w 4] := by funext i; fin_cases i <;> rfl
  have h1 : w ∘ (1 : Fin 5).succAbove = ![w 0, w 2, w 3, w 4] := by funext i; fin_cases i <;> rfl
  have h2 : w ∘ (2 : Fin 5).succAbove = ![w 0, w 1, w 3, w 4] := by funext i; fin_cases i <;> rfl
  have h3 : w ∘ (3 : Fin 5).succAbove = ![w 0, w 1, w 2, w 4] := by funext i; fin_cases i <;> rfl
  have h4 : w ∘ (4 : Fin 5).succAbove = ![w 0, w 1, w 2, w 3] := by funext i; fin_cases i <;> rfl
  change (-1 : R) ^ (0 : ℕ) * u (w ∘ (0 : Fin 5).succAbove) +
    ((-1 : R) ^ (1 : ℕ) * u (w ∘ (1 : Fin 5).succAbove) +
      ((-1 : R) ^ (2 : ℕ) * u (w ∘ (2 : Fin 5).succAbove) +
        ((-1 : R) ^ (3 : ℕ) * u (w ∘ (3 : Fin 5).succAbove) +
          (-1 : R) ^ (4 : ℕ) * u (w ∘ (4 : Fin 5).succAbove)))) = _
  rw [h0, h1, h2, h3, h4]; ring
private lemma cobound_cobound0 {V R : Type} [CommRing R] (f : Cochain V 0 R) (w : Fin 3 → V) :
    cobound (cobound f) w = 0 := by
  simp only [cobound1_apply, cobound0_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
private lemma cobound_cobound2 {V R : Type} [CommRing R] (z : Cochain V 2 R) (w : Fin 5 → V) :
    cobound (cobound z) w = 0 := by
  simp only [cobound3_apply, cobound2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring
private lemma cobound_sub {V R : Type} [CommRing R] {k : ℕ}
    (u₁ u₂ : Cochain V k R) (w : Fin (k + 2) → V) :
    cobound (u₁ - u₂) w = cobound u₁ w - cobound u₂ w := by
  simp only [cobound, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
private def IsCocycleOn {V R : Type} [DecidableEq V] [CommRing R] (P : Finset V → Prop) {k : ℕ}
    (u : Cochain V k R) : Prop :=
  ∀ w : Fin (k + 2) → V, P (Finset.univ.image w) → cobound u w = 0
private def IsCocycle {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    (M : PMan3 V) {k : ℕ} (u : Cochain V k R) : Prop :=
  IsCocycleOn (isSimplex M) u
private def IsCobound1On {V R : Type} [DecidableEq V] [CommRing R] (P : Finset V → Prop)
    (u : Cochain V 1 R) : Prop :=
  ∃ f : V → R, ∀ w : Fin 2 → V, P (Finset.univ.image w) → u w = f (w 1) - f (w 0)
private def IsCobound1 {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    (M : PMan3 V) (u : Cochain V 1 R) : Prop :=
  IsCobound1On (isSimplex M) u
private def IsCobound3 {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    (M : PMan3 V) (u : Cochain V 3 R) : Prop :=
  ∃ z : Cochain V 2 R, ∀ w : Fin 4 → V, isTuple M w → u w = cobound z w
private lemma isCobound3_add {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    {M : PMan3 V} {u₁ u₂ : Cochain V 3 R}
    (h₁ : IsCobound3 M u₁) (h₂ : IsCobound3 M u₂) : IsCobound3 M (u₁ + u₂) := by
  rcases h₁ with ⟨z₁, hz₁⟩; rcases h₂ with ⟨z₂, hz₂⟩; refine ⟨z₁ + z₂, fun w hw => ?_⟩
  simp only [Pi.add_apply, hz₁ w hw, hz₂ w hw, cobound, mul_add, Finset.sum_add_distrib]
private lemma isCobound3_trans {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    {M : PMan3 V} {u₁ u₂ u₃ : Cochain V 3 R}
    (h₁ : IsCobound3 M (u₁ - u₂)) (h₂ : IsCobound3 M (u₂ - u₃)) :
    IsCobound3 M (u₁ - u₃) := by
  have h := isCobound3_add h₁ h₂
  have heq : (u₁ - u₂) + (u₂ - u₃) = u₁ - u₃ := by funext w; simp
  rwa [heq] at h
private def cup12 {V R : Type} [CommRing R]
    (a : Cochain V 1 R) (b : Cochain V 2 R) : Cochain V 3 R :=
  fun w => a ![w 0, w 1] * b ![w 1, w 2, w 3]
private lemma cobound_cup12 {V R : Type} [CommRing R]
    (a : Cochain V 1 R) (b : Cochain V 2 R) (w : Fin 5 → V) :
    cobound (cup12 a b) w = cobound a ![w 0, w 1, w 2] * b ![w 2, w 3, w 4]
        - a ![w 0, w 1] * cobound b ![w 1, w 2, w 3, w 4] := by
  simp only [cobound3_apply, cobound2_apply, cobound1_apply, cup12, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring
private lemma cup12_isCocycle {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    {M : PMan3 V} {a : Cochain V 1 R} {b : Cochain V 2 R}
    (ha : IsCocycle M a) (hb : IsCocycle M b) : IsCocycle M (cup12 a b) := by
  intro w hw; rw [cobound_cup12]
  have h1 : cobound a ![w 0, w 1, w 2] = 0 := ha _ (isSimplex_mono hw fun x hx => by
      simp only [mem_image, mem_univ, true_and] at hx ⊢
      rcases hx with ⟨i, rfl⟩; fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩)
  have h2 : cobound b ![w 1, w 2, w 3, w 4] = 0 := hb _ (isSimplex_mono hw fun x hx => by
      simp only [mem_image, mem_univ, true_and] at hx ⊢
      rcases hx with ⟨i, rfl⟩; fin_cases i
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩)
  rw [h1, h2]; ring
private lemma cup12_isCobound3_of_left {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    {M : PMan3 V} {a : Cochain V 1 R} {b : Cochain V 2 R}
    (ha : IsCobound1 M a) (hb : IsCocycle M b) : IsCobound3 M (cup12 a b) := by
  rcases ha with ⟨f, hf⟩; refine ⟨fun w => f (w 0) * b w, fun w hw => ?_⟩
  have ha01 : a ![w 0, w 1] = f (w 1) - f (w 0) := hf ![w 0, w 1] (isSimplex_mono hw fun x hx => by
      simp only [mem_image, mem_univ, true_and] at hx ⊢
      rcases hx with ⟨i, rfl⟩; fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩)
  have hbw : cobound b w = 0 := hb w hw; rw [cobound2_apply] at hbw
  simp only [cup12, cobound2_apply, ha01, Matrix.cons_val_zero]; linear_combination -f (w 0) * hbw
private def pullback {V' V R : Type} {k : ℕ} (φ : V' → V) (u : Cochain V k R) : Cochain V' k R :=
  fun w => u (φ ∘ w)
private def IsSimplicialOn {V' V : Type} [DecidableEq V]
    (P' : Finset V' → Prop) (P : Finset V → Prop) (φ : V' → V) : Prop :=
  ∀ s : Finset V', P' s → P (s.image φ)
private def IsSimplicial {V' V : Type} [LinearOrder V'] [Fintype V'] [LinearOrder V] [Fintype V]
    (M' : PMan3 V') (M : PMan3 V) (φ : V' → V) : Prop :=
  IsSimplicialOn (isSimplex M') (isSimplex M) φ
private lemma cobound_pullback {V' V R : Type} [CommRing R] {k : ℕ}
    (φ : V' → V) (u : Cochain V k R) (w : Fin (k + 2) → V') :
    cobound (pullback φ u) w = pullback φ (cobound u) w := by
  simp only [cobound, pullback, Function.comp_assoc]
private lemma cobound_smul {V R : Type} [CommRing R] {k : ℕ}
    (c : R) (u : Cochain V k R) : cobound (c • u) = c • cobound u := by
  funext w; simp only [cobound, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
private lemma pullback_isCocycle {V' V R : Type} [LinearOrder V'] [Fintype V']
    [LinearOrder V] [Fintype V] [CommRing R] {M' : PMan3 V'} {M : PMan3 V}
    {φ : V' → V} (hφ : IsSimplicial M' M φ) {k : ℕ} {u : Cochain V k R}
    (hu : IsCocycle M u) : IsCocycle M' (pullback φ u) := by
  intro w hw
  have h : Finset.univ.image (φ ∘ w) = (Finset.univ.image w).image φ := by rw [Finset.image_image]
  exact hu (φ ∘ w) (h ▸ hφ _ hw)
private lemma pullback_isCobound3 {V' V R : Type} [LinearOrder V'] [Fintype V']
    [LinearOrder V] [Fintype V] [CommRing R] {M' : PMan3 V'} {M : PMan3 V}
    {φ : V' → V} (hφ : IsSimplicial M' M φ) {u : Cochain V 3 R}
    (hu : IsCobound3 M u) : IsCobound3 M' (pullback φ u) := by
  rcases hu with ⟨z, hz⟩; refine ⟨pullback φ z, fun w hw => ?_⟩
  have h : Finset.univ.image (φ ∘ w) = (Finset.univ.image w).image φ := by rw [Finset.image_image]
  refine hz (φ ∘ w) ?_
  unfold isTuple; rw [h]; exact hφ _ hw
private lemma pullback_cup12 {V' V R : Type} [CommRing R] (φ : V' → V)
    (a : Cochain V 1 R) (b : Cochain V 2 R) :
    pullback φ (cup12 a b) = cup12 (pullback φ a) (pullback φ b) := by
  funext w; simp only [pullback, cup12, Function.comp_apply]; congr 1
  · congr 1; funext i; fin_cases i <;> rfl
  · congr 1; funext i; fin_cases i <;> rfl
private def ContiguousOn {V' V : Type} [DecidableEq V]
    (P' : Finset V' → Prop) (P : Finset V → Prop) (φ ψ : V' → V) : Prop :=
  ∀ s : Finset V', P' s → P (s.image φ ∪ s.image ψ)
private lemma tuple_mem_union {V' V : Type} [DecidableEq V'] [DecidableEq V]
    {P' : Finset V' → Prop} {P : Finset V → Prop} (hmono : ∀ {a b : Finset V}, P a → b ⊆ a → P b)
    {φ ψ : V' → V} (hc : ContiguousOn P' P φ ψ)
    {n m : ℕ} {w : Fin n → V'} (hw : P' (Finset.univ.image w))
    {g : Fin m → V} (hg : ∀ j, (∃ i, g j = φ (w i)) ∨ (∃ i, g j = ψ (w i))) :
    P (Finset.univ.image g) := by
  refine hmono (hc _ hw) fun x hx => ?_
  rcases mem_image.mp hx with ⟨j, _, rfl⟩; rw [Finset.mem_union]
  rcases hg j with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact Or.inl (hi ▸ mem_image_of_mem φ (mem_image_of_mem w (mem_univ i)))
  · exact Or.inr (hi ▸ mem_image_of_mem ψ (mem_image_of_mem w (mem_univ i)))
private lemma contiguousOn_isCobound1 {V' V R : Type} [DecidableEq V'] [LinearOrder V]
    [Fintype V] [CommRing R] {P' : Finset V' → Prop} {M : PMan3 V}
    {φ ψ : V' → V} (hc : ContiguousOn P' (isSimplex M) φ ψ)
    {u : Cochain V 1 R} (hu : IsCocycle M u) :
    IsCobound1On P' (pullback ψ u - pullback φ u) := by
  refine ⟨fun x => u ![φ x, ψ x], fun w hw => ?_⟩
  have h1 := hu ![φ (w 0), φ (w 1), ψ (w 1)] (tuple_mem_union isSimplex_mono hc hw fun j => by
    fin_cases j
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inr ⟨1, rfl⟩)
  have h2 := hu ![φ (w 0), ψ (w 0), ψ (w 1)] (tuple_mem_union isSimplex_mono hc hw fun j => by
    fin_cases j
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inr ⟨1, rfl⟩)
  rw [cobound1_apply] at h1 h2
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at h1 h2
  simp only [Pi.sub_apply, pullback]
  have eφ : φ ∘ w = ![φ (w 0), φ (w 1)] := by funext i; fin_cases i <;> rfl
  have eψ : ψ ∘ w = ![ψ (w 0), ψ (w 1)] := by funext i; fin_cases i <;> rfl
  rw [eφ, eψ]; linear_combination h2 - h1
private lemma contiguous_isCobound3 {V' V R : Type} [LinearOrder V'] [Fintype V']
    [LinearOrder V] [Fintype V] [CommRing R] {M' : PMan3 V'} {M : PMan3 V}
    {φ ψ : V' → V} (hc : ContiguousOn (isSimplex M') (isSimplex M) φ ψ)
    {u : Cochain V 3 R} (hu : IsCocycle M u) :
    IsCobound3 M' (pullback ψ u - pullback φ u) := by
  refine ⟨fun w => u ![φ (w 0), ψ (w 0), ψ (w 1), ψ (w 2)]
    - u ![φ (w 0), φ (w 1), ψ (w 1), ψ (w 2)]
    + u ![φ (w 0), φ (w 1), φ (w 2), ψ (w 2)], fun w hw => ?_⟩
  have h0 := hu ![φ (w 0), ψ (w 0), ψ (w 1), ψ (w 2), ψ (w 3)]
    (tuple_mem_union isSimplex_mono hc hw fun j => by
      fin_cases j
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inr ⟨1, rfl⟩
      · exact Or.inr ⟨2, rfl⟩
      · exact Or.inr ⟨3, rfl⟩)
  have h1 := hu ![φ (w 0), φ (w 1), ψ (w 1), ψ (w 2), ψ (w 3)]
    (tuple_mem_union isSimplex_mono hc hw fun j => by
      fin_cases j
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inl ⟨1, rfl⟩
      · exact Or.inr ⟨1, rfl⟩
      · exact Or.inr ⟨2, rfl⟩
      · exact Or.inr ⟨3, rfl⟩)
  have h2 := hu ![φ (w 0), φ (w 1), φ (w 2), ψ (w 2), ψ (w 3)]
    (tuple_mem_union isSimplex_mono hc hw fun j => by
      fin_cases j
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inl ⟨1, rfl⟩
      · exact Or.inl ⟨2, rfl⟩
      · exact Or.inr ⟨2, rfl⟩
      · exact Or.inr ⟨3, rfl⟩)
  have h3 := hu ![φ (w 0), φ (w 1), φ (w 2), φ (w 3), ψ (w 3)]
    (tuple_mem_union isSimplex_mono hc hw fun j => by
      fin_cases j
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inl ⟨1, rfl⟩
      · exact Or.inl ⟨2, rfl⟩
      · exact Or.inl ⟨3, rfl⟩
      · exact Or.inr ⟨3, rfl⟩)
  rw [cobound3_apply] at h0 h1 h2 h3
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h0 h1 h2 h3
  simp only [Pi.sub_apply, pullback, cobound2_apply]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have eφ : φ ∘ w = ![φ (w 0), φ (w 1), φ (w 2), φ (w 3)] := by funext i; fin_cases i <;> rfl
  have eψ : ψ ∘ w = ![ψ (w 0), ψ (w 1), ψ (w 2), ψ (w 3)] := by funext i; fin_cases i <;> rfl
  rw [eφ, eψ]; linear_combination h0 - h1 + h2 - h3
private def eval3 {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    (M : PMan3 V) (u : Cochain V 3 R) : R :=
  ∑ t ∈ M.tets, boolSgn R (M.sgn t) * u t
private lemma eval3_cobound {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    (M : PMan3 V) (z : Cochain V 2 R) : eval3 M (cobound z) = 0 := by
  classical
  simp only [eval3, cobound, Finset.mul_sum]
  calc ∑ t ∈ M.tets, ∑ i : Fin 4, boolSgn R (M.sgn t) * ((-1 : R) ^ (i : ℕ) * z (t ∘ i.succAbove))
      = ∑ t ∈ M.tets, ∑ i : Fin 4, ∑ f ∈ M.tets.biUnion (fun t' => Finset.univ.image (face3 t')),
            if face3 t i = f then boolSgn R (M.sgn t) * (-1 : R) ^ (i : ℕ) * z f else 0 := by
        refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun i _ => ?_
        have hmem : face3 t i ∈ M.tets.biUnion (fun t' => Finset.univ.image (face3 t')) :=
          Finset.mem_biUnion.mpr ⟨t, ht, mem_image_of_mem _ (mem_univ i)⟩
        rw [Finset.sum_eq_single (face3 t i) (fun f _ hne => if_neg hne.symm)
          (fun h => absurd hmem h), if_pos rfl, mul_assoc]; rfl
    _ = ∑ f ∈ M.tets.biUnion (fun t' => Finset.univ.image (face3 t')), (∑ t ∈ M.tets, ∑ i : Fin 4,
            if face3 t i = f then boolSgn R (M.sgn t) * (-1 : R) ^ (i : ℕ) else 0) * z f := by
        have h1 : ∀ t ∈ M.tets, (∑ i : Fin 4,
            ∑ f ∈ M.tets.biUnion (fun t' => Finset.univ.image (face3 t')),
              if face3 t i = f then boolSgn R (M.sgn t) * (-1 : R) ^ (i : ℕ) * z f else 0) =
            ∑ f ∈ M.tets.biUnion (fun t' => Finset.univ.image (face3 t')), ∑ i : Fin 4,
                if face3 t i = f then boolSgn R (M.sgn t) * (-1 : R) ^ (i : ℕ) * z f else 0 :=
          fun _ _ => Finset.sum_comm
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => ?_
        simp only [Finset.sum_mul, ite_mul, zero_mul]
    _ = 0 := Finset.sum_eq_zero fun f _ => by
        have hcl := M.closed R f; simp only [face3] at *; rw [hcl, zero_mul]
private lemma eval3_eq_of_isCobound3 {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    {M : PMan3 V} {u₁ u₂ : Cochain V 3 R} (h : IsCobound3 M (u₁ - u₂)) :
    eval3 M u₁ = eval3 M u₂ := by
  rcases h with ⟨z, hz⟩
  have hsub : eval3 M u₁ - eval3 M u₂ = eval3 M (cobound z) := by
    simp only [eval3, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [← Pi.sub_apply, hz t (isSimplex_tet ht)]
  rw [eval3_cobound] at hsub; exact sub_eq_zero.mp hsub
private lemma eval3_contigChain {V' V R : Type} [LinearOrder V'] [Fintype V']
    [LinearOrder V] [Fintype V] [CommRing R] {M' : PMan3 V'} {M : PMan3 V}
    {φ ψ : V' → V} (hc : Relation.ReflTransGen (ContiguousOn (isSimplex M') (isSimplex M)) φ ψ)
    {u : Cochain V 3 R} (hu : IsCocycle M u) :
    eval3 M' (pullback φ u) = eval3 M' (pullback ψ u) := by
  induction hc with
  | refl => rfl
  | tail _ hstep ih =>
    exact ih.trans (eval3_eq_of_isCobound3 (contiguous_isCobound3 hstep hu)).symm

/-! #### Ordered-to-alternating reduction and `H^3(M; R) ≅ R` -/
private def permSignR (R : Type*) [Ring R] {n : ℕ} (σ : Equiv.Perm (Fin n)) : R :=
  if Equiv.Perm.sign σ = 1 then 1 else -1
private lemma permSignR_one (R : Type*) [Ring R] {n : ℕ} :
    permSignR R (1 : Equiv.Perm (Fin n)) = 1 := by
  simp [permSignR]
private lemma permSignR_mul (R : Type*) [Ring R] {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permSignR R (σ * τ) = permSignR R σ * permSignR R τ := by
  have h1 := Int.units_eq_one_or (Equiv.Perm.sign σ)
  have h2 := Int.units_eq_one_or (Equiv.Perm.sign τ); simp only [permSignR, map_mul]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
private lemma permSignR_swap (R : Type*) [Ring R] {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) : permSignR R (Equiv.swap i j) = -1 := by
  rw [permSignR, Equiv.Perm.sign_swap hij]; simp
private lemma perm_conj_swap {α : Type} [DecidableEq α] (τ : Equiv.Perm α) (x y : α) :
    τ * Equiv.swap x y * τ⁻¹ = Equiv.swap (τ x) (τ y) := by
  apply Equiv.ext; intro z
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.swap_apply_def]
  by_cases hx : τ.symm z = x
  · have hzx : z = τ x := by rw [← hx]; exact (Equiv.apply_symm_apply τ z).symm
    rw [if_pos hx, if_pos hzx]
  · have hzx : z ≠ τ x := fun h => hx (by rw [h, Equiv.symm_apply_apply])
    rw [if_neg hx, if_neg hzx]
    by_cases hy : τ.symm z = y
    · have hzy : z = τ y := by rw [← hy]; exact (Equiv.apply_symm_apply τ z).symm
      rw [if_pos hy, if_pos hzy]
    · have hzy : z ≠ τ y := fun h => hy (by rw [h, Equiv.symm_apply_apply])
      rw [if_neg hy, if_neg hzy, Equiv.apply_symm_apply]
private lemma perm_adjSwap_induction {m : ℕ} {P : Equiv.Perm (Fin (m + 1)) → Prop} (hone : P 1)
    (hadj : ∀ (τ : Equiv.Perm (Fin (m + 1))) (a : Fin m),
      P τ → P (τ * Equiv.swap a.castSucc a.succ)) :
    ∀ σ : Equiv.Perm (Fin (m + 1)), P σ := by
  have hdist : ∀ (d : ℕ) (p q : Fin (m + 1)), p < q → q.1 - p.1 = d + 1 →
      ∀ τ, P τ → P (τ * Equiv.swap p q) := by
    intro d
    induction d with
    | zero =>
      intro p q _ hd τ hτ
      let a : Fin m := ⟨p.1, by omega⟩
      have hp : p = a.castSucc := Fin.ext rfl
      have hq : q = a.succ := Fin.ext (by simp [a]; omega)
      rw [hp, hq]; exact hadj τ a hτ
    | succ d ih =>
      intro p q _ hd τ hτ
      let a : Fin m := ⟨q.1 - 1, by omega⟩
      have haq : a.succ = q := Fin.ext (by simp [a]; omega)
      have hpa : p < a.castSucc := by simp only [Fin.lt_def, Fin.val_castSucc, a]; omega
      have hrewrite : τ * Equiv.swap p q =
          ((τ * Equiv.swap a.castSucc a.succ) * Equiv.swap p a.castSucc) *
            Equiv.swap a.castSucc a.succ := by
        have h1 : Equiv.swap a.castSucc a.succ p = p :=
          Equiv.swap_apply_of_ne_of_ne hpa.ne (lt_trans hpa a.castSucc_lt_succ).ne
        have h2 : Equiv.swap a.castSucc a.succ a.castSucc = q := by rw [Equiv.swap_apply_left, haq]
        have hconj : Equiv.swap p q = Equiv.swap a.castSucc a.succ * Equiv.swap p a.castSucc *
              Equiv.swap a.castSucc a.succ := by
          calc Equiv.swap p q
              = Equiv.swap (Equiv.swap a.castSucc a.succ p)
                  (Equiv.swap a.castSucc a.succ a.castSucc) := by rw [h1, h2]
            _ = Equiv.swap a.castSucc a.succ * Equiv.swap p a.castSucc *
                  (Equiv.swap a.castSucc a.succ)⁻¹ := (perm_conj_swap _ _ _).symm
            _ = _ := by rw [Equiv.swap_inv]
        rw [hconj, mul_assoc, mul_assoc, mul_assoc]
      rw [hrewrite]; exact hadj _ a (ih p a.castSucc hpa (by simp [a]; omega) _ (hadj τ a hτ))
  intro σ; refine Equiv.Perm.swap_induction_on σ hone ?_
  intro τ x y hxy hτ
  have hmul : Equiv.swap x y * τ = τ * Equiv.swap (τ.symm x) (τ.symm y) := by
    have : τ * Equiv.swap (τ.symm x) (τ.symm y) * τ⁻¹ = Equiv.swap x y := by
      rw [perm_conj_swap, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    calc Equiv.swap x y * τ = (τ * Equiv.swap (τ.symm x) (τ.symm y) * τ⁻¹) * τ := by rw [this]
      _ = τ * Equiv.swap (τ.symm x) (τ.symm y) := by simp [mul_assoc]
  rw [hmul]
  rcases lt_or_gt_of_ne (fun h : τ.symm x = τ.symm y =>
    hxy (by simpa using congrArg τ h)) with hlt | hgt
  · exact hdist ((τ.symm y).1 - (τ.symm x).1 - 1) _ _ hlt
      (by have h' : (τ.symm x).1 < (τ.symm y).1 := Fin.lt_def.mp hlt; omega) τ hτ
  · rw [Equiv.swap_comm]
    exact hdist ((τ.symm x).1 - (τ.symm y).1 - 1) _ _ hgt
      (by have h' : (τ.symm y).1 < (τ.symm x).1 := Fin.lt_def.mp hgt; omega) τ hτ
private noncomputable def sortTuple {V : Type} [LinearOrder V] {n : ℕ}
    (w : Fin n → V) : Fin n → V :=
  if h : Function.Injective w then
    fun i => ((Finset.univ.image w).orderIsoOfFin
      (by rw [Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_fin]) i).1
  else w
private lemma sortTuple_strictMono {V : Type} [LinearOrder V] {n : ℕ} {w : Fin n → V}
    (hw : Function.Injective w) : StrictMono (sortTuple w) := by
  intro i j hij; simp only [sortTuple, dif_pos hw]
  exact ((Finset.univ.image w).orderIsoOfFin _).strictMono hij
private lemma sortTuple_image {V : Type} [LinearOrder V] {n : ℕ} {w : Fin n → V}
    (hw : Function.Injective w) :
    Finset.univ.image (sortTuple w) = Finset.univ.image w := by
  have hc : (Finset.univ.image w).card = n := by
    rw [Finset.card_image_of_injective _ hw, Finset.card_univ, Fintype.card_fin]
  ext x; constructor
  · intro hx; rcases mem_image.mp hx with ⟨i, _, rfl⟩; simp only [sortTuple, dif_pos hw]
    exact ((Finset.univ.image w).orderIsoOfFin hc i).2
  · intro hx; refine mem_image.mpr ⟨((Finset.univ.image w).orderIsoOfFin hc).symm ⟨x, hx⟩,
      mem_univ _, ?_⟩
    simp only [sortTuple, dif_pos hw]
    exact congrArg Subtype.val (((Finset.univ.image w).orderIsoOfFin hc).apply_symm_apply ⟨x, hx⟩)
private noncomputable def sortPerm {V : Type} [LinearOrder V] {n : ℕ} {w : Fin n → V}
    (hw : Function.Injective w) : Equiv.Perm (Fin n) :=
  let hm : ∀ i : Fin n, sortTuple w i ∈ Finset.univ.image w := fun i => by
    rw [← sortTuple_image hw]; exact mem_image_of_mem (sortTuple w) (mem_univ i)
  Equiv.ofBijective (fun i => Classical.choose (mem_image.mp (hm i)))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ heq => by
      have h1 := (Classical.choose_spec (mem_image.mp (hm i₁))).2
      have h2 := (Classical.choose_spec (mem_image.mp (hm i₂))).2
      exact (sortTuple_strictMono hw).injective (h1.symm.trans ((congrArg w heq).trans h2)), rfl⟩)
private lemma comp_sortPerm {V : Type} [LinearOrder V] {n : ℕ} {w : Fin n → V}
    (hw : Function.Injective w) : w ∘ sortPerm hw = sortTuple w := by
  have hm : ∀ i : Fin n, sortTuple w i ∈ Finset.univ.image w := fun i => by
    rw [← sortTuple_image hw]; exact mem_image_of_mem (sortTuple w) (mem_univ i)
  funext i; exact (Classical.choose_spec (mem_image.mp (hm i))).2
private lemma sortTuple_eq {V : Type} [LinearOrder V] {n : ℕ} {w : Fin n → V}
    (hw : Function.Injective w) (i : Fin n) : sortTuple w i = w (sortPerm hw i) :=
  (congrFun (comp_sortPerm hw) i).symm
private noncomputable def tupleSign {V : Type} [LinearOrder V] (R : Type*) [Ring R] {n : ℕ}
    (w : Fin n → V) : R :=
  if hw : Function.Injective w then permSignR R (sortPerm hw) else 0
private lemma tupleSign_comp_perm {V : Type} [LinearOrder V] (R : Type*) [CommRing R]
    {n : ℕ} {w : Fin n → V} (σ : Equiv.Perm (Fin n)) :
    tupleSign R (w ∘ σ) = permSignR R σ * tupleSign R w := by
  by_cases hw : Function.Injective w
  · have hwσ : Function.Injective (w ∘ σ) := hw.comp σ.injective
    simp only [tupleSign, dif_pos hw, dif_pos hwσ]
    have hst : sortTuple (w ∘ σ) = sortTuple w :=
      strictMono_eq_of_image_eq (sortTuple_strictMono hwσ) (sortTuple_strictMono hw) (by
        rw [sortTuple_image hwσ, sortTuple_image hw]
        ext x; simp only [mem_image, mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simp [hj]⟩⟩)
    have heq : σ * sortPerm hwσ = sortPerm hw := Equiv.ext fun i => hw (by
      have h1 := congrFun (comp_sortPerm hwσ) i
      have h2 := congrFun (comp_sortPerm hw) i
      simp only [Function.comp_apply, Equiv.Perm.mul_apply] at h1 h2 ⊢; rw [h1, hst, h2])
    have hm := congrArg (permSignR R) heq; rw [permSignR_mul] at hm
    have hself : permSignR R σ * permSignR R σ = 1 := by
      rw [← permSignR_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
        simp [permSignR, map_mul, hs]
    calc permSignR R (sortPerm hwσ)
        = permSignR R σ * (permSignR R σ * permSignR R (sortPerm hwσ)) := by
          rw [← mul_assoc, hself, one_mul]
      _ = permSignR R σ * permSignR R (sortPerm hw) := by rw [hm]
  · have hwσ : ¬ Function.Injective (w ∘ σ) := fun h => hw fun a b hab => by
      simpa using h (show (w ∘ σ) (σ.symm a) = (w ∘ σ) (σ.symm b) by simp [hab])
    simp only [tupleSign, dif_neg hw, dif_neg hwσ, mul_zero]
private lemma tupleSign_of_strictMono {V : Type} [LinearOrder V] (R : Type*) [CommRing R]
    {n : ℕ} {w : Fin n → V} (hw : StrictMono w) : tupleSign R w = 1 := by
  simp only [tupleSign, dif_pos hw.injective]
  have hst : sortTuple w = w :=
    strictMono_eq_of_image_eq (sortTuple_strictMono hw.injective) hw (sortTuple_image hw.injective)
  have hid : sortPerm hw.injective = 1 := Equiv.ext fun i => hw.injective (by
    have h1 := congrFun (comp_sortPerm hw.injective) i; simp only [Function.comp_apply, hst] at h1
    exact h1)
  rw [hid, permSignR_one]
private noncomputable def altCochain {V R : Type} [LinearOrder V] [CommRing R] {k : ℕ}
    (u : Cochain V k R) : Cochain V k R :=
  fun w => tupleSign R w * u (sortTuple w)
private lemma altCochain_strictMono {V R : Type} [LinearOrder V] [CommRing R] {k : ℕ}
    (u : Cochain V k R) {w : Fin (k + 1) → V} (hw : StrictMono w) :
    altCochain u w = u w := by
  have hs : sortTuple w = w :=
    strictMono_eq_of_image_eq (sortTuple_strictMono hw.injective) hw (sortTuple_image hw.injective)
  rw [altCochain, tupleSign_of_strictMono R hw, one_mul, hs]
private lemma altCochain_not_inj {V R : Type} [LinearOrder V] [CommRing R] {k : ℕ}
    (u : Cochain V k R) {w : Fin (k + 1) → V} (hw : ¬ Function.Injective w) :
    altCochain u w = 0 := by
  simp [altCochain, tupleSign, dif_neg hw]
private lemma altCochain_comp_perm {V R : Type} [LinearOrder V] [CommRing R] {k : ℕ}
    (u : Cochain V k R) (w : Fin (k + 1) → V) (σ : Equiv.Perm (Fin (k + 1))) :
    altCochain u (w ∘ σ) = permSignR R σ * altCochain u w := by
  by_cases hw : Function.Injective w
  · have hwσ : Function.Injective (w ∘ σ) := hw.comp σ.injective
    have hs : sortTuple (w ∘ σ) = sortTuple w :=
      strictMono_eq_of_image_eq (sortTuple_strictMono hwσ) (sortTuple_strictMono hw) (by
        rw [sortTuple_image hwσ, sortTuple_image hw]
        ext x; simp only [mem_image, mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simp [hj]⟩⟩)
    simp only [altCochain, tupleSign_comp_perm, hs, mul_assoc]
  · have hwσ : ¬ Function.Injective (w ∘ σ) := fun h => hw fun a b hab => by
      simpa using h (show (w ∘ σ) (σ.symm a) = (w ∘ σ) (σ.symm b) by simp [hab])
    simp [altCochain_not_inj u hw, altCochain_not_inj u hwσ]
private lemma cobound_altCochain {V R : Type} [LinearOrder V] [CommRing R] {k : ℕ}
    (u : Cochain V k R) (w : Fin (k + 2) → V) :
    cobound (altCochain u) w = altCochain (cobound u) w := by
  classical
  have hswap : ∀ (v : Fin (k + 2) → V) (a : Fin (k + 1)),
      cobound (altCochain u) (v ∘ Equiv.swap a.castSucc a.succ) = -cobound (altCochain u) v := by
    intro v a
    let τ := Equiv.swap a.castSucc a.succ; simp only [cobound]; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun i _ => τ i) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => τ.injective h) (fun j _ => ⟨τ j, mem_univ _, by simp [τ]⟩) ?_
    intro i _
    by_cases h1 : i = a.castSucc
    · subst h1
      have hτ : τ a.castSucc = a.succ := Equiv.swap_apply_left _ _; rw [hτ]
      have hfn : (v ∘ τ) ∘ a.castSucc.succAbove = v ∘ a.succ.succAbove := by
        funext j; simp only [Function.comp_apply, τ]
        by_cases hj : j < a
        · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hj),
            Fin.succAbove_of_castSucc_lt _ _ (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hj)
              a.castSucc_lt_succ),
            Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_castSucc_iff.mpr hj).ne
              (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hj) a.castSucc_lt_succ).ne]
        · have hle : a ≤ j := le_of_not_gt hj
          rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hle)]
          rcases eq_or_lt_of_le hle with rfl | hgt
          · rw [Fin.succAbove_of_castSucc_lt _ _ a.castSucc_lt_succ, Equiv.swap_apply_right]
          · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt),
              Equiv.swap_apply_of_ne_of_ne (lt_trans a.castSucc_lt_succ
                (Fin.succ_lt_succ_iff.mpr hgt)).ne' (Fin.succ_lt_succ_iff.mpr hgt).ne']
      have hpow : (-1 : R) ^ (a.castSucc : ℕ) = -((-1 : R) ^ (a.succ : ℕ)) := by
        simp [Fin.val_succ, pow_succ]
      rw [hfn, hpow]; ring
    · by_cases h2 : i = a.succ
      · subst h2
        have hτ : τ a.succ = a.castSucc := Equiv.swap_apply_right _ _; rw [hτ]
        have hfn : (v ∘ τ) ∘ a.succ.succAbove = v ∘ a.castSucc.succAbove := by
          funext j; simp only [Function.comp_apply, τ]
          by_cases hj : j < a
          · rw [Fin.succAbove_of_castSucc_lt _ _ (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hj)
                a.castSucc_lt_succ),
              Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hj),
              Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_castSucc_iff.mpr hj).ne
                (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hj) a.castSucc_lt_succ).ne]
          · have hle : a ≤ j := le_of_not_gt hj
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hle)]
            rcases eq_or_lt_of_le hle with rfl | hgt
            · rw [Fin.succAbove_of_castSucc_lt _ _ a.castSucc_lt_succ, Equiv.swap_apply_left]
            · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt),
                Equiv.swap_apply_of_ne_of_ne (lt_trans a.castSucc_lt_succ
                  (Fin.succ_lt_succ_iff.mpr hgt)).ne' (Fin.succ_lt_succ_iff.mpr hgt).ne']
        have hpow : (-1 : R) ^ (a.succ : ℕ) = -((-1 : R) ^ (a.castSucc : ℕ)) := by
          simp [Fin.val_succ, pow_succ]
        rw [hfn, hpow]; ring
      · have hτ : τ i = i := Equiv.swap_apply_of_ne_of_ne h1 h2; rw [hτ]
        obtain ⟨b, hb⟩ : ∃ b : Fin (k + 1), i.succAbove b = a.castSucc :=
          Fin.exists_succAbove_eq (Ne.symm h1)
        obtain ⟨c, hc⟩ : ∃ c : Fin (k + 1), i.succAbove c = a.succ :=
          Fin.exists_succAbove_eq (Ne.symm h2)
        have hbc : b ≠ c := fun h => a.castSucc_lt_succ.ne (hb ▸ hc ▸ congrArg _ h)
        have hfn : (v ∘ τ) ∘ i.succAbove = (v ∘ i.succAbove) ∘ Equiv.swap b c := by
          funext j; simp only [Function.comp_apply, τ]
          by_cases hjb : j = b
          · subst hjb; rw [hb, Equiv.swap_apply_left, Equiv.swap_apply_left, hc]
          · by_cases hjc : j = c
            · subst hjc; rw [hc, Equiv.swap_apply_right, Equiv.swap_apply_right, hb]
            · rw [Equiv.swap_apply_of_ne_of_ne hjb hjc, Equiv.swap_apply_of_ne_of_ne
                (fun h => hjb ((Fin.strictMono_succAbove i).injective (h.trans hb.symm)))
                (fun h => hjc ((Fin.strictMono_succAbove i).injective (h.trans hc.symm)))]
        rw [hfn, altCochain_comp_perm, permSignR_swap R hbc]; ring
  have hperm : ∀ (σ : Equiv.Perm (Fin (k + 2))) (v : Fin (k + 2) → V),
      cobound (altCochain u) (v ∘ σ) = permSignR R σ * cobound (altCochain u) v := by
    intro σ
    refine perm_adjSwap_induction (P := fun σ => ∀ v : Fin (k + 2) → V,
      cobound (altCochain u) (v ∘ σ) = permSignR R σ * cobound (altCochain u) v)
      (fun v => by rw [permSignR_one, one_mul]; rfl) ?_ σ
    intro τ a ih v
    have hcomp : v ∘ (τ * Equiv.swap a.castSucc a.succ) =
        (v ∘ τ) ∘ Equiv.swap a.castSucc a.succ := rfl
    rw [hcomp, hswap, ih, permSignR_mul, permSignR_swap R a.castSucc_lt_succ.ne]; ring
  by_cases hw : Function.Injective w
  · let σ := sortPerm hw
    have hws : w = sortTuple w ∘ σ.symm := by
      funext i
      have h1 := congrFun (comp_sortPerm hw) (σ.symm i); dsimp only [Function.comp_apply] at h1 ⊢
      rw [← h1]; exact congrArg w (Equiv.apply_symm_apply σ i).symm
    conv_lhs => rw [hws]
    rw [hperm σ.symm (sortTuple w)]
    conv_rhs => rw [hws]
    rw [altCochain_comp_perm, altCochain_strictMono _ (sortTuple_strictMono hw)]; congr 1
    simp only [cobound]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [altCochain_strictMono u ((sortTuple_strictMono hw).comp (Fin.strictMono_succAbove i))]
  · rw [altCochain_not_inj _ hw]; simp only [Function.Injective, not_forall] at hw
    rcases hw with ⟨p, q, hpq, hne⟩
    obtain ⟨σ, a, hσ⟩ : ∃ (σ : Equiv.Perm (Fin (k + 2))) (a : Fin (k + 1)),
        (w ∘ σ) a.castSucc = (w ∘ σ) a.succ := by
      have hk : 0 < k + 1 := Nat.succ_pos k
      let a0 : Fin (k + 1) := ⟨0, hk⟩
      let e0 : Fin (k + 2) := a0.castSucc
      let e1 : Fin (k + 2) := a0.succ
      let τ₁ := Equiv.swap e0 p
      let τ₂ := Equiv.swap e1 (τ₁ q); refine ⟨τ₁ * τ₂, a0, ?_⟩
      simp only [Function.comp_apply, Equiv.Perm.mul_apply]
      have hne1 : τ₁ q ≠ e0 := fun h => hne (τ₁.injective (by simpa [τ₁, e0] using h.symm))
      have he0 : τ₁ (τ₂ e0) = p := by
        rw [Equiv.swap_apply_of_ne_of_ne a0.castSucc_lt_succ.ne hne1.symm]
        exact Equiv.swap_apply_left e0 p
      have he1 : τ₁ (τ₂ e1) = q := by
        dsimp only [τ₂, τ₁]; rw [Equiv.swap_apply_left, Equiv.swap_apply_self]
      rw [he0, he1, hpq]
    suffices h0 : cobound (altCochain u) (w ∘ σ) = 0 by
      have := hperm σ w; rw [h0] at this
      have hself : permSignR R σ * permSignR R σ = 1 := by
        rw [← permSignR_mul]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
          simp [permSignR, map_mul, hs]
      calc cobound (altCochain u) w
          = permSignR R σ * (permSignR R σ * cobound (altCochain u) w) := by
            rw [← mul_assoc, hself, one_mul]
        _ = 0 := by rw [← this, mul_zero]
    let v := w ∘ σ; simp only [cobound]
    have hother : ∀ i : Fin (k + 2), i ≠ a.castSucc → i ≠ a.succ →
        altCochain u (v ∘ i.succAbove) = 0 := by
      intro i h1 h2; refine altCochain_not_inj u fun h => a.castSucc_lt_succ.ne ?_
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq (Ne.symm h1)
      obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq (Ne.symm h2)
      have := h (show v (i.succAbove b) = v (i.succAbove c) by rw [hb, hc]; exact hσ)
      rw [← hb, ← hc, this]
    rw [Finset.sum_eq_add a.castSucc a.succ a.castSucc_lt_succ.ne
      (fun i _ ⟨h1, h2⟩ => by rw [hother i h1 h2, mul_zero])
      (fun h => absurd (mem_univ _) h) (fun h => absurd (mem_univ _) h)]
    have hfn : v ∘ a.castSucc.succAbove = v ∘ a.succ.succAbove := by
      funext j; simp only [Function.comp_apply]
      by_cases hj : j < a
      · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hj),
          Fin.succAbove_of_castSucc_lt _ _ (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hj)
            a.castSucc_lt_succ)]
      · rcases eq_or_lt_of_le (le_of_not_gt hj) with rfl | hgt
        · rw [Fin.succAbove_of_le_castSucc _ _ le_rfl,
            Fin.succAbove_of_castSucc_lt _ _ a.castSucc_lt_succ]; exact hσ.symm
        · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hgt.le),
            Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)]
    rw [hfn]; simp [Fin.val_succ, pow_succ]; ring
private def coneCochain {V R : Type} {k : ℕ} (m : V) (u : Cochain V (k + 1) R) : Cochain V k R :=
  fun w => u (Fin.cons m w)
private lemma cobound_coneCochain {V R : Type} [CommRing R] {k : ℕ} (m : V)
    (u : Cochain V (k + 1) R) (w : Fin (k + 2) → V) :
    coneCochain m (cobound u) w + cobound (coneCochain m u) w = u w := by
  simp only [cobound, coneCochain]; rw [fin_sum_succ]
  have h0 : Fin.cons (α := fun _ => V) m w ∘ (0 : Fin (k + 3)).succAbove = w := funext fun j => rfl
  have hs : ∀ i : Fin (k + 2), Fin.cons (α := fun _ => V) m w ∘ i.succ.succAbove =
        Fin.cons (α := fun _ => V) m (w ∘ i.succAbove) := fun i =>
    funext fun j => Fin.cases rfl (fun a => by
      simp only [Function.comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ]) j
  have hsum : (∑ i : Fin (k + 2), (-1 : R) ^ (i.succ : ℕ) * u (Fin.cons m w ∘ i.succ.succAbove)) =
      -(∑ i : Fin (k + 2), (-1 : R) ^ (i : ℕ) * u (Fin.cons m (w ∘ i.succAbove))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hs i, Fin.val_succ, pow_succ]; ring
  rw [h0, hsum]; simp only [Fin.val_zero, pow_zero, one_mul]; ring
private def minTuple {V : Type} [LinearOrder V] {k : ℕ} (w : Fin (k + 1) → V) : V :=
  (Finset.univ.image w).min' ⟨w 0, mem_image_of_mem w (mem_univ 0)⟩
private lemma minTuple_mem {V : Type} [LinearOrder V] {k : ℕ} (w : Fin (k + 1) → V) :
    minTuple w ∈ Finset.univ.image w :=
  Finset.min'_mem _ _
private noncomputable def altHomotopy {V R : Type} [LinearOrder V] [CommRing R] :
    ∀ k : ℕ, Cochain V (k + 1) R → Cochain V k R
  | 0, _ => 0
  | k + 1, u => fun w =>
      let u' := coneCochain (minTuple w) u
      u' w - altCochain u' w - cobound (altHomotopy k u') w
private lemma cobound_cobound {V R : Type} [CommRing R] {k : ℕ}
    (u : Cochain V k R) (w : Fin (k + 3) → V) : cobound (cobound u) w = 0 := by
  simp only [cobound]
  calc ∑ i : Fin (k + 3), (-1 : R) ^ (i : ℕ) *
        ∑ j : Fin (k + 2), (-1 : R) ^ (j : ℕ) * u ((w ∘ i.succAbove) ∘ j.succAbove)
      = ∑ p : Fin (k + 3) × Fin (k + 2), (-1 : R) ^ (p.1 : ℕ) * (-1 : R) ^ (p.2 : ℕ) *
            u ((w ∘ p.1.succAbove) ∘ p.2.succAbove) := by
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by
        let swapP : Fin (k + 3) × Fin (k + 2) → Fin (k + 3) × Fin (k + 2) := fun p =>
          if h : p.2.castSucc < p.1 then
            (p.2.castSucc, p.1.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) h)))
          else
            (p.2.succ, ⟨p.1.1, lt_of_le_of_lt (not_lt.mp h) p.2.isLt⟩)
        refine Finset.sum_involution (fun p _ => swapP p) ?_ ?_
          (fun _ _ => mem_univ _) ?_
        · rintro ⟨i, j⟩ _
          dsimp only [swapP]
          split_ifs with h
          · have hi : i ≠ 0 := Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) h)
            have heq : (w ∘ j.castSucc.succAbove) ∘ (i.pred hi).succAbove =
                (w ∘ i.succAbove) ∘ j.succAbove := by
              funext r; simp only [Function.comp_apply]; congr 1
              have hjlt : j.1 < i.1 := h
              have hip : (i.pred hi).1 = i.1 - 1 := Fin.val_pred i hi; simp only [Fin.succAbove]
              split_ifs <;>
                simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, hip, not_lt] at * <;>
                first | rfl | exact Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
            have hv : ((i.pred hi : Fin (k + 2)) : ℕ) + 1 = (i : ℕ) := by
              rw [Fin.val_pred]
              exact Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi))
            have hp : (-1 : R) ^ (i : ℕ) = -((-1 : R) ^ ((i.pred hi : Fin (k + 2)) : ℕ)) := by
              rw [← hv, pow_succ]; ring
            rw [heq, hp]; simp only [Fin.val_castSucc]; ring
          · have hle : (i : ℕ) ≤ (j : ℕ) := not_lt.mp h
            let i' : Fin (k + 2) := ⟨i.1, lt_of_le_of_lt hle j.isLt⟩
            have heq : (w ∘ j.succ.succAbove) ∘ i'.succAbove = (w ∘ i.succAbove) ∘ j.succAbove := by
              funext r; simp only [Function.comp_apply]; congr 1
              have hip : i'.1 = i.1 := rfl; simp only [Fin.succAbove]
              split_ifs <;>
                simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, hip, not_lt] at * <;>
                first | rfl | exact Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
            have hp : (-1 : R) ^ (j.succ : ℕ) = -((-1 : R) ^ (j : ℕ)) := by
              rw [Fin.val_succ, pow_succ]; ring
            have hi' : (i' : ℕ) = (i : ℕ) := rfl; rw [heq, hp, hi']; ring
        · rintro ⟨i, j⟩ _ _ heq
          dsimp only [swapP] at heq
          split_ifs at heq with h
          · have hv := congrArg (fun p => (p.1 : ℕ)) heq
            have h' : j.1 < i.1 := Fin.lt_def.mp h; dsimp at hv; omega
          · have := congrArg (fun p => (p.1 : ℕ)) heq
            have hle : (i : ℕ) ≤ (j : ℕ) := not_lt.mp h; simp only [Fin.val_succ] at this; omega
        · rintro ⟨i, j⟩ _
          dsimp only [swapP]
          by_cases h : j.castSucc < i
          · rw [dif_pos h]
            have hi : i ≠ 0 := Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) h)
            have h2 : ¬ ((i.pred hi).castSucc < j.castSucc) := by
              simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_pred, not_lt]
              exact Nat.le_pred_of_lt h
            rw [dif_neg h2]; refine Prod.ext (Fin.ext ?_) (Fin.ext rfl)
            have hip : (i.pred hi).1 = i.1 - 1 := Fin.val_pred i hi
            have hpos : 0 < i.1 := Nat.pos_of_ne_zero fun hz => hi (Fin.ext hz)
            change (i.pred hi).1 + 1 = i.1; omega
          · rw [dif_neg h]
            have hle : (i : ℕ) ≤ (j : ℕ) := not_lt.mp h
            have h2 : (⟨i.1, lt_of_le_of_lt hle j.isLt⟩ : Fin (k + 2)).castSucc < j.succ :=
              Nat.lt_succ_of_le hle
            rw [dif_pos h2]; ext <;> simp
private lemma altCochain_sub {V R : Type} [LinearOrder V] [CommRing R] {k : ℕ}
    (u₁ u₂ : Cochain V k R) : altCochain (u₁ - u₂) = altCochain u₁ - altCochain u₂ := by
  funext w; simp [altCochain, mul_sub]
private lemma altHomotopy_sub {V R : Type} [LinearOrder V] [CommRing R] :
    ∀ (k : ℕ) (u₁ u₂ : Cochain V (k + 1) R),
      altHomotopy k (u₁ - u₂) = altHomotopy k u₁ - altHomotopy k u₂
  | 0, _, _ => by funext w; simp [altHomotopy]
  | k + 1, u₁, u₂ => by
    funext w
    have hc : coneCochain (minTuple w) (u₁ - u₂) =
        coneCochain (minTuple w) u₁ - coneCochain (minTuple w) u₂ := rfl
    simp only [altHomotopy, Pi.sub_apply, hc, altCochain_sub, altHomotopy_sub k, cobound_sub]; ring
private lemma altHomotopy_zero_on {V R : Type} [LinearOrder V] [CommRing R] :
    ∀ (k : ℕ) (u : Cochain V (k + 1) R) (w : Fin (k + 1) → V),
      (∀ v : Fin (k + 2) → V, Finset.univ.image v ⊆ Finset.univ.image w → u v = 0) →
      altHomotopy k u w = 0
  | 0, _, _, _ => rfl
  | k + 1, u, w, hu => by
    simp only [altHomotopy]
    have hu' : ∀ v : Fin (k + 2) → V,
        Finset.univ.image v ⊆ Finset.univ.image w → coneCochain (minTuple w) u v = 0 := by
      intro v hv; refine hu (Fin.cons (minTuple w) v) fun x hx => ?_
      rcases mem_image.mp hx with ⟨i, _, rfl⟩
      exact Fin.cases (minTuple_mem w)
        (fun j => hv (mem_image_of_mem v (mem_univ j))) i
    have h1 : coneCochain (minTuple w) u w = 0 := hu' w Finset.Subset.rfl
    have h2 : altCochain (coneCochain (minTuple w) u) w = 0 := by
      by_cases hw : Function.Injective w
      · simp only [altCochain]; rw [hu' (sortTuple w) (sortTuple_image hw).le, mul_zero]
      · exact altCochain_not_inj _ hw
    have h3 : cobound (altHomotopy k (coneCochain (minTuple w) u)) w = 0 := by
      simp only [cobound]; refine Finset.sum_eq_zero fun i _ => ?_
      rw [altHomotopy_zero_on k _ _ fun v hv => hu' v (hv.trans fun x hx => by
        rcases mem_image.mp hx with ⟨j, _, rfl⟩
        exact mem_image_of_mem w (mem_univ _)), mul_zero]
    rw [h1, h2, h3]; ring
private lemma altHomotopy_spec {V R : Type} [LinearOrder V] [CommRing R] :
    ∀ (k : ℕ) (u : Cochain V k R) (w : Fin (k + 1) → V), u w - altCochain u w = (match k with
          | 0 => (0 : R)
          | k' + 1 => cobound (altHomotopy k' u) w)
        + altHomotopy k (cobound u) w
  | 0, u, w => by
    have hw : StrictMono w := fun i j hij =>
      absurd hij (by fin_cases i; fin_cases j; exact lt_irrefl _)
    simp [altCochain_strictMono u hw, altHomotopy]
  | k + 1, u, w => by
    let m := minTuple w
    let v : Cochain V k R := coneCochain m u
    let u' : Cochain V (k + 1) R := coneCochain m (cobound u)
    have hrel_fn : u' = u - cobound v := funext fun x => by
      have h := cobound_coneCochain (k := k) m u x; change u' x = u x - cobound v x
      linear_combination h
    cases k with
    | zero =>
      have hv_eq : altCochain v = v := funext fun x =>
        altCochain_strictMono v (fun i j hij =>
          absurd hij (by fin_cases i; fin_cases j; exact lt_irrefl _))
      have hcb0 : cobound (0 : Cochain V 0 R) w = 0 := by simp [cobound]
      change u w - altCochain u w =
        cobound (0 : Cochain V 0 R) w + (u' w - altCochain u' w - cobound (0 : Cochain V 0 R) w)
      rw [hcb0, hrel_fn, altCochain_sub]
      simp only [Pi.sub_apply, ← cobound_altCochain, hv_eq]; ring
    | succ k' =>
      have hdv : cobound v = u - u' := funext fun x => by simp [hrel_fn]
      have hv_diff : v - altCochain v =
          cobound (altHomotopy k' v) + altHomotopy (k' + 1) (u - u') := funext fun x => by
        have := altHomotopy_spec (k' + 1) v x; rw [hdv] at this; exact this
      have hcb_diff : cobound (v - altCochain v) w =
          cobound (altHomotopy (k' + 1) u) w - cobound (altHomotopy (k' + 1) u') w := by
        have hcc : cobound (cobound (altHomotopy k' v)) w = 0 := cobound_cobound _ w
        rw [hv_diff, altHomotopy_sub]
        simp only [cobound, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub,
          Finset.sum_add_distrib, Finset.sum_sub_distrib] at hcc ⊢
        linear_combination hcc
      change u w - altCochain u w = cobound (altHomotopy (k' + 1) u) w +
          (u' w - altCochain u' w - cobound (altHomotopy (k' + 1) u') w)
      have hu'w : u' w - altCochain u' w =
          (u w - altCochain u w) - cobound (v - altCochain v) w := by
        rw [hrel_fn, altCochain_sub, cobound_sub]
        simp only [Pi.sub_apply, ← cobound_altCochain]; ring
      rw [hu'w, hcb_diff]; ring
private lemma isCobound3_sub_alt {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    {M : PMan3 V} {u : Cochain V 3 R} (hu : IsCocycle M u) :
    IsCobound3 M (u - altCochain u) := by
  refine ⟨altHomotopy 2 u, fun w hw => ?_⟩
  have h := altHomotopy_spec 3 u w
  have h0 : altHomotopy 3 (cobound u) w = 0 :=
    altHomotopy_zero_on 3 (cobound u) w fun v hv => hu v (isSimplex_mono hw hv)
  change u w - altCochain u w = cobound (altHomotopy 2 u) w + altHomotopy 3 (cobound u) w at h
  rw [h0, add_zero] at h; exact h
private noncomputable def elemAlt2 {V R : Type} [LinearOrder V] [CommRing R]
    (f : Fin 3 → V) (c : R) : Cochain V 2 R :=
  altCochain (fun w => if w = f then c else 0)
private lemma cobound_elemAlt2_strictMono {V R : Type} [LinearOrder V] [CommRing R]
    (f : Fin 3 → V) (c : R) {t : Fin 4 → V} (ht : StrictMono t) :
    cobound (elemAlt2 f c) t =
      ∑ i : Fin 4, if face3 t i = f then (-1 : R) ^ (i : ℕ) * c else 0 := by
  simp only [cobound, elemAlt2]; refine Finset.sum_congr rfl fun i _ => ?_
  change (-1 : R) ^ (i : ℕ) * altCochain _ (face3 t i) = _
  rw [altCochain_strictMono _ (face3_strictMono ht i)]
  change (-1 : R) ^ (i : ℕ) * (if face3 t i = f then c else 0) = _
  split_ifs <;> ring
private noncomputable def elemAlt3 {V R : Type} [LinearOrder V] [CommRing R]
    (t₀ : Fin 4 → V) (c : R) : Cochain V 3 R :=
  altCochain (fun w => if w = t₀ then c else 0)
private lemma isCobound3_of_alt_eq {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    {M : PMan3 V} {u₁ u₂ : Cochain V 3 R} (h : ∀ t ∈ M.tets, u₁ t = u₂ t) :
    IsCobound3 M (altCochain u₁ - altCochain u₂) := by
  refine ⟨0, fun w hw => ?_⟩
  simp only [Pi.sub_apply, cobound, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  by_cases hinj : Function.Injective w
  · rcases hw with ⟨t, ht, hwt⟩
    have hsort : sortTuple w = t := by
      refine strictMono_eq_of_image_eq (sortTuple_strictMono hinj) (M.mono t ht)
        (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_)
      · rw [sortTuple_image hinj] at hx; exact hwt hx
      · rw [Finset.card_image_of_injective _ (M.mono t ht).injective,
          Finset.card_image_of_injective _ (sortTuple_strictMono hinj).injective]
    simp only [altCochain, hsort, h t ht, sub_self]
  · simp [altCochain_not_inj _ hinj]
private lemma isCobound3_elemAlt3_diff {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    (M : PMan3 V) {t₁ t₂ : Fin 4 → V} (ht₁ : t₁ ∈ M.tets) (ht₂ : t₂ ∈ M.tets) (c : R) :
    IsCobound3 M (elemAlt3 t₁ (boolSgn R (M.sgn t₁) * c)
      - elemAlt3 t₂ (boolSgn R (M.sgn t₂) * c)) := by
  have hstep : ∀ {a b : Fin 4 → V}, a ∈ M.tets → (∃ i : Fin 4, (M.partner (a, i)).1 = b) →
      IsCobound3 M (elemAlt3 a (boolSgn R (M.sgn a) * c)
        - elemAlt3 b (boolSgn R (M.sgn b) * c)) := by
    rintro a _ ha ⟨i, rfl⟩
    by_cases hab : (M.partner (a, i)).1 = a
    · rw [hab]; exact ⟨0, fun _ _ => by simp [cobound]⟩
    · let q := M.partner (a, i)
      let s : R := boolSgn R (faceSign (M.sgn a) i) * c
      have hcb : IsCobound3 M (cobound (elemAlt2 (face3 a i) s)) := ⟨_, fun _ _ => rfl⟩
      have heq : IsCobound3 M ((elemAlt3 a (boolSgn R (M.sgn a) * c)
          - elemAlt3 q.1 (boolSgn R (M.sgn q.1) * c)) - cobound (elemAlt2 (face3 a i) s)) := by
        have hrew : (elemAlt3 a (boolSgn R (M.sgn a) * c)
            - elemAlt3 q.1 (boolSgn R (M.sgn q.1) * c)) - cobound (elemAlt2 (face3 a i) s) =
            altCochain (fun w => (if w = a then boolSgn R (M.sgn a) * c else 0)
              - (if w = q.1 then boolSgn R (M.sgn q.1) * c else 0))
            - altCochain (cobound (elemAlt2 (face3 a i) s)) := by
          have hca : cobound (elemAlt2 (face3 a i) s) =
              altCochain (cobound (elemAlt2 (face3 a i) s)) := by
            let f : Cochain V 2 R := fun u => if u = face3 a i then s else 0
            have h1 : cobound (altCochain f) = altCochain (cobound f) :=
              funext (cobound_altCochain f)
            change cobound (altCochain f) = altCochain (cobound (altCochain f)); rw [h1]; funext w
            by_cases hw : Function.Injective w
            · have hst := altCochain_strictMono (cobound f) (sortTuple_strictMono hw)
              change altCochain (cobound f) w = tupleSign R w * altCochain (cobound f) (sortTuple w)
              rw [hst]; rfl
            · rw [altCochain_not_inj _ hw, altCochain_not_inj _ hw]
          exact congrArg₂ Sub.sub
            (altCochain_sub (fun w => if w = a then boolSgn R (M.sgn a) * c else 0)
              (fun w => if w = q.1 then boolSgn R (M.sgn q.1) * c else 0)).symm hca
        rw [hrew]; refine isCobound3_of_alt_eq fun t ht => ?_
        rw [cobound_elemAlt2_strictMono _ _ (M.mono t ht)]
        by_cases hta : t = a
        · subst hta
          rw [if_pos rfl, if_neg (Ne.symm hab), sub_zero,
            Finset.sum_eq_single i (fun l _ hl => if_neg fun hf => by
              rcases M.partner_unique t ht i t ht l hf.symm with h1 | h1
              · exact hl (Prod.mk.inj h1).2
              · exact hab (congrArg Prod.fst h1).symm)
              (fun h => absurd (mem_univ i) h), if_pos rfl]
          simp only [s, faceSign_to_ring]
          have hp : (-1 : R) ^ (i : ℕ) * (-1 : R) ^ (i : ℕ) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; simp
          calc boolSgn R (M.sgn t) * c
              = boolSgn R (M.sgn t) * ((-1 : R) ^ (i : ℕ) * (-1 : R) ^ (i : ℕ)) * c := by
                rw [hp, mul_one]
            _ = (-1 : R) ^ (i : ℕ) * (boolSgn R (M.sgn t) * (-1 : R) ^ (i : ℕ) * c) := by ring
        · by_cases htq : t = q.1
          · rw [if_neg hta, if_pos htq, zero_sub,
              Finset.sum_eq_single q.2 (fun l _ hl => if_neg fun hf => by
                rcases M.partner_unique a ha i t ht l hf.symm with h1 | h1
                · exact hta (Prod.mk.inj h1).1
                · exact hl (by simpa [htq] using (Prod.mk.inj h1).2))
                (fun h => absurd (mem_univ q.2) h),
              if_pos (by rw [htq]; exact M.partner_face (a, i) ha)]
            have hsgn : boolSgn R (faceSign (M.sgn q.1) q.2) =
                -boolSgn R (faceSign (M.sgn a) i) := by
              rw [M.partner_sgn (a, i) ha, boolSgn_not]
            have hp : (-1 : R) ^ (q.2 : ℕ) * (-1 : R) ^ (q.2 : ℕ) = 1 := by
              rw [← pow_add, ← two_mul, pow_mul]; simp
            have hq2 : (-1 : R) ^ (q.2 : ℕ) * s = -(boolSgn R (M.sgn q.1) * c) := by
              calc (-1 : R) ^ (q.2 : ℕ) * (boolSgn R (faceSign (M.sgn a) i) * c)
                  = -((-1 : R) ^ (q.2 : ℕ) * boolSgn R (faceSign (M.sgn q.1) q.2) * c) := by
                    rw [hsgn]; ring
                _ = -(boolSgn R (M.sgn q.1) * ((-1 : R) ^ (q.2 : ℕ) * (-1 : R) ^ (q.2 : ℕ)) * c) :=
                    by rw [faceSign_to_ring]; ring
                _ = -(boolSgn R (M.sgn q.1) * c) := by rw [hp, mul_one]
            exact hq2.symm
          · rw [if_neg hta, if_neg htq, sub_zero]
            symm
            refine Finset.sum_eq_zero fun l _ => if_neg fun hf => ?_
            rcases M.partner_unique a ha i t ht l hf.symm with h1 | h1
            · exact hta (Prod.mk.inj h1).1
            · exact htq (Prod.mk.inj h1).1
      have htot := isCobound3_add heq hcb
      have hcan : (elemAlt3 a (boolSgn R (M.sgn a) * c)
          - elemAlt3 q.1 (boolSgn R (M.sgn q.1) * c)) - cobound (elemAlt2 (face3 a i) s)
          + cobound (elemAlt2 (face3 a i) s) =
          elemAlt3 a (boolSgn R (M.sgn a) * c) - elemAlt3 q.1 (boolSgn R (M.sgn q.1) * c) := by
        funext w; simp
      rwa [hcan] at htot
  have hpath := M.dual_conn t₁ ht₁ t₂ ht₂; clear ht₁ ht₂
  induction hpath with
  | refl => exact ⟨0, fun _ _ => by simp [cobound]⟩
  | tail _ hst ih => exact isCobound3_trans ih (hstep hst.1 hst.2)
private lemma isCobound3_of_eval3_zero {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    {M : PMan3 V} {u : Cochain V 3 R} (hu : IsCocycle M u) (he : eval3 M u = 0) :
    IsCobound3 M u := by
  classical
  rcases M.nonempty with ⟨t₀, ht₀⟩
  have h1 : IsCobound3 M (u - altCochain u) := isCobound3_sub_alt hu
  have hsum_fn : ∀ (S : Finset (Fin 4 → V)) (g : (Fin 4 → V) → Cochain V 3 R),
      (∀ t ∈ S, IsCobound3 M (g t)) → IsCobound3 M (fun w => ∑ t ∈ S, g t w) := by
    intro S g; refine Finset.induction_on S (fun _ => ⟨0, fun _ _ => by simp [cobound]⟩) ?_
    intro a s has ih hg
    have hadd := isCobound3_add (hg a (Finset.mem_insert_self a s))
      (ih fun t ht => hg t (Finset.mem_insert_of_mem ht))
    have heq : g a + (fun w => ∑ t ∈ s, g t w) = fun w => ∑ t ∈ insert a s, g t w := by
      funext w; simp [Finset.sum_insert has]
    rwa [heq] at hadd
  have h2 : IsCobound3 M (altCochain u -
      fun w => ∑ t ∈ M.tets, elemAlt3 t (boolSgn R (M.sgn t) * (boolSgn R (M.sgn t) * u t)) w) := by
    have hpull : (fun w => ∑ t ∈ M.tets,
          elemAlt3 t (boolSgn R (M.sgn t) * (boolSgn R (M.sgn t) * u t)) w) =
        altCochain (fun w => if w ∈ M.tets then u w else 0) := by
      funext w; simp only [elemAlt3, altCochain, ← Finset.mul_sum]; congr 1
      by_cases hm : sortTuple w ∈ M.tets
      · rw [if_pos hm, Finset.sum_eq_single (sortTuple w) (fun t _ hne => if_neg hne.symm)
          (fun h => absurd hm h), if_pos rfl, ← mul_assoc, boolSgn_mul_self, one_mul]
      · rw [if_neg hm, Finset.sum_eq_zero fun t ht =>
          if_neg fun (h : sortTuple w = t) => hm (h.symm ▸ ht)]
    rw [hpull]; exact isCobound3_of_alt_eq fun t ht => by rw [if_pos ht]
  have h3 : IsCobound3 M ((fun w => ∑ t ∈ M.tets,
      (elemAlt3 t (boolSgn R (M.sgn t) * (boolSgn R (M.sgn t) * u t)) w
        - elemAlt3 t₀ (boolSgn R (M.sgn t₀) * (boolSgn R (M.sgn t) * u t)) w))) :=
    hsum_fn M.tets _ fun t ht => isCobound3_elemAlt3_diff M ht ht₀ (boolSgn R (M.sgn t) * u t)
  have hzero : (fun w => ∑ t ∈ M.tets,
      elemAlt3 t₀ (boolSgn R (M.sgn t₀) * (boolSgn R (M.sgn t) * u t)) w) = 0 := by
    funext w; simp only [elemAlt3, altCochain, ← Finset.mul_sum]
    have hsum0 : (∑ t ∈ M.tets, if sortTuple w = t₀ then
          boolSgn R (M.sgn t₀) * (boolSgn R (M.sgn t) * u t) else 0) = 0 := by
      split_ifs
      · rw [← Finset.mul_sum]; change boolSgn R (M.sgn t₀) * eval3 M u = 0; rw [he, mul_zero]
      · simp
    rw [hsum0, mul_zero]; rfl
  have h12 := isCobound3_trans h1 h2
  have h123 := isCobound3_add h12 h3
  have hfin : (u - fun w => ∑ t ∈ M.tets,
      elemAlt3 t (boolSgn R (M.sgn t) * (boolSgn R (M.sgn t) * u t)) w) +
      (fun w => ∑ t ∈ M.tets, (elemAlt3 t (boolSgn R (M.sgn t) * (boolSgn R (M.sgn t) * u t)) w
          - elemAlt3 t₀ (boolSgn R (M.sgn t₀) * (boolSgn R (M.sgn t) * u t)) w)) = u := by
    funext w
    have hz := congrFun hzero w
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_sub_distrib, Pi.zero_apply] at hz ⊢
    linear_combination -hz
  rwa [hfin] at h123
private lemma isCobound3_sub_of_eval3_eq {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    {M : PMan3 V} {u₁ u₂ : Cochain V 3 R}
    (hu₁ : IsCocycle M u₁) (hu₂ : IsCocycle M u₂) (he : eval3 M u₁ = eval3 M u₂) :
    IsCobound3 M (u₁ - u₂) := by
  refine isCobound3_of_eval3_zero (fun w hw => ?_) ?_
  · rw [cobound_sub, hu₁ w hw, hu₂ w hw, sub_self]
  · simp only [eval3, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    change eval3 M u₁ - eval3 M u₂ = 0; rw [he, sub_self]

/-! ### Section 2: The initial 3-sphere `K_0 = ∂Δ^4` on `Fin 5` -/
private def sphere3Raw (j : Fin 5) (i : Fin 4) : Fin 5 × Fin 4 := let b : Fin 5 := j.succAbove i
  if hlt : (j : ℕ) < (b : ℕ) then
    (b, ⟨j.1, lt_of_lt_of_le hlt (Nat.le_pred_of_lt b.isLt)⟩)
  else
    (b, ⟨j.1 - 1, by have := j.isLt; omega⟩)
private noncomputable def sphere3Partner (p : (Fin 4 → Fin 5) × Fin 4) : (Fin 4 → Fin 5) × Fin 4 :=
  if h : ∃ j : Fin 5, p.1 = j.succAbove then
    let q := sphere3Raw (Classical.choose h) p.2
    (q.1.succAbove, q.2)
  else p
private lemma sphere3_succAbove_inj : Function.Injective (fun j : Fin 5 => j.succAbove) := by
  intro j₁ j₂ h; by_contra hne
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
  have : j₁.succAbove i = j₁ := (congrFun h i).trans hi; exact Fin.succAbove_ne j₁ i this
private lemma sphere3Partner_eq (j : Fin 5) (i : Fin 4) :
    sphere3Partner (j.succAbove, i) = ((sphere3Raw j i).1.succAbove, (sphere3Raw j i).2) := by
  have hex : ∃ j' : Fin 5, j.succAbove = j'.succAbove := ⟨j, rfl⟩
  have hj : Classical.choose hex = j := sphere3_succAbove_inj (Classical.choose_spec hex).symm
  simp only [sphere3Partner, dif_pos hex, hj]
private noncomputable def sphere3 : PMan3 (Fin 5) where
  tets := Finset.univ.image (fun j : Fin 5 => j.succAbove)
  sgn t := if h : ∃ j : Fin 5, t = j.succAbove then (Classical.choose h).1 % 2 == 0 else true
  nonempty := ⟨(0 : Fin 5).succAbove, mem_image_of_mem _ (mem_univ 0)⟩
  mono t ht := by
    rcases mem_image.mp ht with ⟨j, _, rfl⟩; exact Fin.strictMono_succAbove j
  partner := sphere3Partner
  partner_mem p hp := by
    rcases p with ⟨t, i⟩; rcases mem_image.mp hp with ⟨j, _, rfl⟩; rw [sphere3Partner_eq]
    exact mem_image_of_mem _ (mem_univ _)
  partner_inv p hp := by
    rcases p with ⟨t, i⟩; rcases mem_image.mp hp with ⟨j, _, rfl⟩
    rw [sphere3Partner_eq, sphere3Partner_eq]
    have hraw : sphere3Raw (sphere3Raw j i).1 (sphere3Raw j i).2 = (j, i) := by
      fin_cases j <;> fin_cases i <;> rfl
    rw [hraw]
  partner_face p hp := by
    rcases p with ⟨t, i⟩; rcases mem_image.mp hp with ⟨j, _, rfl⟩; rw [sphere3Partner_eq]
    fin_cases j <;> fin_cases i <;> (funext r; fin_cases r <;> rfl)
  partner_unique t₁ ht₁ i₁ t₂ ht₂ i₂ hf := by
    by_cases hne : (t₂, i₂) = (t₁, i₁)
    · exact Or.inl hne
    · right
      rcases mem_image.mp ht₁ with ⟨j₁, _, rfl⟩
      rcases mem_image.mp ht₂ with ⟨j₂, _, rfl⟩; rw [sphere3Partner_eq]
      have hj_ne : j₁ ≠ j₂ := fun hj => by
        subst hj
        have hi : i₁ = i₂ := by
          by_contra hni
          rcases Fin.exists_succAbove_eq hni with ⟨r, hr⟩
          have hm : j₁.succAbove i₁ ∈ Finset.univ.image (j₁.succAbove ∘ i₂.succAbove) :=
            hr ▸ mem_image_of_mem (j₁.succAbove ∘ i₂.succAbove) (mem_univ r)
          change j₁.succAbove i₁ ∈ Finset.univ.image (face3 j₁.succAbove i₂) at hm; rw [← hf] at hm
          rcases mem_image.mp hm with ⟨r', _, hr'⟩
          exact Fin.succAbove_ne i₁ r' (Fin.succAbove_right_injective hr')
        exact hne (Prod.ext rfl hi.symm)
      have hj2_eq : j₂ = j₁.succAbove i₁ := by
        by_contra h2
        rcases Fin.exists_succAbove_eq hj_ne.symm with ⟨i', hi'⟩
        have hni : i' ≠ i₁ := fun he => h2 (hi'.symm.trans (congrArg j₁.succAbove he))
        rcases Fin.exists_succAbove_eq hni with ⟨r, hr⟩
        have h1 : j₁.succAbove (i₁.succAbove r) = j₂ := by rw [hr, hi']
        have h2' := congrFun hf r; exact Fin.succAbove_ne j₂ (i₂.succAbove r) (h2'.symm.trans h1)
      have hi2_eq : j₂.succAbove i₂ = j₁ := by
        rcases Fin.exists_succAbove_eq hj_ne with ⟨i', hi'⟩; by_contra hni
        have hni' : i' ≠ i₂ := fun he => hni (he ▸ hi')
        rcases Fin.exists_succAbove_eq hni' with ⟨r, hr⟩
        have h1 : j₂.succAbove (i₂.succAbove r) = j₁ := by rw [hr, hi']
        have h2' := congrFun hf r; exact Fin.succAbove_ne j₁ (i₁.succAbove r) (h2'.trans h1)
      have hraw : sphere3Raw j₁ i₁ = (j₂, i₂) := by
        subst hj2_eq
        fin_cases j₁ <;> fin_cases i₁ <;> fin_cases i₂ <;>
          first | rfl | exact absurd (congrArg Fin.val hi2_eq) (by dsimp [Fin.succAbove]; omega)
      have e1 : (sphere3Raw j₁ i₁).1 = j₂ := congrArg Prod.fst hraw
      have e2 : (sphere3Raw j₁ i₁).2 = i₂ := congrArg Prod.snd hraw
      exact Prod.ext (congrArg Fin.succAbove e1.symm) e2.symm
  partner_sgn p hp := by
    rcases p with ⟨t, i⟩; rcases mem_image.mp hp with ⟨j, _, rfl⟩
    have hs : ∀ k : Fin 5, (if h : ∃ j' : Fin 5, k.succAbove = j'.succAbove
          then (Classical.choose h).1 % 2 == 0 else true) = (k.1 % 2 == 0) := by
      intro k
      have hk : ∃ j' : Fin 5, k.succAbove = j'.succAbove := ⟨k, rfl⟩
      rw [dif_pos hk, sphere3_succAbove_inj (Classical.choose_spec hk).symm]
    rw [sphere3Partner_eq]; dsimp only; rw [hs, hs]
    fin_cases j <;> fin_cases i <;> rfl
  dual_conn t₁ ht₁ t₂ ht₂ := by
    rcases mem_image.mp ht₁ with ⟨j₁, _, rfl⟩
    rcases mem_image.mp ht₂ with ⟨j₂, _, rfl⟩
    by_cases h : j₁ = j₂
    · subst h; exact Relation.ReflTransGen.refl
    · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (Ne.symm h)
      refine Relation.ReflTransGen.single
        ⟨mem_image_of_mem _ (mem_univ j₁), i, ?_⟩
      rw [sphere3Partner_eq]; fin_cases j₁ <;> fin_cases j₂ <;> fin_cases i <;>
        first | rfl | exact absurd (congrArg Fin.val hi) (by dsimp [Fin.succAbove]; omega)
private noncomputable def omega0 (R : Type) [CommRing R] : Cochain (Fin 5) 3 R :=
  elemAlt3 (0 : Fin 5).succAbove 1
private lemma omega0_isCocycle (R : Type) [CommRing R] : IsCocycle sphere3 (omega0 R) := by
  intro w hw; simp only [omega0, elemAlt3, cobound_altCochain]
  refine altCochain_not_inj _ fun hinj => ?_
  have hcard : (Finset.univ.image w).card = 5 := by
    rw [Finset.card_image_of_injective _ hinj]; simp
  exact absurd (isSimplex_card_le hw) (by omega)
private lemma eval3_omega0 (R : Type) [CommRing R] : eval3 sphere3 (omega0 R) = 1 := by
  have hmem : (0 : Fin 5).succAbove ∈ sphere3.tets := mem_image_of_mem _ (mem_univ 0)
  rw [eval3, Finset.sum_eq_single (0 : Fin 5).succAbove ?_ (fun h => absurd hmem h)]
  · have hex : ∃ j : Fin 5, (0 : Fin 5).succAbove = j.succAbove := ⟨0, rfl⟩
    have hj : Classical.choose hex = 0 := sphere3_succAbove_inj (Classical.choose_spec hex).symm
    have hsgn : sphere3.sgn (0 : Fin 5).succAbove = true := by
      change (if h : ∃ j : Fin 5, (0 : Fin 5).succAbove = j.succAbove
        then (Classical.choose h).1 % 2 == 0 else true) = true
      rw [dif_pos hex, hj]; rfl
    rw [hsgn, omega0, elemAlt3, altCochain_strictMono _ (Fin.strictMono_succAbove 0), if_pos rfl]
    simp [boolSgn]
  · intro t ht hne
    rw [omega0, elemAlt3, altCochain_strictMono _ (sphere3.mono t ht), if_neg hne, mul_zero]
private lemma sphere3_h1_zero (R : Type) [CommRing R] {z : Cochain (Fin 5) 1 R}
    (hz : IsCocycle sphere3 z) : IsCobound1 sphere3 z := by
  refine ⟨fun v => z ![0, v], fun w hw => ?_⟩
  have hmem : ∀ a b c : Fin 5, ({a, b, c} : Finset (Fin 5)) ≠ Finset.univ ∧
      isSimplex sphere3 {a, b, c} := by
    intro a b c
    have hle : ({a, b, c} : Finset (Fin 5)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
    have hcompl : (Finset.univ \ {a, b, c} : Finset (Fin 5)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro he
      have hsub : (Finset.univ : Finset (Fin 5)) ⊆ {a, b, c} :=
        Finset.sdiff_eq_empty_iff_subset.mp he
      have := Finset.card_le_card hsub; simp at this; omega
    rcases hcompl with ⟨j, hj⟩
    have hj' : j ∉ ({a, b, c} : Finset (Fin 5)) := (Finset.mem_sdiff.mp hj).2
    refine ⟨fun he => hj' (he ▸ mem_univ j), j.succAbove,
      mem_image_of_mem _ (mem_univ j), fun x hx => ?_⟩
    have hxj : x ≠ j := fun h => hj' (h ▸ hx)
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hxj
    exact mem_image.mpr ⟨i, mem_univ _, hi⟩
  have hcoc : cobound z ![0, w 0, w 1] = 0 := hz ![0, w 0, w 1] (by
    refine isSimplex_mono (hmem 0 (w 0) (w 1)).2 fun x hx => ?_
    rcases mem_image.mp hx with ⟨i, _, rfl⟩
    fin_cases i <;> simp)
  rw [cobound1_apply] at hcoc
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at hcoc
  have ew : w = ![w 0, w 1] := by funext i; fin_cases i <;> rfl
  conv_lhs => rw [ew]
  linear_combination hcoc

/-! ### Section 3: Explicit punctured lens-space simplicial blocks `W_p` (`p ≥ 3` prime) -/
private abbrev SidePat (m : ℕ) := { ki : Fin 3 × Fin m // ki.1.1 = 0 → ki.2.1 = 0 }
private def sideEmpty {m : ℕ} (hm : 0 < m) : SidePat m := ⟨((0 : Fin 3), ⟨0, hm⟩), fun _ => rfl⟩
private def sideSingle {m : ℕ} (x : Fin m) : SidePat m := ⟨((1 : Fin 3), x), fun h => by cases h⟩
private def sideEdge {m : ℕ} (x : Fin m) : SidePat m := ⟨((2 : Fin 3), x), fun h => by cases h⟩
private def memSide {m : ℕ} (s : SidePat m) (x : Fin m) : Prop := (s.1.1.1 = 1 ∧ x.1 = s.1.2.1) ∨
    (s.1.1.1 = 2 ∧ (x.1 = s.1.2.1 ∨ x.1 = (s.1.2.1 + 1) % m))
private lemma memSide_ext {m : ℕ} (hm : 3 ≤ m) {s₁ s₂ : SidePat m}
    (h : ∀ x : Fin m, memSide s₁ x ↔ memSide s₂ x) : s₁ = s₂ := by
  rcases s₁ with ⟨⟨k₁, i₁⟩, hk₁⟩; rcases s₂ with ⟨⟨k₂, i₂⟩, hk₂⟩
  have h1 := k₁.isLt; have h2 := k₂.isLt; have hi1 := i₁.isLt; have hi2 := i₂.isLt
  have hiff : ∀ a (ha : a < m),
      ((k₁.1 = 1 ∧ a = i₁.1) ∨ (k₁.1 = 2 ∧ (a = i₁.1 ∨ a = (i₁.1 + 1) % m))) ↔
      ((k₂.1 = 1 ∧ a = i₂.1) ∨ (k₂.1 = 2 ∧ (a = i₂.1 ∨ a = (i₂.1 + 1) % m))) :=
    fun a ha => h ⟨a, ha⟩
  have hsucc_ne : ∀ a < m, (a + 1) % m ≠ a := fun a ha => by
    by_cases hlt : a + 1 < m
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have : a + 1 = m := by omega
      rw [this, Nat.mod_self]; omega
  have hsucc2_ne : ∀ a < m, ((a + 1) % m + 1) % m ≠ a := fun a ha => by
    by_cases h1' : a + 1 < m
    · rw [Nat.mod_eq_of_lt h1']
      by_cases h2' : a + 2 < m
      · rw [Nat.mod_eq_of_lt h2']; omega
      · have : a + 2 = m := by omega
        rw [this, Nat.mod_self]; omega
    · have : a + 1 = m := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
  apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
  · by_cases z1 : k₁.1 = 0
    · by_cases z2 : k₂.1 = 0
      · exact z1.trans z2.symm
      · have hm2 := (hiff i₂.1 hi2).mpr (by omega); omega
    · by_cases z2 : k₂.1 = 0
      · have hm1 := (hiff i₁.1 hi1).mp (by omega); omega
      · by_cases o1 : k₁.1 = 1
        · by_cases o2 : k₂.1 = 1
          · exact o1.trans o2.symm
          · have t2 : k₂.1 = 2 := by omega
            have ha := (hiff i₂.1 hi2).mpr (Or.inr ⟨t2, Or.inl rfl⟩)
            have hb := (hiff ((i₂.1 + 1) % m) (Nat.mod_lt _ (by omega))).mpr
              (Or.inr ⟨t2, Or.inr rfl⟩)
            have := hsucc_ne i₂.1 hi2; omega
        · have t1 : k₁.1 = 2 := by omega
          by_cases o2 : k₂.1 = 1
          · have ha := (hiff i₁.1 hi1).mp (Or.inr ⟨t1, Or.inl rfl⟩)
            have hb := (hiff ((i₁.1 + 1) % m) (Nat.mod_lt _ (by omega))).mp
              (Or.inr ⟨t1, Or.inr rfl⟩)
            have := hsucc_ne i₁.1 hi1; omega
          · have t2 : k₂.1 = 2 := by omega
            exact t1.trans t2.symm
  · by_cases z1 : k₁.1 = 0
    · by_cases z2 : k₂.1 = 0
      · rw [hk₁ z1, hk₂ z2]
      · have := (hiff i₂.1 hi2).mpr (by omega); omega
    · by_cases o1 : k₁.1 = 1
      · have ha := (hiff i₁.1 hi1).mp (Or.inl ⟨o1, rfl⟩); rcases ha with ⟨_, he⟩ | ⟨t2, _⟩
        · exact he
        · have hb := (hiff i₂.1 hi2).mpr (Or.inr ⟨t2, Or.inl rfl⟩)
          have hc := (hiff ((i₂.1 + 1) % m) (Nat.mod_lt _ (by omega))).mpr
            (Or.inr ⟨t2, Or.inr rfl⟩)
          have := hsucc_ne i₂.1 hi2; omega
      · have t1 : k₁.1 = 2 := by omega
        have ha := (hiff i₁.1 hi1).mp (Or.inr ⟨t1, Or.inl rfl⟩)
        have hb := (hiff ((i₁.1 + 1) % m) (Nat.mod_lt _ (by omega))).mp (Or.inr ⟨t1, Or.inr rfl⟩)
        rcases ha with ⟨o2, he1⟩ | ⟨_, he1 | he1⟩
        · have := hsucc_ne i₁.1 hi1; omega
        · exact he1
        · rcases hb with ⟨_, _⟩ | ⟨_, he2 | he2⟩
          · omega
          · exact absurd (he2.symm.trans (by rw [he1])) (hsucc2_ne i₂.1 hi2).symm
          · exact absurd (by rw [← he1] at he2; exact he2) (hsucc_ne i₁.1 hi1)
private def shiftSide {p : ℕ} (k : ℕ) (s : SidePat (3 * p)) : SidePat (3 * p) :=
  if h : s.1.1.1 = 0 then s
  else ⟨(s.1.1, ⟨(s.1.2.1 + 3 * k) % (3 * p), Nat.mod_lt _ (by have := s.1.2.isLt; omega)⟩),
    fun h0 => absurd h0 h⟩
private lemma memSide_shiftSide {p : ℕ} (hp : 1 ≤ p) (k : ℕ) (s : SidePat (3 * p))
    (x : Fin (3 * p)) :
    memSide (shiftSide k s) x ↔
      ∃ y : Fin (3 * p), memSide s y ∧ x.1 = (y.1 + 3 * k) % (3 * p) := by
  by_cases h0 : s.1.1.1 = 0
  · rw [shiftSide, dif_pos h0]; constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
    · rintro ⟨_, (⟨h, _⟩ | ⟨h, _⟩), _⟩ <;> omega
  · simp only [shiftSide, dif_neg h0, memSide]; constructor
    · rintro (⟨h1, hx⟩ | ⟨h2, hx | hx⟩)
      · exact ⟨s.1.2, Or.inl ⟨h1, rfl⟩, hx⟩
      · exact ⟨s.1.2, Or.inr ⟨h2, Or.inl rfl⟩, hx⟩
      · refine ⟨⟨(s.1.2.1 + 1) % (3 * p), Nat.mod_lt _ (by omega)⟩, Or.inr ⟨h2, Or.inr rfl⟩, ?_⟩
        dsimp only; rw [hx, Nat.mod_add_mod, Nat.mod_add_mod,
          show s.1.2.1 + 3 * k + 1 = s.1.2.1 + 1 + 3 * k by omega]
    · rintro ⟨y, (⟨h1, hy⟩ | ⟨h2, hy | hy⟩), hx⟩
      · exact Or.inl ⟨h1, by rw [hx, hy]⟩
      · exact Or.inr ⟨h2, Or.inl (by rw [hx, hy])⟩
      · refine Or.inr ⟨h2, Or.inr ?_⟩
        have h1 : ((s.1.2.1 + 3 * k) % (3 * p) + 1) % (3 * p) =
            (s.1.2.1 + 3 * k + 1) % (3 * p) := Nat.mod_add_mod _ _ _
        rw [h1, hx, hy, Nat.mod_add_mod, show s.1.2.1 + 1 + 3 * k = s.1.2.1 + 3 * k + 1 by omega]
private lemma shiftSide_add {p : ℕ} (a b : ℕ) (s : SidePat (3 * p)) :
    shiftSide a (shiftSide b s) = shiftSide (b + a) s := by
  by_cases h0 : s.1.1.1 = 0
  · simp [shiftSide, h0]
  · have h0' : (shiftSide b s).1.1.1 ≠ 0 := by simp [shiftSide, h0]
    conv_lhs => rw [shiftSide, dif_neg h0']
    conv_lhs => simp only [shiftSide, dif_neg h0]
    conv_rhs => rw [shiftSide, dif_neg h0]
    apply Subtype.ext; refine Prod.ext rfl (Fin.ext ?_)
    dsimp only; rw [Nat.mod_add_mod, Nat.mul_add, Nat.add_assoc]
private lemma shiftSide_mul_p {p : ℕ} (s : SidePat (3 * p)) : shiftSide p s = s := by
  by_cases h0 : s.1.1.1 = 0
  · simp [shiftSide, h0]
  · simp only [shiftSide, dif_neg h0]; apply Subtype.ext; refine Prod.ext rfl (Fin.ext ?_)
    simp [Nat.add_mod_right, Nat.mod_eq_of_lt s.1.2.isLt]
private lemma shiftSide_mod {p : ℕ} (k : ℕ) (s : SidePat (3 * p)) :
    shiftSide (k % p) s = shiftSide k s := by
  by_cases h0 : s.1.1.1 = 0
  · simp [shiftSide, h0]
  · simp only [shiftSide, dif_neg h0]; apply Subtype.ext; refine Prod.ext rfl (Fin.ext ?_)
    dsimp only
    conv_rhs => rw [← Nat.div_add_mod k p]
    rw [show s.1.2.1 + 3 * (p * (k / p) + k % p) =
      s.1.2.1 + 3 * (k % p) + 3 * p * (k / p) by ring, Nat.add_mul_mod_self_left]
private abbrev JoinV (p : ℕ) :=
  { ab : SidePat (3 * p) × SidePat (3 * p) // ab.1.1.1.1 ≠ 0 ∨ ab.2.1.1.1 ≠ 0 }
private def joinCard {p : ℕ} (v : JoinV p) : ℕ := v.1.1.1.1.1 + v.1.2.1.1.1
private def joinKey {p : ℕ} (v : JoinV p) : ℕ := let m := 3 * p + 1
  (((joinCard v * 3 + v.1.1.1.1.1) * m + v.1.1.1.2.1) * 3 + v.1.2.1.1.1) * m + v.1.2.1.2.1
private lemma joinKey_inj {p : ℕ} : Function.Injective (@joinKey p) := by
  intro u v h; dsimp only [joinKey] at h
  have hu1 := u.1.1.1.1.isLt; have hu2 := u.1.1.1.2.isLt
  have hu3 := u.1.2.1.1.isLt; have hu4 := u.1.2.1.2.isLt
  have hv1 := v.1.1.1.1.isLt; have hv2 := v.1.1.1.2.isLt
  have hv3 := v.1.2.1.1.isLt; have hv4 := v.1.2.1.2.isLt
  have hmod_right : ∀ a b : ℕ, b < 3 * p + 1 → (a * (3 * p + 1) + b) % (3 * p + 1) = b :=
    fun a b hb => by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have e4 : u.1.2.1.2.1 = v.1.2.1.2.1 := by
    have := congrArg (· % (3 * p + 1)) h
    rw [hmod_right _ _ (by omega), hmod_right _ _ (by omega)] at this; exact this
  have h' : ((joinCard u * 3 + u.1.1.1.1.1) * (3 * p + 1) + u.1.1.1.2.1) * 3 + u.1.2.1.1.1 =
      ((joinCard v * 3 + v.1.1.1.1.1) * (3 * p + 1) + v.1.1.1.2.1) * 3 + v.1.2.1.1.1 :=
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < 3 * p + 1) (by omega)
  have e3 : u.1.2.1.1.1 = v.1.2.1.1.1 := by omega
  have h'' : (joinCard u * 3 + u.1.1.1.1.1) * (3 * p + 1) + u.1.1.1.2.1 =
      (joinCard v * 3 + v.1.1.1.1.1) * (3 * p + 1) + v.1.1.1.2.1 := by omega
  have e2 : u.1.1.1.2.1 = v.1.1.1.2.1 := by
    have := congrArg (· % (3 * p + 1)) h''
    rw [hmod_right _ _ (by omega), hmod_right _ _ (by omega)] at this; exact this
  have h''' : joinCard u * 3 + u.1.1.1.1.1 = joinCard v * 3 + v.1.1.1.1.1 :=
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < 3 * p + 1) (by omega)
  have e1 : u.1.1.1.1.1 = v.1.1.1.1.1 := by omega
  apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> apply Prod.ext <;> apply Fin.ext
  · exact e1
  · exact e2
  · exact e3
  · exact e4
private lemma joinKey_lt_of_card_lt {p : ℕ} {u v : JoinV p} (h : joinCard u < joinCard v) :
    joinKey u < joinKey v := by
  dsimp only [joinKey]
  have hu1 := u.1.1.1.1.isLt; have hu2 := u.1.1.1.2.isLt
  have hu3 := u.1.2.1.1.isLt; have hu4 := u.1.2.1.2.isLt
  have h1 : joinCard u * 3 + u.1.1.1.1.1 < joinCard v * 3 + v.1.1.1.1.1 := by omega
  have h2 : (joinCard u * 3 + u.1.1.1.1.1) * (3 * p + 1) + u.1.1.1.2.1 <
      (joinCard v * 3 + v.1.1.1.1.1) * (3 * p + 1) + v.1.1.1.2.1 := by nlinarith
  have h3 : ((joinCard u * 3 + u.1.1.1.1.1) * (3 * p + 1) + u.1.1.1.2.1) * 3 + u.1.2.1.1.1 <
      ((joinCard v * 3 + v.1.1.1.1.1) * (3 * p + 1) + v.1.1.1.2.1) * 3 + v.1.2.1.1.1 := by omega
  nlinarith
private def joinAnchor {p : ℕ} (v : JoinV p) : ℕ :=
  if v.1.1.1.1.1 ≠ 0 then v.1.1.1.2.1 else v.1.2.1.2.1
private lemma joinAnchor_lt {p : ℕ} (v : JoinV p) : joinAnchor v < 3 * p := by
  unfold joinAnchor; split_ifs
  · exact v.1.1.1.2.isLt
  · exact v.1.2.1.2.isLt
private def joinLvl {p : ℕ} (v : JoinV p) : ℕ := joinAnchor v / 3
private lemma joinLvl_lt {p : ℕ} (v : JoinV p) : joinLvl v < p := by
  have := joinAnchor_lt v; unfold joinLvl; omega
private def shiftV {p : ℕ} (k : ℕ) (v : JoinV p) : JoinV p :=
  ⟨(shiftSide k v.1.1, shiftSide k v.1.2), by
    rcases v.2 with h | h
    · exact Or.inl (by simp [shiftSide, h])
    · exact Or.inr (by simp [shiftSide, h])⟩
private lemma shiftV_card {p : ℕ} (k : ℕ) (v : JoinV p) :
    joinCard (shiftV k v) = joinCard v := by
  have h1 : (shiftSide k v.1.1).1.1 = v.1.1.1.1 := by unfold shiftSide; split_ifs <;> rfl
  have h2 : (shiftSide k v.1.2).1.1 = v.1.2.1.1 := by unfold shiftSide; split_ifs <;> rfl
  simp [joinCard, shiftV, h1, h2]
private lemma shiftV_lvl {p : ℕ} (k : ℕ) (v : JoinV p) :
    joinLvl (shiftV k v) = (joinLvl v + k) % p := by
  have hpos : 0 < p := Nat.pos_of_ne_zero fun h => by
    subst h; exact Nat.not_lt_zero _ (joinAnchor_lt v)
  have hanc : joinAnchor (shiftV k v) = (joinAnchor v + 3 * k) % (3 * p) := by
    by_cases h1 : v.1.1.1.1.1 = 0
    · have h2 : v.1.2.1.1.1 ≠ 0 := v.2.resolve_left (not_not.mpr h1)
      simp [joinAnchor, shiftV, shiftSide, h1, h2]
    · simp [joinAnchor, shiftV, shiftSide, h1]
  unfold joinLvl; rw [hanc]
  have hdiv : ∀ a : ℕ, ((a + 3 * k) % (3 * p)) / 3 = (a / 3 + k) % p := by
    intro a
    have hrem : a = 3 * (a / 3) + a % 3 := (Nat.div_add_mod a 3).symm
    have hlt3 : a % 3 < 3 := Nat.mod_lt a (by omega)
    have hq : (a / 3 + k) = p * ((a / 3 + k) / p) + (a / 3 + k) % p := (Nat.div_add_mod _ p).symm
    have hmod_lt : (a / 3 + k) % p < p := Nat.mod_lt _ hpos
    have heq : a + 3 * k = (3 * ((a / 3 + k) % p) + a % 3) + 3 * p * ((a / 3 + k) / p) := by
      calc a + 3 * k = 3 * (a / 3 + k) + a % 3 := by omega
        _ = 3 * (p * ((a / 3 + k) / p) + (a / 3 + k) % p) + a % 3 := by rw [← hq]
        _ = (3 * ((a / 3 + k) % p) + a % 3) + 3 * p * ((a / 3 + k) / p) := by ring
    have hlt3p : 3 * ((a / 3 + k) % p) + a % 3 < 3 * p := by omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt3p]; omega
  exact hdiv (joinAnchor v)
private lemma shiftV_add {p : ℕ} (a b : ℕ) (v : JoinV p) :
    shiftV a (shiftV b v) = shiftV (b + a) v := by
  apply Subtype.ext; apply Prod.ext <;> exact shiftSide_add a b _
private lemma shiftV_mod {p : ℕ} (k : ℕ) (v : JoinV p) :
    shiftV (k % p) v = shiftV k v := by
  apply Subtype.ext; apply Prod.ext <;> exact shiftSide_mod k _
private lemma shiftV_zero {p : ℕ} (v : JoinV p) : shiftV 0 v = v := by
  have hside : ∀ s : SidePat (3 * p), shiftSide 0 s = s := fun s => by
    by_cases h : s.1.1.1 = 0
    · simp [shiftSide, h]
    · simp only [shiftSide, dif_neg h]; apply Subtype.ext; refine Prod.ext rfl (Fin.ext ?_)
      simp [Nat.mod_eq_of_lt s.1.2.isLt]
  apply Subtype.ext; apply Prod.ext <;> exact hside _
private lemma shiftV_p {p : ℕ} (v : JoinV p) : shiftV p v = v := by
  apply Subtype.ext; apply Prod.ext <;> exact shiftSide_mul_p _
private def memJoin {p : ℕ} (v : JoinV p) (pt : Bool × Fin (3 * p)) : Prop :=
  if pt.1 then memSide v.1.2 pt.2 else memSide v.1.1 pt.2
private lemma memJoin_nonempty {p : ℕ} (v : JoinV p) :
    ∃ pt : Bool × Fin (3 * p), memJoin v pt := by
  rcases v.2 with h1 | h2
  · refine ⟨(false, v.1.1.1.2), ?_⟩
    have := v.1.1.1.1.isLt
    rcases (by omega : v.1.1.1.1.1 = 1 ∨ v.1.1.1.1.1 = 2) with h | h <;> simp [memJoin, memSide, h]
  · refine ⟨(true, v.1.2.1.2), ?_⟩
    have := v.1.2.1.1.isLt
    rcases (by omega : v.1.2.1.1.1 = 1 ∨ v.1.2.1.1.1 = 2) with h | h <;> simp [memJoin, memSide, h]
private lemma memJoin_ext {p : ℕ} (hp : 1 ≤ p) {u v : JoinV p}
    (h : ∀ pt, memJoin u pt ↔ memJoin v pt) : u = v := by
  apply Subtype.ext; apply Prod.ext
  · exact memSide_ext (by omega) fun x => h (false, x)
  · exact memSide_ext (by omega) fun x => h (true, x)
private lemma memJoin_shiftV {p : ℕ} (hp : 1 ≤ p) (k : ℕ) (v : JoinV p) (pt : Bool × Fin (3 * p)) :
    memJoin (shiftV k v) pt ↔
      ∃ y : Fin (3 * p), memJoin v (pt.1, y) ∧ pt.2.1 = (y.1 + 3 * k) % (3 * p) := by
  rcases pt with ⟨_ | _, x⟩ <;> exact memSide_shiftSide hp k _ x
private def subJoin {p : ℕ} (u v : JoinV p) : Prop := ∀ pt, memJoin u pt → memJoin v pt
private lemma mod_of_lt_two {a m : ℕ} (ha : a < 2 * m) :
    a % m = if a < m then a else a - m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have h1 : (a - m + m) % m = a - m := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rwa [show a - m + m = a by omega] at h1
private lemma mod3_of_mod3p {a p : ℕ} : (a % (3 * p)) % 3 = a % 3 := by
  conv_rhs =>
    rw [← Nat.div_add_mod a (3 * p), show 3 * p * (a / (3 * p)) + a % (3 * p) =
        a % (3 * p) + 3 * (p * (a / (3 * p))) by ring,
      Nat.add_mul_mod_self_left]
private lemma ite_bool_true (P : Prop) [Decidable P] :
    (if P then true else false) = true ↔ P := by
  split_ifs with h <;> simp [h]
private lemma shiftV_subJoin_unique {p : ℕ} (hp : 2 ≤ p) {u v : JoinV p} {k₁ k₂ : ℕ}
    (hk₁ : k₁ < p) (hk₂ : k₂ < p)
    (h₁ : subJoin u (shiftV k₁ v)) (h₂ : subJoin u (shiftV k₂ v)) : k₁ = k₂ := by
  rcases memJoin_nonempty u with ⟨⟨b, x⟩, hx⟩
  have m₁ := (memJoin_shiftV (by omega) k₁ v (b, x)).mp (h₁ (b, x) hx)
  have m₂ := (memJoin_shiftV (by omega) k₂ v (b, x)).mp (h₂ (b, x) hx)
  rcases m₁ with ⟨y₁, hy₁, e₁⟩; rcases m₂ with ⟨y₂, hy₂, e₂⟩
  have hside : ∀ (s : SidePat (3 * p)), memSide s y₁ → memSide s y₂ →
      y₁.1 = y₂.1 ∨ y₁.1 = (y₂.1 + 1) % (3 * p) ∨ y₂.1 = (y₁.1 + 1) % (3 * p) := by
    intro s a₁ a₂
    rcases a₁ with ⟨_, e1⟩ | ⟨_, e1 | e1⟩ <;> rcases a₂ with ⟨_, e2⟩ | ⟨_, e2 | e2⟩ <;>
      simp only [e1, e2, true_or, or_true]
  have hclose : y₁.1 = y₂.1 ∨ y₁.1 = (y₂.1 + 1) % (3 * p) ∨ y₂.1 = (y₁.1 + 1) % (3 * p) := by
    cases b
    · exact hside v.1.1 hy₁ hy₂
    · exact hside v.1.2 hy₁ hy₂
  have heq : (y₁.1 + 3 * k₁) % (3 * p) = (y₂.1 + 3 * k₂) % (3 * p) := e₁.symm.trans e₂
  have hy1 := y₁.isLt; have hy2 := y₂.isLt
  have hmod3 : y₁.1 % 3 = y₂.1 % 3 := by
    have h1 : ((y₁.1 + 3 * k₁) % (3 * p)) % 3 = y₁.1 % 3 := by rw [mod3_of_mod3p]; omega
    have h2 : ((y₂.1 + 3 * k₂) % (3 * p)) % 3 = y₂.1 % 3 := by rw [mod3_of_mod3p]; omega
    omega
  have hy_eq : y₁.1 = y₂.1 := by
    rcases hclose with h | h | h
    · exact h
    · exfalso; rw [mod_of_lt_two (by omega)] at h; split_ifs at h <;> omega
    · exfalso; rw [mod_of_lt_two (by omega)] at h; split_ifs at h <;> omega
  rw [hy_eq] at heq; rw [mod_of_lt_two (by omega), mod_of_lt_two (by omega)] at heq
  split_ifs at heq <;> omega
private structure LensV (p : ℕ) where
  val : JoinV p
  lvl_zero : joinLvl val = 0
private noncomputable instance lensVFintype (p : ℕ) : Fintype (LensV p) :=
  have h : Nonempty (Fintype (LensV p)) := ⟨Fintype.ofEquiv { v : JoinV p // joinLvl v = 0 }
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }⟩; h.some
private instance lensVLinearOrder (p : ℕ) : LinearOrder (LensV p) :=
  LinearOrder.lift' (fun x : LensV p => joinKey x.val)
    (fun a b h => by have he := joinKey_inj h; cases a; cases b; cases he; rfl)
private lemma lensV_lt_of_card_lt {p : ℕ} {a b : LensV p}
    (h : joinCard a.val < joinCard b.val) : a < b :=
  joinKey_lt_of_card_lt h
private def canonV {p : ℕ} (v : JoinV p) : LensV p := ⟨shiftV (p - joinLvl v) v, by
    have hl := joinLvl_lt v
    rw [shiftV_lvl, show joinLvl v + (p - joinLvl v) = p by omega, Nat.mod_self]⟩
private lemma canonV_card {p : ℕ} (v : JoinV p) : joinCard (canonV v).val = joinCard v :=
  shiftV_card _ v
private lemma shiftV_canonV {p : ℕ} (v : JoinV p) :
    shiftV (joinLvl v) (canonV v).val = v := by
  have hl := joinLvl_lt v; dsimp only [canonV]
  rw [shiftV_add, show p - joinLvl v + joinLvl v = p by omega, shiftV_p]
private lemma canonV_shiftV {p : ℕ} (k : ℕ) (v : JoinV p) :
    canonV (shiftV k v) = canonV v := by
  have hl := joinLvl_lt v
  have hlk := joinLvl_lt (shiftV k v)
  apply (show Function.Injective (@LensV.val p) from fun a b h => by cases a; cases b; congr)
  dsimp only [canonV]
  rw [shiftV_add, ← shiftV_mod (k + (p - joinLvl (shiftV k v))), ← shiftV_mod (p - joinLvl v)]
  congr 1; rw [shiftV_lvl]
  have h1 : ((joinLvl v + k) % p + (k + (p - (joinLvl v + k) % p))) % p = k % p := by
    have hlt : (joinLvl v + k) % p < p := Nat.mod_lt _ (by omega)
    rw [show (joinLvl v + k) % p + (k + (p - (joinLvl v + k) % p)) = k + p by omega,
      Nat.add_mod_right]
  have hmod : (k + (p - (joinLvl v + k) % p)) % p = (p - joinLvl v) % p := by
    have hlt : (joinLvl v + k) % p < p := Nat.mod_lt _ (by omega)
    have hsum1 : (joinLvl v + (k + (p - (joinLvl v + k) % p))) % p = 0 := by
      rw [← Nat.add_assoc, ← Nat.mod_add_mod,
        show (joinLvl v + k) % p + (p - (joinLvl v + k) % p) = p by omega, Nat.mod_self]
    have hsum2 : (joinLvl v + (p - joinLvl v)) % p = 0 := by
      rw [show joinLvl v + (p - joinLvl v) = p by omega, Nat.mod_self]
    have a1 := Nat.mod_lt (k + (p - (joinLvl v + k) % p)) (by omega : 0 < p)
    have a2 := Nat.mod_lt (p - joinLvl v) (by omega : 0 < p); rw [← Nat.add_mod_mod] at hsum1 hsum2
    rw [mod_of_lt_two (by omega)] at hsum1 hsum2
    split_ifs at hsum1 <;> split_ifs at hsum2 <;> omega
  exact hmod
private lemma canonV_eq_iff {p : ℕ} {u v : JoinV p} :
    canonV u = canonV v ↔ ∃ k < p, u = shiftV k v := by
  have hp : 0 < p := Nat.pos_of_ne_zero fun h => by
    subst h; exact Nat.not_lt_zero _ (joinLvl_lt u)
  constructor
  · intro h; refine ⟨(p - joinLvl v + joinLvl u) % p, Nat.mod_lt _ hp, ?_⟩
    rw [shiftV_mod, ← shiftV_add]
    have hcv : shiftV (p - joinLvl v) v = (canonV v).val := rfl; rw [hcv, ← h, shiftV_canonV]
  · rintro ⟨k, _, rfl⟩; exact canonV_shiftV k v
private def patOfPair {m : ℕ} (hm : 3 ≤ m) (x : Fin m) (b0 b1 : Bool) : SidePat m :=
  match b0, b1 with
  | false, false => sideEmpty (by omega)
  | true, false => sideSingle x
  | false, true => sideSingle ⟨(x.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  | true, true => sideEdge x
private lemma memSide_patOfPair {m : ℕ} (hm : 3 ≤ m) (x : Fin m) (b0 b1 : Bool) (y : Fin m) :
    memSide (patOfPair hm x b0 b1) y ↔
      (b0 = true ∧ y.1 = x.1) ∨ (b1 = true ∧ y.1 = (x.1 + 1) % m) := by
  cases b0 <;> cases b1 <;> simp [patOfPair, sideEmpty, sideSingle, sideEdge, memSide]
private lemma card_patOfPair {m : ℕ} (hm : 3 ≤ m) (x : Fin m) (b0 b1 : Bool) :
    (patOfPair hm x b0 b1).1.1.1 = (if b0 then 1 else 0) + (if b1 then 1 else 0) := by
  cases b0 <;> cases b1 <;> rfl
private def joinOfMask {p : ℕ} (hp : 2 ≤ p) (i j : Fin (3 * p))
    (mask : Fin 4 → Bool) (hmask : ∃ r : Fin 4, mask r = true) : JoinV p :=
  ⟨(patOfPair (by omega) i (mask 0) (mask 1), patOfPair (by omega) j (mask 2) (mask 3)), by
    rcases hmask with ⟨r, hr⟩; rw [card_patOfPair, card_patOfPair]
    fin_cases r <;> simp_all⟩
private def rawPt {p : ℕ} (i j : Fin (3 * p)) : Fin 4 → Bool × Fin (3 * p)
  | 0 => (false, i)
  | 1 => (false, ⟨(i.1 + 1) % (3 * p), Nat.mod_lt _ (by have := i.isLt; omega)⟩)
  | 2 => (true, j)
  | 3 => (true, ⟨(j.1 + 1) % (3 * p), Nat.mod_lt _ (by have := j.isLt; omega)⟩)
private lemma rawPt_inj {p : ℕ} (_hp : 2 ≤ p) (i j : Fin (3 * p)) :
    Function.Injective (rawPt i j) := by
  have hi := i.isLt; have hj := j.isLt
  have hne : ∀ a < 3 * p, (a + 1) % (3 * p) ≠ a := fun a ha => by
    rw [mod_of_lt_two (by omega)]; split_ifs <;> omega
  intro r₁ r₂ h
  fin_cases r₁ <;> fin_cases r₂ <;> simp only [rawPt, Prod.mk.injEq, Fin.ext_iff,
    Bool.false_eq_true, Bool.true_eq_false, false_and] at h
  all_goals first | rfl | exact absurd h.2 (hne _ (by omega)) |
    exact absurd h.2.symm (hne _ (by omega))
private lemma memJoin_joinOfMask {p : ℕ} (hp : 2 ≤ p) (i j : Fin (3 * p))
    (mask : Fin 4 → Bool) (hmask : ∃ r, mask r = true) (pt : Bool × Fin (3 * p)) :
    memJoin (joinOfMask hp i j mask hmask) pt ↔
      ∃ r : Fin 4, mask r = true ∧ pt = rawPt i j r := by
  rcases pt with ⟨b, y⟩; cases b
  · simp only [memJoin, Bool.false_eq_true, ↓reduceIte, joinOfMask, memSide_patOfPair]; constructor
    · rintro (⟨h0, hy⟩ | ⟨h1, hy⟩)
      · exact ⟨0, h0, Prod.ext rfl (Fin.ext hy)⟩
      · exact ⟨1, h1, Prod.ext rfl (Fin.ext hy)⟩
    · rintro ⟨r, hr, hpt⟩
      fin_cases r <;> simp only [rawPt, Prod.mk.injEq, Fin.ext_iff, Bool.false_eq_true,
        false_and] at hpt
      · exact Or.inl ⟨hr, hpt.2⟩
      · exact Or.inr ⟨hr, hpt.2⟩
  · simp only [memJoin, ↓reduceIte, joinOfMask, memSide_patOfPair]; constructor
    · rintro (⟨h2, hy⟩ | ⟨h3, hy⟩)
      · exact ⟨2, h2, Prod.ext rfl (Fin.ext hy)⟩
      · exact ⟨3, h3, Prod.ext rfl (Fin.ext hy)⟩
    · rintro ⟨r, hr, hpt⟩
      fin_cases r <;> simp only [rawPt, Prod.mk.injEq, Fin.ext_iff, Bool.true_eq_false,
        false_and] at hpt
      · exact Or.inl ⟨hr, hpt.2⟩
      · exact Or.inr ⟨hr, hpt.2⟩
private def flagMask (σ : Equiv.Perm (Fin 4)) (d : Fin 4) (r : Fin 4) : Bool :=
  if σ.symm r ≤ d then true else false
private lemma flagMask_nonempty (σ : Equiv.Perm (Fin 4)) (d : Fin 4) :
    ∃ r : Fin 4, flagMask σ d r = true :=
  ⟨σ 0, by simp [flagMask]⟩
private def flagLift {p : ℕ} (hp : 2 ≤ p) (i : Fin 3) (j : Fin (3 * p))
    (σ : Equiv.Perm (Fin 4)) (d : Fin 4) : JoinV p :=
  joinOfMask hp ⟨i.1, by omega⟩ j (flagMask σ d) (flagMask_nonempty σ d)
private lemma flagLift_card {p : ℕ} (hp : 2 ≤ p) (i : Fin 3) (j : Fin (3 * p))
    (σ : Equiv.Perm (Fin 4)) (d : Fin 4) :
    joinCard (flagLift hp i j σ d) = d.1 + 1 := by
  have hsum : ∑ r : Fin 4, (if σ.symm r ≤ d then (1 : ℕ) else 0) =
      ∑ r : Fin 4, (if r ≤ d then (1 : ℕ) else 0) :=
    Equiv.sum_comp σ.symm (fun r => if r ≤ d then 1 else 0)
  have h4 : ∀ f : Fin 4 → ℕ, ∑ r : Fin 4, f r = f 0 + f 1 + f 2 + f 3 := fun f => by
    rw [fin_sum_succ, fin_sum_succ, fin_sum_succ, fin_sum_succ]; simp; omega
  have hrhs : ∑ r : Fin 4, (if r ≤ d then (1 : ℕ) else 0) = d.1 + 1 := by fin_cases d <;> rfl
  have hsum' := hsum; rw [hrhs, h4] at hsum'
  simp only [flagLift, joinOfMask, joinCard, card_patOfPair, flagMask, ite_bool_true]; omega
private lemma flagLift_sub {p : ℕ} (hp : 2 ≤ p) (i : Fin 3) (j : Fin (3 * p))
    (σ : Equiv.Perm (Fin 4)) {d₁ d₂ : Fin 4} (hd : d₁ ≤ d₂) :
    subJoin (flagLift hp i j σ d₁) (flagLift hp i j σ d₂) := by
  intro pt hpt; rw [flagLift, memJoin_joinOfMask] at hpt ⊢; rcases hpt with ⟨r, hr, rfl⟩
  refine ⟨r, ?_, rfl⟩
  simp only [flagMask, ite_bool_true] at hr ⊢; exact le_trans hr hd
private def lensTet {p : ℕ} (hp : 2 ≤ p) (i : Fin 3) (j : Fin (3 * p))
    (σ : Equiv.Perm (Fin 4)) : Fin 4 → LensV p :=
  fun d => canonV (flagLift hp i j σ d)
private lemma lensTet_strictMono {p : ℕ} (hp : 2 ≤ p) (i : Fin 3) (j : Fin (3 * p))
    (σ : Equiv.Perm (Fin 4)) : StrictMono (lensTet hp i j σ) := by
  intro d₁ d₂ hd; apply lensV_lt_of_card_lt
  simp only [lensTet, canonV_card, flagLift_card]; omega
private abbrev LensParam (p : ℕ) := Fin 3 × Fin (3 * p) × Equiv.Perm (Fin 4)
private lemma flagLift_top {p : ℕ} (hp : 2 ≤ p) (i : Fin 3) (j : Fin (3 * p))
    (σ : Equiv.Perm (Fin 4)) :
    (lensTet hp i j σ 3).val =
      ⟨(sideEdge ⟨i.1, by omega⟩, sideEdge j), Or.inl (by simp [sideEdge])⟩ := by
  have hm : ∀ r, flagMask σ 3 r = true := fun r => by
    simp only [flagMask, ite_bool_true]; exact Fin.le_last _
  have hfl : flagLift hp i j σ 3 =
      ⟨(sideEdge ⟨i.1, by omega⟩, sideEdge j), Or.inl (by simp [sideEdge])⟩ := by
    simp [flagLift, joinOfMask, hm, patOfPair]
  have hlvl : joinLvl (flagLift hp i j σ 3) = 0 := by
    rw [hfl]; change (if (2 : ℕ) ≠ 0 then i.1 else j.1) / 3 = 0
    have := i.isLt; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, ↓reduceIte]; omega
  change shiftV (p - joinLvl (flagLift hp i j σ 3)) (flagLift hp i j σ 3) = _
  rw [hlvl, Nat.sub_zero, shiftV_p, hfl]
private lemma lensTet_inj {p : ℕ} (hp : 2 ≤ p) :
    Function.Injective (fun q : LensParam p => lensTet hp q.1 q.2.1 q.2.2) := by
  rintro ⟨i₁, j₁, σ₁⟩ ⟨i₂, j₂, σ₂⟩ h
  have htop : (lensTet hp i₁ j₁ σ₁ 3).val = (lensTet hp i₂ j₂ σ₂ 3).val :=
    congrArg LensV.val (congrFun h 3)
  rw [flagLift_top, flagLift_top] at htop
  have hi : i₁ = i₂ := by
    have := congrArg (fun v : JoinV p => v.1.1.1.2.1) htop; exact Fin.ext this
  have hj : j₁ = j₂ := by
    have := congrArg (fun v : JoinV p => v.1.2.1.2) htop; exact this
  subst hi; subst hj
  have hfl : ∀ d : Fin 4, flagLift hp i₁ j₁ σ₁ d = flagLift hp i₁ j₁ σ₂ d := by
    intro d
    have hd : canonV (flagLift hp i₁ j₁ σ₁ d) = canonV (flagLift hp i₁ j₁ σ₂ d) := congrFun h d
    rcases canonV_eq_iff.mp hd with ⟨k, hk, heq⟩
    have hsub1 : subJoin (flagLift hp i₁ j₁ σ₁ d) (shiftV 0 (flagLift hp i₁ j₁ σ₁ 3)) := by
      rw [shiftV_zero]; exact flagLift_sub hp i₁ j₁ σ₁ (Fin.le_last d)
    have hsub2 : subJoin (flagLift hp i₁ j₁ σ₁ d) (shiftV k (flagLift hp i₁ j₁ σ₁ 3)) := by
      rw [heq]; intro pt hpt; rcases (memJoin_shiftV (by omega) k _ pt).mp hpt with ⟨y, hy, hxy⟩
      refine (memJoin_shiftV (by omega) k _ pt).mpr ⟨y, ?_, hxy⟩
      have h3 : flagLift hp i₁ j₁ σ₂ 3 = flagLift hp i₁ j₁ σ₁ 3 := by
        apply memJoin_ext (by omega); intro q
        simp only [flagLift, memJoin_joinOfMask, flagMask, ite_bool_true]
        exact ⟨fun ⟨r, _, h⟩ => ⟨r, Fin.le_last _, h⟩, fun ⟨r, _, h⟩ => ⟨r, Fin.le_last _, h⟩⟩
      exact h3 ▸ flagLift_sub hp i₁ j₁ σ₂ (Fin.le_last d) (pt.1, y) hy
    have hk0 : k = 0 := (shiftV_subJoin_unique hp (by omega) hk hsub1 hsub2).symm
    rw [hk0, shiftV_zero] at heq; exact heq
  have hsymm : σ₁.symm = σ₂.symm := by
    ext r
    have hle : ∀ d : Fin 4, σ₁.symm r ≤ d ↔ σ₂.symm r ≤ d := by
      intro d
      have hm := congrArg (fun v => memJoin v (rawPt ⟨i₁.1, by omega⟩ j₁ r)) (hfl d)
      simp only [flagLift, memJoin_joinOfMask, flagMask, ite_bool_true] at hm; constructor
      · intro h1; rcases hm.mp ⟨r, h1, rfl⟩ with ⟨r', hr', he⟩; rwa [rawPt_inj hp _ _ he]
      · intro h2; rcases hm.mpr ⟨r, h2, rfl⟩ with ⟨r', hr', he⟩; rwa [rawPt_inj hp _ _ he]
    exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)
  have hσ : σ₁ = σ₂ := by
    apply Equiv.ext; intro d; simpa using congrArg (fun e : Equiv.Perm (Fin 4) => e.symm d) hsymm
  simp [hσ]
private def lensParamPartner {p : ℕ} (hp : 2 ≤ p) :
    LensParam p × Fin 4 → LensParam p × Fin 4
  | ((i, j, σ), d) =>
    if hd : d.1 < 3 then
      ((i, j, σ * Equiv.swap d ⟨d.1 + 1, by omega⟩), d)
    else
      if σ 3 = 0 then
        if hi : i.1 < 2 then
          ((⟨i.1 + 1, by omega⟩, j, Equiv.swap 0 1 * σ), 3)
        else
          ((0, ⟨(j.1 + 3 * (p - 1)) % (3 * p), Nat.mod_lt _ (by omega)⟩, Equiv.swap 0 1 * σ), 3)
      else if σ 3 = 1 then
        if hi : 0 < i.1 then
          ((⟨i.1 - 1, by omega⟩, j, Equiv.swap 0 1 * σ), 3)
        else
          ((2, ⟨(j.1 + 3) % (3 * p), Nat.mod_lt _ (by omega)⟩, Equiv.swap 0 1 * σ), 3)
      else if σ 3 = 2 then
        ((i, ⟨(j.1 + 1) % (3 * p), Nat.mod_lt _ (by omega)⟩, Equiv.swap 2 3 * σ), 3)
      else
        ((i, ⟨(j.1 + (3 * p - 1)) % (3 * p), Nat.mod_lt _ (by omega)⟩, Equiv.swap 2 3 * σ), 3)
private lemma fin4_eq (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> simp
private lemma lensParamPartner_inv {p : ℕ} (hp : 2 ≤ p) (q : LensParam p × Fin 4) :
    lensParamPartner hp (lensParamPartner hp q) = q := by
  rcases q with ⟨⟨i, j, σ⟩, d⟩
  have hi := i.isLt; have hj := j.isLt
  by_cases hd : d.1 < 3
  · simp only [lensParamPartner, dif_pos hd, mul_assoc, Equiv.swap_mul_self, mul_one]
  · have hd3 : d = 3 := Fin.ext (by omega); subst hd3
    have hnot3 : ¬ ((3 : Fin 4).1 < 3) := by omega
    have hsw : ∀ (a b : Fin 4), Equiv.swap a b * (Equiv.swap a b * σ) = σ := fun a b => by
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    rcases fin4_eq (σ 3) with h3 | h3 | h3 | h3
    · have h3' : (Equiv.swap (0 : Fin 4) 1 * σ) 3 = 1 := by simp [Equiv.Perm.mul_apply, h3]
      by_cases hi2 : i.1 < 2
      · have hpos : 0 < (⟨i.1 + 1, by omega⟩ : Fin 3).1 := by dsimp; omega
        have s1 : lensParamPartner hp ((i, j, σ), 3) =
            ((⟨i.1 + 1, by omega⟩, j, Equiv.swap 0 1 * σ), 3) := by
          rw [lensParamPartner, dif_neg hnot3, if_pos h3, dif_pos hi2]
        rw [s1, lensParamPartner, dif_neg hnot3, if_neg (by rw [h3']; intro h; cases h),
          if_pos h3', dif_pos hpos, hsw]
        rfl
      · have hn0 : ¬ 0 < (0 : Fin 3).1 := by simp
        have s1 : lensParamPartner hp ((i, j, σ), 3) =
            ((0, ⟨(j.1 + 3 * (p - 1)) % (3 * p), Nat.mod_lt _ (by omega)⟩,
              Equiv.swap 0 1 * σ), 3) := by
          rw [lensParamPartner, dif_neg hnot3, if_pos h3, dif_neg hi2]
        rw [s1, lensParamPartner, dif_neg hnot3, if_neg (by rw [h3']; intro h; cases h),
          if_pos h3', dif_neg hn0, hsw]
        refine Prod.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext ?_) rfl)) rfl
        dsimp only; rw [Nat.mod_add_mod, show j.1 + 3 * (p - 1) + 3 = j.1 + 3 * p by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have h3' : (Equiv.swap (0 : Fin 4) 1 * σ) 3 = 0 := by simp [Equiv.Perm.mul_apply, h3]
      by_cases hi0 : 0 < i.1
      · have hlt : (⟨i.1 - 1, by omega⟩ : Fin 3).1 < 2 := by dsimp; omega
        have s1 : lensParamPartner hp ((i, j, σ), 3) =
            ((⟨i.1 - 1, by omega⟩, j, Equiv.swap 0 1 * σ), 3) := by
          rw [lensParamPartner, dif_neg hnot3, if_neg (by rw [h3]; intro h; cases h),
            if_pos h3, dif_pos hi0]
        rw [s1, lensParamPartner, dif_neg hnot3, if_pos h3', dif_pos hlt, hsw]
        exact Prod.ext (Prod.ext (Fin.ext (by dsimp; omega)) rfl) rfl
      · have hn2 : ¬ (2 : Fin 3).1 < 2 := by simp
        have s1 : lensParamPartner hp ((i, j, σ), 3) =
            ((2, ⟨(j.1 + 3) % (3 * p), Nat.mod_lt _ (by omega)⟩, Equiv.swap 0 1 * σ), 3) := by
          rw [lensParamPartner, dif_neg hnot3, if_neg (by rw [h3]; intro h; cases h),
            if_pos h3, dif_neg hi0]
        rw [s1, lensParamPartner, dif_neg hnot3, if_pos h3', dif_neg hn2, hsw]
        refine Prod.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext ?_) rfl)) rfl
        dsimp only; rw [Nat.mod_add_mod, show j.1 + 3 + 3 * (p - 1) = j.1 + 3 * p by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have h3' : (Equiv.swap (2 : Fin 4) 3 * σ) 3 = 3 := by simp [Equiv.Perm.mul_apply, h3]
      have s1 : lensParamPartner hp ((i, j, σ), 3) =
          ((i, ⟨(j.1 + 1) % (3 * p), Nat.mod_lt _ (by omega)⟩, Equiv.swap 2 3 * σ), 3) := by
        rw [lensParamPartner, dif_neg hnot3, if_neg (by rw [h3]; intro h; cases h),
          if_neg (by rw [h3]; intro h; cases h), if_pos h3]
      rw [s1, lensParamPartner, dif_neg hnot3, if_neg (by rw [h3']; intro h; cases h),
        if_neg (by rw [h3']; intro h; cases h), if_neg (by rw [h3']; intro h; cases h), hsw]
      refine Prod.ext (Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)) rfl
      dsimp only; rw [Nat.mod_add_mod, show j.1 + 1 + (3 * p - 1) = j.1 + 3 * p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have h3' : (Equiv.swap (2 : Fin 4) 3 * σ) 3 = 2 := by simp [Equiv.Perm.mul_apply, h3]
      have s1 : lensParamPartner hp ((i, j, σ), 3) =
          ((i, ⟨(j.1 + (3 * p - 1)) % (3 * p), Nat.mod_lt _ (by omega)⟩,
            Equiv.swap 2 3 * σ), 3) := by
        rw [lensParamPartner, dif_neg hnot3, if_neg (by rw [h3]; intro h; cases h),
          if_neg (by rw [h3]; intro h; cases h), if_neg (by rw [h3]; intro h; cases h)]
      rw [s1, lensParamPartner, dif_neg hnot3, if_neg (by rw [h3']; intro h; cases h),
        if_neg (by rw [h3']; intro h; cases h), if_pos h3', hsw]
      refine Prod.ext (Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)) rfl
      dsimp only; rw [Nat.mod_add_mod, show j.1 + (3 * p - 1) + 1 = j.1 + 3 * p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
private lemma lensParamPartner_face {p : ℕ} (hp : 2 ≤ p) (q : LensParam p × Fin 4) :
    let q' := lensParamPartner hp q
    face3 (lensTet hp q'.1.1 q'.1.2.1 q'.1.2.2) q'.2 =
      face3 (lensTet hp q.1.1 q.1.2.1 q.1.2.2) q.2 := by
  rcases q with ⟨⟨i, j, σ⟩, d⟩
  have hi := i.isLt; have hj := j.isLt
  by_cases hd : d.1 < 3
  · simp only [lensParamPartner, dif_pos hd]
    funext a; simp only [face3, Function.comp_apply, lensTet]
    congr 1; apply memJoin_ext (by omega); intro pt
    simp only [flagLift, memJoin_joinOfMask, flagMask, ite_bool_true]
    let d1 : Fin 4 := ⟨d.1 + 1, by omega⟩
    have hiff : ∀ r : Fin 4, (σ * Equiv.swap d d1).symm r ≤ d.succAbove a ↔
        σ.symm r ≤ d.succAbove a := fun r => by
      simp only [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]
      have hne : (d.succAbove a).1 ≠ d.1 := Fin.val_ne_of_ne (Fin.succAbove_ne d a)
      by_cases h1 : σ.symm r = d
      · rw [h1, Equiv.swap_apply_left]; simp only [Fin.le_def, d1]; omega
      · by_cases h2 : σ.symm r = d1
        · rw [h2, Equiv.swap_apply_right]; simp only [Fin.le_def, d1]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    exact ⟨fun ⟨r, hr, h⟩ => ⟨r, (hiff r).mp hr, h⟩, fun ⟨r, hr, h⟩ => ⟨r, (hiff r).mpr hr, h⟩⟩
  · have hd3 : d = 3 := Fin.ext (by omega); subst hd3
    have hnot3 : ¬ ((3 : Fin 4).1 < 3) := by omega
    have hsucc : ∀ a : Fin 3, (3 : Fin 4).succAbove a = a.castSucc := fun a => by
      fin_cases a <;> rfl
    have hne3 : ∀ (a : Fin 3) (r : Fin 4), σ.symm r ≤ a.castSucc → r ≠ σ 3 := by
      intro a r hr he; rw [he, Equiv.symm_apply_apply] at hr
      have := a.isLt; have : (3 : ℕ) ≤ a.1 := Fin.le_def.mp hr; omega
    have hbdry : ∀ (i' : Fin 3) (j' : Fin (3 * p)) (τ : Equiv.Perm (Fin 4)) (k : ℕ), τ * τ = 1 →
        (∀ r : Fin 4, r ≠ σ 3 → let p1 := rawPt (⟨i'.1, by omega⟩ : Fin (3 * p)) j' (τ r)
          let p2 := rawPt (⟨i.1, by omega⟩ : Fin (3 * p)) j r
          p1.1 = p2.1 ∧ p2.2.1 = (p1.2.1 + 3 * k) % (3 * p)) →
        face3 (lensTet hp i' j' (τ * σ)) 3 = face3 (lensTet hp i j σ) 3 := by
      intro i' j' τ k hτ2 hpt
      have hτinv : ∀ r, τ (τ r) = r := fun r => by
        simpa [Equiv.Perm.mul_apply] using congrArg (fun e : Equiv.Perm (Fin 4) => e r) hτ2
      have hτs : ∀ r, (τ * σ).symm r = σ.symm (τ r) := fun r => by
        change σ.symm (τ.symm r) = σ.symm (τ r)
        congr 1; exact (Equiv.symm_apply_eq τ).mpr (hτinv r).symm
      funext a; simp only [face3, Function.comp_apply, lensTet, hsucc]
      rw [← canonV_shiftV k (flagLift hp i' j' (τ * σ) a.castSucc)]
      congr 1; apply memJoin_ext (by omega); intro ⟨b, y⟩; rw [memJoin_shiftV (by omega)]
      simp only [flagLift, memJoin_joinOfMask, flagMask, ite_bool_true, hτs]; constructor
      · rintro ⟨z, ⟨r, hr, hz⟩, hy⟩
        have hrel := hpt (τ r) (hne3 a (τ r) hr); rw [hτinv r] at hrel
        refine ⟨τ r, hr, Prod.ext ?_ (Fin.ext ?_)⟩
        · rw [← hrel.1, ← congrArg Prod.fst hz]
        · rw [hy, hrel.2, ← congrArg (fun q : Bool × Fin (3 * p) => q.2.1) hz]
      · rintro ⟨r, hr, hby⟩
        have hrel := hpt r (hne3 a r hr)
        refine ⟨(rawPt ⟨i'.1, by omega⟩ j' (τ r)).2, ⟨τ r, by rwa [hτinv], ?_⟩, ?_⟩
        · exact Prod.ext (by rw [congrArg Prod.fst hby, hrel.1]) rfl
        · rw [congrArg (fun q : Bool × Fin (3 * p) => q.2.1) hby, hrel.2]
    have hsw01 : Equiv.swap (0 : Fin 4) 1 * Equiv.swap 0 1 = 1 := Equiv.swap_mul_self 0 1
    have hsw23 : Equiv.swap (2 : Fin 4) 3 * Equiv.swap 2 3 = 1 := Equiv.swap_mul_self 2 3
    have hadd0 : ∀ a < 3 * p, (a + 3 * 0) % (3 * p) = a := fun a ha => by
      simp [Nat.mod_eq_of_lt ha]
    have hrp : ∀ (x y : Fin (3 * p)) (r : Fin 4), (rawPt x y r).2.1 =
        if r = 0 then x.1 else if r = 1 then (x.1 + 1) % (3 * p)
        else if r = 2 then y.1 else (y.1 + 1) % (3 * p) := fun _ _ r => by fin_cases r <;> rfl
    rcases fin4_eq (σ 3) with h3 | h3 | h3 | h3
    · by_cases hi2 : i.1 < 2
      · rw [show lensParamPartner hp ((i, j, σ), 3) =
            ((⟨i.1 + 1, by omega⟩, j, Equiv.swap 0 1 * σ), 3) by
          rw [lensParamPartner, dif_neg hnot3, if_pos h3, dif_pos hi2]]
        refine hbdry _ _ _ 0 hsw01 fun r hr => ?_
        rw [h3] at hr; rcases fin4_eq r with rfl | rfl | rfl | rfl
        · exact absurd rfl hr
        · refine ⟨rfl, ?_⟩; simp only [hrp, show Equiv.swap (0 : Fin 4) 1 1 = 0 from rfl,
            Fin.isValue, ↓reduceIte, show (1 : Fin 4) ≠ 0 by simp]
        · refine ⟨rfl, ?_⟩; simp only [hrp, show Equiv.swap (0 : Fin 4) 1 2 = 2 from rfl,
            Fin.isValue, ↓reduceIte, show (2 : Fin 4) ≠ 0 by simp, show (2 : Fin 4) ≠ 1 by simp]
          exact (hadd0 _ hj).symm
        · refine ⟨rfl, ?_⟩; simp only [hrp, show Equiv.swap (0 : Fin 4) 1 3 = 3 from rfl,
            Fin.isValue, show (3 : Fin 4) ≠ 0 by simp, show (3 : Fin 4) ≠ 1 by simp,
            show (3 : Fin 4) ≠ 2 by simp, ↓reduceIte]
          exact (hadd0 _ (Nat.mod_lt _ (by omega))).symm
      · rw [show lensParamPartner hp ((i, j, σ), 3) =
            ((0, ⟨(j.1 + 3 * (p - 1)) % (3 * p), Nat.mod_lt _ (by omega)⟩,
              Equiv.swap 0 1 * σ), 3) by
          rw [lensParamPartner, dif_neg hnot3, if_pos h3, dif_neg hi2]]
        refine hbdry _ _ _ 1 hsw01 fun r hr => ?_
        rw [h3] at hr; rcases fin4_eq r with rfl | rfl | rfl | rfl
        · exact absurd rfl hr
        · refine ⟨rfl, ?_⟩; simp only [hrp, show Equiv.swap (0 : Fin 4) 1 1 = 0 from rfl,
            Fin.isValue, ↓reduceIte, show (1 : Fin 4) ≠ 0 by simp]
          change (i.1 + 1) % (3 * p) = (0 + 3 * 1) % (3 * p)
          rw [show i.1 + 1 = 3 by omega, show 0 + 3 * 1 = 3 by omega]
        · refine ⟨rfl, ?_⟩; simp only [hrp, show Equiv.swap (0 : Fin 4) 1 2 = 2 from rfl,
            Fin.isValue, ↓reduceIte, show (2 : Fin 4) ≠ 0 by simp, show (2 : Fin 4) ≠ 1 by simp]
          rw [Nat.mod_add_mod, show j.1 + 3 * (p - 1) + 3 * 1 = j.1 + 3 * p by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · refine ⟨rfl, ?_⟩; simp only [hrp, show Equiv.swap (0 : Fin 4) 1 3 = 3 from rfl,
            Fin.isValue, show (3 : Fin 4) ≠ 0 by simp, show (3 : Fin 4) ≠ 1 by simp,
            show (3 : Fin 4) ≠ 2 by simp, ↓reduceIte]
          rw [Nat.mod_add_mod, add_assoc, Nat.mod_add_mod,
            show j.1 + 3 * (p - 1) + (1 + 3 * 1) = j.1 + 1 + 3 * p by omega, Nat.add_mod_right]
    · by_cases hi0 : 0 < i.1
      · rw [show lensParamPartner hp ((i, j, σ), 3) =
            ((⟨i.1 - 1, by omega⟩, j, Equiv.swap 0 1 * σ), 3) by
          rw [lensParamPartner, dif_neg hnot3, if_neg (by rw [h3]; intro h; cases h),
            if_pos h3, dif_pos hi0]]
        refine hbdry _ _ _ 0 hsw01 fun r hr => ?_
        rw [h3] at hr; rcases fin4_eq r with rfl | rfl | rfl | rfl
        · refine ⟨rfl, ?_⟩; simp only [hrp, show Equiv.swap (0 : Fin 4) 1 0 = 1 from rfl,
            Fin.isValue, ↓reduceIte, show (1 : Fin 4) ≠ 0 by simp]
          rw [hadd0 _ (Nat.mod_lt _ (by omega)), show i.1 - 1 + 1 = i.1 by omega,
            Nat.mod_eq_of_lt (by omega)]
        · exact absurd rfl hr
        · refine ⟨rfl, ?_⟩; simp only [hrp, show Equiv.swap (0 : Fin 4) 1 2 = 2 from rfl,
            Fin.isValue, ↓reduceIte, show (2 : Fin 4) ≠ 0 by simp, show (2 : Fin 4) ≠ 1 by simp]
          exact (hadd0 _ hj).symm
        · refine ⟨rfl, ?_⟩; simp only [hrp, show Equiv.swap (0 : Fin 4) 1 3 = 3 from rfl,
            Fin.isValue, show (3 : Fin 4) ≠ 0 by simp, show (3 : Fin 4) ≠ 1 by simp,
            show (3 : Fin 4) ≠ 2 by simp, ↓reduceIte]
          exact (hadd0 _ (Nat.mod_lt _ (by omega))).symm
      · rw [show lensParamPartner hp ((i, j, σ), 3) =
            ((2, ⟨(j.1 + 3) % (3 * p), Nat.mod_lt _ (by omega)⟩, Equiv.swap 0 1 * σ), 3) by
          rw [lensParamPartner, dif_neg hnot3, if_neg (by rw [h3]; intro h; cases h),
            if_pos h3, dif_neg hi0]]
        refine hbdry _ _ _ (p - 1) hsw01 fun r hr => ?_
        rw [h3] at hr; rcases fin4_eq r with rfl | rfl | rfl | rfl
        · refine ⟨rfl, ?_⟩; simp only [hrp, show Equiv.swap (0 : Fin 4) 1 0 = 1 from rfl,
            Fin.isValue, ↓reduceIte, show (1 : Fin 4) ≠ 0 by simp]
          change i.1 = ((2 + 1) % (3 * p) + 3 * (p - 1)) % (3 * p)
          rw [Nat.mod_add_mod, show 2 + 1 + 3 * (p - 1) = 3 * p by omega, Nat.mod_self]; omega
        · exact absurd rfl hr
        · refine ⟨rfl, ?_⟩; simp only [hrp, show Equiv.swap (0 : Fin 4) 1 2 = 2 from rfl,
            Fin.isValue, ↓reduceIte, show (2 : Fin 4) ≠ 0 by simp, show (2 : Fin 4) ≠ 1 by simp]
          rw [Nat.mod_add_mod, show j.1 + 3 + 3 * (p - 1) = j.1 + 3 * p by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · refine ⟨rfl, ?_⟩; simp only [hrp, show Equiv.swap (0 : Fin 4) 1 3 = 3 from rfl,
            Fin.isValue, show (3 : Fin 4) ≠ 0 by simp, show (3 : Fin 4) ≠ 1 by simp,
            show (3 : Fin 4) ≠ 2 by simp, ↓reduceIte]
          rw [Nat.mod_add_mod, add_assoc, Nat.mod_add_mod,
            show j.1 + 3 + (1 + 3 * (p - 1)) = j.1 + 1 + 3 * p by omega, Nat.add_mod_right]
    · rw [show lensParamPartner hp ((i, j, σ), 3) =
          ((i, ⟨(j.1 + 1) % (3 * p), Nat.mod_lt _ (by omega)⟩, Equiv.swap 2 3 * σ), 3) by
        rw [lensParamPartner, dif_neg hnot3, if_neg (by rw [h3]; intro h; cases h),
          if_neg (by rw [h3]; intro h; cases h), if_pos h3]]
      refine hbdry _ _ _ 0 hsw23 fun r hr => ?_
      rw [h3] at hr; rcases fin4_eq r with rfl | rfl | rfl | rfl
      · refine ⟨rfl, ?_⟩; simp only [hrp, show Equiv.swap (2 : Fin 4) 3 0 = 0 from rfl, ↓reduceIte]
        exact (hadd0 _ (by omega)).symm
      · refine ⟨rfl, ?_⟩; simp only [hrp, show Equiv.swap (2 : Fin 4) 3 1 = 1 from rfl,
          Fin.isValue, show (1 : Fin 4) ≠ 0 by simp, ↓reduceIte]
        exact (hadd0 _ (Nat.mod_lt _ (by omega))).symm
      · exact absurd rfl hr
      · refine ⟨rfl, ?_⟩; simp only [hrp, show Equiv.swap (2 : Fin 4) 3 3 = 2 from rfl,
          Fin.isValue, show (3 : Fin 4) ≠ 0 by simp, show (3 : Fin 4) ≠ 1 by simp,
          show (3 : Fin 4) ≠ 2 by simp, show (2 : Fin 4) ≠ 0 by simp,
          show (2 : Fin 4) ≠ 1 by simp, ↓reduceIte]
        exact (hadd0 _ (Nat.mod_lt _ (by omega))).symm
    · rw [show lensParamPartner hp ((i, j, σ), 3) =
          ((i, ⟨(j.1 + (3 * p - 1)) % (3 * p), Nat.mod_lt _ (by omega)⟩, Equiv.swap 2 3 * σ), 3) by
        rw [lensParamPartner, dif_neg hnot3, if_neg (by rw [h3]; intro h; cases h),
          if_neg (by rw [h3]; intro h; cases h), if_neg (by rw [h3]; intro h; cases h)]]
      refine hbdry _ _ _ 0 hsw23 fun r hr => ?_
      rw [h3] at hr; rcases fin4_eq r with rfl | rfl | rfl | rfl
      · refine ⟨rfl, ?_⟩; simp only [hrp, show Equiv.swap (2 : Fin 4) 3 0 = 0 from rfl, ↓reduceIte]
        exact (hadd0 _ (by omega)).symm
      · refine ⟨rfl, ?_⟩; simp only [hrp, show Equiv.swap (2 : Fin 4) 3 1 = 1 from rfl,
          Fin.isValue, show (1 : Fin 4) ≠ 0 by simp, ↓reduceIte]
        exact (hadd0 _ (Nat.mod_lt _ (by omega))).symm
      · refine ⟨rfl, ?_⟩; simp only [hrp, show Equiv.swap (2 : Fin 4) 3 2 = 3 from rfl,
          Fin.isValue, show (3 : Fin 4) ≠ 0 by simp, show (3 : Fin 4) ≠ 1 by simp,
          show (3 : Fin 4) ≠ 2 by simp, show (2 : Fin 4) ≠ 0 by simp,
          show (2 : Fin 4) ≠ 1 by simp, ↓reduceIte]
        rw [hadd0 _ (Nat.mod_lt _ (by omega)), Nat.mod_add_mod,
          show j.1 + (3 * p - 1) + 1 = j.1 + 3 * p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hj]
      · exact absurd rfl hr
private lemma fin4_eq_of_succAbove {d₁ d₂ : Fin 4}
    (h : ∀ a : Fin 3, (d₁.succAbove a).1 = (d₂.succAbove a).1) : d₂ = d₁ := by
  have s0 : ∀ d : Fin 4, (d.succAbove 0).1 = if d = 0 then 1 else 0 := fun d => by
    rcases fin4_eq d with rfl | rfl | rfl | rfl <;> rfl
  have s1 : ∀ d : Fin 4, (d.succAbove 1).1 = if d.1 ≤ 1 then 2 else 1 := fun d => by
    rcases fin4_eq d with rfl | rfl | rfl | rfl <;> rfl
  have s2 : ∀ d : Fin 4, (d.succAbove 2).1 = if d.1 ≤ 2 then 3 else 2 := fun d => by
    rcases fin4_eq d with rfl | rfl | rfl | rfl <;> rfl
  have c0 := h 0; have c1 := h 1; have c2 := h 2
  rw [s0, s0] at c0; rw [s1, s1] at c1; rw [s2, s2] at c2
  rcases fin4_eq d₁ with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq d₂ with rfl | rfl | rfl | rfl <;> simp_all
private lemma fin4_adj_perm_eq {d : Fin 4} (hlt : d.1 < 3) {σ₁ σ₂ : Equiv.Perm (Fin 4)}
    (hiff : ∀ (a : Fin 3) (r : Fin 4), σ₁.symm r ≤ d.succAbove a ↔ σ₂.symm r ≤ d.succAbove a) :
    σ₂ = σ₁ ∨ σ₂ = σ₁ * Equiv.swap d ⟨d.1 + 1, by omega⟩ := by
  let d1 : Fin 4 := ⟨d.1 + 1, by omega⟩
  have hpair : ∀ r : Fin 4, (σ₁.symm r ≠ d ∧ σ₁.symm r ≠ d1 → σ₂.symm r = σ₁.symm r) ∧
      (σ₁.symm r = d ∨ σ₁.symm r = d1 → σ₂.symm r = d ∨ σ₂.symm r = d1) := fun r => by
    have c0 := hiff 0 r; have c1 := hiff 1 r; have c2 := hiff 2 r
    rw [Fin.le_def, Fin.le_def] at c0 c1 c2
    have hd1v : d1.1 = d.1 + 1 := rfl
    have hs0 : (d.succAbove 0).1 = if d.1 = 0 then 1 else 0 := by
      rcases fin4_eq d with rfl | rfl | rfl | rfl <;> rfl
    have hs1 : (d.succAbove 1).1 = if d.1 ≤ 1 then 2 else 1 := by
      rcases fin4_eq d with rfl | rfl | rfl | rfl <;> rfl
    have hs2 : (d.succAbove 2).1 = if d.1 ≤ 2 then 3 else 2 := by
      rcases fin4_eq d with rfl | rfl | rfl | rfl <;> rfl
    rw [hs0] at c0; rw [hs1] at c1; rw [hs2] at c2
    simp only [Fin.ext_iff, hd1v]; split_ifs at c0 c1 c2 <;> omega
  have hfix : ∀ c : Fin 4, c ≠ d → c ≠ d1 → σ₂ c = σ₁ c := fun c hc1 hc2 =>
    ((Equiv.symm_apply_eq σ₂).mp (((hpair (σ₁ c)).1
      (by rw [Equiv.symm_apply_apply]; exact ⟨hc1, hc2⟩)).trans
        (Equiv.symm_apply_apply σ₁ c))).symm
  have hd_ch := (hpair (σ₁ d)).2 (Or.inl (Equiv.symm_apply_apply σ₁ d))
  have hd1_ch := (hpair (σ₁ d1)).2 (Or.inr (Equiv.symm_apply_apply σ₁ d1))
  have hdd1 : d ≠ d1 := Fin.ne_of_val_ne (by dsimp [d1]; omega)
  rcases hd_ch with hA | hA
  · left
    have hB := hd1_ch.resolve_left fun hB =>
      hdd1 (σ₁.injective (σ₂.symm.injective (hA.trans hB.symm)))
    refine Equiv.ext fun c => ?_
    by_cases h1 : c = d
    · subst h1; exact ((Equiv.symm_apply_eq σ₂).mp hA).symm
    · by_cases h2 : c = d1
      · subst h2; exact ((Equiv.symm_apply_eq σ₂).mp hB).symm
      · exact hfix c h1 h2
  · right
    have hB := hd1_ch.resolve_right fun hB =>
      hdd1 (σ₁.injective (σ₂.symm.injective (hA.trans hB.symm)))
    refine Equiv.ext fun c => ?_
    simp only [Equiv.Perm.mul_apply]
    by_cases h1 : c = d
    · subst h1; rw [Equiv.swap_apply_left]; exact ((Equiv.symm_apply_eq σ₂).mp hB).symm
    · by_cases h2 : c = d1
      · subst h2; rw [Equiv.swap_apply_right]; exact ((Equiv.symm_apply_eq σ₂).mp hA).symm
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hfix c h1 h2
private lemma lensParamPartner_unique {p : ℕ} (hp : 2 ≤ p) (q₁ q₂ : LensParam p × Fin 4)
    (hf : face3 (lensTet hp q₁.1.1 q₁.1.2.1 q₁.1.2.2) q₁.2 =
      face3 (lensTet hp q₂.1.1 q₂.1.2.1 q₂.1.2.2) q₂.2) :
    q₂ = q₁ ∨ q₂ = lensParamPartner hp q₁ := by
  rcases q₁ with ⟨⟨i₁, j₁, σ₁⟩, d₁⟩; rcases q₂ with ⟨⟨i₂, j₂, σ₂⟩, d₂⟩
  have hcards : ∀ a : Fin 3, (d₁.succAbove a).1 = (d₂.succAbove a).1 := fun a => by
    have ha := congrArg (fun v : LensV p => joinCard v.val) (congrFun hf a)
    simp only [face3, Function.comp_apply, lensTet, canonV_card, flagLift_card] at ha; omega
  have hd : d₂ = d₁ := fin4_eq_of_succAbove hcards; subst hd
  by_cases hlt : d₂.1 < 3
  · have hs2 : d₂.succAbove 2 = 3 := by
      rcases fin4_eq d₂ with rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd hlt (by simp)
    have htop : (lensTet hp i₁ j₁ σ₁ 3).val = (lensTet hp i₂ j₂ σ₂ 3).val := by
      have := congrArg LensV.val (congrFun hf 2)
      simpa only [face3, Function.comp_apply, hs2] using this
    rw [flagLift_top, flagLift_top] at htop
    have hi : i₂ = i₁ := Fin.ext (congrArg (fun v : JoinV p => v.1.1.1.2.1) htop).symm
    have hj : j₂ = j₁ := (congrArg (fun v : JoinV p => v.1.2.1.2) htop).symm; subst hi; subst hj
    have h3eq : flagLift hp i₂ j₂ σ₁ 3 = flagLift hp i₂ j₂ σ₂ 3 := by
      apply memJoin_ext (by omega); intro pt
      simp only [flagLift, memJoin_joinOfMask, flagMask, ite_bool_true]
      exact ⟨fun ⟨r, _, h⟩ => ⟨r, Fin.le_last _, h⟩, fun ⟨r, _, h⟩ => ⟨r, Fin.le_last _, h⟩⟩
    have hiff : ∀ (a : Fin 3) (r : Fin 4),
        σ₁.symm r ≤ d₂.succAbove a ↔ σ₂.symm r ≤ d₂.succAbove a := fun a r => by
      rcases canonV_eq_iff.mp (congrFun hf a) with ⟨k, hk, heq⟩
      have hsA : subJoin (flagLift hp i₂ j₂ σ₁ (d₂.succAbove a))
          (shiftV 0 (flagLift hp i₂ j₂ σ₁ 3)) := by
        rw [shiftV_zero]; exact flagLift_sub hp i₂ j₂ σ₁ (Fin.le_last _)
      have hsB : subJoin (flagLift hp i₂ j₂ σ₁ (d₂.succAbove a))
          (shiftV k (flagLift hp i₂ j₂ σ₁ 3)) := by
        rw [heq, h3eq]; intro pt hpt
        rcases (memJoin_shiftV (by omega) k _ pt).mp hpt with ⟨y, hy, hxy⟩
        exact (memJoin_shiftV (by omega) k _ pt).mpr
          ⟨y, flagLift_sub hp i₂ j₂ σ₂ (Fin.le_last _) (pt.1, y) hy, hxy⟩
      have hk0 : k = 0 := (shiftV_subJoin_unique hp (by omega) hk hsA hsB).symm
      rw [hk0, shiftV_zero] at heq
      have hm := congrArg (fun v => memJoin v (rawPt ⟨i₂.1, by omega⟩ j₂ r)) heq
      simp only [flagLift, memJoin_joinOfMask, flagMask, ite_bool_true] at hm
      exact ⟨fun h1 => by rcases hm.mp ⟨r, h1, rfl⟩ with ⟨r', hr', he⟩
                          rwa [rawPt_inj hp _ _ he],
             fun h2 => by rcases hm.mpr ⟨r, h2, rfl⟩ with ⟨r', hr', he⟩
                          rwa [rawPt_inj hp _ _ he]⟩
    simp only [lensParamPartner, dif_pos hlt]
    exact (fin4_adj_perm_eq hlt hiff).imp (fun h => by rw [h]) (fun h => by rw [h])
  · have hd3 : d₂ = 3 := Fin.ext (by omega); subst hd3
    have hnot3 : ¬ ((3 : Fin 4).1 < 3) := by omega
    have hsame : ∀ (i : Fin 3) (j : Fin (3 * p)) (τ₁ τ₂ : Equiv.Perm (Fin 4)),
        face3 (lensTet hp i j τ₁) 3 = face3 (lensTet hp i j τ₂) 3 → τ₂ = τ₁ := by
      intro i j τ₁ τ₂ hfe
      have heq : lensTet hp i j τ₁ = lensTet hp i j τ₂ := funext fun r => by
        rcases fin4_eq r with rfl | rfl | rfl | rfl
        · exact congrFun hfe 0
        · exact congrFun hfe 1
        · exact congrFun hfe 2
        · apply (show Function.Injective (@LensV.val p) from fun a b h => by
            cases a; cases b; congr)
          rw [flagLift_top, flagLift_top]
      have hinj : ((i, j, τ₂) : LensParam p) = (i, j, τ₁) := lensTet_inj hp heq.symm
      exact congrArg (fun q : LensParam p => q.2.2) hinj
    have hlp2 : ∀ q : LensParam p, (lensParamPartner hp (q, 3)).2 = 3 := by
      rintro ⟨qi, qj, qσ⟩; dsimp only [lensParamPartner]; rw [dif_neg hnot3]
      split_ifs <;> rfl
    let q' := lensParamPartner hp ((i₁, j₁, σ₁), 3)
    have hq'2 : q'.2 = 3 := hlp2 (i₁, j₁, σ₁)
    suffices hij : (i₂ = i₁ ∧ j₂ = j₁) ∨ (i₂ = q'.1.1 ∧ j₂ = q'.1.2.1) by
      rcases hij with ⟨rfl, rfl⟩ | ⟨hi', hj'⟩
      · exact Or.inl (by rw [hsame i₂ j₂ σ₁ σ₂ hf])
      · right
        have hpf := lensParamPartner_face hp ((i₁, j₁, σ₁), 3)
        rcases hq' : lensParamPartner hp ((i₁, j₁, σ₁), 3) with ⟨⟨qi, qj, qσ⟩, qd⟩
        have hq'' : q' = ((qi, qj, qσ), qd) := hq'
        rw [hq'] at hpf; rw [hq''] at hi' hj' hq'2; dsimp only at hpf hi' hj' hq'2
        subst hi'; subst hj'; subst hq'2; rw [hsame i₂ j₂ qσ σ₂ (hpf.trans hf)]
    rcases canonV_eq_iff.mp (congrFun hf 2).symm with ⟨k, hk, hsh⟩
    have hm_not : ∀ (τ : Equiv.Perm (Fin 4)) (r : Fin 4),
        flagMask τ 2 r = if r = τ 3 then false else true := fun τ r => by
      dsimp only [flagMask]
      by_cases hr : r = τ 3
      · subst hr; rw [if_pos rfl, Equiv.symm_apply_apply]; rfl
      · rw [if_neg hr, if_pos]
        have hne : τ.symm r ≠ 3 := fun h => hr (by rw [← h]; simp)
        exact Fin.le_def.mpr (by have := (τ.symm r).isLt; have := Fin.val_ne_of_ne hne; omega)
    have hside : ∀ (i : Fin 3) (j : Fin (3 * p)) (τ : Equiv.Perm (Fin 4)),
        (τ 3 = 0 → (flagLift hp i j τ 2).1 = (sideSingle ⟨i.1 + 1, by omega⟩, sideEdge j)) ∧
        (τ 3 = 1 → (flagLift hp i j τ 2).1 = (sideSingle ⟨i.1, by omega⟩, sideEdge j)) ∧
        (τ 3 = 2 → (flagLift hp i j τ 2).1 = (sideEdge ⟨i.1, by omega⟩,
          sideSingle ⟨(j.1 + 1) % (3 * p), Nat.mod_lt _ (by omega)⟩)) ∧
        (τ 3 = 3 → (flagLift hp i j τ 2).1 = (sideEdge ⟨i.1, by omega⟩, sideSingle j)) := by
      intro i j τ; have hi := i.isLt
      have hmi : (i.1 + 1) % (3 * p) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hm0 : ∀ h : τ 3 = 0, flagMask τ 2 0 = false ∧ flagMask τ 2 1 = true ∧
          flagMask τ 2 2 = true ∧ flagMask τ 2 3 = true := fun h => by simp [hm_not, h]
      have hm1 : ∀ h : τ 3 = 1, flagMask τ 2 0 = true ∧ flagMask τ 2 1 = false ∧
          flagMask τ 2 2 = true ∧ flagMask τ 2 3 = true := fun h => by simp [hm_not, h]
      have hm2 : ∀ h : τ 3 = 2, flagMask τ 2 0 = true ∧ flagMask τ 2 1 = true ∧
          flagMask τ 2 2 = false ∧ flagMask τ 2 3 = true := fun h => by simp [hm_not, h]
      have hm3 : ∀ h : τ 3 = 3, flagMask τ 2 0 = true ∧ flagMask τ 2 1 = true ∧
          flagMask τ 2 2 = true ∧ flagMask τ 2 3 = false := fun h => by simp [hm_not, h]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rcases hm0 h with ⟨a0, a1, a2, a3⟩
        refine Prod.ext ?_ (by simp only [flagLift, joinOfMask, a2, a3, patOfPair])
        simp only [flagLift, joinOfMask, a0, a1, patOfPair, sideSingle]
        exact Subtype.ext (Prod.ext rfl (Fin.ext hmi))
      · rcases hm1 h with ⟨a0, a1, a2, a3⟩
        simp only [flagLift, joinOfMask, a0, a1, a2, a3, patOfPair]
      · rcases hm2 h with ⟨a0, a1, a2, a3⟩
        simp only [flagLift, joinOfMask, a0, a1, a2, a3, patOfPair]
      · rcases hm3 h with ⟨a0, a1, a2, a3⟩
        simp only [flagLift, joinOfMask, a0, a1, a2, a3, patOfPair]
    have hi1 := i₁.isLt; have hi2 := i₂.isLt; have hj1 := j₁.isLt; have hj2 := j₂.isLt
    have hs1 := hside i₁ j₁ σ₁; have hs2 := hside i₂ j₂ σ₂
    have hsh2 : flagLift hp i₂ j₂ σ₂ 2 = shiftV k (flagLift hp i₁ j₁ σ₁ 2) := hsh
    have hss_c : ∀ u : SidePat (3 * p), (shiftSide k u).1.1.1 = u.1.1.1 := fun u => by
      dsimp only [shiftSide]; split_ifs <;> rfl
    have hss_x : ∀ u : SidePat (3 * p), u.1.1.1 ≠ 0 →
        (shiftSide k u).1.2.1 = (u.1.2.1 + 3 * k) % (3 * p) := fun u hu => by
      dsimp only [shiftSide]; rw [dif_neg hu]
    have hne0_2 : (flagLift hp i₁ j₁ σ₁ 2).1.1.1.1.1 ≠ 0 ∧
        (flagLift hp i₁ j₁ σ₁ 2).1.2.1.1.1 ≠ 0 := by
      rcases fin4_eq (σ₁ 3) with h | h | h | h
      · rw [hs1.1 h]; simp [sideSingle, sideEdge]
      · rw [hs1.2.1 h]; simp [sideSingle, sideEdge]
      · rw [hs1.2.2.1 h]; simp [sideSingle, sideEdge]
      · rw [hs1.2.2.2 h]; simp [sideSingle, sideEdge]
    have hcard0 : (flagLift hp i₂ j₂ σ₂ 2).1.1.1.1.1 = (flagLift hp i₁ j₁ σ₁ 2).1.1.1.1.1 := by
      rw [hsh2]; exact hss_c _
    have hfstsnd : (flagLift hp i₂ j₂ σ₂ 2).1.1.1.2.1 =
          ((flagLift hp i₁ j₁ σ₁ 2).1.1.1.2.1 + 3 * k) % (3 * p) ∧
        (flagLift hp i₂ j₂ σ₂ 2).1.2.1.2.1 =
          ((flagLift hp i₁ j₁ σ₁ 2).1.2.1.2.1 + 3 * k) % (3 * p) :=
      ⟨by rw [hsh2]; exact hss_x _ hne0_2.1, by rw [hsh2]; exact hss_x _ hne0_2.2⟩
    rcases fin4_eq (σ₁ 3) with h1 | h1 | h1 | h1
    · have e1 := hs1.1 h1
      have h2_01 : σ₂ 3 = 0 ∨ σ₂ 3 = 1 := by
        rcases fin4_eq (σ₂ 3) with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · rw [e1, hs2.2.2.1 h] at hcard0; cases hcard0
        · rw [e1, hs2.2.2.2 h] at hcard0; cases hcard0
      have hfx : (if σ₂ 3 = 0 then i₂.1 + 1 else i₂.1) = (i₁.1 + 1 + 3 * k) % (3 * p) ∧
          j₂.1 = (j₁.1 + 3 * k) % (3 * p) := by
        rcases h2_01 with h | h
        · rw [e1, hs2.1 h] at hfstsnd; simpa [h, sideSingle, sideEdge] using hfstsnd
        · rw [e1, hs2.2.1 h] at hfstsnd; simpa [h, sideSingle, sideEdge] using hfstsnd
      rw [mod_of_lt_two (by omega)] at hfx
      by_cases hlt1 : i₁.1 < 2
      · have hqp : q'.1.1 = ⟨i₁.1 + 1, by omega⟩ ∧ q'.1.2.1 = j₁ := by
          dsimp only [q', lensParamPartner]; rw [dif_neg hnot3, if_pos h1, dif_pos hlt1]
          exact ⟨rfl, rfl⟩
        have hk0 : k = 0 := by rcases h2_01 with h | h <;> simp only [h] at hfx <;>
          split_ifs at hfx <;> omega
        have hje : j₂ = j₁ := Fin.ext (by rw [hfx.2, hk0]; simp [Nat.mod_eq_of_lt hj1])
        have hf1 := hfx.1
        rw [hk0, mul_zero, add_zero, if_pos (by omega : i₁.1 + 1 < 3 * p)] at hf1
        rcases h2_01 with h | h
        · rw [if_pos h] at hf1; exact Or.inl ⟨Fin.ext (by omega), hje⟩
        · have hn0 : σ₂ 3 ≠ 0 := by rw [h]; simp
          rw [if_neg hn0] at hf1
          exact Or.inr ⟨Fin.ext (by rw [hqp.1]; exact hf1), hje.trans hqp.2.symm⟩
      · have hqp : q'.1.1 = 0 ∧
            q'.1.2.1 = ⟨(j₁.1 + 3 * (p - 1)) % (3 * p), Nat.mod_lt _ (by omega)⟩ := by
          dsimp only [q', lensParamPartner]; rw [dif_neg hnot3, if_pos h1, dif_neg hlt1]
          exact ⟨rfl, rfl⟩
        have hi1_2 : i₁.1 = 2 := by omega
        have h3k : (if σ₂ 3 = 0 then i₂.1 + 1 else i₂.1) = if k = p - 1 then 0 else 3 + 3 * k := by
          have := hfx.1; rw [hi1_2] at this
          by_cases hkp : k = p - 1
          · rw [if_pos hkp]; rw [hkp, show 2 + 1 + 3 * (p - 1) = 3 * p by omega,
              if_neg (lt_irrefl _), Nat.sub_self] at this; exact this
          · have hlt3 : 2 + 1 + 3 * k < 3 * p := by omega
            rw [if_neg hkp]; rw [if_pos hlt3] at this; omega
        rcases h2_01 with h | h
        · rw [if_pos h] at h3k
          by_cases hkp : k = p - 1
          · rw [if_pos hkp] at h3k; omega
          · rw [if_neg hkp] at h3k
            have hk0 : k = 0 := by omega
            exact Or.inl ⟨Fin.ext (by omega),
              Fin.ext (by rw [hfx.2, hk0]; simp [Nat.mod_eq_of_lt hj1])⟩
        · have hn0 : σ₂ 3 ≠ 0 := by rw [h]; simp
          rw [if_neg hn0] at h3k
          by_cases hkp : k = p - 1
          · rw [if_pos hkp] at h3k
            exact Or.inr ⟨Fin.ext (by rw [hqp.1]; exact h3k), Fin.ext (by rw [hqp.2, hfx.2, hkp])⟩
          · rw [if_neg hkp] at h3k; omega
    · have e1 := hs1.2.1 h1
      have h2_01 : σ₂ 3 = 0 ∨ σ₂ 3 = 1 := by
        rcases fin4_eq (σ₂ 3) with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · rw [e1, hs2.2.2.1 h] at hcard0; cases hcard0
        · rw [e1, hs2.2.2.2 h] at hcard0; cases hcard0
      have hfx : (if σ₂ 3 = 0 then i₂.1 + 1 else i₂.1) = (i₁.1 + 3 * k) % (3 * p) ∧
          j₂.1 = (j₁.1 + 3 * k) % (3 * p) := by
        rcases h2_01 with h | h
        · rw [e1, hs2.1 h] at hfstsnd; simpa [h, sideSingle, sideEdge] using hfstsnd
        · rw [e1, hs2.2.1 h] at hfstsnd; simpa [h, sideSingle, sideEdge] using hfstsnd
      rw [Nat.mod_eq_of_lt (by omega : i₁.1 + 3 * k < 3 * p)] at hfx
      by_cases hpos1 : 0 < i₁.1
      · have hqp : q'.1.1 = ⟨i₁.1 - 1, by omega⟩ ∧ q'.1.2.1 = j₁ := by
          have h10 : σ₁ 3 ≠ 0 := by rw [h1]; simp
          dsimp only [q', lensParamPartner]
          rw [dif_neg hnot3, if_neg h10, if_pos h1, dif_pos hpos1]; exact ⟨rfl, rfl⟩
        rcases h2_01 with h | h
        · have hf1 := hfx.1; rw [if_pos h] at hf1
          have hk0 : k = 0 := by omega
          exact Or.inr ⟨Fin.ext (by rw [hqp.1]; change i₂.1 = i₁.1 - 1; omega),
            (Fin.ext (by rw [hfx.2, hk0]; simp [Nat.mod_eq_of_lt hj1])).trans hqp.2.symm⟩
        · have hn0 : σ₂ 3 ≠ 0 := by rw [h]; simp
          have hf1 := hfx.1; rw [if_neg hn0] at hf1
          have hk0 : k = 0 := by omega
          exact Or.inl ⟨Fin.ext (by omega),
            Fin.ext (by rw [hfx.2, hk0]; simp [Nat.mod_eq_of_lt hj1])⟩
      · have hqp : q'.1.1 = 2 ∧ q'.1.2.1 = ⟨(j₁.1 + 3) % (3 * p), Nat.mod_lt _ (by omega)⟩ := by
          have h10 : σ₁ 3 ≠ 0 := by rw [h1]; simp
          dsimp only [q', lensParamPartner]
          rw [dif_neg hnot3, if_neg h10, if_pos h1, dif_neg hpos1]; exact ⟨rfl, rfl⟩
        rcases h2_01 with h | h
        · have hf1 := hfx.1; rw [if_pos h] at hf1
          have hk1 : k = 1 := by omega
          exact Or.inr ⟨Fin.ext (by rw [hqp.1]; change i₂.1 = 2; omega),
            Fin.ext (by rw [hqp.2, hfx.2, hk1, mul_one])⟩
        · have hn0 : σ₂ 3 ≠ 0 := by rw [h]; simp
          have hf1 := hfx.1; rw [if_neg hn0] at hf1
          have hk0 : k = 0 := by omega
          exact Or.inl ⟨Fin.ext (by omega),
            Fin.ext (by rw [hfx.2, hk0]; simp [Nat.mod_eq_of_lt hj1])⟩
    · have e1 := hs1.2.2.1 h1
      have hqp : q'.1.1 = i₁ ∧ q'.1.2.1 = ⟨(j₁.1 + 1) % (3 * p), Nat.mod_lt _ (by omega)⟩ := by
        simp [q', lensParamPartner, h1]
      rcases fin4_eq (σ₂ 3) with h | h | h | h
      · rw [e1, hs2.1 h] at hcard0; cases hcard0
      · rw [e1, hs2.2.1 h] at hcard0; cases hcard0
      · rw [e1, hs2.2.2.1 h] at hfstsnd; dsimp only [sideSingle, sideEdge] at hfstsnd
        rw [Nat.mod_eq_of_lt (by omega : i₁.1 + 3 * k < 3 * p)] at hfstsnd
        have hk0 : k = 0 := by omega
        have hy : (j₂.1 + 1) % (3 * p) = (j₁.1 + 1) % (3 * p) := by
          simpa [hk0, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega : 0 < 3 * p))] using hfstsnd.2
        rw [mod_of_lt_two (by omega), mod_of_lt_two (by omega)] at hy
        exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by split_ifs at hy <;> omega)⟩
      · rw [e1, hs2.2.2.2 h] at hfstsnd; dsimp only [sideSingle, sideEdge] at hfstsnd
        rw [Nat.mod_eq_of_lt (by omega : i₁.1 + 3 * k < 3 * p)] at hfstsnd
        have hk0 : k = 0 := by omega
        exact Or.inr ⟨Fin.ext (by rw [hqp.1]; omega), Fin.ext (by
          rw [hqp.2]; simpa [hk0, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega : 0 < 3 * p))]
            using hfstsnd.2)⟩
    · have e1 := hs1.2.2.2 h1
      have hqp : q'.1.1 = i₁ ∧
          q'.1.2.1 = ⟨(j₁.1 + (3 * p - 1)) % (3 * p), Nat.mod_lt _ (by omega)⟩ := by
        simp [q', lensParamPartner, h1]
      rcases fin4_eq (σ₂ 3) with h | h | h | h
      · rw [e1, hs2.1 h] at hcard0; cases hcard0
      · rw [e1, hs2.2.1 h] at hcard0; cases hcard0
      · rw [e1, hs2.2.2.1 h] at hfstsnd; dsimp only [sideSingle, sideEdge] at hfstsnd
        rw [Nat.mod_eq_of_lt (by omega : i₁.1 + 3 * k < 3 * p)] at hfstsnd
        have hk0 : k = 0 := by omega
        have hy : (j₂.1 + 1) % (3 * p) = j₁.1 := by
          simpa [hk0, Nat.mod_eq_of_lt hj1] using hfstsnd.2
        exact Or.inr ⟨Fin.ext (by rw [hqp.1]; omega), Fin.ext (by
          rw [hqp.2]; dsimp only; rw [mod_of_lt_two (by omega)] at hy; rw [mod_of_lt_two (by omega)]
          split_ifs at hy <;> split_ifs <;> omega)⟩
      · rw [e1, hs2.2.2.2 h] at hfstsnd; dsimp only [sideSingle, sideEdge] at hfstsnd
        rw [Nat.mod_eq_of_lt (by omega : i₁.1 + 3 * k < 3 * p)] at hfstsnd
        have hk0 : k = 0 := by omega
        exact Or.inl ⟨Fin.ext (by omega),
          Fin.ext (by simpa [hk0, Nat.mod_eq_of_lt hj1] using hfstsnd.2)⟩
private lemma lensParamPartner_sgn {p : ℕ} (hp : 2 ≤ p) (q : LensParam p × Fin 4) :
    let q' := lensParamPartner hp q
    faceSign (Equiv.Perm.sign q'.1.2.2 == 1) q'.2 =
      !(faceSign (Equiv.Perm.sign q.1.2.2 == 1) q.2) := by
  have hfl : ∀ (τ σ : Equiv.Perm (Fin 4)), Equiv.Perm.sign τ = -1 →
      (Equiv.Perm.sign (τ * σ) == 1) = !(Equiv.Perm.sign σ == 1) := fun τ σ hτ => by
    rw [map_mul, hτ]; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hfr : ∀ (σ τ : Equiv.Perm (Fin 4)), Equiv.Perm.sign τ = -1 →
      (Equiv.Perm.sign (σ * τ) == 1) = !(Equiv.Perm.sign σ == 1) := fun σ τ hτ => by
    rw [map_mul, hτ]; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hbne : ∀ a b : Bool, ((!a) == b) = !(a == b) := fun a b => by cases a <;> cases b <;> rfl
  rcases q with ⟨⟨i, j, σ⟩, d⟩
  by_cases hd : d.1 < 3
  · simp only [lensParamPartner, dif_pos hd, faceSign]
    rw [hfr σ _ (Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by dsimp; omega))), hbne]
  · have hd3 : d = 3 := Fin.ext (by omega); subst hd3
    have hnot3 : ¬ ((3 : Fin 4).1 < 3) := by omega
    have hs01 : Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) = -1 :=
      Equiv.Perm.sign_swap fun h => by cases h
    have hs23 : Equiv.Perm.sign (Equiv.swap (2 : Fin 4) 3) = -1 :=
      Equiv.Perm.sign_swap fun h => by cases h
    dsimp only [lensParamPartner]; rw [dif_neg hnot3]
    split_ifs <;> simp only [faceSign, hfl _ σ hs01, hfl _ σ hs23, hbne]
private def sig0Param {p : ℕ} (hp : 2 ≤ p) : LensParam p := (0, ⟨0, by omega⟩, 1)
private def wpStep {p : ℕ} (hp : 2 ≤ p) (a b : LensParam p) : Prop :=
  a ≠ sig0Param hp ∧ b ≠ sig0Param hp ∧ ∃ d : Fin 4, (lensParamPartner hp (a, d)).1 = b
private lemma wp_param_dual_conn {p : ℕ} (hp : 2 ≤ p) :
    ∀ a b : LensParam p, a ≠ sig0Param hp → b ≠ sig0Param hp →
      Relation.ReflTransGen (wpStep hp) a b := by
  let j0 : Fin (3 * p) := ⟨0, by omega⟩
  have hsymm : ∀ {a b}, wpStep hp a b → wpStep hp b a := by
    rintro a b ⟨ha, hb, d, rfl⟩
    refine ⟨hb, ha, (lensParamPartner hp (a, d)).2, ?_⟩
    exact congrArg Prod.fst (lensParamPartner_inv hp (a, d))
  have hsymm_rt : ∀ {a b}, Relation.ReflTransGen (wpStep hp) a b →
      Relation.ReflTransGen (wpStep hp) b a := by
    intro a b h; induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih => exact (Relation.ReflTransGen.single (hsymm hst)).trans ih
  have hperm_conn : ∀ (i : Fin 3) (j : Fin (3 * p)), (i ≠ 0 ∨ j ≠ j0) →
      ∀ σ : Equiv.Perm (Fin 4), Relation.ReflTransGen (wpStep hp) (i, j, 1) (i, j, σ) := by
    intro i j hij
    have hne : ∀ τ : Equiv.Perm (Fin 4), (i, j, τ) ≠ sig0Param hp := by
      intro τ h; simp only [sig0Param, Prod.mk.injEq] at h; rcases hij with hi | hj
      · exact hi h.1
      · exact hj h.2.1
    refine perm_adjSwap_induction Relation.ReflTransGen.refl fun τ a ih => ih.tail ?_
    refine ⟨hne τ, hne _, a.castSucc, ?_⟩
    have ha : a.castSucc.1 < 3 := a.isLt
    have hsucc : (⟨a.castSucc.1 + 1, by omega⟩ : Fin 4) = a.succ := Fin.ext rfl
    dsimp only [lensParamPartner]; rw [dif_pos ha, hsucc]
  have hj_step : ∀ (i : Fin 3) (j : Fin (3 * p)),
      let j' : Fin (3 * p) := ⟨(j.1 + 1) % (3 * p), Nat.mod_lt _ (by omega)⟩
      (i ≠ 0 ∨ j ≠ j0) → (i ≠ 0 ∨ j' ≠ j0) →
      Relation.ReflTransGen (wpStep hp) (i, j, 1) (i, j', 1) := by
    intro i j j' h1 h2
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    have hst : wpStep hp (i, j, σ) (i, j', Equiv.swap 2 3 * σ) := by
      refine ⟨fun h => ?_, fun h => ?_, 3, ?_⟩
      · exact h1.elim (fun a => a (Prod.mk.inj h).1)
          (fun a => a (Prod.mk.inj (Prod.mk.inj h).2).1)
      · exact h2.elim (fun a => a (Prod.mk.inj h).1)
          (fun a => a (Prod.mk.inj (Prod.mk.inj h).2).1)
      · have h3 : σ 3 = 2 := rfl; simp [lensParamPartner, h3, j']
    exact (hperm_conn i j h1 σ).trans
      ((Relation.ReflTransGen.single hst).trans (hsymm_rt (hperm_conn i j' h2 _)))
  have hgrid : ∀ (i : Fin 3) (j : Fin (3 * p)), (i ≠ 0 ∨ j ≠ j0) →
      Relation.ReflTransGen (wpStep hp) (1, j0, 1) (i, j, 1) := by
    have hj_chain : ∀ (i : Fin 3), i ≠ 0 → ∀ (n : ℕ) (hn : n < 3 * p),
        Relation.ReflTransGen (wpStep hp) (i, j0, 1) (i, ⟨n, hn⟩, 1) := by
      intro i hi n
      induction n with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ n ih =>
        intro hn
        have hst := hj_step i ⟨n, by omega⟩ (Or.inl hi) (Or.inl hi)
        have hmod : (⟨(n + 1) % (3 * p), Nat.mod_lt _ (by omega)⟩ : Fin (3 * p)) = ⟨n + 1, hn⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hn)
        rw [hmod] at hst; exact (ih (by omega)).trans hst
    have hj0_chain : ∀ (n : ℕ) (hn : n + 1 < 3 * p),
        Relation.ReflTransGen (wpStep hp) (0, ⟨1, by omega⟩, 1) (0, ⟨n + 1, hn⟩, 1) := by
      intro n
      induction n with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ n ih =>
        intro hn
        have h1 : (⟨n + 1, by omega⟩ : Fin (3 * p)) ≠ j0 := fun h => by
          have := congrArg Fin.val h; dsimp [j0] at this; omega
        have h2 : (⟨(n + 1 + 1) % (3 * p), Nat.mod_lt _ (by omega)⟩ : Fin (3 * p)) ≠ j0 :=
          fun h => by have := congrArg Fin.val h; dsimp [j0] at this;
                      rw [Nat.mod_eq_of_lt hn] at this; omega
        have hst := hj_step 0 ⟨n + 1, by omega⟩ (Or.inr h1) (Or.inr h2)
        have hmod : (⟨(n + 1 + 1) % (3 * p), Nat.mod_lt _ (by omega)⟩ : Fin (3 * p)) =
            ⟨n + 2, hn⟩ := Fin.ext (Nat.mod_eq_of_lt hn)
        rw [hmod] at hst; exact (ih (by omega)).trans hst
    have hi_step : ∀ (i : Fin 3) (hi : i.1 < 2) (j : Fin (3 * p)), (i ≠ 0 ∨ j ≠ j0) →
        Relation.ReflTransGen (wpStep hp) (i, j, 1) (⟨i.1 + 1, by omega⟩, j, 1) := by
      intro i hi j hij
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3
      have hi' : (⟨i.1 + 1, by omega⟩ : Fin 3) ≠ 0 := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hst : wpStep hp (i, j, σ) (⟨i.1 + 1, by omega⟩, j, Equiv.swap 0 1 * σ) := by
        refine ⟨fun h => by
            simp only [sig0Param, Prod.mk.injEq] at h
            exact hij.elim (fun a => a h.1) (fun a => a h.2.1),
          fun h => hi' (Prod.mk.inj h).1, 3, ?_⟩
        have h3 : σ 3 = 0 := rfl; simp [lensParamPartner, h3, hi]
      exact (hperm_conn i j hij σ).trans
        ((Relation.ReflTransGen.single hst).trans (hsymm_rt (hperm_conn _ j (Or.inl hi') _)))
    intro i j hij
    have hi1 : (1 : Fin 3) ≠ 0 := by omega
    have hi2 : (2 : Fin 3) ≠ 0 := by omega
    fin_cases i
    · have hjne : j ≠ j0 := hij.resolve_left (fun h => h rfl)
      have hjpos : 0 < j.1 := Nat.pos_of_ne_zero fun hz => hjne (Fin.ext hz)
      have h1_ne : (⟨1, by omega⟩ : Fin (3 * p)) ≠ j0 := fun h => by
        have := congrArg Fin.val h; dsimp [j0] at this; omega
      have h_to_01 : Relation.ReflTransGen (wpStep hp) (1, j0, 1) (0, ⟨1, by omega⟩, 1) :=
        (hj_chain 1 hi1 1 (by omega)).trans (hsymm_rt (hi_step 0 (by omega) ⟨1, by omega⟩
          (Or.inr h1_ne)))
      have hjeq : (⟨j.1 - 1 + 1, by have := j.isLt; omega⟩ : Fin (3 * p)) = j :=
        Fin.ext (by dsimp; omega)
      exact h_to_01.trans (hjeq ▸ hj0_chain (j.1 - 1) (by have := j.isLt; omega))
    · exact hj_chain 1 hi1 j.1 j.isLt
    · exact (hi_step 1 (by omega) j0 (Or.inl hi1)).trans (hj_chain 2 hi2 j.1 j.isLt)
  have hto_base : ∀ a : LensParam p, a ≠ sig0Param hp →
      Relation.ReflTransGen (wpStep hp) (1, j0, 1) a := by
    rintro ⟨i, j, σ⟩ hne
    by_cases hij : i ≠ 0 ∨ j ≠ j0
    · exact (hgrid i j hij).trans (hperm_conn i j hij σ)
    · have hi0 : i = 0 := not_not.mp (not_or.mp hij).1
      have hj0 : j = j0 := not_not.mp (not_or.mp hij).2; subst hi0; subst hj0
      let b := (lensParamPartner hp ((0, j0, σ), 3)).1
      have hb_out : b.1 ≠ 0 ∨ b.2.1 ≠ j0 := by
        dsimp only [b, lensParamPartner]; rw [dif_neg (show ¬ ((3 : Fin 4).1 < 3) by omega)]
        rcases fin4_eq (σ 3) with h3 | h3 | h3 | h3 <;>
          simp only [h3, Fin.isValue, ↓reduceIte]
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · right; simp [j0, Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 1 < 3 * p)]
        · right; intro he; have := congrArg Fin.val he; dsimp [j0] at this
          rw [zero_add, Nat.mod_eq_of_lt (by omega : 3 * p - 1 < 3 * p)] at this; omega
      have hb_ne : b ≠ sig0Param hp := fun h =>
        hb_out.elim (fun a => a (congrArg Prod.fst h))
          (fun a => a (congrArg (fun q : LensParam p => q.2.1) h))
      have hst : wpStep hp (0, j0, σ) b := ⟨hne, hb_ne, 3, rfl⟩
      exact ((hgrid b.1 b.2.1 hb_out).trans (hperm_conn b.1 b.2.1 hb_out b.2.2)).trans
        (Relation.ReflTransGen.single (hsymm hst))
  intro a b ha hb; exact (hsymm_rt (hto_base a ha)).trans (hto_base b hb)
private noncomputable def lensPartner {p : ℕ} (hp : 2 ≤ p)
    (td : (Fin 4 → LensV p) × Fin 4) : (Fin 4 → LensV p) × Fin 4 :=
  if h : ∃ q : LensParam p, td.1 = lensTet hp q.1 q.2.1 q.2.2 then
    let q' := lensParamPartner hp (Classical.choose h, td.2)
    (lensTet hp q'.1.1 q'.1.2.1 q'.1.2.2, q'.2)
  else td
private lemma lensPartner_inv {p : ℕ} (hp : 2 ≤ p) (td : (Fin 4 → LensV p) × Fin 4)
    (htd : td.1 ∈ Finset.univ.image (fun q : LensParam p => lensTet hp q.1 q.2.1 q.2.2)) :
    lensPartner hp (lensPartner hp td) = td := by
  rcases td with ⟨t, d⟩; rcases mem_image.mp htd with ⟨q, _, rfl⟩
  have hex : ∃ q' : LensParam p, lensTet hp q.1 q.2.1 q.2.2 =
      lensTet hp q'.1 q'.2.1 q'.2.2 := ⟨q, rfl⟩
  have hq : Classical.choose hex = q := lensTet_inj hp (Classical.choose_spec hex).symm
  unfold lensPartner; dsimp only; rw [dif_pos hex, hq]; dsimp only
  set q' := lensParamPartner hp (q, d)
  have hex2 : ∃ q'' : LensParam p, lensTet hp q'.1.1 q'.1.2.1 q'.1.2.2 =
      lensTet hp q''.1 q''.2.1 q''.2.2 := ⟨q'.1, rfl⟩
  have hq2 : Classical.choose hex2 = q'.1 := lensTet_inj hp (Classical.choose_spec hex2).symm
  rw [dif_pos hex2, hq2, show (q'.1, q'.2) = q' from Prod.mk.eta, lensParamPartner_inv hp (q, d)]
private noncomputable def lensMan (p : ℕ) (hp : 2 ≤ p) : PMan3 (LensV p) where
  tets := Finset.univ.image (fun q : LensParam p => lensTet hp q.1 q.2.1 q.2.2)
  sgn t := if h : ∃ q : LensParam p, t = lensTet hp q.1 q.2.1 q.2.2 then
      Equiv.Perm.sign (Classical.choose h).2.2 == 1
    else true
  nonempty := ⟨lensTet hp 0 ⟨0, by omega⟩ 1,
    mem_image.mpr ⟨(0, ⟨0, by omega⟩, 1), mem_univ _, rfl⟩⟩
  mono t ht := by
    rcases mem_image.mp ht with ⟨q, _, rfl⟩; exact lensTet_strictMono hp q.1 q.2.1 q.2.2
  partner := lensPartner hp
  partner_mem td htd := by
    rcases mem_image.mp htd with ⟨q, _, hq⟩
    have hex : ∃ q' : LensParam p, td.1 = lensTet hp q'.1 q'.2.1 q'.2.2 := ⟨q, hq.symm⟩
    simp only [lensPartner, dif_pos hex]
    exact mem_image_of_mem (fun q : LensParam p => lensTet hp q.1 q.2.1 q.2.2)
      (mem_univ _)
  partner_inv := lensPartner_inv hp
  partner_face td htd := by
    rcases td with ⟨t, d⟩; rcases mem_image.mp htd with ⟨q, _, rfl⟩
    have hex : ∃ q' : LensParam p, lensTet hp q.1 q.2.1 q.2.2 =
        lensTet hp q'.1 q'.2.1 q'.2.2 := ⟨q, rfl⟩
    have hq : Classical.choose hex = q := lensTet_inj hp (Classical.choose_spec hex).symm
    unfold lensPartner; dsimp only; rw [dif_pos hex, hq]; exact lensParamPartner_face hp (q, d)
  partner_unique t₁ ht₁ d₁ t₂ ht₂ d₂ hf := by
    rcases mem_image.mp ht₁ with ⟨q₁, _, rfl⟩
    rcases mem_image.mp ht₂ with ⟨q₂, _, rfl⟩
    have hex : ∃ q' : LensParam p, lensTet hp q₁.1 q₁.2.1 q₁.2.2 =
        lensTet hp q'.1 q'.2.1 q'.2.2 := ⟨q₁, rfl⟩
    have hq : Classical.choose hex = q₁ := lensTet_inj hp (Classical.choose_spec hex).symm
    unfold lensPartner; dsimp only; rw [dif_pos hex, hq]
    rcases lensParamPartner_unique hp (q₁, d₁) (q₂, d₂) hf with h1 | h2
    · left; cases h1; rfl
    · right
      have e1 := congrArg Prod.fst h2; have e2 := congrArg Prod.snd h2
      dsimp only at e1 e2; rw [e1, e2]
  partner_sgn td htd := by
    rcases td with ⟨t, d⟩; rcases mem_image.mp htd with ⟨q, _, rfl⟩
    have hs : ∀ r : LensParam p, (if h : ∃ q' : LensParam p, lensTet hp r.1 r.2.1 r.2.2 =
            lensTet hp q'.1 q'.2.1 q'.2.2 then
          Equiv.Perm.sign (Classical.choose h).2.2 == 1 else true) =
        (Equiv.Perm.sign r.2.2 == 1) := by
      intro r
      have hr : ∃ q' : LensParam p, lensTet hp r.1 r.2.1 r.2.2 =
          lensTet hp q'.1 q'.2.1 q'.2.2 := ⟨r, rfl⟩
      rw [dif_pos hr, lensTet_inj hp (Classical.choose_spec hr).symm]
    have hex : ∃ q' : LensParam p, lensTet hp q.1 q.2.1 q.2.2 =
        lensTet hp q'.1 q'.2.1 q'.2.2 := ⟨q, rfl⟩
    have hq : Classical.choose hex = q := lensTet_inj hp (Classical.choose_spec hex).symm
    unfold lensPartner; dsimp only; rw [dif_pos hex, hq]; dsimp only
    rw [hs, hs]; exact lensParamPartner_sgn hp (q, d)
  dual_conn t₁ ht₁ t₂ ht₂ := by
    let liftStep : ∀ {a b : LensParam p}, wpStep hp a b →
        Relation.ReflTransGen (fun x y => x ∈ Finset.univ.image
          (fun q : LensParam p => lensTet hp q.1 q.2.1 q.2.2) ∧
          ∃ d : Fin 4, (if h : ∃ q : LensParam p, x = lensTet hp q.1 q.2.1 q.2.2 then
              let q' := lensParamPartner hp (Classical.choose h, d)
              (lensTet hp q'.1.1 q'.1.2.1 q'.1.2.2, q'.2) else (x, d)).1 = y)
          (lensTet hp a.1 a.2.1 a.2.2) (lensTet hp b.1 b.2.1 b.2.2) := by
      rintro a b ⟨_, _, d, rfl⟩
      refine Relation.ReflTransGen.single
        ⟨mem_image_of_mem (fun q : LensParam p => lensTet hp q.1 q.2.1 q.2.2)
          (mem_univ a), d, ?_⟩
      have hex : ∃ q : LensParam p, lensTet hp a.1 a.2.1 a.2.2 =
          lensTet hp q.1 q.2.1 q.2.2 := ⟨a, rfl⟩
      rw [dif_pos hex, lensTet_inj hp (Classical.choose_spec hex).symm]
    have liftRT : ∀ {a b : LensParam p}, Relation.ReflTransGen (wpStep hp) a b →
        Relation.ReflTransGen (fun x y => x ∈ Finset.univ.image
          (fun q : LensParam p => lensTet hp q.1 q.2.1 q.2.2) ∧
          ∃ d : Fin 4, (if h : ∃ q : LensParam p, x = lensTet hp q.1 q.2.1 q.2.2 then
              let q' := lensParamPartner hp (Classical.choose h, d)
              (lensTet hp q'.1.1 q'.1.2.1 q'.1.2.2, q'.2) else (x, d)).1 = y)
          (lensTet hp a.1 a.2.1 a.2.2) (lensTet hp b.1 b.2.1 b.2.2) := by
      intro a b h; induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih => exact ih.trans (liftStep hst)
    have hto_not0 : ∀ a : LensParam p, ∃ a' : LensParam p, a' ≠ sig0Param hp ∧
        Relation.ReflTransGen (fun x y => x ∈ Finset.univ.image
          (fun q : LensParam p => lensTet hp q.1 q.2.1 q.2.2) ∧
          ∃ d : Fin 4, (if h : ∃ q : LensParam p, x = lensTet hp q.1 q.2.1 q.2.2 then
              let q' := lensParamPartner hp (Classical.choose h, d)
              (lensTet hp q'.1.1 q'.1.2.1 q'.1.2.2, q'.2) else (x, d)).1 = y)
          (lensTet hp a.1 a.2.1 a.2.2) (lensTet hp a'.1 a'.2.1 a'.2.2) := by
      intro a
      by_cases ha : a = sig0Param hp
      · subst ha
        let a' : LensParam p := (0, ⟨0, by omega⟩, Equiv.swap 0 1)
        have ha' : a' ≠ sig0Param hp := by
          intro h; have := congrArg (fun q : LensParam p => q.2.2 0) h
          simp [a', sig0Param] at this
        refine ⟨a', ha', Relation.ReflTransGen.single
          ⟨mem_image_of_mem (fun q : LensParam p => lensTet hp q.1 q.2.1 q.2.2)
            (mem_univ _), 0, ?_⟩⟩
        have hex : ∃ q : LensParam p,
            lensTet hp (sig0Param hp).1 (sig0Param hp).2.1 (sig0Param hp).2.2 =
              lensTet hp q.1 q.2.1 q.2.2 := ⟨sig0Param hp, rfl⟩
        simp only [dif_pos hex, lensTet_inj hp (Classical.choose_spec hex).symm]
        simp [sig0Param, lensParamPartner, a']
      · exact ⟨a, ha, Relation.ReflTransGen.refl⟩
    rcases mem_image.mp ht₁ with ⟨q₁, _, rfl⟩
    rcases mem_image.mp ht₂ with ⟨q₂, _, rfl⟩; rcases hto_not0 q₁ with ⟨q₁', h1, r1⟩
    by_cases h2 : q₂ = sig0Param hp
    · subst h2
      let a' : LensParam p := (0, ⟨0, by omega⟩, Equiv.swap 0 1)
      have ha' : a' ≠ sig0Param hp := fun h => by
        have := congrArg (fun q : LensParam p => q.2.2 0) h; simp [a', sig0Param] at this
      refine (r1.trans (liftRT (wp_param_dual_conn hp q₁' a' h1 ha'))).tail
        ⟨mem_image_of_mem (fun q : LensParam p => lensTet hp q.1 q.2.1 q.2.2)
          (mem_univ a'), 0, ?_⟩
      have hex : ∃ q : LensParam p, lensTet hp a'.1 a'.2.1 a'.2.2 =
          lensTet hp q.1 q.2.1 q.2.2 := ⟨a', rfl⟩
      rw [dif_pos hex, lensTet_inj hp (Classical.choose_spec hex).symm]
      simp [a', lensParamPartner, sig0Param]
    · exact r1.trans (liftRT (wp_param_dual_conn hp q₁' q₂ h1 h2))
private lemma lensMan_sgn {p : ℕ} (hp : 2 ≤ p) (q : LensParam p) :
    (lensMan p hp).sgn (lensTet hp q.1 q.2.1 q.2.2) = (Equiv.Perm.sign q.2.2 == 1) := by
  change (if h : ∃ q' : LensParam p, lensTet hp q.1 q.2.1 q.2.2 = lensTet hp q'.1 q'.2.1 q'.2.2 then
    Equiv.Perm.sign (Classical.choose h).2.2 == 1 else true) = _
  have hex : ∃ q' : LensParam p, lensTet hp q.1 q.2.1 q.2.2 =
      lensTet hp q'.1 q'.2.1 q'.2.2 := ⟨q, rfl⟩
  rw [dif_pos hex, lensTet_inj hp (Classical.choose_spec hex).symm]
private lemma lensMan_partner {p : ℕ} (hp : 2 ≤ p) (q : LensParam p) (d : Fin 4) :
    (lensMan p hp).partner (lensTet hp q.1 q.2.1 q.2.2, d) = let q' := lensParamPartner hp (q, d)
      (lensTet hp q'.1.1 q'.1.2.1 q'.1.2.2, q'.2) := by
  change (if h : ∃ q' : LensParam p, lensTet hp q.1 q.2.1 q.2.2 =
      lensTet hp q'.1 q'.2.1 q'.2.2 then _ else _) = _
  have hex : ∃ q' : LensParam p, lensTet hp q.1 q.2.1 q.2.2 =
      lensTet hp q'.1 q'.2.1 q'.2.2 := ⟨q, rfl⟩
  rw [dif_pos hex, lensTet_inj hp (Classical.choose_spec hex).symm]
private def sig0 {p : ℕ} (hp : 2 ≤ p) : Fin 4 → LensV p := lensTet hp 0 ⟨0, by omega⟩ 1
private lemma sig0_mem {p : ℕ} (hp : 2 ≤ p) : sig0 hp ∈ (lensMan p hp).tets :=
  mem_image.mpr ⟨sig0Param hp, mem_univ _, rfl⟩
private lemma sig0_sgn {p : ℕ} (hp : 2 ≤ p) : (lensMan p hp).sgn (sig0 hp) = true := by
  have h := lensMan_sgn hp (sig0Param hp); dsimp only [sig0Param] at h; simpa [sig0] using h
private noncomputable def wpTets {p : ℕ} (hp : 2 ≤ p) : Finset (Fin 4 → LensV p) :=
  (lensMan p hp).tets.erase (sig0 hp)
private def isWpSimplex {p : ℕ} (hp : 2 ≤ p) (s : Finset (LensV p)) : Prop :=
  ∃ t ∈ wpTets hp, s ⊆ Finset.univ.image t
private lemma wp_partner_sig0_mem {p : ℕ} (hp : 2 ≤ p) (d : Fin 4) :
    ((lensMan p hp).partner (sig0 hp, d)).1 ∈ wpTets hp := by
  refine Finset.mem_erase.mpr ⟨?_, (lensMan p hp).partner_mem (sig0 hp, d) (sig0_mem hp)⟩
  have hlp := lensMan_partner hp (sig0Param hp) d; dsimp only [sig0Param] at hlp; rw [sig0, hlp]
  intro heq
  have hp_eq : (lensParamPartner hp (sig0Param hp, d)).1 = sig0Param hp := lensTet_inj hp heq
  fin_cases d
  · have := congrArg (fun q : LensParam p => q.2.2 0) hp_eq
    simp [sig0Param, lensParamPartner] at this
  · have := congrArg (fun q : LensParam p => q.2.2 1) hp_eq
    simp [sig0Param, lensParamPartner] at this
  · have := congrArg (fun q : LensParam p => q.2.2 2) hp_eq
    simp [sig0Param, lensParamPartner] at this
  · have := congrArg (fun q : LensParam p => q.2.1.1) hp_eq
    simp [sig0Param, lensParamPartner, Nat.mod_eq_of_lt (by omega : 3 * p - 1 < 3 * p)] at this
    omega
private lemma isWpSimplex_of_card_le_three {p : ℕ} (hp : 2 ≤ p) {s : Finset (LensV p)}
    (hs : isSimplex (lensMan p hp) s) (hc : s.card ≤ 3) : isWpSimplex hp s := by
  rcases hs with ⟨t, ht, hst⟩
  by_cases hts : t = sig0 hp
  · subst hts
    have hcard4 : (Finset.univ.image (sig0 hp)).card = 4 := by
      rw [sig0, Finset.card_image_of_injective _ (lensTet_strictMono hp 0 ⟨0,
        by omega⟩ 1).injective]; simp
    obtain ⟨v, hv_in, hv_out⟩ : ∃ v ∈ Finset.univ.image (sig0 hp), v ∉ s := by
      by_contra hall
      have hsub : Finset.univ.image (sig0 hp) ⊆ s := fun v hv =>
        Classical.byContradiction fun hnv => hall ⟨v, hv, hnv⟩
      have := Finset.card_le_card hsub; omega
    rcases mem_image.mp hv_in with ⟨d, _, rfl⟩
    let q := (lensMan p hp).partner (sig0 hp, d)
    have hface : face3 q.1 q.2 = face3 (sig0 hp) d :=
      (lensMan p hp).partner_face (sig0 hp, d) (sig0_mem hp)
    refine ⟨q.1, wp_partner_sig0_mem hp d, fun x hx => ?_⟩
    rcases mem_image.mp (hst hx) with ⟨d', _, rfl⟩
    have hne : d' ≠ d := fun h => hv_out (h ▸ hx)
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hne
    have : sig0 hp (d.succAbove a) = q.1 (q.2.succAbove a) := (congrFun hface a).symm
    rw [this]; exact mem_image_of_mem q.1 (mem_univ _)
  · exact ⟨t, Finset.mem_erase.mpr ⟨hts, ht⟩, hst⟩
private lemma wp_full_boundary {p : ℕ} (hp : 2 ≤ p) {s : Finset (LensV p)}
    (hs : isWpSimplex hp s) (hsub : s ⊆ Finset.univ.image (sig0 hp)) : s.card ≤ 3 := by
  rcases hs with ⟨t, ht, hst⟩
  have hne : t ≠ sig0 hp := (Finset.mem_erase.mp ht).1
  have ht_mem : t ∈ (lensMan p hp).tets := (Finset.mem_erase.mp ht).2; by_contra hgt
  have hge : 4 ≤ s.card := by omega
  have hcard_sig : (Finset.univ.image (sig0 hp)).card = 4 := by
    rw [sig0, Finset.card_image_of_injective _ (lensTet_strictMono hp 0 ⟨0,
      by omega⟩ 1).injective]; simp
  have hcard_t : (Finset.univ.image t).card = 4 := by
    rw [Finset.card_image_of_injective _ ((lensMan p hp).mono t ht_mem).injective]; simp
  have he1 : s = Finset.univ.image (sig0 hp) := Finset.eq_of_subset_of_card_le hsub (by omega)
  have he2 : s = Finset.univ.image t := Finset.eq_of_subset_of_card_le hst (by omega)
  exact hne (strictMono_eq_of_image_eq ((lensMan p hp).mono t ht_mem)
    (lensTet_strictMono hp 0 ⟨0, by omega⟩ 1) (he2.symm.trans he1))
private lemma wp_collar_fourth_not_mem {p : ℕ} (hp : 2 ≤ p) (d : Fin 4) :
    let q := (lensMan p hp).partner (sig0 hp, d)
    q.1 q.2 ∉ Finset.univ.image (sig0 hp) := by
  intro q hmem
  have hq_wp : q.1 ∈ wpTets hp := wp_partner_sig0_mem hp d
  have hq_mem : q.1 ∈ (lensMan p hp).tets := (Finset.mem_erase.mp hq_wp).2
  have hface : face3 q.1 q.2 = face3 (sig0 hp) d :=
    (lensMan p hp).partner_face (sig0 hp, d) (sig0_mem hp)
  have hsub : Finset.univ.image q.1 ⊆ Finset.univ.image (sig0 hp) := by
    intro x hx; rcases mem_image.mp hx with ⟨r, _, rfl⟩
    by_cases hr : r = q.2
    · subst hr; exact hmem
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hr
      have : q.1 (q.2.succAbove a) = sig0 hp (d.succAbove a) := congrFun hface a
      rw [this]; exact mem_image_of_mem _ (mem_univ _)
  have hle := wp_full_boundary hp ⟨q.1, hq_wp, Finset.Subset.rfl⟩ hsub
  rw [Finset.card_image_of_injective _ ((lensMan p hp).mono q.1 hq_mem).injective] at hle
  simp at hle

/-! #### Explicit mod-`p` cocycles `α_p`, `β_p` and cup product `⟨α_p ⌣ β_p, [L_p]⟩ = 1` -/
private noncomputable def alphaNat {p : ℕ} (u v : LensV p) : ℕ := by
  classical
  exact if h1 : ∃ k < p, subJoin u.val (shiftV k v.val) then
    Classical.choose h1
  else if h2 : ∃ k < p, subJoin v.val (shiftV k u.val) then
    (p - Classical.choose h2) % p
  else 0
private lemma alphaNat_lt {p : ℕ} (hp : 2 ≤ p) (u v : LensV p) : alphaNat u v < p := by
  unfold alphaNat
  split_ifs with h1 h2
  · exact (Classical.choose_spec h1).1
  · exact Nat.mod_lt _ (by omega)
  · omega
private lemma alphaNat_canonV {p : ℕ} (hp : 2 ≤ p) {s₀ s₁ : JoinV p}
    (hsub : subJoin s₀ s₁ ∨ subJoin s₁ s₀) :
    alphaNat (canonV s₀) (canonV s₁) = (joinLvl s₁ + p - joinLvl s₀) % p := by
  have hl0 := joinLvl_lt s₀; have hl1 := joinLvl_lt s₁
  have hsub_shift : ∀ {a b : JoinV p}, subJoin a b →
      subJoin (canonV a).val (shiftV ((joinLvl b + p - joinLvl a) % p) (canonV b).val) := by
    intro a b hab pt hpt
    have hla := joinLvl_lt a; have hlb := joinLvl_lt b
    rcases (memJoin_shiftV (by omega) (p - joinLvl a) a pt).mp hpt with ⟨y, hy, hxy⟩
    have hyb : memJoin (shiftV (joinLvl b) (canonV b).val) (pt.1, y) := by
      rw [shiftV_canonV]; exact hab (pt.1, y) hy
    rcases (memJoin_shiftV (by omega) (joinLvl b) (canonV b).val (pt.1, y)).mp hyb with
      ⟨z, hz, hyz⟩
    rw [shiftV_mod, memJoin_shiftV (by omega)]; refine ⟨z, hz, ?_⟩
    rw [hxy, hyz, Nat.mod_add_mod]; congr 1; omega
  have hcard_le : ∀ {a b : JoinV p}, subJoin a b → joinCard a ≤ joinCard b := by
    intro a b hab
    have hs : ∀ (sa sb : SidePat (3 * p)), (∀ x, memSide sa x → memSide sb x) →
        sa.1.1.1 ≤ sb.1.1.1 := by
      intro sa sb hs
      have ha := sa.1.1.isLt; have hb := sb.1.1.isLt; have hia := sa.1.2.isLt
      by_cases za : sa.1.1.1 = 0
      · omega
      · by_cases oa : sa.1.1.1 = 1
        · have := hs sa.1.2 (Or.inl ⟨oa, rfl⟩); simp only [memSide] at this; omega
        · have ta : sa.1.1.1 = 2 := by omega
          have m1 := hs sa.1.2 (Or.inr ⟨ta, Or.inl rfl⟩)
          have m2 := hs ⟨(sa.1.2.1 + 1) % (3 * p), Nat.mod_lt _ (by omega)⟩ (Or.inr ⟨ta,
            Or.inr rfl⟩)
          have hne : (sa.1.2.1 + 1) % (3 * p) ≠ sa.1.2.1 := by
            rw [mod_of_lt_two (by omega)]; split_ifs <;> omega
          simp only [memSide] at m1 m2; omega
    exact Nat.add_le_add (hs _ _ fun x => hab (false, x)) (hs _ _ fun x => hab (true, x))
  rcases hsub with h01 | h10
  · let k := (joinLvl s₁ + p - joinLvl s₀) % p
    have hk : k < p := Nat.mod_lt _ (by omega)
    have hex : ∃ m < p, subJoin (canonV s₀).val (shiftV m (canonV s₁).val) :=
      ⟨k, hk, hsub_shift h01⟩
    unfold alphaNat; rw [dif_pos hex]
    exact shiftV_subJoin_unique hp (Classical.choose_spec hex).1 hk
      (Classical.choose_spec hex).2 (hsub_shift h01)
  · by_cases h1 : ∃ m < p, subJoin (canonV s₀).val (shiftV m (canonV s₁).val)
    · rcases h1 with ⟨m, hm, hsm⟩
      have hc1 := hcard_le h10
      have hc2 : joinCard s₀ ≤ joinCard s₁ := by
        have := hcard_le hsm; rwa [shiftV_card, canonV_card, canonV_card] at this
      have heq_s : s₁ = s₀ := by
        have hside_eq : ∀ (sa sb : SidePat (3 * p)), (∀ x, memSide sa x → memSide sb x) →
            sa.1.1.1 = sb.1.1.1 → sa = sb := by
          intro sa sb hs hce; refine memSide_ext (by omega) fun x => ⟨hs x, fun hbx => ?_⟩
          have ha := sa.1.1.isLt; have hia := sa.1.2.isLt; have hib := sb.1.2.isLt
          by_cases za : sa.1.1.1 = 0
          · simp only [memSide, ← hce, za] at hbx; omega
          · by_cases oa : sa.1.1.1 = 1
            · have m1 := hs sa.1.2 (Or.inl ⟨oa, rfl⟩)
              have e1 : sa.1.2.1 = sb.1.2.1 := by simp only [memSide, ← hce, oa] at m1; omega
              simp only [memSide, ← hce, oa, e1] at hbx ⊢; exact hbx
            · have ta : sa.1.1.1 = 2 := by omega
              have m1 := hs sa.1.2 (Or.inr ⟨ta, Or.inl rfl⟩)
              have m2 := hs ⟨(sa.1.2.1 + 1) % (3 * p), Nat.mod_lt _ (by omega)⟩
                (Or.inr ⟨ta, Or.inr rfl⟩)
              have hne1 : (sa.1.2.1 + 1) % (3 * p) ≠ sa.1.2.1 := by
                rw [mod_of_lt_two (by omega)]; split_ifs <;> omega
              have hne2 : ((sb.1.2.1 + 1) % (3 * p) + 1) % (3 * p) ≠ sb.1.2.1 := by
                by_cases h' : sb.1.2.1 + 1 < 3 * p
                · rw [Nat.mod_eq_of_lt h']; rw [mod_of_lt_two (by omega)]; split_ifs <;> omega
                · have : sb.1.2.1 + 1 = 3 * p := by omega
                  rw [this, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
              simp only [memSide, ← hce, ta] at m1 m2 hbx ⊢; rcases m1 with h1 | ⟨_, e1 | e1⟩
              · omega
              · rw [e1]; exact hbx
              · rcases m2 with h2 | ⟨_, e2 | e2⟩
                · omega
                · exfalso; rw [e1] at e2; exact hne2 e2
                · exfalso; rw [← e1] at e2; exact hne1 e2
        have hle1 : s₁.1.1.1.1.1 ≤ s₀.1.1.1.1.1 := by
          have ha := s₁.1.1.1.1.isLt; have hb := s₀.1.1.1.1.isLt
          by_cases z : s₁.1.1.1.1.1 = 0
          · omega
          · by_cases o : s₁.1.1.1.1.1 = 1
            · have := h10 (false, s₁.1.1.1.2) (Or.inl ⟨o, rfl⟩)
              simp only [memJoin, Bool.false_eq_true, ↓reduceIte, memSide] at this; omega
            · have t : s₁.1.1.1.1.1 = 2 := by omega
              have a1 := h10 (false, s₁.1.1.1.2) (Or.inr ⟨t, Or.inl rfl⟩)
              have a2 := h10 (false, ⟨(s₁.1.1.1.2.1 + 1) % (3 * p), Nat.mod_lt _ (by omega)⟩)
                (Or.inr ⟨t, Or.inr rfl⟩)
              have hne : (s₁.1.1.1.2.1 + 1) % (3 * p) ≠ s₁.1.1.1.2.1 := by
                rw [mod_of_lt_two (by omega)]; split_ifs <;> omega
              simp only [memJoin, Bool.false_eq_true, ↓reduceIte, memSide] at a1 a2; omega
        have hle2 : s₁.1.2.1.1.1 ≤ s₀.1.2.1.1.1 := by
          have ha := s₁.1.2.1.1.isLt; have hb := s₀.1.2.1.1.isLt
          by_cases z : s₁.1.2.1.1.1 = 0
          · omega
          · by_cases o : s₁.1.2.1.1.1 = 1
            · have := h10 (true, s₁.1.2.1.2) (Or.inl ⟨o, rfl⟩)
              simp only [memJoin, ↓reduceIte, memSide] at this; omega
            · have t : s₁.1.2.1.1.1 = 2 := by omega
              have a1 := h10 (true, s₁.1.2.1.2) (Or.inr ⟨t, Or.inl rfl⟩)
              have a2 := h10 (true, ⟨(s₁.1.2.1.2.1 + 1) % (3 * p), Nat.mod_lt _ (by omega)⟩)
                (Or.inr ⟨t, Or.inr rfl⟩)
              have hne : (s₁.1.2.1.2.1 + 1) % (3 * p) ≠ s₁.1.2.1.2.1 := by
                rw [mod_of_lt_two (by omega)]; split_ifs <;> omega
              simp only [memJoin, ↓reduceIte, memSide] at a1 a2; omega
        dsimp [joinCard] at hc1 hc2; apply Subtype.ext; apply Prod.ext
        · exact hside_eq _ _ (fun x => h10 (false, x)) (by omega)
        · exact hside_eq _ _ (fun x => h10 (true, x)) (by omega)
      subst heq_s
      have hex : ∃ m < p, subJoin (canonV s₁).val (shiftV m (canonV s₁).val) :=
        ⟨0, by omega, by rw [shiftV_zero]; exact fun _ h => h⟩
      unfold alphaNat; rw [dif_pos hex]
      have h0 := shiftV_subJoin_unique hp (Classical.choose_spec hex).1 (by omega : 0 < p)
        (Classical.choose_spec hex).2 (by rw [shiftV_zero]; exact fun _ h => h)
      rw [h0, show joinLvl s₁ + p - joinLvl s₁ = p by omega, Nat.mod_self]
    · let k := (joinLvl s₀ + p - joinLvl s₁) % p
      have hk : k < p := Nat.mod_lt _ (by omega)
      have hex2 : ∃ m < p, subJoin (canonV s₁).val (shiftV m (canonV s₀).val) :=
        ⟨k, hk, hsub_shift h10⟩
      unfold alphaNat; rw [dif_neg h1, dif_pos hex2]
      have hu := shiftV_subJoin_unique hp (Classical.choose_spec hex2).1 hk
        (Classical.choose_spec hex2).2 (hsub_shift h10)
      rw [hu]
      by_cases hle : joinLvl s₀ ≤ joinLvl s₁
      · by_cases he : joinLvl s₀ = joinLvl s₁
        · simp [k, he, show joinLvl s₁ + p - joinLvl s₁ = p by omega]
        · have hk_val : k = p - (joinLvl s₁ - joinLvl s₀) := by
            dsimp [k]; rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hk_val, show p - (p - (joinLvl s₁ - joinLvl s₀)) = joinLvl s₁ - joinLvl s₀ by omega,
            Nat.mod_eq_of_lt (by omega),
            show joinLvl s₁ + p - joinLvl s₀ = (joinLvl s₁ - joinLvl s₀) + p by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hk_val : k = joinLvl s₀ - joinLvl s₁ := by
          dsimp [k]; rw [show joinLvl s₀ + p - joinLvl s₁ = (joinLvl s₀ - joinLvl s₁) + p by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hk_val, show p - (joinLvl s₀ - joinLvl s₁) = joinLvl s₁ + p - joinLvl s₀ by omega]
private noncomputable def alphaP (p : ℕ) : Cochain (LensV p) 1 (ZMod p) :=
  fun w => (alphaNat (w 0) (w 1) : ZMod p)
private noncomputable def betaInt (p : ℕ) (w : Fin 3 → LensV p) : ℤ :=
  ((alphaNat (w 1) (w 2) : ℤ) - (alphaNat (w 0) (w 2) : ℤ) + (alphaNat (w 0) (w 1) : ℤ)) / (p : ℤ)
private noncomputable def betaP (p : ℕ) : Cochain (LensV p) 2 (ZMod p) :=
  fun w => (betaInt p w : ZMod p)
private lemma tuple_flagLift {p : ℕ} (hp : 2 ≤ p) {k : ℕ} {w : Fin k → LensV p}
    (hw : isTuple (lensMan p hp) w) :
    ∃ (q : LensParam p) (idx : Fin k → Fin 4),
      ∀ a, w a = canonV (flagLift hp q.1 q.2.1 q.2.2 (idx a)) := by
  rcases hw with ⟨t, ht, hwt⟩; rcases mem_image.mp ht with ⟨q, _, rfl⟩
  have hmem : ∀ a : Fin k, ∃ d : Fin 4, w a = canonV (flagLift hp q.1 q.2.1 q.2.2 d) := by
    intro a
    rcases mem_image.mp (hwt (mem_image_of_mem w (mem_univ a))) with
      ⟨d, _, hd⟩
    exact ⟨d, hd.symm⟩
  exact ⟨q, fun a => Classical.choose (hmem a), fun a => Classical.choose_spec (hmem a)⟩
private lemma alphaNat_add_dvd {p : ℕ} (hp : 2 ≤ p) {s₀ s₁ s₂ : JoinV p}
    (h01 : subJoin s₀ s₁ ∨ subJoin s₁ s₀) (h12 : subJoin s₁ s₂ ∨ subJoin s₂ s₁)
    (h02 : subJoin s₀ s₂ ∨ subJoin s₂ s₀) :
    (p : ℤ) ∣ ((alphaNat (canonV s₁) (canonV s₂) : ℤ)
      - (alphaNat (canonV s₀) (canonV s₂) : ℤ) + (alphaNat (canonV s₀) (canonV s₁) : ℤ)) := by
  rw [alphaNat_canonV hp h12, alphaNat_canonV hp h02, alphaNat_canonV hp h01]
  have l0 := joinLvl_lt s₀; have l1 := joinLvl_lt s₁; have l2 := joinLvl_lt s₂
  have hmod : ∀ a b : ℕ, a < p → b < p → (p : ℤ) ∣ (((b + p - a) % p : ℕ) : ℤ) - ((b : ℤ) - a) := by
    intro a b ha hb
    by_cases hlt : b < a
    · refine ⟨1, ?_⟩; rw [Nat.mod_eq_of_lt (by omega : b + p - a < p)]
      rw [Nat.cast_sub (by omega : a ≤ b + p), Nat.cast_add]; ring
    · refine ⟨0, ?_⟩; rw [show b + p - a = (b - a) + p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.cast_sub (by omega : a ≤ b)]; ring
  rcases hmod _ _ l1 l2 with ⟨q1, hq1⟩; rcases hmod _ _ l0 l2 with ⟨q2, hq2⟩
  rcases hmod _ _ l0 l1 with ⟨q3, hq3⟩; exact ⟨q1 - q2 + q3, by linarith⟩
private lemma alphaP_isCocycle (p : ℕ) (hp : 2 ≤ p) : IsCocycle (lensMan p hp) (alphaP p) := by
  intro w hw; rcases tuple_flagLift hp hw with ⟨⟨i, j, σ⟩, idx, hidx⟩
  have hsub : ∀ a b : Fin 3, subJoin (flagLift hp i j σ (idx a)) (flagLift hp i j σ (idx b)) ∨
      subJoin (flagLift hp i j σ (idx b)) (flagLift hp i j σ (idx a)) := fun a b =>
    (le_total (idx a) (idx b)).imp (flagLift_sub hp i j σ) (flagLift_sub hp i j σ)
  rcases alphaNat_add_dvd hp (hsub 0 1) (hsub 1 2) (hsub 0 2) with ⟨m, hm⟩; rw [cobound1_apply]
  simp only [alphaP, Matrix.cons_val_zero, Matrix.cons_val_one, hidx]
  have hcast : ((alphaNat (canonV (flagLift hp i j σ (idx 1)))
        (canonV (flagLift hp i j σ (idx 2))) : ℤ)
      - (alphaNat (canonV (flagLift hp i j σ (idx 0)))
        (canonV (flagLift hp i j σ (idx 2))) : ℤ)
      + (alphaNat (canonV (flagLift hp i j σ (idx 0)))
        (canonV (flagLift hp i j σ (idx 1))) : ℤ) : ZMod p) = 0 := by
    have hc := congrArg (Int.cast : ℤ → ZMod p) hm
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul] at hc
    simpa using hc
  simpa using hcast
private lemma betaP_isCocycle (p : ℕ) (hp : 2 ≤ p) : IsCocycle (lensMan p hp) (betaP p) := by
  intro w hw; rcases tuple_flagLift hp hw with ⟨⟨i, j, σ⟩, idx, hidx⟩
  have hsub : ∀ a b : Fin 4, subJoin (flagLift hp i j σ (idx a)) (flagLift hp i j σ (idx b)) ∨
      subJoin (flagLift hp i j σ (idx b)) (flagLift hp i j σ (idx a)) := fun a b =>
    (le_total (idx a) (idx b)).imp (flagLift_sub hp i j σ) (flagLift_sub hp i j σ)
  have hmul : ∀ a b c : Fin 4, (p : ℤ) * betaInt p ![w a, w b, w c] =
        (alphaNat (w b) (w c) : ℤ) - (alphaNat (w a) (w c) : ℤ) + (alphaNat (w a) (w b) : ℤ) := by
    intro a b c
    dsimp only [betaInt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have hdvd : (p : ℤ) ∣ ((alphaNat (w b) (w c) : ℤ) - (alphaNat (w a) (w c) : ℤ)
        + (alphaNat (w a) (w b) : ℤ)) := by
      rw [hidx a, hidx b, hidx c]; exact alphaNat_add_dvd hp (hsub a b) (hsub b c) (hsub a c)
    exact Int.mul_ediv_cancel' hdvd
  have hzero : betaInt p ![w 1, w 2, w 3] - betaInt p ![w 0, w 2, w 3]
      + betaInt p ![w 0, w 1, w 3] - betaInt p ![w 0, w 1, w 2] = 0 := by
    have hpz : (p : ℤ) ≠ 0 := by omega
    apply mul_left_cancel₀ hpz
    have := hmul 1 2 3; have := hmul 0 2 3; have := hmul 0 1 3; have := hmul 0 1 2; linarith
  rw [cobound2_apply]
  have hcast := congrArg (fun n : ℤ => (n : ZMod p)) hzero; simpa [betaP] using hcast
private lemma sig0_lvl_zero {p : ℕ} (hp : 2 ≤ p) (d : Fin 4) :
    joinLvl (flagLift hp 0 ⟨0, by omega⟩ 1 d) = 0 := by
  have hm : ∀ r : Fin 4, flagMask 1 d r = if r ≤ d then true else false := fun _ => rfl
  have h1 : (1 : ℕ) % (3 * p) = 1 := Nat.mod_eq_of_lt (by omega)
  rcases fin4_eq d with rfl | rfl | rfl | rfl <;>
    simp [joinLvl, joinAnchor, flagLift, joinOfMask, hm, patOfPair, sideEmpty, sideSingle, sideEdge]
private lemma alphaP_sig0_zero {p : ℕ} (hp : 2 ≤ p) (w : Fin 2 → LensV p)
    (hw : Finset.univ.image w ⊆ Finset.univ.image (sig0 hp)) : alphaP p w = 0 := by
  have hm : ∀ a : Fin 2, ∃ d : Fin 4, w a = canonV (flagLift hp 0 ⟨0, by omega⟩ 1 d) := fun a => by
    rcases mem_image.mp (hw (mem_image_of_mem w (mem_univ a))) with ⟨d, _, hd⟩
    exact ⟨d, hd.symm⟩
  rcases hm 0 with ⟨d0, h0⟩; rcases hm 1 with ⟨d1, h1⟩
  have hsub := (le_total d0 d1).imp (flagLift_sub hp 0 ⟨0, by omega⟩ 1) (flagLift_sub hp 0 ⟨0,
    by omega⟩ 1)
  simp only [alphaP, h0, h1, alphaNat_canonV hp hsub, sig0_lvl_zero, zero_add, tsub_zero,
    Nat.mod_self, Nat.cast_zero]
private lemma betaP_sig0_zero {p : ℕ} (hp : 2 ≤ p) (w : Fin 3 → LensV p)
    (hw : Finset.univ.image w ⊆ Finset.univ.image (sig0 hp)) : betaP p w = 0 := by
  have han : ∀ a b : Fin 3, alphaNat (w a) (w b) = 0 := fun a b => by
    rcases mem_image.mp (hw (mem_image_of_mem w (mem_univ a))) with
      ⟨da, _, hda⟩
    rcases mem_image.mp (hw (mem_image_of_mem w (mem_univ b))) with
      ⟨db, _, hdb⟩
    have hsub := (le_total da db).imp (flagLift_sub hp 0 ⟨0, by omega⟩ 1) (flagLift_sub hp 0 ⟨0,
      by omega⟩ 1)
    rw [← hda, ← hdb]; change alphaNat (canonV _) (canonV _) = 0
    rw [alphaNat_canonV hp hsub, sig0_lvl_zero, sig0_lvl_zero]; simp
  simp [betaP, betaInt, han]
private lemma betaInt_carry {p : ℕ} (hp : 2 ≤ p) {s₀ s₁ s₂ : JoinV p}
    (h01 : subJoin s₀ s₁) (h12 : subJoin s₁ s₂) :
    betaInt p ![canonV s₀, canonV s₁, canonV s₂] =
      if p ≤ (joinLvl s₁ + p - joinLvl s₀) % p + (joinLvl s₂ + p - joinLvl s₁) % p
      then 1 else 0 := by
  have h02 : subJoin s₀ s₂ := fun pt h => h12 pt (h01 pt h)
  have e12 := alphaNat_canonV hp (Or.inl h12)
  have e02 := alphaNat_canonV hp (Or.inl h02)
  have e01 := alphaNat_canonV hp (Or.inl h01)
  change ((alphaNat (canonV s₁) (canonV s₂) : ℤ) - alphaNat (canonV s₀) (canonV s₂)
    + alphaNat (canonV s₀) (canonV s₁)) / p = _
  rw [e12, e02, e01]
  set a := (joinLvl s₁ + p - joinLvl s₀) % p
  set b := (joinLvl s₂ + p - joinLvl s₁) % p
  set c := (joinLvl s₂ + p - joinLvl s₀) % p
  have ha : a < p := Nat.mod_lt _ (by omega)
  have hb : b < p := Nat.mod_lt _ (by omega)
  have hc : c < p := Nat.mod_lt _ (by omega)
  have hmod : (a + b) % p = c := by
    have l0 := joinLvl_lt s₀; have l1 := joinLvl_lt s₁; have l2 := joinLvl_lt s₂
    rw [Nat.add_mod_mod, Nat.mod_add_mod,
      show joinLvl s₁ + p - joinLvl s₀ + (joinLvl s₂ + p - joinLvl s₁) =
        (joinLvl s₂ + p - joinLvl s₀) + p by omega, Nat.add_mod_right]
  have hdiv : ∀ x : ℤ, x = (b : ℤ) - (c : ℤ) + (a : ℤ) →
      x / (p : ℤ) = if p ≤ a + b then 1 else 0 := fun x hx => by
    split_ifs with hge
    · have hlt : a + b - p < p := by omega
      have hc_eq : c = a + b - p := by
        have hab : a + b = (a + b - p) + p := by omega
        have hm' := hmod; rw [hab, Nat.add_mod_right, Nat.mod_eq_of_lt hlt] at hm'; exact hm'.symm
      have hxp : x = (p : ℤ) := by rw [hx, hc_eq]; omega
      have hp0 : (p : ℤ) ≠ 0 := by omega
      rw [hxp, Int.ediv_self hp0]
    · have hlt : a + b < p := by omega
      have hc_eq : c = a + b := by rw [← hmod, Nat.mod_eq_of_lt hlt]
      have hx0 : x = 0 := by rw [hx, hc_eq]; omega
      rw [hx0, Int.zero_ediv]
  exact hdiv _ rfl
private def revPerm4 : Equiv.Perm (Fin 4) where
  toFun r := ⟨3 - r.1, by omega⟩
  invFun r := ⟨3 - r.1, by omega⟩
  left_inv r := Fin.ext (by dsimp; omega)
  right_inv r := Fin.ext (by dsimp; omega)
private lemma revPerm4_sign : Equiv.Perm.sign revPerm4 = 1 := by
  have heq : revPerm4 = Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2 := by
    ext r; fin_cases r <;> rfl
  rw [heq, map_mul, Equiv.Perm.sign_swap (by omega), Equiv.Perm.sign_swap (by omega)]
  rfl
private lemma eval3_alphaP_cup_betaP (p : ℕ) (hp : 2 ≤ p) :
    eval3 (lensMan p hp) (cup12 (alphaP p) (betaP p)) = 1 := by
  rw [eval3]; change ∑ t ∈ Finset.univ.image _, _ = _
  rw [Finset.sum_image fun _ _ _ _ h => lensTet_inj hp h]
  have hlvl_side0 : ∀ (i : Fin 3) (j : Fin (3 * p)) (σ : Equiv.Perm (Fin 4)) (d : Fin 4),
      (σ.symm 0 ≤ d ∨ σ.symm 1 ≤ d) →
      joinLvl (flagLift hp i j σ d) = if σ.symm 0 ≤ d then 0 else if i.1 = 2 then 1 else 0 := by
    intro i j σ d h01
    have hi := i.isLt
    by_cases h0 : σ.symm 0 ≤ d
    · rw [if_pos h0]
      by_cases h1 : σ.symm 1 ≤ d <;> (
        simp only [joinLvl, joinAnchor, flagLift, joinOfMask, flagMask, if_pos h0, h1,
          ↓reduceIte, patOfPair, sideSingle, sideEdge]
        simp)
    · have h1 : σ.symm 1 ≤ d := h01.resolve_left h0
      simp only [joinLvl, joinAnchor, flagLift, joinOfMask, flagMask, if_neg h0, if_pos h1,
        patOfPair, sideSingle]
      rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < 3 * p)]
      split_ifs <;> omega
  have hlvl_side1 : ∀ (i : Fin 3) (j : Fin (3 * p)) (σ : Equiv.Perm (Fin 4)) (d : Fin 4),
      ¬ (σ.symm 0 ≤ d) → ¬ (σ.symm 1 ≤ d) →
      joinLvl (flagLift hp i j σ d) =
        if σ.symm 2 ≤ d then j.1 / 3 else ((j.1 + 1) % (3 * p)) / 3 := by
    intro i j σ d h0 h1
    by_cases h2 : σ.symm 2 ≤ d
    · rw [if_pos h2]
      by_cases h3 : σ.symm 3 ≤ d <;>
        simp [joinLvl, joinAnchor, flagLift, joinOfMask, flagMask, if_neg h0, if_neg h1,
          if_pos h2, h3, patOfPair, sideEmpty, sideSingle, sideEdge]
    · have h3 : σ.symm 3 ≤ d := by
        rcases flagMask_nonempty σ d with ⟨r, hr⟩; simp only [flagMask, ite_bool_true] at hr
        fin_cases r <;> tauto
      simp [joinLvl, joinAnchor, flagLift, joinOfMask, flagMask, if_neg h0, if_neg h1,
        if_neg h2, if_pos h3, patOfPair, sideEmpty, sideSingle]
  have hterm : ∀ q : LensParam p,
      boolSgn (ZMod p) ((lensMan p hp).sgn (lensTet hp q.1 q.2.1 q.2.2)) *
        cup12 (alphaP p) (betaP p) (lensTet hp q.1 q.2.1 q.2.2) =
      if q.1 = 2 ∧ q.2.2 = revPerm4 ∧ q.2.1.1 % 3 = 2 ∧ q.2.1.1 / 3 ≠ 1 then
        (-1 : ZMod p)
      else 0 := by
    rintro ⟨i, j, σ⟩
    have hi := i.isLt; have hj := j.isLt
    let fl := flagLift hp i j σ
    have hcup : cup12 (alphaP p) (betaP p) (lensTet hp i j σ) =
        (((joinLvl (fl 1) + p - joinLvl (fl 0)) % p : ℕ) : ZMod p) *
          ((if p ≤ (joinLvl (fl 2) + p - joinLvl (fl 1)) % p +
              (joinLvl (fl 3) + p - joinLvl (fl 2)) % p then (1 : ℤ) else 0) : ZMod p) := by
      simp only [cup12, alphaP, betaP, lensTet, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [alphaNat_canonV hp (Or.inl (flagLift_sub hp i j σ (show (0 : Fin 4) ≤ 1 by simp)))]
      have hbc := betaInt_carry hp (flagLift_sub hp i j σ (show (1 : Fin 4) ≤ 2 by simp))
        (flagLift_sub hp i j σ (show (2 : Fin 4) ≤ 3 by simp))
      have hbc' : (betaInt p ![canonV (flagLift hp i j σ 1), canonV (flagLift hp i j σ 2),
          canonV (flagLift hp i j σ 3)] : ZMod p) = _ :=
        congrArg (Int.cast : ℤ → ZMod p) hbc
      rw [hbc']; congr 1; split_ifs <;> simp
    have hl3 : joinLvl (fl 3) = 0 := by
      have hle3 : σ.symm 0 ≤ 3 := Fin.le_last _
      have h3 := hlvl_side0 i j σ 3 (Or.inl hle3); rwa [if_pos hle3] at h3
    by_cases hs01 : σ.symm 0 ≤ 1 ∨ σ.symm 1 ≤ 1
    · have hnot_rev : σ ≠ revPerm4 := by
        rintro rfl
        have : (revPerm4.symm 0).1 = 3 ∧ (revPerm4.symm 1).1 = 2 := ⟨rfl, rfl⟩
        rcases hs01 with h | h <;> (simp only [Fin.le_def] at h; omega)
      rw [if_neg (fun h => hnot_rev h.2.1), hcup]
      have hl1 := hlvl_side0 i j σ 1 hs01
      have hl2 := hlvl_side0 i j σ 2 (hs01.imp (fun h => le_trans h (by omega))
        (fun h => le_trans h (by omega)))
      have hlt_p : (joinLvl (fl 2) + p - joinLvl (fl 1)) % p +
          (joinLvl (fl 3) + p - joinLvl (fl 2)) % p < p := by
        rw [hl1, hl2, hl3]
        by_cases c0 : σ.symm 0 ≤ 1
        · have c0' : σ.symm 0 ≤ 2 := le_trans c0 (by omega); simp [if_pos c0, if_pos c0']; omega
        · rw [if_neg c0]
          by_cases c0' : σ.symm 0 ≤ 2 <;> by_cases ci : i.1 = 2 <;>
            simp [c0', ci, Nat.mod_eq_of_lt (by omega : p - 1 < p)] <;> omega
      rw [if_neg (not_le.mpr hlt_p)]; simp
    · have hn0 : ¬ (σ.symm 0 ≤ 1) := fun h => hs01 (Or.inl h)
      have hn1 : ¬ (σ.symm 1 ≤ 1) := fun h => hs01 (Or.inr h)
      have h23_le1 : σ.symm 2 ≤ 1 ∧ σ.symm 3 ≤ 1 := by
        constructor
        · by_contra h2
          have : 2 ≤ (σ.symm 2).1 ∧ 2 ≤ (σ.symm 0).1 ∧ 2 ≤ (σ.symm 1).1 := by
            simp only [Fin.le_def, not_le] at h2 hn0 hn1; omega
          have e0 := (σ.symm 0).isLt; have e1 := (σ.symm 1).isLt; have e2 := (σ.symm 2).isLt
          have n01 : (σ.symm 0).1 ≠ (σ.symm 1).1 :=
            Fin.val_ne_of_ne (σ.symm.injective.ne (by omega))
          have n02 : (σ.symm 0).1 ≠ (σ.symm 2).1 :=
            Fin.val_ne_of_ne (σ.symm.injective.ne (by omega))
          have n12 : (σ.symm 1).1 ≠ (σ.symm 2).1 :=
            Fin.val_ne_of_ne (σ.symm.injective.ne (by omega))
          omega
        · by_contra h3
          have : 2 ≤ (σ.symm 3).1 ∧ 2 ≤ (σ.symm 0).1 ∧ 2 ≤ (σ.symm 1).1 := by
            simp only [Fin.le_def, not_le] at h3 hn0 hn1; omega
          have e0 := (σ.symm 0).isLt; have e1 := (σ.symm 1).isLt; have e3 := (σ.symm 3).isLt
          have n01 : (σ.symm 0).1 ≠ (σ.symm 1).1 :=
            Fin.val_ne_of_ne (σ.symm.injective.ne (by omega))
          have n03 : (σ.symm 0).1 ≠ (σ.symm 3).1 :=
            Fin.val_ne_of_ne (σ.symm.injective.ne (by omega))
          have n13 : (σ.symm 1).1 ≠ (σ.symm 3).1 :=
            Fin.val_ne_of_ne (σ.symm.injective.ne (by omega))
          omega
      have hl1 : joinLvl (fl 1) = j.1 / 3 := by rw [hlvl_side1 i j σ 1 hn0 hn1, if_pos h23_le1.1]
      by_cases h2_0 : σ.symm 2 ≤ 0
      · have hnot_rev : σ ≠ revPerm4 := by
          rintro rfl; change (1 : ℕ) ≤ 0 at h2_0; omega
        have hl0 : joinLvl (fl 0) = j.1 / 3 := by
          rw [hlvl_side1 i j σ 0 (fun h => hn0 (le_trans h (by omega)))
            (fun h => hn1 (le_trans h (by omega))), if_pos h2_0]
        rw [if_neg (fun h => hnot_rev h.2.1), hcup, hl0, hl1,
          show j.1 / 3 + p - j.1 / 3 = p by omega, Nat.mod_self]; simp
      · have hs2 : σ.symm 2 = 1 := Fin.ext (by
          have := h23_le1.1; simp only [Fin.le_def, not_le] at this h2_0; omega)
        have hs3 : σ.symm 3 = 0 := Fin.ext (by
          have hle : (σ.symm 3).1 ≤ 1 := Fin.le_def.mp h23_le1.2
          have hne : (σ.symm 3).1 ≠ 1 := fun h =>
            (show (3 : Fin 4) ≠ 2 by simp) (σ.symm.injective (Fin.ext (by rw [h, hs2]; rfl)))
          omega)
        by_cases h0_2 : σ.symm 0 ≤ 2
        · have hnot_rev : σ ≠ revPerm4 := by
            rintro rfl; change (3 : ℕ) ≤ 2 at h0_2; omega
          have hl2 : joinLvl (fl 2) = 0 := by rw [hlvl_side0 i j σ 2 (Or.inl h0_2), if_pos h0_2]
          rw [if_neg (fun h => hnot_rev h.2.1), hcup, hl2, hl3,
            show 0 + p - 0 = p by omega, Nat.mod_self, add_zero,
            if_neg (not_le.mpr (Nat.mod_lt _ (by omega)))]; simp
        · have hs0 : σ.symm 0 = 3 := Fin.ext (by
            have := (σ.symm 0).isLt; simp only [Fin.le_def, not_le] at h0_2; omega)
          have hs1 : σ.symm 1 = 2 := Fin.ext (by
            have := (σ.symm 1).isLt
            have n0 : (σ.symm 1).1 ≠ 3 := fun h =>
              (show (1 : Fin 4) ≠ 0 by simp) (σ.symm.injective (Fin.ext (by rw [h, hs0]; rfl)))
            simp only [Fin.le_def, not_le] at hn1; omega)
          have hσ_rev : σ = revPerm4 := by
            apply (show Function.Injective (Equiv.symm : Equiv.Perm (Fin 4) → _)
              from Equiv.symm_bijective.injective)
            apply Equiv.ext; intro r; fin_cases r
            · exact hs0
            · exact hs1
            · exact hs2
            · exact hs3
          subst hσ_rev
          have hsgn1 : boolSgn (ZMod p)
              ((lensMan p hp).sgn (lensTet hp i j revPerm4)) = 1 := by
            rw [lensMan_sgn hp (i, j, revPerm4), revPerm4_sign]; simp [boolSgn]
          rw [hsgn1, one_mul, hcup, hl1, hl3]
          have hl2 : joinLvl (fl 2) = if i.1 = 2 then 1 else 0 := by
            rw [hlvl_side0 i j revPerm4 2 (Or.inr (by rw [hs1])), if_neg h0_2]
          have hl0 : joinLvl (fl 0) = ((j.1 + 1) % (3 * p)) / 3 := by
            rw [hlvl_side1 i j revPerm4 0 (by rw [hs0]; omega) (by rw [hs1]; omega), if_neg h2_0]
          rw [hl2, hl0]
          by_cases hi2 : i = 2
          · subst hi2; simp only [show (2 : Fin 3).1 = 2 from rfl, ↓reduceIte, true_and]
            by_cases hjmod : j.1 % 3 = 2
            · simp only [hjmod, true_and]
              set t := j.1 / 3
              have ht_lt : t < p := by omega
              have hjeq : j.1 = 3 * t + 2 := by have := Nat.div_add_mod j.1 3; omega
              have hl0_val : ((j.1 + 1) % (3 * p)) / 3 = (t + 1) % p := by
                by_cases htp : t + 1 < p
                · rw [hjeq, Nat.mod_eq_of_lt (by omega : 3 * t + 2 + 1 < 3 * p),
                    Nat.mod_eq_of_lt htp]; omega
                · have : t + 1 = p := by omega
                  rw [hjeq, show 3 * t + 2 + 1 = 3 * p by omega, Nat.mod_self, this, Nat.mod_self]
              have ha_pm1 : (t + p - ((j.1 + 1) % (3 * p)) / 3) % p = p - 1 := by
                rw [hl0_val]
                by_cases htp : t + 1 < p
                · rw [Nat.mod_eq_of_lt htp, Nat.mod_eq_of_lt (by omega)]; omega
                · rw [show t + 1 = p by omega, Nat.mod_self,
                    show t + p - 0 = (p - 1) + p by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
              have hb23 : (0 + p - 1) % p = p - 1 := by
                rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
              rw [ha_pm1, hb23]
              by_cases ht1 : t = 1
              · rw [if_neg (not_not.mpr ht1), ht1, show 1 + p - 1 = p by omega, Nat.mod_self,
                  if_neg (by omega)]; simp
              · rw [if_pos ht1]
                have hpos : 1 ≤ (1 + p - t) % p := by
                  by_cases ht0 : t = 0
                  · rw [ht0, show 1 + p - 0 = 1 + p by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)]
                  · rw [Nat.mod_eq_of_lt (by omega)]; omega
                rw [if_pos (by omega), Int.cast_one, mul_one]
                have hcast : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
                  have h1c : (1 : ZMod p) = ((1 : ℕ) : ZMod p) := Nat.cast_one.symm
                  rw [h1c, ← Nat.cast_add, show p - 1 + 1 = p by omega, ZMod.natCast_self]
                exact eq_neg_of_add_eq_zero_left hcast
            · simp only [hjmod, false_and, ↓reduceIte]
              have hsame : ((j.1 + 1) % (3 * p)) / 3 = j.1 / 3 := by
                rw [Nat.mod_eq_of_lt (by have := Nat.div_add_mod j.1 3; omega)]
                have := Nat.div_add_mod j.1 3; omega
              rw [hsame, show j.1 / 3 + p - j.1 / 3 = p by omega, Nat.mod_self]; simp
          · have hi2' : i.1 ≠ 2 := fun h => hi2 (Fin.ext h)
            have hltp : ¬ p ≤ (0 + p - j.1 / 3) % p + (0 + p - 0) % p := by
              rw [show 0 + p - 0 = p by omega, Nat.mod_self, add_zero]
              exact not_le.mpr (Nat.mod_lt _ (by omega))
            simp only [if_neg hi2', if_neg hltp, mul_zero]; simp [hi2]
  simp only [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  let S := Finset.univ.filter fun q : LensParam p =>
    q.1 = 2 ∧ q.2.2 = revPerm4 ∧ q.2.1.1 % 3 = 2 ∧ q.2.1.1 / 3 ≠ 1
  have hcard : S.card = p - 1 := by
    let T : Finset (Fin p) := Finset.univ.erase ⟨1, by omega⟩
    have hT : T.card = p - 1 := by simp [T]
    rw [← hT]; symm
    refine Finset.card_bij
      (fun (t : Fin p) (_ : t ∈ T) => (((2 : Fin 3),
        (⟨3 * t.1 + 2, by have := t.isLt; omega⟩ : Fin (3 * p)), revPerm4) : LensParam p))
      ?_ ?_ ?_
    · intro t ht
      have hne : t.1 ≠ 1 := fun h =>
        (Finset.mem_erase.mp ht).1 (Fin.ext (by change t.1 = 1; exact h))
      refine mem_filter.mpr ⟨mem_univ _, rfl, rfl,
        show (3 * t.1 + 2) % 3 = 2 by omega, show (3 * t.1 + 2) / 3 ≠ 1 by omega⟩
    · intro t₁ _ t₂ _ h
      have := congrArg (fun q : LensParam p => q.2.1.1) h; dsimp at this; exact Fin.ext (by omega)
    · rintro ⟨i, j, σ⟩ hq
      simp only [S, mem_filter, mem_univ, true_and] at hq
      rcases hq with ⟨rfl, rfl, hm, hd⟩
      refine ⟨⟨j.1 / 3, by have := j.isLt; omega⟩,
        Finset.mem_erase.mpr ⟨fun h => hd (congrArg Fin.val h), mem_univ _⟩, ?_⟩
      refine Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)
      dsimp; have := Nat.div_add_mod j.1 3; omega
  change (S.card : ZMod p) * (-1) = 1; rw [hcard]
  have hpm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    refine eq_neg_of_add_eq_zero_left ?_
    have h0 : ((p - 1 + 1 : ℕ) : ZMod p) = 0 := by
      rw [show p - 1 + 1 = p by omega, ZMod.natCast_self]
    rw [Nat.cast_add, Nat.cast_one] at h0; exact h0
  rw [hpm1]; ring

/-! #### Simply-connected lift calculation of `H^1(W_p; 𝔽_r)` for every prime `r` -/
private def joinSingle {p : ℕ} (hp : 2 ≤ p) (b : Bool) (x : Fin (3 * p)) : JoinV p :=
  if b then ⟨(sideEmpty (by omega), sideSingle x), Or.inr (by simp [sideSingle])⟩
  else ⟨(sideSingle x, sideEmpty (by omega)), Or.inl (by simp [sideSingle])⟩
private def joinPair {p : ℕ} (_hp : 2 ≤ p) (x y : Fin (3 * p)) : JoinV p :=
  ⟨(sideSingle x, sideSingle y), Or.inl (by simp [sideSingle])⟩
private lemma isLensSimplex_canonTriple {p : ℕ} (hp : 2 ≤ p) {s₀ s₁ s₂ : JoinV p}
    (h01 : subJoin s₀ s₁) (h12 : subJoin s₁ s₂) :
    isSimplex (lensMan p hp) {canonV s₀, canonV s₁, canonV s₂} := by
  have h02 : subJoin s₀ s₂ := fun pt h => h12 pt (h01 pt h)
  have hside_in : ∀ s : SidePat (3 * p), ∃ x : Fin (3 * p),
      ∀ y, memSide s y → y.1 = x.1 ∨ y.1 = (x.1 + 1) % (3 * p) := fun s => by
    by_cases z : s.1.1.1 = 0
    · exact ⟨⟨0, by omega⟩, fun y hy => by simp [memSide, z] at hy⟩
    · exact ⟨s.1.2, fun y hy => by simp only [memSide] at hy; omega⟩
  rcases hside_in s₂.1.1 with ⟨i0, hi0⟩; rcases hside_in s₂.1.2 with ⟨j0, hj0⟩
  let k := (p - i0.1 / 3) % p
  let s₀' := shiftV k s₀; let s₁' := shiftV k s₁; let s₂' := shiftV k s₂
  have hsh : ∀ {a b : JoinV p}, subJoin a b → subJoin (shiftV k a) (shiftV k b) := by
    intro a b hab pt hpt; rcases (memJoin_shiftV (by omega) k a pt).mp hpt with ⟨y, hy, hxy⟩
    exact (memJoin_shiftV (by omega) k b pt).mpr ⟨y, hab (pt.1, y) hy, hxy⟩
  let i : Fin 3 := ⟨i0.1 % 3, Nat.mod_lt _ (by omega)⟩
  let j : Fin (3 * p) := ⟨(j0.1 + 3 * k) % (3 * p), Nat.mod_lt _ (by omega)⟩
  have hmod_i : (i0.1 + 3 * k) % (3 * p) = i.1 := by
    dsimp [k, i]
    have hi_lt : i0.1 / 3 < p := by have := i0.isLt; omega
    have hrem := Nat.div_add_mod i0.1 3
    by_cases h0 : i0.1 / 3 = 0
    · simp only [h0, Nat.sub_zero, Nat.mod_self, Nat.mul_zero, Nat.add_zero]
      rw [Nat.mod_eq_of_lt i0.isLt]; omega
    · rw [Nat.mod_eq_of_lt (by omega : p - i0.1 / 3 < p),
        show i0.1 + 3 * (p - i0.1 / 3) = i0.1 % 3 + 3 * p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hin2 : ∀ pt, memJoin s₂' pt → ∃ r : Fin 4, pt = rawPt ⟨i.1, by omega⟩ j r := by
    rintro ⟨b, x⟩ hx
    rcases (memJoin_shiftV (by omega) k s₂ (b, x)).mp hx with ⟨y, hy, hxy⟩; cases b
    · rcases hi0 y hy with e | e
      · exact ⟨0, Prod.ext rfl (Fin.ext (by dsimp [rawPt]; rw [hxy, e, hmod_i]))⟩
      · refine ⟨1, Prod.ext rfl (Fin.ext ?_)⟩
        dsimp [rawPt]; rw [hxy, e, Nat.mod_add_mod,
          show i0.1 + 1 + 3 * k = i0.1 + 3 * k + 1 by omega, ← Nat.mod_add_mod, hmod_i]
    · rcases hj0 y hy with e | e
      · exact ⟨2, Prod.ext rfl (Fin.ext (by dsimp [rawPt, j]; rw [hxy, e]))⟩
      · refine ⟨3, Prod.ext rfl (Fin.ext ?_)⟩
        dsimp [rawPt, j]; rw [hxy, e, Nat.mod_add_mod, Nat.mod_add_mod,
          show j0.1 + 1 + 3 * k = j0.1 + 3 * k + 1 by omega]
  classical
  let F (s : JoinV p) : Finset (Fin 4) :=
    Finset.univ.filter fun r => memJoin s (rawPt ⟨i.1, by omega⟩ j r)
  let A := F s₀'; let B := F s₁'; let C := F s₂'
  have hAB : A ⊆ B := fun r hr =>
    mem_filter.mpr ⟨mem_univ r, hsh h01 _ (mem_filter.mp hr).2⟩
  have hBC : B ⊆ C := fun r hr =>
    mem_filter.mpr ⟨mem_univ r, hsh h12 _ (mem_filter.mp hr).2⟩
  let key : Fin 4 → ℕ := fun r =>
    (if r ∈ A then 0 else if r ∈ B then 10 else if r ∈ C then 20 else 30) + r.1
  have hkey_inj : Function.Injective key := fun r₁ r₂ h => by
    dsimp only [key] at h; split_ifs at h <;> exact Fin.ext (by omega)
  let img := Finset.univ.image key
  have hcard : img.card = 4 := by rw [Finset.card_image_of_injective _ hkey_inj]; simp
  let ord := img.orderIsoOfFin hcard
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective
    (fun d => Classical.choose (mem_image.mp (ord d).2))
    (Finite.injective_iff_bijective.mp fun d₁ d₂ he => by
      have a1 : key _ = (ord d₁).1 := (Classical.choose_spec (mem_image.mp (ord d₁).2)).2
      have a2 : key _ = (ord d₂).1 := (Classical.choose_spec (mem_image.mp (ord d₂).2)).2
      exact ord.injective (Subtype.ext (a1.symm.trans ((congrArg key he).trans a2))))
  have hkey_mono : StrictMono (key ∘ σ) := fun d₁ d₂ hd => by
    have e1 : key (σ d₁) = (ord d₁).1 := (Classical.choose_spec (mem_image.mp (ord d₁).2)).2
    have e2 : key (σ d₂) = (ord d₂).1 := (Classical.choose_spec (mem_image.mp (ord d₂).2)).2
    change key (σ d₁) < key (σ d₂); rw [e1, e2]; exact ord.strictMono hd
  have hinit : ∀ (S : Finset (Fin 4)), (∀ a ∈ S, ∀ b ∉ S, key a < key b) →
      ∀ s : JoinV p, S = F s → subJoin s s₂' →
      ∃ d : Fin 4, flagLift hp i j σ d = s := by
    intro S hsep s hSF hss
    have hlt_all : ∀ a ∈ S, ∀ b ∉ S, σ.symm a < σ.symm b := by
      intro a ha b hb; by_contra hge
      rcases eq_or_lt_of_le (le_of_not_gt hge) with he | hlt
      · exact hb (σ.symm.injective he ▸ ha)
      · have := hkey_mono hlt; simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
        exact not_lt_of_ge this.le (hsep a ha b hb)
    have hSeq : S.image σ.symm = Finset.univ.filter (fun d : Fin 4 => d.1 < S.card) := by
      refine Finset.eq_of_subset_of_card_le (fun d hd => ?_) ?_
      · rcases mem_image.mp hd with ⟨a, ha, rfl⟩
        simp only [mem_filter, mem_univ, true_and]; by_contra hge
        have hsub_le : (Finset.univ.filter fun c : Fin 4 => c ≤ σ.symm a) ⊆ S.image σ.symm := by
          intro c hc; refine mem_image.mpr ⟨σ c, ?_, by simp⟩
          by_contra hns
          exact not_lt_of_ge (mem_filter.mp hc).2 (by simpa using hlt_all a ha (σ c) hns)
        have hc1 := Finset.card_le_card hsub_le
        rw [Finset.card_image_of_injective _ σ.symm.injective] at hc1
        have hc2 : (Finset.univ.filter fun c : Fin 4 => c ≤ σ.symm a).card = (σ.symm a).1 + 1 :=
              by rcases fin4_eq (σ.symm a) with he | he | he | he <;> rw [he] <;> rfl
        omega
      · rw [Finset.card_image_of_injective _ σ.symm.injective]
        have hle4 : S.card ≤ 4 := (Finset.card_le_card (Finset.subset_univ S)).trans (by simp)
        have : ∀ n ≤ 4, (Finset.univ.filter fun d : Fin 4 => d.1 < n).card = n := by
          intro n hn; rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4)
            with rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [this S.card hle4]
    have hSne : S.Nonempty := by
      rcases memJoin_nonempty s with ⟨pt, hpt⟩; rcases hin2 pt (hss pt hpt) with ⟨r, rfl⟩
      exact ⟨r, hSF ▸ mem_filter.mpr ⟨mem_univ r, hpt⟩⟩
    have hSc : 1 ≤ S.card ∧ S.card ≤ 4 :=
      ⟨Finset.card_pos.mpr hSne, (Finset.card_le_card (Finset.subset_univ S)).trans (by simp)⟩
    refine ⟨⟨S.card - 1, by omega⟩, memJoin_ext (by omega) fun pt => ?_⟩
    simp only [flagLift, memJoin_joinOfMask, flagMask, ite_bool_true]; constructor
    · rintro ⟨r, hr, rfl⟩
      have hlt : (σ.symm r).1 < S.card := by simp only [Fin.le_def] at hr; omega
      have hm : σ.symm r ∈ Finset.univ.filter (fun d : Fin 4 => d.1 < S.card) :=
        mem_filter.mpr ⟨mem_univ _, hlt⟩
      rw [← hSeq] at hm; rcases mem_image.mp hm with ⟨a, ha, he⟩
      rw [← σ.symm.injective he]; rw [hSF] at ha; exact (mem_filter.mp ha).2
    · intro hpt; rcases hin2 pt (hss pt hpt) with ⟨r, rfl⟩
      have hr : r ∈ S := hSF ▸ mem_filter.mpr ⟨mem_univ r, hpt⟩
      have hlt := (mem_filter.mp (hSeq ▸ mem_image_of_mem σ.symm hr)).2
      exact ⟨r, show (σ.symm r).1 ≤ S.card - 1 by omega, rfl⟩
  obtain ⟨d0, hd0⟩ := hinit A (fun a ha b hb => by
    dsimp [key]; rw [if_pos ha, if_neg hb]; split_ifs <;> omega) s₀' rfl (hsh h02)
  obtain ⟨d1, hd1⟩ := hinit B (fun a ha b hb => by
    have hna : b ∉ A := fun h => hb (hAB h)
    dsimp [key]; rw [if_neg hna, if_neg hb]; split_ifs <;> omega) s₁' rfl (hsh h12)
  obtain ⟨d2, hd2⟩ := hinit C (fun a ha b hb => by
    have hna : b ∉ A := fun h => hb (hBC (hAB h))
    have hnb : b ∉ B := fun h => hb (hBC h)
    dsimp [key]; rw [if_neg hna, if_neg hnb, if_neg hb]; split_ifs <;> omega) s₂' rfl (fun _ h => h)
  refine ⟨lensTet hp i j σ,
    mem_image.mpr ⟨(i, j, σ), mem_univ _, rfl⟩, fun x hx => ?_⟩
  simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl
  · rw [← canonV_shiftV k s₀]; change canonV s₀' ∈ _; rw [← hd0]
    exact mem_image_of_mem (lensTet hp i j σ) (mem_univ d0)
  · rw [← canonV_shiftV k s₁]; change canonV s₁' ∈ _; rw [← hd1]
    exact mem_image_of_mem (lensTet hp i j σ) (mem_univ d1)
  · rw [← canonV_shiftV k s₂]; change canonV s₂' ∈ _; rw [← hd2]
    exact mem_image_of_mem (lensTet hp i j σ) (mem_univ d2)
private lemma isLensSimplex_canonPair {p : ℕ} (hp : 2 ≤ p) {s₀ s₁ : JoinV p}
    (hsub : subJoin s₀ s₁) :
    isSimplex (lensMan p hp) {canonV s₀, canonV s₁} :=
  isSimplex_mono (isLensSimplex_canonTriple hp (fun _ h => h) hsub) (by simp)
private lemma wp_cocycle_lift {p : ℕ} (hp : 2 ≤ p) {R : Type} [CommRing R]
    {z : Cochain (LensV p) 1 R} (hz : IsCocycleOn (isWpSimplex hp) z) :
    ∃ (F : JoinV p → R) (c : R), (p : R) * c = 0 ∧ (∀ v : JoinV p, F (shiftV 1 v) = F v + c) ∧
      (∀ s₀ s₁ : JoinV p, subJoin s₀ s₁ ∨ subJoin s₁ s₀ →
        z ![canonV s₀, canonV s₁] = F s₁ - F s₀) := by
  have hzL : IsCocycle (lensMan p hp) z := fun w hw =>
    hz w (isWpSimplex_of_card_le_three hp hw (Finset.card_image_le.trans (by simp)))
  let zJ (a b : JoinV p) : R := z ![canonV a, canonV b]
  have hcoc : ∀ {a b d : JoinV p}, subJoin a b → subJoin b d →
      zJ b d - zJ a d + zJ a b = 0 := fun {a b d} hab hbd => by
    have h := hzL ![canonV a, canonV b, canonV d] (isSimplex_mono
      (isLensSimplex_canonTriple hp hab hbd) fun x hx => by
        rcases mem_image.mp hx with ⟨r, _, rfl⟩; fin_cases r <;> simp)
    rw [cobound1_apply] at h; simpa [zJ] using h
  have hself : ∀ a : JoinV p, zJ a a = 0 := fun a => by
    have := hcoc (show subJoin a a from fun _ h => h) (fun _ h => h)
    linear_combination this
  have hanti : ∀ {a b : JoinV p}, subJoin a b → zJ b a = -zJ a b := fun {a b} hab => by
    have h := hzL ![canonV a, canonV b, canonV a] (isSimplex_mono
      (isLensSimplex_canonPair hp hab) fun x hx => by
        rcases mem_image.mp hx with ⟨r, _, rfl⟩; fin_cases r <;> simp)
    rw [cobound1_apply] at h
    have ha := hself a
    have h' : zJ b a - zJ a a + zJ a b = 0 := by simpa [zJ] using h
    linear_combination h' + ha
  let zero3 : Fin (3 * p) := ⟨0, by omega⟩
  let u0 : JoinV p := joinSingle hp false zero3
  let v0 : JoinV p := joinSingle hp true zero3
  let edgeJ (x y : Fin (3 * p)) : R :=
    zJ (joinSingle hp false x) (joinPair hp x y) - zJ (joinSingle hp true y) (joinPair hp x y)
  have hsub_l : ∀ x y, subJoin (joinSingle hp false x) (joinPair hp x y) := fun _ _ ⟨b, _⟩ h => by
      cases b; · exact h
      · simp [memJoin, joinSingle, sideEmpty, memSide] at h
  have hsub_r : ∀ x y, subJoin (joinSingle hp true y) (joinPair hp x y) := fun _ _ ⟨b, _⟩ h => by
      cases b; · simp [memJoin, joinSingle, sideEmpty, memSide] at h
      · exact h
  let Fv (y : Fin (3 * p)) : R := edgeJ zero3 y
  let Fu (x : Fin (3 * p)) : R := Fv zero3 - edgeJ x zero3
  have hedge_add : ∀ (x : Fin (3 * p)) (s : SidePat (3 * p)) (y : Fin (3 * p)), memSide s y →
      let w : JoinV p := ⟨(sideSingle x, s), Or.inl (by simp [sideSingle])⟩
      zJ (joinSingle hp false x) w - zJ (joinSingle hp true y) w = edgeJ x y := by
    intro x s y hy w
    have hpw : subJoin (joinPair hp x y) w := by
      rintro ⟨b, q⟩ h; cases b
      · exact h
      · simp only [memJoin, ↓reduceIte, joinPair, sideSingle, memSide] at h
        rcases h with ⟨_, hq⟩ | ⟨h2, _⟩
        · exact (show q = y from Fin.ext hq) ▸ hy
        · omega
    have h1 := hcoc (hsub_l x y) hpw
    have h2 := hcoc (hsub_r x y) hpw; dsimp only [edgeJ]; linear_combination h2 - h1
  have hedge_add_l : ∀ (s : SidePat (3 * p)) (x y : Fin (3 * p)), memSide s x →
      let w : JoinV p := ⟨(s, sideSingle y), Or.inr (by simp [sideSingle])⟩
      zJ (joinSingle hp false x) w - zJ (joinSingle hp true y) w = edgeJ x y := by
    intro s x y hx w
    have hpw : subJoin (joinPair hp x y) w := by
      rintro ⟨b, q⟩ h; cases b
      · simp only [memJoin, Bool.false_eq_true, ↓reduceIte, joinPair, sideSingle, memSide] at h
        rcases h with ⟨_, hq⟩ | ⟨h2, _⟩
        · exact (show q = x from Fin.ext hq) ▸ hx
        · omega
      · exact h
    have h1 := hcoc (hsub_l x y) hpw
    have h2 := hcoc (hsub_r x y) hpw; dsimp only [edgeJ]; linear_combination h2 - h1
  have hrect : ∀ x y : Fin (3 * p), Fv y - Fu x = edgeJ x y := by
    intro x y
    have hstep_y : ∀ a b : Fin (3 * p),
        let b1 : Fin (3 * p) := ⟨(b.1 + 1) % (3 * p), Nat.mod_lt _ (by omega)⟩
        edgeJ a b1 - edgeJ a b = zJ (joinSingle hp true b) ⟨(sideEmpty (by omega), sideEdge b),
              Or.inr (by simp [sideEdge])⟩
          - zJ (joinSingle hp true b1) ⟨(sideEmpty (by omega), sideEdge b),
              Or.inr (by simp [sideEdge])⟩ := by
      intro a b b1
      let e : JoinV p := ⟨(sideEmpty (by omega), sideEdge b), Or.inr (by simp [sideEdge])⟩
      let w : JoinV p := ⟨(sideSingle a, sideEdge b), Or.inl (by simp [sideSingle])⟩
      have hb : memSide (sideEdge b) b := Or.inr ⟨rfl, Or.inl rfl⟩
      have hb1 : memSide (sideEdge b) b1 := Or.inr ⟨rfl, Or.inr rfl⟩
      have hew : subJoin e w := by
        rintro ⟨c, q⟩ h; cases c
        · simp [memJoin, e, sideEmpty, memSide] at h
        · exact h
      have hbe : subJoin (joinSingle hp true b) e := by
        rintro ⟨c, q⟩ h; cases c
        · simp [memJoin, joinSingle, sideEmpty, memSide] at h
        · simp only [memJoin, ↓reduceIte, joinSingle, sideSingle, memSide] at h
          have hq : q.1 = b.1 := by omega
          exact (Fin.ext hq : q = b) ▸ hb
      have hb1e : subJoin (joinSingle hp true b1) e := by
        rintro ⟨c, q⟩ h; cases c
        · simp [memJoin, joinSingle, sideEmpty, memSide] at h
        · simp only [memJoin, ↓reduceIte, joinSingle, sideSingle, memSide] at h
          have hq : q.1 = b1.1 := by omega
          exact (Fin.ext hq : q = b1) ▸ hb1
      have c1 := hedge_add a (sideEdge b) b hb
      have c2 := hedge_add a (sideEdge b) b1 hb1
      have c3 := hcoc hbe hew
      have c4 := hcoc hb1e hew; dsimp only at c1 c2; linear_combination c1 - c2 + c4 - c3
    have hind : ∀ (n : ℕ) (hn : n < 3 * p),
        edgeJ x ⟨n, hn⟩ - edgeJ x zero3 = edgeJ zero3 ⟨n, hn⟩ - edgeJ zero3 zero3 := by
      intro n; induction n with
      | zero => intro _; change edgeJ x zero3 - edgeJ x zero3 = _; ring
      | succ n ih =>
        intro hn
        have hs1 := hstep_y x ⟨n, by omega⟩
        have hs2 := hstep_y zero3 ⟨n, by omega⟩
        have hmod : (⟨(n + 1) % (3 * p), Nat.mod_lt _ (by omega)⟩ : Fin (3 * p)) = ⟨n + 1, hn⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hn)
        dsimp only at hs1 hs2; rw [hmod] at hs1 hs2; linear_combination ih (by omega) + hs1 - hs2
    have := hind y.1 y.isLt; dsimp only [Fv, Fu, edgeJ] at this ⊢; linear_combination -this
  let Fpt (pt : Bool × Fin (3 * p)) : R := if pt.1 then Fv pt.2 else Fu pt.2
  have hsub_pt : ∀ (s : JoinV p) (pt : Bool × Fin (3 * p)),
      memJoin s pt → subJoin (joinSingle hp pt.1 pt.2) s := by
    rintro s ⟨b, x⟩ hx ⟨c, q⟩ hq
    cases b <;> cases c <;>
      simp only [memJoin, joinSingle, sideEmpty, sideSingle, memSide,
        Bool.false_eq_true, ↓reduceIte] at hx hq ⊢
    · exact (Fin.ext (by omega : q.1 = x.1) : q = x) ▸ hx
    · omega
    · omega
    · exact (Fin.ext (by omega : q.1 = x.1) : q = x) ▸ hx
  have hFpt_indep : ∀ (s : JoinV p) (pt₁ pt₂ : Bool × Fin (3 * p)), memJoin s pt₁ → memJoin s pt₂ →
      Fpt pt₁ + zJ (joinSingle hp pt₁.1 pt₁.2) s = Fpt pt₂ + zJ (joinSingle hp pt₂.1 pt₂.2) s := by
    have hcross : ∀ (s : JoinV p) (x y : Fin (3 * p)), memJoin s (false, x) → memJoin s (true, y) →
        Fu x + zJ (joinSingle hp false x) s = Fv y + zJ (joinSingle hp true y) s := by
      intro s x y hx hy
      have hps : subJoin (joinPair hp x y) s := by
        rintro ⟨b, q⟩ h; cases b
        · exact hsub_pt s (false, x) hx (false, q) h
        · exact hsub_pt s (true, y) hy (true, q) h
      have c1 := hcoc (hsub_l x y) hps
      have c2 := hcoc (hsub_r x y) hps
      have cr := hrect x y; dsimp only [edgeJ] at cr; linear_combination -cr - c1 + c2
    rintro s ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ h₁ h₂
    cases b₁ <;> cases b₂
    · by_cases he : s.1.2.1.1.1 = 0
      · let w : JoinV p := ⟨(s.1.1, sideSingle zero3), Or.inr (by simp [sideSingle])⟩
        have hsw : subJoin s w := by
          rintro ⟨c, q⟩ h; cases c
          · exact h
          · simp [memJoin, he, memSide] at h
        have c1 := hcross w x₁ zero3 h₁ (Or.inl ⟨rfl, rfl⟩)
        have c2 := hcross w x₂ zero3 h₂ (Or.inl ⟨rfl, rfl⟩)
        have d1 := hcoc (hsub_pt s (false, x₁) h₁) hsw
        have d2 := hcoc (hsub_pt s (false, x₂) h₂) hsw
        change Fu x₁ + zJ (joinSingle hp false x₁) s = Fu x₂ + zJ (joinSingle hp false x₂) s
        linear_combination c1 - c2 + d1 - d2
      · have hy : memJoin s (true, s.1.2.1.2) := by
          have := s.1.2.1.1.isLt
          rcases (by omega : s.1.2.1.1.1 = 1 ∨ s.1.2.1.1.1 = 2) with h | h <;>
            simp [memJoin, memSide, h]
        exact (hcross s x₁ _ h₁ hy).trans (hcross s x₂ _ h₂ hy).symm
    · exact hcross s x₁ x₂ h₁ h₂
    · exact (hcross s x₂ x₁ h₂ h₁).symm
    · by_cases he : s.1.1.1.1.1 = 0
      · let w : JoinV p := ⟨(sideSingle zero3, s.1.2), Or.inl (by simp [sideSingle])⟩
        have hsw : subJoin s w := by
          rintro ⟨c, q⟩ h; cases c
          · simp [memJoin, he, memSide] at h
          · exact h
        have c1 := hcross w zero3 x₁ (Or.inl ⟨rfl, rfl⟩) h₁
        have c2 := hcross w zero3 x₂ (Or.inl ⟨rfl, rfl⟩) h₂
        have d1 := hcoc (hsub_pt s (true, x₁) h₁) hsw
        have d2 := hcoc (hsub_pt s (true, x₂) h₂) hsw
        change Fv x₁ + zJ (joinSingle hp true x₁) s = Fv x₂ + zJ (joinSingle hp true x₂) s
        linear_combination -c1 + c2 + d1 - d2
      · have hx : memJoin s (false, s.1.1.1.2) := by
          have := s.1.1.1.1.isLt
          rcases (by omega : s.1.1.1.1.1 = 1 ∨ s.1.1.1.1.1 = 2) with h | h <;>
            simp [memJoin, memSide, h]
        exact (hcross s _ x₁ hx h₁).symm.trans (hcross s _ x₂ hx h₂)
  let F (s : JoinV p) : R := let pt := Classical.choose (memJoin_nonempty s)
    Fpt pt + zJ (joinSingle hp pt.1 pt.2) s
  have hF_eq : ∀ (s : JoinV p) (pt : Bool × Fin (3 * p)), memJoin s pt →
      F s = Fpt pt + zJ (joinSingle hp pt.1 pt.2) s := fun s pt hpt =>
    hFpt_indep s _ pt (Classical.choose_spec (memJoin_nonempty s)) hpt
  have hcob_sub : ∀ {s₀ s₁ : JoinV p}, subJoin s₀ s₁ → zJ s₀ s₁ = F s₁ - F s₀ := by
    intro s₀ s₁ h01; rcases memJoin_nonempty s₀ with ⟨pt, hpt⟩
    have hps0 : subJoin (joinSingle hp pt.1 pt.2) s₀ := hsub_pt s₀ pt hpt
    have e0 := hF_eq s₀ pt hpt
    have e1 := hF_eq s₁ pt (h01 pt hpt)
    have cc := hcoc hps0 h01; linear_combination cc - e1 + e0
  have hcob : ∀ s₀ s₁ : JoinV p, subJoin s₀ s₁ ∨ subJoin s₁ s₀ → zJ s₀ s₁ = F s₁ - F s₀ := by
    intro s₀ s₁ h; rcases h with h | h
    · exact hcob_sub h
    · rw [hanti h, hcob_sub h]; ring
  let c : R := F (shiftV 1 u0) - F u0
  have hshift1 : ∀ s : JoinV p, F (shiftV 1 s) - F s = c := by
    have hstep_sub : ∀ {a b : JoinV p}, subJoin a b →
        F (shiftV 1 b) - F b = F (shiftV 1 a) - F a := by
      intro a b hab
      have hab1 : subJoin (shiftV 1 a) (shiftV 1 b) := by
        intro pt hpt; rcases (memJoin_shiftV (by omega) 1 a pt).mp hpt with ⟨y, hy, hxy⟩
        exact (memJoin_shiftV (by omega) 1 b pt).mpr ⟨y, hab (pt.1, y) hy, hxy⟩
      have e1 := hcob_sub hab
      have e2 := hcob_sub hab1
      have heq : zJ (shiftV 1 a) (shiftV 1 b) = zJ a b := by simp only [zJ, canonV_shiftV]
      linear_combination -e2 + e1 + heq
    have hv_eq : ∀ y : Fin (3 * p),
        F (shiftV 1 (joinSingle hp true y)) - F (joinSingle hp true y) = c := by
      intro y
      have e1 := hstep_sub (hsub_l zero3 y)
      have e2 := hstep_sub (hsub_r zero3 y); exact e2.symm.trans e1
    have hu_eq : ∀ x : Fin (3 * p),
        F (shiftV 1 (joinSingle hp false x)) - F (joinSingle hp false x) = c := by
      intro x
      have e1 := hstep_sub (hsub_l x zero3)
      have e2 := hstep_sub (hsub_r x zero3); exact e1.symm.trans (e2.trans (hv_eq zero3))
    intro s; rcases memJoin_nonempty s with ⟨⟨b, x⟩, hx⟩
    have hps : subJoin (joinSingle hp b x) s := hsub_pt s (b, x) hx
    cases b <;> [exact (hstep_sub hps).trans (hu_eq x); exact (hstep_sub hps).trans (hv_eq x)]
  have hshiftk : ∀ k : ℕ, F (shiftV k u0) = F u0 + (k : R) * c := by
    intro k; induction k with
    | zero => rw [shiftV_zero]; simp
    | succ k ih =>
      have := hshift1 (shiftV k u0); rw [shiftV_add] at this
      push_cast; linear_combination ih + this
  have hpc : (p : R) * c = 0 := by
    have := hshiftk p; rw [shiftV_p] at this; linear_combination -this
  exact ⟨F, c, hpc, fun v => by linear_combination hshift1 v, hcob⟩
private lemma wp_h1_ne {p r : ℕ} (hp : p.Prime) (hp3 : 2 ≤ p) (hr : r.Prime) (hne : p ≠ r)
    {z : Cochain (LensV p) 1 (ZMod r)} (hz : IsCocycleOn (isWpSimplex hp3) z) :
    IsCobound1On (isWpSimplex hp3) z := by
  rcases wp_cocycle_lift hp3 hz with ⟨F, c, hpc, hsh, hcob⟩
  have hgcd : Nat.gcd p r = 1 := hp.coprime_iff_not_dvd.mpr fun hd =>
      hne ((hr.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)
  have hc0 : c = 0 := by
    have hbez := congrArg (Int.cast : ℤ → ZMod r) (Nat.gcd_eq_gcd_ab p r); rw [hgcd] at hbez
    push_cast at hbez; rw [ZMod.natCast_self, zero_mul, add_zero] at hbez
    calc c = 1 * c := (one_mul c).symm
      _ = ((p : ZMod r) * (Nat.gcdA p r : ZMod r)) * c := by rw [← hbez]
      _ = (Nat.gcdA p r : ZMod r) * ((p : ZMod r) * c) := by ring
      _ = 0 := by rw [hpc, mul_zero]
  have hshk : ∀ (k : ℕ) (v : JoinV p), F (shiftV k v) = F v := by
    intro k; induction k with
    | zero => intro v; rw [shiftV_zero]
    | succ k ih => intro v; rw [← shiftV_add, hsh, hc0, add_zero, ih]
  refine ⟨fun u => F u.val, fun w ⟨t, ht, hwt⟩ => ?_⟩
  rcases tuple_flagLift hp3 ⟨t, (Finset.mem_erase.mp ht).2, hwt⟩ with ⟨⟨i, j, σ⟩, idx, hidx⟩
  have hsub := (le_total (idx 0) (idx 1)).imp (flagLift_sub hp3 i j σ) (flagLift_sub hp3 i j σ)
  have ew : w = ![canonV (flagLift hp3 i j σ (idx 0)), canonV (flagLift hp3 i j σ (idx 1))] := by
    funext a; fin_cases a <;> simp [hidx]
  conv_lhs => rw [ew]
  rw [hcob _ _ hsub, hidx 0, hidx 1]; dsimp only [canonV]; rw [hshk, hshk]
private lemma wp_h1_eq {p : ℕ} (hp3 : 2 ≤ p)
    {z : Cochain (LensV p) 1 (ZMod p)} (hz : IsCocycleOn (isWpSimplex hp3) z) :
    ∃ c : ZMod p, IsCobound1On (isWpSimplex hp3) (z - fun w => c * alphaP p w) := by
  rcases wp_cocycle_lift hp3 hz with ⟨F, c, _, hsh, hcob⟩
  have hshk : ∀ (k : ℕ) (v : JoinV p), F (shiftV k v) = F v + (k : ZMod p) * c := by
    intro k; induction k with
    | zero => intro v; rw [shiftV_zero]; simp
    | succ k ih => intro v; rw [← shiftV_add, hsh, ih]; push_cast; ring
  refine ⟨c, fun u => F u.val, fun w ⟨t, ht, hwt⟩ => ?_⟩
  rcases tuple_flagLift hp3 ⟨t, (Finset.mem_erase.mp ht).2, hwt⟩ with ⟨⟨i, j, σ⟩, idx, hidx⟩
  let s₀ := flagLift hp3 i j σ (idx 0)
  let s₁ := flagLift hp3 i j σ (idx 1)
  have hsub : subJoin s₀ s₁ ∨ subJoin s₁ s₀ :=
    (le_total (idx 0) (idx 1)).imp (flagLift_sub hp3 i j σ) (flagLift_sub hp3 i j σ)
  have ew : w = ![canonV s₀, canonV s₁] := by funext a; fin_cases a <;> simp [hidx, s₀, s₁]
  simp only [Pi.sub_apply]
  conv_lhs => rw [ew]
  simp only [alphaP, Matrix.cons_val_zero, Matrix.cons_val_one, alphaNat_canonV hp3 hsub]
  rw [hcob s₀ s₁ hsub, hidx 0, hidx 1]
  change (F s₁ - F s₀) - c * (((joinLvl s₁ + p - joinLvl s₀) % p : ℕ) : ZMod p) =
    F (canonV s₁).val - F (canonV s₀).val
  have e0 : F s₀ = F (canonV s₀).val + (joinLvl s₀ : ZMod p) * c := by
    conv_lhs => rw [← shiftV_canonV s₀]; exact hshk _ _
  have e1 : F s₁ = F (canonV s₁).val + (joinLvl s₁ : ZMod p) * c := by
    conv_lhs => rw [← shiftV_canonV s₁]; exact hshk _ _
  have hmod : (((joinLvl s₁ + p - joinLvl s₀) % p : ℕ) : ZMod p) =
      (joinLvl s₁ : ZMod p) - (joinLvl s₀ : ZMod p) := by
    have l0 := joinLvl_lt s₀
    have hd := Nat.div_add_mod (joinLvl s₁ + p - joinLvl s₀) p
    have hcast : ((joinLvl s₁ + p - joinLvl s₀ : ℕ) : ZMod p) =
        (((joinLvl s₁ + p - joinLvl s₀) % p : ℕ) : ZMod p) := by
      conv_lhs => rw [← hd]
      simp
    rw [← hcast, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [e0, e1, hmod]; ring
-- (removed) attribute [local irreducible] joinKey sortTuple sortPerm
/-! ### Section 4: All-simplex lens surgery and barycentric subdivision -/
private structure SurgV {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V)
    (pMap : (Fin 4 → V) → ℕ) (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) where
  val : V ⊕ Σ t : {t // t ∈ M.tets},
    { u : LensV (pMap t.1) // u ∉ Finset.univ.image (sig0 (hp t.1 t.2)) }
private noncomputable instance surgVFintype {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V)
    (pMap : (Fin 4 → V) → ℕ) (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) :
    Fintype (SurgV M pMap hp) :=
  have h : Nonempty (Fintype (SurgV M pMap hp)) := ⟨Fintype.ofEquiv _
    { toFun := fun x => ⟨x⟩, invFun := fun x => x.val,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }⟩; h.some
private noncomputable instance surgVLinearOrder {V : Type} [LinearOrder V] [Fintype V]
    (M : PMan3 V) (pMap : (Fin 4 → V) → ℕ) (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) :
    LinearOrder (SurgV M pMap hp) :=
  have h : Nonempty (LinearOrder (SurgV M pMap hp)) := let e := Fintype.equivFin _;
    ⟨LinearOrder.lift' (fun x => (e x).1) (fun _ _ q => e.injective (Fin.ext q))⟩; h.some
private noncomputable def surgEmb {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (t : {t // t ∈ M.tets}) (u : LensV (pMap t.1)) : SurgV M pMap hp :=
  if h : u ∈ Finset.univ.image (sig0 (hp t.1 t.2)) then
    ⟨Sum.inl (t.1 (Classical.choose (mem_image.mp h)))⟩
  else
    ⟨Sum.inr ⟨t, ⟨u, h⟩⟩⟩
private lemma surgEmb_sig0 {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) (t : {t // t ∈ M.tets}) (d : Fin 4) :
    surgEmb hp t (sig0 (hp t.1 t.2) d) = ⟨Sum.inl (t.1 d)⟩ := by
  have hm : sig0 (hp t.1 t.2) d ∈ Finset.univ.image (sig0 (hp t.1 t.2)) :=
    mem_image_of_mem _ (mem_univ d)
  simp only [surgEmb, dif_pos hm]
  have h2 := hp t.1 t.2
  have hd : Classical.choose (mem_image.mp hm) = d :=
    (lensTet_strictMono h2 0 ⟨0, by omega⟩ 1).injective
      (Classical.choose_spec (mem_image.mp hm)).2
  rw [hd]
private lemma surgEmb_inj {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) (t : {t // t ∈ M.tets}) :
    Function.Injective (surgEmb hp t) := by
  intro u₁ u₂ h
  by_cases h1 : u₁ ∈ Finset.univ.image (sig0 (hp t.1 t.2))
  · rcases mem_image.mp h1 with ⟨d₁, _, rfl⟩; rw [surgEmb_sig0] at h
    by_cases h2 : u₂ ∈ Finset.univ.image (sig0 (hp t.1 t.2))
    · rcases mem_image.mp h2 with ⟨d₂, _, rfl⟩; rw [surgEmb_sig0] at h
      have := (M.mono t.1 t.2).injective (Sum.inl.inj (congrArg SurgV.val h)); rw [this]
    · simp [surgEmb, h2] at h
  · by_cases h2 : u₂ ∈ Finset.univ.image (sig0 (hp t.1 t.2))
    · rcases mem_image.mp h2 with ⟨d₂, _, rfl⟩
      rw [surgEmb_sig0] at h; simp [surgEmb, h1] at h
    · simp only [surgEmb, dif_neg h1, dif_neg h2] at h
      have := Sum.inr.inj (congrArg SurgV.val h)
      exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj this).2)
private abbrev SurgParam {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V)
    (pMap : (Fin 4 → V) → ℕ) (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) :=
  Σ t : {t // t ∈ M.tets}, { q : Fin 4 → LensV (pMap t.1) // q ∈ wpTets (hp t.1 t.2) }
private noncomputable def surgTet {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (x : SurgParam M pMap hp) : Fin 4 → SurgV M pMap hp :=
  sortTuple (surgEmb hp x.1 ∘ x.2.1)
private lemma surgRaw_inj {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (x : SurgParam M pMap hp) : Function.Injective (surgEmb hp x.1 ∘ x.2.1) :=
  (surgEmb_inj hp x.1).comp
    ((lensMan (pMap x.1.1) (hp x.1.1 x.1.2)).mono x.2.1 (Finset.mem_erase.mp x.2.2).2).injective
private lemma surgTet_has_inr {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) (x : SurgParam M pMap hp) :
    ∃ r : Fin 4, x.2.1 r ∉ Finset.univ.image (sig0 (hp x.1.1 x.1.2)) := by
  by_contra hall
  have hsub : Finset.univ.image x.2.1 ⊆ Finset.univ.image (sig0 (hp x.1.1 x.1.2)) := by
    intro u hu; rcases mem_image.mp hu with ⟨r, _, rfl⟩
    exact Classical.byContradiction fun hn => hall ⟨r, hn⟩
  have hle := wp_full_boundary (hp x.1.1 x.1.2) ⟨x.2.1, x.2.2, Finset.Subset.rfl⟩ hsub
  have hm := (lensMan (pMap x.1.1) (hp x.1.1 x.1.2)).mono x.2.1 (Finset.mem_erase.mp x.2.2).2
  rw [Finset.card_image_of_injective _ hm.injective] at hle; simp at hle
private lemma surgTet_inj {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) :
    Function.Injective (surgTet hp) := by
  intro x₁ x₂ h
  have himg : Finset.univ.image (surgEmb hp x₁.1 ∘ x₁.2.1) =
      Finset.univ.image (surgEmb hp x₂.1 ∘ x₂.2.1) := by
    rw [← sortTuple_image (surgRaw_inj hp x₁), ← sortTuple_image (surgRaw_inj hp x₂)]
    exact congrArg (Finset.univ.image ·) h
  rcases surgTet_has_inr hp x₁ with ⟨r, hr⟩
  have hmem : surgEmb hp x₁.1 (x₁.2.1 r) ∈ Finset.univ.image (surgEmb hp x₂.1 ∘ x₂.2.1) :=
    himg ▸ mem_image_of_mem (surgEmb hp x₁.1 ∘ x₁.2.1) (mem_univ r)
  rcases mem_image.mp hmem with ⟨r₂, _, hr₂⟩
  have ht : x₁.1 = x₂.1 := by
    simp only [Function.comp_apply, surgEmb, dif_neg hr] at hr₂
    split_ifs at hr₂ with h2
    · cases congrArg SurgV.val hr₂
    · exact (Sigma.mk.inj (Sum.inr.inj (congrArg SurgV.val hr₂))).1.symm
  rcases x₁ with ⟨t₁, q₁, hq₁⟩; rcases x₂ with ⟨t₂, q₂, hq₂⟩; dsimp only at ht; subst ht
  have hqimg : Finset.univ.image q₁ = Finset.univ.image q₂ := by
    ext u; constructor <;> intro hu
    · have : surgEmb hp t₁ u ∈ Finset.univ.image (surgEmb hp t₁ ∘ q₂) := by
        rw [← himg]; rcases mem_image.mp hu with ⟨a, _, rfl⟩
        exact mem_image_of_mem (surgEmb hp t₁ ∘ q₁) (mem_univ a)
      rcases mem_image.mp this with ⟨a, _, ha⟩
      exact mem_image.mpr ⟨a, mem_univ a, surgEmb_inj hp t₁ ha⟩
    · have : surgEmb hp t₁ u ∈ Finset.univ.image (surgEmb hp t₁ ∘ q₁) := by
        rw [himg]; rcases mem_image.mp hu with ⟨a, _, rfl⟩
        exact mem_image_of_mem (surgEmb hp t₁ ∘ q₂) (mem_univ a)
      rcases mem_image.mp this with ⟨a, _, ha⟩
      exact mem_image.mpr ⟨a, mem_univ a, surgEmb_inj hp t₁ ha⟩
  have hq : q₁ = q₂ := strictMono_eq_of_image_eq
    ((lensMan _ (hp t₁.1 t₁.2)).mono q₁ (Finset.mem_erase.mp hq₁).2)
    ((lensMan _ (hp t₁.1 t₁.2)).mono q₂ (Finset.mem_erase.mp hq₂).2) hqimg
  subst hq; rfl
private lemma sortTuple_face3 {W : Type} [LinearOrder W] {w : Fin 4 → W}
    (hw : Function.Injective w) (d : Fin 4) :
    let i := (sortPerm hw).symm d
    face3 (sortTuple w) i = sortTuple (w ∘ d.succAbove) ∧
      (((permSignR ℤ (sortPerm hw) == 1) == (i.1 % 2 == 0)) =
        ((permSignR ℤ (sortPerm (hw.comp (Fin.strictMono_succAbove d).injective)) == 1)
          == (d.1 % 2 == 0))) := by
  dsimp only
  let i := (sortPerm hw).symm d
  let σ := sortPerm hw
  have hσi : σ i = d := Equiv.apply_symm_apply σ d
  have hface_eq : face3 (sortTuple w) i = sortTuple (w ∘ d.succAbove) := by
    refine strictMono_eq_of_image_eq (face3_strictMono (sortTuple_strictMono hw) i)
      (sortTuple_strictMono (hw.comp (Fin.strictMono_succAbove d).injective)) ?_
    rw [sortTuple_image (hw.comp (Fin.strictMono_succAbove d).injective)]
    ext z; simp only [face3, mem_image, mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨a, rfl⟩
      have he : sortTuple w (i.succAbove a) = w (σ (i.succAbove a)) :=
        (congrFun (comp_sortPerm hw) (i.succAbove a)).symm
      have hne : σ (i.succAbove a) ≠ d := fun h =>
        Fin.succAbove_ne i a (σ.injective (h.trans hσi.symm))
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hne; exact ⟨b, by rw [he, ← hb]⟩
    · rintro ⟨b, rfl⟩
      have hne : σ.symm (d.succAbove b) ≠ i := fun h =>
        Fin.succAbove_ne d b (by simpa [hσi] using congrArg σ h)
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hne; refine ⟨a, ?_⟩
      have := congrFun (comp_sortPerm hw) (i.succAbove a); dsimp only [Function.comp_apply] at this
      have h3 : σ (i.succAbove a) = d.succAbove b := by rw [ha, Equiv.apply_symm_apply]
      rw [h3] at this; exact this.symm
  refine ⟨hface_eq, ?_⟩
  let τ := sortPerm (hw.comp (Fin.strictMono_succAbove d).injective)
  have hmap : ∀ a : Fin 3, σ (i.succAbove a) = d.succAbove (τ a) := by
    intro a; apply hw
    have e1 := congrFun (comp_sortPerm hw) (i.succAbove a)
    have e2 := congrFun (comp_sortPerm (hw.comp (Fin.strictMono_succAbove d).injective)) a
    simp only [Function.comp_apply] at e1 e2; rw [e1]; exact (congrFun hface_eq a).trans e2.symm
  let insPerm (r : Fin 4) : Equiv.Perm (Fin 4) := Equiv.ofBijective
    (Fin.cases r (fun a => r.succAbove a)) (Finite.injective_iff_bijective.mp fun x y => by
      refine Fin.cases ?_ (fun a => ?_) x <;> refine Fin.cases ?_ (fun b => ?_) y <;> intro h
      · rfl
      · exact absurd h.symm (Fin.succAbove_ne r b)
      · exact absurd h (Fin.succAbove_ne r a)
      · exact congrArg Fin.succ ((Fin.strictMono_succAbove r).injective h))
  have hins_sign : ∀ r : Fin 4, permSignR ℤ (insPerm r) = (-1 : ℤ) ^ r.1 := fun r => by
    rcases fin4_eq r with rfl | rfl | rfl | rfl
    · rw [show insPerm 0 = 1 by ext x; fin_cases x <;> rfl, permSignR_one]; norm_num
    · rw [show insPerm 1 = Equiv.swap 0 1 by ext x; fin_cases x <;> rfl,
        permSignR_swap ℤ (by simp)]; norm_num
    · rw [show insPerm 2 = Equiv.swap 1 2 * Equiv.swap 0 1 by ext x; fin_cases x <;> rfl,
        permSignR_mul, permSignR_swap ℤ (by simp), permSignR_swap ℤ (by simp)]; norm_num
    · rw [show insPerm 3 = Equiv.swap 2 3 * (Equiv.swap 1 2 * Equiv.swap 0 1) by
          ext x; fin_cases x <;> rfl, permSignR_mul, permSignR_mul,
        permSignR_swap ℤ (by simp), permSignR_swap ℤ (by simp), permSignR_swap ℤ (by simp)]
      norm_num
  let liftF : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 4) := fun ρ =>
    { toFun := Fin.cases 0 (fun a => (ρ a).succ)
      invFun := Fin.cases 0 (fun a => (ρ.symm a).succ)
      left_inv := fun x => by refine Fin.cases rfl (fun a => by simp) x
      right_inv := fun x => by refine Fin.cases rfl (fun a => by simp) x }
  have hlift_sgn : ∀ ρ : Equiv.Perm (Fin 3), permSignR ℤ (liftF ρ) = permSignR ℤ ρ := fun ρ => by
    refine Equiv.Perm.swap_induction_on ρ (by
      rw [show liftF 1 = 1 by ext x; refine Fin.cases rfl (fun _ => rfl) x,
        permSignR_one, permSignR_one]) fun ρ' a b hab ih => ?_
    have hmul : liftF (Equiv.swap a b * ρ') = Equiv.swap a.succ b.succ * liftF ρ' := by
      ext x; refine Fin.cases rfl (fun c => ?_) x
      simp only [liftF, Equiv.coe_fn_mk, Fin.cases_succ, Equiv.Perm.mul_apply]
      by_cases h1 : ρ' c = a
      · simp [h1]
      · by_cases h2 : ρ' c = b
        · simp [h2]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
            Equiv.swap_apply_of_ne_of_ne (Fin.succ_injective 3 |>.ne h1)
              (Fin.succ_injective 3 |>.ne h2)]
    rw [hmul, permSignR_mul, permSignR_mul, ih,
      permSignR_swap ℤ ((Fin.succ_injective 3).ne hab), permSignR_swap ℤ hab]
  have hfac : σ * insPerm i = insPerm d * liftF τ := by
    ext x; refine Fin.cases ?_ (fun a => ?_) x
    · simp [insPerm, liftF, hσi]
    · simp [insPerm, liftF, hmap a]
  have hsgn_eq := congrArg (permSignR ℤ) hfac
  rw [permSignR_mul, permSignR_mul, hins_sign i, hins_sign d, hlift_sgn τ] at hsgn_eq
  have h1 : permSignR ℤ σ = 1 ∨ permSignR ℤ σ = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [permSignR, h]
  have h2 : permSignR ℤ τ = 1 ∨ permSignR ℤ τ = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [permSignR, h]
  change ((permSignR ℤ σ == 1) == (i.1 % 2 == 0)) = ((permSignR ℤ τ == 1) == (d.1 % 2 == 0))
  rcases fin4_eq i with hi | hi | hi | hi <;> rcases fin4_eq d with hd | hd | hd | hd <;>
    rw [hi, hd] at hsgn_eq ⊢ <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp_all
private noncomputable def surgSgnParam {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) (x : SurgParam M pMap hp) : Bool :=
  (M.sgn x.1.1 == (lensMan _ (hp x.1.1 x.1.2)).sgn x.2.1) ==
    (permSignR ℤ (sortPerm (surgRaw_inj hp x)) == 1)
private noncomputable def surgStepAux {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (lpF : ∀ t : {t // t ∈ M.tets}, (Fin 4 → LensV (pMap t.1)) × Fin 4 →
      (Fin 4 → LensV (pMap t.1)) × Fin 4)
    (hlpM : ∀ (t : {t // t ∈ M.tets}) (q : Fin 4 → LensV (pMap t.1)) (e : Fin 4),
      q ∈ wpTets (hp t.1 t.2) → (lpF t (q, e)).1 ≠ sig0 (hp t.1 t.2) →
      (lpF t (q, e)).1 ∈ wpTets (hp t.1 t.2)) (hlp0 : ∀ (t : {t // t ∈ M.tets}) (e : Fin 4),
      (lpF t (sig0 (hp t.1 t.2), e)).1 ∈ wpTets (hp t.1 t.2))
    (y : SurgParam M pMap hp) (e : Fin 4) : SurgParam M pMap hp × Fin 4 :=
  let lp := lpF y.1 (y.2.1, e)
  if hsig : lp.1 = sig0 (hp y.1.1 y.1.2) then
    let mp := M.partner (y.1.1, lp.2)
    let t' : {t // t ∈ M.tets} := ⟨mp.1, M.partner_mem (y.1.1, lp.2) y.1.2⟩
    let cp := lpF t' (sig0 (hp t'.1 t'.2), mp.2)
    let y' : SurgParam M pMap hp := ⟨t', ⟨cp.1, hlp0 t' mp.2⟩⟩
    (y', (sortPerm (surgRaw_inj hp y')).symm cp.2)
  else
    let y' : SurgParam M pMap hp := ⟨y.1, ⟨lp.1, hlpM y.1 y.2.1 e y.2.2 hsig⟩⟩
    (y', (sortPerm (surgRaw_inj hp y')).symm lp.2)
private noncomputable def surgLpF {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) (t : {t // t ∈ M.tets}) :
    (Fin 4 → LensV (pMap t.1)) × Fin 4 → (Fin 4 → LensV (pMap t.1)) × Fin 4 :=
  lensPartner (hp t.1 t.2)
private lemma surgLpM {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) (t : {t // t ∈ M.tets})
    (q : Fin 4 → LensV (pMap t.1)) (e : Fin 4) (hq : q ∈ wpTets (hp t.1 t.2))
    (hs : (surgLpF hp t (q, e)).1 ≠ sig0 (hp t.1 t.2)) :
    (surgLpF hp t (q, e)).1 ∈ wpTets (hp t.1 t.2) :=
  Finset.mem_erase.mpr
    ⟨hs, (lensMan (pMap t.1) (hp t.1 t.2)).partner_mem (q, e) (Finset.mem_erase.mp hq).2⟩
private lemma surgLp0 {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) (t : {t // t ∈ M.tets}) (e : Fin 4) :
    (surgLpF hp t (sig0 (hp t.1 t.2), e)).1 ∈ wpTets (hp t.1 t.2) :=
  wp_partner_sig0_mem (hp t.1 t.2) e
private noncomputable def surgStepPair {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (lpF : ∀ t : {t // t ∈ M.tets}, (Fin 4 → LensV (pMap t.1)) × Fin 4 →
      (Fin 4 → LensV (pMap t.1)) × Fin 4)
    (hlpM : ∀ (t : {t // t ∈ M.tets}) (q : Fin 4 → LensV (pMap t.1)) (e : Fin 4),
      q ∈ wpTets (hp t.1 t.2) → (lpF t (q, e)).1 ≠ sig0 (hp t.1 t.2) →
      (lpF t (q, e)).1 ∈ wpTets (hp t.1 t.2)) (hlp0 : ∀ (t : {t // t ∈ M.tets}) (e : Fin 4),
      (lpF t (sig0 (hp t.1 t.2), e)).1 ∈ wpTets (hp t.1 t.2))
    (xi : SurgParam M pMap hp × Fin 4) : SurgParam M pMap hp × Fin 4 :=
  surgStepAux hp lpF hlpM hlp0 xi.1 (sortPerm (surgRaw_inj hp xi.1) xi.2)
private noncomputable def surgParamPartner {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) :
    SurgParam M pMap hp × Fin 4 → SurgParam M pMap hp × Fin 4 :=
  surgStepPair hp (surgLpF hp) (surgLpM hp) (surgLp0 hp)
private lemma surgStepAux_inv {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (lpF : ∀ t : {t // t ∈ M.tets}, (Fin 4 → LensV (pMap t.1)) × Fin 4 →
      (Fin 4 → LensV (pMap t.1)) × Fin 4)
    (hlpM : ∀ (t : {t // t ∈ M.tets}) (q : Fin 4 → LensV (pMap t.1)) (e : Fin 4),
      q ∈ wpTets (hp t.1 t.2) → (lpF t (q, e)).1 ≠ sig0 (hp t.1 t.2) →
      (lpF t (q, e)).1 ∈ wpTets (hp t.1 t.2)) (hlp0 : ∀ (t : {t // t ∈ M.tets}) (e : Fin 4),
      (lpF t (sig0 (hp t.1 t.2), e)).1 ∈ wpTets (hp t.1 t.2))
    (hlpI : ∀ (t : {t // t ∈ M.tets}) (q : Fin 4 → LensV (pMap t.1)) (e : Fin 4),
      q ∈ wpTets (hp t.1 t.2) → lpF t (lpF t (q, e)) = (q, e))
    (hlpI0 : ∀ (t : {t // t ∈ M.tets}) (e : Fin 4),
      lpF t (lpF t (sig0 (hp t.1 t.2), e)) = (sig0 (hp t.1 t.2), e))
    (xi : SurgParam M pMap hp × Fin 4) :
    surgStepPair hp lpF hlpM hlp0 (surgStepPair hp lpF hlpM hlp0 xi) = xi := by
  rcases xi with ⟨x, i⟩; unfold surgStepPair; dsimp only
  let d := sortPerm (surgRaw_inj hp x) i
  have hsymm : ∀ (y : SurgParam M pMap hp) (e : Fin 4), surgStepAux hp lpF hlpM hlp0 y
        (sortPerm (surgRaw_inj hp y) ((sortPerm (surgRaw_inj hp y)).symm e)) =
      surgStepAux hp lpF hlpM hlp0 y e := fun y e =>
    congrArg (surgStepAux hp lpF hlpM hlp0 y) (Equiv.apply_symm_apply _ e)
  have hfin : ∀ (z : SurgParam M pMap hp) (d' : Fin 4), z = x → d' = d →
      (z, (sortPerm (surgRaw_inj hp z)).symm d') = (x, i) := by
    rintro _ _ rfl rfl; exact Prod.ext rfl (Equiv.symm_apply_apply _ i)
  have h1 : surgStepAux hp lpF hlpM hlp0 x d =
      if hsig : (lpF x.1 (x.2.1, d)).1 = sig0 (hp x.1.1 x.1.2) then
        let mp := M.partner (x.1.1, (lpF x.1 (x.2.1, d)).2)
        let t' : {t // t ∈ M.tets} := ⟨mp.1, M.partner_mem _ x.1.2⟩
        let cp := lpF t' (sig0 (hp t'.1 t'.2), mp.2)
        let y' : SurgParam M pMap hp := ⟨t', ⟨cp.1, hlp0 t' mp.2⟩⟩
        (y', (sortPerm (surgRaw_inj hp y')).symm cp.2)
      else
        let y' : SurgParam M pMap hp := ⟨x.1, ⟨_, hlpM x.1 x.2.1 d x.2.2 hsig⟩⟩
        (y', (sortPerm (surgRaw_inj hp y')).symm (lpF x.1 (x.2.1, d)).2) := rfl
  rw [h1]
  by_cases hsig : (lpF x.1 (x.2.1, d)).1 = sig0 (hp x.1.1 x.1.2)
  · rw [dif_pos hsig]; dsimp only; rw [hsymm]; unfold surgStepAux; dsimp only
    let d0 := (lpF x.1 (x.2.1, d)).2
    let mp := M.partner (x.1.1, d0)
    let t' : {t // t ∈ M.tets} := ⟨mp.1, M.partner_mem (x.1.1, d0) x.1.2⟩
    have hcp_inv := hlpI0 t' mp.2; rw [dif_pos (congrArg Prod.fst hcp_inv)]
    have hminv : M.partner (t'.1, (lpF t' (lpF t' (sig0 (hp t'.1 t'.2), mp.2))).2) =
        (x.1.1, d0) := by
      rw [congrArg Prod.snd hcp_inv]; exact M.partner_inv (x.1.1, d0) x.1.2
    have hlinv : lpF x.1 (sig0 (hp x.1.1 x.1.2), d0) = (x.2.1, d) := by
      rw [show (sig0 (hp x.1.1 x.1.2), d0) = lpF x.1 (x.2.1, d) from Prod.ext hsig.symm rfl]
      exact hlpI x.1 x.2.1 d x.2.2
    have hmk : ∀ (t₂ : {t // t ∈ M.tets}) (d₂ : Fin 4), t₂ = x.1 → d₂ = d0 →
        let cp₂ := lpF t₂ (sig0 (hp t₂.1 t₂.2), d₂)
        let x₂ : SurgParam M pMap hp := ⟨t₂, ⟨cp₂.1, hlp0 t₂ d₂⟩⟩
        (x₂, (sortPerm (surgRaw_inj hp x₂)).symm cp₂.2) = (x, i) := by
      rintro _ _ rfl rfl
      exact hfin _ _ (Sigma.ext rfl (heq_of_eq (Subtype.ext (congrArg Prod.fst hlinv))))
        (congrArg Prod.snd hlinv)
    exact hmk _ _ (Subtype.ext (congrArg Prod.fst hminv)) (congrArg Prod.snd hminv)
  · rw [dif_neg hsig]; dsimp only; rw [hsymm]; unfold surgStepAux; dsimp only
    have hlinv := hlpI x.1 x.2.1 d x.2.2
    have hne0 : (lpF x.1 (lpF x.1 (x.2.1, d))).1 ≠ sig0 (hp x.1.1 x.1.2) := by
      rw [congrArg Prod.fst hlinv]; exact (Finset.mem_erase.mp x.2.2).1
    rw [dif_neg hne0]
    exact hfin _ _ (Sigma.ext rfl (heq_of_eq (Subtype.ext (congrArg Prod.fst hlinv))))
      (congrArg Prod.snd hlinv)
private lemma surgStepAux_face {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (lpF : ∀ t : {t // t ∈ M.tets}, (Fin 4 → LensV (pMap t.1)) × Fin 4 →
      (Fin 4 → LensV (pMap t.1)) × Fin 4)
    (hlpM : ∀ (t : {t // t ∈ M.tets}) (q : Fin 4 → LensV (pMap t.1)) (e : Fin 4),
      q ∈ wpTets (hp t.1 t.2) → (lpF t (q, e)).1 ≠ sig0 (hp t.1 t.2) →
      (lpF t (q, e)).1 ∈ wpTets (hp t.1 t.2)) (hlp0 : ∀ (t : {t // t ∈ M.tets}) (e : Fin 4),
      (lpF t (sig0 (hp t.1 t.2), e)).1 ∈ wpTets (hp t.1 t.2))
    (hlpF : ∀ (t : {t // t ∈ M.tets}) (q : Fin 4 → LensV (pMap t.1)) (e : Fin 4),
      q ∈ wpTets (hp t.1 t.2) → face3 (lpF t (q, e)).1 (lpF t (q, e)).2 = face3 q e)
    (hlpF0 : ∀ (t : {t // t ∈ M.tets}) (e : Fin 4),
      face3 (lpF t (sig0 (hp t.1 t.2), e)).1 (lpF t (sig0 (hp t.1 t.2), e)).2 =
        face3 (sig0 (hp t.1 t.2)) e)
    (x : SurgParam M pMap hp) (i : Fin 4) :
    face3 (surgTet hp (surgStepPair hp lpF hlpM hlp0 (x, i)).1)
      (surgStepPair hp lpF hlpM hlp0 (x, i)).2 = face3 (surgTet hp x) i := by
  unfold surgStepPair; dsimp only
  let d := sortPerm (surgRaw_inj hp x) i
  have hi_eq : i = (sortPerm (surgRaw_inj hp x)).symm d := (Equiv.symm_apply_apply _ i).symm
  have hsf1 := (sortTuple_face3 (surgRaw_inj hp x) d).1
  have hlface := hlpF x.1 x.2.1 d x.2.2
  change (let p := surgStepAux hp lpF hlpM hlp0 x d; face3 (surgTet hp p.1) p.2) = _
  unfold surgStepAux
  by_cases hsig : (lpF x.1 (x.2.1, d)).1 = sig0 (hp x.1.1 x.1.2)
  · dsimp only; rw [dif_pos hsig]
    let d0 := (lpF x.1 (x.2.1, d)).2
    let mp := M.partner (x.1.1, d0)
    let t' : {t // t ∈ M.tets} := ⟨mp.1, M.partner_mem (x.1.1, d0) x.1.2⟩
    let cp := lpF t' (sig0 (hp t'.1 t'.2), mp.2)
    let x' : SurgParam M pMap hp := ⟨t', ⟨cp.1, hlp0 t' mp.2⟩⟩
    rw [surgTet, (sortTuple_face3 (surgRaw_inj hp x') cp.2).1, surgTet, hi_eq, hsf1]
    congr 1; funext a; change surgEmb hp t' (face3 cp.1 cp.2 a) = surgEmb hp x.1 (face3 x.2.1 d a)
    rw [hlpF0 t' mp.2, ← hlface, hsig]; simp only [face3, Function.comp_apply, surgEmb_sig0]
    exact congrArg (fun v => (⟨Sum.inl v⟩ : SurgV M pMap hp))
      (congrFun (M.partner_face (x.1.1, d0) x.1.2) a)
  · dsimp only; rw [dif_neg hsig]
    let x' : SurgParam M pMap hp := ⟨x.1, ⟨_, hlpM x.1 x.2.1 d x.2.2 hsig⟩⟩
    rw [surgTet, (sortTuple_face3 (surgRaw_inj hp x') (lpF x.1 (x.2.1, d)).2).1,
      surgTet, hi_eq, hsf1]
    congr 1; funext a; exact congrArg (surgEmb hp x.1) (congrFun hlface a)
private noncomputable def surgPartnerFn {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (sp : SurgParam M pMap hp × Fin 4 → SurgParam M pMap hp × Fin 4)
    (si : (Fin 4 → SurgV M pMap hp) × Fin 4) : (Fin 4 → SurgV M pMap hp) × Fin 4 :=
  if h : ∃ x : SurgParam M pMap hp, si.1 = surgTet hp x then
    let y := sp (Classical.choose h, si.2)
    (surgTet hp y.1, y.2)
  else si
private lemma surgPartnerFn_inv {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (sp : SurgParam M pMap hp × Fin 4 → SurgParam M pMap hp × Fin 4)
    (hsp : ∀ xi : SurgParam M pMap hp × Fin 4, sp (sp xi) = xi)
    (si : (Fin 4 → SurgV M pMap hp) × Fin 4) (hsi : si.1 ∈ Finset.univ.image (surgTet hp)) :
    surgPartnerFn hp sp (surgPartnerFn hp sp si) = si := by
  rcases si with ⟨s, i⟩; rcases mem_image.mp hsi with ⟨x, _, rfl⟩
  have hch : ∀ z : SurgParam M pMap hp,
      Classical.choose (⟨z, rfl⟩ : ∃ z', surgTet hp z = surgTet hp z') = z := fun z =>
    surgTet_inj hp (Classical.choose_spec (⟨z, rfl⟩ : ∃ z', surgTet hp z = surgTet hp z')).symm
  let ex : ∃ z, surgTet hp x = surgTet hp z := ⟨x, rfl⟩
  let ey : ∃ z, surgTet hp (sp (x, i)).1 = surgTet hp z := ⟨(sp (x, i)).1, rfl⟩
  unfold surgPartnerFn; dsimp only; rw [dif_pos ex, hch x]; dsimp only
  rw [dif_pos ey, hch (sp (x, i)).1, Prod.mk.eta, hsp (x, i)]
private lemma surgLpI {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) (t : {t // t ∈ M.tets})
    (q : Fin 4 → LensV (pMap t.1)) (e : Fin 4) (hq : q ∈ wpTets (hp t.1 t.2)) :
    surgLpF hp t (surgLpF hp t (q, e)) = (q, e) :=
  lensPartner_inv (hp t.1 t.2) (q, e) (Finset.mem_erase.mp hq).2
private lemma surgLpI0 {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) (t : {t // t ∈ M.tets}) (e : Fin 4) :
    surgLpF hp t (surgLpF hp t (sig0 (hp t.1 t.2), e)) = (sig0 (hp t.1 t.2), e) :=
  lensPartner_inv (hp t.1 t.2) (sig0 (hp t.1 t.2), e) (sig0_mem (hp t.1 t.2))
private lemma surgLpFace {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) (t : {t // t ∈ M.tets})
    (q : Fin 4 → LensV (pMap t.1)) (e : Fin 4) (hq : q ∈ wpTets (hp t.1 t.2)) :
    face3 (surgLpF hp t (q, e)).1 (surgLpF hp t (q, e)).2 = face3 q e :=
  (lensMan (pMap t.1) (hp t.1 t.2)).partner_face (q, e) (Finset.mem_erase.mp hq).2
private lemma surgLpFace0 {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) (t : {t // t ∈ M.tets}) (e : Fin 4) :
    face3 (surgLpF hp t (sig0 (hp t.1 t.2), e)).1 (surgLpF hp t (sig0 (hp t.1 t.2), e)).2 =
      face3 (sig0 (hp t.1 t.2)) e :=
  (lensMan (pMap t.1) (hp t.1 t.2)).partner_face (sig0 (hp t.1 t.2), e) (sig0_mem (hp t.1 t.2))
private lemma surgPartnerFn_face {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (sp : SurgParam M pMap hp × Fin 4 → SurgParam M pMap hp × Fin 4)
    (hsp : ∀ (x : SurgParam M pMap hp) (i : Fin 4),
      face3 (surgTet hp (sp (x, i)).1) (sp (x, i)).2 = face3 (surgTet hp x) i)
    (si : (Fin 4 → SurgV M pMap hp) × Fin 4) (hsi : si.1 ∈ Finset.univ.image (surgTet hp)) :
    face3 (surgPartnerFn hp sp si).1 (surgPartnerFn hp sp si).2 = face3 si.1 si.2 := by
  rcases si with ⟨s, i⟩; rcases mem_image.mp hsi with ⟨x, _, rfl⟩
  have hex : ∃ z, surgTet hp x = surgTet hp z := ⟨x, rfl⟩
  unfold surgPartnerFn; rw [dif_pos hex, surgTet_inj hp (Classical.choose_spec hex).symm]
  exact hsp x i
private lemma surgMan_partner_unique {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (s₁ : Fin 4 → SurgV M pMap hp) (hs₁ : s₁ ∈ Finset.univ.image (surgTet hp)) (i₁ : Fin 4)
    (s₂ : Fin 4 → SurgV M pMap hp) (hs₂ : s₂ ∈ Finset.univ.image (surgTet hp)) (i₂ : Fin 4)
    (hf : face3 s₁ i₁ = face3 s₂ i₂) :
    (s₂, i₂) = (s₁, i₁) ∨ (s₂, i₂) = surgPartnerFn hp (surgParamPartner hp) (s₁, i₁) := by
  rcases mem_image.mp hs₁ with ⟨x₁, _, rfl⟩
  rcases mem_image.mp hs₂ with ⟨x₂, _, rfl⟩
  have hex : ∃ z, surgTet hp x₁ = surgTet hp z := ⟨x₁, rfl⟩
  unfold surgPartnerFn; rw [dif_pos hex, surgTet_inj hp (Classical.choose_spec hex).symm]
  set d₁ := sortPerm (surgRaw_inj hp x₁) i₁
  set d₂ := sortPerm (surgRaw_inj hp x₂) i₂
  have hi₁ : i₁ = (sortPerm (surgRaw_inj hp x₁)).symm d₁ := (Equiv.symm_apply_apply _ i₁).symm
  have hi₂ : i₂ = (sortPerm (surgRaw_inj hp x₂)).symm d₂ := (Equiv.symm_apply_apply _ i₂).symm
  have hf_img : Finset.univ.image (surgEmb hp x₁.1 ∘ face3 x₁.2.1 d₁) =
      Finset.univ.image (surgEmb hp x₂.1 ∘ face3 x₂.2.1 d₂) := by
    change Finset.univ.image ((surgEmb hp x₁.1 ∘ x₁.2.1) ∘ d₁.succAbove) =
      Finset.univ.image ((surgEmb hp x₂.1 ∘ x₂.2.1) ∘ d₂.succAbove)
    rw [← sortTuple_image ((surgRaw_inj hp x₁).comp (Fin.strictMono_succAbove d₁).injective),
      ← sortTuple_image ((surgRaw_inj hp x₂).comp (Fin.strictMono_succAbove d₂).injective),
      ← (sortTuple_face3 (surgRaw_inj hp x₁) d₁).1,
      ← (sortTuple_face3 (surgRaw_inj hp x₂) d₂).1, ← hi₁, ← hi₂]
    exact congrArg (Finset.univ.image ·) hf
  set L₁ := lensMan (pMap x₁.1.1) (hp x₁.1.1 x₁.1.2)
  have hq₁ : x₁.2.1 ∈ L₁.tets := (Finset.mem_erase.mp x₁.2.2).2
  by_cases hinl : ∀ a : Fin 3, face3 x₁.2.1 d₁ a ∈ Finset.univ.image (sig0 (hp x₁.1.1 x₁.1.2))
  · have hsub1 : Finset.univ.image (face3 x₁.2.1 d₁) ⊆
        Finset.univ.image (sig0 (hp x₁.1.1 x₁.1.2)) := by
      intro u hu; rcases mem_image.mp hu with ⟨a, _, rfl⟩; exact hinl a
    have hc3 : (Finset.univ.image (face3 x₁.2.1 d₁)).card = 3 := by
      rw [Finset.card_image_of_injective _ (face3_strictMono (L₁.mono x₁.2.1 hq₁) d₁).injective]
      simp
    have hsig1_sm : StrictMono (sig0 (hp x₁.1.1 x₁.1.2)) :=
      lensTet_strictMono (hp x₁.1.1 x₁.1.2) 0 ⟨0, by have := hp x₁.1.1 x₁.1.2; omega⟩ 1
    have hc4 : (Finset.univ.image (sig0 (hp x₁.1.1 x₁.1.2))).card = 4 := by
      rw [Finset.card_image_of_injective _ hsig1_sm.injective]; simp
    obtain ⟨u₀, hu₀_in, hu₀_out⟩ : ∃ u₀ ∈ Finset.univ.image (sig0 (hp x₁.1.1 x₁.1.2)),
        u₀ ∉ Finset.univ.image (face3 x₁.2.1 d₁) := by
      by_contra hall
      have : Finset.univ.image (sig0 (hp x₁.1.1 x₁.1.2)) ⊆
          Finset.univ.image (face3 x₁.2.1 d₁) :=
        fun u hu => Classical.byContradiction fun hn => hall ⟨u, hu, hn⟩
      have := Finset.card_le_card this; omega
    rcases mem_image.mp hu₀_in with ⟨d₀, _, rfl⟩
    have hf1_sig : face3 x₁.2.1 d₁ = face3 (sig0 (hp x₁.1.1 x₁.1.2)) d₀ := by
      refine strictMono_eq_of_image_eq (face3_strictMono (L₁.mono x₁.2.1 hq₁) d₁)
        (face3_strictMono hsig1_sm d₀) (Finset.eq_of_subset_of_card_le (fun u hu => ?_) ?_)
      · rcases mem_image.mp (hsub1 hu) with ⟨r, _, rfl⟩
        have hne : r ≠ d₀ := fun h => hu₀_out (h ▸ hu)
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hne
        exact mem_image_of_mem (face3 (sig0 _) d₀) (mem_univ a)
      · rw [hc3, Finset.card_image_of_injective _ (face3_strictMono hsig1_sm d₀).injective]; simp
    have hlp1 : L₁.partner (x₁.2.1, d₁) = (sig0 (hp x₁.1.1 x₁.1.2), d₀) := by
      rcases L₁.partner_unique x₁.2.1 hq₁ d₁ _ (sig0_mem _) d₀ hf1_sig with h | h
      · exact absurd (Prod.mk.inj h).1.symm (Finset.mem_erase.mp x₁.2.2).1
      · exact h.symm
    have hinl2 : ∀ a : Fin 3, face3 x₂.2.1 d₂ a ∈ Finset.univ.image (sig0 (hp x₂.1.1 x₂.1.2)) := by
      intro a; by_contra hna
      have hm : surgEmb hp x₂.1 (face3 x₂.2.1 d₂ a) ∈
          Finset.univ.image (surgEmb hp x₁.1 ∘ face3 x₁.2.1 d₁) :=
        hf_img.symm ▸ mem_image_of_mem (surgEmb hp x₂.1 ∘ face3 x₂.2.1 d₂)
          (mem_univ a)
      rcases mem_image.mp hm with ⟨b, _, hb⟩
      rcases mem_image.mp (hinl b) with ⟨r, _, hrb⟩; dsimp only [Function.comp_apply] at hb
      rw [← hrb, surgEmb_sig0] at hb; simp only [surgEmb, dif_neg hna] at hb
      cases congrArg SurgV.val hb
    set L₂ := lensMan (pMap x₂.1.1) (hp x₂.1.1 x₂.1.2)
    have hq₂ : x₂.2.1 ∈ L₂.tets := (Finset.mem_erase.mp x₂.2.2).2
    obtain ⟨d₀', hf2_sig⟩ : ∃ d₀' : Fin 4,
        face3 x₂.2.1 d₂ = face3 (sig0 (hp x₂.1.1 x₂.1.2)) d₀' := by
      have hsub2 : Finset.univ.image (face3 x₂.2.1 d₂) ⊆
          Finset.univ.image (sig0 (hp x₂.1.1 x₂.1.2)) := by
        intro u hu; rcases mem_image.mp hu with ⟨a, _, rfl⟩; exact hinl2 a
      have hc3' : (Finset.univ.image (face3 x₂.2.1 d₂)).card = 3 := by
        rw [Finset.card_image_of_injective _ (face3_strictMono (L₂.mono x₂.2.1 hq₂) d₂).injective]
        simp
      obtain ⟨u', hu'_in, hu'_out⟩ : ∃ u' ∈ Finset.univ.image (sig0 (hp x₂.1.1 x₂.1.2)),
          u' ∉ Finset.univ.image (face3 x₂.2.1 d₂) := by
        by_contra hall
        have : Finset.univ.image (sig0 (hp x₂.1.1 x₂.1.2)) ⊆
            Finset.univ.image (face3 x₂.2.1 d₂) :=
          fun u hu => Classical.byContradiction fun hn => hall ⟨u, hu, hn⟩
        have hle := Finset.card_le_card this
        have hsig2_sm : StrictMono (sig0 (hp x₂.1.1 x₂.1.2)) :=
          lensTet_strictMono (hp x₂.1.1 x₂.1.2) 0 ⟨0, by have := hp x₂.1.1 x₂.1.2; omega⟩ 1
        rw [Finset.card_image_of_injective _ hsig2_sm.injective] at hle; simp at hle; omega
      rcases mem_image.mp hu'_in with ⟨d₀', _, rfl⟩
      have hsig2_sm : StrictMono (sig0 (hp x₂.1.1 x₂.1.2)) :=
        lensTet_strictMono (hp x₂.1.1 x₂.1.2) 0 ⟨0, by have := hp x₂.1.1 x₂.1.2; omega⟩ 1
      refine ⟨d₀', strictMono_eq_of_image_eq (face3_strictMono (L₂.mono x₂.2.1 hq₂) d₂)
        (face3_strictMono hsig2_sm d₀') (Finset.eq_of_subset_of_card_le (fun u hu => ?_) ?_)⟩
      · rcases mem_image.mp (hsub2 hu) with ⟨r, _, rfl⟩
        have hne : r ≠ d₀' := fun h => hu'_out (h ▸ hu)
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hne
        exact mem_image_of_mem (face3 (sig0 _) d₀') (mem_univ a)
      · rw [hc3', Finset.card_image_of_injective _ (face3_strictMono hsig2_sm d₀').injective]; simp
    have hx2_cp : (x₂.2.1, d₂) = L₂.partner (sig0 (hp x₂.1.1 x₂.1.2), d₀') := by
      rcases L₂.partner_unique _ (sig0_mem _) d₀' x₂.2.1 hq₂ d₂ hf2_sig.symm with h | h
      · exact absurd (Prod.mk.inj h).1 (Finset.mem_erase.mp x₂.2.2).1
      · exact h
    have hM_face : face3 x₁.1.1 d₀ = face3 x₂.1.1 d₀' := by
      refine strictMono_eq_of_image_eq (face3_strictMono (M.mono x₁.1.1 x₁.1.2) d₀)
        (face3_strictMono (M.mono x₂.1.1 x₂.1.2) d₀') ?_
      ext v; simp only [mem_image, mem_univ, true_and]; constructor
      · rintro ⟨a, rfl⟩
        have hm : (⟨Sum.inl (face3 x₁.1.1 d₀ a)⟩ : SurgV M pMap hp) ∈
            Finset.univ.image (surgEmb hp x₂.1 ∘ face3 x₂.2.1 d₂) := by
          rw [← hf_img]; refine mem_image.mpr ⟨a, mem_univ a, ?_⟩
          simp only [Function.comp_apply, hf1_sig]; exact surgEmb_sig0 hp x₁.1 (d₀.succAbove a)
        rcases mem_image.mp hm with ⟨b, _, hb⟩
        have hb' : surgEmb hp x₂.1 (face3 (sig0 (hp x₂.1.1 x₂.1.2)) d₀' b) =
            ⟨Sum.inl (face3 x₁.1.1 d₀ a)⟩ := by
          rw [← congrFun hf2_sig b]; exact hb
        rw [face3, Function.comp_apply, surgEmb_sig0] at hb'
        exact ⟨b, Sum.inl.inj (congrArg SurgV.val hb')⟩
      · rintro ⟨b, rfl⟩
        have hm : (⟨Sum.inl (face3 x₂.1.1 d₀' b)⟩ : SurgV M pMap hp) ∈
            Finset.univ.image (surgEmb hp x₁.1 ∘ face3 x₁.2.1 d₁) := by
          rw [hf_img]; refine mem_image.mpr ⟨b, mem_univ b, ?_⟩
          simp only [Function.comp_apply, hf2_sig]; exact surgEmb_sig0 hp x₂.1 (d₀'.succAbove b)
        rcases mem_image.mp hm with ⟨a, _, ha⟩
        have ha' : surgEmb hp x₁.1 (face3 (sig0 (hp x₁.1.1 x₁.1.2)) d₀ a) =
            ⟨Sum.inl (face3 x₂.1.1 d₀' b)⟩ := by
          rw [← congrFun hf1_sig a]; exact ha
        rw [face3, Function.comp_apply, surgEmb_sig0] at ha'
        exact ⟨a, Sum.inl.inj (congrArg SurgV.val ha')⟩
    rcases M.partner_unique x₁.1.1 x₁.1.2 d₀ x₂.1.1 x₂.1.2 d₀' hM_face with hm | hm
    · left
      have ht_eq : x₂.1 = x₁.1 := Subtype.ext (Prod.mk.inj hm).1
      have hd0_eq : d₀' = d₀ := (Prod.mk.inj hm).2
      rcases x₁ with ⟨t₁, q₁, hq₁'⟩; rcases x₂ with ⟨t₂, q₂, hq₂'⟩
      dsimp only at ht_eq hd0_eq; subst ht_eq; subst hd0_eq
      have h1' : (q₁, d₁) = lensPartner (hp t₂.1 t₂.2) (sig0 (hp t₂.1 t₂.2), d₀') := by
        have hi := lensPartner_inv (hp t₂.1 t₂.2) (q₁, d₁) hq₁
        change lensPartner (hp t₂.1 t₂.2) (q₁, d₁) = _ at hlp1; rw [hlp1] at hi; exact hi.symm
      have hpair := hx2_cp.trans h1'.symm
      have hqe : q₂ = q₁ := (Prod.mk.inj hpair).1
      have hde : d₂ = d₁ := (Prod.mk.inj hpair).2; subst hqe
      exact Prod.ext rfl (by rw [hi₂, hi₁, hde])
    · right
      dsimp only [surgParamPartner, surgStepPair, surgStepAux, surgLpF]
      have hsig1 : (lensPartner (hp x₁.1.1 x₁.1.2) (x₁.2.1, d₁)).1 =
          sig0 (hp x₁.1.1 x₁.1.2) := congrArg Prod.fst hlp1
      have hd01 : (lensPartner (hp x₁.1.1 x₁.1.2) (x₁.2.1, d₁)).2 = d₀ := congrArg Prod.snd hlp1
      let d0r := (lensPartner (hp x₁.1.1 x₁.1.2) (x₁.2.1, d₁)).2
      have hstep_eq : surgParamPartner hp (x₁, i₁) = (let mp := M.partner (x₁.1.1, d0r)
           let t' : {t // t ∈ M.tets} := ⟨mp.1, M.partner_mem (x₁.1.1, d0r) x₁.1.2⟩
           let cp := lensPartner (hp t'.1 t'.2) (sig0 (hp t'.1 t'.2), mp.2)
           let y' : SurgParam M pMap hp := ⟨t', ⟨cp.1, surgLp0 hp t' mp.2⟩⟩
           (y', (sortPerm (surgRaw_inj hp y')).symm cp.2)) := by
        unfold surgParamPartner surgStepPair surgStepAux surgLpF; dsimp only; rw [dif_pos hsig1]
      change (surgTet hp x₂, i₂) =
        (surgTet hp (surgParamPartner hp (x₁, i₁)).1, (surgParamPartner hp (x₁, i₁)).2)
      rw [hstep_eq]
      have hhd : d0r = d₀ := congrArg Prod.snd hlp1
      have hmk2 : ∀ (t' : {t // t ∈ M.tets}) (e' : Fin 4), t' = x₂.1 → e' = d₀' →
          let cp := lensPartner (hp t'.1 t'.2) (sig0 (hp t'.1 t'.2), e')
          let y' : SurgParam M pMap hp := ⟨t', ⟨cp.1, surgLp0 hp t' e'⟩⟩
          (surgTet hp x₂, i₂) = (surgTet hp y', (sortPerm (surgRaw_inj hp y')).symm cp.2) := by
        rintro _ _ rfl rfl
        have hfin : ∀ (z : SurgParam M pMap hp) (d' : Fin 4), z = x₂ → d' = d₂ →
            (surgTet hp x₂, i₂) = (surgTet hp z, (sortPerm (surgRaw_inj hp z)).symm d') := by
          rintro _ _ rfl rfl; exact Prod.ext rfl hi₂
        exact hfin _ _
          (Sigma.ext rfl (heq_of_eq (Subtype.ext (congrArg Prod.fst hx2_cp).symm)))
          (congrArg Prod.snd hx2_cp).symm
      exact hmk2 _ _
        (Subtype.ext ((congrArg (fun e => (M.partner (x₁.1.1, e)).1) hhd).trans
          (Prod.mk.inj hm).1.symm))
        ((congrArg (fun e => (M.partner (x₁.1.1, e)).2) hhd).trans (Prod.mk.inj hm).2.symm)
  · obtain ⟨a, ha⟩ : ∃ a : Fin 3, face3 x₁.2.1 d₁ a ∉ Finset.univ.image (sig0 (hp x₁.1.1 x₁.1.2)) :=
      Classical.byContradiction fun h => hinl fun a =>
        Classical.byContradiction fun ha => h ⟨a, ha⟩
    have hne_sig : (L₁.partner (x₁.2.1, d₁)).1 ≠ sig0 (hp x₁.1.1 x₁.1.2) := by
      intro he
      have hlf := L₁.partner_face (x₁.2.1, d₁) hq₁; rw [he] at hlf
      exact ha (by rw [← hlf]; exact mem_image_of_mem _ (mem_univ _))
    have ht_eq : x₂.1 = x₁.1 := by
      have hm : surgEmb hp x₁.1 (face3 x₁.2.1 d₁ a) ∈
          Finset.univ.image (surgEmb hp x₂.1 ∘ face3 x₂.2.1 d₂) :=
        hf_img ▸ mem_image_of_mem (surgEmb hp x₁.1 ∘ face3 x₁.2.1 d₁) (mem_univ a)
      rcases mem_image.mp hm with ⟨b, _, hb⟩
      simp only [Function.comp_apply, surgEmb, dif_neg ha] at hb
      split_ifs at hb with hb'
      · cases congrArg SurgV.val hb
      · exact (Sigma.mk.inj (Sum.inr.inj (congrArg SurgV.val hb))).1
    rcases x₁ with ⟨t₁, q₁, hq₁'⟩; rcases x₂ with ⟨t₂, q₂, hq₂'⟩; dsimp only at ht_eq; subst ht_eq
    have hq₂ : q₂ ∈ L₁.tets := (Finset.mem_erase.mp hq₂').2
    have hlf_eq : face3 q₁ d₁ = face3 q₂ d₂ := by
      refine strictMono_eq_of_image_eq (face3_strictMono (L₁.mono q₁ hq₁) d₁)
        (face3_strictMono (L₁.mono q₂ hq₂) d₂) ?_
      ext u; simp only [mem_image, mem_univ, true_and]
      have hm := congrArg (surgEmb hp t₂ u ∈ ·) hf_img
      simp only [mem_image, mem_univ, true_and, Function.comp_apply] at hm
      exact ⟨fun ⟨b, hb⟩ => by
        rcases hm.mp ⟨b, by rw [hb]⟩ with ⟨c, hc⟩; exact ⟨c, surgEmb_inj hp t₂ hc⟩,
        fun ⟨c, hc⟩ => by
        rcases hm.mpr ⟨c, by rw [hc]⟩ with ⟨b, hb⟩; exact ⟨b, surgEmb_inj hp t₂ hb⟩⟩
    rcases L₁.partner_unique q₁ hq₁ d₁ q₂ hq₂ d₂ hlf_eq with hl | hl
    · left
      have hqe : q₂ = q₁ := (Prod.mk.inj hl).1
      have hde : d₂ = d₁ := (Prod.mk.inj hl).2
      subst hqe; exact Prod.ext rfl (by rw [hi₂, hi₁, hde])
    · right
      have hns' : (lensPartner (hp t₂.1 t₂.2) (q₁, d₁)).1 ≠ sig0 (hp t₂.1 t₂.2) := hne_sig
      have hstep2 : surgParamPartner hp (⟨t₂, ⟨q₁, hq₁'⟩⟩, i₁) = (let y' : SurgParam M pMap hp :=
             ⟨t₂, ⟨_, surgLpM hp t₂ q₁ d₁ hq₁' hns'⟩⟩
           (y', (sortPerm (surgRaw_inj hp y')).symm
             (lensPartner (hp t₂.1 t₂.2) (q₁, d₁)).2)) := by
        unfold surgParamPartner surgStepPair surgStepAux surgLpF; dsimp only; rw [dif_neg hns']
      change (surgTet hp ⟨t₂, ⟨q₂, hq₂'⟩⟩, i₂) =
        (surgTet hp (surgParamPartner hp (⟨t₂, ⟨q₁, hq₁'⟩⟩, i₁)).1,
          (surgParamPartner hp (⟨t₂, ⟨q₁, hq₁'⟩⟩, i₁)).2)
      rw [hstep2]
      have hfin2 : ∀ (z : SurgParam M pMap hp) (d' : Fin 4), z = ⟨t₂, ⟨q₂, hq₂'⟩⟩ → d' = d₂ →
          (surgTet hp ⟨t₂, ⟨q₂, hq₂'⟩⟩, i₂) =
            (surgTet hp z, (sortPerm (surgRaw_inj hp z)).symm d') := by
        rintro _ _ rfl rfl; exact Prod.ext rfl hi₂
      change (q₂, d₂) = lensPartner (hp t₂.1 t₂.2) (q₁, d₁) at hl
      exact hfin2 _ _ (Sigma.ext rfl (heq_of_eq (Subtype.ext (congrArg Prod.fst hl).symm)))
        (congrArg Prod.snd hl).symm
private lemma surgMan_partner_sgn {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (si : (Fin 4 → SurgV M pMap hp) × Fin 4) (hsi : si.1 ∈ Finset.univ.image (surgTet hp)) :
    let sgnFn (s : Fin 4 → SurgV M pMap hp) : Bool :=
      if h : ∃ x : SurgParam M pMap hp, s = surgTet hp x then
        surgSgnParam hp (Classical.choose h) else true
    let p := surgPartnerFn hp (surgParamPartner hp) si
    faceSign (sgnFn p.1) p.2 = !(faceSign (sgnFn si.1) si.2) := by
  rcases si with ⟨s, i⟩; rcases mem_image.mp hsi with ⟨x, _, rfl⟩
  have hs : ∀ z : SurgParam M pMap hp,
      (if h : ∃ z', surgTet hp z = surgTet hp z' then surgSgnParam hp (Classical.choose h)
        else true) = surgSgnParam hp z := fun z => by
    have hz : ∃ z', surgTet hp z = surgTet hp z' := ⟨z, rfl⟩
    rw [dif_pos hz, surgTet_inj hp (Classical.choose_spec hz).symm]
  have hex : ∃ z, surgTet hp x = surgTet hp z := ⟨x, rfl⟩; unfold surgPartnerFn; dsimp only
  rw [dif_pos hex, surgTet_inj hp (Classical.choose_spec hex).symm]; dsimp only; rw [hs, hs]
  let d := sortPerm (surgRaw_inj hp x) i
  have hi_eq : i = (sortPerm (surgRaw_inj hp x)).symm d := (Equiv.symm_apply_apply _ i).symm
  have hfs : ∀ (z : SurgParam M pMap hp) (e : Fin 4),
      faceSign (surgSgnParam hp z) ((sortPerm (surgRaw_inj hp z)).symm e) =
        ((M.sgn z.1.1 == faceSign ((lensMan _ (hp z.1.1 z.1.2)).sgn z.2.1) e) ==
          (permSignR ℤ (sortPerm ((surgRaw_inj hp z).comp
            (Fin.strictMono_succAbove e).injective)) == 1)) := fun z e => by
    have h2 := (sortTuple_face3 (surgRaw_inj hp z) e).2
    have hbc : ∀ u v w1 w2 w3 w4 : Bool, (w1 == w2) = (w3 == w4) →
        (((u == v) == w1) == w2) = ((u == (v == w4)) == w3) := by
      intro u v w1 w2 w3 w4 h
      cases u <;> cases v <;> cases w1 <;> cases w2 <;> cases w3 <;> cases w4 <;> cases h <;> rfl
    exact hbc _ _ _ _ _ _ h2
  have hspq : ∀ {w₁ w₂ : Fin 3 → SurgV M pMap hp} (h₁ : Function.Injective w₁)
      (h₂ : Function.Injective w₂), w₁ = w₂ →
      (permSignR ℤ (sortPerm h₁) == 1) = (permSignR ℤ (sortPerm h₂) == 1) := by
    rintro _ _ _ _ rfl; rfl
  have haux : ∀ (lpF : ∀ t : {t // t ∈ M.tets}, (Fin 4 → LensV (pMap t.1)) × Fin 4 →
        (Fin 4 → LensV (pMap t.1)) × Fin 4)
      (hlpM : ∀ (t : {t // t ∈ M.tets}) (q : Fin 4 → LensV (pMap t.1)) (e : Fin 4),
        q ∈ wpTets (hp t.1 t.2) → (lpF t (q, e)).1 ≠ sig0 (hp t.1 t.2) →
        (lpF t (q, e)).1 ∈ wpTets (hp t.1 t.2)) (hlp0 : ∀ (t : {t // t ∈ M.tets}) (e : Fin 4),
        (lpF t (sig0 (hp t.1 t.2), e)).1 ∈ wpTets (hp t.1 t.2))
      (lSgn : ∀ t : {t // t ∈ M.tets}, (Fin 4 → LensV (pMap t.1)) → Bool)
      (_ : ∀ (t : {t // t ∈ M.tets}) (q : Fin 4 → LensV (pMap t.1)),
        (lensMan _ (hp t.1 t.2)).sgn q = lSgn t q)
      (_ : ∀ (t : {t // t ∈ M.tets}) (q : Fin 4 → LensV (pMap t.1)) (e : Fin 4),
        q ∈ wpTets (hp t.1 t.2) → face3 (lpF t (q, e)).1 (lpF t (q, e)).2 = face3 q e)
      (_ : ∀ (t : {t // t ∈ M.tets}) (e : Fin 4),
        face3 (lpF t (sig0 (hp t.1 t.2), e)).1 (lpF t (sig0 (hp t.1 t.2), e)).2 =
          face3 (sig0 (hp t.1 t.2)) e)
      (_ : ∀ (t : {t // t ∈ M.tets}) (q : Fin 4 → LensV (pMap t.1)) (e : Fin 4),
        q ∈ wpTets (hp t.1 t.2) →
        faceSign (lSgn t (lpF t (q, e)).1) (lpF t (q, e)).2 = !(faceSign (lSgn t q) e))
      (_ : ∀ (t : {t // t ∈ M.tets}) (e : Fin 4), faceSign (lSgn t (lpF t (sig0 (hp t.1 t.2), e)).1)
          (lpF t (sig0 (hp t.1 t.2), e)).2 = !(e.1 % 2 == 0))
      (_ : ∀ t : {t // t ∈ M.tets}, lSgn t (sig0 (hp t.1 t.2)) = true),
      faceSign (surgSgnParam hp (surgStepPair hp lpF hlpM hlp0 (x, i)).1)
        (surgStepPair hp lpF hlpM hlp0 (x, i)).2 = !(faceSign (surgSgnParam hp x) i) := by
    intro lpF hlpM hlp0 lSgn hSe hF hF0 hS hS0 hsigS
    have hstp : surgStepPair hp lpF hlpM hlp0 (x, i) = surgStepAux hp lpF hlpM hlp0 x d := rfl
    rw [hstp]; unfold surgStepAux; dsimp only
    by_cases hsig : (lpF x.1 (x.2.1, d)).1 = sig0 (hp x.1.1 x.1.2)
    · rw [dif_pos hsig]; dsimp only
      let d0 := (lpF x.1 (x.2.1, d)).2
      let mp := M.partner (x.1.1, d0)
      let t' : {t // t ∈ M.tets} := ⟨mp.1, M.partner_mem (x.1.1, d0) x.1.2⟩
      let cp := lpF t' (sig0 (hp t'.1 t'.2), mp.2)
      let x' : SurgParam M pMap hp := ⟨t', ⟨cp.1, hlp0 t' mp.2⟩⟩
      have hfe1 : ((surgEmb hp x'.1 ∘ x'.2.1) ∘ cp.2.succAbove) =
          ((surgEmb hp x.1 ∘ x.2.1) ∘ d.succAbove) := by
        funext a
        have h1 := congrFun (hF0 t' mp.2) a
        have h2 := congrFun (hF x.1 x.2.1 d x.2.2) a; rw [hsig] at h2
        dsimp only [face3, Function.comp_apply] at h1 h2 ⊢
        rw [show x'.2.1 (cp.2.succAbove a) = _ from h1, ← h2, surgEmb_sig0, surgEmb_sig0]
        exact congrArg (fun v => (⟨Sum.inl v⟩ : SurgV M pMap hp))
          (congrFun (M.partner_face (x.1.1, d0) x.1.2) a)
      rw [hfs x' cp.2, hi_eq, hfs x d, hSe t' cp.1, hSe x.1 x.2.1,
        hspq ((surgRaw_inj hp x').comp (Fin.strictMono_succAbove cp.2).injective)
          ((surgRaw_inj hp x).comp (Fin.strictMono_succAbove d).injective) hfe1, hS0 t' mp.2]
      have hl1 := hS x.1 x.2.1 d x.2.2; rw [hsig, hsigS x.1] at hl1
      have hms := M.partner_sgn (x.1.1, d0) x.1.2; dsimp only [faceSign] at hl1 hms ⊢
      have hbf : ∀ u v sx w1 w2 d2 p : Bool, (true == w2) = !(sx == d2) →
          (u == w1) = !(v == w2) → ((u == !w1) == p) = !((v == (sx == d2)) == p) := by
        intro u v sx w1 w2 d2 p h1 h2
        cases w2 <;> cases sx <;> cases d2 <;> cases u <;> cases v <;> cases w1 <;> cases p <;>
          first | rfl | exact Bool.noConfusion h1 | exact Bool.noConfusion h2
      exact hbf _ _ _ _ _ _ _ hl1 hms
    · rw [dif_neg hsig]; dsimp only
      let lp := lpF x.1 (x.2.1, d)
      let x' : SurgParam M pMap hp := ⟨x.1, ⟨lp.1, hlpM x.1 x.2.1 d x.2.2 hsig⟩⟩
      rw [hfs x' lp.2, hi_eq, hfs x d, hSe x.1 lp.1, hSe x.1 x.2.1,
        hspq ((surgRaw_inj hp x').comp (Fin.strictMono_succAbove lp.2).injective)
          ((surgRaw_inj hp x).comp (Fin.strictMono_succAbove d).injective)
          (funext fun a => congrArg (surgEmb hp x.1) (congrFun (hF x.1 x.2.1 d x.2.2) a)),
        hS x.1 x.2.1 d x.2.2]
      have hb2 : ∀ u fs ps : Bool, ((u == !fs) == ps) = !((u == fs) == ps) := by
        intro u fs ps; cases u <;> cases fs <;> cases ps <;> rfl
      exact hb2 _ _ _
  exact haux (surgLpF hp) (surgLpM hp) (surgLp0 hp)
    (fun t => (lensMan (pMap t.1) (hp t.1 t.2)).sgn) (fun _ _ => rfl)
    (surgLpFace hp) (surgLpFace0 hp) (fun t q e hq =>
      (lensMan (pMap t.1) (hp t.1 t.2)).partner_sgn (q, e) (Finset.mem_erase.mp hq).2)
    (fun t e => by
      have h := (lensMan (pMap t.1) (hp t.1 t.2)).partner_sgn
        (sig0 (hp t.1 t.2), e) (sig0_mem (hp t.1 t.2))
      have hs0 := sig0_sgn (hp t.1 t.2)
      have hb0 : ∀ a s b : Bool, a = !(s == b) → s = true → a = !b := by
        intro a s b h1 h2; cases a <;> cases s <;> cases b <;> cases h1 <;> cases h2 <;> rfl
      exact hb0 _ _ _ h hs0)
    (fun t => sig0_sgn (hp t.1 t.2))
private lemma surgMan_dual_conn {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (s₁ : Fin 4 → SurgV M pMap hp) (hs₁ : s₁ ∈ Finset.univ.image (surgTet hp))
    (s₂ : Fin 4 → SurgV M pMap hp) (hs₂ : s₂ ∈ Finset.univ.image (surgTet hp)) :
    Relation.ReflTransGen (fun a b => a ∈ Finset.univ.image (surgTet hp) ∧
      ∃ i : Fin 4, (surgPartnerFn hp (surgParamPartner hp) (a, i)).1 = b) s₁ s₂ := by
  let rel (a b : Fin 4 → SurgV M pMap hp) : Prop := a ∈ Finset.univ.image (surgTet hp) ∧
      ∃ i : Fin 4, (surgPartnerFn hp (surgParamPartner hp) (a, i)).1 = b
  have hstep : ∀ (x : SurgParam M pMap hp) (i : Fin 4),
      rel (surgTet hp x) (surgTet hp (surgParamPartner hp (x, i)).1) := fun x i => by
    refine ⟨mem_image_of_mem _ (mem_univ x), i, ?_⟩
    have hex : ∃ z, surgTet hp x = surgTet hp z := ⟨x, rfl⟩
    unfold surgPartnerFn; rw [dif_pos hex, surgTet_inj hp (Classical.choose_spec hex).symm]
  have hsame : ∀ (t : {t // t ∈ M.tets}) (q₁ q₂ : {q // q ∈ wpTets (hp t.1 t.2)}),
      Relation.ReflTransGen rel (surgTet hp ⟨t, q₁⟩) (surgTet hp ⟨t, q₂⟩) := by
    intro t ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
    rcases mem_image.mp (Finset.mem_erase.mp hq₁).2 with ⟨a₁, ha1u, rfl⟩
    rcases mem_image.mp (Finset.mem_erase.mp hq₂).2 with ⟨a₂, ha2u, rfl⟩
    have hn1 : a₁ ≠ sig0Param (hp t.1 t.2) := fun h =>
      (Finset.mem_erase.mp hq₁).1 (by rw [h]; rfl)
    have hn2 : a₂ ≠ sig0Param (hp t.1 t.2) := fun h =>
      (Finset.mem_erase.mp hq₂).1 (by rw [h]; rfl)
    have hmem_of : ∀ a : LensParam (pMap t.1), a ≠ sig0Param (hp t.1 t.2) →
        lensTet (hp t.1 t.2) a.1 a.2.1 a.2.2 ∈ wpTets (hp t.1 t.2) := fun a ha =>
      Finset.mem_erase.mpr ⟨fun h => ha (lensTet_inj (hp t.1 t.2) h),
        mem_image_of_mem (fun r : LensParam _ => lensTet _ r.1 r.2.1 r.2.2)
          (mem_univ a)⟩
    have hpath := wp_param_dual_conn (hp t.1 t.2) a₁ a₂ hn1 hn2
    clear ha1u ha2u hn1 hn2; revert hq₂
    induction hpath with
    | refl => intro _; exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      intro _
      rcases hst with ⟨ha, hb, d, rfl⟩
      let xa : SurgParam M pMap hp := ⟨t, ⟨_, hmem_of _ ha⟩⟩
      let i := (sortPerm (surgRaw_inj hp xa)).symm d; refine (ih (hmem_of _ ha)).tail ?_
      have hst' := hstep xa i
      have heq_p : (surgParamPartner hp (xa, i)).1 = ⟨t, ⟨_, hmem_of _ hb⟩⟩ := by
        dsimp only [surgParamPartner, surgStepPair, surgStepAux, surgLpF, i]
        rw [Equiv.apply_symm_apply]
        have hlp : lensPartner (hp t.1 t.2) (xa.2.1, d) =
            (lensTet (hp t.1 t.2) (lensParamPartner (hp t.1 t.2) (_, d)).1.1
              (lensParamPartner (hp t.1 t.2) (_, d)).1.2.1
              (lensParamPartner (hp t.1 t.2) (_, d)).1.2.2,
              (lensParamPartner (hp t.1 t.2) (_, d)).2) :=
          lensMan_partner (hp t.1 t.2) _ d
        have hns : (lensPartner (hp t.1 t.2) (xa.2.1, d)).1 ≠ sig0 (hp t.1 t.2) := by
          rw [hlp]; exact fun h => hb (lensTet_inj (hp t.1 t.2) h)
        have hfst : ∀ (lpF : ∀ s : {s // s ∈ M.tets},
              (Fin 4 → LensV (pMap s.1)) × Fin 4 → (Fin 4 → LensV (pMap s.1)) × Fin 4) hM h0
            (h : (lpF xa.1 (xa.2.1, d)).1 ≠ sig0 (hp xa.1.1 xa.1.2))
            (q' : {q // q ∈ wpTets (hp t.1 t.2)}), (lpF t (xa.2.1, d)).1 = q'.1 →
            (surgStepAux hp lpF hM h0 xa d).1 = ⟨t, q'⟩ := by
          intro lpF hM h0 h q' he; unfold surgStepAux; rw [dif_neg h]
          exact congrArg (fun q => (⟨t, q⟩ : SurgParam M pMap hp)) (Subtype.ext he)
        exact hfst (surgLpF hp) (surgLpM hp) (surgLp0 hp) hns _ (congrArg Prod.fst hlp)
      rwa [heq_p] at hst'
  let baseQ (t : {t // t ∈ M.tets}) : SurgParam M pMap hp :=
    ⟨t, ⟨_, wp_partner_sig0_mem (hp t.1 t.2) 0⟩⟩
  have hMconn : ∀ t₁ t₂ : {t // t ∈ M.tets},
      Relation.ReflTransGen rel (surgTet hp (baseQ t₁)) (surgTet hp (baseQ t₂)) := by
    intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    have hpM := M.dual_conn t₁ ht₁ t₂ ht₂
    revert ht₁ ht₂
    induction hpM with
    | refl => intros; exact Relation.ReflTransGen.refl
    | @tail ta _ _ hst ih =>
      intro ht₁ ht₂; rcases hst with ⟨ha, d0, rfl⟩
      let cp1 := lensPartner (hp ta ha) (sig0 (hp ta ha), d0)
      let x1 : SurgParam M pMap hp := ⟨⟨ta, ha⟩, ⟨cp1.1, wp_partner_sig0_mem (hp ta ha) d0⟩⟩
      let i1 := (sortPerm (surgRaw_inj hp x1)).symm cp1.2
      have hcross : (surgParamPartner hp (x1, i1)).1 = ⟨⟨(M.partner (ta, d0)).1, ht₂⟩,
            ⟨_, wp_partner_sig0_mem (hp _ ht₂) (M.partner (ta, d0)).2⟩⟩ := by
        dsimp only [surgParamPartner, surgStepPair, i1]; rw [Equiv.apply_symm_apply]
        have hinv : lensPartner (hp ta ha) (cp1.1, cp1.2) = (sig0 (hp ta ha), d0) :=
          lensPartner_inv (hp ta ha) (sig0 (hp ta ha), d0) (sig0_mem _)
        have hfst0 : ∀ (lpF : ∀ s : {s // s ∈ M.tets},
              (Fin 4 → LensV (pMap s.1)) × Fin 4 → (Fin 4 → LensV (pMap s.1)) × Fin 4) hM h0,
            (lpF x1.1 (x1.2.1, cp1.2)).1 = sig0 (hp x1.1.1 x1.1.2) →
            (lpF x1.1 (x1.2.1, cp1.2)).2 = d0 →
            (surgStepAux hp lpF hM h0 x1 cp1.2).1 = ⟨⟨(M.partner (ta, d0)).1, ht₂⟩,
              ⟨(lpF ⟨(M.partner (ta, d0)).1, ht₂⟩ (sig0 (hp _ ht₂), (M.partner (ta, d0)).2)).1,
                h0 ⟨(M.partner (ta, d0)).1, ht₂⟩ (M.partner (ta, d0)).2⟩⟩ := by
          intro lpF hM h0 hs he; unfold surgStepAux; rw [dif_pos hs]; dsimp only
          have hmk : ∀ (e : Fin 4) (ht' : (M.partner (ta, e)).1 ∈ M.tets), e = d0 →
              (⟨⟨(M.partner (ta, e)).1, ht'⟩,
                ⟨(lpF ⟨(M.partner (ta, e)).1, ht'⟩ (sig0 (hp _ ht'), (M.partner (ta, e)).2)).1,
                  h0 ⟨(M.partner (ta, e)).1, ht'⟩ (M.partner (ta, e)).2⟩⟩ : SurgParam M pMap hp) =
              ⟨⟨(M.partner (ta, d0)).1, ht₂⟩,
                ⟨(lpF ⟨(M.partner (ta, d0)).1, ht₂⟩ (sig0 (hp _ ht₂), (M.partner (ta, d0)).2)).1,
                  h0 ⟨(M.partner (ta, d0)).1, ht₂⟩ (M.partner (ta, d0)).2⟩⟩ := by
            rintro _ _ rfl; rfl
          exact hmk _ _ he
        exact hfst0 (surgLpF hp) (surgLpM hp) (surgLp0 hp)
          (congrArg Prod.fst hinv) (congrArg Prod.snd hinv)
      exact ((ih ht₁ ha).trans (hsame ⟨_, ha⟩ _ x1.2)).trans
        ((Relation.ReflTransGen.single (hcross ▸ hstep x1 i1)).trans
          (hsame ⟨_, ht₂⟩ _ _))
  rcases mem_image.mp hs₁ with ⟨x₁, _, rfl⟩
  rcases mem_image.mp hs₂ with ⟨x₂, _, rfl⟩
  exact (hsame x₁.1 x₁.2 (baseQ x₁.1).2).trans
    ((hMconn x₁.1 x₂.1).trans (hsame x₂.1 (baseQ x₂.1).2 x₂.2))
private noncomputable def surgMan {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V)
    (pMap : (Fin 4 → V) → ℕ) (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) :
    PMan3 (SurgV M pMap hp) where
  tets := Finset.univ.image (surgTet hp)
  sgn s := if h : ∃ x : SurgParam M pMap hp, s = surgTet hp x then
      surgSgnParam hp (Classical.choose h) else true
  nonempty := by
    rcases M.nonempty with ⟨t, ht⟩
    exact ⟨surgTet hp ⟨⟨t, ht⟩, ⟨_, wp_partner_sig0_mem (hp t ht) 0⟩⟩,
      mem_image_of_mem _ (mem_univ _)⟩
  mono s hs := by
    rcases mem_image.mp hs with ⟨x, _, rfl⟩; exact sortTuple_strictMono (surgRaw_inj hp x)
  partner := surgPartnerFn hp (surgParamPartner hp)
  partner_mem si hsi := by
    rcases mem_image.mp hsi with ⟨x, _, hx⟩
    have hex : ∃ x', si.1 = surgTet hp x' := ⟨x, hx.symm⟩
    simp only [surgPartnerFn, dif_pos hex]; exact mem_image_of_mem _ (mem_univ _)
  partner_inv := surgPartnerFn_inv hp (surgParamPartner hp)
    (surgStepAux_inv hp (surgLpF hp) (surgLpM hp) (surgLp0 hp) (surgLpI hp) (surgLpI0 hp))
  partner_face := surgPartnerFn_face hp (surgParamPartner hp)
    (surgStepAux_face hp (surgLpF hp) (surgLpM hp) (surgLp0 hp) (surgLpFace hp) (surgLpFace0 hp))
  partner_unique := surgMan_partner_unique hp
  partner_sgn := surgMan_partner_sgn hp
  dual_conn := surgMan_dual_conn hp

/-! #### Simplicial pinch, zero-extended cocycles, `H^1` of surgery, and subdivision -/
private def surgSimp {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) (v : SurgV M pMap hp) : V :=
  match v.val with
  | Sum.inl a => a
  | Sum.inr tu => tu.1.1 0
private lemma surgSimp_inl {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) (a : V) :
    surgSimp hp ⟨Sum.inl a⟩ = a := rfl
private lemma surgSimp_emb_mem {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (t : {t // t ∈ M.tets}) (u : LensV (pMap t.1)) :
    surgSimp hp (surgEmb hp t u) ∈ Finset.univ.image t.1 := by
  by_cases h : u ∈ Finset.univ.image (sig0 (hp t.1 t.2))
  · rcases mem_image.mp h with ⟨d, _, rfl⟩; rw [surgEmb_sig0, surgSimp_inl]
    exact mem_image_of_mem t.1 (mem_univ d)
  · simp only [surgEmb, dif_neg h, surgSimp]; exact mem_image_of_mem t.1 (mem_univ 0)
private lemma surgSimp_isSimplicial {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) :
    IsSimplicial (surgMan M pMap hp) M (surgSimp hp) := by
  rintro s ⟨tet, htet, hsub⟩
  rcases mem_image.mp htet with ⟨x, _, rfl⟩; refine ⟨x.1.1, x.1.2, fun a ha => ?_⟩
  rcases mem_image.mp ha with ⟨v, hv, rfl⟩
  have hmem : v ∈ Finset.univ.image (surgEmb hp x.1 ∘ x.2.1) := by
    rw [← sortTuple_image (surgRaw_inj hp x)]; exact hsub hv
  rcases mem_image.mp hmem with ⟨r, _, rfl⟩; exact surgSimp_emb_mem hp x.1 (x.2.1 r)
private lemma isSurgSimplex_emb {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (t : {t // t ∈ M.tets}) {s : Finset (LensV (pMap t.1))} (hs : isWpSimplex (hp t.1 t.2) s) :
    isSimplex (surgMan M pMap hp) (s.image (surgEmb hp t)) := by
  rcases hs with ⟨q, hq, hsq⟩
  let x : SurgParam M pMap hp := ⟨t, ⟨q, hq⟩⟩
  refine ⟨surgTet hp x, mem_image_of_mem _ (mem_univ x), ?_⟩
  dsimp only [surgTet]; rw [sortTuple_image (surgRaw_inj hp x)]; intro v hv
  rcases mem_image.mp hv with ⟨u, hu, rfl⟩
  rcases mem_image.mp (hsq hu) with ⟨r, _, rfl⟩
  exact mem_image_of_mem (surgEmb hp t ∘ q) (mem_univ r)
private lemma isSurgSimplex_inl {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    {s : Finset V} (hs : isSimplex M s) (hcard : s.card ≤ 3) :
    isSimplex (surgMan M pMap hp) (s.image fun a => (⟨Sum.inl a⟩ : SurgV M pMap hp)) := by
  rcases hs with ⟨t, ht, hst⟩
  let sp : Finset (LensV (pMap t)) :=
    (Finset.univ.filter fun d : Fin 4 => t d ∈ s).image (sig0 (hp t ht))
  have hsp_sub : sp ⊆ Finset.univ.image (sig0 (hp t ht)) :=
    Finset.image_subset_image (Finset.filter_subset _ _)
  have hsp_card : sp.card ≤ 3 := by
    refine le_trans Finset.card_image_le ?_
    have hle : (Finset.univ.filter fun d : Fin 4 => t d ∈ s).card ≤ s.card := by
      have him : ((Finset.univ.filter fun d : Fin 4 => t d ∈ s).image t) ⊆ s := by
        intro a ha; rcases mem_image.mp ha with ⟨d, hd, rfl⟩
        exact (mem_filter.mp hd).2
      rw [← Finset.card_image_of_injective _ (M.mono t ht).injective]; exact Finset.card_le_card him
    exact le_trans hle hcard
  have hwp : isWpSimplex (hp t ht) sp :=
    isWpSimplex_of_card_le_three (hp t ht) ⟨sig0 (hp t ht), sig0_mem (hp t ht), hsp_sub⟩ hsp_card
  refine isSimplex_mono (isSurgSimplex_emb hp ⟨t, ht⟩ hwp) fun v hv => ?_
  rcases mem_image.mp hv with ⟨a, ha, rfl⟩
  rcases mem_image.mp (hst ha) with ⟨d, _, rfl⟩; rw [← surgEmb_sig0 hp ⟨t, ht⟩ d]
  exact mem_image_of_mem _ (mem_image_of_mem _ (mem_filter.mpr
    ⟨mem_univ d, ha⟩))
private lemma surgTuple_lift {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) {m : ℕ}
    {w : Fin m → SurgV M pMap hp} (hw : isSimplex (surgMan M pMap hp) (Finset.univ.image w)) :
    ∃ (x : SurgParam M pMap hp) (v : Fin m → LensV (pMap x.1.1)),
      (∀ i, v i ∈ Finset.univ.image x.2.1) ∧ w = surgEmb hp x.1 ∘ v := by
  rcases hw with ⟨tet, htet, hsub⟩; rcases mem_image.mp htet with ⟨x, _, rfl⟩
  dsimp only [surgTet] at hsub; rw [sortTuple_image (surgRaw_inj hp x)] at hsub
  have hex : ∀ i : Fin m, ∃ r : Fin 4, surgEmb hp x.1 (x.2.1 r) = w i := fun i => by
    rcases mem_image.mp (hsub (mem_image_of_mem w (mem_univ i)))
      with ⟨r, _, hr⟩
    exact ⟨r, hr⟩
  refine ⟨x, fun i => x.2.1 (Classical.choose (hex i)),
    fun i => mem_image_of_mem _ (mem_univ _),
    funext fun i => (Classical.choose_spec (hex i)).symm⟩
private lemma surgMan_sgn {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) (x : SurgParam M pMap hp) :
    (surgMan M pMap hp).sgn (surgTet hp x) = surgSgnParam hp x := by
  have hex : ∃ y : SurgParam M pMap hp, surgTet hp x = surgTet hp y := ⟨x, rfl⟩
  change (if h : ∃ y, surgTet hp x = surgTet hp y then
    surgSgnParam hp (Classical.choose h) else true) = surgSgnParam hp x
  rw [dif_pos hex, surgTet_inj hp (Classical.choose_spec hex).symm]
private lemma boolSgn_permSign {R : Type} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    boolSgn R (permSignR ℤ σ == 1) = permSignR R σ := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [boolSgn, permSignR, h]
private lemma permSignR_mul_self {R : Type} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permSignR R σ * permSignR R σ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [permSignR, h]
private lemma boolSgn_surgSgnParam {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    {M : PMan3 V} {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (x : SurgParam M pMap hp) :
    boolSgn R (surgSgnParam hp x) =
      boolSgn R (M.sgn x.1.1) * boolSgn R ((lensMan _ (hp x.1.1 x.1.2)).sgn x.2.1) *
        permSignR R (sortPerm (surgRaw_inj hp x)) := by
  simp only [surgSgnParam, boolSgn_bne, boolSgn_permSign]
private lemma eval3_surgMan_eq {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    {M : PMan3 V} {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (u : Cochain (SurgV M pMap hp) 3 R) :
    eval3 (surgMan M pMap hp) u =
      ∑ x : SurgParam M pMap hp, boolSgn R (surgSgnParam hp x) * u (surgTet hp x) := by
  change ∑ s ∈ Finset.univ.image (surgTet hp), boolSgn R ((surgMan M pMap hp).sgn s) * u s = _
  rw [Finset.sum_image fun _ _ _ _ h => surgTet_inj hp h]
  exact Finset.sum_congr rfl fun x _ => by rw [surgMan_sgn]
private noncomputable def insPerm0 (j : Fin 4) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (Fin.cases j j.succAbove)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b => by
      refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
      · exact fun _ => rfl
      · exact fun h' => absurd h'.symm (Fin.succAbove_ne j b')
      · exact fun h' => absurd h' (Fin.succAbove_ne j a')
      · exact fun h' => congrArg Fin.succ (Fin.succAbove_right_injective h'), rfl⟩)
private lemma permSignR_insPerm0 (R : Type) [CommRing R] (j : Fin 4) :
    permSignR R (insPerm0 j) = (-1 : R) ^ (j : ℕ) := by
  have s01 : permSignR R (Equiv.swap (0 : Fin 4) 1) = -1 := permSignR_swap R (fun h => by cases h)
  have s12 : permSignR R (Equiv.swap (1 : Fin 4) 2) = -1 := permSignR_swap R (fun h => by cases h)
  have s23 : permSignR R (Equiv.swap (2 : Fin 4) 3) = -1 := permSignR_swap R (fun h => by cases h)
  fin_cases j
  · change permSignR R (insPerm0 0) = (-1 : R) ^ 0
    rw [show insPerm0 0 = 1 from Equiv.ext fun x => by fin_cases x <;> rfl, permSignR_one]; ring
  · change permSignR R (insPerm0 1) = (-1 : R) ^ 1
    rw [show insPerm0 1 = Equiv.swap 0 1 from Equiv.ext fun x => by fin_cases x <;> rfl, s01]
    ring
  · change permSignR R (insPerm0 2) = (-1 : R) ^ 2
    rw [show insPerm0 2 = Equiv.swap 1 2 * Equiv.swap 0 1 from
      Equiv.ext fun x => by fin_cases x <;> rfl, permSignR_mul, s12, s01]; ring
  · change permSignR R (insPerm0 3) = (-1 : R) ^ 3
    rw [show insPerm0 3 = Equiv.swap 2 3 * (Equiv.swap 1 2 * Equiv.swap 0 1) from
      Equiv.ext fun x => by fin_cases x <;> rfl, permSignR_mul, permSignR_mul, s23, s12, s01]
    ring
private lemma eval3_surgSimp_zero {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    {M : PMan3 V} {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (u : Cochain V 3 R) (t : {t // t ∈ M.tets})
    (q : {q : Fin 4 → LensV (pMap t.1) // q ∈ wpTets (hp t.1 t.2)})
    (hms0 : StrictMono (sig0 (hp t.1 t.2))) (hmq : StrictMono q.1)
    (hnof : ∀ j : Fin 4, sig0 (hp t.1 t.2) ∘ (0 : Fin 4).succAbove ≠ q.1 ∘ j.succAbove) :
    boolSgn R (surgSgnParam hp ⟨t, q⟩) *
      pullback (surgSimp hp) (altCochain u) (surgTet hp ⟨t, q⟩) = 0 := by
  let s0 := sig0 (hp t.1 t.2)
  let x : SurgParam M pMap hp := ⟨t, q⟩
  let g : Fin 4 → V := surgSimp hp ∘ surgEmb hp t ∘ q.1
  have hnot_inj : ¬ Function.Injective g := fun hinj => by
    have him : Finset.univ.image g = Finset.univ.image t.1 := Finset.eq_of_subset_of_card_le
      (fun a ha => by
        rcases mem_image.mp ha with ⟨r, _, rfl⟩; exact surgSimp_emb_mem hp t (q.1 r))
      (by rw [Finset.card_image_of_injective _ hinj,
        Finset.card_image_of_injective _ (M.mono t.1 t.2).injective])
    have hmem_s0 : ∀ a : Fin 3, s0 a.succ ∈ Finset.univ.image q.1 := fun a => by
      rcases mem_image.mp (him ▸ mem_image_of_mem t.1 (mem_univ a.succ))
        with ⟨r, _, hr⟩
      by_cases hm : q.1 r ∈ Finset.univ.image s0
      · rcases mem_image.mp hm with ⟨d, _, hd⟩
        change surgSimp hp (surgEmb hp t (q.1 r)) = t.1 a.succ at hr
        rw [← hd, surgEmb_sig0, surgSimp_inl] at hr
        rw [← (M.mono t.1 t.2).injective hr, hd]
        exact mem_image_of_mem q.1 (mem_univ r)
      · dsimp only [g, Function.comp_apply] at hr; unfold surgEmb at hr; rw [dif_neg hm] at hr
        exact absurd ((M.mono t.1 t.2).injective hr) (Fin.succ_ne_zero a).symm
    rcases surgTet_has_inr hp x with ⟨j, hj⟩
    have hm1 : StrictMono (s0 ∘ (0 : Fin 4).succAbove) := hms0.comp (Fin.strictMono_succAbove _)
    have hm2 : StrictMono (q.1 ∘ j.succAbove) := hmq.comp (Fin.strictMono_succAbove _)
    refine hnof j (strictMono_eq_of_image_eq hm1 hm2 (Finset.eq_of_subset_of_card_le
      (fun w hw => ?_) (by rw [Finset.card_image_of_injective _ hm1.injective,
        Finset.card_image_of_injective _ hm2.injective])))
    rcases mem_image.mp hw with ⟨a, _, rfl⟩
    rcases mem_image.mp (hmem_s0 a) with ⟨r, _, hr⟩
    have hrj : r ≠ j := fun he => hj (he ▸ hr ▸ mem_image_of_mem s0 (mem_univ _))
    rcases Fin.exists_succAbove_eq hrj with ⟨b, rfl⟩
    change s0 a.succ ∈ _; rw [← hr]; exact mem_image_of_mem (q.1 ∘ j.succAbove) (mem_univ b)
  have hnot2 : ¬ Function.Injective (surgSimp hp ∘ surgTet hp x) := fun hi => hnot_inj (by
    have he : g = (surgSimp hp ∘ surgTet hp x) ∘ (sortPerm (surgRaw_inj hp x)).symm := by
      funext r; dsimp only [Function.comp_apply, surgTet]
      rw [sortTuple_eq (surgRaw_inj hp x), Equiv.apply_symm_apply]; rfl
    rw [he]; exact hi.comp (Equiv.injective _))
  exact (congrArg (boolSgn R (surgSgnParam hp x) * ·) (altCochain_not_inj u hnot2)).trans
    (mul_zero _)
private lemma eval3_surgSimp {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    {M : PMan3 V} {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    {u : Cochain V 3 R} (hu : IsCocycle M u) :
    eval3 (surgMan M pMap hp) (pullback (surgSimp hp) u) = -eval3 M u := by
  have hcb := pullback_isCobound3 (surgSimp_isSimplicial hp) (isCobound3_sub_alt hu)
  rw [show eval3 (surgMan M pMap hp) (pullback (surgSimp hp) u) =
      eval3 (surgMan M pMap hp) (pullback (surgSimp hp) (altCochain u)) from
    eval3_eq_of_isCobound3 hcb,
    eval3_surgMan_eq, Fintype.sum_sigma]
  change _ = -∑ t ∈ M.tets, boolSgn R (M.sgn t) * u t
  rw [← Finset.sum_neg_distrib, ← Finset.sum_attach M.tets]
  refine Fintype.sum_congr _ _ fun t => ?_
  let s0 := sig0 (hp t.1 t.2)
  let q0 : {q : Fin 4 → LensV (pMap t.1) // q ∈ wpTets (hp t.1 t.2)} :=
    ⟨(lensPartner (hp t.1 t.2) (s0, 0)).1, wp_partner_sig0_mem (hp t.1 t.2) 0⟩
  rw [Fintype.sum_eq_single q0]
  · have hmain : ∀ (cp1 : Fin 4 → LensV (pMap t.1)) (cp2 : Fin 4) (sb : Bool)
        (hm : cp1 ∈ wpTets (hp t.1 t.2)), (lensMan (pMap t.1) (hp t.1 t.2)).sgn cp1 = sb →
        cp1 cp2 ∉ Finset.univ.image s0 →
        cp1 ∘ cp2.succAbove = s0 ∘ (0 : Fin 4).succAbove → faceSign sb cp2 = !(faceSign true 0) →
        boolSgn R (surgSgnParam hp ⟨t, ⟨cp1, hm⟩⟩) *
          pullback (surgSimp hp) (altCochain u) (surgTet hp ⟨t, ⟨cp1, hm⟩⟩) =
        -(boolSgn R (M.sgn t.1) * u t.1) := by
      intro cp1 cp2 sb hm hsb hnot hface hsgn_r
      let x0 : SurgParam M pMap hp := ⟨t, ⟨cp1, hm⟩⟩
      let σ := sortPerm (surgRaw_inj hp x0)
      let g : Fin 4 → V := surgSimp hp ∘ surgEmb hp t ∘ cp1
      have htet : pullback (surgSimp hp) (altCochain u) (surgTet hp x0) =
          permSignR R σ * altCochain u g := by
        have he : surgSimp hp ∘ surgTet hp x0 = g ∘ σ := by
          funext i; dsimp only [Function.comp_apply, surgTet]
          rw [sortTuple_eq (surgRaw_inj hp x0)]; rfl
        change altCochain u (surgSimp hp ∘ surgTet hp x0) = _; rw [he, altCochain_comp_perm]
      have hg_comp : g ∘ insPerm0 cp2 = t.1 := by
        funext r; refine Fin.cases ?_ (fun a => ?_) r
        · change surgSimp hp (surgEmb hp t (cp1 cp2)) = t.1 0
          unfold surgEmb; rw [dif_neg hnot]; rfl
        · change surgSimp hp (surgEmb hp t (cp1 (cp2.succAbove a))) = t.1 a.succ
          have hfa := congrFun hface a; dsimp only [Function.comp_apply, s0] at hfa
          rw [hfa, surgEmb_sig0, surgSimp_inl]; rfl
      have halt_g : altCochain u g = (-1 : R) ^ (cp2 : ℕ) * u t.1 := by
        have h1 : altCochain u t.1 = permSignR R (insPerm0 cp2) * altCochain u g := by
          rw [← hg_comp, altCochain_comp_perm]
        rw [altCochain_strictMono u (M.mono t.1 t.2)] at h1
        calc altCochain u g
            = permSignR R (insPerm0 cp2) * (permSignR R (insPerm0 cp2) * altCochain u g) := by
              rw [← mul_assoc, permSignR_mul_self, one_mul]
          _ = (-1 : R) ^ (cp2 : ℕ) * u t.1 := by rw [← h1, permSignR_insPerm0]
      have hj2 : ((-1 : R) ^ (cp2 : ℕ)) * ((-1 : R) ^ (cp2 : ℕ)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hsgn_cp : boolSgn R sb = -((-1 : R) ^ (cp2 : ℕ)) := by
        have hs := congrArg (boolSgn R) hsgn_r
        rw [boolSgn_not, faceSign_to_ring, faceSign_to_ring] at hs
        have h0 : boolSgn R true * (-1 : R) ^ ((0 : Fin 4) : ℕ) = 1 := by simp [boolSgn]
        rw [h0] at hs
        calc boolSgn R sb = boolSgn R sb * (((-1 : R) ^ (cp2 : ℕ)) * ((-1 : R) ^ (cp2 : ℕ))) := by
              rw [hj2, mul_one]
          _ = (boolSgn R sb * (-1 : R) ^ (cp2 : ℕ)) * (-1 : R) ^ (cp2 : ℕ) := by ring
          _ = -((-1 : R) ^ (cp2 : ℕ)) := by rw [hs]; ring
      rw [boolSgn_surgSgnParam]; dsimp only; rw [hsb, htet, halt_g, hsgn_cp]
      have hσ2 : permSignR R σ * permSignR R σ = 1 := permSignR_mul_self σ
      calc _ = -(boolSgn R (M.sgn t.1) * u t.1) *
              (((-1 : R) ^ (cp2 : ℕ) * (-1 : R) ^ (cp2 : ℕ)) *
                (permSignR R σ * permSignR R σ)) := by ring
        _ = -(boolSgn R (M.sgn t.1) * u t.1) := by rw [hj2, hσ2]; ring
    exact hmain _ ((lensMan (pMap t.1) (hp t.1 t.2)).partner (s0, 0)).2 _ _ rfl
      (wp_collar_fourth_not_mem (hp t.1 t.2) 0)
      ((lensMan (pMap t.1) (hp t.1 t.2)).partner_face (s0, 0) (sig0_mem _))
      (by have := (lensMan (pMap t.1) (hp t.1 t.2)).partner_sgn (s0, 0) (sig0_mem _)
          rwa [sig0_sgn] at this)
  · intro q hq
    refine eval3_surgSimp_zero hp u t q ((lensMan (pMap t.1) (hp t.1 t.2)).mono s0 (sig0_mem _))
      ((lensMan (pMap t.1) (hp t.1 t.2)).mono q.1 (Finset.mem_erase.mp q.2).2)
      fun j hfn => hq (Subtype.ext ?_)
    have hne : (s0, (0 : Fin 4)) ≠ (q.1, j) := fun he =>
      (Finset.mem_erase.mp q.2).1 (congrArg Prod.fst he).symm
    exact congrArg Prod.fst (((lensMan (pMap t.1) (hp t.1 t.2)).partner_unique s0 (sig0_mem _)
      0 q.1 (Finset.mem_erase.mp q.2).2 j hfn).resolve_left hne.symm)
private noncomputable def zeroExt {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    {M : PMan3 V} {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (t₀ : {t // t ∈ M.tets}) {k : ℕ} (z : Cochain (LensV (pMap t₀.1)) k R) :
    Cochain (SurgV M pMap hp) k R := fun w =>
  if h : ∀ i : Fin (k + 1), ∃ u, surgEmb hp t₀ u = w i then
    z (fun i => Classical.choose (h i))
  else 0
private def vanishesOnSig0 {p : ℕ} (hp : 2 ≤ p) {R : Type} [CommRing R] {k : ℕ}
    (z : Cochain (LensV p) k R) : Prop :=
  ∀ v : Fin (k + 1) → LensV p, Finset.univ.image v ⊆ Finset.univ.image (sig0 hp) → z v = 0
private lemma zeroExt_comp {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    {M : PMan3 V} {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (t₀ : {t // t ∈ M.tets}) {k : ℕ} (z : Cochain (LensV (pMap t₀.1)) k R)
    (v : Fin (k + 1) → LensV (pMap t₀.1)) :
    zeroExt hp t₀ z (surgEmb hp t₀ ∘ v) = z v := by
  have hex : ∀ i, ∃ u, surgEmb hp t₀ u = surgEmb hp t₀ (v i) := fun i => ⟨v i, rfl⟩
  simp only [zeroExt, Function.comp_apply, dif_pos hex]; congr 1; funext i
  exact surgEmb_inj hp t₀ (Classical.choose_spec (hex i))
private def extVerts {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (t₀ : {t // t ∈ M.tets}) : Set (SurgV M pMap hp) :=
  { v | ¬ ∃ u, v = ⟨Sum.inr ⟨t₀, u⟩⟩ }
private lemma zeroExt_on_extVerts {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    {M : PMan3 V} {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (t₀ : {t // t ∈ M.tets}) {k : ℕ} {z : Cochain (LensV (pMap t₀.1)) k R}
    (hz : vanishesOnSig0 (hp t₀.1 t₀.2) z) {w : Fin (k + 1) → SurgV M pMap hp}
    (hw : ∀ i, w i ∈ extVerts hp t₀) :
    zeroExt hp t₀ z w = 0 := by
  by_cases hex : ∀ i, ∃ u, surgEmb hp t₀ u = w i
  · simp only [zeroExt, dif_pos hex]; refine hz _ fun u hu => ?_
    rcases mem_image.mp hu with ⟨i, _, rfl⟩; by_contra hnot
    have hspec : w i = surgEmb hp t₀ (Classical.choose (hex i)) :=
      (Classical.choose_spec (hex i)).symm
    rw [surgEmb, dif_neg hnot] at hspec; exact hw i ⟨⟨_, hnot⟩, hspec⟩
  · simp only [zeroExt, dif_neg hex]
private lemma emb_mem_extVerts_of_ne {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    {t₀ t : {t // t ∈ M.tets}} (hne : t ≠ t₀) (u : LensV (pMap t.1)) :
    surgEmb hp t u ∈ extVerts hp t₀ := by
  rintro ⟨u₀, hu₀⟩
  by_cases hm : u ∈ Finset.univ.image (sig0 (hp t.1 t.2))
  · rcases mem_image.mp hm with ⟨d, _, rfl⟩
    rw [surgEmb_sig0] at hu₀; cases congrArg SurgV.val hu₀
  · simp only [surgEmb, dif_neg hm] at hu₀
    exact hne (Sigma.mk.inj (Sum.inr.inj (congrArg SurgV.val hu₀))).1
private lemma zeroExt_cobound {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    {M : PMan3 V} {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (t₀ : {t // t ∈ M.tets}) {k : ℕ} {z : Cochain (LensV (pMap t₀.1)) k R}
    (hz : vanishesOnSig0 (hp t₀.1 t₀.2) z) {w : Fin (k + 2) → SurgV M pMap hp}
    (hw : isSimplex (surgMan M pMap hp) (Finset.univ.image w)) :
    zeroExt hp t₀ (cobound z) w = cobound (zeroExt hp t₀ z) w := by
  have hcz : vanishesOnSig0 (hp t₀.1 t₀.2) (cobound z) := fun v hv => by
    simp only [cobound]; refine Finset.sum_eq_zero fun i _ => ?_
    rw [hz (v ∘ i.succAbove) fun u hu => by
      rcases mem_image.mp hu with ⟨j, _, rfl⟩
      exact hv (mem_image_of_mem v (mem_univ _)), mul_zero]
  rcases surgTuple_lift hp hw with ⟨x, v, _, rfl⟩
  by_cases hxt : x.1 = t₀
  · rcases x with ⟨tx, qx⟩; dsimp only at hxt v ⊢; subst hxt
    change zeroExt hp tx (cobound z) (surgEmb hp tx ∘ v) = _; rw [zeroExt_comp]
    simp only [cobound]; exact Finset.sum_congr rfl fun i _ => by
      change _ = _ * zeroExt hp tx z (surgEmb hp tx ∘ (v ∘ i.succAbove)); rw [zeroExt_comp]
  · change zeroExt hp t₀ (cobound z) (fun i => surgEmb hp x.1 (v i)) = _
    rw [zeroExt_on_extVerts hp t₀ hcz fun i => emb_mem_extVerts_of_ne hp hxt (v i)]
    simp only [cobound]; refine (Finset.sum_eq_zero fun i _ => ?_).symm
    change _ * zeroExt hp t₀ z (fun j => surgEmb hp x.1 (v (i.succAbove j))) = 0
    rw [zeroExt_on_extVerts hp t₀ hz fun j => emb_mem_extVerts_of_ne hp hxt (v (i.succAbove j)),
      mul_zero]
private lemma zeroExt_isCocycle {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    {M : PMan3 V} {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (t₀ : {t // t ∈ M.tets}) {k : ℕ} {z : Cochain (LensV (pMap t₀.1)) k R}
    (hzc : IsCocycle (lensMan (pMap t₀.1) (hp t₀.1 t₀.2)) z)
    (hz0 : vanishesOnSig0 (hp t₀.1 t₀.2) z) :
    IsCocycle (surgMan M pMap hp) (zeroExt hp t₀ z) := by
  intro w hw; rw [← zeroExt_cobound hp t₀ hz0 hw]; rcases surgTuple_lift hp hw with ⟨x, v, hv, rfl⟩
  by_cases hxt : x.1 = t₀
  · rcases x with ⟨tx, qx⟩; dsimp only at hxt v hv ⊢; subst hxt; rw [zeroExt_comp]
    exact hzc v ⟨qx.1, (Finset.mem_erase.mp qx.2).2, fun u hu => by
      rcases mem_image.mp hu with ⟨i, _, rfl⟩; exact hv i⟩
  · have hcz : vanishesOnSig0 (hp t₀.1 t₀.2) (cobound z) := fun u hu =>
      hzc u ⟨sig0 (hp t₀.1 t₀.2), sig0_mem _, hu⟩
    exact zeroExt_on_extVerts hp t₀ hcz fun i => emb_mem_extVerts_of_ne hp hxt (v i)
private lemma eval3_zeroExt {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    {M : PMan3 V} {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (t₀ : {t // t ∈ M.tets}) {u : Cochain (LensV (pMap t₀.1)) 3 R}
    (huc : IsCocycle (lensMan (pMap t₀.1) (hp t₀.1 t₀.2)) u)
    (hu0 : vanishesOnSig0 (hp t₀.1 t₀.2) u) :
    eval3 (surgMan M pMap hp) (zeroExt hp t₀ u) =
      boolSgn R (M.sgn t₀.1) * eval3 (lensMan (pMap t₀.1) (hp t₀.1 t₀.2)) u := by
  set L := lensMan (pMap t₀.1) (hp t₀.1 t₀.2)
  have hh0 : vanishesOnSig0 (hp t₀.1 t₀.2) (altHomotopy 2 u) := fun v hv =>
    altHomotopy_zero_on 2 u v fun w hw => hu0 w (hw.trans hv)
  have halt0 : vanishesOnSig0 (hp t₀.1 t₀.2) (altCochain u) := fun v hv => by
    by_cases hvi : Function.Injective v
    · simp only [altCochain]; rw [hu0 (sortTuple v) ((sortTuple_image hvi).le.trans hv), mul_zero]
    · exact altCochain_not_inj u hvi
  have hcob : IsCobound3 (surgMan M pMap hp)
      (zeroExt hp t₀ u - zeroExt hp t₀ (altCochain u)) := by
    refine ⟨zeroExt hp t₀ (altHomotopy 2 u), fun w hw => ?_⟩
    rw [← zeroExt_cobound hp t₀ hh0 hw]; rcases surgTuple_lift hp hw with ⟨x, v, hv, rfl⟩
    by_cases hxt : x.1 = t₀
    · rcases x with ⟨tx, qx⟩; dsimp only at hxt v hv ⊢; subst hxt
      simp only [Pi.sub_apply, zeroExt_comp]
      have hsp := altHomotopy_spec 3 u v
      have hcb0 : altHomotopy 3 (cobound u) v = 0 := altHomotopy_zero_on 3 (cobound u) v fun y hy =>
          huc y ⟨qx.1, (Finset.mem_erase.mp qx.2).2, hy.trans fun a ha => by
            rcases mem_image.mp ha with ⟨i, _, rfl⟩; exact hv i⟩
      dsimp only at hsp; rw [hcb0, add_zero] at hsp; exact hsp
    · have hcbz : vanishesOnSig0 (hp t₀.1 t₀.2) (cobound (altHomotopy 2 u)) := fun y hy => by
        simp only [cobound]; refine Finset.sum_eq_zero fun i _ => ?_; rw [hh0 _ fun a ha => by
          rcases mem_image.mp ha with ⟨j, _, rfl⟩
          exact hy (mem_image_of_mem y (mem_univ _)), mul_zero]
      have hev : ∀ i, (surgEmb hp x.1 ∘ v) i ∈ extVerts hp t₀ :=
        fun i => emb_mem_extVerts_of_ne hp hxt (v i)
      rw [Pi.sub_apply, zeroExt_on_extVerts hp t₀ hu0 hev,
        zeroExt_on_extVerts hp t₀ halt0 hev, zeroExt_on_extVerts hp t₀ hcbz hev, sub_self]
  rw [eval3_eq_of_isCobound3 hcob, eval3_surgMan_eq, Fintype.sum_sigma, Fintype.sum_eq_single t₀]
  · have hsum : (∑ q : {q : Fin 4 → LensV (pMap t₀.1) // q ∈ wpTets (hp t₀.1 t₀.2)},
        boolSgn R (surgSgnParam hp ⟨t₀, q⟩) * zeroExt hp t₀ (altCochain u) (surgTet hp ⟨t₀, q⟩)) =
        boolSgn R (M.sgn t₀.1) * ∑ q ∈ wpTets (hp t₀.1 t₀.2), boolSgn R (L.sgn q) * u q := by
      rw [Finset.mul_sum, ← Finset.sum_attach (wpTets (hp t₀.1 t₀.2))]
      refine Fintype.sum_congr _ _ fun q => ?_
      set x : SurgParam M pMap hp := ⟨t₀, q⟩
      set σ := sortPerm (surgRaw_inj hp x)
      have he : surgTet hp x = surgEmb hp t₀ ∘ (q.1 ∘ σ) := by
        funext i; change sortTuple (surgEmb hp t₀ ∘ q.1) i = _; rw [sortTuple_eq]; rfl
      rw [boolSgn_surgSgnParam, he, zeroExt_comp, altCochain_comp_perm,
        altCochain_strictMono u (L.mono q.1 (Finset.mem_erase.mp q.2).2)]
      have hσ2 := permSignR_mul_self (R := R) σ
      linear_combination (boolSgn R (M.sgn t₀.1) * boolSgn R (L.sgn q.1) * u q.1) * hσ2
    rw [hsum]; congr 1
    change ∑ q ∈ L.tets.erase (sig0 (hp t₀.1 t₀.2)), boolSgn R (L.sgn q) * u q =
      ∑ q ∈ L.tets, boolSgn R (L.sgn q) * u q
    rw [← Finset.add_sum_erase L.tets _ (sig0_mem (hp t₀.1 t₀.2)),
      hu0 (sig0 (hp t₀.1 t₀.2)) Finset.Subset.rfl, mul_zero, zero_add]
  · intro t hne; refine Finset.sum_eq_zero fun q _ => ?_
    set x : SurgParam M pMap hp := ⟨t, q⟩
    rw [zeroExt_on_extVerts hp t₀ halt0 fun i => by
      change sortTuple (surgEmb hp t ∘ q.1) i ∈ _; rw [sortTuple_eq (surgRaw_inj hp x)]
      exact emb_mem_extVerts_of_ne hp hne _, mul_zero]
private noncomputable def alphaExt {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) (t₀ : {t // t ∈ M.tets}) :
    Cochain (SurgV M pMap hp) 1 (ZMod (pMap t₀.1)) :=
  zeroExt hp t₀ (alphaP (pMap t₀.1))
private noncomputable def betaExt {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) (t₀ : {t // t ∈ M.tets}) :
    Cochain (SurgV M pMap hp) 2 (ZMod (pMap t₀.1)) :=
  zeroExt hp t₀ (betaP (pMap t₀.1))
private lemma alphaExt_isCocycle {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) (t₀ : {t // t ∈ M.tets}) :
    IsCocycle (surgMan M pMap hp) (alphaExt hp t₀) :=
  zeroExt_isCocycle hp t₀ (alphaP_isCocycle _ (hp t₀.1 t₀.2))
    (fun v hv => alphaP_sig0_zero (hp t₀.1 t₀.2) v hv)
private lemma betaExt_isCocycle {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) (t₀ : {t // t ∈ M.tets}) :
    IsCocycle (surgMan M pMap hp) (betaExt hp t₀) :=
  zeroExt_isCocycle hp t₀ (betaP_isCocycle _ (hp t₀.1 t₀.2))
    (fun v hv => betaP_sig0_zero (hp t₀.1 t₀.2) v hv)
private lemma alphaExt_on_extVerts {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) (t₀ : {t // t ∈ M.tets})
    {w : Fin 2 → SurgV M pMap hp} (hw : ∀ i, w i ∈ extVerts hp t₀) :
    alphaExt hp t₀ w = 0 :=
  zeroExt_on_extVerts hp t₀ (fun v hv => alphaP_sig0_zero (hp t₀.1 t₀.2) v hv) hw
private lemma betaExt_on_extVerts {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) (t₀ : {t // t ∈ M.tets})
    {w : Fin 3 → SurgV M pMap hp} (hw : ∀ i, w i ∈ extVerts hp t₀) :
    betaExt hp t₀ w = 0 :=
  zeroExt_on_extVerts hp t₀ (fun v hv => betaP_sig0_zero (hp t₀.1 t₀.2) v hv) hw
private lemma eval3_alphaExt_cup_betaExt {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) (t₀ : {t // t ∈ M.tets}) :
    eval3 (surgMan M pMap hp) (cup12 (alphaExt hp t₀) (betaExt hp t₀)) =
      boolSgn (ZMod (pMap t₀.1)) (M.sgn t₀.1) := by
  have hcup0 : vanishesOnSig0 (hp t₀.1 t₀.2)
      (cup12 (alphaP (pMap t₀.1)) (betaP (pMap t₀.1))) := fun v hv => by
    simp only [cup12]; rw [alphaP_sig0_zero (hp t₀.1 t₀.2) _ (fun u hu => by
      rcases mem_image.mp hu with ⟨i, _, rfl⟩
      fin_cases i <;> exact hv (mem_image_of_mem v (mem_univ _))), zero_mul]
  have heq : eval3 (surgMan M pMap hp) (cup12 (alphaExt hp t₀) (betaExt hp t₀)) =
      eval3 (surgMan M pMap hp)
        (zeroExt hp t₀ (cup12 (alphaP (pMap t₀.1)) (betaP (pMap t₀.1)))) := by
    rw [eval3_surgMan_eq, eval3_surgMan_eq]; refine Fintype.sum_congr _ _ fun sx => ?_
    let s := surgTet hp sx
    have hs : s ∈ (surgMan M pMap hp).tets := mem_image_of_mem _ (mem_univ sx)
    change boolSgn _ _ * cup12 (alphaExt hp t₀) (betaExt hp t₀) s =
      boolSgn _ _ * zeroExt hp t₀ (cup12 (alphaP (pMap t₀.1)) (betaP (pMap t₀.1))) s
    refine congrArg (boolSgn (ZMod (pMap t₀.1)) (surgSgnParam hp sx) * ·) ?_
    have hsim : isSimplex (surgMan M pMap hp) (Finset.univ.image s) := ⟨s, hs, Finset.Subset.rfl⟩
    rcases surgTuple_lift hp hsim with ⟨x, v, _, hse⟩; rw [hse]
    by_cases hxt : x.1 = t₀
    · rcases x with ⟨tx, qx⟩; dsimp only at hxt v ⊢; subst hxt
      have e1 : ![(surgEmb hp tx ∘ v) 0, (surgEmb hp tx ∘ v) 1] = surgEmb hp tx ∘ ![v 0, v 1] := by
        funext i; fin_cases i <;> rfl
      have e2 : ![(surgEmb hp tx ∘ v) 1, (surgEmb hp tx ∘ v) 2, (surgEmb hp tx ∘ v) 3] =
          surgEmb hp tx ∘ ![v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
      dsimp only [cup12, alphaExt, betaExt]
      rw [e1, e2, zeroExt_comp, zeroExt_comp, zeroExt_comp]; rfl
    · have hev : ∀ i, (surgEmb hp x.1 ∘ v) i ∈ extVerts hp t₀ := fun i =>
        emb_mem_extVerts_of_ne hp hxt (v i)
      simp only [cup12]
      rw [alphaExt_on_extVerts hp t₀ (fun i => by fin_cases i <;> exact hev _), zero_mul,
        zeroExt_on_extVerts hp t₀ hcup0 hev]
  rw [heq, eval3_zeroExt hp t₀
    (cup12_isCocycle (alphaP_isCocycle _ (hp t₀.1 t₀.2)) (betaP_isCocycle _ (hp t₀.1 t₀.2))) hcup0,
    eval3_alphaP_cup_betaP _ (hp t₀.1 t₀.2), mul_one]
private lemma surg_h1_glue {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    {M : PMan3 V} {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    {z : Cochain (SurgV M pMap hp) 1 R} (g : V → R)
    (hg : ∀ w : Fin 2 → V, isSimplex M (Finset.univ.image w) →
      z (fun i => ⟨Sum.inl (w i)⟩) = g (w 1) - g (w 0))
    (hloc0 : ∀ t : {t // t ∈ M.tets},
      IsCobound1On (isWpSimplex (hp t.1 t.2)) (pullback (surgEmb hp t) z)) :
    IsCobound1On (isSimplex (surgMan M pMap hp)) z := by
  have hloc : ∀ t : {t // t ∈ M.tets}, ∃ ft : LensV (pMap t.1) → R,
      (∀ w : Fin 2 → LensV (pMap t.1), isWpSimplex (hp t.1 t.2) (Finset.univ.image w) →
        z (surgEmb hp t ∘ w) = ft (w 1) - ft (w 0)) ∧
      (∀ d : Fin 4, ft (sig0 (hp t.1 t.2) d) = g (t.1 d)) := fun t => by
    rcases hloc0 t with ⟨f0, hf0⟩
    refine ⟨fun u => f0 u + (g (t.1 0) - f0 (sig0 (hp t.1 t.2) 0)), fun w hw => by
      have h := hf0 w hw; simp only [pullback] at h; linear_combination h,
      fun d => ?_⟩
    have h1 := hf0 ![sig0 (hp t.1 t.2) 0, sig0 (hp t.1 t.2) d]
      (isWpSimplex_of_card_le_three (hp t.1 t.2)
        ⟨sig0 (hp t.1 t.2), sig0_mem _, fun u hu => by
          rcases mem_image.mp hu with ⟨i, _, rfl⟩
          fin_cases i <;> exact mem_image_of_mem _ (mem_univ _)⟩
        (le_trans Finset.card_image_le (by simp)))
    have h2 := hg ![t.1 0, t.1 d] ⟨t.1, t.2, fun a ha => by
      rcases mem_image.mp ha with ⟨i, _, rfl⟩
      fin_cases i <;> exact mem_image_of_mem t.1 (mem_univ _)⟩
    simp only [pullback, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    have he : surgEmb hp t ∘ ![sig0 (hp t.1 t.2) 0, sig0 (hp t.1 t.2) d] =
        fun i : Fin 2 => ⟨Sum.inl (![t.1 0, t.1 d] i)⟩ := by
      funext i; fin_cases i <;> simp [surgEmb_sig0]
    rw [he] at h1; linear_combination h2 - h1
  let f : SurgV M pMap hp → R := fun v => match v.val with
    | Sum.inl a => g a
    | Sum.inr tu => (Classical.choose (hloc tu.1)) tu.2.1
  have hf_emb : ∀ (t : {t // t ∈ M.tets}) (u : LensV (pMap t.1)),
      f (surgEmb hp t u) = Classical.choose (hloc t) u := fun t u => by
    by_cases hm : u ∈ Finset.univ.image (sig0 (hp t.1 t.2))
    · rcases mem_image.mp hm with ⟨d, _, rfl⟩
      rw [surgEmb_sig0]; exact ((Classical.choose_spec (hloc t)).2 d).symm
    · simp only [surgEmb, dif_neg hm, f]
  refine ⟨f, fun w hw => ?_⟩
  rcases surgTuple_lift hp hw with ⟨x, v, hv, rfl⟩
  have he := (Classical.choose_spec (hloc x.1)).1 v ⟨x.2.1, x.2.2, fun u hu => by
    rcases mem_image.mp hu with ⟨i, _, rfl⟩; exact hv i⟩
  change z (surgEmb hp x.1 ∘ v) = f (surgEmb hp x.1 (v 1)) - f (surgEmb hp x.1 (v 0))
  rw [hf_emb, hf_emb]; exact he
private lemma surg_wp_cocycle {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    {M : PMan3 V} {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    {z : Cochain (SurgV M pMap hp) 1 R} (hz : IsCocycle (surgMan M pMap hp) z)
    (t : {t // t ∈ M.tets}) (w : Fin 3 → LensV (pMap t.1))
    (hw : isWpSimplex (hp t.1 t.2) (Finset.univ.image w)) :
    cobound (pullback (surgEmb hp t) z) w = 0 := by
  rw [cobound_pullback]
  have him : Finset.univ.image (surgEmb hp t ∘ w) =
      (Finset.univ.image w).image (surgEmb hp t) := by ext x; simp
  exact hz _ (him ▸ isSurgSimplex_emb hp t hw)
private lemma surg_inl_cocycle {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    {M : PMan3 V} {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    {z : Cochain (SurgV M pMap hp) 1 R} (hz : IsCocycle (surgMan M pMap hp) z) :
    IsCocycle M (fun w : Fin 2 → V => z (fun i => ⟨Sum.inl (w i)⟩)) := fun w hw => by
  have him : (Finset.univ.image fun i : Fin 3 => (⟨Sum.inl (w i)⟩ : SurgV M pMap hp)) =
      (Finset.univ.image w).image (fun a => ⟨Sum.inl a⟩) := by ext x; simp
  exact hz _ (him ▸ isSurgSimplex_inl hp hw (le_trans Finset.card_image_le (by simp)))
private lemma surg_h1_patch {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) {r : ℕ} (hr : r.Prime)
    (hp_pr : ∀ t ∈ M.tets, (pMap t).Prime) (hne : ∀ t : {t // t ∈ M.tets}, pMap t.1 ≠ r)
    (hbase : ∀ u : Cochain V 1 (ZMod r), IsCocycle M u → IsCobound1On (isSimplex M) u)
    {z : Cochain (SurgV M pMap hp) 1 (ZMod r)} (hz : IsCocycle (surgMan M pMap hp) z) :
    IsCobound1On (isSimplex (surgMan M pMap hp)) z := by
  rcases hbase _ (surg_inl_cocycle hp hz) with ⟨g, hg⟩
  exact surg_h1_glue hp g (fun w hw => by simpa [cobound0_apply] using hg w hw)
    fun t => wp_h1_ne (hp_pr t.1 t.2) (hp t.1 t.2) hr (hne t) (surg_wp_cocycle hp hz t)
private lemma surg_h1_preserve {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) {r : ℕ} (hr : r.Prime)
    (hp_pr : ∀ t ∈ M.tets, (pMap t).Prime) (hne : ∀ t : {t // t ∈ M.tets}, pMap t.1 ≠ r)
    {a₀ : Cochain V 1 (ZMod r)} (ha₀ : IsCocycle M a₀)
    (hbase : ∀ u : Cochain V 1 (ZMod r), IsCocycle M u →
      ∃ c : ZMod r, IsCobound1On (isSimplex M) (u - c • a₀))
    {z : Cochain (SurgV M pMap hp) 1 (ZMod r)} (hz : IsCocycle (surgMan M pMap hp) z) :
    ∃ c : ZMod r,
      IsCobound1On (isSimplex (surgMan M pMap hp)) (z - c • pullback (surgSimp hp) a₀) := by
  rcases hbase _ (surg_inl_cocycle hp hz) with ⟨c, g, hg⟩
  have hz' : IsCocycle (surgMan M pMap hp) (z - c • pullback (surgSimp hp) a₀) := fun w hw => by
    rw [cobound_sub, cobound_smul]
    change cobound z w - c • cobound (pullback (surgSimp hp) a₀) w = 0
    rw [hz w hw, pullback_isCocycle (surgSimp_isSimplicial hp) ha₀ w hw, smul_zero, sub_zero]
  exact ⟨c, surg_h1_glue hp g (fun w hw => by
    have h := hg w hw; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pullback] at h ⊢
    exact h)
    fun t => wp_h1_ne (hp_pr t.1 t.2) (hp t.1 t.2) hr (hne t) (surg_wp_cocycle hp hz' t)⟩
private lemma surg_h1_create {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (hp_pr : ∀ t ∈ M.tets, (pMap t).Prime) (t₀ : {t // t ∈ M.tets})
    (hne : ∀ t : {t // t ∈ M.tets}, t ≠ t₀ → pMap t.1 ≠ pMap t₀.1)
    (hbase : ∀ u : Cochain V 1 (ZMod (pMap t₀.1)), IsCocycle M u → IsCobound1On (isSimplex M) u)
    {z : Cochain (SurgV M pMap hp) 1 (ZMod (pMap t₀.1))} (hz : IsCocycle (surgMan M pMap hp) z) :
    ∃ c : ZMod (pMap t₀.1),
      IsCobound1On (isSimplex (surgMan M pMap hp)) (z - c • alphaExt hp t₀) := by
  rcases wp_h1_eq (hp t₀.1 t₀.2) (surg_wp_cocycle hp hz t₀) with ⟨c, ft₀, hft₀⟩
  rcases hbase _ (surg_inl_cocycle hp hz) with ⟨g, hg⟩
  have hz' : IsCocycle (surgMan M pMap hp) (z - c • alphaExt hp t₀) := fun w hw => by
    rw [cobound_sub, cobound_smul]; change cobound z w - c • cobound (alphaExt hp t₀) w = 0
    rw [hz w hw, alphaExt_isCocycle hp t₀ w hw, smul_zero, sub_zero]
  refine ⟨c, surg_h1_glue hp g (fun w hw => ?_) fun t => ?_⟩
  · have ha0 : alphaExt hp t₀ (fun i => ⟨Sum.inl (w i)⟩) = 0 := by
      dsimp only [alphaExt, zeroExt]; split_ifs with hex
      · refine alphaP_sig0_zero (hp t₀.1 t₀.2) _ fun u hu => ?_
        rcases mem_image.mp hu with ⟨i, _, rfl⟩; by_contra hnot
        have he := Classical.choose_spec (hex i)
        rw [surgEmb, dif_neg hnot] at he; cases congrArg SurgV.val he
      · rfl
    simpa [Pi.sub_apply, Pi.smul_apply, ha0, cobound0_apply] using hg w hw
  · by_cases ht : t = t₀
    · rcases t with ⟨tv, htv⟩; dsimp only at ht ⊢; subst ht
      exact ⟨ft₀, fun w hw => by
        have h := hft₀ w hw; simp only [pullback, Pi.sub_apply, Pi.smul_apply, alphaExt] at h ⊢
        change z (surgEmb hp ⟨tv, htv⟩ ∘ w) -
          c • zeroExt hp ⟨tv, htv⟩ (alphaP (pMap tv)) (surgEmb hp ⟨tv, htv⟩ ∘ w) = _
        rwa [zeroExt_comp]⟩
    · exact wp_h1_ne (hp_pr t.1 t.2) (hp t.1 t.2) (hp_pr t₀.1 t₀.2) (hne t ht)
        (surg_wp_cocycle hp hz' t)

/-! #### Abstract barycentric subdivision `sdMan M` of a 3-pseudomanifold -/
private structure SdV {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V) where
  val : Finset V
  nonempty : val.Nonempty
  simplex : isSimplex M val
private noncomputable instance sdVFintype {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V) :
    Fintype (SdV M) := by
  classical
  exact Fintype.ofEquiv { s : Finset V // s.Nonempty ∧ isSimplex M s }
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2⟩
      invFun := fun x => ⟨x.1, x.2, x.3⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
private noncomputable instance sdVLinearOrder {V : Type} [LinearOrder V] [Fintype V]
    (M : PMan3 V) : LinearOrder (SdV M) :=
  let e := Fintype.equivFin (Finset V)
  let n := Fintype.card (Finset V) + 1
  LinearOrder.lift' (fun x : SdV M => x.val.card * n + (e x.val).1) (fun a b h => by
    dsimp only at h
    have ha := (e a.val).isLt; have hb := (e b.val).isLt
    have hmod : ∀ c d : ℕ, d < n → (c * n + d) % n = d := fun c d hd => by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
    have he := congrArg (· % n) h; rw [hmod _ _ (by omega), hmod _ _ (by omega)] at he
    have hv : a.val = b.val := e.injective (Fin.ext he); cases a; cases b; cases hv; rfl)
private lemma sdV_lt_of_card_lt {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {a b : SdV M} (h : a.val.card < b.val.card) : a < b := by
  change a.val.card * (Fintype.card (Finset V) + 1) + (Fintype.equivFin (Finset V) a.val).1 <
    b.val.card * (Fintype.card (Finset V) + 1) + (Fintype.equivFin (Finset V) b.val).1
  have ha := (Fintype.equivFin (Finset V) a.val).isLt
  nlinarith
private abbrev SdParam {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V) :=
  { t : Fin 4 → V // t ∈ M.tets } × Equiv.Perm (Fin 4)
private def sdTet {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    (x : SdParam M) (d : Fin 4) : SdV M where
  val := (Finset.univ.filter fun r : Fin 4 => r ≤ d).image (x.1.1 ∘ x.2)
  nonempty := ⟨x.1.1 (x.2 0), mem_image_of_mem _
    (mem_filter.mpr ⟨mem_univ 0, Fin.zero_le d⟩)⟩
  simplex := ⟨x.1.1, x.1.2, fun a ha => by
    rcases mem_image.mp ha with ⟨r, _, rfl⟩
    exact mem_image_of_mem x.1.1 (mem_univ (x.2 r))⟩
private lemma sdTet_card {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    (x : SdParam M) (d : Fin 4) : (sdTet x d).val.card = d.1 + 1 := by
  dsimp only [sdTet]
  rw [Finset.card_image_of_injective _ ((M.mono x.1.1 x.1.2).injective.comp x.2.injective)]
  fin_cases d <;> rfl
private lemma sdTet_strictMono {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    (x : SdParam M) : StrictMono (sdTet x) := fun d₁ d₂ hd =>
  sdV_lt_of_card_lt (by rw [sdTet_card, sdTet_card]; omega)
private lemma sdTet_inj {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V} :
    Function.Injective (@sdTet V _ _ M) := by
  rintro ⟨t₁, σ₁⟩ ⟨t₂, σ₂⟩ h
  have hval : ∀ d : Fin 4, (sdTet (t₁, σ₁) d).val = (sdTet (t₂, σ₂) d).val := fun d =>
    congrArg SdV.val (congrFun h d)
  have htop : Finset.univ.image t₁.1 = Finset.univ.image t₂.1 := by
    have h3 := hval 3
    have hsub : ∀ (t : {t // t ∈ M.tets}) (σ : Equiv.Perm (Fin 4)),
        (sdTet (t, σ) 3).val = Finset.univ.image t.1 := fun t σ => by
      ext a; simp only [sdTet, mem_image, mem_filter, mem_univ,
        true_and, Function.comp_apply]
      exact ⟨fun ⟨r, _, hr⟩ => ⟨σ r, hr⟩, fun ⟨r, hr⟩ => ⟨σ.symm r, Fin.le_last _, by simp [hr]⟩⟩
    rw [← hsub t₁ σ₁, h3, hsub t₂ σ₂]
  have ht : t₁ = t₂ := Subtype.ext
    (strictMono_eq_of_image_eq (M.mono t₁.1 t₁.2) (M.mono t₂.1 t₂.2) htop)
  subst ht; refine Prod.ext rfl (Equiv.ext fun r => ?_)
  have hmem : ∀ (σ : Equiv.Perm (Fin 4)) (d c : Fin 4),
      t₁.1 (σ c) ∈ (sdTet (t₁, σ) d).val ↔ c ≤ d := fun σ d c => by
    simp only [sdTet, mem_image, mem_filter, mem_univ, true_and,
      Function.comp_apply]
    exact ⟨fun ⟨c', hc', he⟩ => (σ.injective ((M.mono t₁.1 t₁.2).injective he)) ▸ hc',
      fun hc => ⟨c, hc, rfl⟩⟩
  have h1 : t₁.1 (σ₂ r) ∈ (sdTet (t₁, σ₁) r).val := by rw [hval r, hmem]
  simp only [sdTet, mem_image, mem_filter, mem_univ, true_and,
    Function.comp_apply] at h1
  rcases h1 with ⟨c, hcr, he⟩
  have heq : σ₁ c = σ₂ r := (M.mono t₁.1 t₁.2).injective he
  by_cases hlt : c < r
  · rcases r with ⟨rv, hrv⟩
    have hclt : c.1 < rv := Fin.lt_def.mp hlt
    let r' : Fin 4 := ⟨rv - 1, by omega⟩
    have hcr' : c ≤ r' := Fin.le_def.mpr (by change c.1 ≤ rv - 1; omega)
    have h2 : t₁.1 (σ₂ ⟨rv, hrv⟩) ∈ (sdTet (t₁, σ₂) r').val := by
      rw [← hval r', ← heq, hmem]; exact hcr'
    rw [hmem] at h2
    have h2' : rv ≤ rv - 1 := Fin.le_def.mp h2; omega
  · have hcr_eq : c = r := le_antisymm hcr (not_lt.mp hlt)
    change σ₁ r = σ₂ r; rw [← hcr_eq, heq, hcr_eq]
private noncomputable def sdCrossPerm (σ : Equiv.Perm (Fin 4)) (i' : Fin 4) : Equiv.Perm (Fin 4) :=
  let f : Fin 4 → Fin 4 := fun r =>
    if h : σ r = σ 3 then i'
    else i'.succAbove (Classical.choose (Fin.exists_succAbove_eq h))
  Equiv.ofBijective f (by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨fun r₁ r₂ he => ?_, rfl⟩
    dsimp only [f] at he
    by_cases h1 : σ r₁ = σ 3 <;> by_cases h2 : σ r₂ = σ 3
    · exact σ.injective (h1.trans h2.symm)
    · simp only [dif_pos h1, dif_neg h2] at he; exact absurd he.symm (Fin.succAbove_ne i' _)
    · simp only [dif_neg h1, dif_pos h2] at he; exact absurd he (Fin.succAbove_ne i' _)
    · simp only [dif_neg h1, dif_neg h2] at he
      have ha := Fin.succAbove_right_injective he
      have c1 := Classical.choose_spec (Fin.exists_succAbove_eq h1)
      have c2 := Classical.choose_spec (Fin.exists_succAbove_eq h2)
      exact σ.injective (c1.symm.trans ((congrArg (σ 3).succAbove ha).trans c2)))
private lemma sdCrossPerm_three (σ : Equiv.Perm (Fin 4)) (i' : Fin 4) :
    sdCrossPerm σ i' 3 = i' := by
  simp [sdCrossPerm]
private lemma sdCrossPerm_ne_three (σ : Equiv.Perm (Fin 4)) (i' : Fin 4) {r : Fin 4} (hr : r ≠ 3) :
    ∃ a : Fin 3, σ r = (σ 3).succAbove a ∧ sdCrossPerm σ i' r = i'.succAbove a := by
  have hne : σ r ≠ σ 3 := fun h => hr (σ.injective h)
  refine ⟨Classical.choose (Fin.exists_succAbove_eq hne),
    (Classical.choose_spec (Fin.exists_succAbove_eq hne)).symm, ?_⟩
  change (if h : σ r = σ 3 then i' else _) = _; simp only [dif_neg hne]
private lemma sdCrossPerm_sign (σ : Equiv.Perm (Fin 4)) (i' : Fin 4) :
    permSignR ℤ (sdCrossPerm σ i') = (-1 : ℤ) ^ ((σ 3 : ℕ) + (i' : ℕ)) * permSignR ℤ σ := by
  have hfac : sdCrossPerm σ i' * σ.symm * insPerm0 (σ 3) = insPerm0 i' := by
    apply Equiv.ext; intro x; refine Fin.cases ?_ (fun a => ?_) x
    · have h0 : insPerm0 (σ 3) 0 = σ 3 := rfl
      have h0' : insPerm0 i' 0 = i' := rfl
      simp only [Equiv.Perm.mul_apply, h0, h0', Equiv.symm_apply_apply, sdCrossPerm_three]
    · have hj : insPerm0 (σ 3) a.succ = (σ 3).succAbove a := rfl
      have hne : σ.symm ((σ 3).succAbove a) ≠ 3 := fun h =>
        Fin.succAbove_ne (σ 3) a (by simpa using (congrArg σ h).symm)
      rcases sdCrossPerm_ne_three σ i' hne with ⟨b, hb, hcb⟩; rw [Equiv.apply_symm_apply] at hb
      have hab : a = b := Fin.succAbove_right_injective hb
      simp only [Equiv.Perm.mul_apply, hj, hcb, ← hab]; rfl
  have hs := congrArg (permSignR ℤ) hfac
  rw [permSignR_mul, permSignR_mul, permSignR_insPerm0, permSignR_insPerm0] at hs
  have hinv : permSignR ℤ σ.symm * permSignR ℤ σ = 1 := by
    rw [← permSignR_mul, show σ.symm * σ = 1 from Equiv.ext (Equiv.symm_apply_apply _),
      permSignR_one]
  have hp2 : (-1 : ℤ) ^ (σ 3 : ℕ) * (-1 : ℤ) ^ (σ 3 : ℕ) = 1 := by
    rcases fin4_eq (σ 3) with h | h | h | h <;> rw [h] <;> rfl
  rw [pow_add]
  calc permSignR ℤ (sdCrossPerm σ i')
      = permSignR ℤ (sdCrossPerm σ i') * (permSignR ℤ σ.symm * permSignR ℤ σ) *
          ((-1 : ℤ) ^ (σ 3 : ℕ) * (-1 : ℤ) ^ (σ 3 : ℕ)) := by rw [hinv, hp2, mul_one, mul_one]
    _ = (permSignR ℤ (sdCrossPerm σ i') * permSignR ℤ σ.symm * (-1 : ℤ) ^ (σ 3 : ℕ)) *
          ((-1 : ℤ) ^ (σ 3 : ℕ) * permSignR ℤ σ) := by ring
    _ = (-1 : ℤ) ^ (σ 3 : ℕ) * (-1 : ℤ) ^ (i' : ℕ) * permSignR ℤ σ := by rw [hs]; ring
private noncomputable def sdParamPartner {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    (xd : SdParam M × Fin 4) : SdParam M × Fin 4 :=
  let t := xd.1.1; let σ := xd.1.2; let d := xd.2
  if hd : d.1 < 3 then
    ((t, σ * Equiv.swap d ⟨d.1 + 1, by omega⟩), d)
  else
    let mp := M.partner (t.1, σ 3)
    ((⟨mp.1, M.partner_mem (t.1, σ 3) t.2⟩, sdCrossPerm σ mp.2), 3)
private lemma sdParamPartner_inv {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    (xd : SdParam M × Fin 4) : sdParamPartner (sdParamPartner xd) = xd := by
  rcases xd with ⟨⟨t, σ⟩, d⟩
  by_cases hd : d.1 < 3
  · simp only [sdParamPartner, dif_pos hd, mul_assoc, Equiv.swap_mul_self, mul_one]
  · have hd3 : d = 3 := Fin.ext (by omega); subst hd3
    have hnot : ¬ (3 : Fin 4).1 < 3 := by omega
    simp only [sdParamPartner, dif_neg hnot, sdCrossPerm_three]
    set mp := M.partner (t.1, σ 3)
    have hminv : M.partner (mp.1, mp.2) = (t.1, σ 3) := M.partner_inv (t.1, σ 3) t.2
    refine Prod.ext (Prod.ext (Subtype.ext (congrArg Prod.fst hminv)) (Equiv.ext fun r => ?_)) rfl
    rw [congrArg Prod.snd hminv]
    by_cases hr : r = 3
    · subst hr; exact sdCrossPerm_three _ _
    · rcases sdCrossPerm_ne_three σ mp.2 hr with ⟨a, ha1, ha2⟩
      rcases sdCrossPerm_ne_three (sdCrossPerm σ mp.2) (σ 3) hr with ⟨b, hb1, hb2⟩
      rw [sdCrossPerm_three, ha2] at hb1; rw [hb2, ← Fin.succAbove_right_injective hb1, ha1]
private lemma sdParamPartner_face {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    (xd : SdParam M × Fin 4) :
    sdTet xd.1 ∘ xd.2.succAbove =
      sdTet (sdParamPartner xd).1 ∘ (sdParamPartner xd).2.succAbove := by
  rcases xd with ⟨⟨t, σ⟩, d⟩
  by_cases hd : d.1 < 3
  · simp only [sdParamPartner, dif_pos hd]
    let d1 : Fin 4 := ⟨d.1 + 1, by omega⟩; funext a
    apply (show Function.Injective (@SdV.val V _ _ M) from fun u v h => by
      cases u; cases v; cases h; rfl)
    ext v
    simp only [Function.comp_apply, sdTet, mem_image, mem_filter, mem_univ,
      true_and, Equiv.Perm.mul_apply]
    have hiff : ∀ r : Fin 4, r ≤ d.succAbove a ↔ Equiv.swap d d1 r ≤ d.succAbove a := fun r => by
      have hne : (d.succAbove a).1 ≠ d.1 := Fin.val_ne_of_ne (Fin.succAbove_ne d a)
      by_cases h1 : r = d
      · rw [h1, Equiv.swap_apply_left, Fin.le_def, Fin.le_def]; dsimp [d1]; omega
      · by_cases h2 : r = d1
        · rw [h2, Equiv.swap_apply_right, Fin.le_def, Fin.le_def]; dsimp [d1]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    exact ⟨fun ⟨r, hr, hv⟩ => ⟨Equiv.swap d d1 r, (hiff r).mp hr,
        by rwa [Equiv.swap_apply_self]⟩,
      fun ⟨r, hr, hv⟩ => ⟨Equiv.swap d d1 r,
        (hiff (Equiv.swap d d1 r)).mpr (by rwa [Equiv.swap_apply_self]), hv⟩⟩
  · have hd3 : d = 3 := Fin.ext (by omega); subst hd3
    have hnot : ¬ (3 : Fin 4).1 < 3 := by omega
    simp only [sdParamPartner, dif_neg hnot]
    set mp := M.partner (t.1, σ 3)
    have hface : t.1 ∘ (σ 3).succAbove = mp.1 ∘ mp.2.succAbove :=
      (M.partner_face (t.1, σ 3) t.2).symm
    have hpt : ∀ r : Fin 4, r ≠ 3 → t.1 (σ r) = mp.1 (sdCrossPerm σ mp.2 r) := fun r hr => by
      rcases sdCrossPerm_ne_three σ mp.2 hr with ⟨a, ha1, ha2⟩
      rw [ha1, ha2]; exact congrFun hface a
    funext a
    apply (show Function.Injective (@SdV.val V _ _ M) from fun u v h => by
      cases u; cases v; cases h; rfl)
    have hlt3 : ((3 : Fin 4).succAbove a).1 < 3 := by
      have : (3 : Fin 4).succAbove a = a.castSucc := by fin_cases a <;> rfl
      rw [this]; exact a.isLt
    ext v
    simp only [Function.comp_apply, sdTet, mem_image, mem_filter, mem_univ,
      true_and]
    exact ⟨fun ⟨r, hr, hv⟩ => ⟨r, hr, by
        rw [← hpt r (by intro h3; subst h3; exact absurd (Fin.le_def.mp hr) (by omega))]; exact hv⟩,
      fun ⟨r, hr, hv⟩ => ⟨r, hr, by
        rw [hpt r (by intro h3; subst h3; exact absurd (Fin.le_def.mp hr) (by omega))]; exact hv⟩⟩
private lemma sdParamPartner_unique {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    (x y : SdParam M × Fin 4) (hne : x ≠ y)
    (hf : sdTet x.1 ∘ x.2.succAbove = sdTet y.1 ∘ y.2.succAbove) :
    y = sdParamPartner x := by
  rcases x with ⟨⟨t₁, σ₁⟩, d₁⟩; rcases y with ⟨⟨t₂, σ₂⟩, d₂⟩
  have htop_eq : ∀ (t : {t // t ∈ M.tets}) (σ : Equiv.Perm (Fin 4)),
      (sdTet (t, σ) 3).val = Finset.univ.image t.1 := fun t σ => by
    ext a; simp only [sdTet, mem_image, mem_filter, mem_univ, true_and,
      Function.comp_apply]
    exact ⟨fun ⟨r, _, hr⟩ => ⟨σ r, hr⟩, fun ⟨r, hr⟩ => ⟨σ.symm r, Fin.le_last _, by simp [hr]⟩⟩
  have hval : ∀ a : Fin 3,
      (sdTet (t₁, σ₁) (d₁.succAbove a)).val = (sdTet (t₂, σ₂) (d₂.succAbove a)).val := fun a =>
    congrArg SdV.val (congrFun hf a)
  have hd : d₁ = d₂ := by
    have hc : ∀ a : Fin 3, (d₁.succAbove a).1 = (d₂.succAbove a).1 := fun a => by
      have := congrArg Finset.card (hval a); rw [sdTet_card, sdTet_card] at this; omega
    exact (fin4_eq_of_succAbove hc).symm
  subst hd
  by_cases hlt : d₁.1 < 3
  · have hs2 : d₁.succAbove 2 = 3 := by
      rcases fin4_eq d₁ with rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd hlt (by simp)
    have h3 := hval 2; rw [hs2, htop_eq, htop_eq] at h3
    have ht : t₁ = t₂ := Subtype.ext
      (strictMono_eq_of_image_eq (M.mono t₁.1 t₁.2) (M.mono t₂.1 t₂.2) h3)
    subst ht
    have hiff : ∀ (a : Fin 3) (r : Fin 4),
        σ₁.symm r ≤ d₁.succAbove a ↔ σ₂.symm r ≤ d₁.succAbove a := fun a r => by
      have hm := congrArg (t₁.1 r ∈ ·) (hval a)
      simp only [sdTet, mem_image, mem_filter, mem_univ, true_and,
        Function.comp_apply] at hm
      exact ⟨fun h1 => by
        rcases hm.mp ⟨σ₁.symm r, h1, by simp⟩ with ⟨c, hc, he⟩
        have : σ₂.symm r = c := (Equiv.symm_apply_eq σ₂).mpr
          ((M.mono t₁.1 t₁.2).injective he).symm
        rwa [this],
        fun h2 => by
        rcases hm.mpr ⟨σ₂.symm r, h2, by simp⟩ with ⟨c, hc, he⟩
        have : σ₁.symm r = c := (Equiv.symm_apply_eq σ₁).mpr
          ((M.mono t₁.1 t₁.2).injective he).symm
        rwa [this]⟩
    rcases fin4_adj_perm_eq hlt hiff with rfl | rfl
    · exact absurd rfl hne
    · simp only [sdParamPartner, dif_pos hlt]
  · have hd3 : d₁ = 3 := Fin.ext (by omega); subst hd3
    have hnot3 : ¬ ((3 : Fin 4).1 < 3) := by omega
    have hsame : ∀ (t : {t // t ∈ M.tets}) (τ₁ τ₂ : Equiv.Perm (Fin 4)),
        sdTet (t, τ₁) ∘ (3 : Fin 4).succAbove = sdTet (t, τ₂) ∘ (3 : Fin 4).succAbove →
        τ₂ = τ₁ := fun t τ₁ τ₂ hfe => by
      have heq : sdTet (t, τ₁) = sdTet (t, τ₂) := funext fun r => by
        rcases fin4_eq r with rfl | rfl | rfl | rfl
        · exact congrFun hfe 0
        · exact congrFun hfe 1
        · exact congrFun hfe 2
        · apply (show Function.Injective (@SdV.val V _ _ M) from fun a b h => by
            cases a; cases b; congr)
          rw [htop_eq, htop_eq]
      exact (Prod.mk.inj (sdTet_inj heq.symm)).2
    have h2_eq : ∀ (t : {t // t ∈ M.tets}) (τ : Equiv.Perm (Fin 4)),
        (sdTet (t, τ) 2).val = Finset.univ.image (t.1 ∘ (τ 3).succAbove) := fun t τ => by
      ext v; simp only [sdTet, mem_image, mem_filter, mem_univ, true_and,
        Function.comp_apply]
      constructor
      · rintro ⟨r, hr, rfl⟩
        have hne3 : τ r ≠ τ 3 := fun h => by
          have := τ.injective h; subst this; exact absurd (Fin.le_def.mp hr) (by omega)
        rcases Fin.exists_succAbove_eq hne3 with ⟨a, ha⟩; exact ⟨a, congrArg t.1 ha⟩
      · rintro ⟨a, rfl⟩
        have hne3 : τ.symm ((τ 3).succAbove a) ≠ 3 := fun h =>
          Fin.succAbove_ne (τ 3) a (by simpa using (congrArg τ h).symm)
        exact ⟨τ.symm ((τ 3).succAbove a), Fin.le_def.mpr (by
          have := (τ.symm ((τ 3).succAbove a)).isLt
          have := Fin.val_ne_of_ne hne3; omega), by simp⟩
    have him := hval 2; change (sdTet (t₁, σ₁) 2).val = (sdTet (t₂, σ₂) 2).val at him
    rw [h2_eq, h2_eq] at him
    have hface : t₁.1 ∘ (σ₁ 3).succAbove = t₂.1 ∘ (σ₂ 3).succAbove :=
      strictMono_eq_of_image_eq ((M.mono t₁.1 t₁.2).comp (Fin.strictMono_succAbove _))
        ((M.mono t₂.1 t₂.2).comp (Fin.strictMono_succAbove _)) him
    rcases M.partner_unique t₁.1 t₁.2 (σ₁ 3) t₂.1 t₂.2 (σ₂ 3) hface with heq | hmp
    · have ht : t₁ = t₂ := Subtype.ext (congrArg Prod.fst heq).symm
      subst ht; exact False.elim (hne (Prod.ext (Prod.ext rfl (hsame t₁ σ₁ σ₂ hf).symm) rfl))
    · let p' := sdParamPartner ((t₁, σ₁), 3)
      have hp1 : p'.1.1 = t₂ := by
        dsimp only [p', sdParamPartner]; rw [dif_neg hnot3]
        exact Subtype.ext (congrArg Prod.fst hmp).symm
      have hp2 : p'.2 = 3 := by dsimp only [p', sdParamPartner]; rw [dif_neg hnot3]
      have hf' : sdTet p'.1 ∘ (3 : Fin 4).succAbove = sdTet (t₂, σ₂) ∘ (3 : Fin 4).succAbove := by
        have hpf : sdTet p'.1 ∘ p'.2.succAbove = sdTet (t₁, σ₁) ∘ (3 : Fin 4).succAbove :=
          (sdParamPartner_face ((t₁, σ₁), 3)).symm
        rw [hp2] at hpf; exact hpf.trans hf
      have hpe : (t₂, σ₂) = p'.1 := by
        rcases p' with ⟨⟨pt, pσ⟩, pd⟩; dsimp only at hp1 hp2 hf' ⊢
        subst hp1; exact Prod.ext rfl (hsame pt pσ σ₂ hf')
      exact Prod.ext hpe hp2.symm
private noncomputable def sdSgn {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    (x : SdParam M) : Bool :=
  M.sgn x.1 == (permSignR ℤ x.2 == 1)
private lemma sdParamPartner_sgn {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    (xd : SdParam M × Fin 4) :
    sdSgn (sdParamPartner xd).1 = !sdSgn xd.1 := by
  rcases xd with ⟨⟨t, σ⟩, d⟩
  have hσ : permSignR ℤ σ = 1 ∨ permSignR ℤ σ = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [permSignR, h]
  by_cases hd : d.1 < 3
  · simp only [sdParamPartner, dif_pos hd, sdSgn]
    have hsw : permSignR ℤ (σ * Equiv.swap d ⟨d.1 + 1, by omega⟩) = -permSignR ℤ σ := by
      rw [permSignR_mul, permSignR_swap ℤ (Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self _)))]
      ring
    rw [hsw]; cases M.sgn t <;> rcases hσ with h | h <;> simp [h]
  · have hd3 : d = 3 := Fin.ext (by omega); subst hd3
    have hnot : ¬ (3 : Fin 4).1 < 3 := by omega
    simp only [sdParamPartner, dif_neg hnot, sdSgn, sdCrossPerm_sign]
    have hms := M.partner_sgn (t.1, σ 3) t.2
    set mp := M.partner (t.1, σ 3)
    rcases (fin4_eq (σ 3))
      with h1 | h1 | h1 | h1 <;>
    rcases fin4_eq mp.2
      with h2 | h2 | h2 | h2
    all_goals
      change faceSign (M.sgn mp.1) mp.2 = !faceSign (M.sgn t.1) (σ 3) at hms; rw [h1, h2] at hms ⊢
      cases ht : M.sgn t.1 <;> cases hm : M.sgn mp.1 <;> rcases hσ with h | h <;>
        simp_all [faceSign]
private noncomputable def sdMan {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V) :
    PMan3 (SdV M) where
  tets := Finset.univ.image (@sdTet V _ _ M)
  sgn s := if h : ∃ x : SdParam M, s = sdTet x then sdSgn (Classical.choose h) else true
  nonempty := by
    rcases M.nonempty with ⟨t, ht⟩
    exact ⟨sdTet (⟨t, ht⟩, 1), mem_image_of_mem _ (mem_univ _)⟩
  mono s hs := by rcases mem_image.mp hs with ⟨x, _, rfl⟩; exact sdTet_strictMono x
  partner si := if h : ∃ x : SdParam M, si.1 = sdTet x then
      let y := sdParamPartner (Classical.choose h, si.2)
      (sdTet y.1, y.2)
    else si
  partner_mem si hsi := by
    rcases mem_image.mp hsi with ⟨x, _, hx⟩
    have hex : ∃ x', si.1 = sdTet x' := ⟨x, hx.symm⟩
    simp only [dif_pos hex]; exact mem_image_of_mem _ (mem_univ _)
  partner_inv si hsi := by
    rcases si with ⟨s, d⟩; rcases mem_image.mp hsi with ⟨x, _, rfl⟩
    have hch : ∀ z : SdParam M,
        Classical.choose (⟨z, rfl⟩ : ∃ z', sdTet z = sdTet z') = z := fun z =>
      sdTet_inj (Classical.choose_spec (⟨z, rfl⟩ : ∃ z', sdTet z = sdTet z')).symm
    have e1 : ∃ z, sdTet x = sdTet z := ⟨x, rfl⟩
    have e2 : ∃ z, sdTet (sdParamPartner (x, d)).1 = sdTet z := ⟨_, rfl⟩
    simp only [dif_pos e1, hch x, dif_pos e2, hch (sdParamPartner (x, d)).1]
    have hinv := sdParamPartner_inv (x, d)
    exact Prod.ext (by rw [Prod.mk.eta, hinv]) (by rw [Prod.mk.eta, hinv])
  partner_face si hsi := by
    rcases si with ⟨s, d⟩; rcases mem_image.mp hsi with ⟨x, _, rfl⟩
    have e1 : ∃ z, sdTet x = sdTet z := ⟨x, rfl⟩
    simp only [dif_pos e1, sdTet_inj (Classical.choose_spec e1).symm]
    exact (sdParamPartner_face (x, d)).symm
  partner_unique s hsi d t htj e hf := by
    by_cases hne : (t, e) = (s, d)
    · exact Or.inl hne
    · right
      rcases mem_image.mp hsi with ⟨x, _, rfl⟩
      rcases mem_image.mp htj with ⟨y, _, rfl⟩
      have e1 : ∃ z, sdTet x = sdTet z := ⟨x, rfl⟩
      simp only [dif_pos e1, sdTet_inj (Classical.choose_spec e1).symm]
      have hxy := sdParamPartner_unique (x, d) (y, e) (fun h => hne (by
        rcases h with ⟨rfl, rfl⟩; rfl)) hf
      rw [show (sdParamPartner (x, d)).1 = y from (congrArg Prod.fst hxy).symm,
        show (sdParamPartner (x, d)).2 = e from (congrArg Prod.snd hxy).symm]
  partner_sgn si hsi := by
    rcases si with ⟨s, d⟩; rcases mem_image.mp hsi with ⟨x, _, rfl⟩
    have hch : ∀ z : SdParam M,
        Classical.choose (⟨z, rfl⟩ : ∃ z', sdTet z = sdTet z') = z := fun z =>
      sdTet_inj (Classical.choose_spec (⟨z, rfl⟩ : ∃ z', sdTet z = sdTet z')).symm
    have e1 : ∃ z, sdTet x = sdTet z := ⟨x, rfl⟩
    have e2 : ∃ z, sdTet (sdParamPartner (x, d)).1 = sdTet z := ⟨_, rfl⟩
    simp only [dif_pos e1, hch x, dif_pos e2, hch (sdParamPartner (x, d)).1, sdParamPartner_sgn]
    have hsame : (sdParamPartner (x, d)).2 = d := by
      by_cases hd : d.1 < 3
      · simp [sdParamPartner, dif_pos hd]
      · have hd3 : d = 3 := Fin.ext (by omega); subst hd3; simp [sdParamPartner]
    rw [hsame]; dsimp only [faceSign]; cases sdSgn x <;> cases (d.1 % 2 == 0) <;> simp
  dual_conn s₁ hs₁ s₂ hs₂ := by
    have hch : ∀ z : SdParam M,
        Classical.choose (⟨z, rfl⟩ : ∃ z', sdTet z = sdTet z') = z := fun z =>
      sdTet_inj (Classical.choose_spec (⟨z, rfl⟩ : ∃ z', sdTet z = sdTet z')).symm
    let step := fun a b : Fin 4 → SdV M =>
      a ∈ Finset.univ.image (@sdTet V _ _ M) ∧
        ∃ d : Fin 4, (if h : ∃ x : SdParam M, a = sdTet x then
          (sdTet (sdParamPartner (Classical.choose h, d)).1,
            (sdParamPartner (Classical.choose h, d)).2) else (a, d)).1 = b
    have hstep : ∀ (x : SdParam M) (d : Fin 4),
        step (sdTet x) (sdTet (sdParamPartner (x, d)).1) := fun x d =>
      ⟨mem_image_of_mem _ (mem_univ x), d, by
        have hex : ∃ z, sdTet x = sdTet z := ⟨x, rfl⟩; simp only [dif_pos hex, hch x]⟩
    have hsym : ∀ (t : {t // t ∈ M.tets}) (σ₁ σ₂ : Equiv.Perm (Fin 4)),
        Relation.ReflTransGen step (sdTet (t, σ₁)) (sdTet (t, σ₂)) := fun t σ₁ σ₂ => by
      have h1 : ∀ τ : Equiv.Perm (Fin 4),
          Relation.ReflTransGen step (sdTet (t, σ₁)) (sdTet (t, σ₁ * τ)) := fun τ =>
        perm_adjSwap_induction
          (P := fun τ => Relation.ReflTransGen step (sdTet (t, σ₁)) (sdTet (t, σ₁ * τ)))
          (by rw [mul_one]) (fun ρ a ih => ih.trans (Relation.ReflTransGen.single (by
            have hs := hstep (t, σ₁ * ρ) a.castSucc
            have hlt : a.castSucc.1 < 3 := a.isLt
            simp only [sdParamPartner, dif_pos hlt, mul_assoc] at hs; exact hs))) τ
      have h2 := h1 (σ₁⁻¹ * σ₂); rwa [← mul_assoc, mul_inv_cancel, one_mul] at h2
    have hM : ∀ a b : Fin 4 → V, Relation.ReflTransGen
          (fun p q => p ∈ M.tets ∧ ∃ i : Fin 4, (M.partner (p, i)).1 = q) a b →
        ∀ (ha : a ∈ M.tets) (hb : b ∈ M.tets),
          Relation.ReflTransGen step (sdTet (⟨a, ha⟩, 1)) (sdTet (⟨b, hb⟩, 1)) := by
      intro a b hr; induction hr with
      | refl => intro _ _; exact Relation.ReflTransGen.refl
      | @tail c e _ hce ih =>
        intro ha he; rcases hce with ⟨hc, i, rfl⟩
        let σc : Equiv.Perm (Fin 4) := Equiv.swap i 3
        have hs := hstep (⟨c, hc⟩, σc) 3
        have hnot : ¬ (3 : Fin 4).1 < 3 := by omega
        simp only [sdParamPartner, dif_neg hnot, σc, Equiv.swap_apply_right] at hs
        exact (ih ha hc).trans ((hsym ⟨c, hc⟩ 1 σc).trans
          ((Relation.ReflTransGen.single hs).trans (hsym ⟨_, he⟩ (sdCrossPerm σc _) 1)))
    rcases mem_image.mp hs₁ with ⟨⟨t₁, σ₁⟩, _, rfl⟩
    rcases mem_image.mp hs₂ with ⟨⟨t₂, σ₂⟩, _, rfl⟩
    exact (hsym t₁ σ₁ 1).trans
      ((hM t₁.1 t₂.1 (M.dual_conn t₁.1 t₁.2 t₂.1 t₂.2) t₁.2 t₂.2).trans (hsym t₂ 1 σ₂))
private lemma isSdSimplex_iff {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    (S : Finset (SdV M)) :
    isSimplex (sdMan M) S ↔
      (∀ a ∈ S, ∀ b ∈ S, a.val ⊆ b.val ∨ b.val ⊆ a.val) ∧
      ∃ t ∈ M.tets, ∀ a ∈ S, a.val ⊆ Finset.univ.image t := by
  constructor
  · rintro ⟨tet, htet, hsub⟩
    rcases mem_image.mp htet with ⟨⟨t, σ⟩, _, rfl⟩
    refine ⟨fun a ha b hb => ?_, t.1, t.2, fun a ha => ?_⟩
    · rcases mem_image.mp (hsub ha) with ⟨d₁, _, rfl⟩
      rcases mem_image.mp (hsub hb) with ⟨d₂, _, rfl⟩; rcases le_total d₁ d₂ with h | h
      · left; intro v hv; rcases mem_image.mp hv with ⟨r, hr, rfl⟩
        exact mem_image_of_mem _ (mem_filter.mpr
          ⟨mem_univ r, le_trans (mem_filter.mp hr).2 h⟩)
      · right; intro v hv; rcases mem_image.mp hv with ⟨r, hr, rfl⟩
        exact mem_image_of_mem _ (mem_filter.mpr
          ⟨mem_univ r, le_trans (mem_filter.mp hr).2 h⟩)
    · rcases mem_image.mp (hsub ha) with ⟨d, _, rfl⟩
      intro v hv; rcases mem_image.mp hv with ⟨r, _, rfl⟩
      exact mem_image_of_mem t.1 (mem_univ (σ r))
  · rintro ⟨hchain, t, ht, hsub⟩
    let rk : Fin 4 → ℕ := fun i => (S.filter fun a => t i ∉ a.val).card
    let key : Fin 4 → ℕ := fun i => rk i * 5 + i.1
    have hkey : Function.Injective key := fun i j h => Fin.ext (by dsimp [key] at h; omega)
    let σ := sortPerm hkey
    have hrk_mono : ∀ r₁ r₂ : Fin 4, r₁ ≤ r₂ → rk (σ r₁) ≤ rk (σ r₂) := fun r₁ r₂ h => by
      rcases eq_or_lt_of_le h with rfl | hlt
      · exact le_rfl
      · have hlt_k : key (σ r₁) < key (σ r₂) := by
          have := sortTuple_strictMono hkey hlt
          rw [sortTuple_eq, sortTuple_eq] at this; exact this
        have := (σ r₁).isLt; have := (σ r₂).isLt; dsimp [key] at hlt_k; omega
    refine ⟨sdTet (⟨t, ht⟩, σ), mem_image_of_mem _ (mem_univ _), fun a ha => ?_⟩
    have hca : 1 ≤ a.val.card ∧ a.val.card ≤ 4 := ⟨Finset.card_pos.mpr a.nonempty,
       le_trans (Finset.card_le_card (hsub a ha)) (le_trans Finset.card_image_le (by simp))⟩
    let d : Fin 4 := ⟨a.val.card - 1, by omega⟩
    have hclosed : ∀ r₁ r₂ : Fin 4, r₁ ≤ r₂ → t (σ r₂) ∈ a.val → t (σ r₁) ∈ a.val := by
      intro r₁ r₂ hr h2; by_contra h1
      have hssub : (S.filter fun b => t (σ r₂) ∉ b.val) ⊂
          (S.filter fun b => t (σ r₁) ∉ b.val) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun b hb => ?_, fun he => ?_⟩
        · have hbS := (mem_filter.mp hb).1
          have hb2 := (mem_filter.mp hb).2
          refine mem_filter.mpr ⟨hbS, fun hb1 => ?_⟩
          rcases hchain a ha b hbS with hab | hba
          · exact hb2 (hab h2)
          · exact h1 (hba hb1)
        · have : a ∈ S.filter (fun b => t (σ r₂) ∉ b.val) := he ▸ mem_filter.mpr ⟨ha, h1⟩
          exact (mem_filter.mp this).2 h2
      exact absurd (Finset.card_lt_card hssub) (not_lt.mpr (hrk_mono r₁ r₂ hr))
    have heq_a : a = sdTet (⟨t, ht⟩, σ) d := by
      apply (show Function.Injective (@SdV.val V _ _ M) from fun u v h => by
        cases u; cases v; cases h; rfl)
      have hsub_a : a.val ⊆ (sdTet (⟨t, ht⟩, σ) d).val := by
        by_contra hnot
        have hex : ∃ v ∈ a.val, v ∉ (sdTet (⟨t, ht⟩, σ) d).val := by
          by_contra hall
          exact hnot fun v hv => Classical.byContradiction fun hn => hall ⟨v, hv, hn⟩
        rcases hex with ⟨v, hva, hvn⟩; rcases mem_image.mp (hsub a ha hva) with ⟨i, _, rfl⟩
        let r : Fin 4 := σ.symm i
        have hgt : d < r := by
          by_contra hle
          exact hvn (by
            have : t i = t (σ r) := by simp [r]
            rw [this]; exact mem_image_of_mem _
              (mem_filter.mpr ⟨mem_univ r, not_lt.mp hle⟩))
        have hall_le : (Finset.univ.filter fun c : Fin 4 => c ≤ r).image (t ∘ σ) ⊆ a.val := by
          intro w hw; rcases mem_image.mp hw with ⟨c, hc, rfl⟩
          exact hclosed c r (mem_filter.mp hc).2 (by simpa [r] using hva)
        have hcl := Finset.card_le_card hall_le
        rw [Finset.card_image_of_injective _ ((M.mono t ht).injective.comp σ.injective)] at hcl
        have hrc : (Finset.univ.filter fun c : Fin 4 => c ≤ r).card = r.1 + 1 := by
          rcases fin4_eq r with h | h | h | h <;> rw [h] <;> rfl
        rw [hrc] at hcl
        have : d.1 < r.1 := hgt; dsimp [d] at this; omega
      exact Finset.eq_of_subset_of_card_le hsub_a (by rw [sdTet_card]; dsimp [d]; omega)
    rw [heq_a]; exact mem_image_of_mem _ (mem_univ d)
private def sdProj {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V} (s : SdV M) : V :=
  s.val.min' s.nonempty
private lemma sdProj_mem {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V} (s : SdV M) :
    sdProj s ∈ s.val :=
  Finset.min'_mem s.val s.nonempty
private def sdSing {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V} (v : V)
    (hv : isSimplex M {v}) : SdV M :=
  ⟨{v}, Finset.singleton_nonempty v, hv⟩
private lemma sdProj_isSimplicial {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V) :
    IsSimplicial (sdMan M) M sdProj := by
  intro S hS; rcases (isSdSimplex_iff S).mp hS with ⟨_, t, ht, hsub⟩
  refine ⟨t, ht, fun v hv => ?_⟩
  rcases mem_image.mp hv with ⟨a, ha, rfl⟩; exact hsub a ha (sdProj_mem a)
private lemma eval3_sdProj {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    (M : PMan3 V) {u : Cochain V 3 R} (hu : IsCocycle M u) :
    eval3 (sdMan M) (pullback sdProj u) = eval3 M u := by
  have hcb := pullback_isCobound3 (sdProj_isSimplicial M) (isCobound3_sub_alt hu)
  rw [show eval3 (sdMan M) (pullback sdProj u) =
      eval3 (sdMan M) (pullback sdProj (altCochain u)) from
    eval3_eq_of_isCobound3 hcb]
  change ∑ s ∈ Finset.univ.image (@sdTet V _ _ M),
    boolSgn R ((sdMan M).sgn s) * altCochain u (sdProj ∘ s) = _
  rw [Finset.sum_image fun _ _ _ _ h => sdTet_inj h, Fintype.sum_prod_type]
  change _ = ∑ t ∈ M.tets, boolSgn R (M.sgn t) * u t; rw [← Finset.sum_attach M.tets]
  refine Fintype.sum_congr _ _ fun t => ?_
  have hsgn : ∀ x : SdParam M, (sdMan M).sgn (sdTet x) = sdSgn x := fun x => by
    have hex : ∃ y, sdTet x = sdTet y := ⟨x, rfl⟩
    change (if h : ∃ y, sdTet x = sdTet y then sdSgn (Classical.choose h) else true) = _
    rw [dif_pos hex, sdTet_inj (Classical.choose_spec hex).symm]
  rw [Fintype.sum_eq_single revPerm4]
  · rw [hsgn]
    have hcomp : sdProj ∘ sdTet (t, revPerm4) = t.1 ∘ revPerm4 := by
      funext d; apply le_antisymm
      · exact Finset.min'_le (sdTet (t, revPerm4) d).val _
          (mem_image_of_mem (t.1 ∘ revPerm4)
            (mem_filter.mpr ⟨mem_univ d, le_rfl⟩))
      · refine Finset.le_min' (sdTet (t, revPerm4) d).val (sdTet (t, revPerm4) d).nonempty _
          fun v hv => ?_
        rcases mem_image.mp hv with ⟨r, hr, rfl⟩
        have hle : revPerm4 d ≤ revPerm4 r := by
          have hrd : r.1 ≤ d.1 := Fin.le_def.mp (mem_filter.mp hr).2
          exact Fin.le_def.mpr (show 3 - d.1 ≤ 3 - r.1 by omega)
        exact (M.mono t.1 t.2).monotone hle
    have hrs : permSignR ℤ revPerm4 = 1 := by simp [permSignR, revPerm4_sign]
    have hrsR : permSignR R revPerm4 = 1 := by simp [permSignR, revPerm4_sign]
    have hsg : sdSgn (t, revPerm4) = M.sgn t.1 := by
      simp only [sdSgn, hrs]; cases M.sgn t.1 <;> rfl
    rw [hsg, hcomp, altCochain_comp_perm, hrsR, one_mul, altCochain_strictMono u (M.mono t.1 t.2)]
  · intro σ hσ
    let g : Fin 4 → V := sdProj ∘ sdTet (t, σ)
    have hnot : ¬ Function.Injective g := by
      intro hinj
      have hanti : StrictAnti g := fun d₁ d₂ hd => by
        have hle : g d₂ ≤ g d₁ := Finset.min'_subset (sdTet (t, σ) d₁).nonempty fun v hv => by
          rcases mem_image.mp hv with ⟨r, hr, rfl⟩
          exact mem_image_of_mem _
            (mem_filter.mpr ⟨mem_univ r, le_trans (mem_filter.mp hr).2 hd.le⟩)
        exact lt_of_le_of_ne hle fun he => hd.ne (hinj he).symm
      have hf : ∀ d : Fin 4, ∃ i : Fin 4, g d = t.1 i := fun d => by
        rcases mem_image.mp (sdProj_mem (sdTet (t, σ) d)) with ⟨r, _, hr⟩
        exact ⟨σ r, hr.symm⟩
      let idx : Fin 4 → Fin 4 := fun d => Classical.choose (hf d)
      have hidx_eq : ∀ d, g d = t.1 (idx d) := fun d => Classical.choose_spec (hf d)
      have hidx_anti : StrictAnti idx := fun d₁ d₂ hd => by
        by_contra hge
        exact not_le_of_gt (hanti hd)
          (hidx_eq d₁ ▸ hidx_eq d₂ ▸ (M.mono t.1 t.2).monotone (not_lt.mp hge))
      have hidx_val : ∀ d : Fin 4, idx d = revPerm4 d := by
        have a01 : (idx 1).1 < (idx 0).1 := hidx_anti (by omega : (0 : Fin 4) < 1)
        have a12 : (idx 2).1 < (idx 1).1 := hidx_anti (by omega : (1 : Fin 4) < 2)
        have a23 : (idx 3).1 < (idx 2).1 := hidx_anti (by omega : (2 : Fin 4) < 3)
        have := (idx 0).isLt
        intro d; rcases fin4_eq d with rfl | rfl | rfl | rfl <;>
          exact Fin.ext (by dsimp [revPerm4]; omega)
      have hσ_eq : σ = revPerm4 := Equiv.ext fun d => by
        have hge : ∀ (d' r : Fin 4), r ≤ d' → revPerm4 d' ≤ σ r := fun d' r hr => by
          have hle : g d' ≤ t.1 (σ r) := Finset.min'_le _ _
            (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ r, hr⟩))
          rw [hidx_eq d', hidx_val d'] at hle
          by_contra hlt; exact not_lt_of_ge hle (M.mono t.1 t.2 (not_le.mp hlt))
        rcases mem_image.mp (sdProj_mem (sdTet (t, σ) d)) with ⟨r, hr, hr_eq⟩
        have hrd : r ≤ d := (mem_filter.mp hr).2
        have hsr : σ r = revPerm4 d :=
          (M.mono t.1 t.2).injective (hr_eq.trans ((hidx_eq d).trans (congrArg t.1 (hidx_val d))))
        rcases eq_or_lt_of_le hrd with rfl | hlt
        · exact hsr
        · have hge' : revPerm4 r ≤ σ r := hge r r le_rfl; rw [hsr] at hge'
          have h1 : 3 - r.1 ≤ 3 - d.1 := Fin.le_def.mp hge'
          have h2 : r.1 < d.1 := Fin.lt_def.mp hlt; omega
      exact hσ hσ_eq
    rw [altCochain_not_inj u hnot, mul_zero]
private lemma sd_h1_preserve {V R : Type} [LinearOrder V] [Fintype V] [CommRing R]
    {M : PMan3 V} {a₀ : Cochain V 1 R} (hbase : ∀ u : Cochain V 1 R, IsCocycle M u →
      ∃ c : R, IsCobound1On (isSimplex M) (u - c • a₀))
    {z : Cochain (SdV M) 1 R} (hz : IsCocycle (sdMan M) z) :
    ∃ c : R, IsCobound1On (isSimplex (sdMan M)) (z - c • pullback sdProj a₀) := by
  have hsd1 : ∀ {s₁ s₂ : SdV M}, s₁.val ⊆ s₂.val → isSimplex (sdMan M) (Finset.univ.image ![s₁,
    s₂]) :=
    fun {s₁ s₂} h12 => by
      rcases s₂.simplex with ⟨t, ht, hst⟩
      refine (isSdSimplex_iff _).mpr ⟨fun a ha b hb => ?_, t, ht, fun a ha => ?_⟩
      · rcases mem_image.mp ha with ⟨i, _, rfl⟩
        rcases mem_image.mp hb with ⟨j, _, rfl⟩
        fin_cases i <;> fin_cases j <;> simp [h12]
      · rcases mem_image.mp ha with ⟨i, _, rfl⟩
        fin_cases i
        · exact h12.trans hst
        · exact hst
  have hsd2 : ∀ {s₁ s₂ s₃ : SdV M}, s₁.val ⊆ s₂.val → s₂.val ⊆ s₃.val →
      z ![s₂, s₃] - z ![s₁, s₃] + z ![s₁, s₂] = 0 := fun {s₁ s₂ s₃} h12 h23 => by
    rcases s₃.simplex with ⟨t, ht, hst⟩
    have h := hz ![s₁, s₂, s₃] ((isSdSimplex_iff _).mpr ⟨fun a ha b hb => by
      rcases mem_image.mp ha with ⟨i, _, rfl⟩
      rcases mem_image.mp hb with ⟨j, _, rfl⟩
      fin_cases i <;> fin_cases j <;> simp [h12, h23, h12.trans h23],
      t, ht, fun a ha => by
      rcases mem_image.mp ha with ⟨i, _, rfl⟩
      fin_cases i
      · exact (h12.trans h23).trans hst
      · exact h23.trans hst
      · exact hst⟩)
    rw [cobound1_apply] at h
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail] at h
    exact h
  classical
  let u : Cochain V 1 R := fun w =>
    if hw : isSimplex M {w 0, w 1} then
      let s01 : SdV M := ⟨{w 0, w 1}, ⟨w 0, by simp⟩, hw⟩
      let s0 : SdV M := sdSing (w 0) (isSimplex_mono hw (by intro x hx; simp_all))
      let s1 : SdV M := sdSing (w 1) (isSimplex_mono hw (by intro x hx; simp_all))
      z ![s0, s01] - z ![s1, s01]
    else 0
  have hu_sub : ∀ (w : Fin 2 → V) (S : SdV M) (h0 : w 0 ∈ S.val) (h1 : w 1 ∈ S.val),
      u w = z ![sdSing (w 0) (isSimplex_mono S.simplex (Finset.singleton_subset_iff.mpr h0)), S] -
        z ![sdSing (w 1) (isSimplex_mono S.simplex (Finset.singleton_subset_iff.mpr h1)), S] := by
    intro w S h0 h1
    have hsub : ({w 0, w 1} : Finset V) ⊆ S.val := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact h0
      · exact (mem_singleton.mp hx) ▸ h1
    have hw : isSimplex M {w 0, w 1} := isSimplex_mono S.simplex hsub
    let s01 : SdV M := ⟨{w 0, w 1}, ⟨w 0, by simp⟩, hw⟩
    let s0 : SdV M := sdSing (w 0) (isSimplex_mono S.simplex (Finset.singleton_subset_iff.mpr h0))
    let s1 : SdV M := sdSing (w 1) (isSimplex_mono S.simplex (Finset.singleton_subset_iff.mpr h1))
    have c0 := hsd2 (s₁ := s0) (s₂ := s01) (s₃ := S)
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)) hsub
    have c1 := hsd2 (s₁ := s1) (s₂ := s01) (s₃ := S)
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      hsub
    dsimp only [u]; rw [dif_pos hw]; linear_combination c0 - c1
  have hu_coc : IsCocycle M u := fun w hw => by
    let S : SdV M := ⟨Finset.univ.image w, ⟨w 0, mem_image_of_mem w (mem_univ 0)⟩, hw⟩
    have hm : ∀ i : Fin 3, w i ∈ S.val := fun i => mem_image_of_mem w (mem_univ i)
    rw [cobound1_apply, hu_sub ![w 1, w 2] S (hm 1) (hm 2),
      hu_sub ![w 0, w 2] S (hm 0) (hm 2), hu_sub ![w 0, w 1] S (hm 0) (hm 1)]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rcases hbase u hu_coc with ⟨c, g, hg⟩
  let f : SdV M → R := fun s =>
    g (sdProj s) + z ![sdSing (sdProj s)
      (isSimplex_mono s.simplex (Finset.singleton_subset_iff.mpr (sdProj_mem s))), s]
  refine ⟨c, f, fun w hw => ?_⟩
  rcases (isSdSimplex_iff _).mp hw with ⟨hchain, _⟩
  have hrel : ∀ (a b : SdV M), a.val ⊆ b.val →
      z ![a, b] - c • a₀ ![sdProj a, sdProj b] = f b - f a := fun a b hab => by
    have hpa : sdProj a ∈ b.val := hab (sdProj_mem a)
    have hpb : sdProj b ∈ b.val := sdProj_mem b
    let sa := sdSing (sdProj a) (isSimplex_mono a.simplex
      (Finset.singleton_subset_iff.mpr (sdProj_mem a)))
    let sb := sdSing (sdProj b) (isSimplex_mono b.simplex
      (Finset.singleton_subset_iff.mpr hpb))
    have h1 := hsd2 (s₁ := sa) (s₂ := a) (s₃ := b)
      (Finset.singleton_subset_iff.mpr (sdProj_mem a)) hab
    have h2 := hu_sub ![sdProj a, sdProj b] b hpa hpb
    have h3 := hg ![sdProj a, sdProj b] (isSimplex_mono b.simplex fun x hx => by
      rcases mem_image.mp hx with ⟨i, _, rfl⟩; fin_cases i <;> assumption)
    simp only [Pi.sub_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h2 h3
    change z ![a, b] - c * a₀ ![sdProj a, sdProj b] =
      (g (sdProj b) + z ![sb, b]) - (g (sdProj a) + z ![sa, a])
    rw [smul_eq_mul] at h3
    have h1' : z ![a, b] - z ![sa, b] + z ![sa, a] = 0 := h1
    have h2' : u ![sdProj a, sdProj b] = z ![sa, b] - z ![sb, b] := h2
    linear_combination h1' - h2' + h3
  have ew : w = ![w 0, w 1] := by funext i; fin_cases i <;> rfl
  have ep : sdProj ∘ w = ![sdProj (w 0), sdProj (w 1)] := by funext i; fin_cases i <;> rfl
  rcases hchain (w 0) (mem_image_of_mem w (mem_univ 0))
    (w 1) (mem_image_of_mem w (mem_univ 1)) with h01 | h10
  · simp only [Pi.sub_apply, Pi.smul_apply, pullback, ep]
    have hr := hrel (w 0) (w 1) h01; rw [← ew] at hr; exact hr
  · have hzz : z ![w 0, w 1] = -z ![w 1, w 0] := by
      have c1 := hsd2 (s₁ := w 1) (s₂ := w 1) (s₃ := w 1) Finset.Subset.rfl Finset.Subset.rfl
      rcases (w 0).simplex with ⟨t, ht, hst⟩
      have c2 := hz ![w 1, w 0, w 1] ((isSdSimplex_iff _).mpr ⟨fun a ha b hb => by
        rcases mem_image.mp ha with ⟨i, _, rfl⟩
        rcases mem_image.mp hb with ⟨j, _, rfl⟩
        fin_cases i <;> fin_cases j <;> simp [h10],
        t, ht, fun a ha => by
        rcases mem_image.mp ha with ⟨i, _, rfl⟩
        fin_cases i <;> first | exact h10.trans hst | exact hst⟩)
      rw [cobound1_apply] at c2
      have c2' : z ![w 0, w 1] - z ![w 1, w 1] + z ![w 1, w 0] = 0 := by simpa using c2
      linear_combination c2' + c1
    have haa : c • a₀ ![sdProj (w 0), sdProj (w 1)] = -(c • a₀ ![sdProj (w 1), sdProj (w 0)]) := by
      have h1 := hrel (w 1) (w 0) h10
      have hsim01 : isSimplex M (Finset.univ.image ![sdProj (w 0), sdProj (w 1)]) :=
        isSimplex_mono (w 0).simplex fun x hx => by
          rcases mem_image.mp hx with ⟨i, _, rfl⟩
          fin_cases i
          · exact sdProj_mem (w 0)
          · exact h10 (sdProj_mem (w 1))
      have hsim10 : isSimplex M (Finset.univ.image ![sdProj (w 1), sdProj (w 0)]) :=
        isSimplex_mono (w 0).simplex fun x hx => by
          rcases mem_image.mp hx with ⟨i, _, rfl⟩
          fin_cases i
          · exact h10 (sdProj_mem (w 1))
          · exact sdProj_mem (w 0)
      have g1 := hg ![sdProj (w 0), sdProj (w 1)] hsim01
      have g2 := hg ![sdProj (w 1), sdProj (w 0)] hsim10
      have u1 := hu_sub ![sdProj (w 0), sdProj (w 1)] (w 0) (sdProj_mem (w 0))
        (h10 (sdProj_mem (w 1)))
      have u2 := hu_sub ![sdProj (w 1), sdProj (w 0)] (w 0) (h10 (sdProj_mem (w 1)))
        (sdProj_mem (w 0))
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one] at g1 g2 u1 u2 ⊢
      linear_combination u1 + u2 - g1 - g2
    have h10' := hrel (w 1) (w 0) h10; simp only [Pi.sub_apply, Pi.smul_apply, pullback, ep]
    have hzw : z w = -z ![w 1, w 0] := by rw [← hzz, ← ew]
    rw [hzw, haa]; simp only [smul_eq_mul] at h10' ⊢; linear_combination -h10'
private lemma sd_h1_zero {V R : Type} [LinearOrder V] [Fintype V] [CommRing R] {M : PMan3 V}
    (hbase : ∀ u : Cochain V 1 R, IsCocycle M u → IsCobound1On (isSimplex M) u)
    {z : Cochain (SdV M) 1 R} (hz : IsCocycle (sdMan M) z) :
    IsCobound1On (isSimplex (sdMan M)) z := by
  rcases sd_h1_preserve (a₀ := (0 : Cochain V 1 R))
    (fun u hu => ⟨0, by simpa using hbase u hu⟩) hz with ⟨c, f, hf⟩
  exact ⟨f, fun w hw => by simpa [pullback] using hf w hw⟩

/-! ### Section 5: Geometric realizations, the inverse-limit Peano continuum, and mesh bounds -/
private structure Geom {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V) where
  val : V → ℝ
  nonneg : ∀ v, 0 ≤ val v
  sum_one : ∑ v, val v = 1
  carrier : isSimplex M (Finset.univ.filter fun v => val v ≠ 0)
private lemma geom_ext {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {x y : Geom M} (h : ∀ v, x.val v = y.val v) : x = y := by
  have hv : x.val = y.val := funext h; cases x; cases y; cases hv; rfl
private instance geomTopSpace {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V) :
    TopologicalSpace (Geom M) :=
  TopologicalSpace.induced Geom.val inferInstance
private lemma geom_isInducing {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V) :
    Topology.IsInducing (@Geom.val V _ _ M) := ⟨rfl⟩
private lemma continuous_geom_val {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V) (v : V) :
    Continuous (fun x : Geom M => x.val v) :=
  (continuous_apply v).comp (geom_isInducing M).continuous
private lemma geom_le_one {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    (x : Geom M) (v : V) : x.val v ≤ 1 := by
  rw [← x.sum_one]; exact Finset.single_le_sum (fun w _ => x.nonneg w) (mem_univ v)
private instance geomT2 {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V) :
    T2Space (Geom M) :=
  (Topology.IsEmbedding.mk (geom_isInducing M) (fun _ _ h => geom_ext (congrFun h))).t2Space
private instance geomMetrizable {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V) :
    TopologicalSpace.MetrizableSpace (Geom M) :=
  (Topology.IsEmbedding.mk (geom_isInducing M)
    (fun _ _ h => geom_ext (congrFun h))).metrizableSpace
private instance geomCompact {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V) :
    CompactSpace (Geom M) := by
  let S : Set (V → ℝ) := { f | (∀ v, 0 ≤ f v) ∧ ∑ v, f v = 1 ∧
      ∃ t ∈ M.tets, ∀ v, v ∉ Finset.univ.image t → f v = 0 }
  have hS_eq : S = Set.range (@Geom.val V _ _ M) := by
    ext f; constructor
    · rintro ⟨h0, h1, t, ht, hsupp⟩
      refine ⟨⟨f, h0, h1, t, ht, fun v hv => ?_⟩, rfl⟩
      by_contra hnot; exact (mem_filter.mp hv).2 (hsupp v hnot)
    · rintro ⟨x, rfl⟩
      rcases x.carrier with ⟨t, ht, hsub⟩; refine ⟨x.nonneg, x.sum_one, t, ht, fun v hnot => ?_⟩
      by_contra hne
      exact hnot (hsub (mem_filter.mpr ⟨mem_univ v, hne⟩))
  have hS_closed : IsClosed S := by
    have h1 : IsClosed { f : V → ℝ | ∀ v, 0 ≤ f v } := by
      have : { f : V → ℝ | ∀ v, 0 ≤ f v } = ⋂ v : V, { f | 0 ≤ f v } := by ext f; simp
      rw [this]; exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
    have h2 : IsClosed { f : V → ℝ | ∑ v, f v = 1 } :=
      isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const
    have h3 : IsClosed { f : V → ℝ |
        ∃ t ∈ M.tets, ∀ v, v ∉ Finset.univ.image t → f v = 0 } := by
      classical
      have : { f : V → ℝ | ∃ t ∈ M.tets, ∀ v, v ∉ Finset.univ.image t → f v = 0 } =
          ⋃ t ∈ M.tets, ⋂ (v : V) (_ : v ∉ Finset.univ.image t), { f | f v = 0 } := by
        ext f; simp
      rw [this]; exact M.tets.finite_toSet.isClosed_biUnion fun t _ =>
        isClosed_iInter fun v => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply v) continuous_const
    exact h1.inter (h2.inter h3)
  have hbox : IsCompact (Set.univ.pi fun _ : V => Set.Icc (0 : ℝ) 1) := isCompact_univ_pi
    fun _ => isCompact_Icc
  have hsub : S ⊆ Set.univ.pi fun _ : V => Set.Icc (0 : ℝ) 1 := by
    rintro f ⟨h0, h1, _⟩ v -
    exact ⟨h0 v, h1 ▸ Finset.single_le_sum (fun w _ => h0 w) (mem_univ v)⟩
  have hK : IsCompact (Set.range (@Geom.val V _ _ M)) :=
    hS_eq ▸ hbox.of_isClosed_subset hS_closed hsub
  have hemb : Topology.IsEmbedding (@Geom.val V _ _ M) :=
    ⟨geom_isInducing M, fun _ _ h => geom_ext (congrFun h)⟩
  exact ⟨hemb.isCompact_iff.mpr (by simpa using hK)⟩
private noncomputable def geomVert {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    (v : V) (hv : isSimplex M {v}) : Geom M where
  val w := if w = v then 1 else 0
  nonneg w := by split_ifs <;> norm_num
  sum_one := by simp
  carrier := isSimplex_mono hv fun w hw => by
    have := (mem_filter.mp hw).2
    split_ifs at this with h
    · exact mem_singleton.mpr h
    · exact absurd rfl this
private lemma geom_exists_pos {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    (x : Geom M) : ∃ v : V, 0 < x.val v := by
  by_contra hall
  have h0 : ∑ v : V, x.val v = 0 := Finset.sum_eq_zero fun v _ =>
    le_antisymm (not_lt.mp fun h => hall ⟨v, h⟩) (x.nonneg v)
  linarith [x.sum_one]
private lemma geom_vertex_simplex {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    (x : Geom M) {v : V} (hv : x.val v ≠ 0) : isSimplex M {v} :=
  isSimplex_mono x.carrier (Finset.singleton_subset_iff.mpr
    (mem_filter.mpr ⟨mem_univ v, hv⟩))
private def subGeom {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V) (P : Set V) :
    Set (Geom M) :=
  { x | ∀ v, x.val v ≠ 0 → v ∈ P }
private lemma isClosed_subGeom {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V) (P : Set V) :
    IsClosed (subGeom M P) := by
  have heq : subGeom M P = ⋂ (v : V) (_ : v ∉ P), { x : Geom M | x.val v = 0 } := by
    ext x; simp only [subGeom, Set.mem_iInter]
    exact ⟨fun h v hv => Classical.byContradiction fun hne => hv (h v hne),
      fun h v hne => Classical.byContradiction fun hv => hne (h v hv)⟩
  rw [heq]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq (continuous_geom_val M v) continuous_const
private def edgeConn {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V) (P : Set V) : Prop :=
  (∃ v₀ ∈ P, isSimplex M {v₀}) ∧ ∀ a ∈ P, ∀ b ∈ P, isSimplex M {a} → isSimplex M {b} →
      Relation.ReflTransGen (fun u w => u ∈ P ∧ w ∈ P ∧ isSimplex M {u, w}) a b
private lemma isConnected_subGeom {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {P : Set V} (hP : edgeConn M P) : IsConnected (subGeom M P) := by
  classical
  rcases hP with ⟨⟨v₀, hv₀P, hv₀S⟩, hconn⟩
  have hv_mem : ∀ v ∈ P, ∀ hv : isSimplex M {v}, geomVert v hv ∈ subGeom M P :=
    fun v hvP _ w hw => by
      dsimp [geomVert] at hw; split_ifs at hw with h
      · exact h ▸ hvP
      · exact absurd rfl hw
  let segRel : Geom M → Geom M → Prop := fun x y =>
    ∃ S : Set (Geom M), S ⊆ subGeom M P ∧ IsPreconnected S ∧ x ∈ S ∧ y ∈ S
  have hseg : ∀ x y : Geom M, x ∈ subGeom M P → y ∈ subGeom M P →
      isSimplex M ((Finset.univ.filter fun v => x.val v ≠ 0) ∪
        (Finset.univ.filter fun v => y.val v ≠ 0)) →
      segRel x y := fun x y hx hy hxy => by
    let γ : Set.Icc (0 : ℝ) 1 → Geom M := fun s =>
      { val := fun v => (1 - s.1) * x.val v + s.1 * y.val v
        nonneg := fun v => add_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) (x.nonneg v))
          (mul_nonneg s.2.1 (y.nonneg v))
        sum_one := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, x.sum_one, y.sum_one]; ring
        carrier := isSimplex_mono hxy fun v hv => by
          have hne := (mem_filter.mp hv).2
          by_cases hxv : x.val v = 0
          · exact Finset.mem_union_right _ (mem_filter.mpr
              ⟨mem_univ v, fun hy0 => hne (by simp [hxv, hy0])⟩)
          · exact Finset.mem_union_left _ (mem_filter.mpr ⟨mem_univ v, hxv⟩) }
    have hγc : Continuous γ := (geom_isInducing M).continuous_iff.mpr
      (continuous_pi fun v =>
        ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const))
    refine ⟨Set.range γ, ?_, ?_, ⟨⟨0, by norm_num⟩, geom_ext fun v => by simp [γ]⟩,
      ⟨⟨1, by norm_num⟩, geom_ext fun v => by simp [γ]⟩⟩
    · rintro _ ⟨s, rfl⟩ v hv
      by_cases hxv : x.val v = 0
      · exact hy v fun hy0 => hv (by simp [γ, hxv, hy0])
      · exact hx v hxv
    · let γR : ℝ → Geom M := fun t => γ ⟨max 0 (min 1 t),
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
      have hγRc : Continuous γR := hγc.comp ((continuous_const.max
        (continuous_const.min continuous_id)).subtype_mk _)
      have heq : Set.range γ = γR '' Set.Icc (0 : ℝ) 1 := by
        ext z; constructor
        · rintro ⟨s, rfl⟩
          refine ⟨s.1, s.2, congrArg γ (Subtype.ext ?_)⟩
          change max 0 (min 1 s.1) = s.1; rw [min_eq_right s.2.2, max_eq_right s.2.1]
        · rintro ⟨t, _, rfl⟩; exact ⟨_, rfl⟩
      rw [heq]; exact isPreconnected_Icc.image γR hγRc.continuousOn
  have htrans : ∀ {a b c}, segRel a b → segRel b c → segRel a c := by
    rintro a b c ⟨S₁, h1s, h1c, ha, hb1⟩ ⟨S₂, h2s, h2c, hb2, hc⟩
    exact ⟨S₁ ∪ S₂, Set.union_subset h1s h2s, h1c.union b hb1 hb2 h2c, Or.inl ha, Or.inr hc⟩
  have hbase : ∀ x ∈ subGeom M P, segRel (geomVert v₀ hv₀S) x := fun x hx => by
    rcases geom_exists_pos x with ⟨v, hvpos⟩
    have hvne : x.val v ≠ 0 := ne_of_gt hvpos
    have hvP : v ∈ P := hx v hvne
    have hvS : isSimplex M {v} := geom_vertex_simplex x hvne
    have hgen : ∀ a b, Relation.ReflTransGen (fun u w => u ∈ P ∧ w ∈ P ∧ isSimplex M {u, w}) a b →
        ∀ (haP : a ∈ P) (hbP : b ∈ P) (haS : isSimplex M {a}) (hbS : isSimplex M {b}),
          segRel (geomVert a haS) (geomVert b hbS) := by
      intro a b hr; induction hr with
      | refl =>
        intro haP _ haS _; exact ⟨{geomVert a haS}, Set.singleton_subset_iff.mpr (hv_mem a haP haS),
          isPreconnected_singleton, rfl, rfl⟩
      | @tail c d _ hcd ih =>
        intro haP hbP haS hdS
        have hcS : isSimplex M {c} := isSimplex_mono hcd.2.2 (by intro u hu; simp_all)
        refine htrans (ih haP hcd.1 haS hcS) (hseg _ _ (hv_mem c hcd.1 hcS) (hv_mem d hbP hdS)
          (isSimplex_mono hcd.2.2 fun u hu => ?_))
        rcases Finset.mem_union.mp hu with h1 | h2 <;>
          (have hne := (mem_filter.mp ‹_›).2; dsimp [geomVert] at hne
           split_ifs at hne with h; · simp [h]
           · exact absurd rfl hne)
    refine htrans (hgen v₀ v (hconn v₀ hv₀P v hvP hv₀S hvS) hv₀P hvP hv₀S hvS)
      (hseg _ _ (hv_mem v hvP hvS) hx (isSimplex_mono x.carrier fun u hu => ?_))
    rcases Finset.mem_union.mp hu with h1 | h2
    · have hne := (mem_filter.mp h1).2; dsimp [geomVert] at hne
      split_ifs at hne with h
      · exact h ▸ mem_filter.mpr ⟨mem_univ v, hvne⟩
      · exact absurd rfl hne
    · exact h2
  refine ⟨⟨geomVert v₀ hv₀S, hv_mem v₀ hv₀P hv₀S⟩,
    isPreconnected_of_forall (geomVert v₀ hv₀S) fun x hx => ?_⟩
  rcases hbase x hx with ⟨S, hSs, hSc, h0, hxS⟩; exact ⟨S, hSs, h0, hxS, hSc⟩
private noncomputable def surgPinchV {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) (w : SurgV M pMap hp) (a : V) : ℝ :=
  match w.val with
  | Sum.inl b => if a = b then 1 else 0
  | Sum.inr tu => if a ∈ Finset.univ.image tu.1.1 then (1 : ℝ) / 4 else 0
private lemma surgPinchV_nonneg {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (w : SurgV M pMap hp) (a : V) : 0 ≤ surgPinchV hp w a := by
  rcases w with ⟨b | tu⟩ <;> dsimp [surgPinchV] <;> split_ifs <;> norm_num
private lemma surgPinchV_sum {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (w : SurgV M pMap hp) : ∑ a : V, surgPinchV hp w a = 1 := by
  rcases w with ⟨b | ⟨t, u⟩⟩
  · simp [surgPinchV]
  · simp only [surgPinchV, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun a : V => a ∈ Finset.univ.image t.1) =
        Finset.univ.image t.1 := by ext a; simp
    rw [hfilt, Finset.sum_const, Finset.card_image_of_injective _ (M.mono t.1 t.2).injective]
    norm_num
private lemma surgPinchV_emb_supp {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (t : {t // t ∈ M.tets}) (u : LensV (pMap t.1)) {a : V}
    (ha : surgPinchV hp (surgEmb hp t u) a ≠ 0) :
    a ∈ Finset.univ.image t.1 := by
  by_cases hm : u ∈ Finset.univ.image (sig0 (hp t.1 t.2))
  · rcases mem_image.mp hm with ⟨d, _, rfl⟩
    rw [surgEmb_sig0] at ha; dsimp [surgPinchV] at ha
    split_ifs at ha with h
    · exact h ▸ mem_image_of_mem t.1 (mem_univ d)
    · exact absurd rfl ha
  · simp only [surgEmb, dif_neg hm, surgPinchV] at ha
    split_ifs at ha with h
    · exact h
    · exact absurd rfl ha
private noncomputable def surgPinch {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (y : Geom (surgMan M pMap hp)) : Geom M where
  val a := ∑ w, y.val w * surgPinchV hp w a
  nonneg a := Finset.sum_nonneg fun w _ => mul_nonneg (y.nonneg w) (surgPinchV_nonneg hp w a)
  sum_one := by
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, surgPinchV_sum, mul_one, y.sum_one]
  carrier := by
    rcases y.carrier with ⟨tet, htet, hsub⟩; rcases mem_image.mp htet with ⟨x, _, rfl⟩
    refine ⟨x.1.1, x.1.2, fun a ha => ?_⟩
    have hne := (mem_filter.mp ha).2
    rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨w, _, hw⟩
    have hwy : y.val w ≠ 0 := left_ne_zero_of_mul hw
    have hwa : surgPinchV hp w a ≠ 0 := right_ne_zero_of_mul hw
    have hwm := hsub (mem_filter.mpr ⟨mem_univ w, hwy⟩)
    dsimp only [surgTet] at hwm; rw [sortTuple_image (surgRaw_inj hp x)] at hwm
    rcases mem_image.mp hwm with ⟨r, _, rfl⟩
    exact surgPinchV_emb_supp hp x.1 (x.2.1 r) hwa
private lemma continuous_surgPinch {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) :
    Continuous (surgPinch hp) :=
  (geom_isInducing M).continuous_iff.mpr (continuous_pi fun _ =>
    continuous_finsetSum _ fun w _ => (continuous_geom_val _ w).mul continuous_const)
private lemma surgPinch_pos_simp {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    (y : Geom (surgMan M pMap hp)) {w : SurgV M pMap hp} (hw : 0 < y.val w) :
    0 < (surgPinch hp y).val (surgSimp hp w) := by
  have hpos : 0 < surgPinchV hp w (surgSimp hp w) := by
    rcases w with ⟨b | ⟨t, u⟩⟩
    · simp [surgSimp, surgPinchV]
    · have hm : t.1 0 ∈ Finset.univ.image t.1 := mem_image_of_mem t.1 (mem_univ 0)
      dsimp only [surgSimp, surgPinchV]; rw [if_pos hm]; norm_num
  exact lt_of_lt_of_le (mul_pos hw hpos)
    (Finset.single_le_sum (f := fun w' => y.val w' * surgPinchV hp w' (surgSimp hp w))
      (fun w' _ => mul_nonneg (y.nonneg w') (surgPinchV_nonneg hp w' _)) (mem_univ w))
private lemma surgPinch_surjective {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) :
    Function.Surjective (surgPinch hp) := by
  intro z; rcases z.carrier with ⟨tv, htv, hsub⟩
  let t : {t // t ∈ M.tets} := ⟨tv, htv⟩
  let c : Fin 4 → ℝ := fun d => z.val (tv d)
  have hc0 : ∀ d, 0 ≤ c d := fun d => z.nonneg (tv d)
  have hcsum : ∑ d : Fin 4, c d = 1 := by
    rw [← Finset.sum_image (f := z.val) fun a _ b _ h => (M.mono tv htv).injective h]
    rw [← z.sum_one]; refine Finset.sum_subset (Finset.subset_univ _) fun a _ hnot => ?_
    by_contra hne
    exact hnot (hsub (mem_filter.mpr ⟨mem_univ a, hne⟩))
  obtain ⟨d₀, _, hd₀⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  have hmin : ∀ d : Fin 4, c d₀ ≤ c d := fun d => hd₀ d (mem_univ d)
  set L := lensMan (pMap tv) (hp tv htv)
  set cp := L.partner (sig0 (hp tv htv), d₀)
  have hcp_wp : cp.1 ∈ wpTets (hp tv htv) := wp_partner_sig0_mem (hp tv htv) d₀
  have hface : cp.1 ∘ cp.2.succAbove = sig0 (hp tv htv) ∘ d₀.succAbove :=
    L.partner_face (sig0 (hp tv htv), d₀) (sig0_mem _)
  have hnot_s0 : cp.1 cp.2 ∉ Finset.univ.image (sig0 (hp tv htv)) :=
    wp_collar_fourth_not_mem (hp tv htv) d₀
  let f : Fin 4 → SurgV M pMap hp := surgEmb hp t ∘ cp.1
  have hfinj : Function.Injective f := surgRaw_inj hp ⟨t, ⟨cp.1, hcp_wp⟩⟩
  let lam : Fin 4 → ℝ := fun r =>
    if hr : r = cp.2 then 4 * c d₀
    else c (d₀.succAbove (Classical.choose (Fin.exists_succAbove_eq hr))) - c d₀
  have hlam0 : ∀ r, 0 ≤ lam r := fun r => by
    dsimp only [lam]; split_ifs with hr
    · linarith [hc0 d₀]
    · linarith [hmin (d₀.succAbove (Classical.choose (Fin.exists_succAbove_eq hr)))]
  have hlam_sa : ∀ a : Fin 3, lam (cp.2.succAbove a) = c (d₀.succAbove a) - c d₀ := fun a => by
    have hne : cp.2.succAbove a ≠ cp.2 := Fin.succAbove_ne cp.2 a; simp only [lam, dif_neg hne]
    rw [Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hne))]
  have hsum4 : ∀ (g : Fin 4 → ℝ) (j : Fin 4),
      ∑ r : Fin 4, g r = g j + ∑ a : Fin 3, g (j.succAbove a) := fun g j => by
    rw [← Finset.add_sum_erase _ _ (mem_univ j)]; congr 1
    have he : Finset.univ.erase j = Finset.univ.image j.succAbove := by
      ext r; simp only [Finset.mem_erase, mem_univ, and_true, mem_image, true_and]
      exact ⟨fun h => Fin.exists_succAbove_eq h, fun ⟨a, ha⟩ => ha ▸ Fin.succAbove_ne j a⟩
    rw [he, Finset.sum_image fun _ _ _ _ h => Fin.succAbove_right_injective h]
  have hlam1 : ∑ r : Fin 4, lam r = 1 := by
    rw [hsum4 lam cp.2]
    simp only [lam, ↓reduceDIte, hlam_sa, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    have hc4 := hsum4 c d₀; norm_num; linarith
  classical
  let yval : SurgV M pMap hp → ℝ := fun w =>
    if h : ∃ r : Fin 4, f r = w then lam (Classical.choose h) else 0
  have hyf : ∀ r : Fin 4, yval (f r) = lam r := fun r => by
    have hex : ∃ r', f r' = f r := ⟨r, rfl⟩
    simp only [yval, dif_pos hex, hfinj (Classical.choose_spec hex)]
  let y : Geom (surgMan M pMap hp) :=
    { val := yval
      nonneg := fun w => by
        dsimp only [yval]; by_cases h : ∃ r, f r = w
        · rw [dif_pos h]; exact hlam0 _
        · rw [dif_neg h]
      sum_one := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun w _ hw => by
          have hne : ¬ ∃ r, f r = w := fun ⟨r, hr⟩ =>
            hw (hr ▸ mem_image_of_mem f (mem_univ r))
          simp [yval, dif_neg hne]]
        rw [Finset.sum_image fun _ _ _ _ h => hfinj h]
        simp_rw [hyf]; exact hlam1
      carrier := by
        let x : SurgParam M pMap hp := ⟨t, ⟨cp.1, hcp_wp⟩⟩
        refine ⟨surgTet hp x, mem_image_of_mem _ (mem_univ x), fun w hw => ?_⟩
        dsimp only [surgTet]; rw [sortTuple_image (surgRaw_inj hp x)]
        have hne := (mem_filter.mp hw).2
        by_cases hex : ∃ r, f r = w
        · rcases hex with ⟨r, rfl⟩; exact mem_image_of_mem f (mem_univ r)
        · simp [yval, dif_neg hex] at hne }
  refine ⟨y, geom_ext fun a => ?_⟩
  change ∑ w, yval w * surgPinchV hp w a = z.val a
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun w _ hw => by
    have hne : ¬ ∃ r, f r = w := fun ⟨r, hr⟩ =>
      hw (hr ▸ mem_image_of_mem f (mem_univ r))
    simp [yval, dif_neg hne]]
  rw [Finset.sum_image fun _ _ _ _ h => hfinj h]
  simp_rw [hyf]
  rw [hsum4 (fun r => lam r * surgPinchV hp (f r) a) cp.2]
  have hf_cp : surgPinchV hp (f cp.2) a = if a ∈ Finset.univ.image tv then (1 : ℝ) / 4 else 0 := by
    dsimp only [f, Function.comp_apply, surgEmb]; rw [dif_neg hnot_s0]; rfl
  have hf_sa : ∀ b : Fin 3, surgPinchV hp (f (cp.2.succAbove b)) a =
      if a = tv (d₀.succAbove b) then 1 else 0 := fun b => by
    change surgPinchV hp (surgEmb hp t ((cp.1 ∘ cp.2.succAbove) b)) a = _
    rw [hface]; change surgPinchV hp (surgEmb hp t (sig0 (hp tv htv) (d₀.succAbove b))) a = _
    rw [surgEmb_sig0]; rfl
  simp_rw [hf_cp, hf_sa, hlam_sa]
  have hlam_cp : lam cp.2 = 4 * c d₀ := by simp [lam]
  rw [hlam_cp]
  by_cases ham : a ∈ Finset.univ.image tv
  · simp only [if_pos ham]; rcases mem_image.mp ham with ⟨d, _, rfl⟩
    by_cases hdd : d = d₀
    · subst hdd
      have h0 : ∑ b : Fin 3, (c (d.succAbove b) - c d) *
          (if tv d = tv (d.succAbove b) then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ => by
          have hne : tv d ≠ tv (d.succAbove b) := fun h =>
            Fin.succAbove_ne d b ((M.mono tv htv).injective h).symm
          simp [hne]
      rw [h0]; dsimp [c]; ring
    · rcases Fin.exists_succAbove_eq hdd with ⟨b₀, rfl⟩
      rw [Finset.sum_eq_single b₀ (fun b _ hb => by
        have hne : tv (d₀.succAbove b₀) ≠ tv (d₀.succAbove b) := fun h =>
          hb (Fin.succAbove_right_injective ((M.mono tv htv).injective h)).symm
        simp [hne]) (fun h => absurd (mem_univ b₀) h)]
      simp only [↓reduceIte]; dsimp [c]; ring
  · simp only [if_neg ham, mul_zero, zero_add]
    have h0 : ∑ b : Fin 3, (c (d₀.succAbove b) - c d₀) *
        (if a = tv (d₀.succAbove b) then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun b _ => by
        have hne : a ≠ tv (d₀.succAbove b) := fun h =>
          ham (h ▸ mem_image_of_mem tv (mem_univ _))
        simp [hne]
    rw [h0]
    symm; by_contra hne; exact ham (hsub (mem_filter.mpr ⟨mem_univ a, hne⟩))
private lemma surgPinch_preimage_tet {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) (t₀ : {t // t ∈ M.tets}) :
    surgPinch hp ⁻¹' subGeom M (Finset.univ.image t₀.1 : Set V) =
      subGeom (surgMan M pMap hp) (Set.range (surgEmb hp t₀)) := by
  ext y; constructor
  · intro hy w hwy
    have hwpos : 0 < y.val w := lt_of_le_of_ne (y.nonneg w) hwy.symm; rcases w with ⟨a | ⟨t, u⟩⟩
    · have hapos : 0 < (surgPinch hp y).val a :=
        lt_of_lt_of_le (by simp [surgPinchV, hwpos] : 0 < y.val ⟨Sum.inl a⟩ *
          surgPinchV hp ⟨Sum.inl a⟩ a)
          (Finset.single_le_sum (fun w' _ => mul_nonneg (y.nonneg w') (surgPinchV_nonneg hp w' a))
            (mem_univ _))
      have ham : a ∈ Finset.univ.image t₀.1 := hy a (ne_of_gt hapos)
      rcases mem_image.mp ham with ⟨d, _, rfl⟩
      exact ⟨sig0 (hp t₀.1 t₀.2) d, surgEmb_sig0 hp t₀ d⟩
    · have hsub : Finset.univ.image t.1 ⊆ Finset.univ.image t₀.1 := by
        intro a ha
        have hapos : 0 < (surgPinch hp y).val a :=
          lt_of_lt_of_le (mul_pos hwpos (by simp only [surgPinchV, if_pos ha]; norm_num))
            (Finset.single_le_sum (fun w' _ => mul_nonneg (y.nonneg w')
              (surgPinchV_nonneg hp w' a)) (mem_univ _))
        exact hy a (ne_of_gt hapos)
      have him_eq : Finset.univ.image t.1 = Finset.univ.image t₀.1 :=
        Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_image_of_injective _ (M.mono t₀.1 t₀.2).injective,
            Finset.card_image_of_injective _ (M.mono t.1 t.2).injective])
      have ht : t = t₀ := Subtype.ext
        (strictMono_eq_of_image_eq (M.mono t.1 t.2) (M.mono t₀.1 t₀.2) him_eq)
      subst ht; exact ⟨u.1, by simp only [surgEmb, dif_neg u.2]⟩
  · intro hy a ha; rcases Finset.exists_ne_zero_of_sum_ne_zero ha with ⟨w, _, hw⟩
    rcases hy w (left_ne_zero_of_mul hw) with ⟨u, rfl⟩
    exact surgPinchV_emb_supp hp t₀ u (right_ne_zero_of_mul hw)
private lemma edgeConn_surgEmb_range {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t) (t₀ : {t // t ∈ M.tets}) :
    edgeConn (surgMan M pMap hp) (Set.range (surgEmb hp t₀)) := by
  let P := Set.range (surgEmb hp t₀)
  let R := fun u w : SurgV M pMap hp =>
    u ∈ P ∧ w ∈ P ∧ isSimplex (surgMan M pMap hp) {u, w}
  have hin_tet : ∀ (q : LensParam (pMap t₀.1)), q ≠ sig0Param (hp t₀.1 t₀.2) → ∀ r₁ r₂ : Fin 4,
        Relation.ReflTransGen R
          (surgEmb hp t₀ (lensTet (hp t₀.1 t₀.2) q.1 q.2.1 q.2.2 r₁))
          (surgEmb hp t₀ (lensTet (hp t₀.1 t₀.2) q.1 q.2.1 q.2.2 r₂)) := by
    intro q hq r₁ r₂
    let qt := lensTet (hp t₀.1 t₀.2) q.1 q.2.1 q.2.2
    have hq_wp : qt ∈ wpTets (hp t₀.1 t₀.2) := Finset.mem_erase.mpr
      ⟨fun h => hq (lensTet_inj (hp t₀.1 t₀.2) h), mem_image_of_mem _ (mem_univ q)⟩
    refine Relation.ReflTransGen.single ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ?_⟩
    have him : ({surgEmb hp t₀ (qt r₁), surgEmb hp t₀ (qt r₂)} : Finset _) =
        ({qt r₁, qt r₂} : Finset _).image (surgEmb hp t₀) := by simp
    rw [him]; exact isSurgSimplex_emb hp t₀ ⟨qt, hq_wp, fun u hu => by
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl <;> exact mem_image_of_mem qt (mem_univ _)⟩
  have hdual : ∀ q₁ q₂ : LensParam (pMap t₀.1),
      q₁ ≠ sig0Param (hp t₀.1 t₀.2) → q₂ ≠ sig0Param (hp t₀.1 t₀.2) →
      Relation.ReflTransGen R
        (surgEmb hp t₀ (lensTet (hp t₀.1 t₀.2) q₁.1 q₁.2.1 q₁.2.2 0))
        (surgEmb hp t₀ (lensTet (hp t₀.1 t₀.2) q₂.1 q₂.2.1 q₂.2.2 0)) := by
    intro q₁ q₂ h1 h2
    refine Relation.ReflTransGen.head_induction_on
      (wp_param_dual_conn (hp t₀.1 t₀.2) q₁ q₂ h1 h2) Relation.ReflTransGen.refl ?_
    intro a b hab _ ih; rcases hab with ⟨ha, hb, d, hba⟩
    have hf := congrFun (lensParamPartner_face (hp t₀.1 t₀.2) (a, d)) 0
    dsimp only [Function.comp_apply] at hf
    have hmid : surgEmb hp t₀ (lensTet (hp t₀.1 t₀.2) a.1 a.2.1 a.2.2 (d.succAbove 0)) =
        surgEmb hp t₀ (lensTet (hp t₀.1 t₀.2) b.1 b.2.1 b.2.2
          ((lensParamPartner (hp t₀.1 t₀.2) (a, d)).2.succAbove 0)) := by
      rw [← hba]; exact congrArg (surgEmb hp t₀) hf.symm
    have hstep1 := hin_tet a ha 0 (d.succAbove 0); rw [hmid] at hstep1
    exact hstep1.trans ((hin_tet b hb _ 0).trans ih)
  have hv_q : ∀ u : LensV (pMap t₀.1), isSimplex (surgMan M pMap hp) {surgEmb hp t₀ u} →
      ∃ (q : LensParam (pMap t₀.1)) (r : Fin 4),
        q ≠ sig0Param (hp t₀.1 t₀.2) ∧ lensTet (hp t₀.1 t₀.2) q.1 q.2.1 q.2.2 r = u := by
    intro u _
    have h1 : isSimplex (lensMan _ (hp t₀.1 t₀.2)) {u} := by
      rcases ‹isSimplex (surgMan M pMap hp) {surgEmb hp t₀ u}› with ⟨tet, htet, hsub⟩
      rcases mem_image.mp htet with ⟨x, _, rfl⟩
      have hm := hsub (Finset.mem_singleton_self _)
      dsimp only [surgTet] at hm; rw [sortTuple_image (surgRaw_inj hp x)] at hm
      rcases mem_image.mp hm with ⟨r, _, hr⟩
      by_cases hxt : x.1 = t₀
      · rcases x with ⟨tx, qx⟩; dsimp only at hxt hr; subst hxt
        have hu := surgEmb_inj hp tx hr
        exact ⟨qx.1, (Finset.mem_erase.mp qx.2).2, Finset.singleton_subset_iff.mpr
          (hu ▸ mem_image_of_mem qx.1 (mem_univ r))⟩
      · have hev : surgEmb hp t₀ u ∈ extVerts hp t₀ := hr ▸ emb_mem_extVerts_of_ne hp hxt _
        have hms : u ∈ Finset.univ.image (sig0 (hp t₀.1 t₀.2)) := by
          by_contra hn; simp only [surgEmb, dif_neg hn] at hev; exact hev ⟨⟨u, hn⟩, rfl⟩
        exact ⟨sig0 (hp t₀.1 t₀.2), sig0_mem _, Finset.singleton_subset_iff.mpr hms⟩
    rcases isWpSimplex_of_card_le_three (hp t₀.1 t₀.2) h1 (by simp) with ⟨qt, hqt, hsub⟩
    rcases mem_image.mp (Finset.mem_erase.mp hqt).2 with ⟨q, _, rfl⟩
    rcases mem_image.mp (hsub (Finset.mem_singleton_self u)) with ⟨r, _, hr⟩
    refine ⟨q, r, ?_, hr⟩
    rintro rfl; exact (Finset.mem_erase.mp hqt).1 rfl
  have h0S : isSimplex (surgMan M pMap hp) {surgEmb hp t₀ (sig0 (hp t₀.1 t₀.2) 0)} := by
    rw [← Finset.image_singleton]
    exact isSurgSimplex_emb hp t₀ (isWpSimplex_of_card_le_three (hp t₀.1 t₀.2)
      ⟨sig0 (hp t₀.1 t₀.2), sig0_mem _, Finset.singleton_subset_iff.mpr
        (mem_image_of_mem _ (mem_univ 0))⟩ (by simp))
  refine ⟨⟨_, ⟨_, rfl⟩, h0S⟩, fun a haP b hbP haS hbS => ?_⟩
  rcases haP with ⟨ua, rfl⟩; rcases hbP with ⟨ub, rfl⟩; rcases hv_q ua haS with ⟨qa, ra, hqa, rfl⟩
  rcases hv_q ub hbS with ⟨qb, rb, hqb, rfl⟩
  exact (hin_tet qa hqa ra 0).trans ((hdual qa qb hqa hqb).trans (hin_tet qb hqb 0 rb))
private noncomputable def baryV {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    (s : SdV M) (a : V) : ℝ :=
  if a ∈ s.val then (s.val.card : ℝ)⁻¹ else 0
private lemma baryV_nonneg {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    (s : SdV M) (a : V) : 0 ≤ baryV s a := by
  dsimp [baryV]; split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · norm_num
private lemma baryV_sum {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    (s : SdV M) : ∑ a : V, baryV s a = 1 := by
  simp only [baryV, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr s.nonempty).ne')
private noncomputable def baryMap {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V)
    (y : Geom (sdMan M)) : Geom M where
  val a := ∑ s, y.val s * baryV s a
  nonneg a := Finset.sum_nonneg fun s _ => mul_nonneg (y.nonneg s) (baryV_nonneg s a)
  sum_one := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, baryV_sum, mul_one, y.sum_one]
  carrier := by
    rcases (isSdSimplex_iff _).mp y.carrier with ⟨_, t, ht, hsub⟩; refine ⟨t, ht, fun a ha => ?_⟩
    rcases Finset.exists_ne_zero_of_sum_ne_zero (mem_filter.mp ha).2 with ⟨s, _, hs⟩
    have hba := right_ne_zero_of_mul hs; dsimp [baryV] at hba
    have has : a ∈ s.val := by by_contra hn; simp [hn] at hba
    exact hsub s (mem_filter.mpr ⟨mem_univ s, left_ne_zero_of_mul hs⟩) has
private lemma continuous_baryMap {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V) :
    Continuous (baryMap M) :=
  (geom_isInducing M).continuous_iff.mpr (continuous_pi fun _ =>
    continuous_finsetSum _ fun s _ => (continuous_geom_val _ s).mul continuous_const)
private lemma baryMap_pos_proj {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    (y : Geom (sdMan M)) {s : SdV M} (hs : 0 < y.val s) :
    0 < (baryMap M y).val (sdProj s) := by
  have hb : 0 < baryV s (sdProj s) := by
    simp only [baryV, if_pos (sdProj_mem s), inv_pos, Nat.cast_pos, Finset.card_pos.mpr s.nonempty]
  exact lt_of_lt_of_le (mul_pos hs hb)
    (Finset.single_le_sum (fun s' _ => mul_nonneg (y.nonneg s') (baryV_nonneg s' (sdProj s)))
      (mem_univ s))
private lemma baryMap_surjective {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V) :
    Function.Surjective (baryMap M) := by
  intro z; rcases z.carrier with ⟨tv, htv, hsub⟩
  let t : {t // t ∈ M.tets} := ⟨tv, htv⟩
  let c : Fin 4 → ℝ := fun i => z.val (tv i)
  have hc0 : ∀ i, 0 ≤ c i := fun i => z.nonneg (tv i)
  have hcsum : ∑ i : Fin 4, c i = 1 := by
    rw [← Finset.sum_image (f := z.val) fun _ _ _ _ h => (M.mono tv htv).injective h, ← z.sum_one]
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ hnot => ?_
    by_contra hne; exact hnot (hsub (mem_filter.mpr ⟨mem_univ a, hne⟩))
  let keyL : Fin 4 → ℝ ×ₗ Fin 4 := fun i => toLex (-c i, i)
  have hkeyL : Function.Injective keyL := fun i j h => (Prod.mk.inj (ofLex.injective h)).2
  let σ : Equiv.Perm (Fin 4) := sortPerm hkeyL
  have hc_anti : ∀ r₁ r₂ : Fin 4, r₁ ≤ r₂ → c (σ r₂) ≤ c (σ r₁) := fun r₁ r₂ h => by
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · have hk := sortTuple_strictMono hkeyL hlt
      have ek1 := sortTuple_eq hkeyL r₁; have ek2 := sortTuple_eq hkeyL r₂; rw [ek1, ek2] at hk
      rcases Prod.Lex.lt_iff.mp hk with h1 | ⟨h1, _⟩
      · change -c (σ r₁) < -c (σ r₂) at h1; linarith
      · change -c (σ r₁) = -c (σ r₂) at h1; linarith
  let lam : Fin 4 → ℝ
    | 0 => c (σ 0) - c (σ 1)
    | 1 => 2 * (c (σ 1) - c (σ 2))
    | 2 => 3 * (c (σ 2) - c (σ 3))
    | 3 => 4 * c (σ 3)
  have hlam0 : ∀ d : Fin 4, 0 ≤ lam d := fun d => by
    fin_cases d <;> dsimp [lam]
    · linarith [hc_anti 0 1 (by omega)]
    · linarith [hc_anti 1 2 (by omega)]
    · linarith [hc_anti 2 3 (by omega)]
    · linarith [hc0 (σ 3)]
  have hsum4 : ∀ g : Fin 4 → ℝ, ∑ d : Fin 4, g d = g 0 + g 1 + g 2 + g 3 := fun g => by
    have hu : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by ext x; fin_cases x <;> simp
    rw [hu]; simp [add_assoc]
  have hlam1 : ∑ d : Fin 4, lam d = 1 := by
    have hcs : ∑ d : Fin 4, c (σ d) = 1 := by rw [Equiv.sum_comp σ c]; exact hcsum
    rw [hsum4] at hcs ⊢; dsimp [lam]; linarith
  let f : Fin 4 → SdV M := sdTet (t, σ)
  have hfinj : Function.Injective f := (sdTet_strictMono (t, σ)).injective
  classical
  let yval : SdV M → ℝ := fun s =>
    if h : ∃ d : Fin 4, f d = s then lam (Classical.choose h) else 0
  have hyf : ∀ d : Fin 4, yval (f d) = lam d := fun d => by
    have hex : ∃ d', f d' = f d := ⟨d, rfl⟩
    simp only [yval, dif_pos hex, hfinj (Classical.choose_spec hex)]
  let y : Geom (sdMan M) :=
    { val := yval
      nonneg := fun s => by
        dsimp only [yval]; by_cases h : ∃ d, f d = s
        · rw [dif_pos h]; exact hlam0 _
        · rw [dif_neg h]
      sum_one := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun s _ hs => by
          have hn : ¬ ∃ d, f d = s := fun ⟨d, hd⟩ =>
            hs (hd ▸ mem_image_of_mem f (mem_univ d))
          simp [yval, dif_neg hn],
          Finset.sum_image fun _ _ _ _ h => hfinj h]
        simp_rw [hyf]; exact hlam1
      carrier := ⟨f, mem_image_of_mem _ (mem_univ (t, σ)), fun s hs => by
        have hne := (mem_filter.mp hs).2
        by_cases hex : ∃ d, f d = s
        · rcases hex with ⟨d, rfl⟩; exact mem_image_of_mem f (mem_univ d)
        · simp [yval, dif_neg hex] at hne⟩ }
  refine ⟨y, geom_ext fun a => ?_⟩
  change ∑ s, yval s * baryV s a = z.val a
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun s _ hs => by
    have hn : ¬ ∃ d, f d = s := fun ⟨d, hd⟩ =>
      hs (hd ▸ mem_image_of_mem f (mem_univ d))
    simp [yval, dif_neg hn],
    Finset.sum_image fun _ _ _ _ h => hfinj h]
  simp_rw [hyf]
  by_cases ham : a ∈ Finset.univ.image tv
  · rcases mem_image.mp ham with ⟨i, _, rfl⟩
    let r : Fin 4 := σ.symm i
    have hi : tv i = tv (σ r) := by simp [r]
    rw [hi, hsum4]
    have hbv' : ∀ d : Fin 4, baryV (f d) (tv (σ r)) =
        if r ≤ d then ((d.1 + 1 : ℕ) : ℝ)⁻¹ else 0 := fun d => by
      have hm : tv (σ r) ∈ (f d).val ↔ r ≤ d := by
        simp only [f, sdTet, mem_image, mem_filter, mem_univ, true_and,
          Function.comp_apply]
        exact ⟨fun ⟨r', hr', he⟩ => (σ.injective ((M.mono tv htv).injective he)) ▸ hr',
          fun hr => ⟨r, hr, rfl⟩⟩
      by_cases h : r ≤ d
      · simp only [baryV, if_pos (hm.mpr h), if_pos h, f, sdTet_card]
      · simp only [baryV, if_neg (mt hm.mp h), if_neg h]
    simp only [hbv']; change _ = c (σ r)
    rcases fin4_eq r with hr | hr | hr | hr <;> rw [hr] <;>
      (dsimp [lam]; norm_num; ring)
  · refine (Finset.sum_eq_zero fun d _ => ?_).trans ?_
    · have hn : a ∉ (f d).val := fun h => by
        rcases mem_image.mp h with ⟨r, _, rfl⟩
        exact ham (mem_image_of_mem tv (mem_univ _))
      simp [baryV, if_neg hn]
    · symm; by_contra hne; exact ham (hsub (mem_filter.mpr ⟨mem_univ a, hne⟩))
private lemma baryMap_preimage_subGeom {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V)
    (P : Set V) :
    baryMap M ⁻¹' subGeom M P = subGeom (sdMan M) { s : SdV M | ∀ a ∈ s.val, a ∈ P } := by
  ext y; constructor
  · intro hy s hsy a has
    have hspos : 0 < y.val s := lt_of_le_of_ne (y.nonneg s) hsy.symm
    have hbpos : 0 < baryV s a := by
      simp only [baryV, if_pos has, inv_pos, Nat.cast_pos, Finset.card_pos.mpr s.nonempty]
    have hapos : 0 < (baryMap M y).val a := lt_of_lt_of_le (mul_pos hspos hbpos)
      (Finset.single_le_sum (fun s' _ => mul_nonneg (y.nonneg s') (baryV_nonneg s' a))
        (mem_univ s))
    exact hy a (ne_of_gt hapos)
  · intro hy a ha; rcases Finset.exists_ne_zero_of_sum_ne_zero ha with ⟨s, _, hs⟩
    have hba := right_ne_zero_of_mul hs; dsimp [baryV] at hba
    have has : a ∈ s.val := by by_contra hn; simp [hn] at hba
    exact hy s (left_ne_zero_of_mul hs) a has
private lemma isSdSimplex_pair {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {s₁ s₂ : SdV M} (h : s₁.val ⊆ s₂.val) : isSimplex (sdMan M) {s₁, s₂} := by
  rcases s₂.simplex with ⟨t, ht, hst⟩
  refine (isSdSimplex_iff _).mpr ⟨fun a ha b hb => ?_, t, ht, fun a ha => ?_⟩
  · simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [h]
  · simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl
    · exact h.trans hst
    · exact hst
private lemma edgeConn_sd {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {P : Set V} (hP : edgeConn M P) :
    edgeConn (sdMan M) { s : SdV M | ∀ a ∈ s.val, a ∈ P } := by
  rcases hP with ⟨⟨v₀, hv₀P, hv₀S⟩, hconn⟩
  let Q : Set (SdV M) := { s | ∀ a ∈ s.val, a ∈ P }
  let R := fun a b : SdV M => a ∈ Q ∧ b ∈ Q ∧ isSimplex (sdMan M) {a, b}
  have hs0 : sdSing v₀ hv₀S ∈ Q := fun a ha => (mem_singleton.mp ha) ▸ hv₀P
  have h0S : isSimplex (sdMan M) {sdSing v₀ hv₀S} := by
    simpa using isSdSimplex_pair (s₁ := sdSing v₀ hv₀S) (s₂ := sdSing v₀ hv₀S) Finset.Subset.rfl
  have hsing : ∀ a b (haP : a ∈ P) (hbP : b ∈ P) (haS : isSimplex M {a}) (hbS : isSimplex M {b}),
      Relation.ReflTransGen (fun u w => u ∈ P ∧ w ∈ P ∧ isSimplex M {u, w}) a b →
      Relation.ReflTransGen R (sdSing a haS) (sdSing b hbS) := by
    intro a b haP hbP haS hbS hrel
    induction hrel with
    | refl => exact Relation.ReflTransGen.refl
    | @tail c d _ hcd ih =>
      have hcS : isSimplex M {c} := isSimplex_mono hcd.2.2 (by intro u hu; simp_all)
      have hdS : isSimplex M {d} := isSimplex_mono hcd.2.2 (by intro u hu; simp_all)
      let scd : SdV M := ⟨{c, d}, ⟨c, by simp⟩, hcd.2.2⟩
      have hscdQ : scd ∈ Q := fun u hu => by
        rcases mem_insert.mp hu with rfl | hu
        · exact hcd.1
        · exact (mem_singleton.mp hu) ▸ hcd.2.1
      have h1 : R (sdSing c hcS) scd := ⟨fun u hu => (mem_singleton.mp hu) ▸ hcd.1, hscdQ,
         isSdSimplex_pair (by simp [sdSing, scd])⟩
      have h2 : R scd (sdSing d hdS) := ⟨hscdQ, fun u hu => (mem_singleton.mp hu) ▸ hcd.2.1,
         Finset.pair_comm (sdSing d hdS) scd ▸ isSdSimplex_pair (by simp [sdSing, scd])⟩
      exact (ih hcd.1 hcS).trans
        ((Relation.ReflTransGen.single h1).trans (Relation.ReflTransGen.single h2))
  refine ⟨⟨sdSing v₀ hv₀S, hs0, h0S⟩, fun s₁ hs₁ s₂ hs₂ _ _ => ?_⟩
  have hp1S : isSimplex M {sdProj s₁} :=
    isSimplex_mono s₁.simplex (Finset.singleton_subset_iff.mpr (sdProj_mem s₁))
  have hp2S : isSimplex M {sdProj s₂} :=
    isSimplex_mono s₂.simplex (Finset.singleton_subset_iff.mpr (sdProj_mem s₂))
  have hp1P : sdProj s₁ ∈ P := hs₁ _ (sdProj_mem s₁)
  have hp2P : sdProj s₂ ∈ P := hs₂ _ (sdProj_mem s₂)
  have h1 : R s₁ (sdSing (sdProj s₁) hp1S) := ⟨hs₁, fun u hu => (mem_singleton.mp hu) ▸ hp1P,
     Finset.pair_comm (sdSing (sdProj s₁) hp1S) s₁ ▸
       isSdSimplex_pair (Finset.singleton_subset_iff.mpr (sdProj_mem s₁))⟩
  have h2 : R (sdSing (sdProj s₂) hp2S) s₂ := ⟨fun u hu => (mem_singleton.mp hu) ▸ hp2P, hs₂,
     isSdSimplex_pair (Finset.singleton_subset_iff.mpr (sdProj_mem s₂))⟩
  exact (Relation.ReflTransGen.single h1).trans
    ((hsing _ _ hp1P hp2P hp1S hp2S (hconn _ hp1P _ hp2P hp1S hp2S)).trans
      (Relation.ReflTransGen.single h2))
private def AffineDiam {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V)
    (f : Geom M → ℝ) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∃ g : V → ℝ, (∀ x : Geom M, f x = ∑ v, x.val v * g v) ∧
    ∀ v₁ v₂ : V, isSimplex M {v₁, v₂} → |g v₁ - g v₂| ≤ D
private lemma affineDiam_self {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V) (v₀ : V) :
    AffineDiam M (fun x => x.val v₀) 1 := by
  refine ⟨by norm_num, fun v => if v = v₀ then 1 else 0, fun x => by simp, fun v₁ v₂ _ => ?_⟩
  dsimp only; split_ifs <;> norm_num
private lemma affineDiam_surgPinch {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    {f : Geom M → ℝ} {D : ℝ} (hf : AffineDiam M f D) :
    AffineDiam (surgMan M pMap hp) (f ∘ surgPinch hp) D := by
  rcases hf with ⟨hD, g, hfg, hgd⟩
  let g' : SurgV M pMap hp → ℝ := fun w => ∑ a : V, surgPinchV hp w a * g a
  refine ⟨hD, g', fun y => ?_, fun w₁ w₂ hw => ?_⟩
  · change f (surgPinch hp y) = _
    rw [hfg]; change ∑ a, (∑ w, y.val w * surgPinchV hp w a) * g a = _
    simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => by rw [← Finset.mul_sum]
  · rcases hw with ⟨tet, htet, hsub⟩; rcases mem_image.mp htet with ⟨x, _, rfl⟩
    have hm1 : w₁ ∈ Finset.univ.image (surgEmb hp x.1 ∘ x.2.1) := by
      rw [← sortTuple_image (surgRaw_inj hp x)]; exact hsub (by simp)
    have hm2 : w₂ ∈ Finset.univ.image (surgEmb hp x.1 ∘ x.2.1) := by
      rw [← sortTuple_image (surgRaw_inj hp x)]; exact hsub (by simp)
    rcases mem_image.mp hm1 with ⟨r₁, _, rfl⟩
    rcases mem_image.mp hm2 with ⟨r₂, _, rfl⟩
    have heq : g' (surgEmb hp x.1 (x.2.1 r₁)) - g' (surgEmb hp x.1 (x.2.1 r₂)) =
        ∑ a : V, ∑ b : V, surgPinchV hp (surgEmb hp x.1 (x.2.1 r₁)) a *
          surgPinchV hp (surgEmb hp x.1 (x.2.1 r₂)) b * (g a - g b) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_assoc]
      have s1 : ∑ a : V, ∑ b : V, surgPinchV hp (surgEmb hp x.1 (x.2.1 r₁)) a *
          (surgPinchV hp (surgEmb hp x.1 (x.2.1 r₂)) b * g a) =
          g' (surgEmb hp x.1 (x.2.1 r₁)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum, ← Finset.sum_mul, surgPinchV_sum, one_mul]
      have s2 : ∑ a : V, ∑ b : V, surgPinchV hp (surgEmb hp x.1 (x.2.1 r₁)) a *
          (surgPinchV hp (surgEmb hp x.1 (x.2.1 r₂)) b * g b) =
          g' (surgEmb hp x.1 (x.2.1 r₂)) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_mul, surgPinchV_sum, one_mul]
      rw [s1, s2]
    dsimp only [Function.comp_apply]; rw [heq]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _)
      (le_trans (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _) ?_)
    have hbd : ∀ a b : V,
        |surgPinchV hp (surgEmb hp x.1 (x.2.1 r₁)) a *
          surgPinchV hp (surgEmb hp x.1 (x.2.1 r₂)) b * (g a - g b)| ≤
        surgPinchV hp (surgEmb hp x.1 (x.2.1 r₁)) a *
          surgPinchV hp (surgEmb hp x.1 (x.2.1 r₂)) b * D := fun a b => by
      by_cases h0 : surgPinchV hp (surgEmb hp x.1 (x.2.1 r₁)) a *
          surgPinchV hp (surgEmb hp x.1 (x.2.1 r₂)) b = 0
      · simp [h0]
      · rw [abs_mul, abs_of_nonneg (mul_nonneg (surgPinchV_nonneg _ _ _)
          (surgPinchV_nonneg _ _ _))]
        refine mul_le_mul_of_nonneg_left (hgd a b ⟨x.1.1, x.1.2, fun c hc => ?_⟩)
          (mul_nonneg (surgPinchV_nonneg _ _ _) (surgPinchV_nonneg _ _ _))
        rcases mem_insert.mp hc with rfl | hc
        · exact surgPinchV_emb_supp hp x.1 _ (left_ne_zero_of_mul h0)
        · exact (mem_singleton.mp hc) ▸
            surgPinchV_emb_supp hp x.1 _ (right_ne_zero_of_mul h0)
    refine le_trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hbd a b) ?_
    have h1 : ∀ a : V, ∑ b : V, surgPinchV hp (surgEmb hp x.1 (x.2.1 r₁)) a *
        surgPinchV hp (surgEmb hp x.1 (x.2.1 r₂)) b * D =
        surgPinchV hp (surgEmb hp x.1 (x.2.1 r₁)) a * D := fun a => by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, surgPinchV_sum, one_mul]
    simp_rw [h1, ← Finset.sum_mul, surgPinchV_sum, one_mul]; exact le_rfl
private lemma affineDiam_baryMap {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V)
    {f : Geom M → ℝ} {D : ℝ} (hf : AffineDiam M f D) :
    AffineDiam (sdMan M) (f ∘ baryMap M) ((3 / 4 : ℝ) * D) := by
  rcases hf with ⟨hD, g, hfg, hgd⟩
  let g' : SdV M → ℝ := fun s => (s.val.card : ℝ)⁻¹ * ∑ a ∈ s.val, g a
  refine ⟨by linarith, g', fun y => ?_, fun s₁ s₂ hs => ?_⟩
  · change f (baryMap M y) = _; rw [hfg]; change ∑ a, (∑ s, y.val s * baryV s a) * g a = _
    simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum]; congr 1
    simp only [baryV, ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← Finset.mul_sum, g']
  · have hsub_bd : ∀ a b : SdV M, a.val ⊆ b.val → |g' a - g' b| ≤ (3 / 4 : ℝ) * D := by
      intro a b hab
      classical
      rcases a.nonempty with ⟨v₀, hv₀⟩
      have hca : 1 ≤ a.val.card := Finset.card_pos.mpr a.nonempty
      have hcab : a.val.card ≤ b.val.card := Finset.card_le_card hab
      have hcb : b.val.card ≤ 4 := by
        rcases b.simplex with ⟨t, _, hst⟩
        exact le_trans (Finset.card_le_card hst) (le_trans Finset.card_image_le (by simp))
      set ca : ℝ := (a.val.card : ℝ)
      set cb : ℝ := (b.val.card : ℝ)
      have hca_pos : 0 < ca := Nat.cast_pos.mpr (by omega)
      have hcb_pos : 0 < cb := Nat.cast_pos.mpr (by omega)
      have hsplit : ∑ u ∈ b.val, (g u - g v₀) =
          (∑ u ∈ a.val, (g u - g v₀)) + ∑ u ∈ b.val \ a.val, (g u - g v₀) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hab]
      have hshift : ∀ s : Finset V, 0 < (s.card : ℝ) → (s.card : ℝ)⁻¹ * ∑ u ∈ s, (g u - g v₀) =
            ((s.card : ℝ)⁻¹ * ∑ u ∈ s, g u) - g v₀ := fun s hs0 => by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, ← mul_assoc,
          inv_mul_cancel₀ hs0.ne', one_mul]
      have hdiff : g' a - g' b = (ca⁻¹ - cb⁻¹) * (∑ u ∈ a.val.erase v₀, (g u - g v₀)) -
            cb⁻¹ * (∑ u ∈ b.val \ a.val, (g u - g v₀)) := by
        have e1 := hshift a.val hca_pos
        have e2 := hshift b.val hcb_pos
        have eer : ∑ u ∈ a.val, (g u - g v₀) = ∑ u ∈ a.val.erase v₀, (g u - g v₀) := by
          rw [← Finset.add_sum_erase _ _ hv₀, sub_self, zero_add]
        dsimp only [g']; rw [hsplit, eer] at e2; rw [eer] at e1; linear_combination -e1 + e2
      have hinv_ge : 0 ≤ ca⁻¹ - cb⁻¹ := sub_nonneg.mpr
        (inv_anti₀ hca_pos (Nat.cast_le.mpr hcab))
      have hpair : ∀ u ∈ b.val, |g u - g v₀| ≤ D := fun u hu =>
        hgd u v₀ (isSimplex_mono b.simplex fun w hw => by
          rcases mem_insert.mp hw with rfl | hw
          · exact hu
          · exact (mem_singleton.mp hw) ▸ hab hv₀)
      have h1 : |∑ u ∈ a.val.erase v₀, (g u - g v₀)| ≤ (ca - 1) * D := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _)
          (le_trans (Finset.sum_le_sum fun u hu => hpair u (hab (Finset.mem_of_mem_erase hu))) ?_)
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hv₀,
          Nat.cast_sub hca, Nat.cast_one]
      have h2 : |∑ u ∈ b.val \ a.val, (g u - g v₀)| ≤ (cb - ca) * D := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _)
          (le_trans (Finset.sum_le_sum fun u hu => hpair u (Finset.mem_sdiff.mp hu).1) ?_)
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff,
          Finset.inter_eq_left.mpr hab, Nat.cast_sub hcab]
      have htri : |g' a - g' b| ≤
          ((ca⁻¹ - cb⁻¹) * (ca - 1) + cb⁻¹ * (cb - ca)) * D := by
        rw [hdiff]
        have t0 := abs_sub ((ca⁻¹ - cb⁻¹) * ∑ u ∈ a.val.erase v₀, (g u - g v₀))
          (cb⁻¹ * ∑ u ∈ b.val \ a.val, (g u - g v₀))
        rw [abs_mul, abs_mul, abs_of_nonneg hinv_ge, abs_of_nonneg (inv_nonneg.mpr hcb_pos.le)]
          at t0
        have m1 := mul_le_mul_of_nonneg_left h1 hinv_ge
        have m2 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hcb_pos.le); linarith
      have hcoef : (ca⁻¹ - cb⁻¹) * (ca - 1) + cb⁻¹ * (cb - ca) ≤ 3 / 4 := by
        rcases (by omega : a.val.card = 1 ∨ a.val.card = 2 ∨ a.val.card = 3 ∨ a.val.card = 4)
          with ha | ha | ha | ha <;>
        rcases (by omega : b.val.card = 1 ∨ b.val.card = 2 ∨ b.val.card = 3 ∨ b.val.card = 4)
          with hb | hb | hb | hb
        all_goals first | omega | (dsimp [ca, cb]; rw [ha, hb]; norm_num)
      exact le_trans htri (mul_le_mul_of_nonneg_right hcoef hD)
    rcases (isSdSimplex_iff _).mp hs with ⟨hchain, _⟩
    rcases hchain s₁ (by simp) s₂ (by simp) with h12 | h21
    · exact hsub_bd s₁ s₂ h12
    · rw [abs_sub_comm]; exact hsub_bd s₂ s₁ h21
private lemma affineDiam_apply_le {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {f : Geom M → ℝ} {D : ℝ} (hf : AffineDiam M f D) {x y : Geom M}
    (hxy : ∃ t ∈ M.tets, (∀ v, x.val v ≠ 0 → v ∈ Finset.univ.image t) ∧
      (∀ v, y.val v ≠ 0 → v ∈ Finset.univ.image t)) :
    |f x - f y| ≤ D := by
  rcases hf with ⟨_, g, hfg, hgd⟩; rcases hxy with ⟨t, ht, hx, hy⟩
  have heq : f x - f y = ∑ u : V, ∑ w : V, x.val u * y.val w * (g u - g w) := by
    rw [hfg x, hfg y]; simp_rw [mul_sub, Finset.sum_sub_distrib, mul_assoc]
    have s1 : ∑ u : V, ∑ w : V, x.val u * (y.val w * g u) = ∑ u : V, x.val u * g u :=
      Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum, ← Finset.sum_mul, y.sum_one, one_mul]
    have s2 : ∑ u : V, ∑ w : V, x.val u * (y.val w * g w) = ∑ w : V, y.val w * g w := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, x.sum_one, one_mul]
    rw [s1, s2]
  rw [heq]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _)
    (le_trans (Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _) ?_)
  refine le_trans (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ =>
    (show |x.val u * y.val w * (g u - g w)| ≤ x.val u * y.val w * D from by
      by_cases h0 : x.val u * y.val w = 0
      · simp [h0]
      · rw [abs_mul, abs_of_nonneg (mul_nonneg (x.nonneg u) (y.nonneg w))]
        exact mul_le_mul_of_nonneg_left (hgd u w ⟨t, ht, fun a ha => by
          rcases mem_insert.mp ha with rfl | ha
          · exact hx _ (left_ne_zero_of_mul h0)
          · exact (mem_singleton.mp ha) ▸ hy _ (right_ne_zero_of_mul h0)⟩)
          (mul_nonneg (x.nonneg u) (y.nonneg w)))) ?_
  have hrow : ∀ u, ∑ w, x.val u * y.val w * D = x.val u * (∑ w, y.val w) * D := fun u => by
    rw [Finset.mul_sum, Finset.sum_mul]
  simp only [hrow, y.sum_one, mul_one, ← Finset.sum_mul, x.sum_one, one_mul]; exact le_rfl

/-! #### The prime-indexed all-simplex lens-surgery tower and `PeanoX` -/
private noncomputable def assignPrimes {α : Type} [Fintype α] (bound : ℕ) :
    (α → ℕ) × ℕ := by
  let k := Fintype.card α
  let e := Fintype.equivFin α
  let seq : ℕ → ℕ := fun i =>
    Nat.rec (Classical.choose (Nat.exists_infinite_primes (max bound 3)))
      (fun _ prev => Classical.choose (Nat.exists_infinite_primes (prev + 1))) i
  exact (fun a => seq (e a).1, seq k + 1)
private lemma assignPrimes_spec {α : Type} [Fintype α] (bound : ℕ) :
    let r := assignPrimes (α := α) bound
    (∀ a : α, (r.1 a).Prime ∧ max bound 3 ≤ r.1 a ∧ r.1 a < r.2) ∧
      Function.Injective r.1 ∧ max bound 3 < r.2 := by
  let seq : ℕ → ℕ := fun i =>
    Nat.rec (Classical.choose (Nat.exists_infinite_primes (max bound 3)))
      (fun _ prev => Classical.choose (Nat.exists_infinite_primes (prev + 1))) i
  have h0 := Classical.choose_spec (Nat.exists_infinite_primes (max bound 3))
  have hstep : ∀ i, seq i < seq (i + 1) ∧ (seq (i + 1)).Prime := fun i => by
    have hs := Classical.choose_spec (Nat.exists_infinite_primes (seq i + 1))
    exact ⟨Nat.lt_of_succ_le hs.1, hs.2⟩
  have hmono : StrictMono seq := strictMono_nat_of_lt_succ fun i => (hstep i).1
  have hpr : ∀ i, (seq i).Prime := fun i => by
    cases i with
    | zero => exact h0.2
    | succ j => exact (hstep j).2
  have hge : ∀ i, max bound 3 ≤ seq i := fun i => le_trans h0.1 (hmono.monotone (Nat.zero_le i))
  let e := Fintype.equivFin α
  refine ⟨fun a => ⟨hpr (e a).1, hge (e a).1, lt_trans (hmono (e a).isLt) (Nat.lt_succ_self _)⟩,
    fun a b h => e.injective (Fin.ext (hmono.injective h)),
    lt_of_le_of_lt (hge (Fintype.card α)) (Nat.lt_succ_self _)⟩
private structure TowerStage where
  V : Type
  instOrd : LinearOrder V
  instFin : Fintype V
  M : @PMan3 V instOrd instFin
  bound : ℕ
private noncomputable instance towerStageOrd (S : TowerStage) : LinearOrder S.V := S.instOrd
private noncomputable instance towerStageFin (S : TowerStage) : Fintype S.V := S.instFin
private noncomputable def nextPrimes (S : TowerStage) : (Fin 4 → S.V) → ℕ :=
  let _ := S.instOrd; let _ := S.instFin
  (assignPrimes (α := Fin 4 → S.V) S.bound).1
private lemma nextPrimes_ge2 (S : TowerStage) :
    ∀ t ∈ S.M.tets, 2 ≤ nextPrimes S t := fun t _ => by
  let _ := S.instOrd; let _ := S.instFin
  have h := (assignPrimes_spec (α := Fin 4 → S.V) S.bound).1 t
  have : 3 ≤ max S.bound 3 := le_max_right _ _; exact le_trans (by omega) h.2.1
private lemma nextPrimes_prime (S : TowerStage) :
    ∀ t ∈ S.M.tets, (nextPrimes S t).Prime := fun t _ => by
  let _ := S.instOrd; let _ := S.instFin
  exact ((assignPrimes_spec (α := Fin 4 → S.V) S.bound).1 t).1
private noncomputable def tower : ℕ → TowerStage :=
  Nat.rec ⟨Fin 5, inferInstance, inferInstance, sphere3, 3⟩ fun _ S =>
    let _ := S.instOrd; let _ := S.instFin
    let Mhat := surgMan S.M (nextPrimes S) (nextPrimes_ge2 S)
    ⟨SdV Mhat, inferInstance, inferInstance, sdMan Mhat,
      (assignPrimes (α := Fin 4 → S.V) S.bound).2⟩
private abbrev TV (n : ℕ) : Type := (tower n).V
private noncomputable instance tvOrd (n : ℕ) : LinearOrder (TV n) := (tower n).instOrd
private noncomputable instance tvFin (n : ℕ) : Fintype (TV n) := (tower n).instFin
private noncomputable abbrev TM (n : ℕ) : PMan3 (TV n) := (tower n).M
private abbrev HatV (n : ℕ) : Type := SurgV (TM n) (nextPrimes (tower n)) (nextPrimes_ge2 (tower n))
private noncomputable abbrev HatM (n : ℕ) : PMan3 (HatV n) :=
  surgMan (TM n) (nextPrimes (tower n)) (nextPrimes_ge2 (tower n))
private lemma tower_bound_mono : StrictMono (fun n => (tower n).bound) :=
  strictMono_nat_of_lt_succ fun n =>
    lt_of_le_of_lt (le_max_left _ _)
      (assignPrimes_spec (α := Fin 4 → TV n) (tower n).bound).2.2
private lemma tower_prime_bounds (n : ℕ) (t : Fin 4 → TV n) :
    (tower n).bound ≤ nextPrimes (tower n) t ∧ nextPrimes (tower n) t < (tower (n + 1)).bound ∧
      3 ≤ nextPrimes (tower n) t ∧ (nextPrimes (tower n) t).Prime := by
  have h := (assignPrimes_spec (α := Fin 4 → TV n) (tower n).bound).1 t
  exact ⟨le_trans (le_max_left _ _) h.2.1, h.2.2, le_trans (le_max_right _ _) h.2.1, h.1⟩
private lemma tower_prime_ne {n₁ n₂ : ℕ} {t₁ : Fin 4 → TV n₁} {t₂ : Fin 4 → TV n₂}
    (h : n₁ ≠ n₂ ∨ (∃ hn : n₁ = n₂, hn ▸ t₁ ≠ t₂)) :
    nextPrimes (tower n₁) t₁ ≠ nextPrimes (tower n₂) t₂ := by
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · have b1 := (tower_prime_bounds n₁ t₁).2.1
    have b2 := (tower_prime_bounds n₂ t₂).1
    have bm : (tower (n₁ + 1)).bound ≤ (tower n₂).bound := tower_bound_mono.monotone hlt; omega
  · rcases h with hne | ⟨heq, htne⟩
    · exact absurd rfl hne
    · cases heq; exact fun he => htne
        ((assignPrimes_spec (α := Fin 4 → TV n₁) (tower n₁).bound).2.1 he)
  · have b1 := (tower_prime_bounds n₁ t₁).1
    have b2 := (tower_prime_bounds n₂ t₂).2.1
    have bm : (tower (n₂ + 1)).bound ≤ (tower n₁).bound := tower_bound_mono.monotone hgt; omega
private noncomputable def bondSimp (n : ℕ) : TV (n + 1) → TV n :=
  surgSimp (nextPrimes_ge2 (tower n)) ∘ @sdProj (HatV n) _ _ (HatM n)
private noncomputable def bondGeom (n : ℕ) : Geom (TM (n + 1)) → Geom (TM n) :=
  surgPinch (nextPrimes_ge2 (tower n)) ∘ baryMap (HatM n)
private lemma continuous_bondGeom (n : ℕ) : Continuous (bondGeom n) :=
  (continuous_surgPinch _).comp (continuous_baryMap _)
private lemma bondGeom_surjective (n : ℕ) : Function.Surjective (bondGeom n) :=
  (surgPinch_surjective _).comp (baryMap_surjective _)
private lemma bondGeom_pos_simp (n : ℕ) (y : Geom (TM (n + 1))) {v : TV (n + 1)}
    (hv : 0 < y.val v) : 0 < (bondGeom n y).val (bondSimp n v) :=
  surgPinch_pos_simp _ _ (baryMap_pos_proj y hv)
private lemma bondSimp_isSimplicial (n : ℕ) : IsSimplicial (TM (n + 1)) (TM n) (bondSimp n) :=
  fun s hs => by
    have hi : s.image (bondSimp n) =
        (s.image (@sdProj (HatV n) _ _ (HatM n))).image (surgSimp (nextPrimes_ge2 (tower n))) := by
      ext a; constructor
      · intro ha; rcases mem_image.mp ha with ⟨v, hv, rfl⟩
        exact mem_image_of_mem _ (mem_image_of_mem _ hv)
      · intro ha; rcases mem_image.mp ha with ⟨_, hw, rfl⟩
        rcases mem_image.mp hw with ⟨v, hv, rfl⟩; exact mem_image_of_mem _ hv
    rw [hi]; exact surgSimp_isSimplicial _ _ (sdProj_isSimplicial (HatM n) s hs)
private noncomputable def projSimp (k : ℕ) : ∀ m : ℕ, k ≤ m → TV m → TV k
  | m, h =>
    if he : k = m then fun v => he ▸ v
    else
      match m with
      | 0 => False.elim (he (Nat.eq_zero_of_le_zero h))
      | m' + 1 => projSimp k m' (by omega) ∘ bondSimp m'
private lemma projSimp_self (k : ℕ) : projSimp k k le_rfl = id := by
  funext v; rw [projSimp, dif_pos rfl]; rfl
private lemma projSimp_succ (k m : ℕ) (h : k ≤ m) :
    projSimp k (m + 1) (Nat.le_succ_of_le h) = projSimp k m h ∘ bondSimp m := by
  have hne : k ≠ m + 1 := by omega
  funext v; conv_lhs => rw [projSimp]
  rw [dif_neg hne]
private noncomputable def projGeom (k : ℕ) : ∀ m : ℕ, k ≤ m → Geom (TM m) → Geom (TM k)
  | m, h =>
    if he : k = m then fun x => he ▸ x
    else
      match m with
      | 0 => False.elim (he (Nat.eq_zero_of_le_zero h))
      | m' + 1 => projGeom k m' (by omega) ∘ bondGeom m'
private lemma projGeom_self (k : ℕ) : projGeom k k le_rfl = id := by
  funext x; rw [projGeom, dif_pos rfl]; rfl
private lemma projGeom_succ (k m : ℕ) (h : k ≤ m) :
    projGeom k (m + 1) (Nat.le_succ_of_le h) = projGeom k m h ∘ bondGeom m := by
  have hne : k ≠ m + 1 := by omega
  funext x; conv_lhs => rw [projGeom]
  rw [dif_neg hne]
private lemma projGeom_isSimplicial (k m : ℕ) (h : k ≤ m) :
    IsSimplicial (TM m) (TM k) (projSimp k m h) := by
  induction m with
  | zero =>
    cases Nat.eq_zero_of_le_zero h; rw [projSimp_self]; intro s hs; simpa using hs
  | succ m' ih =>
    by_cases he : k = m' + 1
    · subst he; rw [projSimp_self]; intro s hs; simpa using hs
    · have h' : k ≤ m' := by omega
      rw [projSimp_succ k m' h']; intro s hs
      have him : s.image (projSimp k m' h' ∘ bondSimp m') =
          (s.image (bondSimp m')).image (projSimp k m' h') := by ext a; simp
      rw [him]; exact ih h' _ (bondSimp_isSimplicial m' s hs)
private lemma projGeom_pos_simp (k m : ℕ) (h : k ≤ m) (x : Geom (TM m)) {v : TV m}
    (hv : 0 < x.val v) : 0 < (projGeom k m h x).val (projSimp k m h v) := by
  induction m with
  | zero =>
    cases Nat.eq_zero_of_le_zero h; simpa [projGeom_self, projSimp_self] using hv
  | succ m' ih =>
    by_cases he : k = m' + 1
    · subst he; simpa [projGeom_self, projSimp_self] using hv
    · have h' : k ≤ m' := by omega
      rw [projGeom_succ k m' h', projSimp_succ k m' h']
      exact ih h' (bondGeom m' x) (bondGeom_pos_simp m' x hv)
private lemma projGeom_affineDiam (k m : ℕ) (h : k ≤ m) (v₀ : TV k) :
    AffineDiam (TM m) (fun x => (projGeom k m h x).val v₀) ((3 / 4 : ℝ) ^ (m - k)) := by
  induction m with
  | zero =>
    cases Nat.eq_zero_of_le_zero h
    simpa [projGeom_self] using affineDiam_self (TM 0) v₀
  | succ m' ih =>
    by_cases he : k = m' + 1
    · subst he; simpa [projGeom_self] using affineDiam_self (TM (m' + 1)) v₀
    · have h' : k ≤ m' := by omega
      rw [projGeom_succ k m' h', show m' + 1 - k = (m' - k) + 1 by omega, pow_succ']
      exact affineDiam_baryMap (HatM m') (affineDiam_surgPinch _ (ih h'))
private lemma projGeom_mesh (k m : ℕ) (h : k ≤ m) {x y : Geom (TM m)}
    (hxy : ∃ t ∈ (TM m).tets, (∀ v, x.val v ≠ 0 → v ∈ Finset.univ.image t) ∧
      (∀ v, y.val v ≠ 0 → v ∈ Finset.univ.image t)) (v₀ : TV k) :
    |(projGeom k m h x).val v₀ - (projGeom k m h y).val v₀| ≤ (3 / 4 : ℝ) ^ (m - k) :=
  affineDiam_apply_le (projGeom_affineDiam k m h v₀) hxy
private lemma projGeom_star_dist (k m : ℕ) (h : k ≤ m) {x y : Geom (TM m)} {u : TV m}
    (hxu : 0 < x.val u) (hyu : 0 < y.val u) (v₀ : TV k) :
    |(projGeom k m h x).val v₀ - (projGeom k m h y).val v₀| ≤ 2 * (3 / 4 : ℝ) ^ (m - k) := by
  have huS : isSimplex (TM m) {u} := geom_vertex_simplex x (ne_of_gt hxu)
  let gu := geomVert u huS
  have h1 : |(projGeom k m h x).val v₀ - (projGeom k m h gu).val v₀| ≤ (3 / 4 : ℝ) ^ (m - k) := by
    rcases x.carrier with ⟨t, ht, hst⟩
    refine projGeom_mesh k m h ⟨t, ht,
      fun v hv => hst (mem_filter.mpr ⟨mem_univ v, hv⟩), fun v hv => ?_⟩ v₀
    dsimp [gu, geomVert] at hv; split_ifs at hv with he
    · exact he ▸ hst (mem_filter.mpr ⟨mem_univ u, ne_of_gt hxu⟩)
    · exact absurd rfl hv
  have h2 : |(projGeom k m h gu).val v₀ - (projGeom k m h y).val v₀| ≤ (3 / 4 : ℝ) ^ (m - k) := by
    rcases y.carrier with ⟨t, ht, hst⟩
    refine projGeom_mesh k m h ⟨t, ht, fun v hv => ?_,
      fun v hv => hst (mem_filter.mpr ⟨mem_univ v, hv⟩)⟩ v₀
    dsimp [gu, geomVert] at hv; split_ifs at hv with he
    · exact he ▸ hst (mem_filter.mpr ⟨mem_univ u, ne_of_gt hyu⟩)
    · exact absurd rfl hv
  have htri := abs_sub_le ((projGeom k m h x).val v₀) ((projGeom k m h gu).val v₀)
    ((projGeom k m h y).val v₀)
  linarith
private lemma eval3_projSimp_omega0 (m : ℕ) {R : Type} [CommRing R] :
    eval3 (TM m) (pullback (projSimp 0 m (Nat.zero_le m)) (omega0 R)) = (-1 : R) ^ m := by
  induction m with
  | zero =>
    have he : pullback (projSimp 0 0 le_rfl) (omega0 R) = omega0 R := by rw [projSimp_self]; rfl
    rw [he]; change eval3 sphere3 (omega0 R) = _; rw [eval3_omega0, pow_zero]
  | succ m' ih =>
    have hcoc : IsCocycle (TM m') (pullback (projSimp 0 m' (Nat.zero_le m')) (omega0 R)) :=
      pullback_isCocycle (projGeom_isSimplicial 0 m' (Nat.zero_le m')) (omega0_isCocycle _)
    have he : pullback (projSimp 0 (m' + 1) (Nat.zero_le _)) (omega0 R) =
        pullback (@sdProj (HatV m') _ _ (HatM m'))
          (pullback (surgSimp (nextPrimes_ge2 (tower m')))
            (pullback (projSimp 0 m' (Nat.zero_le m')) (omega0 R))) := by
      rw [projSimp_succ 0 m' (Nat.zero_le m')]; rfl
    rw [he]; change eval3 (sdMan (HatM m')) _ = _; rw [eval3_sdProj (HatM m')
      (pullback_isCocycle (surgSimp_isSimplicial _) hcoc),
      eval3_surgSimp _ hcoc, ih, pow_succ]; ring
private noncomputable def hatProjSimp (n m : ℕ) (h : n + 1 ≤ m) : TV m → HatV n :=
  (@sdProj (HatV n) _ _ (HatM n)) ∘ projSimp (n + 1) m h
private lemma hatProjSimp_isSimplicial (n m : ℕ) (h : n + 1 ≤ m) :
    IsSimplicial (TM m) (HatM n) (hatProjSimp n m h) := fun s hs => by
  have him : s.image (hatProjSimp n m h) =
      (s.image (projSimp (n + 1) m h)).image (@sdProj (HatV n) _ _ (HatM n)) := by
    ext a; constructor
    · intro ha; rcases mem_image.mp ha with ⟨v, hv, rfl⟩
      exact mem_image_of_mem _ (mem_image_of_mem _ hv)
    · intro ha; rcases mem_image.mp ha with ⟨_, hw, rfl⟩
      rcases mem_image.mp hw with ⟨v, hv, rfl⟩; exact mem_image_of_mem _ hv
  rw [him]; exact sdProj_isSimplicial (HatM n) _ (projGeom_isSimplicial (n + 1) m h s hs)
private lemma eval3_hatProjSimp (n m : ℕ) (h : n + 1 ≤ m) {R : Type} [CommRing R]
    {u : Cochain (HatV n) 3 R} (hu : IsCocycle (HatM n) u) :
    eval3 (TM m) (pullback (hatProjSimp n m h) u) =
      (-1 : R) ^ (m - (n + 1)) * eval3 (HatM n) u := by
  induction m with
  | zero => omega
  | succ m' ih =>
    by_cases he : n + 1 = m' + 1
    · cases (by omega : n = m')
      have hp : pullback (hatProjSimp n (n + 1) le_rfl) u =
          pullback (@sdProj (HatV n) _ _ (HatM n)) u := by
        dsimp [hatProjSimp]; rw [projSimp_self]; rfl
      rw [hp]; change eval3 (sdMan (HatM n)) _ = _
      rw [eval3_sdProj (HatM n) hu, Nat.sub_self, pow_zero, one_mul]
    · have h' : n + 1 ≤ m' := by omega
      have hcoc : IsCocycle (TM m') (pullback (hatProjSimp n m' h') u) :=
        pullback_isCocycle (hatProjSimp_isSimplicial n m' h') hu
      have hp : pullback (hatProjSimp n (m' + 1) h) u = pullback (@sdProj (HatV m') _ _ (HatM m'))
            (pullback (surgSimp (nextPrimes_ge2 (tower m')))
              (pullback (hatProjSimp n m' h') u)) := by
        dsimp [hatProjSimp]; rw [projSimp_succ (n + 1) m' h']; rfl
      rw [hp]; change eval3 (sdMan (HatM m')) _ = _
      rw [eval3_sdProj (HatM m') (pullback_isCocycle (surgSimp_isSimplicial _) hcoc),
        eval3_surgSimp _ hcoc, ih h', show m' + 1 - (n + 1) = (m' - (n + 1)) + 1 by omega,
        pow_succ]; ring
private lemma tower_h1_zero_below (n k : ℕ) (hk : k ≤ n) (t₀ : {t // t ∈ (TM n).tets})
    {z : Cochain (TV k) 1 (ZMod (nextPrimes (tower n) t₀.1))} (hz : IsCocycle (TM k) z) :
    IsCobound1On (isSimplex (TM k)) z := by
  induction k with
  | zero => exact sphere3_h1_zero _ hz
  | succ k' ih =>
    have hlt : k' < n := by omega
    refine sd_h1_zero (fun u hu => ?_) hz
    exact surg_h1_patch (nextPrimes_ge2 (tower k')) (tower_prime_bounds n t₀.1).2.2.2
      (nextPrimes_prime (tower k')) (fun _ => tower_prime_ne (Or.inl (by omega)))
      (fun _ hw => ih (by omega) hw) hu
private lemma tower_h1_gen (n m : ℕ) (h : n + 1 ≤ m) (t₀ : {t // t ∈ (TM n).tets})
    {z : Cochain (TV m) 1 (ZMod (nextPrimes (tower n) t₀.1))} (hz : IsCocycle (TM m) z) :
    ∃ c : ZMod (nextPrimes (tower n) t₀.1), IsCobound1On (isSimplex (TM m))
        (z - c • pullback (hatProjSimp n m h) (alphaExt (nextPrimes_ge2 (tower n)) t₀)) := by
  induction m with
  | zero => omega
  | succ m' ih =>
    by_cases he : n + 1 = m' + 1
    · cases (by omega : n = m')
      have hhat := fun u (hu : IsCocycle (HatM n) u) =>
        surg_h1_create (nextPrimes_ge2 (tower n)) (nextPrimes_prime (tower n)) t₀
          (fun t hne => tower_prime_ne (Or.inr ⟨rfl, fun hv => hne (Subtype.ext hv)⟩))
          (fun w hw => tower_h1_zero_below n n le_rfl t₀ hw) hu
      rcases sd_h1_preserve hhat hz with ⟨c, f, hf⟩; refine ⟨c, f, fun w hw => ?_⟩
      have hp : hatProjSimp n (n + 1) le_rfl = @sdProj (HatV n) _ _ (HatM n) := by
        dsimp [hatProjSimp]; rw [projSimp_self]; rfl
      rw [hp]; exact hf w hw
    · have h' : n + 1 ≤ m' := by omega
      let a_prev := pullback (hatProjSimp n m' h') (alphaExt (nextPrimes_ge2 (tower n)) t₀)
      have ha_coc : IsCocycle (TM m') a_prev :=
        pullback_isCocycle (hatProjSimp_isSimplicial n m' h')
          (alphaExt_isCocycle (nextPrimes_ge2 (tower n)) t₀)
      have hhat := fun u (hu : IsCocycle (HatM m') u) =>
        surg_h1_preserve (nextPrimes_ge2 (tower m')) (tower_prime_bounds n t₀.1).2.2.2
          (nextPrimes_prime (tower m')) (fun t => tower_prime_ne (Or.inl (by omega))) ha_coc
          (fun w hw => ih h' hw) hu
      rcases sd_h1_preserve hhat hz with ⟨c, f, hf⟩; refine ⟨c, f, fun w hw => ?_⟩
      have hp : pullback (hatProjSimp n (m' + 1) h) (alphaExt (nextPrimes_ge2 (tower n)) t₀) =
          pullback (@sdProj (HatV m') _ _ (HatM m'))
            (pullback (surgSimp (nextPrimes_ge2 (tower m'))) a_prev) := by
        dsimp [hatProjSimp, a_prev]; rw [projSimp_succ (n + 1) m' h']; rfl
      rw [hp]; exact hf w hw
private structure SubPair {V : Type} [LinearOrder V] [Fintype V] (M : PMan3 V)
    (n : ℕ) (t₀ : {t // t ∈ (TM n).tets}) (π : V → HatV n) where
  cell : Set V
  bdry : Set V
  sub : bdry ⊆ cell
  conn : edgeConn M bdry
  sep : ∀ {u w : V}, isSimplex M {u, w} → u ∈ cell → u ∉ bdry → w ∈ cell
  ext : ∀ {v : V}, (v ∉ cell ∨ v ∈ bdry) → π v ∈ extVerts (nextPrimes_ge2 (tower n)) t₀
private def sdSubPair {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {n : ℕ} {t₀ : {t // t ∈ (TM n).tets}} {π : V → HatV n}
    (P : SubPair M n t₀ π) : SubPair (sdMan M) n t₀ (π ∘ sdProj) where
  cell := { s : SdV M | ∀ a ∈ s.val, a ∈ P.cell }
  bdry := { s : SdV M | ∀ a ∈ s.val, a ∈ P.bdry }
  sub _ hs a ha := P.sub (hs a ha)
  conn := edgeConn_sd P.conn
  sep {s₁ s₂} h12 hc1 hb1 a ha := by
    have hex : ∃ u ∈ s₁.val, u ∉ P.bdry := by
      by_contra hall; exact hb1 fun u hu => Classical.byContradiction fun hn => hall ⟨u, hu, hn⟩
    rcases hex with ⟨u, hu1, hub⟩; rcases (isSdSimplex_iff _).mp h12 with ⟨hch, _⟩
    rcases hch s₁ (by simp) s₂ (by simp) with hsub | hsub
    · exact P.sep (isSimplex_mono s₂.simplex fun x hx => by
        rcases mem_insert.mp hx with rfl | hx
        · exact hsub hu1
        · exact (mem_singleton.mp hx) ▸ ha) (hc1 u hu1) hub
    · exact hc1 a (hsub ha)
  ext {s} hs := by
    rcases hs with hnc | hb
    · by_cases hpb : sdProj s ∈ P.bdry
      · exact P.ext (Or.inr hpb)
      · refine P.ext (Or.inl fun hpc => hnc fun a ha =>
          P.sep (isSimplex_mono s.simplex fun x hx => by
            rcases mem_insert.mp hx with rfl | hx
            · exact sdProj_mem s
            · exact (mem_singleton.mp hx) ▸ ha) hpc hpb)
    · exact P.ext (Or.inr (hb _ (sdProj_mem s)))
private def surgSubPair {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V}
    {pMap : (Fin 4 → V) → ℕ} (hp : ∀ t ∈ M.tets, 2 ≤ pMap t)
    {n : ℕ} {t₀ : {t // t ∈ (TM n).tets}} {π : V → HatV n}
    (P : SubPair M n t₀ π) : SubPair (surgMan M pMap hp) n t₀ (π ∘ surgSimp hp) where
  cell := { w | match w.val with
    | Sum.inl a => a ∈ P.cell
    | Sum.inr tu => ∀ d : Fin 4, tu.1.1 d ∈ P.cell }
  bdry := { w | ∃ a ∈ P.bdry, w = ⟨Sum.inl a⟩ }
  sub _ := by rintro ⟨a, ha, rfl⟩; exact P.sub ha
  conn := by
    rcases P.conn with ⟨⟨v₀, hv₀B, hv₀S⟩, hconn⟩
    have hinlS : ∀ a, isSimplex M {a} → isSimplex (surgMan M pMap hp) {⟨Sum.inl a⟩} :=
      fun a ha => by simpa using isSurgSimplex_inl hp ha (by simp)
    have hinlE : ∀ a b, isSimplex M {a, b} →
        isSimplex (surgMan M pMap hp) {⟨Sum.inl a⟩, ⟨Sum.inl b⟩} := fun a b hab => by
      have h := isSurgSimplex_inl hp hab (le_trans Finset.card_le_two (by omega)); simpa using h
    refine ⟨⟨⟨Sum.inl v₀⟩, ⟨v₀, hv₀B, rfl⟩, hinlS v₀ hv₀S⟩, ?_⟩
    rintro _ ⟨a, haB, rfl⟩ _ ⟨b, hbB, rfl⟩ haS hbS
    have haM : isSimplex M {a} := by simpa [surgSimp] using surgSimp_isSimplicial hp _ haS
    have hbM : isSimplex M {b} := by simpa [surgSimp] using surgSimp_isSimplicial hp _ hbS
    have hlift : ∀ u w,
        Relation.ReflTransGen (fun x y => x ∈ P.bdry ∧ y ∈ P.bdry ∧ isSimplex M {x, y}) u w →
        Relation.ReflTransGen (fun x y : SurgV M pMap hp =>
          (∃ c ∈ P.bdry, x = ⟨Sum.inl c⟩) ∧ (∃ c ∈ P.bdry, y = ⟨Sum.inl c⟩) ∧
            isSimplex (surgMan M pMap hp) {x, y}) ⟨Sum.inl u⟩ ⟨Sum.inl w⟩ := by
      intro u w hrel; induction hrel with
      | refl => exact Relation.ReflTransGen.refl
      | @tail c d _ hcd ih =>
        exact ih.trans (Relation.ReflTransGen.single
          ⟨⟨c, hcd.1, rfl⟩, ⟨d, hcd.2.1, rfl⟩, hinlE c d hcd.2.2⟩)
    exact hlift a b (hconn a haB b hbB haM hbM)
  sep {u w} huw huc hub := by
    rcases huw with ⟨tet, htet, hsub⟩; rcases mem_image.mp htet with ⟨x, _, rfl⟩
    have hmu : u ∈ Finset.univ.image (surgEmb hp x.1 ∘ x.2.1) := by
      rw [← sortTuple_image (surgRaw_inj hp x)]; exact hsub (by simp)
    have hmw : w ∈ Finset.univ.image (surgEmb hp x.1 ∘ x.2.1) := by
      rw [← sortTuple_image (surgRaw_inj hp x)]; exact hsub (by simp)
    have hall_t : ∀ d : Fin 4, x.1.1 d ∈ P.cell := by
      rcases mem_image.mp hmu with ⟨ru, _, hru⟩; dsimp only [Function.comp_apply] at hru
      by_cases hms : x.2.1 ru ∈ Finset.univ.image (sig0 (hp x.1.1 x.1.2))
      · rcases mem_image.mp hms with ⟨d₀, _, hd₀⟩
        rw [← hd₀, surgEmb_sig0] at hru; subst hru; intro d
        exact P.sep ⟨x.1.1, x.1.2, fun a ha => by
          simp only [mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl <;> exact mem_image_of_mem x.1.1 (mem_univ _)⟩
          huc fun hb => hub ⟨_, hb, rfl⟩
      · unfold surgEmb at hru; rw [dif_neg hms] at hru; subst hru; exact huc
    rcases mem_image.mp hmw with ⟨rw, _, rfl⟩; dsimp only [Function.comp_apply]
    by_cases hms : x.2.1 rw ∈ Finset.univ.image (sig0 (hp x.1.1 x.1.2))
    · rcases mem_image.mp hms with ⟨d, _, hd⟩; rw [← hd, surgEmb_sig0]; exact hall_t d
    · unfold surgEmb; rw [dif_neg hms]; exact hall_t
  ext {w} hw := by
    rcases hw with hnc | ⟨a, ha, rfl⟩
    · rcases w with ⟨a | ⟨t, u⟩⟩
      · exact P.ext (Or.inl hnc)
      · by_cases h0b : t.1 0 ∈ P.bdry
        · exact P.ext (Or.inr h0b)
        · refine P.ext (Or.inl fun h0c => hnc fun d =>
            P.sep ⟨t.1, t.2, fun a ha => by
              simp only [mem_insert, mem_singleton] at ha
              rcases ha with rfl | rfl <;> exact mem_image_of_mem t.1 (mem_univ _)⟩
              h0c h0b)
    · exact P.ext (Or.inr ha)
private noncomputable def hatBasePair (n : ℕ) (t₀ : {t // t ∈ (TM n).tets}) :
    SubPair (HatM n) n t₀ id where
  cell := Set.range (surgEmb (nextPrimes_ge2 (tower n)) t₀)
  bdry := { w | ∃ d : Fin 4, w = ⟨Sum.inl (t₀.1 d)⟩ }
  sub _ := by rintro ⟨d, rfl⟩; exact ⟨sig0 _ d, surgEmb_sig0 _ t₀ d⟩
  conn := by
    have he : ∀ d₁ d₂ : Fin 4,
        isSimplex (HatM n) {⟨Sum.inl (t₀.1 d₁)⟩, ⟨Sum.inl (t₀.1 d₂)⟩} := fun d₁ d₂ => by
      have hs : isSimplex (TM n) {t₀.1 d₁, t₀.1 d₂} := ⟨t₀.1, t₀.2, fun a ha => by
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl <;> exact mem_image_of_mem t₀.1 (mem_univ _)⟩
      simpa using isSurgSimplex_inl (nextPrimes_ge2 (tower n)) hs
        (le_trans Finset.card_le_two (by omega))
    refine ⟨⟨⟨Sum.inl (t₀.1 0)⟩, ⟨0, rfl⟩, by simpa using he 0 0⟩, ?_⟩
    rintro _ ⟨d₁, rfl⟩ _ ⟨d₂, rfl⟩ _ _
    exact Relation.ReflTransGen.single ⟨⟨d₁, rfl⟩, ⟨d₂, rfl⟩, he d₁ d₂⟩
  sep {u w} huw huc hub := by
    rcases huc with ⟨u₀, rfl⟩
    have hnot : u₀ ∉ Finset.univ.image (sig0 (nextPrimes_ge2 (tower n) t₀.1 t₀.2)) := by
      intro hm; rcases mem_image.mp hm with ⟨d, _, rfl⟩
      rw [surgEmb_sig0] at hub; exact hub ⟨d, rfl⟩
    rcases huw with ⟨tet, htet, hsub⟩; rcases mem_image.mp htet with ⟨x, _, rfl⟩
    let hpn := nextPrimes_ge2 (tower n)
    have hmu : surgEmb hpn t₀ u₀ ∈ Finset.univ.image (surgEmb hpn x.1 ∘ x.2.1) := by
      rw [← sortTuple_image (surgRaw_inj hpn x)]; exact hsub (by simp)
    have hmw : w ∈ Finset.univ.image (surgEmb hpn x.1 ∘ x.2.1) := by
      rw [← sortTuple_image (surgRaw_inj hpn x)]; exact hsub (by simp)
    have hxt : x.1 = t₀ := by
      by_contra hne
      rcases mem_image.mp hmu with ⟨r, _, hr⟩
      have hev := emb_mem_extVerts_of_ne hpn hne (x.2.1 r)
      dsimp only [Function.comp_apply] at hr; rw [hr] at hev
      unfold surgEmb at hev; rw [dif_neg hnot] at hev; exact hev ⟨⟨u₀, hnot⟩, rfl⟩
    rcases mem_image.mp hmw with ⟨r, _, rfl⟩
    rcases x with ⟨tx, qx⟩; dsimp only at hxt r ⊢; subst hxt; exact ⟨_, rfl⟩
  ext {v} hv := by
    rcases hv with hnc | ⟨d, rfl⟩
    · rintro ⟨u, rfl⟩; exact hnc ⟨u.1, by simp only [surgEmb, dif_neg u.2]⟩
    · rintro ⟨u, hu⟩; cases congrArg SurgV.val hu
private noncomputable def cellPair (n : ℕ) (t₀ : {t // t ∈ (TM n).tets}) :
    ∀ (m : ℕ) (h : n + 1 ≤ m), SubPair (TM m) n t₀ (hatProjSimp n m h)
  | 0, h => absurd h (by omega)
  | m' + 1, h =>
    if he : n = m' then
      he ▸ (show SubPair (TM (n + 1)) n t₀ (hatProjSimp n (n + 1) le_rfl) from by
        have hp : (@id (HatV n)) ∘ (@sdProj (HatV n) _ _ (HatM n)) =
            hatProjSimp n (n + 1) le_rfl := by
          dsimp [hatProjSimp]; rw [projSimp_self]; rfl
        exact hp ▸ sdSubPair (hatBasePair n t₀))
    else
      have h' : n + 1 ≤ m' := by omega
      have hp : hatProjSimp n m' h' ∘ surgSimp (nextPrimes_ge2 (tower m')) ∘
          (@sdProj (HatV m') _ _ (HatM m')) = hatProjSimp n (m' + 1) h := by
        dsimp [hatProjSimp]; rw [projSimp_succ (n + 1) m' h']; rfl
      hp ▸ sdSubPair (surgSubPair (nextPrimes_ge2 (tower m')) (cellPair n t₀ m' h'))
private lemma cellPair_subGeom (n : ℕ) (t₀ : {t // t ∈ (TM n).tets}) (m : ℕ) (h : n + 1 ≤ m)
    {x : Geom (TM m)} (hx : x ∈ subGeom (TM m) (cellPair n t₀ m h).cell) :
    projGeom n m (by omega) x ∈ subGeom (TM n) (Finset.univ.image t₀.1 : Set _) := by
  induction m with
  | zero => omega
  | succ m' ih =>
    by_cases he : n = m'
    · subst he
      have hrec : ∀ {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V} {π₁ π₂ : V → HatV n}
          (e : π₁ = π₂) (P : SubPair M n t₀ π₁), (e ▸ P).cell = P.cell := by
        rintro _ _ _ _ _ _ rfl _; rfl
      have hcell : (cellPair n t₀ (n + 1) le_rfl).cell = { s : SdV (HatM n) | ∀ a ∈ s.val,
            a ∈ Set.range (surgEmb (nextPrimes_ge2 (tower n)) t₀) } := by
        simp only [cellPair, ↓reduceDIte]; exact hrec (M := TM (n + 1)) _ _
      rw [hcell] at hx; rw [projGeom_succ n n le_rfl, projGeom_self]
      have hb : baryMap (HatM n) x ∈
          subGeom (HatM n) (Set.range (surgEmb (nextPrimes_ge2 (tower n)) t₀)) :=
        (Set.ext_iff.mp (baryMap_preimage_subGeom (HatM n) _) x).mpr hx
      change surgPinch (nextPrimes_ge2 (tower n)) (baryMap (HatM n) x) ∈ _
      rw [← Set.mem_preimage, surgPinch_preimage_tet]; exact hb
    · have h' : n + 1 ≤ m' := by omega
      have hrec : ∀ {V : Type} [LinearOrder V] [Fintype V] {M : PMan3 V} {π₁ π₂ : V → HatV n}
          (e : π₁ = π₂) (P : SubPair M n t₀ π₁), (e ▸ P).cell = P.cell := by
        rintro _ _ _ _ _ _ rfl _; rfl
      have hcell : (cellPair n t₀ (m' + 1) h).cell = { s : SdV (HatM m') | ∀ w ∈ s.val,
            w ∈ (surgSubPair (nextPrimes_ge2 (tower m')) (cellPair n t₀ m' h')).cell } := by
        simp only [cellPair, dif_neg he]; exact hrec (M := TM (m' + 1)) _ _
      rw [hcell] at hx; rw [projGeom_succ n m' (by omega)]; refine ih h' ?_
      have hb : baryMap (HatM m') x ∈ subGeom (HatM m')
          (surgSubPair (nextPrimes_ge2 (tower m')) (cellPair n t₀ m' h')).cell :=
        (Set.ext_iff.mp (baryMap_preimage_subGeom (HatM m') _) x).mpr hx
      intro a ha; rcases Finset.exists_ne_zero_of_sum_ne_zero ha with ⟨w, _, hw⟩
      have hwC := hb w (left_ne_zero_of_mul hw)
      have hwa := right_ne_zero_of_mul hw; rcases w with ⟨b | ⟨t, u⟩⟩
      · dsimp [surgPinchV] at hwa; split_ifs at hwa with heq
        · exact heq ▸ hwC
        · exact absurd rfl hwa
      · dsimp [surgPinchV] at hwa; split_ifs at hwa with ham
        · rcases mem_image.mp ham with ⟨d, _, rfl⟩; exact hwC d
        · exact absurd rfl hwa
private lemma cellPair_not_cobound (n : ℕ) (t₀ : {t // t ∈ (TM n).tets}) (m : ℕ) (h : n + 1 ≤ m) :
    ¬ IsCobound1On
        (fun s => isSimplex (TM m) s ∧ ∀ v ∈ s, v ∈ (cellPair n t₀ m h).cell)
        (pullback (hatProjSimp n m h) (alphaExt (nextPrimes_ge2 (tower n)) t₀)) := by
  let P := cellPair n t₀ m h
  let p := nextPrimes (tower n) t₀.1
  let α := alphaExt (nextPrimes_ge2 (tower n)) t₀
  let β := betaExt (nextPrimes_ge2 (tower n)) t₀
  let π := hatProjSimp n m h
  rintro ⟨f, hf⟩
  rcases P.conn with ⟨⟨v₀, hv₀B, hv₀S⟩, hconn⟩
  have hf_bdry : ∀ v ∈ P.bdry, isSimplex (TM m) {v} → f v = f v₀ := by
    intro v hvB hvS
    have hstep : ∀ a b,
        Relation.ReflTransGen (fun u w => u ∈ P.bdry ∧ w ∈ P.bdry ∧ isSimplex (TM m) {u, w}) a b →
        f b = f a := by
      intro a b hrel; induction hrel with
      | refl => rfl
      | @tail c d _ hcd ih =>
        have hcd_eq := hf ![c, d] ⟨by
          have : Finset.univ.image ![c, d] ⊆ {c, d} := fun x hx => by
            rcases mem_image.mp hx with ⟨i, _, rfl⟩; fin_cases i <;> simp
          exact isSimplex_mono hcd.2.2 this, fun x hx => by
          rcases mem_image.mp hx with ⟨i, _, rfl⟩
          rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
          · have h0c : c ∈ (cellPair n t₀ m h).cell := P.sub hcd.1; exact h0c
          · have h1c : d ∈ (cellPair n t₀ m h).cell := P.sub hcd.2.1; exact h1c⟩
        have h0 : pullback π α ![c, d] = 0 := alphaExt_on_extVerts _ t₀ fun i => by
            fin_cases i
            · exact P.ext (Or.inr hcd.1)
            · exact P.ext (Or.inr hcd.2.1)
        rw [h0] at hcd_eq; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hcd_eq
        rw [← ih]; linear_combination -hcd_eq
    exact hstep v₀ v (hconn v₀ hv₀B v hvB hv₀S hvS)
  classical
  let F : TV m → ZMod p := fun v => if v ∈ P.cell then f v - f v₀ else 0
  have hF_glob : IsCobound1On (isSimplex (TM m)) (pullback π α) := by
    refine ⟨F, fun w hw => ?_⟩
    by_cases hall : w 0 ∈ P.cell ∧ w 1 ∈ P.cell
    · have hc := hf w ⟨hw, fun v hv => by
        rcases mem_image.mp hv with ⟨i, _, rfl⟩
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · have h0c : w 0 ∈ (cellPair n t₀ m h).cell := hall.1; exact h0c
        · have h1c : w 1 ∈ (cellPair n t₀ m h).cell := hall.2; exact h1c⟩
      rw [hc]; simp only [F, if_pos hall.1, if_pos hall.2]; ring
    · have hpair : isSimplex (TM m) {w 0, w 1} := isSimplex_mono hw fun x hx => by
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_image_of_mem w (mem_univ 0)
        · exact (mem_singleton.mp hx) ▸ mem_image_of_mem w (mem_univ 1)
      have heach : ∀ i : Fin 2, w i ∉ P.cell ∨ w i ∈ P.bdry := fun i => by
        by_cases hic : w i ∈ P.cell
        · right; by_contra hib
          fin_cases i
          · exact hall ⟨hic, P.sep hpair hic hib⟩
          · exact hall ⟨P.sep (by rwa [Finset.pair_comm]) hic hib, hic⟩
        · exact Or.inl hic
      have hF0 : ∀ i : Fin 2, F (w i) = 0 := fun i => by
        rcases heach i with hnc | hb
        · simp [F, if_neg hnc]
        · have hiS : isSimplex (TM m) {w i} := isSimplex_mono hw
            (Finset.singleton_subset_iff.mpr (mem_image_of_mem w (mem_univ i)))
          simp [F, if_pos (P.sub hb), hf_bdry (w i) hb hiS]
      have hα0 : pullback π α w = 0 := alphaExt_on_extVerts _ t₀ fun i => P.ext (heach i)
      rw [hα0]; simp only [hF0 0, hF0 1, sub_self]
  have hcob3 : IsCobound3 (TM m) (cup12 (pullback π α) (pullback π β)) :=
    cup12_isCobound3_of_left hF_glob
      (pullback_isCocycle (hatProjSimp_isSimplicial n m h) (betaExt_isCocycle _ t₀))
  rcases hcob3 with ⟨z2, hz2⟩
  have hev0 : eval3 (TM m) (pullback π (cup12 α β)) = 0 := by
    have heq : eval3 (TM m) (pullback π (cup12 α β)) = eval3 (TM m) (cobound z2) :=
      Finset.sum_congr rfl fun s hs => by
        rw [pullback_cup12, hz2 s ⟨s, hs, Finset.Subset.rfl⟩]
    rw [heq, eval3_cobound]
  rw [eval3_hatProjSimp n m h
    (cup12_isCocycle (alphaExt_isCocycle _ t₀) (betaExt_isCocycle _ t₀)),
    eval3_alphaExt_cup_betaExt] at hev0
  have hp_gt : 3 ≤ p := (tower_prime_bounds n t₀.1).2.2.1
  have : Fact (1 < p) := ⟨by omega⟩
  have hsq : ((-1 : ZMod p) ^ (m - (n + 1)) * boolSgn (ZMod p) ((TM n).sgn t₀.1)) *
      ((-1 : ZMod p) ^ (m - (n + 1)) * boolSgn (ZMod p) ((TM n).sgn t₀.1)) = 1 := by
    have hb := boolSgn_mul_self (ZMod p) ((TM n).sgn t₀.1)
    have hm1 : ((-1 : ZMod p) ^ (m - (n + 1))) * ((-1 : ZMod p) ^ (m - (n + 1))) = 1 := by
      rw [← pow_add, show m - (n + 1) + (m - (n + 1)) = 2 * (m - (n + 1)) by omega,
        pow_mul, neg_one_sq, one_pow]
    calc ((-1 : ZMod p) ^ (m - (n + 1)) * boolSgn (ZMod p) ((TM n).sgn t₀.1)) *
          ((-1 : ZMod p) ^ (m - (n + 1)) * boolSgn (ZMod p) ((TM n).sgn t₀.1))
        = ((-1 : ZMod p) ^ (m - (n + 1)) * (-1 : ZMod p) ^ (m - (n + 1))) *
          (boolSgn (ZMod p) ((TM n).sgn t₀.1) * boolSgn (ZMod p) ((TM n).sgn t₀.1)) := by ring
      _ = 1 := by rw [hm1, hb, mul_one]
  rw [hev0, zero_mul] at hsq; exact zero_ne_one hsq

/-! #### The inverse limit `PeanoX` is a nondegenerate Peano continuum -/
private def PeanoX : Type := { x : ∀ n : ℕ, Geom (TM n) // ∀ n : ℕ, bondGeom n (x (n + 1)) = x n }
private noncomputable instance peanoXTop : TopologicalSpace PeanoX :=
  inferInstanceAs (TopologicalSpace { x : ∀ n, Geom (TM n) // ∀ n, bondGeom n (x (n + 1)) = x n })
private noncomputable instance peanoXT2 : T2Space PeanoX :=
  inferInstanceAs (T2Space { x : ∀ n, Geom (TM n) // ∀ n, bondGeom n (x (n + 1)) = x n })
private noncomputable instance peanoXMetrizable : TopologicalSpace.MetrizableSpace PeanoX := by
  let u : ∀ n : ℕ, UniformSpace (Geom (TM n)) :=
    fun n => TopologicalSpace.pseudoMetrizableSpaceUniformity (Geom (TM n))
  have hc : ∀ n : ℕ, (@uniformity (Geom (TM n)) (u n)).IsCountablyGenerated :=
    fun n => TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated (Geom (TM n))
  let upi : UniformSpace (∀ n : ℕ, Geom (TM n)) := Pi.uniformSpace (fun n => Geom (TM n))
  have hcg : (@uniformity (∀ n : ℕ, Geom (TM n)) upi).IsCountablyGenerated := by
    rw [Pi.uniformity]; exact @Filter.iInf.isCountablyGenerated _ _ _ _ fun n =>
      @Filter.comap.isCountablyGenerated _ _ _ (hc n) _
  have hpm : TopologicalSpace.PseudoMetrizableSpace (∀ n : ℕ, Geom (TM n)) := ⟨⟨upi, rfl, hcg⟩⟩
  have _ : TopologicalSpace.PseudoMetrizableSpace PeanoX :=
    @TopologicalSpace.PseudoMetrizableSpace.subtype (∀ n : ℕ, Geom (TM n)) _ hpm _
  exact TopologicalSpace.PseudoMetrizableSpace.toMetrizableSpace
private lemma continuous_peanoX_proj (n : ℕ) : Continuous (fun x : PeanoX => x.1 n) :=
  (continuous_apply n).comp continuous_subtype_val
private lemma peanoX_projGeom (x : PeanoX) (k m : ℕ) (h : k ≤ m) :
    projGeom k m h (x.1 m) = x.1 k := by
  induction m with
  | zero =>
    cases Nat.eq_zero_of_le_zero h; simp [projGeom_self]
  | succ m' ih =>
    by_cases he : k = m' + 1
    · subst he; simp [projGeom_self]
    · have h' : k ≤ m' := by omega
      rw [projGeom_succ k m' h', Function.comp_apply, x.2 m', ih h']
private lemma peanoX_lift (m : ℕ) (z : Geom (TM m)) : ∃ x : PeanoX, x.1 m = z := by
  let up : ∀ d : ℕ, Geom (TM (m + d)) := fun d =>
    Nat.rec z (fun d' prev => Classical.choose (bondGeom_surjective (m + d') prev)) d
  have hup : ∀ d : ℕ, bondGeom (m + d) (up (d + 1)) = up d := fun d =>
    Classical.choose_spec (bondGeom_surjective (m + d) (up d))
  let seq : ∀ n : ℕ, Geom (TM n) := fun n =>
    if h : n ≤ m then projGeom n m h z
    else (show m + (n - m) = n by omega) ▸ up (n - m)
  have hseq_m : seq m = z := by simp [seq, projGeom_self]
  have hseq_up : ∀ d : ℕ, seq (m + d) = up d := fun d => by
    cases d with
    | zero => exact hseq_m
    | succ d' =>
      have hnot : ¬ m + (d' + 1) ≤ m := by omega
      simp only [seq, dif_neg hnot]
      have he : m + (d' + 1) - m = d' + 1 := by omega
      generalize_proofs hp
      revert hp; rw [he]; intro _; rfl
  refine ⟨⟨seq, fun n => ?_⟩, hseq_m⟩
  by_cases hn : n + 1 ≤ m
  · have hn' : n ≤ m := by omega
    simp only [seq, dif_pos hn, dif_pos hn']
    have hrec : ∀ k (hk : n + 1 ≤ k), bondGeom n (projGeom (n + 1) k hk (seq k)) =
        projGeom n k (by omega) (seq k) := fun k hk => by
      induction k with
      | zero => omega
      | succ k' ih =>
        by_cases he : n + 1 = k' + 1
        · cases (by omega : n = k')
          rw [projGeom_self, projGeom_succ n n le_rfl, projGeom_self]; rfl
        · have hk' : n + 1 ≤ k' := by omega
          have hcomp : ∀ (a : Geom (TM (k' + 1))), bondGeom n (projGeom (n + 1) (k' + 1) hk a) =
                projGeom n (k' + 1) (by omega) a := fun a => by
            rw [projGeom_succ (n + 1) k' hk', projGeom_succ n k' (by omega)]
            have htr : ∀ (r : ℕ) (h1 : n + 1 ≤ r) (b : Geom (TM r)),
                bondGeom n (projGeom (n + 1) r h1 b) = projGeom n r (Nat.le_of_succ_le h1) b := by
              intro r; induction r with
              | zero => intro h1; omega
              | succ j ihj =>
                intro h1 b
                by_cases hj : n + 1 = j + 1
                · cases (by omega : n = j)
                  rw [projGeom_self, projGeom_succ n n le_rfl, projGeom_self]; rfl
                · rw [projGeom_succ (n + 1) j (by omega), projGeom_succ n j (by omega)]
                  exact ihj (by omega) (bondGeom j b)
            exact htr k' hk' (bondGeom k' a)
          exact hcomp (seq (k' + 1))
    simpa [hseq_m] using hrec m hn
  · have hge : m ≤ n := by omega
    let d := n - m
    have hnd : n = m + d := by omega
    have hrec_up : ∀ (r k : ℕ), r = m + k → bondGeom r (seq (r + 1)) = seq r := by
      intro _ k hr; subst hr; change bondGeom (m + k) (seq (m + (k + 1))) = seq (m + k)
      rw [hseq_up (k + 1), hseq_up k]; exact hup k
    exact hrec_up n d hnd
private noncomputable instance peanoXCompact : CompactSpace PeanoX := by
  have hclosed : IsClosed { x : ∀ n, Geom (TM n) | ∀ n, bondGeom n (x (n + 1)) = x n } := by
    have heq : { x : ∀ n, Geom (TM n) | ∀ n, bondGeom n (x (n + 1)) = x n } =
        ⋂ n : ℕ, { x | bondGeom n (x (n + 1)) = x n } := by ext x; simp
    rw [heq]; exact isClosed_iInter fun n =>
      isClosed_eq ((continuous_bondGeom n).comp (continuous_apply (n + 1))) (continuous_apply n)
  exact isCompact_iff_compactSpace.mp hclosed.isCompact
private noncomputable instance peanoXNontrivial : Nontrivial PeanoX := by
  have h0S : isSimplex (TM 0) {(0 : Fin 5)} :=
    ⟨Fin.succAbove 4, show Fin.succAbove 4 ∈ sphere3.tets by simp [sphere3],
      Finset.singleton_subset_iff.mpr
      (mem_image_of_mem _ (mem_univ 0))⟩
  have h1S : isSimplex (TM 0) {(1 : Fin 5)} :=
    ⟨Fin.succAbove 4, show Fin.succAbove 4 ∈ sphere3.tets by simp [sphere3],
      Finset.singleton_subset_iff.mpr
      (mem_image_of_mem _ (mem_univ 1))⟩
  rcases peanoX_lift 0 (geomVert (0 : Fin 5) h0S) with ⟨x₀, hx₀⟩
  rcases peanoX_lift 0 (geomVert (1 : Fin 5) h1S) with ⟨x₁, hx₁⟩; refine ⟨⟨x₀, x₁, fun h => ?_⟩⟩
  have hv : (x₀.1 0).val (0 : Fin 5) = (x₁.1 0).val (0 : Fin 5) :=
    congrArg (fun x : PeanoX => (x.1 0).val (0 : Fin 5)) h
  rw [hx₀, hx₁] at hv; change (if (0 : Fin 5) = 0 then (1 : ℝ) else 0) =
    (if (0 : Fin 5) = 1 then 1 else 0) at hv
  rw [if_pos rfl, if_neg (by omega)] at hv; norm_num at hv
private def cellSet (n : ℕ) (t : {t // t ∈ (TM n).tets}) : Set PeanoX :=
  { x | x.1 n ∈ subGeom (TM n) (Finset.univ.image t.1 : Set _) }
private lemma isClosed_cellSet (n : ℕ) (t : {t // t ∈ (TM n).tets}) : IsClosed (cellSet n t) :=
  (isClosed_subGeom (TM n) _).preimage (continuous_peanoX_proj n)
private lemma isConnected_cellSet (n : ℕ) (t : {t // t ∈ (TM n).tets}) :
    IsConnected (cellSet n t) := by
  let surgPull : ∀ k : ℕ, Set (TV k) → Set (HatV k) := fun k Q =>
    { w | match w.val with
      | Sum.inl a => a ∈ Q
      | Sum.inr tu => ∀ i : Fin 4, tu.1.1 i ∈ Q }
  have hsurg_pre : ∀ (k : ℕ) (Q : Set (TV k)),
      surgPinch (nextPrimes_ge2 (tower k)) ⁻¹' subGeom (TM k) Q =
        subGeom (HatM k) (surgPull k Q) := fun k Q => by
    ext y; constructor
    · intro hy w hwy
      have hwpos : 0 < y.val w := lt_of_le_of_ne (y.nonneg w) hwy.symm; rcases w with ⟨a | ⟨tk, u⟩⟩
      · have hpa : 0 < y.val ⟨Sum.inl a⟩ * surgPinchV (nextPrimes_ge2 (tower k)) ⟨Sum.inl a⟩ a := by
          dsimp only [surgPinchV]; rwa [if_pos rfl, mul_one]
        exact hy a (ne_of_gt (lt_of_lt_of_le hpa (Finset.single_le_sum
          (fun w' _ => mul_nonneg (y.nonneg w') (surgPinchV_nonneg _ w' a))
          (mem_univ (⟨Sum.inl a⟩ : HatV k)))))
      · intro i
        have hi : tk.1 i ∈ Finset.univ.image tk.1 :=
          mem_image_of_mem tk.1 (mem_univ i)
        refine hy (tk.1 i) (ne_of_gt (lt_of_lt_of_le
          (mul_pos hwpos (by simp only [surgPinchV, if_pos hi]; norm_num))
          (Finset.single_le_sum (fun w' _ => mul_nonneg (y.nonneg w') (surgPinchV_nonneg _ w' _))
            (mem_univ _))))
    · intro hy a ha; rcases Finset.exists_ne_zero_of_sum_ne_zero ha with ⟨w, _, hw⟩
      have hwQ := hy w (left_ne_zero_of_mul hw)
      have hwa := right_ne_zero_of_mul hw; rcases w with ⟨b | ⟨tk, u⟩⟩
      · dsimp only [surgPinchV] at hwa
        by_cases h : a = b
        · exact h ▸ hwQ
        · rw [if_neg h] at hwa; exact absurd rfl hwa
      · dsimp [surgPinchV] at hwa; split_ifs at hwa with h
        · rcases mem_image.mp h with ⟨i, _, rfl⟩; exact hwQ i
        · exact absurd rfl hwa
  have hsurg_conn : ∀ (k : ℕ) (Q : Set (TV k)), edgeConn (TM k) Q →
      edgeConn (HatM k) (surgPull k Q) := fun k Q hQ => by
    rcases hQ with ⟨⟨v₀, hv₀Q, hv₀S⟩, hconn⟩
    let hp := nextPrimes_ge2 (tower k)
    have hinlS : ∀ a, isSimplex (TM k) {a} → isSimplex (HatM k) {⟨Sum.inl a⟩} :=
      fun a ha => by simpa using isSurgSimplex_inl hp ha (by simp)
    have hinlE : ∀ a b, isSimplex (TM k) {a, b} →
        isSimplex (HatM k) {⟨Sum.inl a⟩, ⟨Sum.inl b⟩} := fun a b hab => by
      simpa using isSurgSimplex_inl hp hab (le_trans Finset.card_le_two (by omega))
    let R := fun u w : HatV k => u ∈ surgPull k Q ∧ w ∈ surgPull k Q ∧ isSimplex (HatM k) {u, w}
    have hto_inl : ∀ w ∈ surgPull k Q, isSimplex (HatM k) {w} →
        ∃ a ∈ Q, isSimplex (TM k) {a} ∧ Relation.ReflTransGen R w ⟨Sum.inl a⟩ := by
      intro w hwQ hwS; rcases w with ⟨a | ⟨tk, u⟩⟩
      · exact ⟨a, hwQ, by simpa [surgSimp] using surgSimp_isSimplicial hp _ hwS,
          Relation.ReflTransGen.refl⟩
      · have htk_sub : Set.range (surgEmb hp tk) ⊆ surgPull k Q := by
          rintro _ ⟨u', rfl⟩
          by_cases hm : u' ∈ Finset.univ.image (sig0 (hp tk.1 tk.2))
          · rcases mem_image.mp hm with ⟨i, _, rfl⟩; rw [surgEmb_sig0]; exact hwQ i
          · simp only [surgEmb, dif_neg hm]; exact hwQ
        rcases edgeConn_surgEmb_range hp tk with ⟨_, htk_conn⟩
        have hw_eq : (⟨Sum.inr ⟨tk, u⟩⟩ : HatV k) = surgEmb hp tk u.1 := by
          simp only [surgEmb, dif_neg u.2]
        have hs0_eq : (⟨Sum.inl (tk.1 0)⟩ : HatV k) = surgEmb hp tk (sig0 (hp tk.1 tk.2) 0) :=
          (surgEmb_sig0 hp tk 0).symm
        have h0M : isSimplex (TM k) {tk.1 0} := ⟨tk.1, tk.2,
            Finset.singleton_subset_iff.mpr (mem_image_of_mem tk.1 (mem_univ 0))⟩
        have hrel := htk_conn _ ⟨u.1, hw_eq.symm⟩ _ ⟨_, hs0_eq.symm⟩ hwS (hinlS _ h0M)
        have hmono : ∀ x y, Relation.ReflTransGen (fun p q =>
            p ∈ Set.range (surgEmb hp tk) ∧ q ∈ Set.range (surgEmb hp tk) ∧
              isSimplex (HatM k) {p, q}) x y → Relation.ReflTransGen R x y := by
          intro x y hr; induction hr with
          | refl => exact Relation.ReflTransGen.refl
          | @tail c d _ hcd ih =>
            exact ih.trans (Relation.ReflTransGen.single
              ⟨htk_sub hcd.1, htk_sub hcd.2.1, hcd.2.2⟩)
        exact ⟨tk.1 0, hwQ 0, h0M, hmono _ _ hrel⟩
    have hinl_chain : ∀ a b,
        Relation.ReflTransGen (fun x y => x ∈ Q ∧ y ∈ Q ∧ isSimplex (TM k) {x, y}) a b →
        Relation.ReflTransGen R ⟨Sum.inl a⟩ ⟨Sum.inl b⟩ := by
      intro a b hr; induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail c d _ hcd ih =>
        exact ih.trans (Relation.ReflTransGen.single ⟨hcd.1, hcd.2.1, hinlE c d hcd.2.2⟩)
    refine ⟨⟨⟨Sum.inl v₀⟩, hv₀Q, hinlS v₀ hv₀S⟩, fun u huQ w hwQ huS hwS => ?_⟩
    rcases hto_inl u huQ huS with ⟨a, haQ, haS, hua⟩
    rcases hto_inl w hwQ hwS with ⟨b, hbQ, hbS, hwb⟩
    have hsymm : ∀ x y, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
      intro x y hr; induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail c d _ hcd ih =>
        exact (Relation.ReflTransGen.single
          ⟨hcd.2.1, hcd.1, by rw [Finset.pair_comm]; exact hcd.2.2⟩).trans ih
    exact hua.trans ((hinl_chain a b (hconn a haQ b hbQ haS hbS)).trans (hsymm _ _ hwb))
  let Q : ∀ d : ℕ, Set (TV (n + d)) := fun d =>
    Nat.rec (Finset.univ.image t.1 : Set (TV n))
      (fun d' prev => { s : SdV (HatM (n + d')) | ∀ w ∈ s.val, w ∈ surgPull (n + d') prev }) d
  have hQ_conn : ∀ d : ℕ, edgeConn (TM (n + d)) (Q d) := fun d => by
    induction d with
    | zero =>
      refine ⟨⟨t.1 0, mem_image_of_mem t.1 (mem_univ 0),
        ⟨t.1, t.2, Finset.singleton_subset_iff.mpr (mem_image_of_mem t.1 (mem_univ
          0))⟩⟩,
        fun a ha b hb _ _ => Relation.ReflTransGen.single ⟨ha, hb, ⟨t.1, t.2, fun x hx => by
          rcases mem_insert.mp hx with rfl | hx
          · exact ha
          · exact (mem_singleton.mp hx) ▸ hb⟩⟩⟩
    | succ d' ih => exact edgeConn_sd (hsurg_conn (n + d') (Q d') ih)
  have hQ_pre : ∀ d : ℕ, bondGeom (n + d) ⁻¹' subGeom (TM (n + d)) (Q d) =
      subGeom (TM (n + d + 1)) (Q (d + 1)) := fun d => by
    change baryMap (HatM (n + d)) ⁻¹' (surgPinch _ ⁻¹' subGeom (TM (n + d)) (Q d)) = _
    rw [hsurg_pre, baryMap_preimage_subGeom]; rfl
  have hcont_p : ∀ (k m : ℕ) (h : k ≤ m), Continuous (projGeom k m h) := by
    intro k m h; induction m with
    | zero => cases Nat.eq_zero_of_le_zero h; rw [projGeom_self]; exact continuous_id
    | succ m' ih =>
      by_cases he : k = m' + 1
      · subst he; rw [projGeom_self]; exact continuous_id
      · rw [projGeom_succ k m' (by omega)]; exact (ih _).comp (continuous_bondGeom m')
  have hS_ge : ∀ k : ℕ, n ≤ k → ∀ x : PeanoX, x.1 n ∈ subGeom (TM n) (Q 0) ↔
        x.1 (n + (k - n)) ∈ subGeom (TM (n + (k - n))) (Q (k - n)) := by
    intro k hk x
    have hd : ∀ d : ℕ, x.1 n ∈ subGeom (TM n) (Q 0) ↔
        x.1 (n + d) ∈ subGeom (TM (n + d)) (Q d) := fun d => by
      induction d with
      | zero => exact Iff.rfl
      | succ d' ih =>
        have hpre := Set.ext_iff.mp (hQ_pre d') (x.1 (n + d' + 1))
        rw [Set.mem_preimage, x.2 (n + d')] at hpre; exact ih.trans hpre
    exact hd (k - n)
  let A : Set PeanoX := cellSet n t
  have hproj : ∀ d (z : Geom (TM (n + d))), z ∈ subGeom (TM (n + d)) (Q d) →
      ∃ x ∈ A, x.1 (n + d) = z := fun d z hz => by
    rcases peanoX_lift (n + d) z with ⟨x, hxz⟩
    have hdown : ∀ j, x.1 (n + j) ∈ subGeom (TM (n + j)) (Q j) → x.1 n ∈ subGeom (TM n) (Q 0) := by
      intro j; induction j with
      | zero => exact id
      | succ j' ih =>
        intro hj; apply ih
        have : x.1 (n + j' + 1) ∈ bondGeom (n + j') ⁻¹' subGeom (TM (n + j')) (Q j') :=
          (hQ_pre j').symm ▸ hj
        simpa [x.2 (n + j')] using this
    exact ⟨x, hdown d (hxz ▸ hz), hxz⟩
  rcases (isConnected_subGeom (hQ_conn 0)).nonempty with ⟨z₀, hz₀⟩
  rcases hproj 0 z₀ hz₀ with ⟨x₀, hx₀, _⟩; refine ⟨⟨x₀, hx₀⟩, fun U V hU hV hsub hAU hAV => ?_⟩
  by_contra hdisj
  have hdisj' : Disjoint (A ∩ U) (A ∩ V) := Set.disjoint_left.mpr fun x hxU hxV =>
    hdisj ⟨x, hxU.1, hxU.2, hxV.2⟩
  have hAc : IsClosed A := isClosed_cellSet n t
  have hcyl : ∀ (K W : Set PeanoX), IsCompact K → IsOpen W → K ⊆ W →
      ∃ (d : ℕ) (O : Set (Geom (TM (n + d)))), IsOpen O ∧
        K ⊆ (fun x : PeanoX => x.1 (n + d)) ⁻¹' O ∧
        (fun x : PeanoX => x.1 (n + d)) ⁻¹' O ⊆ W := by
    intro K W hK hW hKW; rcases isOpen_induced_iff.mp hW with ⟨W', hW', rfl⟩
    have hpt : ∀ x ∈ K, ∃ (d : ℕ) (O : Set (Geom (TM (n + d)))), IsOpen O ∧ x.1 (n + d) ∈ O ∧
          (fun y : PeanoX => y.1 (n + d)) ⁻¹' O ⊆ Subtype.val ⁻¹' W' := by
      intro x hxK; rw [isOpen_pi_iff] at hW'; rcases hW' x.1 (hKW hxK) with ⟨I, u, hu, hxu⟩
      let d : ℕ := I.sup id
      let O : Set (Geom (TM (n + d))) := ⋂ i : {i : ℕ // i ∈ I},
          projGeom i.1 (n + d) (le_trans (Finset.le_sup (f :=
            id) i.2) (Nat.le_add_left d n)) ⁻¹' u i.1
      refine ⟨d, O, isOpen_iInter_of_finite fun i => (hu i.1 i.2).1.preimage (hcont_p _ _ _),
        Set.mem_iInter.mpr fun i => by
          change projGeom i.1 (n + d) _ (x.1 (n + d)) ∈ u i.1
          rw [peanoX_projGeom]; exact (hu i.1 i.2).2,
        fun y hy => hxu fun i hi => by
          have := Set.mem_iInter.mp hy ⟨i, hi⟩
          change projGeom i (n + d) _ (y.1 (n + d)) ∈ u i at this; rwa [peanoX_projGeom] at this⟩
    choose df Of hOf hxOf hsubOf using hpt
    rcases hK.elim_finite_subcover
      (fun x : K => (fun y : PeanoX => y.1 (n + df x.1 x.2)) ⁻¹' Of x.1 x.2)
      (fun x => (hOf x.1 x.2).preimage (continuous_peanoX_proj _))
      (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxOf x hx⟩) with ⟨F, hF⟩
    let d : ℕ := F.sup fun x => df x.1 x.2
    let O : Set (Geom (TM (n + d))) := ⋃ x : {x : K // x ∈ F}, projGeom (n + df x.1.1 x.1.2) (n + d)
          (Nat.add_le_add_left (Finset.le_sup (f := fun z : K => df z.1 z.2) x.2) n) ⁻¹'
            Of x.1.1 x.1.2
    refine ⟨d, O, isOpen_iUnion fun x => (hOf _ _).preimage (hcont_p _ _ _),
      fun y hy => ?_, fun y hy => ?_⟩
    · rcases Set.mem_iUnion.mp (hF hy) with ⟨x, hFm⟩; rcases Set.mem_iUnion.mp hFm with ⟨hxF, hyx⟩
      refine Set.mem_iUnion.mpr ⟨⟨x, hxF⟩, ?_⟩
      rw [Set.mem_preimage, peanoX_projGeom]; exact hyx
    · rcases Set.mem_iUnion.mp hy with ⟨x, hyx⟩; rw [Set.mem_preimage, peanoX_projGeom] at hyx
      exact hsubOf x.1.1 x.1.2 hyx
  rcases hcyl (A \ V) U (hAc.sdiff hV).isCompact hU
    (fun x ⟨hxA, hxV⟩ => (hsub hxA).resolve_right hxV) with ⟨d₁, O₁, hO₁, h1a, h1b⟩
  rcases hcyl (A \ U) V (hAc.sdiff hU).isCompact hV
    (fun x ⟨hxA, hxU⟩ => (hsub hxA).resolve_left hxU) with ⟨d₂, O₂, hO₂, h2a, h2b⟩
  let d := max d₁ d₂
  let U_d := projGeom (n + d₁) (n + d) (Nat.add_le_add_left (le_max_left _ _) n) ⁻¹' O₁
  let V_d := projGeom (n + d₂) (n + d) (Nat.add_le_add_left (le_max_right _ _) n) ⁻¹' O₂
  have hmem_d : ∀ x ∈ A, x.1 (n + d) ∈ subGeom (TM (n + d)) (Q d) := fun x hx => by
    have := (hS_ge (n + d) (Nat.le_add_right n d) x).mp hx; rwa [Nat.add_sub_cancel_left] at this
  have hSd_sub : subGeom (TM (n + d)) (Q d) ⊆ U_d ∪ V_d := fun z hz => by
    rcases hproj d z hz with ⟨x, hxA, rfl⟩
    by_cases hxV : x ∈ V
    · have hxU : x ∉ U := fun hu => Set.disjoint_left.mp hdisj' ⟨hxA, hu⟩ ⟨hxA, hxV⟩
      right; change projGeom _ _ _ (x.1 (n + d)) ∈ O₂; rw [peanoX_projGeom]; exact h2a ⟨hxA, hxU⟩
    · left; change projGeom _ _ _ (x.1 (n + d)) ∈ O₁; rw [peanoX_projGeom]; exact h1a ⟨hxA, hxV⟩
  have hSdU : (subGeom (TM (n + d)) (Q d) ∩ U_d).Nonempty := by
    rcases hAU with ⟨x, hxA, hxU⟩
    have hxV : x ∉ V := fun hv => Set.disjoint_left.mp hdisj' ⟨hxA, hxU⟩ ⟨hxA, hv⟩
    exact ⟨x.1 (n + d), hmem_d x hxA,
      by change projGeom _ _ _ (x.1 (n + d)) ∈ O₁; rw [peanoX_projGeom]; exact h1a ⟨hxA, hxV⟩⟩
  have hSdV : (subGeom (TM (n + d)) (Q d) ∩ V_d).Nonempty := by
    rcases hAV with ⟨x, hxA, hxV⟩
    have hxU : x ∉ U := fun hu => Set.disjoint_left.mp hdisj' ⟨hxA, hu⟩ ⟨hxA, hxV⟩
    exact ⟨x.1 (n + d), hmem_d x hxA,
      by change projGeom _ _ _ (x.1 (n + d)) ∈ O₂; rw [peanoX_projGeom]; exact h2a ⟨hxA, hxU⟩⟩
  rcases (isConnected_subGeom (hQ_conn d)).2 U_d V_d
    (hO₁.preimage (hcont_p _ _ _)) (hO₂.preimage (hcont_p _ _ _)) hSd_sub hSdU hSdV
    with ⟨z, hzS, hzU, hzV⟩
  rcases hproj d z hzS with ⟨x, hxA, rfl⟩
  have hxU : x ∈ U := h1b (by
    change x.1 (n + d₁) ∈ O₁
    rw [← peanoX_projGeom x (n + d₁) (n + d) (Nat.add_le_add_left (le_max_left _ _) n)]; exact hzU)
  have hxV : x ∈ V := h2b (by
    change x.1 (n + d₂) ∈ O₂
    rw [← peanoX_projGeom x (n + d₂) (n + d) (Nat.add_le_add_left (le_max_right _ _) n)]; exact hzV)
  exact hdisj ⟨x, hxA, hxU, hxV⟩
private lemma peanoX_isPreconnected : IsPreconnected (Set.univ : Set PeanoX) := by
  have ht0 : (Fin.succAbove 4 : Fin 4 → Fin 5) ∈ (TM 0).tets :=
    show Fin.succAbove 4 ∈ sphere3.tets by simp [sphere3]
  let t₀ : {t // t ∈ (TM 0).tets} := ⟨Fin.succAbove 4, ht0⟩
  have hhit : ∀ t : {t // t ∈ (TM 0).tets}, (cellSet 0 t₀ ∩ cellSet 0 t).Nonempty := fun t => by
    have htm : t.1 ∈ sphere3.tets := t.2
    rcases mem_image.mp htm with ⟨k, _, hk⟩
    let a : Fin 5 := if k = 0 then 1 else 0
    have hak : a ≠ k := by dsimp only [a]; split_ifs with h <;> omega
    have ha4 : a ≠ 4 := by dsimp only [a]; split_ifs <;> omega
    rcases Fin.exists_succAbove_eq ha4 with ⟨i₀, hi₀⟩
    rcases Fin.exists_succAbove_eq hak with ⟨i₁, hi₁⟩
    have haS : isSimplex (TM 0) {a} := ⟨t₀.1, t₀.2, Finset.singleton_subset_iff.mpr
      (hi₀ ▸ mem_image_of_mem t₀.1 (mem_univ i₀))⟩
    rcases peanoX_lift 0 (geomVert a haS) with ⟨y, hy⟩
    refine ⟨y, fun v hv => ?_, fun v hv => ?_⟩
    · rw [hy] at hv; dsimp only [geomVert] at hv; split_ifs at hv with hv'
      exacts [(hv'.trans hi₀.symm) ▸ mem_image_of_mem t₀.1 (mem_univ i₀),
        absurd rfl hv]
    · rw [hy] at hv; dsimp only [geomVert] at hv; split_ifs at hv with hv'
      · rw [hv', ← hi₁]; exact congrFun hk i₁ ▸ mem_image_of_mem t.1 (mem_univ i₁)
      · exact absurd rfl hv
  intro U V hU hV hUV hU0 hV0
  have hcov : ∀ x : PeanoX, ∃ t : {t // t ∈ (TM 0).tets}, x ∈ cellSet 0 t := fun x => by
    rcases (x.1 0).carrier with ⟨tv, htv, hsub⟩
    exact ⟨⟨tv, htv⟩, fun v hv => hsub (mem_filter.mpr ⟨mem_univ v, hv⟩)⟩
  have hcell_sub : ∀ (t : {t // t ∈ (TM 0).tets}),
      ¬ (Set.univ ∩ (U ∩ V)).Nonempty → (cellSet 0 t ∩ U).Nonempty → cellSet 0 t ⊆ U := by
    intro t hno htU y hy; by_contra hyU
    have hyV : y ∈ V := by
      rcases hUV (Set.mem_univ y) with h1 | h2
      exacts [absurd h1 hyU, h2]
    rcases (isConnected_cellSet 0 t).2 U V hU hV (fun z _ => hUV (Set.mem_univ z))
      htU ⟨y, hy, hyV⟩ with ⟨z, _, hzU, hzV⟩
    exact hno ⟨z, Set.mem_univ z, hzU, hzV⟩
  by_contra hno
  rcases hU0 with ⟨x₁, _, hx₁⟩; rcases hV0 with ⟨x₂, _, hx₂⟩
  rcases hcov x₁ with ⟨t₁, ht₁⟩; rcases hcov x₂ with ⟨t₂, ht₂⟩
  rcases hhit t₁ with ⟨y₁, hy₁0, hy₁1⟩; rcases hhit t₂ with ⟨y₂, hy₂0, hy₂2⟩
  have h0U : cellSet 0 t₀ ⊆ U := hcell_sub t₀ hno ⟨y₁, hy₁0, hcell_sub t₁ hno ⟨x₁, ht₁, hx₁⟩ hy₁1⟩
  have hy₂U : y₂ ∈ U := h0U hy₂0
  exact hno ⟨x₂, Set.mem_univ x₂, hcell_sub t₂ hno ⟨y₂, hy₂2, hy₂U⟩ ht₂, hx₂⟩
private noncomputable instance peanoXConnected : ConnectedSpace PeanoX :=
  { toPreconnectedSpace := ⟨peanoX_isPreconnected⟩, toNonempty := inferInstance }
private lemma peanoX_open_cylinder {U : Set PeanoX} (hU : IsOpen U) {x : PeanoX} (hx : x ∈ U) :
    ∃ (I : Finset ℕ) (ε : ℝ), 0 < ε ∧
      ∀ y : PeanoX, (∀ i ∈ I, ∀ v : TV i, |(y.1 i).val v - (x.1 i).val v| < ε) → y ∈ U := by
  rcases isOpen_induced_iff.mp hU with ⟨U', hU', hUeq⟩
  have hxU : x.1 ∈ U' := by have : x ∈ Subtype.val ⁻¹' U' := hUeq.symm ▸ hx; exact this
  rcases isOpen_pi_iff.mp hU' x.1 hxU with ⟨I, u, hu, hxu⟩
  have heps : ∀ i ∈ I, ∃ δ : ℝ, 0 < δ ∧
      ∀ z : Geom (TM i), (∀ v : TV i, |z.val v - (x.1 i).val v| < δ) → z ∈ u i := fun i hi => by
    rcases isOpen_induced_iff.mp (hu i hi).1 with ⟨ui', hui', huieq⟩
    have hxi : (x.1 i).val ∈ ui' := by
      have : x.1 i ∈ Geom.val ⁻¹' ui' := huieq.symm ▸ (hu i hi).2; exact this
    rcases isOpen_pi_iff.mp hui' (x.1 i).val hxi with ⟨J, q, hq, hxq⟩
    by_cases hJ : J.Nonempty
    · have hqδ : ∀ v ∈ J, ∃ η : ℝ, 0 < η ∧
          ∀ r : ℝ, |r - (x.1 i).val v| < η → r ∈ q v := fun v hv => by
        rcases Metric.isOpen_iff.mp (hq v hv).1 _ (hq v hv).2 with ⟨η, hη, hs⟩
        exact ⟨η, hη, fun r hr => hs hr⟩
      choose ηf hηf hsf using hqδ
      refine ⟨J.attach.inf' (Finset.attach_nonempty_iff.mpr hJ) fun v => ηf v.1 v.2,
        (Finset.lt_inf'_iff _).mpr fun v _ => hηf v.1 v.2, fun z hz => ?_⟩
      rw [← huieq]; exact hxq fun v hv => hsf v hv _ (lt_of_lt_of_le (hz v)
        (Finset.inf'_le _ (Finset.mem_attach J ⟨v, hv⟩)))
    · exact ⟨1, one_pos, fun _ _ => huieq ▸ hxq fun v hv => absurd ⟨v, hv⟩ hJ⟩
  by_cases hI : I.Nonempty
  · choose δf hδf hsf using heps
    refine ⟨I, I.attach.inf' (Finset.attach_nonempty_iff.mpr hI) fun i => δf i.1 i.2,
      (Finset.lt_inf'_iff _).mpr fun i _ => hδf i.1 i.2, fun y hy => ?_⟩
    rw [← hUeq]; exact hxu fun i hi => hsf i hi (y.1 i) fun v => lt_of_lt_of_le (hy i hi v)
      (Finset.inf'_le _ (Finset.mem_attach I ⟨i, hi⟩))
  · exact ⟨I, 1, one_pos, fun _ _ => hUeq ▸ hxu fun i hi => absurd ⟨i, hi⟩ hI⟩
private noncomputable instance peanoXLocConnected : LocallyConnectedSpace PeanoX := by
  refine locallyConnectedSpace_iff_connected_subsets.mpr fun x U hU => ?_
  rcases mem_nhds_iff.mp hU with ⟨W, hWU, hWopen, hxW⟩
  rcases peanoX_open_cylinder hWopen hxW with ⟨I, ε, hε, hcyl⟩
  rcases ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num : (3 / 4 : ℝ) < 1)).eventually (gt_mem_nhds hε)).exists with ⟨d, hd⟩
  let m : ℕ := I.sup id + d
  have hIm : ∀ i ∈ I, i ≤ m := fun i hi =>
    le_trans (Finset.le_sup (f := id) hi) (Nat.le_add_right _ _)
  let supp : Finset (TV m) := Finset.univ.filter fun v => (x.1 m).val v ≠ 0
  let C : Set PeanoX :=
    ⋃ t : {t : {t // t ∈ (TM m).tets} // supp ⊆ Finset.univ.image t.1}, cellSet m t.1
  have hCU : C ⊆ U := by
    intro y hy; rcases Set.mem_iUnion.mp hy with ⟨⟨t, hts⟩, hyt⟩
    refine hWU (hcyl y fun i hi v => ?_)
    rw [← peanoX_projGeom y i m (hIm i hi), ← peanoX_projGeom x i m (hIm i hi)]
    have hle : d ≤ m - i := by have := Finset.le_sup (f := id) hi; dsimp [m] at this ⊢; omega
    exact lt_of_le_of_lt (projGeom_mesh i m (hIm i hi) ⟨t.1, t.2, hyt,
      fun u hu => hts (mem_filter.mpr ⟨mem_univ u, hu⟩)⟩ v)
      (lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle) hd)
  have hCnhds : C ∈ nhds x := by
    let bad : Set PeanoX :=
      ⋃ t : {t : {t // t ∈ (TM m).tets} // ¬ supp ⊆ Finset.univ.image t.1}, cellSet m t.1
    have hbad_cl : IsClosed bad := isClosed_iUnion_of_finite fun t => isClosed_cellSet m t.1
    have hx_not : x ∉ bad := fun hb => by
      rcases Set.mem_iUnion.mp hb with ⟨⟨t, hnot⟩, hxt⟩
      exact hnot fun v hv => hxt v (mem_filter.mp hv).2
    refine Filter.mem_of_superset (hbad_cl.isOpen_compl.mem_nhds hx_not) fun y hy => ?_
    rcases (y.1 m).carrier with ⟨tv, htv, hsub⟩
    let t : {t // t ∈ (TM m).tets} := ⟨tv, htv⟩
    have hyt : y ∈ cellSet m t := fun v hv => hsub (mem_filter.mpr ⟨mem_univ v, hv⟩)
    exact if hts : supp ⊆ Finset.univ.image t.1 then Set.mem_iUnion.mpr ⟨⟨t, hts⟩, hyt⟩
      else absurd (Set.mem_iUnion.mpr ⟨⟨t, hts⟩, hyt⟩) hy
  rcases (x.1 m).carrier with ⟨tv, htv, hsub⟩
  have hx_mem : ∀ t : {t : {t // t ∈ (TM m).tets} // supp ⊆ Finset.univ.image t.1},
      x ∈ cellSet m t.1 := fun t v hv => t.2 (mem_filter.mpr ⟨mem_univ v, hv⟩)
  exact ⟨C, hCnhds, isPreconnected_iUnion ⟨x, Set.mem_iInter.mpr hx_mem⟩
    fun t => (isConnected_cellSet m t.1).isPreconnected, hCU⟩

/-! ### Section 6: Simplicial approximation, cup-product obstruction, and rigidity of `id` -/
private lemma star_approx {W : Type} {G : PeanoX → W → ℝ}
    (hG : ∀ w, Continuous (fun x => G x w)) (hpos : ∀ x, ∃ w, 0 < G x w) (m₀ : ℕ) :
    ∃ (m : ℕ) (_ : m₀ ≤ m) (φ : TV m → W),
      ∀ (x : PeanoX) (u : TV m), 0 < (x.1 m).val u → 0 < G x (φ u) := by
  have hloc : ∀ x : PeanoX, ∃ (w : W) (I : Finset ℕ) (ε : ℝ), 0 < ε ∧
      ∀ y : PeanoX, (∀ i ∈ I, ∀ v : TV i, |(y.1 i).val v - (x.1 i).val v| < ε) →
        0 < G y w := fun x => by
    rcases hpos x with ⟨w, hwx⟩
    rcases peanoX_open_cylinder (isOpen_lt continuous_const (hG w)) hwx with ⟨I, ε, hε, hc⟩
    exact ⟨w, I, ε, hε, hc⟩
  choose wf If εf hεf hspec using hloc
  let ball : PeanoX → Set PeanoX := fun a =>
    { y | ∀ i ∈ If a, ∀ v : TV i, |(y.1 i).val v - (a.1 i).val v| < εf a / 2 }
  have hball_open : ∀ a : PeanoX, IsOpen (ball a) := fun a => by
    have heq : ball a = ⋂ i ∈ If a, ⋂ v : TV i,
        { y : PeanoX | |(y.1 i).val v - (a.1 i).val v| < εf a / 2 } := by ext y; simp [ball]
    rw [heq]; exact (If a).finite_toSet.isOpen_biInter fun i _ => isOpen_iInter_of_finite fun v =>
      isOpen_lt ((((continuous_geom_val (TM i) v).comp (continuous_peanoX_proj i)).sub
        continuous_const).abs) continuous_const
  rcases isCompact_univ.elim_finite_subcover ball hball_open
    (fun x _ => Set.mem_iUnion.mpr ⟨x, fun i _ v => by simp [half_pos (hεf x)]⟩) with ⟨A, hA⟩
  rcases (inferInstance : Nonempty PeanoX) with ⟨x₀⟩
  have hAne : A.Nonempty := by
    rcases Set.mem_iUnion.mp (hA (Set.mem_univ x₀)) with ⟨a, hma⟩
    rcases Set.mem_iUnion.mp hma with ⟨haA, _⟩; exact ⟨a, haA⟩
  let ε₀ : ℝ := A.inf' hAne fun a => εf a / 2
  have hε₀ : 0 < ε₀ := (Finset.lt_inf'_iff _).mpr fun a _ => half_pos (hεf a)
  rcases ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num : (3 / 4 : ℝ) < 1)).eventually (gt_mem_nhds (half_pos hε₀))).exists with ⟨d, hd⟩
  classical
  let K : Finset ℕ := A.biUnion If
  let m : ℕ := max m₀ (K.sup id) + d
  have hm₀ : m₀ ≤ m := le_trans (le_max_left _ _) (Nat.le_add_right _ _)
  rcases hpos x₀ with ⟨w₀, _⟩
  let φ : TV m → W := fun u =>
    if hu : ∃ y : PeanoX, 0 < (y.1 m).val u then
      let y := Classical.choose hu
      have hcov : ∃ a ∈ A, y ∈ ball a := by simpa using hA (Set.mem_univ y)
      wf (Classical.choose hcov)
    else w₀
  refine ⟨m, hm₀, φ, fun x u hxu => ?_⟩
  have hex : ∃ y : PeanoX, 0 < (y.1 m).val u := ⟨x, hxu⟩
  set y := Classical.choose hex
  have hyu : 0 < (y.1 m).val u := Classical.choose_spec hex
  have hcov : ∃ a ∈ A, y ∈ ball a := by simpa using hA (Set.mem_univ y)
  set a := Classical.choose hcov; rcases Classical.choose_spec hcov with ⟨haA, hya⟩
  have hφ : φ u = wf a := dif_pos hex; rw [hφ]; refine hspec a x fun i hi v => ?_
  have hiK : i ∈ K := Finset.mem_biUnion.mpr ⟨a, haA, hi⟩
  have him : i ≤ m := le_trans (le_trans (Finset.le_sup (f := id) hiK) (le_max_right _ _))
    (Nat.le_add_right _ _)
  have hdm : d ≤ m - i := by
    have : i ≤ max m₀ (K.sup id) := le_trans (Finset.le_sup (f := id) hiK) (le_max_right _ _)
    omega
  have hxy : |(x.1 i).val v - (y.1 i).val v| < εf a / 2 := by
    rw [← peanoX_projGeom x i m him, ← peanoX_projGeom y i m him]
    have h1 := projGeom_star_dist i m him hxu hyu v
    have h2 : (3 / 4 : ℝ) ^ (m - i) ≤ (3 / 4 : ℝ) ^ d :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hdm
    have h3 : ε₀ ≤ εf a / 2 := Finset.inf'_le _ haA; linarith
  have hya' : |(y.1 i).val v - (a.1 i).val v| < εf a / 2 := hya i hi v
  have htri := abs_sub_le ((x.1 i).val v) ((y.1 i).val v) ((a.1 i).val v); linarith
private lemma barycenter_lift (m : ℕ) {s : Finset (TV m)} (hne : s.Nonempty)
    (hs : isSimplex (TM m) s) :
    ∃ x : PeanoX, ∀ u ∈ s, 0 < (x.1 m).val u := by
  let z : Geom (TM m) :=
    { val := fun u => if u ∈ s then (s.card : ℝ)⁻¹ else 0
      nonneg := fun u => by split_ifs <;> positivity
      sum_one := by
        simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne')
      carrier := isSimplex_mono hs fun u hu => by
        have := (mem_filter.mp hu).2; by_contra hn; simp [hn] at this }
  rcases peanoX_lift m z with ⟨x, hxz⟩; refine ⟨x, fun u hu => ?_⟩
  rw [hxz]; simp [z, if_pos hu, Finset.card_pos.mpr hne]
private lemma isSimplicial_of_star {W : Type} [LinearOrder W] [Fintype W] {L : PMan3 W}
    {F : PeanoX → Geom L} {m : ℕ} {φ : TV m → W}
    (hφ : ∀ x u, 0 < (x.1 m).val u → 0 < (F x).val (φ u)) :
    IsSimplicial (TM m) L φ := by
  intro s hs
  by_cases hne : s.Nonempty
  · rcases barycenter_lift m hne hs with ⟨x, hx⟩
    refine isSimplex_mono (F x).carrier fun w hw => ?_
    rcases mem_image.mp hw with ⟨u, hu, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, ne_of_gt (hφ x u (hx u hu))⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.image_empty]
    rcases L.nonempty with ⟨t, ht⟩; exact ⟨t, ht, Finset.empty_subset _⟩
private lemma contiguous_of_star {W : Type} [LinearOrder W] [Fintype W] {L : PMan3 W}
    {F : PeanoX → Geom L} {m : ℕ} {φ ψ : TV m → W}
    (hφ : ∀ x u, 0 < (x.1 m).val u → 0 < (F x).val (φ u))
    (hψ : ∀ x u, 0 < (x.1 m).val u → 0 < (F x).val (ψ u)) :
    ContiguousOn (isSimplex (TM m)) (isSimplex L) φ ψ := by
  intro s hs
  by_cases hne : s.Nonempty
  · rcases barycenter_lift m hne hs with ⟨x, hx⟩
    refine isSimplex_mono (F x).carrier fun w hw => ?_
    rcases Finset.mem_union.mp hw with h1 | h2
    · rcases mem_image.mp h1 with ⟨u, hu, rfl⟩
      exact mem_filter.mpr ⟨mem_univ _, ne_of_gt (hφ x u (hx u hu))⟩
    · rcases mem_image.mp h2 with ⟨u, hu, rfl⟩
      exact mem_filter.mpr ⟨mem_univ _, ne_of_gt (hψ x u (hx u hu))⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp only [Finset.image_empty, Finset.union_empty]
    rcases L.nonempty with ⟨t, ht⟩; exact ⟨t, ht, Finset.empty_subset _⟩
private lemma geom_sphere3_exists_zero (z : Geom (TM 0)) : ∃ v : Fin 5, z.val v = 0 := by
  rcases z.carrier with ⟨t, _, hsub⟩
  have hlt : (Finset.univ.image t).card < (Finset.univ : Finset (Fin 5)).card :=
    lt_of_le_of_lt Finset.card_image_le (by simp)
  rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨v, _, hvn⟩
  exact ⟨v, Classical.byContradiction fun hne =>
    hvn (hsub (mem_filter.mpr ⟨mem_univ v, hne⟩))⟩
private lemma sphere3_close_contig {F : PeanoX → Geom (TM 0)} (hF : Continuous F)
    (hclose : ∀ (x : PeanoX) (v : Fin 5), |(F x).val v - (x.1 0).val v| < 1 / 5) :
    ∃ m₀ : ℕ, ∀ (m : ℕ), m₀ ≤ m → ∀ (φ₀ φ₁ : TV m → TV 0),
      (∀ (x : PeanoX) (u : TV m), 0 < (x.1 m).val u → 0 < (x.1 0).val (φ₀ u)) →
      (∀ (x : PeanoX) (u : TV m), 0 < (x.1 m).val u → 0 < (F x).val (φ₁ u)) →
      Relation.ReflTransGen (ContiguousOn (isSimplex (TM m)) (isSimplex (TM 0))) φ₀ φ₁ := by
  let zf : PeanoX × Set.Icc (0 : ℝ) 1 → Fin 5 → ℝ := fun xs v =>
    (1 - xs.2.1) * (xs.1.1 0).val v + xs.2.1 * (F xs.1).val v
  let μf : PeanoX × Set.Icc (0 : ℝ) 1 → ℝ := fun xs =>
    Finset.univ.inf' Finset.univ_nonempty (zf xs)
  have hμ_nonneg : ∀ xs, 0 ≤ μf xs := fun xs =>
    Finset.le_inf' Finset.univ_nonempty _ fun v _ =>
      add_nonneg (mul_nonneg (sub_nonneg.mpr xs.2.2.2) ((xs.1.1 0).nonneg v))
        (mul_nonneg xs.2.2.1 ((F xs.1).nonneg v))
  have hμ_lt : ∀ xs, μf xs < 1 / 5 := fun xs => by
    rcases geom_sphere3_exists_zero (xs.1.1 0) with ⟨v₀, hv₀⟩
    have hle : μf xs ≤ zf xs v₀ := Finset.inf'_le _ (mem_univ v₀)
    have hf1 : (F xs.1).val v₀ < 1 / 5 := by have hc := (abs_lt.mp (hclose xs.1 v₀)).2; linarith
    have hs1 : xs.2.1 ≤ 1 := xs.2.2.2
    have hf0 : 0 ≤ (F xs.1).val v₀ := (F xs.1).nonneg v₀
    have hzv : zf xs v₀ = xs.2.1 * (F xs.1).val v₀ := by simp [zf, hv₀]
    nlinarith
  have hzf_cont : ∀ v : Fin 5, Continuous (fun xs => zf xs v) := fun v =>
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      (((continuous_geom_val (TM 0) v).comp (continuous_peanoX_proj 0)).comp continuous_fst)).add
    ((continuous_subtype_val.comp continuous_snd).mul
      (((continuous_geom_val (TM 0) v).comp hF).comp continuous_fst))
  have hμ_cont : Continuous μf := by
    have heq : ∀ (g : PeanoX × Set.Icc (0 : ℝ) 1 → Fin 5 → ℝ),
        (∀ v, Continuous (fun xs => g xs v)) →
        Continuous (fun xs => Finset.univ.inf' Finset.univ_nonempty (g xs)) := fun g hg => by
      have hf5 : ∀ a : Fin 5 → ℝ, Finset.univ.inf' Finset.univ_nonempty a =
          min (a 0) (min (a 1) (min (a 2) (min (a 3) (a 4)))) := fun a => by
        apply le_antisymm
        · have hle : ∀ v : Fin 5, Finset.univ.inf' Finset.univ_nonempty a ≤ a v := fun v =>
            Finset.inf'_le a (mem_univ v)
          simp [hle 0, hle 1, hle 2, hle 3, hle 4]
        · refine Finset.le_inf' Finset.univ_nonempty _ fun v _ => ?_
          fin_cases v <;> simp
      simp_rw [hf5]
      exact (hg 0).min ((hg 1).min ((hg 2).min ((hg 3).min (hg 4))))
    exact heq zf hzf_cont
  let H : PeanoX × Set.Icc (0 : ℝ) 1 → Geom (TM 0) := fun xs =>
    { val := fun v => (zf xs v - μf xs) / (1 - 5 * μf xs)
      nonneg := fun v => div_nonneg (sub_nonneg.mpr (Finset.inf'_le _ (mem_univ v)))
        (by linarith [hμ_lt xs])
      sum_one := by
        have hpos : (1 - 5 * μf xs : ℝ) ≠ 0 := by linarith [hμ_lt xs]
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, show Fintype.card (TV 0) = 5 from rfl]
        have hzs : ∑ v : TV 0, zf xs v = 1 := by
          simp only [zf, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [(xs.1.1 0).sum_one, (F xs.1).sum_one]; ring
        rw [hzs, nsmul_eq_mul]; exact mul_inv_cancel₀ hpos
      carrier := by
        obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (zf xs)
        refine ⟨v₀.succAbove, show v₀.succAbove ∈ sphere3.tets by simp [sphere3], fun v hv => ?_⟩
        have hne : v ≠ v₀ := fun he =>
          (mem_filter.mp hv).2 (by rw [he, ← hv₀, sub_self, zero_div])
        rcases Fin.exists_succAbove_eq hne with ⟨a, ha⟩
        exact ha ▸ mem_image_of_mem _ (mem_univ a) }
  have hH_cont : ∀ v : Fin 5, Continuous (fun xs => (H xs).val v) := fun v =>
    ((hzf_cont v).sub hμ_cont).div (continuous_const.sub (continuous_const.mul hμ_cont))
      fun xs => by linarith [hμ_lt xs]
  have hH0 : ∀ x, H (x, ⟨0, by norm_num⟩) = x.1 0 := fun x => by
    have hμ0 : μf (x, ⟨0, by norm_num⟩) = 0 := le_antisymm
      (by rcases geom_sphere3_exists_zero (x.1 0) with ⟨v, hv⟩
          exact le_trans (Finset.inf'_le _ (mem_univ v)) (by simp [zf, hv]))
      (hμ_nonneg (x, ⟨0, by norm_num⟩))
    exact geom_ext fun v => by dsimp only [H, zf]; rw [hμ0]; simp
  have hH1 : ∀ x, H (x, ⟨1, by norm_num⟩) = F x := fun x => by
    have hμ1 : μf (x, ⟨1, by norm_num⟩) = 0 := le_antisymm
      (by rcases geom_sphere3_exists_zero (F x) with ⟨v, hv⟩
          exact le_trans (Finset.inf'_le _ (mem_univ v)) (by simp [zf, hv]))
      (hμ_nonneg (x, ⟨1, by norm_num⟩))
    exact geom_ext fun v => by dsimp only [H, zf]; rw [hμ1]; simp
  have hstep_δ : ∃ K : ℕ, 1 ≤ K ∧ ∀ (k : ℕ) (hk : k < K) (x : PeanoX) (v : Fin 5),
      let s0 : Set.Icc (0 : ℝ) 1 := ⟨(k : ℝ) / K,
        ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr hk.le) (Nat.cast_nonneg _)⟩⟩
      let s1 : Set.Icc (0 : ℝ) 1 := ⟨((k + 1 : ℕ) : ℝ) / K,
        ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr hk) (Nat.cast_nonneg _)⟩⟩
      |(H (x, s1)).val v - (H (x, s0)).val v| < 1 / 10 := by
    have hpt : ∀ xs : PeanoX × Set.Icc (0 : ℝ) 1, ∃ (U : Set PeanoX) (δ : ℝ),
        IsOpen U ∧ xs.1 ∈ U ∧ 0 < δ ∧
        ∀ y ∈ U, ∀ t : Set.Icc (0 : ℝ) 1, |t.1 - xs.2.1| < δ →
          ∀ v : Fin 5, |(H (y, t)).val v - (H xs).val v| < 1 / 20 := fun xs => by
      have ho : IsOpen { yt : PeanoX × Set.Icc (0 : ℝ) 1 |
          ∀ v : Fin 5, |(H yt).val v - (H xs).val v| < 1 / 20 } := by
        have he : { yt : PeanoX × Set.Icc (0 : ℝ) 1 |
            ∀ v : Fin 5, |(H yt).val v - (H xs).val v| < 1 / 20 } =
            ⋂ v : Fin 5, { yt | |(H yt).val v - (H xs).val v| < 1 / 20 } := by ext; simp
        rw [he]
        exact isOpen_iInter_of_finite fun v => isOpen_lt ((hH_cont v).sub continuous_const).abs
          continuous_const
      rcases isOpen_prod_iff.mp ho xs.1 xs.2 (fun v => by simp)
        with ⟨U, V, hU, hV, hxU, hsV, hsub⟩
      rcases Metric.isOpen_iff.mp hV xs.2 hsV with ⟨δ, hδ, hδV⟩
      exact ⟨U, δ, hU, hxU, hδ, fun y hy t ht v =>
        hsub ⟨hy, hδV (by rwa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq])⟩ v⟩
    choose Uf δf hUf hxUf hδf hsubf using hpt
    let box : PeanoX × Set.Icc (0 : ℝ) 1 → Set (PeanoX × Set.Icc (0 : ℝ) 1) := fun xs =>
      Uf xs ×ˢ { t : Set.Icc (0 : ℝ) 1 | |t.1 - xs.2.1| < δf xs / 2 }
    have hbox_o : ∀ xs, IsOpen (box xs) := fun xs => (hUf xs).prod
      (isOpen_lt (continuous_subtype_val.sub continuous_const).abs continuous_const)
    rcases isCompact_univ.elim_finite_subcover box hbox_o
      (fun xs _ => Set.mem_iUnion.mpr ⟨xs, hxUf xs, by simp [half_pos (hδf xs)]⟩) with ⟨B, hB⟩
    rcases (inferInstance : Nonempty PeanoX) with ⟨x₀⟩
    have hBne : B.Nonempty := by
      rcases Set.mem_iUnion.mp (hB (Set.mem_univ (x₀, ⟨0, by norm_num⟩))) with ⟨b, hmb⟩
      rcases Set.mem_iUnion.mp hmb with ⟨hbB, _⟩; exact ⟨b, hbB⟩
    let δ₀ : ℝ := B.inf' hBne fun b => δf b / 2
    have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun b _ => half_pos (hδf b)
    rcases exists_nat_one_div_lt hδ₀ with ⟨K₀, hK₀⟩; refine ⟨K₀ + 1, by omega, fun k hk x v => ?_⟩
    set s0 : Set.Icc (0 : ℝ) 1 := ⟨(k : ℝ) / (K₀ + 1 : ℕ),
      ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr hk.le) (Nat.cast_nonneg _)⟩⟩
    set s1 : Set.Icc (0 : ℝ) 1 := ⟨((k + 1 : ℕ) : ℝ) / (K₀ + 1 : ℕ),
      ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr hk) (Nat.cast_nonneg _)⟩⟩
    have hcov : ∃ b ∈ B, (x, s0) ∈ box b := by simpa using hB (Set.mem_univ (x, s0))
    rcases hcov with ⟨b, hbB, hxUb, hs0b⟩
    have hd01 : |s1.1 - s0.1| < δf b / 2 := by
      have heq : s1.1 - s0.1 = 1 / ((K₀ : ℝ) + 1) := by dsimp [s0, s1]; push_cast; field_simp; ring
      rw [heq, abs_of_pos (by positivity)]; exact lt_of_lt_of_le hK₀ (Finset.inf'_le _ hbB)
    have hs1b : |s1.1 - b.2.1| < δf b := by
      have htri := abs_add_le (s1.1 - s0.1) (s0.1 - b.2.1)
      rw [show s1.1 - s0.1 + (s0.1 - b.2.1) = s1.1 - b.2.1 by ring] at htri
      have : |s0.1 - b.2.1| < δf b / 2 := hs0b; linarith
    have hs0b' : |s0.1 - b.2.1| < δf b := lt_trans hs0b (half_lt_self (hδf b))
    have a0 := hsubf b x hxUb s0 hs0b' v
    have a1 := hsubf b x hxUb s1 hs1b v
    have htri := abs_sub_le ((H (x, s1)).val v) ((H b).val v) ((H (x, s0)).val v)
    rw [abs_sub_comm ((H b).val v)] at htri; linarith
  rcases hstep_δ with ⟨K, hK1, hKspec⟩
  let ptI : ∀ k : ℕ, k ≤ K → Set.Icc (0 : ℝ) 1 := fun k hk =>
    ⟨(k : ℝ) / K, ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr hk) (Nat.cast_nonneg _)⟩⟩
  have hlink : ∀ (k : ℕ) (hk : k < K), ∃ (mk : ℕ) (ψ : TV mk → TV 0),
      ∀ (x : PeanoX) (u : TV mk), 0 < (x.1 mk).val u →
        0 < (H (x, ptI k hk.le)).val (ψ u) ∧ 0 < (H (x, ptI (k + 1) hk)).val (ψ u) := by
    intro k hk
    let G : PeanoX → TV 0 → ℝ := fun x v =>
      min ((H (x, ptI k hk.le)).val v) ((H (x, ptI (k + 1) hk)).val v)
    have hGc : ∀ v, Continuous (fun x => G x v) := fun v =>
      ((hH_cont v).comp (continuous_id.prodMk continuous_const)).min
      ((hH_cont v).comp (continuous_id.prodMk continuous_const))
    have hGp : ∀ x, ∃ v : TV 0, 0 < G x v := fun x => by
      have hex : ∃ v : Fin 5, (1 / 5 : ℝ) ≤ (H (x, ptI k hk.le)).val v := by
        by_contra hall
        have hlt : ∑ v : Fin 5, (H (x, ptI k hk.le)).val v < ∑ _ : Fin 5, (1 / 5 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ =>
            not_le.mp fun h => hall ⟨v, h⟩
        have hs1 : ∑ v : Fin 5, (H (x, ptI k hk.le)).val v = 1 := (H (x, ptI k hk.le)).sum_one
        have hs2 : ∑ _ : Fin 5, (1 / 5 : ℝ) = 1 := by norm_num
        linarith
      rcases hex with ⟨v, hv⟩
      have hdiff := (abs_lt.mp (hKspec k hk x v)).1; exact ⟨v, lt_min (by linarith) (by linarith)⟩
    rcases star_approx hGc hGp 0 with ⟨mk, _, ψ, hψ⟩
    exact ⟨mk, ψ, fun x u hxu => lt_min_iff.mp (hψ x u hxu)⟩
  choose mkf ψf hψf using hlink
  let m₀ : ℕ := (Finset.univ : Finset (Fin K)).sup fun k => mkf k.1 k.2
  refine ⟨m₀, fun m hm φ₀ φ₁ hφ₀ hφ₁ => ?_⟩
  let χ : Fin K → TV m → TV 0 := fun k =>
    ψf k.1 k.2 ∘ projSimp (mkf k.1 k.2) m
      (le_trans (Finset.le_sup (f := fun j : Fin K => mkf j.1 j.2) (mem_univ k)) hm)
  have hχ : ∀ (k : Fin K) (x : PeanoX) (u : TV m), 0 < (x.1 m).val u →
      0 < (H (x, ptI k.1 k.2.le)).val (χ k u) ∧
        0 < (H (x, ptI (k.1 + 1) k.2)).val (χ k u) := fun k x u hxu => by
    have hpos := projGeom_pos_simp (mkf k.1 k.2) m
      (le_trans (Finset.le_sup (f := fun j : Fin K => mkf j.1 j.2) (mem_univ k)) hm)
      (x.1 m) hxu
    rw [peanoX_projGeom] at hpos; exact hψf k.1 k.2 x _ hpos
  have h0_step : ContiguousOn (isSimplex (TM m)) (isSimplex (TM 0)) φ₀ (χ ⟨0, by omega⟩) :=
    contiguous_of_star (F := fun x => x.1 0) hφ₀ fun x u hxu => by
      have hp := (hχ ⟨0, by omega⟩ x u hxu).1
      have hpt0 : ptI 0 (Nat.zero_le K) = ⟨0, by norm_num⟩ := Subtype.ext (by simp [ptI])
      rwa [hpt0, hH0] at hp
  have hchain : ∀ (j : ℕ) (hj : j < K),
      Relation.ReflTransGen (ContiguousOn (isSimplex (TM m)) (isSimplex (TM 0)))
        (χ ⟨0, by omega⟩) (χ ⟨j, hj⟩) := by
    intro j; induction j with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ j' ih =>
      intro hj; refine (ih (by omega)).trans (Relation.ReflTransGen.single ?_)
      exact contiguous_of_star (F := fun x => H (x, ptI (j' + 1) (by omega)))
        (fun x u hxu => (hχ ⟨j', by omega⟩ x u hxu).2) (fun x u hxu => (hχ ⟨j' + 1, hj⟩ x u hxu).1)
  have hlast : ContiguousOn (isSimplex (TM m)) (isSimplex (TM 0))
      (χ ⟨K - 1, by omega⟩) φ₁ :=
    contiguous_of_star (F := F) (fun x u hxu => by
      have hp := (hχ ⟨K - 1, by omega⟩ x u hxu).2
      have hKpos : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpt1 : ptI (K - 1 + 1) (by omega) = ⟨1, by norm_num⟩ := Subtype.ext (by
        change ((K - 1 + 1 : ℕ) : ℝ) / K = 1; rw [show K - 1 + 1 = K by omega, div_self hKpos])
      rwa [hpt1, hH1] at hp) hφ₁
  exact (Relation.ReflTransGen.single h0_step).trans
    ((hchain (K - 1) (by omega)).trans (Relation.ReflTransGen.single hlast))
private lemma eq_id_of_close (g : ContinuousMap PeanoX PeanoX)
    (hclose : ∀ (x : PeanoX) (v : Fin 5), |((g x).1 0).val v - (x.1 0).val v| < 1 / 5) :
    g = ContinuousMap.id PeanoX := by
  rcases sphere3_close_contig ((continuous_peanoX_proj 0).comp g.continuous) hclose
    with ⟨m₀, hm₀_contig⟩
  have hcell_hit : ∀ (n : ℕ) (t₀ : {t // t ∈ (TM n).tets}),
      ∃ y ∈ cellSet n t₀, g y ∈ cellSet n t₀ := by
    intro n t₀; by_contra hmiss
    let Fhat : PeanoX → Geom (HatM n) := fun x => baryMap (HatM n) ((g x).1 (n + 1))
    have hFhat_c : Continuous Fhat :=
      (continuous_baryMap (HatM n)).comp ((continuous_peanoX_proj (n + 1)).comp g.continuous)
    have hFhat_ext : ∀ y ∈ cellSet n t₀, ∀ w : HatV n, 0 < (Fhat y).val w →
        w ∈ extVerts (nextPrimes_ge2 (tower n)) t₀ := by
      intro y hy w hpos ⟨u, hwu⟩
      have hgy : g y ∈ cellSet n t₀ := by
        have hmem_s : Fhat y ∈ subGeom (HatM n) (Set.range (surgEmb _ t₀)) := by
          rcases (Fhat y).carrier with ⟨tet, htet, hsub⟩
          rcases mem_image.mp htet with ⟨x, _, rfl⟩
          have hwm : w ∈ Finset.univ.image (surgEmb _ x.1 ∘ x.2.1) := by
            rw [← sortTuple_image (surgRaw_inj _ x)]
            exact hsub (mem_filter.mpr ⟨mem_univ w, ne_of_gt hpos⟩)
          have hxt : x.1 = t₀ := by
            by_contra hne
            rcases mem_image.mp hwm with ⟨r, _, hr⟩
            exact emb_mem_extVerts_of_ne (nextPrimes_ge2 (tower n)) hne (x.2.1 r) ⟨u, hr.trans hwu⟩
          intro w' hw'
          have hm' : w' ∈ Finset.univ.image (surgEmb _ x.1 ∘ x.2.1) := by
            rw [← sortTuple_image (surgRaw_inj _ x)]
            exact hsub (mem_filter.mpr ⟨mem_univ w', hw'⟩)
          rcases mem_image.mp hm' with ⟨r, _, rfl⟩
          rcases x with ⟨tx, qx⟩; dsimp only at hxt r ⊢; subst hxt; exact ⟨_, rfl⟩
        rw [← surgPinch_preimage_tet (nextPrimes_ge2 (tower n)) t₀, Set.mem_preimage] at hmem_s
        have hbd : surgPinch (nextPrimes_ge2 (tower n)) (Fhat y) = (g y).1 n := (g y).2 n
        rw [hbd] at hmem_s; exact hmem_s
      exact hmiss ⟨y, hy, hgy⟩
    rcases star_approx (fun w => (continuous_geom_val (HatM n) w).comp hFhat_c)
      (fun x => geom_exists_pos (Fhat x)) (max m₀ (n + 1)) with ⟨m, hm_max, φ, hφ⟩
    have hm0 : m₀ ≤ m := le_trans (le_max_left _ _) hm_max
    have hmn : n + 1 ≤ m := le_trans (le_max_right _ _) hm_max
    have hφ_simp : IsSimplicial (TM m) (HatM n) φ := isSimplicial_of_star hφ
    set P := cellPair n t₀ m hmn
    have hφ_cell : ∀ u ∈ P.cell, isSimplex (TM m) {u} →
        φ u ∈ extVerts (nextPrimes_ge2 (tower n)) t₀ := fun u huC huS => by
      rcases peanoX_lift m (geomVert u huS) with ⟨y, hym⟩
      have hy_cell : y ∈ cellSet n t₀ := by
        have hsub0 : projGeom n m (by omega) (geomVert u huS) ∈
            subGeom (TM n) (Finset.univ.image t₀.1) := by
          refine cellPair_subGeom n t₀ m hmn fun v hv => ?_
          dsimp [geomVert] at hv; split_ifs at hv with h
          exacts [h ▸ huC, absurd rfl hv]
        rw [← hym, peanoX_projGeom] at hsub0; exact hsub0
      have hyu : 0 < (y.1 m).val u := by rw [hym]; simp [geomVert]
      exact hFhat_ext y hy_cell (φ u) (hφ y u hyu)
    set p := nextPrimes (tower n) t₀.1
    have hp_pr : p.Prime := (tower_prime_bounds n t₀.1).2.2.2
    set α := alphaExt (nextPrimes_ge2 (tower n)) t₀
    set β := betaExt (nextPrimes_ge2 (tower n)) t₀
    set π := hatProjSimp n m hmn
    rcases tower_h1_gen n m hmn t₀ (pullback_isCocycle hφ_simp (alphaExt_isCocycle _ t₀))
      with ⟨c, f, hf⟩
    have hc0 : c = 0 := by
      by_contra hcne
      refine cellPair_not_cobound n t₀ m hmn
        ⟨fun u => -((Nat.gcdA c.val p : ℤ) : ZMod p) * f u, fun w hw => ?_⟩
      have hαφ : pullback φ α w = 0 := alphaExt_on_extVerts _ t₀ fun i =>
        hφ_cell (w i) (hw.2 _ (mem_image_of_mem w (mem_univ i)))
          (isSimplex_mono hw.1 (Finset.singleton_subset_iff.mpr
            (mem_image_of_mem w (mem_univ i))))
      have hfw : pullback φ α w - c * pullback π α w = f (w 1) - f (w 0) := hf w hw.1
      rw [hαφ, zero_sub] at hfw
      have hcc : ((Nat.gcdA c.val p : ℤ) : ZMod p) * c = 1 := by
        have hval : ((c.val : ℕ) : ZMod p) = c := @ZMod.natCast_zmod_val p ⟨hp_pr.ne_zero⟩ c
        have hcop : Nat.Coprime c.val p := (hp_pr.coprime_iff_not_dvd.mpr fun hd => hcne (by
          rcases hd with ⟨k, hk⟩
          rw [← hval, hk, Nat.cast_mul, ZMod.natCast_self, zero_mul])).symm
        have hb := congrArg (Int.cast : ℤ → ZMod p) (Nat.gcd_eq_gcd_ab c.val p)
        rw [hcop.gcd_eq_one] at hb; push_cast at hb
        rw [ZMod.natCast_self, zero_mul, add_zero, hval, mul_comm] at hb; exact hb.symm
      linear_combination -(pullback π α w) * hcc - ((Nat.gcdA c.val p : ℤ) : ZMod p) * hfw
    have hφα_cob : IsCobound1On (isSimplex (TM m)) (pullback φ α) :=
      ⟨f, fun w hw => by simpa [hc0] using hf w hw⟩
    rcases cup12_isCobound3_of_left hφα_cob
      (pullback_isCocycle hφ_simp (betaExt_isCocycle _ t₀)) with ⟨z2, hz2⟩
    have hev_zero : eval3 (TM m) (pullback φ (cup12 α β)) = 0 := by
      have heq : eval3 (TM m) (pullback φ (cup12 α β)) = eval3 (TM m) (cobound z2) :=
        Finset.sum_congr rfl fun s hs => by
          rw [pullback_cup12, hz2 s ⟨s, hs, Finset.Subset.rfl⟩]
      rw [heq, eval3_cobound]
    let ψn : HatV n → TV 0 := projSimp 0 n (Nat.zero_le n) ∘ surgSimp (nextPrimes_ge2 (tower n))
    have hψn_simp : IsSimplicial (HatM n) (TM 0) ψn := fun s hs => by
      have him : s.image ψn = (s.image (surgSimp _)).image (projSimp 0 n (Nat.zero_le n)) := by
        ext a; simp [ψn]
      rw [him]; exact projGeom_isSimplicial 0 n _ _ (surgSimp_isSimplicial _ s hs)
    let ω : Cochain (TV 0) 3 (ZMod p) := omega0 (ZMod p)
    let εhat : ZMod p := (-1 : ZMod p) ^ (n + 1) * boolSgn (ZMod p) ((TM n).sgn t₀.1)
    have hω_hat : eval3 (HatM n) (pullback ψn ω) = (-1 : ZMod p) ^ (n + 1) := by
      change eval3 (HatM n) (pullback (surgSimp _)
        (pullback (projSimp 0 n (Nat.zero_le n)) ω)) = _
      rw [eval3_surgSimp _ (pullback_isCocycle (projGeom_isSimplicial 0 n _) (omega0_isCocycle _)),
        eval3_projSimp_omega0 n, pow_succ]; ring
    have hcob_hat : IsCobound3 (HatM n) (cup12 α β - εhat • pullback ψn ω) := by
      refine isCobound3_sub_of_eval3_eq
        (cup12_isCocycle (alphaExt_isCocycle _ t₀) (betaExt_isCocycle _ t₀)) (fun w hw => by
          rw [cobound_smul, Pi.smul_apply,
            pullback_isCocycle hψn_simp (omega0_isCocycle _) w hw, smul_zero]) ?_
      have hsmul : eval3 (HatM n) (εhat • pullback ψn ω) = εhat * eval3 (HatM n) (pullback ψn ω) :=
        by
        change ∑ s ∈ (HatM n).tets, boolSgn _ _ * (εhat * pullback ψn ω s) = _
        dsimp only [eval3]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
      rw [eval3_alphaExt_cup_betaExt, hsmul, hω_hat]; dsimp only [εhat]
      have hm1 : ((-1 : ZMod p) ^ (n + 1)) * ((-1 : ZMod p) ^ (n + 1)) = 1 := by
        rw [← pow_add, show n + 1 + (n + 1) = 2 * (n + 1) by omega, pow_mul, neg_one_sq, one_pow]
      linear_combination -(boolSgn (ZMod p) ((TM n).sgn t₀.1)) * hm1
    have hev_rel : eval3 (TM m) (pullback φ (cup12 α β)) =
        εhat * eval3 (TM m) (pullback (ψn ∘ φ) ω) := by
      have hpb : IsCobound3 (TM m)
          (pullback φ (cup12 α β) - pullback φ (εhat • pullback ψn ω)) :=
        pullback_isCobound3 hφ_simp hcob_hat
      rw [eval3_eq_of_isCobound3 hpb]
      change ∑ s ∈ (TM m).tets, boolSgn _ _ * (εhat * pullback (ψn ∘ φ) ω s) = _
      dsimp only [eval3]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    have hchain := hm₀_contig m hm0 (projSimp 0 m (Nat.zero_le m)) (ψn ∘ φ)
      (fun x u hxu => by
        have hp := projGeom_pos_simp 0 m (Nat.zero_le m) (x.1 m) hxu; rwa [peanoX_projGeom] at hp)
      (fun x u hxu => by
        have h1 := hφ x u hxu
        have h2 := surgPinch_pos_simp (nextPrimes_ge2 (tower n)) (Fhat x) h1
        have hgn : surgPinch (nextPrimes_ge2 (tower n)) (Fhat x) = (g x).1 n := (g x).2 n
        rw [hgn] at h2
        have h3 := projGeom_pos_simp 0 n (Nat.zero_le n) ((g x).1 n) h2
        rwa [peanoX_projGeom] at h3)
    have hev_deg : eval3 (TM m) (pullback (ψn ∘ φ) ω) = (-1 : ZMod p) ^ m := by
      rw [← eval3_contigChain hchain (omega0_isCocycle _), eval3_projSimp_omega0 m]
    rw [hev_rel, hev_deg] at hev_zero
    have hunit : (εhat * (-1 : ZMod p) ^ m) * (εhat * (-1 : ZMod p) ^ m) = 1 := by
      dsimp only [εhat]
      have hb := boolSgn_mul_self (ZMod p) ((TM n).sgn t₀.1)
      have h1 : ((-1 : ZMod p) ^ (n + 1)) * ((-1 : ZMod p) ^ (n + 1)) = 1 := by
        rw [← pow_add, show n + 1 + (n + 1) = 2 * (n + 1) by omega, pow_mul, neg_one_sq, one_pow]
      have h2 : ((-1 : ZMod p) ^ m) * ((-1 : ZMod p) ^ m) = 1 := by
        rw [← pow_add, show m + m = 2 * m by omega, pow_mul, neg_one_sq, one_pow]
      calc ((-1 : ZMod p) ^ (n + 1) * boolSgn (ZMod p) ((TM n).sgn t₀.1) * (-1) ^ m) *
            ((-1) ^ (n + 1) * boolSgn (ZMod p) ((TM n).sgn t₀.1) * (-1) ^ m)
          = (((-1) ^ (n + 1) * (-1) ^ (n + 1)) *
              (boolSgn (ZMod p) ((TM n).sgn t₀.1) * boolSgn (ZMod p) ((TM n).sgn t₀.1))) *
              ((-1) ^ m * (-1) ^ m) := by ring
        _ = 1 := by rw [h1, hb, h2]; ring
    rw [hev_zero, zero_mul] at hunit
    have hv := congrArg ZMod.val hunit
    rw [ZMod.val_zero, @ZMod.val_one p ⟨hp_pr.one_lt⟩] at hv; exact Nat.zero_ne_one hv
  ext x : 1; apply Subtype.ext; funext k; apply geom_ext; intro v; by_contra hne
  let ε : ℝ := |((g x).1 k).val v - (x.1 k).val v|
  have hε : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hgopen : IsOpen { y : PeanoX | |((g y).1 k).val v - ((g x).1 k).val v| < ε / 3 } :=
    isOpen_lt ((((continuous_geom_val (TM k) v).comp (continuous_peanoX_proj k)).comp
      g.continuous).sub continuous_const).abs continuous_const
  rcases isOpen_induced_iff.mp hgopen with ⟨U', hU', hUeq⟩
  have hxU : x.1 ∈ U' := by
    have hx0 : |((g x).1 k).val v - ((g x).1 k).val v| < ε / 3 := by
      rw [sub_self, abs_zero]; linarith
    exact (Set.ext_iff.mp hUeq x).mpr hx0
  rw [isOpen_pi_iff] at hU'; rcases hU' x.1 hxU with ⟨I, u, hu, hxu⟩
  have heps : ∀ i ∈ I, ∃ δ : ℝ, 0 < δ ∧
      ∀ z : Geom (TM i), (∀ w : TV i, |z.val w - (x.1 i).val w| < δ) → z ∈ u i := by
    intro i hi; rcases isOpen_induced_iff.mp (hu i hi).1 with ⟨ui', hui', huieq⟩
    rw [isOpen_pi_iff] at hui'
    have hxiu : (x.1 i).val ∈ ui' := by
      have : x.1 i ∈ Geom.val ⁻¹' ui' := huieq.symm ▸ (hu i hi).2; exact this
    rcases hui' (x.1 i).val hxiu with ⟨J, q, hq, hxq⟩
    by_cases hJ : J.Nonempty
    · have hqδ : ∀ w ∈ J, ∃ η : ℝ, 0 < η ∧
          ∀ r : ℝ, |r - (x.1 i).val w| < η → r ∈ q w := fun w hw => by
        rcases Metric.isOpen_iff.mp (hq w hw).1 _ (hq w hw).2 with ⟨η, hη, hs⟩
        exact ⟨η, hη, fun r hr => hs hr⟩
      choose ηf hηf hsf using hqδ
      let δ := J.attach.inf' (Finset.attach_nonempty_iff.mpr hJ) fun w => ηf w.1 w.2
      exact ⟨δ, (Finset.lt_inf'_iff _).mpr fun w _ => hηf w.1 w.2, fun z hz =>
        huieq ▸ (show z.val ∈ ui' from hxq fun w hw => hsf w hw _ (lt_of_lt_of_le (hz w)
          (Finset.inf'_le _ (Finset.mem_attach J ⟨w, hw⟩))))⟩
    · exact ⟨1, one_pos, fun z _ =>
        huieq ▸ (show z.val ∈ ui' from hxq fun w hw => absurd ⟨w, hw⟩ hJ)⟩
  choose δf hδf hsf using heps
  let η : ℝ := if hI : I.Nonempty then
      min (ε / 3) (I.attach.inf' (Finset.attach_nonempty_iff.mpr hI) fun i => δf i.1 i.2)
    else ε / 3
  have hη : 0 < η := by
    dsimp only [η]; split_ifs with hI
    · exact lt_min (by linarith) ((Finset.lt_inf'_iff _).mpr fun i _ => hδf i.1 i.2)
    · linarith
  rcases ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num : (3 / 4 : ℝ) < 1)).eventually (gt_mem_nhds hη)).exists with ⟨d, hd⟩
  let m : ℕ := max k (I.sup id) + d
  have hkm : k ≤ m := le_trans (le_max_left _ _) (Nat.le_add_right _ _)
  rcases (x.1 m).carrier with ⟨tv, htv, hsub⟩
  let t₀ : {t // t ∈ (TM m).tets} := ⟨tv, htv⟩
  have hxt : x ∈ cellSet m t₀ := fun w hw => hsub (mem_filter.mpr ⟨mem_univ w, hw⟩)
  rcases hcell_hit m t₀ with ⟨y, hyt, hgyt⟩
  have hpow_le : ∀ i, i ≤ max k (I.sup id) → (3 / 4 : ℝ) ^ (m - i) < η := fun i hi =>
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : d ≤ m - i)) hd
  have hyU : y ∈ Subtype.val ⁻¹' U' := hxu fun i hi => hsf i hi (y.1 i) fun w => by
    have him : i ≤ m := le_trans (le_trans (Finset.le_sup (f := id) hi) (le_max_right _ _))
      (Nat.le_add_right _ _)
    rw [← peanoX_projGeom y i m him, ← peanoX_projGeom x i m him]
    have h1 := projGeom_mesh i m him ⟨tv, htv, hyt, hxt⟩ w
    have h2 := hpow_le i (le_trans (Finset.le_sup (f := id) hi) (le_max_right _ _))
    have hI : I.Nonempty := ⟨i, hi⟩
    have h3 : η ≤ δf i hi := by
      simp only [η, dif_pos hI]
      exact le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_attach I ⟨i, hi⟩))
    linarith
  have d1 : |((g x).1 k).val v - ((g y).1 k).val v| < ε / 3 := by
    rw [abs_sub_comm]; exact (Set.ext_iff.mp hUeq y).mp hyU
  have hηε : η ≤ ε / 3 := by dsimp only [η]; split_ifs; exacts [min_le_left _ _, le_rfl]
  have d2 : |((g y).1 k).val v - (y.1 k).val v| < ε / 3 := by
    rw [← peanoX_projGeom (g y) k m hkm, ← peanoX_projGeom y k m hkm]
    exact lt_of_le_of_lt (projGeom_mesh k m hkm ⟨tv, htv, hgyt, hyt⟩ v)
      (lt_of_lt_of_le (hpow_le k (le_max_left _ _)) hηε)
  have d3 : |(y.1 k).val v - (x.1 k).val v| < ε / 3 := by
    rw [← peanoX_projGeom y k m hkm, ← peanoX_projGeom x k m hkm]
    exact lt_of_le_of_lt (projGeom_mesh k m hkm ⟨tv, htv, hyt, hxt⟩ v)
      (lt_of_lt_of_le (hpow_le k (le_max_left _ _)) hηε)
  have t1 := abs_sub_le (((g x).1 k).val v) (((g y).1 k).val v) ((y.1 k).val v)
  have t2 := abs_sub_le (((g x).1 k).val v) ((y.1 k).val v) ((x.1 k).val v)
  have hεdef : ε = |((g x).1 k).val v - (x.1 k).val v| := rfl
  linarith
private lemma isolated_id_peanoX :
    IsOpen ({ContinuousMap.id PeanoX} : Set (ContinuousMap PeanoX PeanoX)) := by
  let openB : PeanoX → Set PeanoX := fun a =>
    { x | ∀ v : Fin 5, |(x.1 0).val v - (a.1 0).val v| < 1 / 20 }
  let closedB : PeanoX → Set PeanoX := fun a =>
    { x | ∀ v : Fin 5, |(x.1 0).val v - (a.1 0).val v| ≤ 1 / 20 }
  let wideB : PeanoX → Set PeanoX := fun a =>
    { x | ∀ v : Fin 5, |(x.1 0).val v - (a.1 0).val v| < 1 / 10 }
  have hopen : ∀ a, IsOpen (openB a) := fun a => by
    have he : openB a = ⋂ v : Fin 5,
        { x : PeanoX | |(x.1 0).val v - (a.1 0).val v| < 1 / 20 } := by ext; simp [openB]
    rw [he]; exact isOpen_iInter_of_finite fun v => isOpen_lt
      ((((continuous_geom_val (TM 0) v).comp (continuous_peanoX_proj 0)).sub continuous_const).abs)
      continuous_const
  have hwide : ∀ a, IsOpen (wideB a) := fun a => by
    have he : wideB a = ⋂ v : Fin 5,
        { x : PeanoX | |(x.1 0).val v - (a.1 0).val v| < 1 / 10 } := by ext; simp [wideB]
    rw [he]; exact isOpen_iInter_of_finite fun v => isOpen_lt
      ((((continuous_geom_val (TM 0) v).comp (continuous_peanoX_proj 0)).sub continuous_const).abs)
      continuous_const
  have hcomp : ∀ a, IsCompact (closedB a) := fun a => by
    have he : closedB a = ⋂ v : Fin 5,
        { x : PeanoX | |(x.1 0).val v - (a.1 0).val v| ≤ 1 / 20 } := by ext; simp [closedB]
    refine IsClosed.isCompact ?_
    rw [he]; exact isClosed_iInter fun v => isClosed_le
      ((((continuous_geom_val (TM 0) v).comp (continuous_peanoX_proj 0)).sub continuous_const).abs)
      continuous_const
  rcases isCompact_univ.elim_finite_subcover openB hopen
    (fun x _ => Set.mem_iUnion.mpr ⟨x, fun v => by simp⟩) with ⟨A, hA⟩
  let Ω : Set (ContinuousMap PeanoX PeanoX) :=
    ⋂ a ∈ A, { g : ContinuousMap PeanoX PeanoX | Set.MapsTo g (closedB a) (wideB a) }
  have hΩ_open : IsOpen Ω := A.finite_toSet.isOpen_biInter fun a _ =>
    isOpen_iff_mem_nhds.mpr fun g hg =>
      ContinuousMap.eventually_mapsTo (hcomp a) (hwide a) hg
  have hΩ_eq : Ω = {ContinuousMap.id PeanoX} := by
    ext g; constructor
    · intro hg; refine Set.mem_singleton_iff.mpr (eq_id_of_close g fun x v => ?_)
      have hcov : ∃ a ∈ A, x ∈ openB a := by simpa using hA (Set.mem_univ x)
      rcases hcov with ⟨a, haA, hxa⟩
      have hxcl : x ∈ closedB a := fun w => (hxa w).le
      have hmap : Set.MapsTo g (closedB a) (wideB a) := by
        have := Set.mem_iInter.mp hg a; exact Set.mem_iInter.mp this haA
      have hgx : |((g x).1 0).val v - (a.1 0).val v| < 1 / 10 := hmap hxcl v
      have hxa' : |(x.1 0).val v - (a.1 0).val v| < 1 / 20 := hxa v
      have htri := abs_sub_le (((g x).1 0).val v) ((a.1 0).val v) ((x.1 0).val v)
      rw [abs_sub_comm ((a.1 0).val v)] at htri; linarith
    · rintro rfl
      refine Set.mem_iInter.mpr fun a => Set.mem_iInter.mpr fun _ x hx v => ?_
      have := hx v; change |(x.1 0).val v - (a.1 0).val v| < 1 / 10; linarith
  rwa [← hΩ_eq]

/-! ### Section 7: Exported theorems resolving MathOverflow #477462 and Karasova-Vejnar (2026) -/

end Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477462.main) := by
  intro hall
  exact (hall PeanoX peanoXTop
    ⟨peanoXCompact, peanoXConnected, peanoXLocConnected, peanoXMetrizable⟩ peanoXNontrivial
    PeanoX peanoXTop
    ⟨peanoXCompact, peanoXConnected, peanoXLocConnected, peanoXMetrizable⟩
    peanoXNontrivial).2 isolated_id_peanoX
