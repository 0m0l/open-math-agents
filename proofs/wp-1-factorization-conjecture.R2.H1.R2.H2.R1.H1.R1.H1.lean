import OMAReductions.R_wp_1_factorization_conjecture_R2_H1_R2_H2_R1_H1_R1
import Mathlib
/-! The other hole of `wp-1-factorization-conjecture.R2.H1.R2.H2.R1.H1.R1` is proved in its own file, `wp-1-factorization-conjecture.R2.H1.R2.H2.R1.H1.R1.H2`. -/
/-! Proof of hole `H1` of the reduction `wp-1-factorization-conjecture.R2.H1.R2.H2.R1.H1.R1` (merged on main); it is the
`H1` case of the odd-order 1-factorization tree (the sibling holes `H2`, `H3` are proved
in their own files). -/
section
namespace OverfullExplicit.Leaves.Circuits
namespace Circuits
section Iface
variable {E : Type} [Fintype E] (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ)
def Cross (S : Set (Fin 4)) (e : E) : Prop := (lab e 0 ∈ S ↔ lab e 1 ∉ S)
def Eulerian : Prop := ∀ x, Even {i : E × Fin 2 | lab i.1 i.2 = x}.ncard
def Admissible : Prop := ∀ (S : Set (Fin 4)) (x : Fin 4) (F : ℕ),
  2 * {i : E × Fin 2 | lab i.1 i.2 = x ∧ prt i.1 i.2 = F ∧ Cross lab S i.1}.ncard
    ≤ {e | Cross lab S e}.ncard
def IsClass (D : Set E) : Prop :=
  (∀ x, {i : E × Fin 2 | i.1 ∈ D ∧ lab i.1 i.2 = x}.ncard ∈ ({0, 2} : Set ℕ)) ∧
    ∀ i i' : E × Fin 2, i ≠ i' → i.1 ∈ D → i'.1 ∈ D → lab i.1 i.2 = lab i'.1 i'.2 →
      prt i.1 i.2 ≠ prt i'.1 i'.2
def HasDecomp : Prop := ∃ col : E → ℕ, ∀ j, IsClass lab prt {e | col e = j}
end Iface
section Sys
open Classical
variable {E : Type}
def ends (lab : E → Fin 2 → Fin 4) (e : E) : Finset (Fin 4) := {lab e 0, lab e 1}
def pa (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (e : E) (x : Fin 4) : ℕ :=
  if lab e 0 = x then prt e 0 else prt e 1
noncomputable def ec (D : Finset E) (p : E → Prop) : ℕ := (D.filter p).card
noncomputable def dg (lab : E → Fin 2 → Fin 4) (D : Finset E) (x : Fin 4) : ℕ :=
  ec D (fun e => x ∈ ends lab e)
noncomputable def cutN (lab : E → Fin 2 → Fin 4) (D : Finset E) (S : Set (Fin 4)) : ℕ :=
  ec D (fun e => Cross lab S e)
noncomputable def pin (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E) (x : Fin 4)
    (F : ℕ) (S : Set (Fin 4)) : ℕ :=
  ec D (fun e => x ∈ ends lab e ∧ pa lab prt e x = F ∧ Cross lab S e)
def Loopless (lab : E → Fin 2 → Fin 4) (D : Finset E) : Prop := ∀ e ∈ D, lab e 0 ≠ lab e 1
def Adm (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E) : Prop :=
  ∀ (S : Set (Fin 4)) (x : Fin 4) (F : ℕ), 2 * pin lab prt D x F S ≤ cutN lab D S
def Eul (lab : E → Fin 2 → Fin 4) (D : Finset E) : Prop := ∀ x, Even (dg lab D x)
def ClassOK (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (K : Finset E) : Prop :=
  (∀ x, dg lab K x = 0 ∨ dg lab K x = 2) ∧
    ∀ e ∈ K, ∀ e' ∈ K, e ≠ e' → ∀ x, x ∈ ends lab e → x ∈ ends lab e' →
      pa lab prt e x ≠ pa lab prt e' x
def Decomp (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E) : Prop :=
  ∃ col : E → ℕ, ∀ j, ClassOK lab prt (D.filter (fun e => col e = j))
noncomputable def act (lab : E → Fin 2 → Fin 4) (D : Finset E) : Finset (Fin 4) :=
  Finset.univ.filter (fun x => 0 < dg lab D x)
noncomputable def nA (lab : E → Fin 2 → Fin 4) (D : Finset E) : ℕ := (act lab D).card
def Coarsened (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E) : Prop :=
  ∀ x F, 2 * ec D (fun e => x ∈ ends lab e ∧ pa lab prt e x = F) = dg lab D x →
    ∀ e ∈ D, ∀ e' ∈ D, x ∈ ends lab e → x ∈ ends lab e' → pa lab prt e x ≠ F → pa lab prt e' x ≠ F →
      pa lab prt e x = pa lab prt e' x
def Tight (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E) (S : Set (Fin 4))
    (w : Fin 4) (F : ℕ) : Prop := 2 * pin lab prt D w F S = cutN lab D S
def H1 (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E) : Prop :=
  ∃ (S : Finset (Fin 4)) (w : Fin 4) (F : ℕ), S ⊆ act lab D ∧ S.Nonempty ∧ w ∈ act lab D ∧ w ∉ S ∧
    2 ≤ (act lab D \ S).card ∧ Tight lab prt D (↑S) w F
def NT (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E) : Prop :=
  ∀ (S : Set (Fin 4)) (x : Fin 4) (F : ℕ), Tight lab prt D S x F →
    cutN lab D S = 0 ∨ ∀ e ∈ D, (Cross lab S e ↔ Cross lab {x} e)
def SF (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E) : Prop :=
  ∀ (v w : Fin 4) (F : ℕ), w ≠ v → 0 < dg lab D v → 2 * pin lab prt D w F {v} < dg lab D v
end Sys
section Basic
open Classical
variable {E : Type}
lemma ec_union_disjoint (A B : Finset E) (p : E → Prop) (h : Disjoint A B) :
    ec (A ∪ B) p = ec A p + ec B p := by
  unfold ec
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter h
lemma ec_split (K D : Finset E) (hKD : K ⊆ D) (p : E → Prop) : ec D p = ec K p + ec (D \ K) p := by
  conv_lhs => rw [← Finset.union_sdiff_of_subset hKD]
  exact ec_union_disjoint _ _ _ Finset.disjoint_sdiff
lemma ec_mono (A B : Finset E) (h : A ⊆ B) (p : E → Prop) : ec A p ≤ ec B p := by
  unfold ec; exact Finset.card_le_card (Finset.filter_subset_filter _ h)
lemma ec_mono_pred (A : Finset E) (p q : E → Prop) (h : ∀ e ∈ A, p e → q e) : ec A p ≤ ec A q := by
  unfold ec
  apply Finset.card_le_card
  intro e he
  simp only [Finset.mem_filter] at he ⊢
  exact ⟨he.1, h e he.1 he.2⟩
lemma ec_congr (A : Finset E) (p q : E → Prop) (h : ∀ e ∈ A, p e ↔ q e) : ec A p = ec A q := by
  unfold ec
  congr 1
  exact Finset.filter_congr h
lemma ec_le_card (D : Finset E) (p : E → Prop) : ec D p ≤ D.card := Finset.card_filter_le _ _
lemma ec_filter (D : Finset E) (q p : E → Prop) :
    ec (D.filter q) p = ec D (fun e => q e ∧ p e) := by
  unfold ec
  rw [Finset.filter_filter]
  congr 1
  ext e; simp
lemma ec_split_pred (D : Finset E) (p q : E → Prop) :
    ec D p = ec D (fun e => p e ∧ q e) + ec D (fun e => p e ∧ ¬ q e) := by
  have h := Finset.card_filter_add_card_filter_not (s := D.filter p) q
  have h1 := ec_filter D p q
  have h2 := ec_filter D p (fun e => ¬ q e)
  unfold ec at h1 h2 ⊢
  rw [← h1, ← h2]
  convert h.symm
lemma pa_eq (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (e : E) (hl : lab e 0 ≠ lab e 1)
    (i : Fin 2) (x : Fin 4) (h : lab e i = x) : pa lab prt e x = prt e i := by
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue] at h
    simp [pa, h]
  · simp only [Fin.mk_one, Fin.isValue] at h
    have : lab e 0 ≠ x := by rw [← h]; exact hl
    simp [pa, this]
lemma mem_ends (lab : E → Fin 2 → Fin 4) (e : E) (i : Fin 2) : lab e i ∈ ends lab e := by
  fin_cases i <;> simp [ends]
theorem decomp_empty (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) : Decomp lab prt (∅ : Finset E) := by
  refine ⟨fun _ => 0, fun j => ?_⟩
  simp only [Finset.filter_empty]
  refine ⟨fun x => Or.inl (by simp [dg, ec]), ?_⟩
  intro e he; simp at he
theorem decomp_insert (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D K : Finset E) (hKD : K ⊆ D)
    (hK : ClassOK lab prt K) (h : Decomp lab prt (D \ K)) : Decomp lab prt D := by
  obtain ⟨col, hcol⟩ := h
  refine ⟨fun e => if e ∈ K then 0 else col e + 1, fun j => ?_⟩
  cases j with
  | zero =>
    convert hK using 1
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_, h⟩
      by_contra hk
      simp [hk] at h
    · intro hk; simp [hk, hKD hk]
  | succ j =>
    convert hcol j using 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hD, h⟩
      have hk : e ∉ K := by intro hk; simp [hk] at h
      simp only [hk, if_false] at h
      exact ⟨⟨hD, hk⟩, by omega⟩
    · rintro ⟨⟨hD, hk⟩, h⟩
      refine ⟨hD, ?_⟩
      simp [hk, h]
lemma dg_split (lab : E → Fin 2 → Fin 4) (K D : Finset E) (hKD : K ⊆ D) (x : Fin 4) :
    dg lab D x = dg lab K x + dg lab (D \ K) x := ec_split K D hKD _
theorem eul_sdiff (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D K : Finset E) (hKD : K ⊆ D)
    (hK : ClassOK lab prt K) (he : Eul lab D) : Eul lab (D \ K) := by
  intro x
  have h1 := he x
  rw [dg_split lab K D hKD x] at h1
  have h2 : Even (dg lab K x) := by rcases hK.1 x with h | h <;> rw [h] <;> decide
  exact (Nat.even_add.mp h1).mp h2
theorem act_mono (lab : E → Fin 2 → Fin 4) (D D' : Finset E) (h : D' ⊆ D) :
    nA lab D' ≤ nA lab D := by
  unfold nA act
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact lt_of_lt_of_le hx (ec_mono _ _ h _)
lemma mem_act (lab : E → Fin 2 → Fin 4) (D : Finset E) (e : E) (he : e ∈ D) (x : Fin 4)
    (hx : x ∈ ends lab e) : x ∈ act lab D := by
  unfold act
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold dg ec
  apply Finset.card_pos.mpr
  exact ⟨e, by simp [he, hx]⟩
theorem two_le_nA (lab : E → Fin 2 → Fin 4) (D : Finset E) (hl : Loopless lab D) (hne : D.Nonempty) :
    2 ≤ nA lab D := by
  obtain ⟨e, he⟩ := hne
  have h : ({lab e 0, lab e 1} : Finset (Fin 4)) ⊆ act lab D := by
    intro x hx
    exact mem_act lab D e he x hx
  have := Finset.card_le_card h
  rw [Finset.card_pair (hl e he)] at this
  exact this
end Basic
section CrossCompl
open Classical
variable {E : Type}
lemma cross_compl (lab : E → Fin 2 → Fin 4) (S : Set (Fin 4)) (e : E) :
    Cross lab Sᶜ e ↔ Cross lab S e := by
  unfold Cross; simp only [Set.mem_compl_iff, not_not]; tauto
lemma pin_compl (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E) (x : Fin 4) (F : ℕ)
    (S : Set (Fin 4)) : pin lab prt D x F Sᶜ = pin lab prt D x F S := by
  unfold pin
  exact ec_congr _ _ _ (fun e _ => by rw [cross_compl])
lemma cutN_compl (lab : E → Fin 2 → Fin 4) (D : Finset E) (S : Set (Fin 4)) :
    cutN lab D Sᶜ = cutN lab D S := by
  unfold cutN
  exact ec_congr _ _ _ (fun e _ => by rw [cross_compl])
end CrossCompl
section CrossSingle
open Classical
variable {E : Type}
lemma cross_single (lab : E → Fin 2 → Fin 4) (e : E) (hl : lab e 0 ≠ lab e 1) (v : Fin 4) :
    Cross lab {v} e ↔ v ∈ ends lab e := by
  unfold Cross ends
  simp only [Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    by_cases h0 : lab e 0 = v
    · exact Or.inl h0.symm
    · right; by_contra h1; exact (h.mpr (fun h' => h1 h'.symm)) |> fun h2 => h0 h2
  · rintro (h | h)
    · constructor
      · intro h0; exact fun h1 => hl (h0.trans h1.symm) |> fun h => h
      · intro _; exact h.symm
    · constructor
      · intro h0; exfalso; exact hl (h0.trans h)
      · intro h1; exfalso; exact h1 h.symm
lemma cutN_single (lab : E → Fin 2 → Fin 4) (D : Finset E) (hl : Loopless lab D) (v : Fin 4) :
    cutN lab D {v} = dg lab D v := by
  unfold cutN dg
  exact ec_congr _ _ _ (fun e he => cross_single lab e (hl e he) v)
end CrossSingle
section EcAll
open Classical
variable {E : Type}
lemma ec_all (D : Finset E) (p : E → Prop) (h : ∀ e ∈ D, p e) : ec D p = D.card := by
  unfold ec; rw [Finset.filter_true_of_mem h]
lemma ec_none (D : Finset E) (p : E → Prop) (h : ∀ e ∈ D, ¬ p e) : ec D p = 0 := by
  unfold ec; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact h
end EcAll
section ClassLemmas
open Classical
variable {E : Type}
lemma classOK_empty (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) : ClassOK lab prt (∅ : Finset E) := by
  refine ⟨fun x => Or.inl (by simp [dg, ec]), ?_⟩
  intro e he; simp at he
lemma classOK_digon (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (e e' : E) (hne : e ≠ e')
    (hends : ends lab e' = ends lab e) (hp : ∀ x ∈ ends lab e, pa lab prt e x ≠ pa lab prt e' x) :
    ClassOK lab prt {e, e'} := by
  constructor
  · intro x
    by_cases hx : x ∈ ends lab e
    · right
      unfold dg
      rw [ec_all _ _ (fun a ha => by
        rcases Finset.mem_insert.mp ha with h | h
        · rw [h]; exact hx
        · rw [Finset.mem_singleton.mp h, hends]; exact hx), Finset.card_pair hne]
    · left
      unfold dg
      rw [ec_none _ _ (fun a ha => by
        rcases Finset.mem_insert.mp ha with h | h
        · rw [h]; exact hx
        · rw [Finset.mem_singleton.mp h, hends]; exact hx)]
  · intro a ha a' ha' hne' x hx hx'
    rcases Finset.mem_insert.mp ha with h | h <;> rcases Finset.mem_insert.mp ha' with h' | h'
    · exact absurd (h.trans h'.symm) hne'
    · rw [Finset.mem_singleton.mp h']; rw [h] at hx ⊢; exact hp x hx
    · rw [Finset.mem_singleton.mp h]; rw [h'] at hx' ⊢; exact (hp x hx').symm
    · exact absurd ((Finset.mem_singleton.mp h).trans (Finset.mem_singleton.mp h').symm) hne'
end ClassLemmas
section CutEven
open Classical
variable {E : Type}
lemma cutN_even (lab : E → Fin 2 → Fin 4) (D : Finset E) (hl : Loopless lab D) (he : Eul lab D)
    (S : Set (Fin 4)) : Even (cutN lab D S) := by
  set S' : Finset (Fin 4) := Finset.univ.filter (fun v => v ∈ S) with hS'
  have h1 : ∑ v ∈ S', dg lab D v = ∑ e ∈ D, (S'.filter (fun v => v ∈ ends lab e)).card := by
    unfold dg ec
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _; apply Finset.sum_congr rfl; intro v _; simp
  have h2 : ∀ e ∈ D, (S'.filter (fun v => v ∈ ends lab e)).card =
      (if Cross lab S e then 1 else 0) + 2 * (if (lab e 0 ∈ S ∧ lab e 1 ∈ S) then 1 else 0) := by
    intro e he'
    have hne := hl e he'
    have : S'.filter (fun v => v ∈ ends lab e) = (ends lab e).filter (fun v => v ∈ S) := by
      ext v; simp [hS']; tauto
    rw [this, Finset.card_filter, ends, Finset.sum_pair hne]
    by_cases ha : lab e 0 ∈ S <;> by_cases hb : lab e 1 ∈ S <;> simp [Cross, ha, hb]
  have h3 : ∑ v ∈ S', dg lab D v = cutN lab D S +
      2 * ∑ e ∈ D, (if (lab e 0 ∈ S ∧ lab e 1 ∈ S) then 1 else 0) := by
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold cutN ec
    rw [Finset.card_filter]
  have h4 : Even (∑ v ∈ S', dg lab D v) := Finset.even_sum _ (fun v _ => he v)
  rw [h3] at h4
  exact (Nat.even_add.mp h4).mpr (even_two_mul _)
end CutEven
section Ind
open Classical
noncomputable def ind (p : Prop) : ℕ := if p then 1 else 0
lemma ind_pos {p : Prop} (h : p) : ind p = 1 := by unfold ind; simp [h]
lemma ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := by unfold ind; simp [h]
end Ind
namespace C6aux
open Classical
variable {I : Type} {A B : Type}
noncomputable def nn (s : Finset I) (p : I → Prop) : ℕ := (s.filter p).card
lemma nn_split (s : Finset I) (p q r : I → Prop) (h1 : ∀ x ∈ s, p x → q x ∨ r x)
    (h2 : ∀ x ∈ s, p x → ¬ (q x ∧ r x)) :
    nn s p = nn s (fun x => p x ∧ q x) + nn s (fun x => p x ∧ r x) := by
  unfold nn
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx, hp⟩
      rcases h1 x hx hp with h | h
      · exact Or.inl ⟨hx, hp, h⟩
      · exact Or.inr ⟨hx, hp, h⟩
    · rintro (⟨hx, hp, _⟩ | ⟨hx, hp, _⟩) <;> exact ⟨hx, hp⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter] at hx hx'
    exact h2 x hx.1 hx.2.1 ⟨hx.2.2, hx'.2.2⟩
lemma nn_mono (s : Finset I) (p q : I → Prop) (h : ∀ x ∈ s, p x → q x) : nn s p ≤ nn s q := by
  unfold nn
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, h x hx.1 hx.2⟩
lemma nn_lt (s : Finset I) (p q : I → Prop) (h : ∀ x ∈ s, p x → q x) (z : I) (hz : z ∈ s)
    (hzq : q z) (hzp : ¬ p z) : nn s p < nn s q := by
  unfold nn
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨z, by simp [hz, hzq], by simp [hzp]⟩
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, h x hx.1 hx.2⟩
lemma nn_true (s : Finset I) : nn s (fun _ => True) = s.card := by simp [nn]
lemma nn_pos {s : Finset I} {p : I → Prop} (h : 0 < nn s p) : ∃ x ∈ s, p x := by
  unfold nn at h
  obtain ⟨x, hx⟩ := Finset.card_pos.mp h
  simp only [Finset.mem_filter] at hx
  exact ⟨x, hx.1, hx.2⟩
lemma nn_eq_of_sub (s : Finset I) (p q : I → Prop) (h : ∀ x ∈ s, p x → q x)
    (hc : nn s q ≤ nn s p) : ∀ x ∈ s, q x → p x := by
  intro x hx hq
  by_contra hp
  have := nn_lt s p q h x hx hq hp
  omega
lemma nn_congr (s : Finset I) (p q : I → Prop) (h : ∀ x ∈ s, p x ↔ q x) : nn s p = nn s q := by
  unfold nn
  congr 1
  apply Finset.filter_congr h
lemma nn_compl (s : Finset I) (p : I → Prop) : nn s p + nn s (fun x => ¬ p x) = s.card := by
  have := nn_split s (fun _ => True) p (fun x => ¬ p x) (fun x _ _ => Classical.em _) (fun x _ _ h => h.2 h.1)
  rw [nn_true] at this
  rw [this, nn_congr s (fun x => True ∧ p x) p (by simp),
    nn_congr s (fun x => True ∧ ¬ p x) (fun x => ¬ p x) (by simp)]
lemma cover (s : Finset I) (P : ℕ) (hs : s.card = 2 * P) (f : I → A) (a a' : A) (haa : a ≠ a')
    (ha : nn s (fun x => f x = a) = P) (ha' : nn s (fun x => f x = a') = P) :
    ∀ x ∈ s, f x = a ∨ f x = a' := by
  intro x hx
  by_contra hcon
  push Not at hcon
  have h1 := nn_compl s (fun x => f x = a)
  have h2 := nn_split s (fun x => ¬ f x = a) (fun x => f x = a') (fun x => ¬ f x = a')
    (fun x _ _ => Classical.em _) (fun x _ _ h => h.2 h.1)
  have h3 : nn s (fun x => ¬ f x = a ∧ f x = a') = P := by
    rw [nn_congr s _ (fun x => f x = a') (fun y _ => ⟨fun h => h.2, fun h => ⟨fun h' => haa (h'.symm.trans h), h⟩⟩)]
    exact ha'
  have h4 : 0 < nn s (fun x => ¬ f x = a ∧ ¬ f x = a') := by
    unfold nn; exact Finset.card_pos.mpr ⟨x, by simp [hx, hcon.1, hcon.2]⟩
  omega
lemma keyA (s : Finset I) (P : ℕ) (hP : 1 ≤ P) (hs : s.card = 2 * P) (f : I → A) (g : I → B)
    (hg : ∀ b, nn s (fun x => g x = b) ≤ P) (a a' : A) (haa : a ≠ a')
    (ha : nn s (fun x => f x = a) = P) (ha' : nn s (fun x => f x = a') = P) :
    ∃ x ∈ s, ∃ y ∈ s, f x = a ∧ f y = a' ∧ g x ≠ g y ∧
      ∀ c, nn s (fun x => g x = c) = P → g x = c ∨ g y = c := by
  have hcov := cover s P hs f a a' haa ha ha'
  have hsplit : ∀ c, nn s (fun x => g x = c) =
      nn s (fun x => f x = a ∧ g x = c) + nn s (fun x => f x = a' ∧ g x = c) := by
    intro c
    have := nn_split s (fun x => g x = c) (fun x => f x = a) (fun x => f x = a')
      (fun x hx _ => hcov x hx) (fun x _ _ h => haa (h.1.symm.trans h.2))
    rw [this]
    congr 1 <;> apply nn_congr <;> intro x _ <;> tauto
  have hA : ∀ c, nn s (fun x => f x = a) =
      nn s (fun x => f x = a ∧ g x = c) + nn s (fun x => f x = a ∧ ¬ g x = c) := fun c =>
    nn_split s (fun x => f x = a) (fun x => g x = c) (fun x => ¬ g x = c)
      (fun _ _ _ => Classical.em _) (fun _ _ _ h => h.2 h.1)
  have hA' : ∀ c, nn s (fun x => f x = a') =
      nn s (fun x => f x = a' ∧ g x = c) + nn s (fun x => f x = a' ∧ ¬ g x = c) := fun c =>
    nn_split s (fun x => f x = a') (fun x => g x = c) (fun x => ¬ g x = c)
      (fun _ _ _ => Classical.em _) (fun _ _ _ h => h.2 h.1)
  by_cases h1 : ∃ c d, c ≠ d ∧ nn s (fun x => g x = c) = P ∧ nn s (fun x => g x = d) = P
  · obtain ⟨c, d, hcd, hc, hd⟩ := h1
    have hcov' := cover s P hs g c d hcd hc hd
    have hsat : ∀ c', nn s (fun x => g x = c') = P → c' = c ∨ c' = d := by
      intro c' hc'
      obtain ⟨z, hz, hzc⟩ := nn_pos (s := s) (p := fun x => g x = c') (by omega)
      rcases hcov' z hz with h | h
      · left; rw [← hzc, h]
      · right; rw [← hzc, h]
    have hAcd : nn s (fun x => f x = a) =
        nn s (fun x => f x = a ∧ g x = c) + nn s (fun x => f x = a ∧ g x = d) :=
      nn_split s (fun x => f x = a) (fun x => g x = c) (fun x => g x = d)
        (fun x hx _ => hcov' x hx) (fun x _ _ h => hcd (h.1.symm.trans h.2))
    have hAcd' : nn s (fun x => f x = a') =
        nn s (fun x => f x = a' ∧ g x = c) + nn s (fun x => f x = a' ∧ g x = d) :=
      nn_split s (fun x => f x = a') (fun x => g x = c) (fun x => g x = d)
        (fun x hx _ => hcov' x hx) (fun x _ _ h => hcd (h.1.symm.trans h.2))
    have hsc := hsplit c
    have hsd := hsplit d
    by_cases hAc : 0 < nn s (fun x => f x = a ∧ g x = c)
    · obtain ⟨x, hx, hxa, hxc⟩ := nn_pos hAc
      obtain ⟨y, hy, hya, hyd⟩ := nn_pos (s := s) (p := fun x => f x = a' ∧ g x = d) (by omega)
      refine ⟨x, hx, y, hy, hxa, hya, ?_, ?_⟩
      · rw [hxc, hyd]; exact hcd
      · intro c' hc'
        rcases hsat c' hc' with h | h
        · left; rw [hxc, h]
        · right; rw [hyd, h]
    · obtain ⟨x, hx, hxa, hxd⟩ := nn_pos (s := s) (p := fun x => f x = a ∧ g x = d) (by omega)
      obtain ⟨y, hy, hya, hyc⟩ := nn_pos (s := s) (p := fun x => f x = a' ∧ g x = c) (by omega)
      refine ⟨x, hx, y, hy, hxa, hya, ?_, ?_⟩
      · rw [hxd, hyc]; exact hcd.symm
      · intro c' hc'
        rcases hsat c' hc' with h | h
        · right; rw [hyc, h]
        · left; rw [hxd, h]
  · push Not at h1
    by_cases h2 : ∃ c, nn s (fun x => g x = c) = P
    · obtain ⟨c, hc⟩ := h2
      have huniq : ∀ c', nn s (fun x => g x = c') = P → c' = c := by
        intro c' hc'
        by_contra hne
        exact h1 c' c hne hc' hc
      have hsc := hsplit c
      by_cases hAc : 0 < nn s (fun x => f x = a ∧ g x = c)
      · obtain ⟨x, hx, hxa, hxc⟩ := nn_pos hAc
        obtain ⟨y, hy, hya, hyc⟩ := nn_pos (s := s) (p := fun x => f x = a' ∧ ¬ g x = c)
          (by have := hA' c; omega)
        refine ⟨x, hx, y, hy, hxa, hya, ?_, ?_⟩
        · intro h; exact hyc (h ▸ hxc)
        · intro c' hc'; left; rw [hxc, huniq c' hc']
      · obtain ⟨y, hy, hya, hyc⟩ := nn_pos (s := s) (p := fun x => f x = a' ∧ g x = c) (by omega)
        obtain ⟨x, hx, hxa, hxc⟩ := nn_pos (s := s) (p := fun x => f x = a ∧ ¬ g x = c)
          (by have := hA c; omega)
        refine ⟨x, hx, y, hy, hxa, hya, ?_, ?_⟩
        · intro h; exact hxc (h ▸ hyc)
        · intro c' hc'; right; rw [hyc, huniq c' hc']
    · push Not at h2
      have hex : ∃ x ∈ s, ∃ y ∈ s, f x = a ∧ f y = a' ∧ g x ≠ g y := by
        obtain ⟨x0, hx0, hx0a⟩ := nn_pos (s := s) (p := fun x => f x = a) (by omega)
        obtain ⟨y0, hy0, hy0a⟩ := nn_pos (s := s) (p := fun x => f x = a') (by omega)
        by_contra hcon
        push Not at hcon
        have hxy : g x0 = g y0 := hcon x0 hx0 y0 hy0 hx0a hy0a
        have hall : ∀ y ∈ s, g y = g x0 := by
          intro y hy
          rcases hcov y hy with h | h
          · rw [hxy]; exact hcon y hy y0 hy0 h hy0a
          · exact (hcon x0 hx0 y hy hx0a h).symm
        have := nn_mono s (fun _ => True) (fun x => g x = g x0) (fun y hy _ => hall y hy)
        rw [nn_true] at this
        have := hg (g x0)
        omega
      obtain ⟨x, hx, y, hy, hxa, hya, hxy⟩ := hex
      refine ⟨x, hx, y, hy, hxa, hya, hxy, ?_⟩
      intro c hc
      exact absurd hc (h2 c)
lemma caseOne (s : Finset I) (P : ℕ) (hP : 1 ≤ P) (hs : s.card = 2 * P) (f : I → A) (g : I → B)
    (hg : ∀ b, nn s (fun x => g x = b) ≤ P) (a : A) (ha : nn s (fun x => f x = a) = P)
    (huniq : ∀ a', nn s (fun x => f x = a') = P → a' = a)
    (hng : ∀ b, nn s (fun x => g x = b) ≠ P) :
    ∃ x ∈ s, ∃ y ∈ s, f x ≠ f y ∧ g x ≠ g y ∧
      (∀ a, nn s (fun x => f x = a) = P → f x = a ∨ f y = a) ∧
      (∀ b, nn s (fun x => g x = b) = P → g x = b ∨ g y = b) := by
  obtain ⟨x, hx, hxa⟩ := nn_pos (s := s) (p := fun x => f x = a) (by omega)
  have hy : ∃ y ∈ s, ¬ f y = a ∧ g y ≠ g x := by
    by_contra h
    push Not at h
    have h1 := nn_lt s (fun y => ¬ f y = a) (fun y => g y = g x) (fun y hy hya => h y hy hya) x hx rfl
      (fun h' => h' hxa)
    have h2 := nn_compl s (fun x => f x = a)
    have := hg (g x)
    omega
  obtain ⟨y, hy, hya, hyg⟩ := hy
  refine ⟨x, hx, y, hy, ?_, fun h => hyg h.symm, ?_, fun b hb => absurd hb (hng b)⟩
  · intro h; exact hya (h ▸ hxa)
  · intro a' ha'; left; rw [hxa, huniq a' ha']
lemma caseZero (s : Finset I) (P : ℕ) (hP : 1 ≤ P) (hs : s.card = 2 * P) (f : I → A) (g : I → B)
    (hf : ∀ a, nn s (fun x => f x = a) ≤ P) (hg : ∀ b, nn s (fun x => g x = b) ≤ P)
    (hnf : ∀ a, nn s (fun x => f x = a) ≠ P) (hng : ∀ b, nn s (fun x => g x = b) ≠ P) :
    ∃ x ∈ s, ∃ y ∈ s, f x ≠ f y ∧ g x ≠ g y ∧
      (∀ a, nn s (fun x => f x = a) = P → f x = a ∨ f y = a) ∧
      (∀ b, nn s (fun x => g x = b) = P → g x = b ∨ g y = b) := by
  have hne : 0 < s.card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hne
  have hy : ∃ y ∈ s, ¬ f y = f x ∧ ¬ g y = g x := by
    by_contra h
    push Not at h
    have h1 := nn_mono s (fun y => ¬ f y = f x) (fun y => g y = g x)
      (fun y hy hya => h y hy hya)
    have h2 := nn_compl s (fun y => f y = f x)
    have := hf (f x)
    have := hnf (f x)
    have := hg (g x)
    have := hng (g x)
    omega
  obtain ⟨y, hy, hyf, hyg⟩ := hy
  refine ⟨x, hx, y, hy, fun h => hyf h.symm, fun h => hyg h.symm, fun a ha => absurd ha (hnf a),
    fun b hb => absurd hb (hng b)⟩
lemma caseBoth (s : Finset I) (P : ℕ) (hP : 1 ≤ P) (hs : s.card = 2 * P) (f : I → A) (g : I → B)
    (a : A) (c : B) (ha : nn s (fun x => f x = a) = P) (hc : nn s (fun x => g x = c) = P)
    (hua : ∀ a', nn s (fun x => f x = a') = P → a' = a)
    (huc : ∀ c', nn s (fun x => g x = c') = P → c' = c) :
    ∃ x ∈ s, ∃ y ∈ s, f x ≠ f y ∧ g x ≠ g y ∧
      (∀ a, nn s (fun x => f x = a) = P → f x = a ∨ f y = a) ∧
      (∀ b, nn s (fun x => g x = b) = P → g x = b ∨ g y = b) := by
  by_cases h : (∃ x ∈ s, f x = a ∧ g x ≠ c) ∧ (∃ y ∈ s, g y = c ∧ f y ≠ a)
  · obtain ⟨⟨x, hx, hxa, hxc⟩, ⟨y, hy, hyc, hya⟩⟩ := h
    refine ⟨x, hx, y, hy, fun h => hya (h ▸ hxa), fun h => hxc (h ▸ hyc), ?_, ?_⟩
    · intro a' ha'; left; rw [hxa, hua a' ha']
    · intro c' hc'; right; rw [hyc, huc c' hc']
  · have hiff : ∀ z ∈ s, f z = a ↔ g z = c := by
      by_cases h1 : ∀ z ∈ s, f z = a → g z = c
      · have := nn_eq_of_sub s (fun z => f z = a) (fun z => g z = c) h1 (by omega)
        intro z hz; exact ⟨h1 z hz, this z hz⟩
      · have h2 : ∀ z ∈ s, g z = c → f z = a := by
          intro z hz hzc
          by_contra hza
          apply h
          refine ⟨?_, ⟨z, hz, hzc, hza⟩⟩
          push Not at h1
          obtain ⟨x, hx, hxa, hxc⟩ := h1
          exact ⟨x, hx, hxa, hxc⟩
        have := nn_eq_of_sub s (fun z => g z = c) (fun z => f z = a) h2 (by omega)
        intro z hz; exact ⟨this z hz, h2 z hz⟩
    obtain ⟨x, hx, hxa⟩ := nn_pos (s := s) (p := fun x => f x = a) (by omega)
    have h2 := nn_compl s (fun x => f x = a)
    obtain ⟨y, hy, hya⟩ := nn_pos (s := s) (p := fun x => ¬ f x = a) (by omega)
    have hxc := (hiff x hx).mp hxa
    have hyc : ¬ g y = c := fun h' => hya ((hiff y hy).mpr h')
    refine ⟨x, hx, y, hy, fun h => hya (h ▸ hxa), fun h => hyc (h ▸ hxc), ?_, ?_⟩
    · intro a' ha'; left; rw [hxa, hua a' ha']
    · intro c' hc'; left; rw [hxc, huc c' hc']
lemma key (s : Finset I) (P : ℕ) (hP : 1 ≤ P) (hs : s.card = 2 * P) (f : I → A) (g : I → B)
    (hf : ∀ a, nn s (fun x => f x = a) ≤ P) (hg : ∀ b, nn s (fun x => g x = b) ≤ P) :
    ∃ x ∈ s, ∃ y ∈ s, f x ≠ f y ∧ g x ≠ g y ∧
      (∀ a, nn s (fun x => f x = a) = P → f x = a ∨ f y = a) ∧
      (∀ b, nn s (fun x => g x = b) = P → g x = b ∨ g y = b) := by
  by_cases hA : ∃ a a', a ≠ a' ∧ nn s (fun x => f x = a) = P ∧ nn s (fun x => f x = a') = P
  · obtain ⟨a, a', haa, ha, ha'⟩ := hA
    obtain ⟨x, hx, y, hy, hxa, hya, hxy, hcov⟩ := keyA s P hP hs f g hg a a' haa ha ha'
    refine ⟨x, hx, y, hy, by rw [hxa, hya]; exact haa, hxy, ?_, hcov⟩
    intro a'' ha''
    obtain ⟨z, hz, hza⟩ := nn_pos (s := s) (p := fun x => f x = a'') (by omega)
    rcases cover s P hs f a a' haa ha ha' z hz with h | h
    · left; rw [hxa, ← hza, h]
    · right; rw [hya, ← hza, h]
  by_cases hB : ∃ b b', b ≠ b' ∧ nn s (fun x => g x = b) = P ∧ nn s (fun x => g x = b') = P
  · obtain ⟨b, b', hbb, hb, hb'⟩ := hB
    obtain ⟨x, hx, y, hy, hxb, hyb, hxy, hcov⟩ := keyA s P hP hs g f hf b b' hbb hb hb'
    refine ⟨x, hx, y, hy, hxy, by rw [hxb, hyb]; exact hbb, hcov, ?_⟩
    intro b'' hb''
    obtain ⟨z, hz, hzb⟩ := nn_pos (s := s) (p := fun x => g x = b'') (by omega)
    rcases cover s P hs g b b' hbb hb hb' z hz with h | h
    · left; rw [hxb, ← hzb, h]
    · right; rw [hyb, ← hzb, h]
  push Not at hA hB
  have huf : ∀ a', nn s (fun x => f x = a') = P → ∀ a, nn s (fun x => f x = a) = P → a = a' := by
    intro a' ha' a ha
    by_contra h
    exact hA a a' h ha ha'
  have hug : ∀ a', nn s (fun x => g x = a') = P → ∀ a, nn s (fun x => g x = a) = P → a = a' := by
    intro a' ha' a ha
    by_contra h
    exact hB a a' h ha ha'
  by_cases hFa : ∃ a, nn s (fun x => f x = a) = P
  · obtain ⟨a, ha⟩ := hFa
    by_cases hGc : ∃ c, nn s (fun x => g x = c) = P
    · obtain ⟨c, hc⟩ := hGc
      exact caseBoth s P hP hs f g a c ha hc (fun a' h => huf a ha a' h) (fun c' h => hug c hc c' h)
    · push Not at hGc
      exact caseOne s P hP hs f g hg a ha (fun a' h => huf a ha a' h) hGc
  · push Not at hFa
    by_cases hGc : ∃ c, nn s (fun x => g x = c) = P
    · obtain ⟨c, hc⟩ := hGc
      obtain ⟨x, hx, y, hy, h1, h2, h3, h4⟩ :=
        caseOne s P hP hs g f hf c hc (fun c' h => hug c hc c' h) hFa
      exact ⟨x, hx, y, hy, h2, h1, h4, h3⟩
    · push Not at hGc
      exact caseZero s P hP hs f g hf hg hFa hGc
theorem pairing (f : I → A) (g : I → B) (P : ℕ) : ∀ s : Finset I, s.card = 2 * P →
    (∀ a, nn s (fun x => f x = a) ≤ P) → (∀ b, nn s (fun x => g x = b) ≤ P) →
    ∃ p : I → I, ∀ x ∈ s, p x ∈ s ∧ p (p x) = x ∧ f (p x) ≠ f x ∧ g (p x) ≠ g x := by
  induction P with
  | zero =>
    intro s hs _ _
    have : s = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨id, by simp [this]⟩
  | succ P ih =>
    intro s hs hf hg
    obtain ⟨x, hx, y, hy, hfxy, hgxy, hcf, hcg⟩ := key s (P + 1) (by omega) hs f g hf hg
    have hxy : x ≠ y := fun h => hfxy (by rw [h])
    set s' := (s.erase x).erase y with hs'
    have hs'c : s'.card = 2 * P := by
      rw [hs', Finset.card_erase_of_mem (by simp [hy, hxy.symm]), Finset.card_erase_of_mem hx]; omega
    have hsub : ∀ z ∈ s', z ∈ s ∧ z ≠ x ∧ z ≠ y := by
      intro z hz
      simp only [hs', Finset.mem_erase] at hz
      exact ⟨hz.2.2, hz.2.1, hz.1⟩
    have hf' : ∀ a, nn s' (fun x => f x = a) ≤ P := by
      intro a
      have hle : nn s' (fun x => f x = a) ≤ nn s (fun x => f x = a) :=
        by
          unfold nn; apply Finset.card_le_card; intro z hz
          simp only [Finset.mem_filter] at hz ⊢; exact ⟨(hsub z hz.1).1, hz.2⟩
      by_cases hsat : nn s (fun x => f x = a) = P + 1
      · rcases hcf a hsat with h | h
        · have : nn s' (fun x => f x = a) < nn s (fun x => f x = a) := by
            unfold nn; apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨x, by simp [hx, h], by
                simp only [Finset.mem_filter, hs', Finset.mem_erase]; simp⟩
            · intro z hz; simp only [Finset.mem_filter] at hz ⊢; exact ⟨(hsub z hz.1).1, hz.2⟩
          omega
        · have : nn s' (fun x => f x = a) < nn s (fun x => f x = a) := by
            unfold nn; apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨y, by simp [hy, h], by
                simp only [Finset.mem_filter, hs', Finset.mem_erase]; simp⟩
            · intro z hz; simp only [Finset.mem_filter] at hz ⊢; exact ⟨(hsub z hz.1).1, hz.2⟩
          omega
      · have := hf a; omega
    have hg' : ∀ b, nn s' (fun x => g x = b) ≤ P := by
      intro a
      have hle : nn s' (fun x => g x = a) ≤ nn s (fun x => g x = a) :=
        by
          unfold nn; apply Finset.card_le_card; intro z hz
          simp only [Finset.mem_filter] at hz ⊢; exact ⟨(hsub z hz.1).1, hz.2⟩
      by_cases hsat : nn s (fun x => g x = a) = P + 1
      · rcases hcg a hsat with h | h
        · have : nn s' (fun x => g x = a) < nn s (fun x => g x = a) := by
            unfold nn; apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨x, by simp [hx, h], by
                simp only [Finset.mem_filter, hs', Finset.mem_erase]; simp⟩
            · intro z hz; simp only [Finset.mem_filter] at hz ⊢; exact ⟨(hsub z hz.1).1, hz.2⟩
          omega
        · have : nn s' (fun x => g x = a) < nn s (fun x => g x = a) := by
            unfold nn; apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨y, by simp [hy, h], by
                simp only [Finset.mem_filter, hs', Finset.mem_erase]; simp⟩
            · intro z hz; simp only [Finset.mem_filter] at hz ⊢; exact ⟨(hsub z hz.1).1, hz.2⟩
          omega
      · have := hg a; omega
    obtain ⟨p', hp'⟩ := ih s' hs'c hf' hg'
    refine ⟨fun z => if z = x then y else if z = y then x else p' z, ?_⟩
    intro z hz
    by_cases hzx : z = x
    · subst hzx
      simp only [if_true, if_neg hxy.symm]
      exact ⟨hy, by simp [hxy.symm], hfxy.symm, hgxy.symm⟩
    by_cases hzy : z = y
    · subst hzy
      simp only [if_neg hzx, if_true]
      exact ⟨hx, by simp, hfxy, hgxy⟩
    have hz' : z ∈ s' := by simp [hs', hz, hzx, hzy]
    obtain ⟨h1, h2, h3, h4⟩ := hp' z hz'
    obtain ⟨h1a, h1b, h1c⟩ := hsub _ h1
    simp only [if_neg hzx, if_neg hzy, if_neg h1b, if_neg h1c, h2]
    exact ⟨h1a, trivial, h3, h4⟩
end C6aux
section Coarse
open Classical
variable {E : Type}
lemma c1d_in (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E)
    (hl : Loopless lab D) (x : Fin 4) (F : ℕ)
    (hadm : ∀ T : Set (Fin 4), 2 * pin lab prt D x F T ≤ cutN lab D T)
    (h : 2 * ec D (fun e => x ∈ ends lab e ∧ pa lab prt e x = F) = dg lab D x)
    (S : Set (Fin 4)) (hxS : x ∈ S) :
    2 * ec D (fun e => x ∈ ends lab e ∧ pa lab prt e x ≠ F ∧ Cross lab S e) ≤ cutN lab D S := by
  set S₀ : Set (Fin 4) := S \ {x} with hS₀
  have hi : ∀ e ∈ D, x ∉ ends lab e → (Cross lab S e ↔ Cross lab S₀ e) := by
    intro e _ hx
    have h0 : lab e 0 ≠ x := fun h => hx (by simp [ends, h])
    have h1 : lab e 1 ≠ x := fun h => hx (by simp [ends, h])
    unfold Cross; simp [hS₀, h0, h1]
  have hii : ∀ e ∈ D, x ∈ ends lab e → (Cross lab S e ↔ ¬ Cross lab S₀ e) := by
    intro e he hx
    have hne := hl e he
    unfold Cross
    simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h0 | h1
    · replace h0 := h0.symm
      have h1 : lab e 1 ≠ x := fun h => hne (h0.trans h.symm)
      simp [hS₀, h0, h1, hxS]
    · replace h1 := h1.symm
      have h0 : lab e 0 ≠ x := fun h => hne (h.trans h1.symm)
      simp [hS₀, h0, h1, hxS]
  set at_ : E → Prop := fun e => x ∈ ends lab e with hat
  have hsplit : ∀ (T : Set (Fin 4)), cutN lab D T = ec D (fun e => ¬ at_ e ∧ Cross lab T e) +
      ec D (fun e => at_ e ∧ pa lab prt e x = F ∧ Cross lab T e) +
      ec D (fun e => at_ e ∧ pa lab prt e x ≠ F ∧ Cross lab T e) := by
    intro T
    unfold cutN
    rw [ec_split_pred D (fun e => Cross lab T e) at_, add_comm]
    have := ec_split_pred D (fun e => Cross lab T e ∧ at_ e) (fun e => pa lab prt e x = F)
    rw [add_assoc]
    congr 1
    · exact ec_congr _ _ _ (fun e _ => by tauto)
    · rw [ec_congr D (fun e => Cross lab T e ∧ at_ e) (fun e => at_ e ∧ Cross lab T e) (fun e _ => by tauto)]
      rw [ec_split_pred D (fun e => at_ e ∧ Cross lab T e) (fun e => pa lab prt e x = F)]
      congr 1 <;> exact ec_congr _ _ _ (fun e _ => by tauto)
  have hA : ec D (fun e => ¬ at_ e ∧ Cross lab S e) = ec D (fun e => ¬ at_ e ∧ Cross lab S₀ e) :=
    ec_congr _ _ _ (fun e he => by
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, (hi e he h1).mp h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, (hi e he h1).mpr h2⟩)
  have hFG : ∀ q : E → Prop, ec D (fun e => at_ e ∧ q e) =
      ec D (fun e => at_ e ∧ q e ∧ Cross lab S e) + ec D (fun e => at_ e ∧ q e ∧ Cross lab S₀ e) := by
    intro q
    rw [ec_split_pred D (fun e => at_ e ∧ q e) (fun e => Cross lab S e)]
    congr 1
    · exact ec_congr _ _ _ (fun e _ => by tauto)
    · exact ec_congr _ _ _ (fun e he => by
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, h2, by by_contra hc; exact h3 ((hii e he h1).mpr hc)⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨h1, h2⟩, fun hc => (hii e he h1).mp hc h3⟩)
  have hdg : dg lab D x = ec D (fun e => at_ e ∧ pa lab prt e x = F) +
      ec D (fun e => at_ e ∧ pa lab prt e x ≠ F) := by
    unfold dg
    rw [ec_split_pred D (fun e => x ∈ ends lab e) (fun e => pa lab prt e x = F)]
  have h1 := hsplit S
  have h2 := hsplit S₀
  have h3 := hFG (fun e => pa lab prt e x = F)
  have h4 := hFG (fun e => pa lab prt e x ≠ F)
  have h5 := hadm S₀
  have h6 : pin lab prt D x F S₀ = ec D (fun e => at_ e ∧ pa lab prt e x = F ∧ Cross lab S₀ e) := rfl
  have h7 : (2 * ec D (fun e => at_ e ∧ pa lab prt e x = F)) = dg lab D x := h
  rw [h6, h2] at h5
  have h8 : (ec D fun e => at_ e ∧ pa lab prt e x ≠ F ∧ Cross lab S e) =
      ec D (fun e => x ∈ ends lab e ∧ pa lab prt e x ≠ F ∧ Cross lab S e) := rfl
  rw [← h8, h1]
  omega
lemma c1d (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E)
    (hl : Loopless lab D) (x : Fin 4) (F : ℕ)
    (hadm : ∀ T : Set (Fin 4), 2 * pin lab prt D x F T ≤ cutN lab D T)
    (h : 2 * ec D (fun e => x ∈ ends lab e ∧ pa lab prt e x = F) = dg lab D x)
    (S : Set (Fin 4)) :
    2 * ec D (fun e => x ∈ ends lab e ∧ pa lab prt e x ≠ F ∧ Cross lab S e) ≤ cutN lab D S := by
  by_cases hxS : x ∈ S
  · exact c1d_in lab prt D hl x F hadm h S hxS
  · have := c1d_in lab prt D hl x F hadm h Sᶜ (by simpa using hxS)
    rw [cutN_compl] at this
    have e1 : ec D (fun e => x ∈ ends lab e ∧ pa lab prt e x ≠ F ∧ Cross lab Sᶜ e)
        = ec D (fun e => x ∈ ends lab e ∧ pa lab prt e x ≠ F ∧ Cross lab S e) :=
      ec_congr _ _ _ (fun e _ => by simp only [cross_compl])
    rw [e1] at this
    exact this
def hasHalf (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E) (x : Fin 4) : Prop :=
  ∃ F, 2 * ec D (fun e => x ∈ ends lab e ∧ pa lab prt e x = F) = dg lab D x
noncomputable def halfF (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E) (x : Fin 4) : ℕ :=
  if h : hasHalf lab prt D x then Classical.choose h else 0
lemma halfF_spec (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E) (x : Fin 4)
    (h : hasHalf lab prt D x) :
    2 * ec D (fun e => x ∈ ends lab e ∧ pa lab prt e x = halfF lab prt D x) = dg lab D x := by
  unfold halfF; rw [dif_pos h]; exact Classical.choose_spec h
noncomputable def trP (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E) (x : Fin 4)
    (p : ℕ) : ℕ :=
  if hasHalf lab prt D x then (if p = halfF lab prt D x then 0 else 1) else p
noncomputable def prtC (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E) :
    E → Fin 2 → ℕ := fun e i => trP lab prt D (lab e i) (prt e i)
lemma pa_prtC (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E) (e : E) (x : Fin 4)
    (hx : x ∈ ends lab e) : pa lab (prtC lab prt D) e x = trP lab prt D x (pa lab prt e x) := by
  simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hx
  unfold pa prtC
  by_cases h0 : lab e 0 = x
  · simp [h0]
  · have h1 : lab e 1 = x := by rcases hx with h | h; exact absurd h.symm h0; exact h.symm
    simp [h0, h1]
theorem coarsen (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E)
    (hl : Loopless lab D) (hadm : Adm lab prt D) :
    ∃ prt' : E → Fin 2 → ℕ, Adm lab prt' D ∧ Coarsened lab prt' D ∧
      (Decomp lab prt' D → Decomp lab prt D) := by
  refine ⟨prtC lab prt D, ?_, ?_, ?_⟩
  · intro S x F'
    unfold Adm at hadm
    by_cases hx : hasHalf lab prt D x
    · have hspec := halfF_spec lab prt D x hx
      have hp : pin lab (prtC lab prt D) D x F' S = ec D (fun e => x ∈ ends lab e ∧
          trP lab prt D x (pa lab prt e x) = F' ∧ Cross lab S e) := by
        unfold pin
        exact ec_congr _ _ _ (fun e _ => by
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by rw [← pa_prtC lab prt D e x h1]; exact h2, h3⟩
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by rw [pa_prtC lab prt D e x h1]; exact h2, h3⟩)
      rw [hp]
      by_cases h0 : F' = 0
      · subst h0
        have : ec D (fun e => x ∈ ends lab e ∧ trP lab prt D x (pa lab prt e x) = 0 ∧ Cross lab S e)
            = pin lab prt D x (halfF lab prt D x) S := by
          unfold pin
          exact ec_congr _ _ _ (fun e _ => by
            simp only [trP, hx, if_true]
            constructor
            · rintro ⟨h1, h2, h3⟩
              refine ⟨h1, ?_, h3⟩
              by_contra hne; simp [hne] at h2
            · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by simp [h2], h3⟩)
        rw [this]; exact hadm S x (halfF lab prt D x)
      · by_cases h1 : F' = 1
        · subst h1
          have : ec D (fun e => x ∈ ends lab e ∧ trP lab prt D x (pa lab prt e x) = 1 ∧ Cross lab S e)
              = ec D (fun e => x ∈ ends lab e ∧ pa lab prt e x ≠ halfF lab prt D x ∧ Cross lab S e) := by
            exact ec_congr _ _ _ (fun e _ => by
              simp only [trP, hx, if_true]
              constructor
              · rintro ⟨h1, h2, h3⟩
                refine ⟨h1, ?_, h3⟩
                intro hh; simp [hh] at h2
              · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by simp [h2], h3⟩)
          rw [this]
          exact c1d lab prt D hl x (halfF lab prt D x) (fun T => hadm T x _) hspec S
        · have : ec D (fun e => x ∈ ends lab e ∧ trP lab prt D x (pa lab prt e x) = F' ∧ Cross lab S e)
              = 0 := by
            have h0' : ec D (fun _ : E => False) = 0 := by simp [ec]
            apply Nat.le_zero.mp
            rw [← h0']
            apply ec_mono_pred
            rintro e _ ⟨_, h2, _⟩
            simp only [trP, hx, if_true] at h2
            split_ifs at h2 <;> omega
          rw [this]; omega
    · have hp : pin lab (prtC lab prt D) D x F' S = pin lab prt D x F' S := by
        unfold pin
        exact ec_congr _ _ _ (fun e _ => by
          constructor
          · rintro ⟨h1, h2, h3⟩
            refine ⟨h1, ?_, h3⟩
            rw [pa_prtC lab prt D e x h1] at h2; simpa [trP, hx] using h2
          · rintro ⟨h1, h2, h3⟩
            refine ⟨h1, ?_, h3⟩
            rw [pa_prtC lab prt D e x h1]; simpa [trP, hx] using h2)
      rw [hp]; exact hadm S x F'
  · intro x F hF e he e' he' hxe hxe' h1 h2
    have hpos : 0 < dg lab D x := by
      have := mem_act lab D e he x hxe
      unfold act at this
      simpa using this
    by_cases hx : hasHalf lab prt D x
    · have h01 : ∀ p, trP lab prt D x p = 0 ∨ trP lab prt D x p = 1 := by
        intro p; simp only [trP, hx, if_true]; split_ifs <;> simp
      rw [pa_prtC lab prt D e x hxe] at h1 ⊢
      rw [pa_prtC lab prt D e' x hxe'] at h2 ⊢
      by_cases hF2 : 2 ≤ F
      · exfalso
        have h0' : ec D (fun _ : E => False) = 0 := by simp [ec]
        have : ec D (fun e => x ∈ ends lab e ∧ pa lab (prtC lab prt D) e x = F) = 0 := by
          apply Nat.le_zero.mp
          rw [← h0']
          apply ec_mono_pred
          rintro e1 _ ⟨h1', h2'⟩
          rw [pa_prtC lab prt D e1 x h1'] at h2'
          rcases h01 (pa lab prt e1 x) with h | h <;> omega
        omega
      · have a := h01 (pa lab prt e x)
        have b := h01 (pa lab prt e' x)
        omega
    · exfalso
      apply hx
      refine ⟨F, ?_⟩
      have e1 : ec D (fun e => x ∈ ends lab e ∧ pa lab prt e x = F) =
          ec D (fun e => x ∈ ends lab e ∧ pa lab (prtC lab prt D) e x = F) :=
        ec_congr _ _ _ (fun e1 _ => by
          constructor
          · rintro ⟨h1', h2'⟩
            refine ⟨h1', ?_⟩
            rw [pa_prtC lab prt D e1 x h1']; simpa [trP, hx] using h2'
          · rintro ⟨h1', h2'⟩
            refine ⟨h1', ?_⟩
            rw [pa_prtC lab prt D e1 x h1'] at h2'; simpa [trP, hx] using h2')
      rw [e1]; exact hF
  · rintro ⟨col, hcol⟩
    refine ⟨col, fun j => ?_⟩
    obtain ⟨h1, h2⟩ := hcol j
    refine ⟨h1, ?_⟩
    intro e he e' he' hne x hx hx' hpa
    apply h2 e he e' he' hne x hx hx'
    rw [pa_prtC lab prt D e x hx, pa_prtC lab prt D e' x hx', hpa]
end Coarse
section NH1
open Classical
variable {E : Type}
lemma lab_mem_act (lab : E → Fin 2 → Fin 4) (D : Finset E) (e : E) (he : e ∈ D) (i : Fin 2) :
    lab e i ∈ act lab D := mem_act lab D e he _ (mem_ends lab e i)
lemma cross_restrict (lab : E → Fin 2 → Fin 4) (D : Finset E) (e : E) (he : e ∈ D) (S : Set (Fin 4)) :
    Cross lab S e ↔ Cross lab (↑((act lab D).filter (fun x => x ∈ S)) : Set (Fin 4)) e := by
  have h0 := lab_mem_act lab D e he 0
  have h1 := lab_mem_act lab D e he 1
  unfold Cross
  simp [Finset.mem_coe, Finset.mem_filter, h0, h1]
lemma NT_aux (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E)
    (hl : Loopless lab D) (hH : ¬ H1 lab prt D) (S : Set (Fin 4)) (x : Fin 4) (F : ℕ)
    (hxS : x ∉ S) (hT : Tight lab prt D S x F) :
    cutN lab D S = 0 ∨ ∀ e ∈ D, (Cross lab S e ↔ Cross lab {x} e) := by
  set S0 : Finset (Fin 4) := (act lab D).filter (fun y => y ∈ S) with hS0
  have hcr : ∀ e ∈ D, Cross lab S e ↔ Cross lab (↑S0 : Set (Fin 4)) e :=
    fun e he => cross_restrict lab D e he S
  have hpin : pin lab prt D x F (↑S0 : Set (Fin 4)) = pin lab prt D x F S := by
    unfold pin
    exact ec_congr _ _ _ (fun e he => by rw [hcr e he])
  have hcut : cutN lab D (↑S0 : Set (Fin 4)) = cutN lab D S := by
    unfold cutN
    exact ec_congr _ _ _ (fun e he => by rw [hcr e he])
  by_cases hS0e : S0 = ∅
  · left
    rw [← hcut, hS0e]
    unfold cutN
    have h0' : ec D (fun _ : E => False) = 0 := by simp [ec]
    apply Nat.le_zero.mp
    rw [← h0']
    apply ec_mono_pred
    intro e _ h
    unfold Cross at h
    simp at h
  by_cases hxV : x ∈ act lab D
  · right
    have hxS0 : x ∉ S0 := by simp [hS0, hxS]
    by_contra hcon
    have h2 : 2 ≤ (act lab D \ S0).card := by
      by_contra hlt
      push Not at hlt
      have hxm : x ∈ act lab D \ S0 := by simp [hxV, hxS0]
      have hcard : (act lab D \ S0).card = 1 :=
        le_antisymm (by omega) (Finset.card_pos.mpr ⟨x, hxm⟩)
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
      have hxz : x = z := by rw [hz] at hxm; simpa using hxm
      apply hcon
      intro e he
      have h0 := lab_mem_act lab D e he 0
      have h1 := lab_mem_act lab D e he 1
      have key : ∀ y ∈ act lab D, y ∈ S ↔ y ≠ x := by
        intro y hy
        by_cases hyx : y = x
        · simp [hyx, hxS]
        · have : y ∈ S0 := by
            by_contra hnot
            have : y ∈ act lab D \ S0 := by simp [hy, hnot]
            rw [hz] at this
            simp at this
            exact hyx (this.trans hxz.symm)
          have := (Finset.mem_filter.mp this).2
          exact ⟨fun _ => hyx, fun _ => this⟩
      unfold Cross
      simp only [Set.mem_singleton_iff, key _ h0, key _ h1]
      tauto
    exact hH ⟨S0, x, F, Finset.filter_subset _ _, Finset.nonempty_iff_ne_empty.mpr hS0e, hxV, hxS0, h2,
      by unfold Tight; rw [hpin, hcut]; exact hT⟩
  · left
    have : pin lab prt D x F S = 0 := by
      unfold pin
      have h0' : ec D (fun _ : E => False) = 0 := by simp [ec]
      apply Nat.le_zero.mp
      rw [← h0']
      apply ec_mono_pred
      rintro e he ⟨h1, _⟩
      exact hxV (mem_act lab D e he x h1)
    unfold Tight at hT
    omega
theorem not_H1 (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E)
    (hl : Loopless lab D) (hadm : Adm lab prt D) (hn : 3 ≤ nA lab D) (hH : ¬ H1 lab prt D) :
    NT lab prt D ∧ SF lab prt D := by
  constructor
  · intro S x F hT
    by_cases hxS : x ∈ S
    · have := NT_aux lab prt D hl hH Sᶜ x F (by simpa using hxS)
        (by unfold Tight at hT ⊢; rw [pin_compl, cutN_compl]; exact hT)
      rw [cutN_compl] at this
      rcases this with h | h
      · exact Or.inl h
      · right; intro e he; rw [← cross_compl lab S e]; exact h e he
    · exact NT_aux lab prt D hl hH S x F hxS hT
  · intro v w F hwv hv
    have hle := hadm {v} w F
    rw [cutN_single lab D hl] at hle
    by_contra hcon
    have heq : 2 * pin lab prt D w F {v} = dg lab D v := by omega
    by_cases hw : w ∈ act lab D
    · apply hH
      refine ⟨{v}, w, F, ?_, Finset.singleton_nonempty _, hw, by simpa using hwv, ?_, ?_⟩
      · intro y hy
        rw [Finset.mem_singleton] at hy
        subst hy
        unfold act; simpa using hv
      · rw [Finset.card_sdiff_of_subset]
        · unfold nA at hn; simp; omega
        · intro y hy
          rw [Finset.mem_singleton] at hy
          subst hy
          unfold act; simpa using hv
      · unfold Tight; rw [Finset.coe_singleton, cutN_single lab D hl]; exact heq
    · have : pin lab prt D w F {v} = 0 := by
        unfold pin
        have h0' : ec D (fun _ : E => False) = 0 := by simp [ec]
        apply Nat.le_zero.mp
        rw [← h0']
        apply ec_mono_pred
        rintro e he ⟨h1, _⟩
        exact hw (mem_act lab D e he w h1)
      omega
end NH1
section C3
open Classical
variable {E : Type}
lemma eul_of_classOK (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (K : Finset E)
    (hK : ClassOK lab prt K) : Eul lab K := by
  intro x; rcases hK.1 x with h | h <;> rw [h] <;> decide
lemma cutN_K_le (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (K : Finset E)
    (hl : Loopless lab K) (hK : ClassOK lab prt K) (hc : K.card ≤ 3) (S : Set (Fin 4)) :
    cutN lab K S ≤ 2 := by
  have h1 := cutN_even lab K hl (eul_of_classOK lab prt K hK) S
  have h2 : cutN lab K S ≤ K.card := ec_le_card _ _
  obtain ⟨r, hr⟩ := h1
  omega
lemma class_pin_le (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (K : Finset E)
    (hK : ClassOK lab prt K) (x : Fin 4) (F : ℕ) (p : E → Prop) :
    ec K (fun e => x ∈ ends lab e ∧ pa lab prt e x = F ∧ p e) ≤ 1 := by
  unfold ec
  apply Finset.card_le_one.mpr
  intro e he e' he'
  simp only [Finset.mem_filter] at he he'
  by_contra hne
  exact hK.2 e he.1 e' he'.1 hne x he.2.1 he'.2.1 (he.2.2.1.trans he'.2.2.1.symm)
theorem c3 (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D K : Finset E)
    (hl : Loopless lab D) (he : Eul lab D) (hadm : Adm lab prt D) (hco : Coarsened lab prt D)
    (hNT : NT lab prt D) (hKD : K ⊆ D) (hK : ClassOK lab prt K) (hc : K.card ≤ 3) :
    Adm lab prt (D \ K) := by
  intro S x F
  have hlK : Loopless lab K := fun e h => hl e (hKD h)
  have hcut : cutN lab D S = cutN lab K S + cutN lab (D \ K) S := ec_split K D hKD _
  have hpin : pin lab prt D x F S = pin lab prt K x F S + pin lab prt (D \ K) x F S :=
    ec_split K D hKD _
  have hKle := cutN_K_le lab prt K hlK hK hc S
  have hev := cutN_even lab D hl he S
  have hadmS := hadm S x F
  by_cases hT : Tight lab prt D S x F
  · rcases hNT S x F hT with h0 | hstar
    · unfold Tight at hT
      omega
    ·
      have hl' : Loopless lab (D \ K) := fun e h => hl e (Finset.sdiff_subset h)
      have hcutS : ∀ T : Finset E, T ⊆ D → cutN lab T S = dg lab T x := by
        intro T hT'
        rw [← cutN_single lab T (fun e h => hl e (hT' h)) x]
        unfold cutN
        exact ec_congr _ _ _ (fun e h => hstar e (hT' h))
      have hpinS : ∀ T : Finset E, T ⊆ D →
          pin lab prt T x F S = ec T (fun e => x ∈ ends lab e ∧ pa lab prt e x = F) := by
        intro T hT'
        unfold pin
        exact ec_congr _ _ _ (fun e h => by
          have := hstar e (hT' h)
          rw [cross_single lab e (hl e (hT' h))] at this
          constructor
          · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, h2, this.mpr h1⟩)
      have hD' : D \ K ⊆ D := Finset.sdiff_subset
      rw [hcutS _ hD', hpinS _ hD']
      have hcD := hcutS D (Finset.Subset.refl _)
      have hpD := hpinS D (Finset.Subset.refl _)
      have hdg := dg_split lab K D hKD x
      have hec : ec D (fun e => x ∈ ends lab e ∧ pa lab prt e x = F) =
          ec K (fun e => x ∈ ends lab e ∧ pa lab prt e x = F) +
          ec (D \ K) (fun e => x ∈ ends lab e ∧ pa lab prt e x = F) := ec_split K D hKD _
      rw [hcD, hpD] at hadmS
      have hK1 := class_pin_le lab prt K hK x F (fun _ => True)
      have hK1' : ec K (fun e => x ∈ ends lab e ∧ pa lab prt e x = F) ≤ 1 := by
        refine le_trans (le_of_eq (ec_congr _ _ _ (fun e _ => by simp))) hK1
      have hKx : ec K (fun e => x ∈ ends lab e ∧ pa lab prt e x = F) ≤ dg lab K x :=
        ec_mono_pred _ _ _ (fun e _ h => h.1)
      have hevx := he x
      by_cases hhalf : 2 * ec D (fun e => x ∈ ends lab e ∧ pa lab prt e x = F) = dg lab D x
      · rcases hK.1 x with h0 | h2
        · omega
        ·
          have hG : ec K (fun e => x ∈ ends lab e ∧ pa lab prt e x ≠ F) ≤ 1 := by
            unfold ec
            apply Finset.card_le_one.mpr
            intro e he1 e' he2
            simp only [Finset.mem_filter] at he1 he2
            by_contra hne
            exact hK.2 e he1.1 e' he2.1 hne x he1.2.1 he2.2.1
              (hco x F hhalf e (hKD he1.1) e' (hKD he2.1) he1.2.1 he2.2.1 he1.2.2 he2.2.2)
          have hsp := ec_split_pred K (fun e => x ∈ ends lab e) (fun e => pa lab prt e x = F)
          have e1 : ec K (fun e => x ∈ ends lab e ∧ pa lab prt e x = F) =
              ec K (fun e => (x ∈ ends lab e) ∧ pa lab prt e x = F) := rfl
          have hdgK : dg lab K x = ec K (fun e => x ∈ ends lab e) := rfl
          have : ec K (fun e => x ∈ ends lab e ∧ ¬ pa lab prt e x = F) ≤ 1 := hG
          omega
      · have hle : 2 * ec D (fun e => x ∈ ends lab e ∧ pa lab prt e x = F) ≤ dg lab D x := hadmS
        obtain ⟨r, hr⟩ := hevx
        have hmono : ec (D \ K) (fun e => x ∈ ends lab e ∧ pa lab prt e x = F) ≤
            ec D (fun e => x ∈ ends lab e ∧ pa lab prt e x = F) := ec_mono _ _ hD' _
        have hdK : dg lab K x = 0 ∨ dg lab K x = 2 := hK.1 x
        omega
  · have hlt : 2 * pin lab prt D x F S < cutN lab D S := lt_of_le_of_ne hadmS hT
    obtain ⟨r, hr⟩ := hev
    have hmono : pin lab prt (D \ K) x F S ≤ pin lab prt D x F S := ec_mono _ _ Finset.sdiff_subset _
    omega
end C3
section Two
open Classical
variable {E : Type}
lemma ends_eq_act (lab : E → Fin 2 → Fin 4) (D : Finset E) (hl : Loopless lab D)
    (h2 : nA lab D = 2) (e : E) (he : e ∈ D) : ends lab e = act lab D := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx; exact mem_act lab D e he x hx
  · rw [show (act lab D).card = 2 from h2]
    unfold ends; rw [Finset.card_pair (hl e he)]
theorem two_labels (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E)
    (hl : Loopless lab D) (he : Eul lab D) (hadm : Adm lab prt D) (h2 : nA lab D = 2) :
    Decomp lab prt D := by
  obtain ⟨u, v, huv, hact⟩ := Finset.card_eq_two.mp (show (act lab D).card = 2 from h2)
  have hends : ∀ e ∈ D, ends lab e = {u, v} := fun e he => by
    rw [ends_eq_act lab D hl h2 e he, hact]
  have hdgu : dg lab D u = D.card := by
    unfold dg
    rw [ec_all _ _ (fun e he => by rw [hends e he]; simp)]
  have hdgv : dg lab D v = D.card := by
    unfold dg
    rw [ec_all _ _ (fun e he => by rw [hends e he]; simp)]
  obtain ⟨P, hP⟩ : ∃ P, D.card = 2 * P := by
    obtain ⟨r, hr⟩ := he u; exact ⟨r, by omega⟩
  have hfib : ∀ (w : Fin 4), w ∈ ({u, v} : Finset (Fin 4)) → ∀ F : ℕ,
      ec D (fun e => pa lab prt e w = F) ≤ P := by
    intro w hw F
    have hle := hadm {w} w F
    rw [cutN_single lab D hl w, show dg lab D w = D.card by
      rcases Finset.mem_insert.mp hw with h | h
      · rw [h]; exact hdgu
      · rw [Finset.mem_singleton.mp h]; exact hdgv] at hle
    have : pin lab prt D w F {w} = ec D (fun e => pa lab prt e w = F) := by
      unfold pin
      exact ec_congr _ _ _ (fun e he => by
        have hw' : w ∈ ends lab e := by rw [hends e he]; exact hw
        rw [cross_single lab e (hl e he)]
        tauto)
    omega
  obtain ⟨p, hp⟩ := C6aux.pairing (fun e => pa lab prt e u) (fun e => pa lab prt e v) P D hP
    (fun a => hfib u (by simp) a) (fun b => hfib v (by simp) b)
  let idx : E → ℕ := fun e => if h : e ∈ D then ((D.equivFin ⟨e, h⟩ : Fin D.card) : ℕ) else 0
  have hidx : ∀ e ∈ D, ∀ e' ∈ D, idx e = idx e' → e = e' := by
    intro e he e' he' h
    simp only [idx, he, he', dif_pos] at h
    have := D.equivFin.injective (Fin.ext h)
    simpa using this
  refine ⟨fun e => min (idx e) (idx (p e)), fun j => ?_⟩
  by_cases hex : ∃ e ∈ D, min (idx e) (idx (p e)) = j
  · obtain ⟨e, he, hej⟩ := hex
    obtain ⟨hpe, hpp, hf, hg⟩ := hp e he
    have hne : e ≠ p e := fun h => hf (by rw [← h])
    have hset : D.filter (fun e' => min (idx e') (idx (p e')) = j) = {e, p e} := by
      ext e'
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨he', hj⟩
        obtain ⟨hpe', hpp', _, _⟩ := hp e' he'
        have h1 : idx e' = j ∨ idx (p e') = j := by omega
        have h2 : idx e = j ∨ idx (p e) = j := by omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · left; exact hidx _ he' _ he (h1.trans h2.symm)
        · right; exact hidx _ he' _ hpe (h1.trans h2.symm)
        · right; have := hidx _ hpe' _ he (h1.trans h2.symm)
          calc e' = p (p e') := hpp'.symm
            _ = p e := by rw [this]
        · left; have := hidx _ hpe' _ hpe (h1.trans h2.symm)
          calc e' = p (p e') := hpp'.symm
            _ = p (p e) := by rw [this]
            _ = e := hpp
      · rintro (h | h)
        · subst h; exact ⟨he, hej⟩
        · subst h; exact ⟨hpe, by rw [hpp]; omega⟩
    rw [hset]
    apply classOK_digon lab prt e (p e) hne
    · rw [hends e he, hends _ hpe]
    · intro x hx
      rw [hends e he] at hx
      rcases Finset.mem_insert.mp hx with h | h
      · rw [h]; exact fun h' => hf h'.symm
      · rw [Finset.mem_singleton.mp h]; exact fun h' => hg h'.symm
  · push Not at hex
    have : D.filter (fun e' => min (idx e') (idx (p e')) = j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro e he; exact hex e he
    rw [this]; exact classOK_empty lab prt
end Two
def gg (a b c d : Fin 4) (x : Fin 4) : Fin 4 := if x = 0 then a else if x = 1 then b else if x = 2 then c else d
set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma fin4_cycles' : ∀ a b c d : Fin 4, a ≠ 0 → b ≠ 1 → c ≠ 2 → d ≠ 3 → a ≠ b → a ≠ c → a ≠ d →
    b ≠ c → b ≠ d → c ≠ d → (gg a b c d a ≠ 0) → (gg a b c d b ≠ 1) → (gg a b c d c ≠ 2) →
    (gg a b c d d ≠ 3) →
    (a = 1 ∧ b = 2 ∧ c = 3 ∧ d = 0) ∨ (a = 1 ∧ b = 3 ∧ c = 0 ∧ d = 2) ∨ (a = 2 ∧ b = 0 ∧ c = 3 ∧ d = 1) ∨
    (a = 2 ∧ b = 3 ∧ c = 1 ∧ d = 0) ∨ (a = 3 ∧ b = 0 ∧ c = 1 ∧ d = 2) ∨ (a = 3 ∧ b = 2 ∧ c = 0 ∧ d = 1) := by
  decide
lemma k4_arith (m : Fin 4 → Fin 4 → ℕ) (hsymm : ∀ a b, m a b = m b a)
    (hpos : ∀ a b, a ≠ b → 0 < m a b) (π : Fin 4 → Fin 4) (hder : ∀ v, π v ≠ v)
    (hinj : Function.Injective π) (h2 : ∀ v, π (π v) ≠ v)
    (hs : ∀ v, m v (π v) = ∑ t : Fin 4, if (t ≠ v ∧ t ≠ π v) then m v t else 0) : False := by
  have s01 := hsymm 0 1; have s02 := hsymm 0 2; have s03 := hsymm 0 3
  have s12 := hsymm 1 2; have s13 := hsymm 1 3; have s23 := hsymm 2 3
  have p01 := hpos 0 1 (by decide); have p02 := hpos 0 2 (by decide); have p03 := hpos 0 3 (by decide)
  have p12 := hpos 1 2 (by decide); have p13 := hpos 1 3 (by decide); have p23 := hpos 2 3 (by decide)
  have h0 := hs 0; have h1 := hs 1; have h2' := hs 2; have h3 := hs 3
  have hπ : π = gg (π 0) (π 1) (π 2) (π 3) := by funext i; fin_cases i <;> simp [gg]
  have e0 := congrFun hπ (π 0); have e1 := congrFun hπ (π 1)
  have e2 := congrFun hπ (π 2); have e3 := congrFun hπ (π 3)
  have hc := fin4_cycles' (π 0) (π 1) (π 2) (π 3) (hder 0) (hder 1) (hder 2) (hder 3)
    (fun h => by have := hinj h; exact absurd this (by decide))
    (fun h => by have := hinj h; exact absurd this (by decide))
    (fun h => by have := hinj h; exact absurd this (by decide))
    (fun h => by have := hinj h; exact absurd this (by decide))
    (fun h => by have := hinj h; exact absurd this (by decide))
    (fun h => by have := hinj h; exact absurd this (by decide))
    (by rw [← e0]; exact h2 0) (by rw [← e1]; exact h2 1) (by rw [← e2]; exact h2 2)
    (by rw [← e3]; exact h2 3)
  rcases hc with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
    simp [a, b, c, d, Fin.sum_univ_four] at h0 h1 h2' h3 <;> omega
set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma fin4_two_pairs : ∀ v u u' x y x' y' : Fin 4, v ≠ u → v ≠ u' → u ≠ u' → x ≠ y → x ≠ v → x ≠ u →
    y ≠ v → y ≠ u → x' ≠ y' → x' ≠ v → x' ≠ u' → y' ≠ v → y' ≠ u' →
    (x = x' ∧ y ≠ y') ∨ (x = y' ∧ y ≠ x') ∨ (y = x' ∧ x ≠ y') ∨ (y = y' ∧ x ≠ x') := by
  decide
lemma fin4_three : ∀ u : Fin 4, ∃ a b c : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ u ∧ b ≠ u ∧ c ≠ u := by decide
lemma fin4_split : ∀ v u x y t : Fin 4, v ≠ u → x ≠ y → x ≠ v → x ≠ u → y ≠ v → y ≠ u →
    ((t ≠ v ∧ t ≠ u) ↔ (t = x ∨ t = y)) := by decide
section C4
open Classical
variable {E : Type}
noncomputable def M (lab : E → Fin 2 → Fin 4) (D : Finset E) (u v : Fin 4) : Finset E :=
  D.filter (fun e => ends lab e = {u, v})
lemma mem_M (lab : E → Fin 2 → Fin 4) (D : Finset E) (u v : Fin 4) (e : E) :
    e ∈ M lab D u v ↔ e ∈ D ∧ ends lab e = {u, v} := by
  unfold M; simp
lemma M_symm (lab : E → Fin 2 → Fin 4) (D : Finset E) (u v : Fin 4) :
    M lab D u v = M lab D v u := by
  unfold M; rw [Finset.pair_comm]
lemma M_sub (lab : E → Fin 2 → Fin 4) (D : Finset E) (u v : Fin 4) : M lab D u v ⊆ D :=
  Finset.filter_subset _ _
lemma M_left (lab : E → Fin 2 → Fin 4) (D : Finset E) (u v : Fin 4) (e : E) (h : e ∈ M lab D u v) :
    u ∈ ends lab e := by
  rw [(mem_M lab D u v e).mp h |>.2]; simp
lemma M_right (lab : E → Fin 2 → Fin 4) (D : Finset E) (u v : Fin 4) (e : E) (h : e ∈ M lab D u v) :
    v ∈ ends lab e := by
  rw [(mem_M lab D u v e).mp h |>.2]; simp
structure Ctx (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E) : Prop where
  loop : Loopless lab D
  adm : Adm lab prt D
  sf : SF lab prt D
  nodig : ∀ e ∈ D, ∀ e' ∈ D, e ≠ e' → ends lab e' = ends lab e →
    ∃ x ∈ ends lab e, pa lab prt e x = pa lab prt e' x
  notri : ∀ a b c : Fin 4, a ≠ b → b ≠ c → a ≠ c → ∀ e1 ∈ M lab D a b, ∀ e2 ∈ M lab D b c,
    ∀ e3 ∈ M lab D c a, pa lab prt e1 b = pa lab prt e2 b ∨ pa lab prt e2 c = pa lab prt e3 c ∨
      pa lab prt e3 a = pa lab prt e1 a
variable {lab : E → Fin 2 → Fin 4} {prt : E → Fin 2 → ℕ} {D : Finset E}
lemma own_gen (h : Ctx lab prt D) (T : Finset E) (hT : T ⊆ D) (v : Fin 4) (p : ℕ)
    (hv : ∀ e ∈ T, v ∈ ends lab e ∧ pa lab prt e v = p) : 2 * T.card ≤ dg lab D v := by
  have h1 := h.adm {v} v p
  rw [cutN_single lab D h.loop v] at h1
  have h2 : T.card ≤ pin lab prt D v p {v} := by
    unfold pin ec
    apply Finset.card_le_card
    intro e he
    simp only [Finset.mem_filter]
    refine ⟨hT he, (hv e he).1, (hv e he).2, ?_⟩
    rw [cross_single lab e (h.loop e (hT he))]; exact (hv e he).1
  omega
lemma foreign_gen (h : Ctx lab prt D) (T : Finset E) (hT : T ⊆ D) (v x : Fin 4) (hxv : x ≠ v)
    (hdv : 0 < dg lab D v) (p : ℕ)
    (hx : ∀ e ∈ T, v ∈ ends lab e ∧ x ∈ ends lab e ∧ pa lab prt e x = p) :
    2 * T.card < dg lab D v := by
  have h1 := h.sf v x p hxv hdv
  have h2 : T.card ≤ pin lab prt D x p {v} := by
    unfold pin ec
    apply Finset.card_le_card
    intro e he
    simp only [Finset.mem_filter]
    refine ⟨hT he, (hx e he).2.1, (hx e he).2.2, ?_⟩
    rw [cross_single lab e (h.loop e (hT he))]; exact (hx e he).1
  omega
lemma L1 (h : Ctx lab prt D) (u v : Fin 4) (huv : u ≠ v) :
    (∀ e ∈ M lab D u v, ∀ e' ∈ M lab D u v, pa lab prt e u = pa lab prt e' u) ∨
    (∀ e ∈ M lab D u v, ∀ e' ∈ M lab D u v, pa lab prt e v = pa lab prt e' v) := by
  have key : ∀ e ∈ M lab D u v, ∀ e' ∈ M lab D u v, pa lab prt e u ≠ pa lab prt e' u →
      pa lab prt e v = pa lab prt e' v := by
    intro e he e' he' hne
    have hne' : e ≠ e' := fun h' => hne (by rw [h'])
    have hd := h.nodig e ((mem_M _ _ _ _ _).mp he).1 e' ((mem_M _ _ _ _ _).mp he').1 hne'
      (by rw [((mem_M _ _ _ _ _).mp he).2, ((mem_M _ _ _ _ _).mp he').2])
    obtain ⟨x, hx, hpx⟩ := hd
    rw [((mem_M _ _ _ _ _).mp he).2] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact absurd hpx hne
    · exact hpx
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨e1, he1, e2, he2, h12⟩, ⟨e3, he3, e4, he4, h34⟩⟩ := hcon
  have hv12 := key e1 he1 e2 he2 h12
  have hall : ∀ e ∈ M lab D u v, pa lab prt e v = pa lab prt e1 v := by
    intro e he
    by_cases hc : pa lab prt e u = pa lab prt e1 u
    · have : pa lab prt e u ≠ pa lab prt e2 u := by rw [hc]; exact h12
      rw [key e he e2 he2 this, hv12]
    · exact key e he e1 he1 hc
  exact h34 ((hall e3 he3).trans (hall e4 he4).symm)
def Cst (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E) (u v t : Fin 4) : Prop :=
  ∀ e ∈ M lab D u v, ∀ e' ∈ M lab D u v, pa lab prt e t = pa lab prt e' t
lemma L1' (h : Ctx lab prt D) (u v : Fin 4) (huv : u ≠ v) :
    Cst lab prt D u v u ∨ Cst lab prt D u v v := L1 h u v huv
def oth (lab : E → Fin 2 → Fin 4) (e : E) (v : Fin 4) : Fin 4 := if lab e 0 = v then lab e 1 else lab e 0
lemma ends_oth (lab : E → Fin 2 → Fin 4) (e : E) (hl : lab e 0 ≠ lab e 1) (v : Fin 4)
    (hv : v ∈ ends lab e) : ends lab e = {v, oth lab e v} := by
  unfold oth ends at *
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with h | h
  · simp [h]
  · have h0 : lab e 0 ≠ v := fun h' => hl (h'.trans h)
    rw [if_neg h0, h]
    exact Finset.pair_comm _ _
lemma dg_eq_sum (lab : E → Fin 2 → Fin 4) (D : Finset E) (v : Fin 4) (s : Finset (Fin 4))
    (hvs : v ∉ s) (hs : ∀ e ∈ D, v ∈ ends lab e → ∃ x ∈ s, ends lab e = {v, x}) :
    dg lab D v = ∑ x ∈ s, (M lab D v x).card := by
  unfold dg ec
  rw [← Finset.card_biUnion]
  · congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_biUnion, mem_M]
    constructor
    · rintro ⟨he, hv⟩
      obtain ⟨x, hx, hxe⟩ := hs e he hv
      exact ⟨x, hx, he, hxe⟩
    · rintro ⟨x, hx, he, hxe⟩
      exact ⟨he, by rw [hxe]; simp⟩
  · intro x hx y hy hxy
    show Disjoint (M lab D v x) (M lab D v y)
    rw [Finset.mem_coe] at hx hy
    rw [Finset.disjoint_left]
    intro e he he'
    rw [mem_M] at he he'
    have : ({v, x} : Finset (Fin 4)) = {v, y} := he.2.symm.trans he'.2
    have hx' : x ∈ ({v, y} : Finset (Fin 4)) := by rw [← this]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with h1 | h1
    · exact hvs (h1 ▸ hx)
    · exact hxy h1
lemma L3 (h : Ctx lab prt D) (v x : Fin 4) (hxv : x ≠ v) (hdv : 0 < dg lab D v)
    (hs : ∀ e ∈ D, v ∈ ends lab e → ends lab e = {v, x}) : False := by
  have hdg : dg lab D v = (M lab D v x).card := by
    rw [dg_eq_sum lab D v {x} (by simpa using hxv.symm) (fun e he hv => ⟨x, by simp, hs e he hv⟩)]
    simp
  have hne : (M lab D v x).Nonempty := by
    rw [hdg] at hdv; exact Finset.card_pos.mp hdv
  obtain ⟨e0, he0⟩ := hne
  rcases L1' h v x hxv.symm with hc | hc
  · have := own_gen h (M lab D v x) (M_sub _ _ _ _) v (pa lab prt e0 v)
      (fun e he => ⟨M_left _ _ _ _ _ he, hc e he e0 he0⟩)
    omega
  · have := foreign_gen h (M lab D v x) (M_sub _ _ _ _) v x hxv hdv (pa lab prt e0 x)
      (fun e he => ⟨M_left _ _ _ _ _ he, M_right _ _ _ _ _ he, hc e he e0 he0⟩)
    omega
lemma M_disj (lab : E → Fin 2 → Fin 4) (D : Finset E) (v x y : Fin 4) (hxy : x ≠ y) (hxv : x ≠ v) :
    Disjoint (M lab D v x) (M lab D v y) := by
  rw [Finset.disjoint_left]
  intro e he he'
  rw [mem_M] at he he'
  have : ({v, x} : Finset (Fin 4)) = {v, y} := he.2.symm.trans he'.2
  have hx' : x ∈ ({v, y} : Finset (Fin 4)) := by rw [← this]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with h1 | h1
  · exact hxv h1
  · exact hxy h1
lemma L4a (h : Ctx lab prt D) (v x y : Fin 4) (hxv : x ≠ v) (hyv : y ≠ v) (hdv : 0 < dg lab D v)
    (hdg : dg lab D v = (M lab D v x).card + (M lab D v y).card)
    (hxn : (M lab D v x).Nonempty) (hyn : (M lab D v y).Nonempty) : ¬ Cst lab prt D v x x := by
  intro hc
  obtain ⟨e0, he0⟩ := hxn
  obtain ⟨e1, he1⟩ := hyn
  have h1 := foreign_gen h (M lab D v x) (M_sub _ _ _ _) v x hxv hdv (pa lab prt e0 x)
    (fun e he => ⟨M_left _ _ _ _ _ he, M_right _ _ _ _ _ he, hc e he e0 he0⟩)
  rcases L1' h v y hyv.symm with hc' | hc'
  · have := own_gen h (M lab D v y) (M_sub _ _ _ _) v (pa lab prt e1 v)
      (fun e he => ⟨M_left _ _ _ _ _ he, hc' e he e1 he1⟩)
    omega
  · have := foreign_gen h (M lab D v y) (M_sub _ _ _ _) v y hyv hdv (pa lab prt e1 y)
      (fun e he => ⟨M_left _ _ _ _ _ he, M_right _ _ _ _ _ he, hc' e he e1 he1⟩)
    omega
lemma L4 (h : Ctx lab prt D) (v x y : Fin 4) (hxy : x ≠ y) (hxv : x ≠ v) (hyv : y ≠ v)
    (hdv : 0 < dg lab D v)
    (hs : ∀ e ∈ D, v ∈ ends lab e → ends lab e = {v, x} ∨ ends lab e = {v, y}) :
    (M lab D v x).Nonempty ∧ (M lab D v y).Nonempty ∧
    ∃ p q : ℕ, p ≠ q ∧ (∀ e ∈ M lab D v x, pa lab prt e v = p) ∧ (∀ e ∈ M lab D v y, pa lab prt e v = q) ∧
      ¬ Cst lab prt D v x x ∧ ¬ Cst lab prt D v y y := by
  have hdg : dg lab D v = (M lab D v x).card + (M lab D v y).card := by
    rw [dg_eq_sum lab D v {x, y} (by simp [Ne.symm hxv, Ne.symm hyv])
      (fun e he hv => by
        rcases hs e he hv with h' | h'
        · exact ⟨x, by simp, h'⟩
        · exact ⟨y, by simp, h'⟩)]
    rw [Finset.sum_pair hxy]
  have hxn : (M lab D v x).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine L3 h v y hyv hdv (fun e he hv => ?_)
    rcases hs e he hv with h' | h'
    · exfalso
      have : e ∈ M lab D v x := (mem_M _ _ _ _ _).mpr ⟨he, h'⟩
      rw [hne] at this; simp at this
    · exact h'
  have hyn : (M lab D v y).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine L3 h v x hxv hdv (fun e he hv => ?_)
    rcases hs e he hv with h' | h'
    · exact h'
    · exfalso
      have : e ∈ M lab D v y := (mem_M _ _ _ _ _).mpr ⟨he, h'⟩
      rw [hne] at this; simp at this
  have hnx := L4a h v x y hxv hyv hdv hdg hxn hyn
  have hny := L4a h v y x hyv hxv hdv (by rw [hdg, add_comm]) hyn hxn
  obtain ⟨e0, he0⟩ := hxn
  obtain ⟨e1, he1⟩ := hyn
  have hcx : Cst lab prt D v x v := (L1' h v x hxv.symm).resolve_right hnx
  have hcy : Cst lab prt D v y v := (L1' h v y hyv.symm).resolve_right hny
  refine ⟨⟨e0, he0⟩, ⟨e1, he1⟩, pa lab prt e0 v, pa lab prt e1 v, ?_, fun e he => hcx e he e0 he0,
    fun e he => hcy e he e1 he1, hnx, hny⟩
  intro hpq
  have hT := own_gen h (M lab D v x ∪ M lab D v y) (Finset.union_subset (M_sub _ _ _ _) (M_sub _ _ _ _)) v
    (pa lab prt e0 v) (by
      intro e he
      rcases Finset.mem_union.mp he with he | he
      · exact ⟨M_left _ _ _ _ _ he, hcx e he e0 he0⟩
      · exact ⟨M_left _ _ _ _ _ he, (hcy e he e1 he1).trans hpq.symm⟩)
  rw [Finset.card_union_of_disjoint (M_disj lab D v x y hxy hxv)] at hT
  have := Finset.card_pos.mpr ⟨e0, he0⟩
  omega
lemma exists_avoid (u v t : Fin 4) (hvar : ¬ Cst lab prt D u v t) (r : ℕ) :
    ∃ e ∈ M lab D u v, pa lab prt e t ≠ r := by
  unfold Cst at hvar
  push Not at hvar
  obtain ⟨e, he, e', he', hne⟩ := hvar
  by_cases h : pa lab prt e t = r
  · exact ⟨e', he', fun h' => hne (h.trans h'.symm)⟩
  · exact ⟨e, he, h⟩
lemma act_mem (lab : E → Fin 2 → Fin 4) (D : Finset E) (v : Fin 4) :
    v ∈ act lab D ↔ 0 < dg lab D v := by
  unfold act; simp
lemma ends_sub_act (lab : E → Fin 2 → Fin 4) (D : Finset E) (e : E) (he : e ∈ D) (t : Fin 4)
    (ht : t ∈ ends lab e) : t ∈ act lab D := mem_act lab D e he t ht
lemma deg2_false (h : Ctx lab prt D) (v x y : Fin 4) (hxy : x ≠ y) (hxv : x ≠ v) (hyv : y ≠ v)
    (hdv : 0 < dg lab D v)
    (hs : ∀ e ∈ D, v ∈ ends lab e → ends lab e = {v, x} ∨ ends lab e = {v, y})
    (z : Fin 4) (hz : ∀ t ∈ act lab D, t = v ∨ t = x ∨ t = y ∨ t = z) : False := by
  obtain ⟨hxn, hyn, p, q, hpq, hp, hq, hvx, hvy⟩ := L4 h v x y hxy hxv hyv hdv hs
  by_cases hxyn : (M lab D x y).Nonempty
  · obtain ⟨e2, he2⟩ := hxyn
    obtain ⟨e1, he1, hne1⟩ := exists_avoid (lab := lab) (prt := prt) (D := D) v x x hvx (pa lab prt e2 x)
    obtain ⟨e3, he3, hne3⟩ := exists_avoid (lab := lab) (prt := prt) (D := D) v y y hvy (pa lab prt e2 y)
    have he3' : e3 ∈ M lab D y v := by rw [M_symm]; exact he3
    have := h.notri v x y (Ne.symm hxv) hxy (Ne.symm hyv) e1 he1 e2 he2 e3 he3'
    rcases this with h1 | h1 | h1
    · exact hne1 h1
    · exact hne3 h1.symm
    · exact hpq ((hp e1 he1).symm.trans (h1.symm.trans (hq e3 he3)))
  ·
    have hxact : 0 < dg lab D x := by
      obtain ⟨e0, he0⟩ := hxn
      rw [← act_mem]; exact ends_sub_act lab D e0 (M_sub _ _ _ _ he0) x (M_right _ _ _ _ _ he0)
    have hMxy : ∀ e ∈ D, ends lab e ≠ {x, y} := by
      intro e he hends
      exact hxyn ⟨e, (mem_M _ _ _ _ _).mpr ⟨he, hends⟩⟩
    have hOth : ∀ e ∈ D, x ∈ ends lab e → ends lab e = {x, v} ∨ (ends lab e = {x, z} ∧ z ∈ act lab D ∧ z ≠ x ∧ z ≠ v ∧ z ≠ y) := by
      intro e he hxe
      have hends := ends_oth lab e (h.loop e he) x hxe
      set o := oth lab e x with ho
      have hoact : o ∈ act lab D := ends_sub_act lab D e he o (by rw [hends]; simp)
      have hox : o ≠ x := by
        intro h'
        have := h.loop e he
        have h2 := hends
        rw [h'] at h2
        have : (ends lab e).card = 2 := by unfold ends; rw [Finset.card_pair this]
        rw [h2] at this; simp at this
      have hoy : o ≠ y := by
        intro h'; exact hMxy e he (by rw [hends, h'])
      rcases hz o hoact with h1 | h1 | h1 | h1
      · left; rw [hends, h1]
      · exact absurd h1 hox
      · exact absurd h1 hoy
      · by_cases hzv : z = v
        · left; rw [hends, h1, hzv]
        · by_cases hzx : z = x
          · exact absurd (h1.trans hzx) hox
          · by_cases hzy : z = y
            · exact absurd (h1.trans hzy) hoy
            · right; exact ⟨by rw [hends, h1], by rw [← h1]; exact hoact, hzx, hzv, hzy⟩
    by_cases hzc : z ∈ act lab D ∧ z ≠ x ∧ z ≠ v ∧ z ≠ y
    · obtain ⟨hza, hzx, hzv, hzy⟩ := hzc
      obtain ⟨_, _, _, _, _, _, _, hvarv, _⟩ := L4 h x v z (Ne.symm hzv) (Ne.symm hxv) hzx hxact
        (fun e he hxe => by
          rcases hOth e he hxe with h' | h'
          · exact Or.inl h'
          · exact Or.inr h'.1)
      apply hvarv
      intro e he e' he'
      rw [M_symm] at he he'
      obtain ⟨e0, he0⟩ := hxn
      have := hp e he; have := hp e' he'
      simp_all
    · apply L3 h x v (Ne.symm hxv) hxact
      intro e he hxe
      rcases hOth e he hxe with h' | h'
      · exact h'
      · exact absurd ⟨h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2⟩ hzc
lemma fin4_cover : ∀ v x y : Fin 4, v ≠ x → v ≠ y → x ≠ y → ∃ z, ∀ t : Fin 4, t = v ∨ t = x ∨ t = y ∨ t = z := by decide
lemma oth_ne (lab : E → Fin 2 → Fin 4) (e : E) (hl : lab e 0 ≠ lab e 1) (v : Fin 4)
    (hv : v ∈ ends lab e) : oth lab e v ≠ v := by
  intro h'
  have h2 := ends_oth lab e hl v hv
  rw [h'] at h2
  have : (ends lab e).card = 2 := by unfold ends; rw [Finset.card_pair hl]
  rw [h2] at this; simp at this
noncomputable def Nb (lab : E → Fin 2 → Fin 4) (D : Finset E) (v : Fin 4) : Finset (Fin 4) :=
  Finset.univ.filter (fun x => x ≠ v ∧ (M lab D v x).Nonempty)
lemma adj_all (h : Ctx lab prt D) (hn : 3 ≤ nA lab D) :
    nA lab D = 4 ∧ ∀ v x : Fin 4, v ≠ x → (M lab D v x).Nonempty := by
  have hnb : ∀ v ∈ act lab D, 3 ≤ (Nb lab D v).card := by
    intro v hv
    have hdv : 0 < dg lab D v := (act_mem lab D v).mp hv
    have hedge : ∀ e ∈ D, v ∈ ends lab e → oth lab e v ∈ Nb lab D v ∧ ends lab e = {v, oth lab e v} := by
      intro e he hve
      have hends := ends_oth lab e (h.loop e he) v hve
      refine ⟨?_, hends⟩
      unfold Nb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨oth_ne lab e (h.loop e he) v hve, e, (mem_M _ _ _ _ _).mpr ⟨he, hends⟩⟩
    have hsub : Nb lab D v ⊆ Finset.univ.erase v := by
      intro x hx; unfold Nb at hx; simp at hx; simp [hx.1]
    have hle : (Nb lab D v).card ≤ 3 := by
      have := Finset.card_le_card hsub
      simpa using this
    by_contra hlt
    push Not at hlt
    have hpos : 0 < (Nb lab D v).card := by
      have : 0 < dg lab D v := hdv
      unfold dg ec at this
      obtain ⟨e, he⟩ := Finset.card_pos.mp this
      simp only [Finset.mem_filter] at he
      exact Finset.card_pos.mpr ⟨_, (hedge e he.1 he.2).1⟩
    have hc : (Nb lab D v).card = 1 ∨ (Nb lab D v).card = 2 := by omega
    rcases hc with hc | hc
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
      have hxN : x ∈ Nb lab D v := by rw [hx]; simp
      have hxv : x ≠ v := by unfold Nb at hxN; simp at hxN; exact hxN.1
      exact L3 h v x hxv hdv (fun e he hve => by
        have := (hedge e he hve)
        have h1 : oth lab e v = x := by
          have := this.1; rw [hx] at this; simpa using this
        rw [this.2, h1])
    · obtain ⟨x, y, hxy, hxy'⟩ := Finset.card_eq_two.mp hc
      have hxN : x ∈ Nb lab D v := by rw [hxy']; simp
      have hyN : y ∈ Nb lab D v := by rw [hxy']; simp
      have hxv : x ≠ v := by unfold Nb at hxN; simp at hxN; exact hxN.1
      have hyv : y ≠ v := by unfold Nb at hyN; simp at hyN; exact hyN.1
      obtain ⟨z, hz⟩ := fin4_cover v x y (Ne.symm hxv) (Ne.symm hyv) hxy
      exact deg2_false h v x y hxy hxv hyv hdv (fun e he hve => by
        have := (hedge e he hve)
        have h1 := this.1; rw [hxy'] at h1
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h1 | h1
        · left; rw [this.2, h1]
        · right; rw [this.2, h1]) z (fun t _ => hz t)
  obtain ⟨v0, hv0⟩ : (act lab D).Nonempty := by
    apply Finset.card_pos.mp; unfold nA at hn; omega
  have h3 := hnb v0 hv0
  have hsubact : Nb lab D v0 ⊆ (act lab D).erase v0 := by
    intro x hx
    unfold Nb at hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hxv, e0, he0⟩ := hx
    simp only [Finset.mem_erase]
    exact ⟨hxv, ends_sub_act lab D e0 (M_sub _ _ _ _ he0) x (M_right _ _ _ _ _ he0)⟩
  have h4 : 4 ≤ (act lab D).card := by
    have := Finset.card_le_card hsubact
    rw [Finset.card_erase_of_mem hv0] at this
    omega
  have h5 : (act lab D).card ≤ 4 := by simpa using Finset.card_le_univ (act lab D)
  have hact : act lab D = Finset.univ := Finset.eq_univ_of_card _ (by simp; omega)
  refine ⟨by unfold nA; omega, ?_⟩
  intro v x hvx
  have hv : v ∈ act lab D := by rw [hact]; simp
  have hN := hnb v hv
  have hsub : Nb lab D v ⊆ Finset.univ.erase v := by
    intro y hy; unfold Nb at hy; simp at hy; simp [hy.1]
  have heq : Nb lab D v = Finset.univ.erase v :=
    Finset.eq_of_subset_of_card_le hsub (by simpa using hN)
  have hxN : x ∈ Nb lab D v := by rw [heq]; simp [Ne.symm hvx]
  unfold Nb at hxN; simp at hxN; exact hxN.2
lemma selH (C : Finset E) (f g : E → ℕ) (A B : Set ℕ)
    (hL : (∀ c ∈ C, ∀ c' ∈ C, f c = f c') ∨ (∀ c ∈ C, ∀ c' ∈ C, g c = g c'))
    (hf : ∃ c ∈ C, f c ∉ A) (hg : ∃ c ∈ C, g c ∉ B) : ∃ c ∈ C, f c ∉ A ∧ g c ∉ B := by
  obtain ⟨c1, h1, hA⟩ := hf
  obtain ⟨c2, h2, hB⟩ := hg
  rcases hL with hL | hL
  · exact ⟨c2, h2, by rw [hL c2 h2 c1 h1]; exact hA, hB⟩
  · exact ⟨c1, h1, hA, by rw [hL c1 h1 c2 h2]; exact hB⟩
lemma tri_select (X Y Z : Finset E) (LX RX LY RY LZ RZ : E → ℕ)
    (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (L1X : (∀ c ∈ X, ∀ c' ∈ X, LX c = LX c') ∨ (∀ c ∈ X, ∀ c' ∈ X, RX c = RX c'))
    (L1Y : (∀ c ∈ Y, ∀ c' ∈ Y, LY c = LY c') ∨ (∀ c ∈ Y, ∀ c' ∈ Y, RY c = RY c'))
    (L1Z : (∀ c ∈ Z, ∀ c' ∈ Z, LZ c = LZ c') ∨ (∀ c ∈ Z, ∀ c' ∈ Z, RZ c = RZ c'))
    (b1 : ¬ ∃ q, (∀ c ∈ X, RX c = q) ∧ ∀ c ∈ Y, LY c = q)
    (b2 : ¬ ∃ q, (∀ c ∈ Y, RY c = q) ∧ ∀ c ∈ Z, LZ c = q)
    (b3 : ¬ ∃ q, (∀ c ∈ Z, RZ c = q) ∧ ∀ c ∈ X, LX c = q) :
    ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z, RX x ≠ LY y ∧ RY y ≠ LZ z ∧ RZ z ≠ LX x := by
  obtain ⟨x0, hx0⟩ := hX
  obtain ⟨y0, hy0⟩ := hY
  obtain ⟨z0, hz0⟩ := hZ
  have hfx : ∃ c ∈ X, LX c ∉ {q | ∀ z ∈ Z, RZ z = q} := by
    by_contra hcon
    push Not at hcon
    apply b3
    refine ⟨RZ z0, fun z hz => ?_, fun x hx => ?_⟩
    · have := hcon x0 hx0 z hz
      have := hcon x0 hx0 z0 hz0
      simp_all
    · have := hcon x hx z0 hz0
      simp_all
  have hgx : ∃ c ∈ X, RX c ∉ {q | ∀ y ∈ Y, LY y = q} := by
    by_contra hcon
    push Not at hcon
    apply b1
    refine ⟨LY y0, fun x hx => ?_, fun y hy => ?_⟩
    · have := hcon x hx y0 hy0
      simp_all
    · have := hcon x0 hx0 y hy
      have := hcon x0 hx0 y0 hy0
      simp_all
  obtain ⟨x, hx, hxA, hxB⟩ := selH X LX RX _ _ L1X hfx hgx
  simp only [Set.mem_setOf_eq, not_forall] at hxA hxB
  have hfy : ∃ c ∈ Y, LY c ∉ ({RX x} : Set ℕ) := by
    obtain ⟨y, hy, hne⟩ := hxB
    exact ⟨y, hy, by simpa using hne⟩
  have hgy : ∃ c ∈ Y, RY c ∉ {q | ∀ z ∈ Z, LZ z = q} := by
    by_contra hcon
    push Not at hcon
    apply b2
    refine ⟨LZ z0, fun y hy => ?_, fun z hz => ?_⟩
    · have := hcon y hy z0 hz0
      simp_all
    · have := hcon y0 hy0 z hz
      have := hcon y0 hy0 z0 hz0
      simp_all
  obtain ⟨y, hy, hyA, hyB⟩ := selH Y LY RY _ _ L1Y hfy hgy
  simp only [Set.mem_singleton_iff, Set.mem_setOf_eq, not_forall] at hyA hyB
  have hfz : ∃ c ∈ Z, LZ c ∉ ({RY y} : Set ℕ) := by
    obtain ⟨z, hz, hne⟩ := hyB
    exact ⟨z, hz, by simpa using hne⟩
  have hgz : ∃ c ∈ Z, RZ c ∉ ({LX x} : Set ℕ) := by
    obtain ⟨z, hz, hne⟩ := hxA
    exact ⟨z, hz, by simpa using hne⟩
  obtain ⟨z, hz, hzA, hzB⟩ := selH Z LZ RZ _ _ L1Z hfz hgz
  simp only [Set.mem_singleton_iff] at hzA hzB
  exact ⟨x, hx, y, hy, z, hz, fun h' => hyA h'.symm, fun h' => hzA h'.symm, hzB⟩
def Bl (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E) (v x y : Fin 4) : Prop :=
  ∃ q, (∀ e ∈ M lab D v x, pa lab prt e v = q) ∧ ∀ e ∈ M lab D v y, pa lab prt e v = q
lemma Bl_symm (v x y : Fin 4) : Bl lab prt D v x y → Bl lab prt D v y x := by
  rintro ⟨q, h1, h2⟩; exact ⟨q, h2, h1⟩
lemma L5 (h : Ctx lab prt D) (a b c : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hX : (M lab D a b).Nonempty) (hY : (M lab D b c).Nonempty) (hZ : (M lab D c a).Nonempty) :
    Bl lab prt D b a c ∨ Bl lab prt D c b a ∨ Bl lab prt D a c b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2, n3⟩ := hcon
  obtain ⟨x, hx, y, hy, z, hz, h1, h2, h3⟩ := tri_select (M lab D a b) (M lab D b c) (M lab D c a)
    (fun e => pa lab prt e a) (fun e => pa lab prt e b) (fun e => pa lab prt e b)
    (fun e => pa lab prt e c) (fun e => pa lab prt e c) (fun e => pa lab prt e a)
    hX hY hZ (L1' h a b hab) (L1' h b c hbc) (L1' h c a (Ne.symm hac))
    (by rintro ⟨q, hq1, hq2⟩; exact n1 ⟨q, fun e he => hq1 e (by rw [M_symm]; exact he), hq2⟩)
    (by rintro ⟨q, hq1, hq2⟩; exact n2 ⟨q, fun e he => hq1 e (by rw [M_symm]; exact he), hq2⟩)
    (by rintro ⟨q, hq1, hq2⟩; exact n3 ⟨q, fun e he => hq1 e (by rw [M_symm]; exact he), hq2⟩)
  have := h.notri a b c hab hbc hac x hx y hy z hz
  rcases this with h' | h' | h'
  · exact h1 h'
  · exact h2 h'
  · exact h3 h'
lemma fin4_other : ∀ v a b c o : Fin 4, v ≠ a → v ≠ b → v ≠ c → a ≠ b → a ≠ c → b ≠ c → o ≠ v →
    o = a ∨ o = b ∨ o = c := by decide
lemma edge_in_class (h : Ctx lab prt D) (v a b c : Fin 4) (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (e : E) (he : e ∈ D) (hve : v ∈ ends lab e) :
    e ∈ M lab D v a ∨ e ∈ M lab D v b ∨ e ∈ M lab D v c := by
  have hends := ends_oth lab e (h.loop e he) v hve
  have hne := oth_ne lab e (h.loop e he) v hve
  rcases fin4_other v a b c _ hva hvb hvc hab hac hbc hne with h1 | h1 | h1
  · left; exact (mem_M _ _ _ _ _).mpr ⟨he, by rw [hends, h1]⟩
  · right; left; exact (mem_M _ _ _ _ _).mpr ⟨he, by rw [hends, h1]⟩
  · right; right; exact (mem_M _ _ _ _ _).mpr ⟨he, by rw [hends, h1]⟩
lemma dg3 (h : Ctx lab prt D) (v a b c : Fin 4) (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    dg lab D v = (M lab D v a).card + (M lab D v b).card + (M lab D v c).card := by
  rw [dg_eq_sum lab D v {a, b, c} (by simp [hva, hvb, hvc])
    (fun e he hve => by
      rcases edge_in_class h v a b c hva hvb hvc hab hac hbc e he hve with h' | h' | h'
      · exact ⟨a, by simp, ((mem_M _ _ _ _ _).mp h').2⟩
      · exact ⟨b, by simp, ((mem_M _ _ _ _ _).mp h').2⟩
      · exact ⟨c, by simp, ((mem_M _ _ _ _ _).mp h').2⟩)]
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  ring
lemma L8 (h : Ctx lab prt D) (v x y z : Fin 4) (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hn : (M lab D v x).Nonempty)
    (b1 : Bl lab prt D v x y) (b2 : Bl lab prt D v x z) : False := by
  obtain ⟨e0, he0⟩ := hn
  obtain ⟨q, hq1, hq2⟩ := b1
  obtain ⟨q', hq1', hq2'⟩ := b2
  have hqq : q = q' := (hq1 e0 he0).symm.trans (hq1' e0 he0)
  have hdv : 0 < dg lab D v := by
    rw [← act_mem]; exact ends_sub_act lab D e0 (M_sub _ _ _ _ he0) v (M_left _ _ _ _ _ he0)
  have hT := own_gen h (D.filter (fun e => v ∈ ends lab e)) (Finset.filter_subset _ _) v q (by
    intro e he
    simp only [Finset.mem_filter] at he
    refine ⟨he.2, ?_⟩
    rcases edge_in_class h v x y z hvx hvy hvz hxy hxz hyz e he.1 he.2 with h' | h' | h'
    · exact hq1 e h'
    · exact hq2 e h'
    · rw [hqq]; exact hq2' e h')
  have : (D.filter (fun e => v ∈ ends lab e)).card = dg lab D v := by
    unfold dg ec; apply congrArg; ext e; simp
  omega
lemma L6 (h : Ctx lab prt D) (v a b c : Fin 4) (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hdv : 0 < dg lab D v)
    (hn : (M lab D v c).Nonempty) (hbl : Bl lab prt D v a b) :
    ¬ Cst lab prt D v c c ∧ (M lab D v c).card = (M lab D v a).card + (M lab D v b).card := by
  obtain ⟨q, hq1, hq2⟩ := hbl
  have hdg := dg3 h v a b c hva hvb hvc hab hac hbc
  have h1 := own_gen h (M lab D v a ∪ M lab D v b)
    (Finset.union_subset (M_sub _ _ _ _) (M_sub _ _ _ _)) v q (by
      intro e he
      rcases Finset.mem_union.mp he with he | he
      · exact ⟨M_left _ _ _ _ _ he, hq1 e he⟩
      · exact ⟨M_left _ _ _ _ _ he, hq2 e he⟩)
  rw [Finset.card_union_of_disjoint (M_disj lab D v a b hab (Ne.symm hva))] at h1
  obtain ⟨e0, he0⟩ := hn
  have hnc : ¬ Cst lab prt D v c c := by
    intro hc
    have := foreign_gen h (M lab D v c) (M_sub _ _ _ _) v c (Ne.symm hvc) hdv (pa lab prt e0 c)
      (fun e he => ⟨M_left _ _ _ _ _ he, M_right _ _ _ _ _ he, hc e he e0 he0⟩)
    omega
  have hcv : Cst lab prt D v c v := (L1' h v c hvc).resolve_right hnc
  have h2 := own_gen h (M lab D v c) (M_sub _ _ _ _) v (pa lab prt e0 v)
    (fun e he => ⟨M_left _ _ _ _ _ he, hcv e he e0 he0⟩)
  exact ⟨hnc, by omega⟩
lemma classOK_triangle (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (a b c : Fin 4)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (e1 e2 e3 : E)
    (h1 : ends lab e1 = {a, b}) (h2 : ends lab e2 = {b, c}) (h3 : ends lab e3 = {c, a})
    (p1 : pa lab prt e1 b ≠ pa lab prt e2 b) (p2 : pa lab prt e2 c ≠ pa lab prt e3 c)
    (p3 : pa lab prt e3 a ≠ pa lab prt e1 a) : ClassOK lab prt {e1, e2, e3} := by
  have hne12 : e1 ≠ e2 := by
    intro h; rw [h] at h1; rw [h1] at h2
    have : a ∈ ({b, c} : Finset (Fin 4)) := by rw [← h2]; simp
    simp at this; rcases this with h | h <;> simp_all
  have hne13 : e1 ≠ e3 := by
    intro h; rw [h] at h1; rw [h1] at h3
    have : b ∈ ({c, a} : Finset (Fin 4)) := by rw [← h3]; simp
    simp at this; rcases this with h | h <;> simp_all
  have hne23 : e2 ≠ e3 := by
    intro h; rw [h] at h2; rw [h2] at h3
    have : b ∈ ({c, a} : Finset (Fin 4)) := by rw [← h3]; simp
    simp at this; rcases this with h | h <;> simp_all
  constructor
  · intro x
    have hs : dg lab {e1, e2, e3} x = ind (x ∈ ends lab e1) +
        ind (x ∈ ends lab e2) + ind (x ∈ ends lab e3) := by
      unfold dg ec
      rw [Finset.card_filter, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23]
      exact (Nat.add_assoc _ _ _).symm
    rw [hs, h1, h2, h3]
    unfold ind
    by_cases hxa : x = a
    · right; subst hxa; simp [hab, hac, Ne.symm hab, Ne.symm hac]
    · by_cases hxb : x = b
      · right; subst hxb; simp [hab, hbc, Ne.symm hab, Ne.symm hbc]
      · by_cases hxc : x = c
        · right; subst hxc; simp [hac, hbc, Ne.symm hac, Ne.symm hbc]
        · left; simp [hxa, hxb, hxc]
  · have q12 : ∀ x, x ∈ ends lab e1 → x ∈ ends lab e2 → pa lab prt e1 x ≠ pa lab prt e2 x := by
      intro x hx hx'; rw [h1] at hx; rw [h2] at hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h' | h' <;> first | exact p1 | (exfalso; simp_all)
    have q23 : ∀ x, x ∈ ends lab e2 → x ∈ ends lab e3 → pa lab prt e2 x ≠ pa lab prt e3 x := by
      intro x hx hx'; rw [h2] at hx; rw [h3] at hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h' | h' <;> first | exact p2 | (exfalso; simp_all)
    have q31 : ∀ x, x ∈ ends lab e3 → x ∈ ends lab e1 → pa lab prt e3 x ≠ pa lab prt e1 x := by
      intro x hx hx'; rw [h3] at hx; rw [h1] at hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h' | h' <;> first | exact p3 | (exfalso; simp_all)
    intro e he e' he' hne x hx hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at he he'
    rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact q12 x hx hx'
    · exact (q31 x hx' hx).symm
    · exact (q12 x hx' hx).symm
    · exact absurd rfl hne
    · exact q23 x hx hx'
    · exact q31 x hx hx'
    · exact (q23 x hx' hx).symm
    · exact absurd rfl hne
lemma dg_pos_of_M (u v : Fin 4) (hn : (M lab D u v).Nonempty) : 0 < dg lab D u := by
  obtain ⟨e0, he0⟩ := hn
  rw [← act_mem]; exact ends_sub_act lab D e0 (M_sub _ _ _ _ he0) u (M_left _ _ _ _ _ he0)
lemma L8' (h : Ctx lab prt D) (v p q r : Fin 4) (hvp : v ≠ p) (hvq : v ≠ q) (hvr : v ≠ r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hn : (M lab D v p).Nonempty)
    (b1 : Bl lab prt D v p q) (b2 : Bl lab prt D v p r) : False :=
  L8 h v p q r hvp hvq hvr hpq hpr hqr hn b1 b2
theorem k4_final (h : Ctx lab prt D) (hall : ∀ v x : Fin 4, v ≠ x → (M lab D v x).Nonempty) : False := by
  let R : Fin 4 → Fin 4 → Prop := fun v u => v ≠ u ∧ ∃ x y : Fin 4, x ≠ y ∧ x ≠ v ∧ x ≠ u ∧ y ≠ v ∧
    y ≠ u ∧ Bl lab prt D v x y
  have hcov : ∀ u, ∃ v, R v u := by
    intro u
    obtain ⟨a, b, c, hab, hac, hbc, hau, hbu, hcu⟩ := fin4_three u
    rcases L5 h a b c hab hbc hac (hall a b hab) (hall b c hbc) (hall c a (Ne.symm hac)) with h' | h' | h'
    · exact ⟨b, hbu, a, c, hac, hab, hau, hbc.symm, hcu, h'⟩
    · exact ⟨c, hcu, b, a, hab.symm, hbc, hbu, hac, hau, h'⟩
    · exact ⟨a, hau, c, b, hbc.symm, hac.symm, hcu, hab.symm, hbu, h'⟩
  have huniq : ∀ v u u', R v u → R v u' → u = u' := by
    intro v u u' ⟨hvu, x, y, hxy, hxv, hxu, hyv, hyu, hb⟩ ⟨hvu', x', y', hxy', hx'v, hx'u, hy'v, hy'u, hb'⟩
    by_contra hne
    rcases fin4_two_pairs v u u' x y x' y' hvu hvu' hne hxy hxv hxu hyv hyu hxy' hx'v hx'u hy'v hy'u with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1
      exact L8' h v x y y' hxv.symm hyv.symm hy'v.symm hxy hxy' h2 (hall v x hxv.symm) hb hb'
    · subst h1
      exact L8' h v x y x' hxv.symm hyv.symm hx'v.symm hxy hxy'.symm h2 (hall v x hxv.symm) hb (Bl_symm _ _ _ hb')
    · subst h1
      exact L8' h v y x y' hyv.symm hxv.symm hy'v.symm hxy.symm hxy' h2 (hall v y hyv.symm) (Bl_symm _ _ _ hb) hb'
    · subst h1
      exact L8' h v y x x' hyv.symm hxv.symm hx'v.symm hxy.symm hxy'.symm h2 (hall v y hyv.symm) (Bl_symm _ _ _ hb) (Bl_symm _ _ _ hb')
  choose f hf using hcov
  have hfinj : Function.Injective f := fun u u' huu => huniq (f u) u u' (hf u) (by rw [huu]; exact hf u')
  have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
  choose π hπ using hfsurj
  have hRπ : ∀ v, R v (π v) := fun v => by have := hf (π v); rw [hπ v] at this; exact this
  have hder : ∀ v, π v ≠ v := fun v => (hRπ v).1.symm
  have hinj : Function.Injective π := fun v v' hh => by rw [← hπ v, ← hπ v', hh]
  have hL6 : ∀ v, ¬ Cst lab prt D v (π v) (π v) ∧
      (M lab D v (π v)).card = ∑ t : Fin 4, if (t ≠ v ∧ t ≠ π v) then (M lab D v t).card else 0 := by
    intro v
    obtain ⟨hvu, x, y, hxy, hxv, hxu, hyv, hyu, hb⟩ := hRπ v
    obtain ⟨hnc, hcard⟩ := L6 h v x y (π v) hxv.symm hyv.symm hvu hxy hxu hyu
      (dg_pos_of_M v (π v) (hall v (π v) hvu)) (hall v (π v) hvu) hb
    refine ⟨hnc, ?_⟩
    have hsp : ∀ t : Fin 4, (t ≠ v ∧ t ≠ π v) ↔ (t = x ∨ t = y) :=
      fun t => fin4_split v (π v) x y t hvu hxy hxv hxu hyv hyu
    rw [hcard]
    have : (∑ t : Fin 4, if (t ≠ v ∧ t ≠ π v) then (M lab D v t).card else 0) =
        ∑ t : Fin 4, if (t = x ∨ t = y) then (M lab D v t).card else 0 :=
      Finset.sum_congr rfl (fun t _ => by simp only [hsp t])
    rw [this, ← Finset.sum_filter]
    have hfe : Finset.univ.filter (fun t : Fin 4 => t = x ∨ t = y) = {x, y} := by
      ext t; simp
    rw [hfe, Finset.sum_pair hxy]
  have h2 : ∀ v, π (π v) ≠ v := by
    intro v hv
    have hπv : π v ≠ v := hder v
    have n1 := (hL6 v).1
    have n2 := (hL6 (π v)).1
    rw [hv] at n2
    rcases L1' h v (π v) (Ne.symm hπv) with hc | hc
    · apply n2
      intro e he e' he'
      rw [M_symm] at he he'
      exact hc e he e' he'
    · exact n1 hc
  exact k4_arith (fun a b => (M lab D a b).card) (fun a b => by rw [M_symm])
    (fun a b hab => Finset.card_pos.mpr (hall a b hab)) π hder hinj h2 (fun v => (hL6 v).2)
theorem c4 (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E)
    (hl : Loopless lab D) (hadm : Adm lab prt D) (hn : 3 ≤ nA lab D) (hsf : SF lab prt D) :
    ∃ K ⊆ D, K.Nonempty ∧ K.card ≤ 3 ∧ ClassOK lab prt K := by
  by_contra hneg
  push Not at hneg
  have hctx : Ctx lab prt D := by
    refine ⟨hl, hadm, hsf, ?_, ?_⟩
    · intro e he e' he' hne hends
      by_contra hcon
      push Not at hcon
      apply hneg {e, e'} (by intro a ha; rcases Finset.mem_insert.mp ha with h' | h'
                             · rw [h']; exact he
                             · rw [Finset.mem_singleton.mp h']; exact he')
        ⟨e, by simp⟩ (by simp [Finset.card_pair hne])
      exact classOK_digon lab prt e e' hne hends hcon
    · intro a b c hab hbc hac e1 he1 e2 he2 e3 he3
      by_contra hcon
      push Not at hcon
      obtain ⟨p1, p2, p3⟩ := hcon
      have m1 := (mem_M _ _ _ _ _).mp he1
      have m2 := (mem_M _ _ _ _ _).mp he2
      have m3 := (mem_M _ _ _ _ _).mp he3
      apply hneg {e1, e2, e3} (by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact m1.1
          · exact m2.1
          · exact m3.1)
        ⟨e1, by simp⟩ (Finset.card_le_three)
      exact classOK_triangle lab prt a b c hab hbc hac e1 e2 e3 m1.2 m2.2 m3.2 p1 p2 p3
  obtain ⟨_, hall⟩ := adj_all hctx hn
  exact k4_final hctx hall
end C4
section C2
open Classical
structure Sp (E : Type) where
  lab : E → Fin 2 → Fin 4
  prt : E → Fin 2 → ℕ
  D : Finset E
  S : Finset (Fin 4)
  w : Fin 4
  F : ℕ
namespace Sp
variable {E : Type} (p : Sp E)
def si (e : E) : Fin 2 := if p.lab e 0 ∈ p.S then 0 else 1
def oi (e : E) : Fin 2 := if p.lab e 0 ∈ p.S then 1 else 0
noncomputable def X : Finset E := p.D.filter (fun e => Cross p.lab (↑p.S : Set (Fin 4)) e)
noncomputable def Dm : Finset E := p.D.filter (fun e => p.lab e 0 ∈ p.S ∧ p.lab e 1 ∈ p.S)
noncomputable def Do : Finset E := p.D.filter (fun e => p.lab e 0 ∉ p.S ∧ p.lab e 1 ∉ p.S)
noncomputable def A : Finset E :=
  p.X.filter (fun e => p.lab e (p.oi e) = p.w ∧ p.prt e (p.oi e) = p.F)
noncomputable def B1 : Finset E :=
  p.X.filter (fun e => p.lab e (p.oi e) = p.w ∧ p.prt e (p.oi e) ≠ p.F)
noncomputable def B2 : Finset E := p.X.filter (fun e => p.lab e (p.oi e) ≠ p.w)
noncomputable def D1 : Finset E := p.Dm ∪ p.X
noncomputable def lab1 : E → Fin 2 → Fin 4 := fun e i => if p.lab e i ∈ p.S then p.lab e i else p.w
noncomputable def prt1 : E → Fin 2 → ℕ :=
  fun e i => if p.lab e i ∈ p.S then p.prt e i else (if e ∈ p.A then 0 else 1)
noncomputable def D2 : Finset E := p.Do ∪ p.B2
noncomputable def lab2 : E → Fin 2 → Fin 4 :=
  fun e i => if e ∈ p.B2 ∧ p.lab e i ∈ p.S then p.w else p.lab e i
noncomputable def prt2 : E → Fin 2 → ℕ :=
  fun e i => if e ∈ p.B2 ∧ p.lab e i ∈ p.S then p.F else p.prt e i
structure Good : Prop where
  loop : Loopless p.lab p.D
  eul : Eul p.lab p.D
  adm : Adm p.lab p.prt p.D
  hS : p.S ⊆ act p.lab p.D
  hne : p.S.Nonempty
  hw : p.w ∈ act p.lab p.D
  hwS : p.w ∉ p.S
  h2 : 2 ≤ (act p.lab p.D \ p.S).card
  tight : Tight p.lab p.prt p.D (↑p.S : Set (Fin 4)) p.w p.F
variable {p}
lemma mem_X {e : E} : e ∈ p.X ↔ e ∈ p.D ∧ Cross p.lab (↑p.S : Set (Fin 4)) e := by
  unfold X; simp
lemma cross_iff {e : E} : Cross p.lab (↑p.S : Set (Fin 4)) e ↔ (p.lab e 0 ∈ p.S ↔ p.lab e 1 ∉ p.S) := by
  unfold Cross; simp
lemma X_si {e : E} (he : e ∈ p.X) : p.lab e (p.si e) ∈ p.S := by
  have := (mem_X.mp he).2
  rw [cross_iff] at this
  unfold si; by_cases h : p.lab e 0 ∈ p.S
  · simp [h]
  · simp only [h, if_false]
    by_contra h1
    exact h (this.mpr h1)
lemma X_oi {e : E} (he : e ∈ p.X) : p.lab e (p.oi e) ∉ p.S := by
  have := (mem_X.mp he).2
  rw [cross_iff] at this
  unfold oi; by_cases h : p.lab e 0 ∈ p.S
  · simp only [h, if_true]; exact this.mp h
  · simp [h]
lemma mem_A {e : E} : e ∈ p.A ↔ e ∈ p.X ∧ p.lab e (p.oi e) = p.w ∧ p.prt e (p.oi e) = p.F := by
  unfold A; simp
lemma mem_B1 {e : E} : e ∈ p.B1 ↔ e ∈ p.X ∧ p.lab e (p.oi e) = p.w ∧ p.prt e (p.oi e) ≠ p.F := by
  unfold B1; simp
lemma mem_B2 {e : E} : e ∈ p.B2 ↔ e ∈ p.X ∧ p.lab e (p.oi e) ≠ p.w := by
  unfold B2; simp
lemma mem_D1 {e : E} : e ∈ p.D1 ↔ e ∈ p.D ∧ (p.lab e 0 ∈ p.S ∨ p.lab e 1 ∈ p.S) := by
  unfold D1 Dm X Cross
  by_cases h0 : p.lab e 0 ∈ p.S <;> by_cases h1 : p.lab e 1 ∈ p.S <;> simp [h0, h1]
lemma mem_Do {e : E} : e ∈ p.Do ↔ e ∈ p.D ∧ (p.lab e 0 ∉ p.S ∧ p.lab e 1 ∉ p.S) := by
  unfold Do; simp
lemma mem_Dm {e : E} : e ∈ p.Dm ↔ e ∈ p.D ∧ (p.lab e 0 ∈ p.S ∧ p.lab e 1 ∈ p.S) := by
  unfold Dm; simp
lemma D1_sub : p.D1 ⊆ p.D := fun e he => (mem_D1.mp he).1
lemma X_sub : p.X ⊆ p.D := fun e he => (mem_X.mp he).1
lemma D2_sub : p.D2 ⊆ p.D := by
  intro e he
  unfold D2 at he
  rcases Finset.mem_union.mp he with h | h
  · exact (mem_Do.mp h).1
  · unfold B2 at h; exact X_sub (Finset.mem_filter.mp h).1
lemma B2_sub_X : p.B2 ⊆ p.X := Finset.filter_subset _ _
lemma A_sub_X : p.A ⊆ p.X := Finset.filter_subset _ _
lemma B1_sub_X : p.B1 ⊆ p.X := Finset.filter_subset _ _
lemma D_split (e : E) (he : e ∈ p.D) : e ∈ p.D1 ∨ e ∈ p.Do := by
  by_cases h0 : p.lab e 0 ∈ p.S <;> by_cases h1 : p.lab e 1 ∈ p.S
  · left; exact mem_D1.mpr ⟨he, Or.inl h0⟩
  · left; exact mem_D1.mpr ⟨he, Or.inl h0⟩
  · left; exact mem_D1.mpr ⟨he, Or.inr h1⟩
  · right; exact mem_Do.mpr ⟨he, h0, h1⟩
lemma D1_Do_disj : Disjoint p.D1 p.Do := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  have := mem_D1.mp h1; have := mem_Do.mp h2
  tauto
lemma X_cases {e : E} (he : e ∈ p.X) : e ∈ p.A ∨ e ∈ p.B1 ∨ e ∈ p.B2 := by
  unfold A B1 B2
  simp only [Finset.mem_filter]
  by_cases h1 : p.lab e (p.oi e) = p.w
  · by_cases h2 : p.prt e (p.oi e) = p.F
    · left; exact ⟨he, h1, h2⟩
    · right; left; exact ⟨he, h1, h2⟩
  · right; right; exact ⟨he, h1⟩
lemma A_B1_disj : Disjoint p.A p.B1 := by
  rw [Finset.disjoint_left]; intro e h1 h2
  unfold A B1 at *; simp only [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
lemma A_B2_disj : Disjoint p.A p.B2 := by
  rw [Finset.disjoint_left]; intro e h1 h2
  unfold A B2 at *; simp only [Finset.mem_filter] at h1 h2; exact h2.2 h1.2.1
lemma B1_B2_disj : Disjoint p.B1 p.B2 := by
  rw [Finset.disjoint_left]; intro e h1 h2
  unfold B1 B2 at *; simp only [Finset.mem_filter] at h1 h2; exact h2.2 h1.2.1
lemma X_card : p.X.card = p.A.card + p.B1.card + p.B2.card := by
  have : p.X = (p.A ∪ p.B1) ∪ p.B2 := by
    ext e; simp only [Finset.mem_union]
    constructor
    · intro he; rcases X_cases he with h | h | h <;> simp [h]
    · rintro ((h | h) | h)
      · exact A_sub_X h
      · exact B1_sub_X h
      · exact B2_sub_X h
  rw [this, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint A_B1_disj]
  rw [Finset.disjoint_union_left]; exact ⟨A_B2_disj, B1_B2_disj⟩
end Sp
end C2
section C2b
open Classical
namespace Sp
variable {E : Type} {p : Sp E}
lemma cut_eq_X : cutN p.lab p.D (↑p.S : Set (Fin 4)) = p.X.card := rfl
lemma pa_oi (hl : Loopless p.lab p.D) {e : E} (he : e ∈ p.D) :
    pa p.lab p.prt e (p.lab e (p.oi e)) = p.prt e (p.oi e) :=
  pa_eq p.lab p.prt e (hl e he) _ _ rfl
lemma pin_eq_A (hg : Good p) : pin p.lab p.prt p.D p.w p.F (↑p.S : Set (Fin 4)) = p.A.card := by
  unfold pin ec
  congr 1
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨he, hw, hpa, hc⟩
    have hX : e ∈ p.X := mem_X.mpr ⟨he, hc⟩
    have hwo : p.lab e (p.oi e) = p.w := by
      have hoi := X_oi hX
      simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hw
      have h0 := X_si hX
      unfold oi at hoi ⊢
      by_cases h : p.lab e 0 ∈ p.S
      · simp only [h, if_true] at hoi ⊢
        rcases hw with hw | hw
        · exact absurd (hw ▸ h) hg.hwS
        · exact hw.symm
      · simp only [h, if_false] at hoi ⊢
        rcases hw with hw | hw
        · exact hw.symm
        · exfalso
          have h1 : p.lab e 1 ∈ p.S := by
            have := (mem_X.mp hX).2; rw [cross_iff] at this; by_contra h1; exact h (this.mpr h1)
          exact hg.hwS (hw ▸ h1)
    refine mem_A.mpr ⟨hX, hwo, ?_⟩
    rw [← pa_oi hg.loop he, hwo]; exact hpa
  · intro he
    obtain ⟨hX, hwo, hF⟩ := mem_A.mp he
    have hD := (mem_X.mp hX).1
    refine ⟨hD, ?_, ?_, (mem_X.mp hX).2⟩
    · rw [← hwo]; exact mem_ends _ _ _
    · rw [← hwo, pa_oi hg.loop hD]; exact hF
lemma A_eq (hg : Good p) : p.A.card = p.B1.card + p.B2.card := by
  have h1 := hg.tight
  unfold Tight at h1
  rw [pin_eq_A hg, cut_eq_X, X_card] at h1
  omega
lemma lab1_def (e : E) (i : Fin 2) :
    p.lab1 e i = if p.lab e i ∈ p.S then p.lab e i else p.w := rfl
lemma loop1 (hg : Good p) : Loopless p.lab1 p.D1 := by
  intro e he
  obtain ⟨hD, hS⟩ := mem_D1.mp he
  have hl := hg.loop e hD
  simp only [lab1_def]
  by_cases h0 : p.lab e 0 ∈ p.S <;> by_cases h1 : p.lab e 1 ∈ p.S
  · simp [h0, h1, hl]
  · simp [h0, h1]; intro h; exact hg.hwS (h ▸ h0)
  · simp [h0, h1]; intro h; exact hg.hwS (h ▸ h1)
  · exfalso; tauto
lemma ends1_mem (hg : Good p) {e : E} (he : e ∈ p.D1) (x : Fin 4) :
    x ∈ ends p.lab1 e ↔ (x ∈ p.S ∧ x ∈ ends p.lab e) ∨ (x = p.w ∧ e ∈ p.X) := by
  obtain ⟨hD, hS⟩ := mem_D1.mp he
  have hXe : e ∈ p.X ↔ (p.lab e 0 ∈ p.S ↔ p.lab e 1 ∉ p.S) := by
    rw [mem_X, cross_iff]; simp [hD]
  unfold ends
  simp only [lab1_def, Finset.mem_insert, Finset.mem_singleton]
  by_cases h0 : p.lab e 0 ∈ p.S <;> by_cases h1 : p.lab e 1 ∈ p.S
  · simp only [h0, h1, if_true, hXe]
    constructor
    · rintro (h | h)
      · left; exact ⟨h ▸ h0, Or.inl h⟩
      · left; exact ⟨h ▸ h1, Or.inr h⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact h
      · exfalso; simp [h0, h1] at h
  · simp only [h0, h1, if_true, if_false, hXe]
    constructor
    · rintro (h | h)
      · left; exact ⟨h ▸ h0, Or.inl h⟩
      · right; exact ⟨h, by simp [h0, h1]⟩
    · rintro (⟨hxS, h | h⟩ | ⟨h, _⟩)
      · exact Or.inl h
      · exact absurd (h ▸ hxS) h1
      · exact Or.inr h
  · simp only [h0, h1, if_true, if_false, hXe]
    constructor
    · rintro (h | h)
      · right; exact ⟨h, by simp [h0, h1]⟩
      · left; exact ⟨h ▸ h1, Or.inr h⟩
    · rintro (⟨hxS, h | h⟩ | ⟨h, _⟩)
      · exact absurd (h ▸ hxS) h0
      · exact Or.inr h
      · exact Or.inl h
  · exfalso; tauto
lemma ends_idx {e : E} {x : Fin 4} (h : x ∈ ends p.lab e) : ∃ i : Fin 2, p.lab e i = x := by
  simp only [ends, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩
lemma pa1_S (hg : Good p) {e : E} (he : e ∈ p.D1) {x : Fin 4} (hx : x ∈ p.S) (hxe : x ∈ ends p.lab e) :
    pa p.lab1 p.prt1 e x = pa p.lab p.prt e x := by
  obtain ⟨i, hi⟩ := ends_idx hxe
  have hD := (mem_D1.mp he).1
  have h1 : p.lab1 e i = x := by rw [lab1_def, if_pos (by rw [hi]; exact hx), hi]
  rw [pa_eq p.lab1 p.prt1 e (loop1 hg e he) i x h1, pa_eq p.lab p.prt e (hg.loop e hD) i x hi]
  simp only [prt1, if_pos (show p.lab e i ∈ p.S by rw [hi]; exact hx)]
lemma pa1_w (hg : Good p) {e : E} (he : e ∈ p.X) :
    pa p.lab1 p.prt1 e p.w = if e ∈ p.A then 0 else 1 := by
  have hD1 : e ∈ p.D1 := by
    unfold D1; exact Finset.mem_union_right _ he
  have hn := X_oi he
  have h1 : p.lab1 e (p.oi e) = p.w := by rw [lab1_def, if_neg hn]
  rw [pa_eq p.lab1 p.prt1 e (loop1 hg e hD1) (p.oi e) p.w h1]
  simp only [prt1, if_neg hn]
lemma X_D1 {e : E} (he : e ∈ p.X) : e ∈ p.D1 := by unfold D1; exact Finset.mem_union_right _ he
lemma Do_noS {e : E} (he : e ∈ p.Do) {x : Fin 4} (hx : x ∈ ends p.lab e) : x ∉ p.S := by
  obtain ⟨_, h0, h1⟩ := mem_Do.mp he
  simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h <;> rw [h] <;> assumption
lemma sdiff_D1 {e : E} (he : e ∈ p.D \ p.D1) : e ∈ p.Do := by
  have he' := Finset.mem_sdiff.mp he
  rcases D_split _ he'.1 with h | h
  · exact absurd h he'.2
  · exact h
lemma dg1_S (hg : Good p) {x : Fin 4} (hx : x ∈ p.S) : dg p.lab1 p.D1 x = dg p.lab p.D x := by
  have hxw : x ≠ p.w := fun h => hg.hwS (h ▸ hx)
  unfold dg
  rw [ec_split p.D1 p.D D1_sub]
  have h0 : ec (p.D \ p.D1) (fun e => x ∈ ends p.lab e) = 0 := by
    apply ec_none
    intro e he hxe
    exact Do_noS (sdiff_D1 he) hxe hx
  rw [h0, add_zero]
  exact ec_congr _ _ _ (fun e he => by
    rw [ends1_mem hg he x]
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact h
      · exact absurd h hxw
    · intro h; exact Or.inl ⟨hx, h⟩)
lemma dg1_w (hg : Good p) : dg p.lab1 p.D1 p.w = p.X.card := by
  unfold dg
  have : ec p.D1 (fun e => p.w ∈ ends p.lab1 e) = ec p.D1 (fun e => e ∈ p.X) := by
    apply ec_congr
    intro e he
    rw [ends1_mem hg he]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact absurd h hg.hwS
      · exact h
    · intro h; exact Or.inr ⟨rfl, h⟩
  rw [this]
  unfold ec
  congr 1
  ext e; simp only [Finset.mem_filter]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨X_D1 h, h⟩
lemma dg1_other (hg : Good p) {x : Fin 4} (hx : x ∉ p.S) (hxw : x ≠ p.w) : dg p.lab1 p.D1 x = 0 := by
  unfold dg
  apply ec_none
  intro e he hxe
  rw [ends1_mem hg he] at hxe
  rcases hxe with ⟨h, _⟩ | ⟨h, _⟩
  · exact hx h
  · exact hxw h
lemma eul1 (hg : Good p) : Eul p.lab1 p.D1 := by
  intro x
  by_cases hx : x ∈ p.S
  · rw [dg1_S hg hx]; exact hg.eul x
  · by_cases hxw : x = p.w
    · subst hxw
      rw [dg1_w hg, ← cut_eq_X]
      exact cutN_even p.lab p.D hg.loop hg.eul _
    · rw [dg1_other hg hx hxw]; exact ⟨0, rfl⟩
lemma oi_of_w (hg : Good p) {e : E} (hX : e ∈ p.X) (hw : p.w ∈ ends p.lab e) :
    p.lab e (p.oi e) = p.w := by
  have hoi := X_oi hX
  simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hw
  have hc := (mem_X.mp hX).2
  rw [cross_iff] at hc
  unfold oi at hoi ⊢
  by_cases h : p.lab e 0 ∈ p.S
  · simp only [h, if_true] at hoi ⊢
    rcases hw with hw | hw
    · exact absurd (hw ▸ h) hg.hwS
    · exact hw.symm
  · simp only [h, if_false] at hoi ⊢
    rcases hw with hw | hw
    · exact hw.symm
    · exfalso
      have h1 : p.lab e 1 ∈ p.S := by by_contra h1; exact h (hc.mpr h1)
      exact hg.hwS (hw ▸ h1)
lemma X_wF (hg : Good p) {e : E} (hX : e ∈ p.X) :
    (p.w ∈ ends p.lab e ∧ pa p.lab p.prt e p.w = p.F) ↔ e ∈ p.A := by
  have hD := (mem_X.mp hX).1
  constructor
  · rintro ⟨hw, hpa⟩
    have hwo := oi_of_w hg hX hw
    refine mem_A.mpr ⟨hX, hwo, ?_⟩
    rw [← pa_oi hg.loop hD, hwo]; exact hpa
  · intro h
    obtain ⟨_, hwo, hF⟩ := mem_A.mp h
    refine ⟨by rw [← hwo]; exact mem_ends _ _ _, ?_⟩
    rw [← hwo, pa_oi hg.loop hD]; exact hF
def V1 (T : Set (Fin 4)) : Set (Fin 4) := {y | (if y ∈ p.S then y else p.w) ∈ T}
lemma cross1 (T : Set (Fin 4)) (e : E) : Cross p.lab1 T e ↔ Cross p.lab (p.V1 T) e := by
  unfold Cross V1 lab1
  simp only [Set.mem_setOf_eq]
lemma Do_not_cross (T : Set (Fin 4)) {e : E} (he : e ∈ p.Do) : ¬ Cross p.lab (p.V1 T) e := by
  obtain ⟨_, h0, h1⟩ := mem_Do.mp he
  unfold Cross V1
  simp only [Set.mem_setOf_eq, if_neg h0, if_neg h1]
  tauto
lemma cutN1 (T : Set (Fin 4)) : cutN p.lab1 p.D1 T = cutN p.lab p.D (p.V1 T) := by
  unfold cutN
  rw [ec_split p.D1 p.D D1_sub, ec_none (p.D \ p.D1) _ (fun e he => Do_not_cross T (sdiff_D1 he)), add_zero]
  exact ec_congr _ _ _ (fun e _ => cross1 T e)
lemma pin1_S (hg : Good p) {x : Fin 4} (hx : x ∈ p.S) (F' : ℕ) (T : Set (Fin 4)) :
    pin p.lab1 p.prt1 p.D1 x F' T = pin p.lab p.prt p.D x F' (p.V1 T) := by
  have hxw : x ≠ p.w := fun h => hg.hwS (h ▸ hx)
  unfold pin
  rw [ec_split p.D1 p.D D1_sub (fun e => x ∈ ends p.lab e ∧ pa p.lab p.prt e x = F' ∧
    Cross p.lab (p.V1 T) e)]
  rw [ec_none (p.D \ p.D1) _ (fun e he h => Do_noS (sdiff_D1 he) h.1 hx), add_zero]
  apply ec_congr
  intro e he
  rw [ends1_mem hg he x]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases h1 with ⟨_, h1⟩ | ⟨h, _⟩
    · refine ⟨h1, ?_, (cross1 T e).mp h3⟩
      rw [← pa1_S hg he hx h1]; exact h2
    · exact absurd h hxw
  · rintro ⟨h1, h2, h3⟩
    refine ⟨Or.inl ⟨hx, h1⟩, ?_, (cross1 T e).mpr h3⟩
    rw [pa1_S hg he hx h1]; exact h2
lemma pin_orig_w (hg : Good p) (T : Set (Fin 4)) :
    pin p.lab p.prt p.D p.w p.F (p.V1 T) = ec p.D (fun e => e ∈ p.A ∧ Cross p.lab (p.V1 T) e) := by
  unfold pin
  apply ec_congr
  intro e he
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases D_split e he with hd | hd
    · rcases (Finset.mem_union.mp (show e ∈ p.Dm ∪ p.X from hd)) with hm | hX
      · exfalso
        obtain ⟨_, _, h1'⟩ := mem_Dm.mp hm
        have := (by simp only [ends, Finset.mem_insert, Finset.mem_singleton] at h1
                    rcases h1 with h | h
                    · rw [h]; exact (mem_Dm.mp hm).2.1
                    · rw [h]; exact h1' : p.w ∈ p.S)
        exact hg.hwS this
      · exact ⟨(X_wF hg hX).mp ⟨h1, h2⟩, h3⟩
    · exact absurd h3 (Do_not_cross T hd)
  · rintro ⟨h1, h3⟩
    have hX := A_sub_X h1
    obtain ⟨a, b⟩ := (X_wF hg hX).mpr h1
    exact ⟨a, b, h3⟩
lemma pin1_w0 (hg : Good p) (T : Set (Fin 4)) :
    pin p.lab1 p.prt1 p.D1 p.w 0 T = pin p.lab p.prt p.D p.w p.F (p.V1 T) := by
  rw [pin_orig_w hg T]
  unfold pin
  rw [ec_split p.D1 p.D D1_sub (fun e => e ∈ p.A ∧ Cross p.lab (p.V1 T) e)]
  rw [ec_none (p.D \ p.D1) _ (fun e he h => by
    have := Do_not_cross T (sdiff_D1 he); exact this h.2), add_zero]
  apply ec_congr
  intro e he
  rw [ends1_mem hg he p.w]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hX : e ∈ p.X := by
      rcases h1 with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h hg.hwS
      · exact h
    rw [pa1_w hg hX] at h2
    refine ⟨?_, (cross1 T e).mp h3⟩
    by_contra hA; simp [hA] at h2
  · rintro ⟨h1, h3⟩
    have hX := A_sub_X h1
    refine ⟨Or.inr ⟨rfl, hX⟩, ?_, (cross1 T e).mpr h3⟩
    rw [pa1_w hg hX]; simp [h1]
lemma pa1_w01 (hg : Good p) {e : E} (he : e ∈ p.X) : pa p.lab1 p.prt1 e p.w = 0 ∨ pa p.lab1 p.prt1 e p.w = 1 := by
  rw [pa1_w hg he]; split_ifs <;> simp
lemma adm1 (hg : Good p) : Adm p.lab1 p.prt1 p.D1 := by
  intro T x F'
  rw [cutN1]
  by_cases hx : x ∈ p.S
  · rw [pin1_S hg hx]; exact hg.adm _ x F'
  by_cases hxw : x = p.w
  · subst hxw
    by_cases h0 : F' = 0
    · subst h0
      rw [pin1_w0 hg]; exact hg.adm _ _ _
    · by_cases h1 : F' = 1
      · subst h1
        have hA1 : ∀ e ∈ p.D1, (p.w ∈ ends p.lab1 e ∧ pa p.lab1 p.prt1 e p.w = 0) ↔ e ∈ p.A := by
          intro e he
          rw [ends1_mem hg he p.w]
          constructor
          · rintro ⟨h1, h2⟩
            have hX : e ∈ p.X := by
              rcases h1 with ⟨h, _⟩ | ⟨_, h⟩
              · exact absurd h hg.hwS
              · exact h
            rw [pa1_w hg hX] at h2
            by_contra hA; simp [hA] at h2
          · intro h
            have hX := A_sub_X h
            exact ⟨Or.inr ⟨rfl, hX⟩, by rw [pa1_w hg hX]; simp [h]⟩
        have hhalf : 2 * ec p.D1 (fun e => p.w ∈ ends p.lab1 e ∧ pa p.lab1 p.prt1 e p.w = 0) =
            dg p.lab1 p.D1 p.w := by
          rw [dg1_w hg, ec_congr p.D1 _ (fun e => e ∈ p.A) hA1, X_card, A_eq hg]
          have : ec p.D1 (fun e => e ∈ p.A) = p.A.card := by
            unfold ec
            congr 1
            ext e; simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨X_D1 (A_sub_X h), h⟩⟩
          rw [this, A_eq hg]; omega
        have hadm0 : ∀ T' : Set (Fin 4), 2 * pin p.lab1 p.prt1 p.D1 p.w 0 T' ≤ cutN p.lab1 p.D1 T' := by
          intro T'; rw [cutN1, pin1_w0 hg]; exact hg.adm _ _ _
        have hc := c1d p.lab1 p.prt1 p.D1 (loop1 hg) p.w 0 hadm0 hhalf T
        have hpin1 : pin p.lab1 p.prt1 p.D1 p.w 1 T =
            ec p.D1 (fun e => p.w ∈ ends p.lab1 e ∧ pa p.lab1 p.prt1 e p.w ≠ 0 ∧ Cross p.lab1 T e) := by
          unfold pin
          apply ec_congr
          intro e he
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩
          · rintro ⟨h1, h2, h3⟩
            have hX : e ∈ p.X := by
              rw [ends1_mem hg he] at h1
              rcases h1 with ⟨h, _⟩ | ⟨_, h⟩
              · exact absurd h hg.hwS
              · exact h
            rcases pa1_w01 hg hX with h | h
            · exact absurd h h2
            · exact ⟨h1, h, h3⟩
        rw [hpin1, ← cutN1]; exact hc
      · have : pin p.lab1 p.prt1 p.D1 p.w F' T = 0 := by
          unfold pin
          apply ec_none
          rintro e he ⟨h1, h2, _⟩
          have hX : e ∈ p.X := by
            rw [ends1_mem hg he] at h1
            rcases h1 with ⟨h, _⟩ | ⟨_, h⟩
            · exact absurd h hg.hwS
            · exact h
          rcases pa1_w01 hg hX with h | h <;> omega
        rw [this]; omega
  · have : pin p.lab1 p.prt1 p.D1 x F' T = 0 := by
      unfold pin
      apply ec_none
      rintro e he ⟨h1, _⟩
      rw [ends1_mem hg he] at h1
      rcases h1 with ⟨h, _⟩ | ⟨h, _⟩
      · exact hx h
      · exact hxw h
    rw [this]; omega
end Sp
end C2b
section C2c
open Classical
namespace Sp
variable {E : Type} {p : Sp E}
lemma Do_not_X {e : E} (he : e ∈ p.Do) : e ∉ p.X := by
  intro hX
  have := X_si hX
  have := X_oi hX
  obtain ⟨_, h0, h1⟩ := mem_Do.mp he
  have hs := X_si hX
  unfold si at hs
  by_cases h : p.lab e 0 ∈ p.S
  · exact h0 h
  · simp only [h, if_false] at hs; exact h1 hs
lemma mem_D2 {e : E} : e ∈ p.D2 ↔ e ∈ p.Do ∨ e ∈ p.B2 := by
  unfold D2; simp
lemma D_sdiff_D1 : p.D \ p.D1 = p.Do := by
  ext e
  constructor
  · intro he; exact sdiff_D1 he
  · intro he
    refine Finset.mem_sdiff.mpr ⟨(mem_Do.mp he).1, fun h1 => ?_⟩
    obtain ⟨_, h0, h1'⟩ := mem_Do.mp he
    have := (mem_D1.mp h1).2
    tauto
lemma lab2_Do {e : E} (he : e ∈ p.Do) (i : Fin 2) : p.lab2 e i = p.lab e i ∧ p.prt2 e i = p.prt e i := by
  have hnB : e ∉ p.B2 := fun h => Do_not_X he (B2_sub_X h)
  unfold lab2 prt2
  simp [hnB]
lemma lab2_B2 {e : E} (he : e ∈ p.B2) (i : Fin 2) :
    p.lab2 e i = (if p.lab e i ∈ p.S then p.w else p.lab e i) ∧
    p.prt2 e i = (if p.lab e i ∈ p.S then p.F else p.prt e i) := by
  unfold lab2 prt2
  simp [he]
lemma lab2_contr {e : E} (he : e ∈ p.D2) (i : Fin 2) :
    p.lab2 e i = (if p.lab e i ∈ p.S then p.w else p.lab e i) := by
  rcases mem_D2.mp he with h | h
  · obtain ⟨_, h0, h1⟩ := mem_Do.mp h
    rw [(lab2_Do h i).1]
    fin_cases i
    · simp [h0]
    · simp [h1]
  · exact (lab2_B2 h i).1
lemma B2_w_ne {e : E} (he : e ∈ p.B2) : p.lab e (p.oi e) ≠ p.w := (mem_B2.mp he).2
lemma loop2 (hg : Good p) : Loopless p.lab2 p.D2 := by
  intro e he
  rcases mem_D2.mp he with h | h
  · rw [(lab2_Do h 0).1, (lab2_Do h 1).1]; exact hg.loop e (mem_Do.mp h).1
  · have hX := B2_sub_X h
    have hne := B2_w_ne h
    have hoi := X_oi hX
    rw [(lab2_B2 h 0).1, (lab2_B2 h 1).1]
    unfold oi at hne hoi
    by_cases h0 : p.lab e 0 ∈ p.S
    · simp only [h0, if_true] at hne hoi ⊢
      have h1 : p.lab e 1 ∉ p.S := hoi
      simp [h1]; exact fun h' => hne h'.symm
    · simp only [h0, if_false] at hne hoi ⊢
      have h1 : p.lab e 1 ∈ p.S := by
        have hc := (mem_X.mp hX).2; rw [cross_iff] at hc; by_contra h1; exact h0 (hc.mpr h1)
      simp [h1, h0]; exact hne
lemma ends2_B2 {e : E} (he : e ∈ p.B2) : ends p.lab2 e = {p.w, p.lab e (p.oi e)} := by
  have hX := B2_sub_X he
  have hoi := X_oi hX
  have hc := (mem_X.mp hX).2
  rw [cross_iff] at hc
  unfold ends
  rw [(lab2_B2 he 0).1, (lab2_B2 he 1).1]
  unfold oi at hoi ⊢
  by_cases h0 : p.lab e 0 ∈ p.S
  · simp only [h0, if_true] at hoi ⊢
    simp [h0, hoi]
  · simp only [h0, if_false] at hoi ⊢
    have h1 : p.lab e 1 ∈ p.S := by by_contra h1; exact h0 (hc.mpr h1)
    simp [h0, h1]; exact Finset.pair_comm _ _
lemma ends2_mem {e : E} (he : e ∈ p.D2) (x : Fin 4) :
    x ∈ ends p.lab2 e ↔ (e ∈ p.Do ∧ x ∈ ends p.lab e) ∨ (e ∈ p.B2 ∧ (x = p.w ∨ x = p.lab e (p.oi e))) := by
  rcases mem_D2.mp he with h | h
  · have hnB : e ∉ p.B2 := fun h' => Do_not_X h (B2_sub_X h')
    unfold ends
    rw [(lab2_Do h 0).1, (lab2_Do h 1).1]
    simp [h, hnB, ends]
  · have hnDo : e ∉ p.Do := fun h' => Do_not_X h' (B2_sub_X h)
    rw [ends2_B2 h]
    simp [h, hnDo]
lemma pa2_Do {e : E} (he : e ∈ p.Do) (x : Fin 4) : pa p.lab2 p.prt2 e x = pa p.lab p.prt e x := by
  unfold pa
  rw [(lab2_Do he 0).1, (lab2_Do he 0).2, (lab2_Do he 1).2]
lemma pa2_w (hg : Good p) {e : E} (he : e ∈ p.B2) : pa p.lab2 p.prt2 e p.w = p.F := by
  have hD2 : e ∈ p.D2 := mem_D2.mpr (Or.inr he)
  have hX := B2_sub_X he
  have hoi := X_oi hX
  have hsi := X_si hX
  have hc := (mem_X.mp hX).2
  rw [cross_iff] at hc
  unfold pa
  rw [(lab2_B2 he 0).1, (lab2_B2 he 0).2, (lab2_B2 he 1).2]
  unfold oi at hoi
  by_cases h0 : p.lab e 0 ∈ p.S
  · simp [h0]
  · have h1 : p.lab e 1 ∈ p.S := by by_contra h1; exact h0 (hc.mpr h1)
    have hne := B2_w_ne he
    unfold oi at hne
    simp only [h0, if_false] at hne
    simp [h0, h1, hne]
lemma pa2_o (hg : Good p) {e : E} (he : e ∈ p.B2) :
    pa p.lab2 p.prt2 e (p.lab e (p.oi e)) = pa p.lab p.prt e (p.lab e (p.oi e)) := by
  have hX := B2_sub_X he
  have hD := (mem_X.mp hX).1
  have hD2 : e ∈ p.D2 := mem_D2.mpr (Or.inr he)
  have hoi := X_oi hX
  have hlo : p.lab2 e (p.oi e) = p.lab e (p.oi e) := by
    rw [(lab2_B2 he _).1, if_neg hoi]
  rw [pa_eq p.lab2 p.prt2 e (loop2 hg e hD2) (p.oi e) _ hlo, pa_oi hg.loop hD]
  rw [(lab2_B2 he _).2, if_neg hoi]
lemma ec_X (P : E → Prop) : ec p.X P = ec p.A P + ec p.B1 P + ec p.B2 P := by
  have : p.X = (p.A ∪ p.B1) ∪ p.B2 := by
    ext e; simp only [Finset.mem_union]
    constructor
    · intro he; rcases X_cases he with h | h | h <;> simp [h]
    · rintro ((h | h) | h)
      · exact A_sub_X h
      · exact B1_sub_X h
      · exact B2_sub_X h
  rw [this, ec_union_disjoint _ _ _ (by
    rw [Finset.disjoint_union_left]; exact ⟨A_B2_disj, B1_B2_disj⟩),
    ec_union_disjoint _ _ _ A_B1_disj]
lemma Dm_X_disj : Disjoint p.Dm p.X := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  obtain ⟨_, a, b⟩ := mem_Dm.mp h1
  have hc := (mem_X.mp h2).2
  rw [cross_iff] at hc
  exact (hc.mp a) b
lemma ec_decomp (P : E → Prop) :
    ec p.D P = ec p.Do P + ec p.Dm P + ec p.A P + ec p.B1 P + ec p.B2 P := by
  rw [ec_split p.D1 p.D D1_sub, D_sdiff_D1]
  have : p.D1 = p.Dm ∪ p.X := rfl
  rw [this, ec_union_disjoint _ _ _ Dm_X_disj, ec_X]
  ring
lemma X_ends_mem {e : E} (he : e ∈ p.X) {x : Fin 4} (hx : x ∉ p.S) :
    x ∈ ends p.lab e ↔ x = p.lab e (p.oi e) := by
  have hc := (mem_X.mp he).2
  rw [cross_iff] at hc
  unfold ends oi
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h0 : p.lab e 0 ∈ p.S
  · simp only [h0, if_true]
    constructor
    · rintro (h | h)
      · exact absurd (h ▸ h0) hx
      · exact h
    · intro h; exact Or.inr h
  · simp only [h0, if_false]
    have h1 : p.lab e 1 ∈ p.S := by by_contra h1; exact h0 (hc.mpr h1)
    constructor
    · rintro (h | h)
      · exact h
      · exact absurd (h ▸ h1) hx
    · intro h; exact Or.inl h
lemma dg2_S (hg : Good p) {x : Fin 4} (hx : x ∈ p.S) : dg p.lab2 p.D2 x = 0 := by
  unfold dg
  apply ec_none
  intro e he hxe
  rw [ends2_mem he] at hxe
  rcases hxe with ⟨h, h'⟩ | ⟨h, h' | h'⟩
  · exact Do_noS h h' hx
  · exact hg.hwS (h' ▸ hx)
  · exact X_oi (B2_sub_X h) (h' ▸ hx)
lemma dg_orig_decomp (x : Fin 4) :
    dg p.lab p.D x = ec p.Do (fun e => x ∈ ends p.lab e) + ec p.Dm (fun e => x ∈ ends p.lab e) +
      ec p.A (fun e => x ∈ ends p.lab e) + ec p.B1 (fun e => x ∈ ends p.lab e) +
      ec p.B2 (fun e => x ∈ ends p.lab e) := ec_decomp _
lemma dg2_decomp (x : Fin 4) :
    dg p.lab2 p.D2 x = ec p.Do (fun e => x ∈ ends p.lab2 e) + ec p.B2 (fun e => x ∈ ends p.lab2 e) := by
  unfold dg
  have : p.D2 = p.Do ∪ p.B2 := rfl
  rw [this, ec_union_disjoint]
  rw [Finset.disjoint_left]
  intro e h1 h2
  exact Do_not_X h1 (B2_sub_X h2)
lemma dg2_other (hg : Good p) {x : Fin 4} (hx : x ∉ p.S) (hxw : x ≠ p.w) :
    dg p.lab2 p.D2 x = dg p.lab p.D x := by
  rw [dg2_decomp, dg_orig_decomp]
  have e1 : ec p.Do (fun e => x ∈ ends p.lab2 e) = ec p.Do (fun e => x ∈ ends p.lab e) :=
    ec_congr _ _ _ (fun e he => by
      rw [ends2_mem (mem_D2.mpr (Or.inl he))]
      have := Do_not_X he
      have hnB : e ∉ p.B2 := fun h => this (B2_sub_X h)
      simp [he, hnB])
  have e2 : ec p.B2 (fun e => x ∈ ends p.lab2 e) = ec p.B2 (fun e => x ∈ ends p.lab e) :=
    ec_congr _ _ _ (fun e he => by
      rw [ends2_mem (mem_D2.mpr (Or.inr he)), X_ends_mem (B2_sub_X he) hx]
      have hnDo : e ∉ p.Do := fun h => Do_not_X h (B2_sub_X he)
      simp [he, hnDo, hxw])
  have e3 : ec p.Dm (fun e => x ∈ ends p.lab e) = 0 := ec_none _ _ (fun e he hxe => by
    obtain ⟨_, a, b⟩ := mem_Dm.mp he
    simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hxe
    rcases hxe with h | h
    · exact hx (h ▸ a)
    · exact hx (h ▸ b))
  have e4 : ec p.A (fun e => x ∈ ends p.lab e) = 0 := ec_none _ _ (fun e he hxe => by
    obtain ⟨hX, hwo, _⟩ := mem_A.mp he
    rw [X_ends_mem hX hx] at hxe
    exact hxw (hxe.trans hwo))
  have e5 : ec p.B1 (fun e => x ∈ ends p.lab e) = 0 := ec_none _ _ (fun e he hxe => by
    obtain ⟨hX, hwo, _⟩ := mem_B1.mp he
    rw [X_ends_mem hX hx] at hxe
    exact hxw (hxe.trans hwo))
  rw [e1, e2, e3, e4, e5]; ring
lemma dg2_Do (x : Fin 4) : ec p.Do (fun e => x ∈ ends p.lab2 e) = ec p.Do (fun e => x ∈ ends p.lab e) :=
  ec_congr _ _ _ (fun e he => by
    rw [ends2_mem (mem_D2.mpr (Or.inl he))]
    have hnB : e ∉ p.B2 := fun h => Do_not_X he (B2_sub_X h)
    simp [he, hnB])
lemma dg_w_rel (hg : Good p) :
    dg p.lab p.D p.w = dg p.lab2 p.D2 p.w + 2 * p.B1.card := by
  rw [dg2_decomp, dg_orig_decomp, dg2_Do]
  have e3 : ec p.Dm (fun e => p.w ∈ ends p.lab e) = 0 := ec_none _ _ (fun e he hxe => by
    obtain ⟨_, a, b⟩ := mem_Dm.mp he
    simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hxe
    rcases hxe with h | h
    · exact hg.hwS (h ▸ a)
    · exact hg.hwS (h ▸ b))
  have e4 : ec p.A (fun e => p.w ∈ ends p.lab e) = p.A.card := ec_all _ _ (fun e he => by
    obtain ⟨_, hwo, _⟩ := mem_A.mp he
    rw [← hwo]; exact mem_ends _ _ _)
  have e5 : ec p.B1 (fun e => p.w ∈ ends p.lab e) = p.B1.card := ec_all _ _ (fun e he => by
    obtain ⟨_, hwo, _⟩ := mem_B1.mp he
    rw [← hwo]; exact mem_ends _ _ _)
  have e6 : ec p.B2 (fun e => p.w ∈ ends p.lab e) = 0 := ec_none _ _ (fun e he hxe => by
    rw [X_ends_mem (B2_sub_X he) hg.hwS] at hxe
    exact B2_w_ne he hxe.symm)
  have e7 : ec p.B2 (fun e => p.w ∈ ends p.lab2 e) = p.B2.card := ec_all _ _ (fun e he => by
    rw [ends2_B2 he]; simp)
  rw [e3, e4, e5, e6, e7, A_eq hg]; ring
lemma eul2 (hg : Good p) : Eul p.lab2 p.D2 := by
  intro x
  by_cases hx : x ∈ p.S
  · rw [dg2_S hg hx]; exact ⟨0, rfl⟩
  · by_cases hxw : x = p.w
    · rw [hxw]
      have h1 := hg.eul p.w
      rw [dg_w_rel hg] at h1
      exact (Nat.even_add.mp h1).mpr (even_two_mul _)
    · rw [dg2_other hg hx hxw]; exact hg.eul x
def V2 (T : Set (Fin 4)) : Set (Fin 4) := {y | (if y ∈ p.S then p.w else y) ∈ T}
lemma cross2 (T : Set (Fin 4)) {e : E} (he : e ∈ p.D2) : Cross p.lab2 T e ↔ Cross p.lab (p.V2 T) e := by
  unfold Cross V2
  rw [lab2_contr he 0, lab2_contr he 1]
  simp only [Set.mem_setOf_eq]
lemma sdiff_D2 {e : E} (he : e ∈ p.D \ p.D2) : e ∈ p.Dm ∨ e ∈ p.A ∨ e ∈ p.B1 := by
  have he' := Finset.mem_sdiff.mp he
  rcases D_split e he'.1 with h | h
  · rcases Finset.mem_union.mp (show e ∈ p.Dm ∪ p.X from h) with h' | h'
    · exact Or.inl h'
    · rcases X_cases h' with h'' | h'' | h''
      · exact Or.inr (Or.inl h'')
      · exact Or.inr (Or.inr h'')
      · exact absurd (mem_D2.mpr (Or.inr h'')) he'.2
  · exact absurd (mem_D2.mpr (Or.inl h)) he'.2
lemma not_cross_V2 (T : Set (Fin 4)) {e : E} (he : e ∈ p.Dm ∨ e ∈ p.A ∨ e ∈ p.B1) (hg : Good p) :
    ¬ Cross p.lab (p.V2 T) e := by
  unfold Cross V2
  simp only [Set.mem_setOf_eq]
  rcases he with h | h | h
  · obtain ⟨_, a, b⟩ := mem_Dm.mp h
    simp [a, b]
  · obtain ⟨hX, hwo, _⟩ := mem_A.mp h
    have hs := X_si hX
    have hc := (mem_X.mp hX).2
    rw [cross_iff] at hc
    unfold oi at hwo
    unfold si at hs
    by_cases h0 : p.lab e 0 ∈ p.S
    · simp only [h0, if_true] at hwo hs
      simp [h0, hwo, hg.hwS]
    · simp only [h0, if_false] at hwo hs
      simp [h0, hwo, hs, hg.hwS]
  · obtain ⟨hX, hwo, _⟩ := mem_B1.mp h
    have hs := X_si hX
    have hc := (mem_X.mp hX).2
    rw [cross_iff] at hc
    unfold oi at hwo
    unfold si at hs
    by_cases h0 : p.lab e 0 ∈ p.S
    · simp only [h0, if_true] at hwo hs
      simp [h0, hwo, hg.hwS]
    · simp only [h0, if_false] at hwo hs
      simp [h0, hwo, hs, hg.hwS]
lemma cutN2 (hg : Good p) (T : Set (Fin 4)) : cutN p.lab2 p.D2 T = cutN p.lab p.D (p.V2 T) := by
  unfold cutN
  rw [ec_split p.D2 p.D D2_sub, ec_none (p.D \ p.D2) _ (fun e he h => not_cross_V2 T (sdiff_D2 he) hg h),
    add_zero]
  exact ec_congr _ _ _ (fun e he => cross2 T he)
lemma pin2_le (hg : Good p) {x : Fin 4} (hx : x ∉ p.S) (F' : ℕ) (hxF : x ≠ p.w ∨ F' ≠ p.F)
    (T : Set (Fin 4)) : pin p.lab2 p.prt2 p.D2 x F' T ≤ pin p.lab p.prt p.D x F' (p.V2 T) := by
  unfold pin
  refine le_trans (ec_mono_pred _ _ (fun e => x ∈ ends p.lab e ∧ pa p.lab p.prt e x = F' ∧
    Cross p.lab (p.V2 T) e) (fun e he ⟨h1, h2, h3⟩ => ?_)) (ec_mono _ _ D2_sub _)
  rw [ends2_mem he] at h1
  rcases h1 with ⟨hDo, h1⟩ | ⟨hB, h1⟩
  · rw [pa2_Do hDo] at h2
    exact ⟨h1, h2, (cross2 T he).mp h3⟩
  · rcases h1 with h1 | h1
    · exfalso
      rw [h1, pa2_w hg hB] at h2
      rcases hxF with h | h
      · exact h h1
      · exact h h2.symm
    · refine ⟨?_, ?_, (cross2 T he).mp h3⟩
      · rw [X_ends_mem (B2_sub_X hB) hx]; exact h1
      · rw [h1, pa2_o hg hB] at h2
        rw [h1]; exact h2
lemma cross_X_U (hg : Good p) (U : Set (Fin 4)) (hU : ∀ y ∈ p.S, y ∉ U) {e : E} (he : e ∈ p.X) :
    Cross p.lab U e ↔ p.lab e (p.oi e) ∈ U := by
  have hs := X_si he
  have hc := (mem_X.mp he).2
  rw [cross_iff] at hc
  unfold Cross oi
  unfold si at hs
  by_cases h0 : p.lab e 0 ∈ p.S
  · simp only [h0, if_true] at hs ⊢
    have h1 : p.lab e 1 ∉ p.S := hc.mp h0
    simp [hU _ h0]
  · simp only [h0, if_false] at hs ⊢
    have h1 : p.lab e 1 ∈ p.S := hs
    simp [hU _ h1]
lemma cross2_B2 (U : Set (Fin 4)) (hwU : p.w ∈ U) {e : E} (he : e ∈ p.B2) :
    Cross p.lab2 U e ↔ p.lab e (p.oi e) ∉ U := by
  have hX := B2_sub_X he
  have hoi := X_oi hX
  have hs := X_si hX
  have hc := (mem_X.mp hX).2
  rw [cross_iff] at hc
  unfold Cross
  rw [(lab2_B2 he 0).1, (lab2_B2 he 1).1]
  unfold oi at hoi ⊢
  unfold si at hs
  by_cases h0 : p.lab e 0 ∈ p.S
  · simp only [h0, if_true] at hoi ⊢
    simp [h0, hoi, hwU]
  · simp only [h0, if_false] at hoi ⊢
    simp only [h0, if_false] at hs
    simp [h0, hs, hwU]
lemma core (hg : Good p) (U : Set (Fin 4)) (hU : ∀ y ∈ p.S, y ∉ U) (hwU : p.w ∈ U) :
    2 * pin p.lab2 p.prt2 p.D2 p.w p.F U ≤ cutN p.lab2 p.D2 U := by
  have hadm := hg.adm U p.w p.F
  have hDo2 : p.D2 = p.Do ∪ p.B2 := rfl
  have hdisj : Disjoint p.Do p.B2 := by
    rw [Finset.disjoint_left]; intro e h1 h2; exact Do_not_X h1 (B2_sub_X h2)
  have hc2 : cutN p.lab2 p.D2 U = ec p.Do (fun e => Cross p.lab U e) +
      ec p.B2 (fun e => p.lab e (p.oi e) ∉ U) := by
    unfold cutN
    rw [hDo2, ec_union_disjoint _ _ _ hdisj]
    congr 1
    · exact ec_congr _ _ _ (fun e he => by
        unfold Cross; rw [(lab2_Do he 0).1, (lab2_Do he 1).1])
    · exact ec_congr _ _ _ (fun e he => cross2_B2 U hwU he)
  have hp2 : pin p.lab2 p.prt2 p.D2 p.w p.F U =
      ec p.Do (fun e => p.w ∈ ends p.lab e ∧ pa p.lab p.prt e p.w = p.F ∧ Cross p.lab U e) +
      ec p.B2 (fun e => p.lab e (p.oi e) ∉ U) := by
    unfold pin
    rw [hDo2, ec_union_disjoint _ _ _ hdisj]
    congr 1
    · exact ec_congr _ _ _ (fun e he => by
        have h1 : ends p.lab2 e = ends p.lab e := by
          unfold ends; rw [(lab2_Do he 0).1, (lab2_Do he 1).1]
        have h3 : Cross p.lab2 U e ↔ Cross p.lab U e := by
          unfold Cross; rw [(lab2_Do he 0).1, (lab2_Do he 1).1]
        rw [h1, pa2_Do he, h3])
    · exact ec_congr _ _ _ (fun e he => by
        rw [ends2_B2 he, pa2_w hg he, cross2_B2 U hwU he]
        simp)
  have hco : cutN p.lab p.D U = ec p.Do (fun e => Cross p.lab U e) + p.A.card + p.B1.card +
      ec p.B2 (fun e => p.lab e (p.oi e) ∈ U) := by
    unfold cutN
    rw [ec_decomp]
    have e2 : ec p.Dm (fun e => Cross p.lab U e) = 0 := ec_none _ _ (fun e he hc => by
      obtain ⟨_, a, b⟩ := mem_Dm.mp he
      unfold Cross at hc
      exact (by simpa [hU _ a, hU _ b] using hc))
    have e3 : ec p.A (fun e => Cross p.lab U e) = p.A.card := ec_all _ _ (fun e he => by
      obtain ⟨hX, hwo, _⟩ := mem_A.mp he
      rw [cross_X_U hg U hU hX, hwo]; exact hwU)
    have e4 : ec p.B1 (fun e => Cross p.lab U e) = p.B1.card := ec_all _ _ (fun e he => by
      obtain ⟨hX, hwo, _⟩ := mem_B1.mp he
      rw [cross_X_U hg U hU hX, hwo]; exact hwU)
    have e5 : ec p.B2 (fun e => Cross p.lab U e) = ec p.B2 (fun e => p.lab e (p.oi e) ∈ U) :=
      ec_congr _ _ _ (fun e he => cross_X_U hg U hU (B2_sub_X he))
    rw [e2, e3, e4, e5]; ring
  have hpo : pin p.lab p.prt p.D p.w p.F U =
      ec p.Do (fun e => p.w ∈ ends p.lab e ∧ pa p.lab p.prt e p.w = p.F ∧ Cross p.lab U e) + p.A.card := by
    unfold pin
    rw [ec_decomp]
    have e2 : ec p.Dm (fun e => p.w ∈ ends p.lab e ∧ pa p.lab p.prt e p.w = p.F ∧ Cross p.lab U e) = 0 :=
      ec_none _ _ (fun e he h => by
        obtain ⟨_, a, b⟩ := mem_Dm.mp he
        have := h.1
        simp only [ends, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h'
        · exact hg.hwS (h' ▸ a)
        · exact hg.hwS (h' ▸ b))
    have e3 : ec p.A (fun e => p.w ∈ ends p.lab e ∧ pa p.lab p.prt e p.w = p.F ∧ Cross p.lab U e) = p.A.card :=
      ec_all _ _ (fun e he => by
        obtain ⟨hX, hwo, _⟩ := mem_A.mp he
        obtain ⟨a, b⟩ := (X_wF hg hX).mpr he
        refine ⟨a, b, ?_⟩
        rw [cross_X_U hg U hU hX, hwo]; exact hwU)
    have e4 : ec p.B1 (fun e => p.w ∈ ends p.lab e ∧ pa p.lab p.prt e p.w = p.F ∧ Cross p.lab U e) = 0 :=
      ec_none _ _ (fun e he h => by
        have hX := B1_sub_X he
        have hA := (X_wF hg hX).mp ⟨h.1, h.2.1⟩
        exact Finset.disjoint_left.mp A_B1_disj hA he)
    have e5 : ec p.B2 (fun e => p.w ∈ ends p.lab e ∧ pa p.lab p.prt e p.w = p.F ∧ Cross p.lab U e) = 0 :=
      ec_none _ _ (fun e he h => by
        have := h.1
        rw [X_ends_mem (B2_sub_X he) hg.hwS] at this
        exact B2_w_ne he this.symm)
    rw [e2, e3, e4, e5]; ring
  have hq : ec p.B2 (fun e => p.lab e (p.oi e) ∈ U) + ec p.B2 (fun e => p.lab e (p.oi e) ∉ U) = p.B2.card := by
    have := ec_split_pred p.B2 (fun _ => True) (fun e => p.lab e (p.oi e) ∈ U)
    rw [ec_all p.B2 (fun _ => True) (fun _ _ => trivial)] at this
    rw [this]
    congr 1
    · exact ec_congr _ _ _ (fun e _ => by simp)
    · exact ec_congr _ _ _ (fun e _ => by simp)
  rw [hpo, hco] at hadm
  rw [hc2, hp2]
  have := A_eq hg
  omega
lemma lab2_notS (hg : Good p) {e : E} (he : e ∈ p.D2) (i : Fin 2) : p.lab2 e i ∉ p.S := by
  rw [lab2_contr he i]
  by_cases h : p.lab e i ∈ p.S
  · rw [if_pos h]; exact hg.hwS
  · rw [if_neg h]; exact h
lemma adm2 (hg : Good p) : Adm p.lab2 p.prt2 p.D2 := by
  intro T x F'
  by_cases hx : x ∈ p.S
  · have : pin p.lab2 p.prt2 p.D2 x F' T = 0 := by
      unfold pin
      apply ec_none
      rintro e he ⟨h1, _⟩
      rw [ends2_mem he] at h1
      rcases h1 with ⟨h, h'⟩ | ⟨h, h' | h'⟩
      · exact Do_noS h h' hx
      · exact hg.hwS (h' ▸ hx)
      · exact X_oi (B2_sub_X h) (h' ▸ hx)
    rw [this]; omega
  by_cases hxF : x ≠ p.w ∨ F' ≠ p.F
  · rw [cutN2 hg]
    exact le_trans (Nat.mul_le_mul_left 2 (pin2_le hg hx F' hxF T)) (hg.adm _ x F')
  · push Not at hxF
    obtain ⟨rfl, rfl⟩ := hxF
    set T' : Set (Fin 4) := if p.w ∈ T then T else Tᶜ with hT'
    set U : Set (Fin 4) := T' \ (↑p.S : Set (Fin 4)) with hU
    have hCr : ∀ e ∈ p.D2, Cross p.lab2 T e ↔ Cross p.lab2 U e := by
      intro e he
      have h1 : Cross p.lab2 T e ↔ Cross p.lab2 T' e := by
        by_cases hxT : p.w ∈ T
        · simp [hT', hxT]
        · simp only [hT', hxT, if_false]; exact (cross_compl p.lab2 T e).symm
      have h2 : Cross p.lab2 T' e ↔ Cross p.lab2 U e := by
        unfold Cross
        have a0 := lab2_notS hg he 0
        have a1 := lab2_notS hg he 1
        simp [hU, a0, a1]
      exact h1.trans h2
    have hpinU : pin p.lab2 p.prt2 p.D2 p.w p.F T = pin p.lab2 p.prt2 p.D2 p.w p.F U := by
      unfold pin
      exact ec_congr _ _ _ (fun e he => by rw [hCr e he])
    have hcutU : cutN p.lab2 p.D2 T = cutN p.lab2 p.D2 U := by
      unfold cutN
      exact ec_congr _ _ _ (fun e he => hCr e he)
    rw [hpinU, hcutU]
    refine core hg U (fun y hy => by simp [hU, hy]) ?_
    have : p.w ∈ T' := by
      by_cases hxT : p.w ∈ T
      · simp [hT', hxT]
      · simp [hT', hxT]
    simp [hU, this, hg.hwS]
lemma nA1_lt (hg : Good p) : nA p.lab1 p.D1 < nA p.lab p.D := by
  have hsub : act p.lab1 p.D1 ⊆ insert p.w p.S := by
    intro x hx
    unfold act at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    by_contra hn
    simp only [Finset.mem_insert, not_or] at hn
    rw [dg1_other hg hn.2 hn.1] at hx
    exact absurd hx (lt_irrefl _)
  have h1 : (act p.lab1 p.D1).card ≤ p.S.card + 1 :=
    le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  have h2 : (act p.lab p.D \ p.S).card = (act p.lab p.D).card - p.S.card :=
    Finset.card_sdiff_of_subset hg.hS
  have h3 := hg.h2
  have h4 : p.S.card ≤ (act p.lab p.D).card := Finset.card_le_card hg.hS
  unfold nA
  omega
lemma nA2_lt (hg : Good p) : nA p.lab2 p.D2 < nA p.lab p.D := by
  have hsub : act p.lab2 p.D2 ⊆ act p.lab p.D \ p.S := by
    intro x hx
    unfold act at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hxS : x ∉ p.S := by
      intro h; rw [dg2_S hg h] at hx; exact absurd hx (lt_irrefl _)
    refine Finset.mem_sdiff.mpr ⟨?_, hxS⟩
    by_cases hxw : x = p.w
    · rw [hxw]; exact hg.hw
    · rw [dg2_other hg hxS hxw] at hx
      unfold act; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hx
  have h1 := Finset.card_le_card hsub
  have h2 : (act p.lab p.D \ p.S).card = (act p.lab p.D).card - p.S.card :=
    Finset.card_sdiff_of_subset hg.hS
  have h4 : 0 < p.S.card := Finset.card_pos.mpr hg.hne
  have h5 : p.S.card ≤ (act p.lab p.D).card := Finset.card_le_card hg.hS
  unfold nA
  omega
end Sp
end C2c
section C2d
open Classical
namespace Sp
variable {E : Type} {p : Sp E}
lemma uniq1 (hg : Good p) {K : Finset E} (hK : ClassOK p.lab1 p.prt1 K) (hKD : K ⊆ p.D1)
    {b b' : E} (hb : b ∈ K) (hb2 : b ∈ p.B2) (hb' : b' ∈ K) (hb2' : b' ∈ p.B2) : b = b' := by
  by_contra hne
  have e1 : p.w ∈ ends p.lab1 b := (ends1_mem hg (hKD hb) p.w).mpr (Or.inr ⟨rfl, B2_sub_X hb2⟩)
  have e2 : p.w ∈ ends p.lab1 b' := (ends1_mem hg (hKD hb') p.w).mpr (Or.inr ⟨rfl, B2_sub_X hb2'⟩)
  apply hK.2 b hb b' hb' hne p.w e1 e2
  have nA1 : b ∉ p.A := fun h => Finset.disjoint_left.mp A_B2_disj h hb2
  have nA2 : b' ∉ p.A := fun h => Finset.disjoint_left.mp A_B2_disj h hb2'
  rw [pa1_w hg (B2_sub_X hb2), pa1_w hg (B2_sub_X hb2'), if_neg nA1, if_neg nA2]
lemma uniq2 (hg : Good p) {K : Finset E} (hK : ClassOK p.lab2 p.prt2 K)
    {b b' : E} (hb : b ∈ K) (hb2 : b ∈ p.B2) (hb' : b' ∈ K) (hb2' : b' ∈ p.B2) : b = b' := by
  by_contra hne
  have e1 : p.w ∈ ends p.lab2 b := by rw [ends2_B2 hb2]; simp
  have e2 : p.w ∈ ends p.lab2 b' := by rw [ends2_B2 hb2']; simp
  apply hK.2 b hb b' hb' hne p.w e1 e2
  rw [pa2_w hg hb2, pa2_w hg hb2']
lemma classOK_Do (hg : Good p) {K : Finset E} (hK : ClassOK p.lab2 p.prt2 K) (hKD : K ⊆ p.Do) :
    ClassOK p.lab p.prt K := by
  obtain ⟨h1, h2⟩ := hK
  have hends : ∀ e ∈ K, ends p.lab2 e = ends p.lab e := by
    intro e he
    have := hKD he
    unfold ends; rw [(lab2_Do this 0).1, (lab2_Do this 1).1]
  refine ⟨fun x => ?_, fun e he e' he' hne x hx hx' => ?_⟩
  · have : dg p.lab2 K x = dg p.lab K x := by
      unfold dg
      exact ec_congr _ _ _ (fun e he => by rw [hends e he])
    rw [← this]; exact h1 x
  · have := h2 e he e' he' hne x (by rw [hends e he]; exact hx) (by rw [hends e' he']; exact hx')
    rwa [pa2_Do (hKD he), pa2_Do (hKD he')] at this
lemma pa_ne_of_pa1 (hg : Good p) {e e' : E} (he : e ∈ p.X) (he' : e' ∈ p.X)
    (hw : p.w ∈ ends p.lab e) (hw' : p.w ∈ ends p.lab e')
    (h : pa p.lab1 p.prt1 e p.w ≠ pa p.lab1 p.prt1 e' p.w) :
    pa p.lab p.prt e p.w ≠ pa p.lab p.prt e' p.w := by
  rw [pa1_w hg he, pa1_w hg he'] at h
  intro heq
  by_cases hA : e ∈ p.A
  · have hA' : e' ∈ p.A := by
      rw [← X_wF hg he']; exact ⟨hw', by rw [← heq]; exact ((X_wF hg he).mpr hA).2⟩
    simp [hA, hA'] at h
  · have hA' : e' ∉ p.A := by
      intro hA'
      apply hA
      rw [← X_wF hg he]; exact ⟨hw, by rw [heq]; exact ((X_wF hg he').mpr hA').2⟩
    simp [hA, hA'] at h
lemma D1_cases {e : E} (he : e ∈ p.D1) : e ∈ p.Dm ∨ e ∈ p.X := by
  unfold D1 at he; exact Finset.mem_union.mp he
lemma Dm_noend {e : E} (he : e ∈ p.Dm) {x : Fin 4} (hx : x ∈ ends p.lab e) : x ∈ p.S := by
  obtain ⟨_, a, b⟩ := mem_Dm.mp he
  simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h <;> rw [h] <;> assumption
lemma out_end_w {e : E} (he : e ∈ p.D1) (hnB : e ∉ p.B2) {x : Fin 4} (hx : x ∈ ends p.lab e)
    (hxS : x ∉ p.S) : x = p.w ∧ e ∈ p.X := by
  rcases D1_cases he with h | h
  · exact absurd (Dm_noend h hx) hxS
  · refine ⟨?_, h⟩
    rw [X_ends_mem h hxS] at hx
    by_contra hne
    exact hnB (mem_B2.mpr ⟨h, fun h' => hne (hx.trans h')⟩)
lemma plain (hg : Good p) {K : Finset E} (hK : ClassOK p.lab1 p.prt1 K) (hKD : K ⊆ p.D1)
    (hnB : ∀ e ∈ K, e ∉ p.B2) : ClassOK p.lab p.prt K := by
  obtain ⟨h1, h2⟩ := hK
  constructor
  · intro x
    by_cases hx : x ∈ p.S
    · have hxw : x ≠ p.w := fun h => hg.hwS (h ▸ hx)
      have : dg p.lab1 K x = dg p.lab K x := by
        unfold dg
        exact ec_congr _ _ _ (fun e he => by
          rw [ends1_mem hg (hKD he) x]
          constructor
          · rintro (⟨_, h⟩ | ⟨h, _⟩)
            · exact h
            · exact absurd h hxw
          · intro h; exact Or.inl ⟨hx, h⟩)
      rw [← this]; exact h1 x
    · by_cases hxw : x = p.w
      · subst hxw
        have : dg p.lab1 K p.w = dg p.lab K p.w := by
          unfold dg
          exact ec_congr _ _ _ (fun e he => by
            rw [ends1_mem hg (hKD he) p.w]
            constructor
            · rintro (⟨h, _⟩ | ⟨_, hX⟩)
              · exact absurd h hg.hwS
              · have hwo : p.lab e (p.oi e) = p.w := by
                  by_contra hne; exact hnB e he (mem_B2.mpr ⟨hX, hne⟩)
                rw [← hwo]; exact mem_ends _ _ _
            · intro h
              exact Or.inr ⟨rfl, (out_end_w (hKD he) (hnB e he) h hx).2⟩)
        rw [← this]; exact h1 p.w
      · left
        unfold dg
        apply ec_none
        intro e he hxe
        exact hxw (out_end_w (hKD he) (hnB e he) hxe hx).1
  · intro e he e' he' hne x hx hx'
    by_cases hxS : x ∈ p.S
    · have a := h2 e he e' he' hne x ((ends1_mem hg (hKD he) x).mpr (Or.inl ⟨hxS, hx⟩))
        ((ends1_mem hg (hKD he') x).mpr (Or.inl ⟨hxS, hx'⟩))
      rwa [pa1_S hg (hKD he) hxS hx, pa1_S hg (hKD he') hxS hx'] at a
    · obtain ⟨hxw, hX⟩ := out_end_w (hKD he) (hnB e he) hx hxS
      obtain ⟨_, hX'⟩ := out_end_w (hKD he') (hnB e' he') hx' hxS
      subst hxw
      have a := h2 e he e' he' hne p.w ((ends1_mem hg (hKD he) p.w).mpr (Or.inr ⟨rfl, hX⟩))
        ((ends1_mem hg (hKD he') p.w).mpr (Or.inr ⟨rfl, hX'⟩))
      exact pa_ne_of_pa1 hg hX hX' hx hx' a
lemma ec_pair (a b : E) (hab : a ≠ b) (P : E → Prop) :
    ec {a, b} P = ind (P a) + ind (P b) := by
  unfold ec ind; rw [Finset.card_filter, Finset.sum_pair hab]
lemma ec_restrict (K : Finset E) (Q P : E → Prop) (h : ∀ e ∈ K, ¬ Q e → ¬ P e) :
    ec K P = ec (K.filter Q) P := by
  unfold ec
  rw [Finset.filter_filter]
  congr 1
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨he, hP⟩
    refine ⟨he, ?_, hP⟩
    by_contra hq; exact h e he hq hP
  · rintro ⟨he, _, hP⟩; exact ⟨he, hP⟩
lemma ec_erase (K : Finset E) (b : E) (hb : b ∈ K) (P : E → Prop) :
    ec K P = ec (K.erase b) P + ind (P b) := by
  have h1 : ec {b} P = ind (P b) := by
    unfold ec ind; rw [Finset.filter_singleton]; split_ifs <;> simp
  rw [ec_split {b} K (Finset.singleton_subset_iff.mpr hb), Finset.sdiff_singleton_eq_erase, h1]
  ring
lemma erase_Do (hg : Good p) {K2 : Finset E} (h2 : ClassOK p.lab2 p.prt2 K2) (hK2 : K2 ⊆ p.D2)
    {b : E} (hb2 : b ∈ K2) (hbB : b ∈ p.B2) : K2.erase b ⊆ p.Do := by
  intro e he
  have hne := Finset.ne_of_mem_erase he
  have heK := Finset.mem_of_mem_erase he
  rcases mem_D2.mp (hK2 heK) with h | h
  · exact h
  · exact absurd (uniq2 hg h2 heK h hb2 hbB) hne
lemma K1_struct (hg : Good p) {K1 : Finset E} (h1 : ClassOK p.lab1 p.prt1 K1) (hK1 : K1 ⊆ p.D1)
    {b : E} (hb1 : b ∈ K1) (hbB : b ∈ p.B2) :
    ∃ a, a ∈ K1 ∧ a ∈ p.A ∧ a ≠ b ∧ (∀ P : E → Prop, (∀ e ∈ K1, e ∉ p.X → ¬ P e) →
      ec K1 P = ind (P a) + ind (P b)) ∧ (∀ e ∈ K1, e ∈ p.X → e = a ∨ e = b) := by
  have hbX := B2_sub_X hbB
  have hcard : (K1.filter (fun e => e ∈ p.X)).card = dg p.lab1 K1 p.w := by
    unfold dg ec
    congr 1
    ext e; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, hX⟩; exact ⟨he, (ends1_mem hg (hK1 he) p.w).mpr (Or.inr ⟨rfl, hX⟩)⟩
    · rintro ⟨he, hw⟩
      refine ⟨he, ?_⟩
      rcases (ends1_mem hg (hK1 he) p.w).mp hw with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h hg.hwS
      · exact h
  have hb_in : b ∈ K1.filter (fun e => e ∈ p.X) := Finset.mem_filter.mpr ⟨hb1, hbX⟩
  have hc2 : (K1.filter (fun e => e ∈ p.X)).card = 2 := by
    rcases h1.1 p.w with h | h
    · have := Finset.card_pos.mpr ⟨b, hb_in⟩; omega
    · omega
  obtain ⟨a, haX, hab⟩ := Finset.exists_mem_ne (by omega : 1 < (K1.filter (fun e => e ∈ p.X)).card) b
  have haK := (Finset.mem_filter.mp haX).1
  have haX' := (Finset.mem_filter.mp haX).2
  have hbA : b ∉ p.A := fun h => Finset.disjoint_left.mp A_B2_disj h hbB
  have hpa := h1.2 a haK b hb1 hab p.w ((ends1_mem hg (hK1 haK) p.w).mpr (Or.inr ⟨rfl, haX'⟩))
    ((ends1_mem hg (hK1 hb1) p.w).mpr (Or.inr ⟨rfl, hbX⟩))
  rw [pa1_w hg haX', pa1_w hg hbX, if_neg hbA] at hpa
  have haA : a ∈ p.A := by by_contra h; simp [h] at hpa
  refine ⟨a, haK, haA, hab, ?_⟩
  have hset : K1.filter (fun e => e ∈ p.X) = {a, b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact haX
      · exact hb_in
    · rw [hc2, Finset.card_pair hab]
  refine ⟨fun P hP => ?_, fun e he hX => ?_⟩
  · rw [ec_restrict K1 (fun e => e ∈ p.X) P hP, ← ec_pair a b hab P]
    exact congrArg (fun s => ec s P) (by convert hset)
  · have : e ∈ K1.filter (fun e => e ∈ p.X) := Finset.mem_filter.mpr ⟨he, hX⟩
    rw [hset] at this
    simpa using this
lemma merge_dg (hg : Good p) {K1 K2 : Finset E} (h1 : ClassOK p.lab1 p.prt1 K1) (hK1 : K1 ⊆ p.D1)
    (h2 : ClassOK p.lab2 p.prt2 K2) (hK2 : K2 ⊆ p.D2) {b : E} (hb1 : b ∈ K1) (hb2 : b ∈ K2)
    (hbB : b ∈ p.B2) (x : Fin 4) :
    dg p.lab (K1 ∪ K2.erase b) x = 0 ∨ dg p.lab (K1 ∪ K2.erase b) x = 2 := by
  obtain ⟨a, haK, haA, hab, hXK, _⟩ := K1_struct hg h1 hK1 hb1 hbB
  have hK2' := erase_Do hg h2 hK2 hb2 hbB
  have hdisj : Disjoint K1 (K2.erase b) := by
    rw [Finset.disjoint_left]
    intro e he he'
    exact Finset.disjoint_left.mp D1_Do_disj (hK1 he) (hK2' he')
  unfold dg
  rw [ec_union_disjoint _ _ _ hdisj]
  by_cases hx : x ∈ p.S
  · have hxw : x ≠ p.w := fun h => hg.hwS (h ▸ hx)
    have e1 : ec K1 (fun e => x ∈ ends p.lab e) = dg p.lab1 K1 x := by
      unfold dg
      exact ec_congr _ _ _ (fun e he => by
        rw [ends1_mem hg (hK1 he) x]
        constructor
        · intro h; exact Or.inl ⟨hx, h⟩
        · rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact h
          · exact absurd h hxw)
    have e2 : ec (K2.erase b) (fun e => x ∈ ends p.lab e) = 0 :=
      ec_none _ _ (fun e he h => Do_noS (hK2' he) h hx)
    rw [e1, e2, add_zero]; exact h1.1 x
  · have hbX := B2_sub_X hbB
    have hwa : p.lab a (p.oi a) = p.w := (mem_A.mp haA).2.1
    have hbu : p.lab b (p.oi b) ≠ p.w := (mem_B2.mp hbB).2
    have ha' : (x ∈ ends p.lab a) ↔ x = p.w := by
      rw [X_ends_mem (A_sub_X haA) hx, hwa]
    have hb' : (x ∈ ends p.lab b) ↔ x = p.lab b (p.oi b) := X_ends_mem hbX hx
    have e1 : ec K1 (fun e => x ∈ ends p.lab e) = ind (x = p.w) + ind (x = p.lab b (p.oi b)) := by
      rw [hXK (fun e => x ∈ ends p.lab e) (fun e he hq hP => by
        rcases D1_cases (hK1 he) with h | h
        · exact hx (Dm_noend h hP)
        · exact hq h)]
      simp only [ha', hb']
    have e2 : ec (K2.erase b) (fun e => x ∈ ends p.lab e) = ec (K2.erase b) (fun e => x ∈ ends p.lab2 e) :=
      ec_congr _ _ _ (fun e he => by
        have := hK2' he
        have hh : ends p.lab2 e = ends p.lab e := by
          unfold ends; rw [(lab2_Do this 0).1, (lab2_Do this 1).1]
        rw [hh])
    have e3 : ec K2 (fun e => x ∈ ends p.lab2 e) = ec (K2.erase b) (fun e => x ∈ ends p.lab2 e) +
        ind (x ∈ ends p.lab2 b) := ec_erase K2 b hb2 (fun e => x ∈ ends p.lab2 e)
    have e4 : (x ∈ ends p.lab2 b) ↔ (x = p.w ∨ x = p.lab b (p.oi b)) := by
      rw [ends2_B2 hbB]; simp
    have h2x := h2.1 x
    unfold dg at h2x
    rw [e1, e2]
    by_cases hxw : x = p.w
    · have hxu : ¬ (x = p.lab b (p.oi b)) := fun h => hbu (h.symm.trans hxw)
      have e5 : ind (x ∈ ends p.lab2 b) = 1 := ind_pos (e4.mpr (Or.inl hxw))
      rw [ind_pos hxw, ind_neg hxu]
      omega
    · by_cases hxu : x = p.lab b (p.oi b)
      · have e5 : ind (x ∈ ends p.lab2 b) = 1 := ind_pos (e4.mpr (Or.inr hxu))
        rw [ind_neg hxw, ind_pos hxu]
        omega
      · have e5 : ind (x ∈ ends p.lab2 b) = 0 :=
          ind_neg (fun h => by rcases e4.mp h with h | h <;> contradiction)
        rw [ind_neg hxw, ind_neg hxu]
        omega
lemma merge (hg : Good p) {K1 K2 : Finset E} (h1 : ClassOK p.lab1 p.prt1 K1) (hK1 : K1 ⊆ p.D1)
    (h2 : ClassOK p.lab2 p.prt2 K2) (hK2 : K2 ⊆ p.D2) {b : E} (hb1 : b ∈ K1) (hb2 : b ∈ K2)
    (hbB : b ∈ p.B2) : ClassOK p.lab p.prt (K1 ∪ K2) := by
  obtain ⟨a, haK, haA, hab, hXK, hXe⟩ := K1_struct hg h1 hK1 hb1 hbB
  have hK2' := erase_Do hg h2 hK2 hb2 hbB
  have hL : K1 ∪ K2 = K1 ∪ K2.erase b := by
    ext e
    simp only [Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · by_cases hh : e = b
        · exact Or.inl (hh ▸ hb1)
        · exact Or.inr ⟨hh, h⟩
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr h.2
  have hbX := B2_sub_X hbB
  have hwa : p.lab a (p.oi a) = p.w := (mem_A.mp haA).2.1
  have hbu : p.lab b (p.oi b) ≠ p.w := (mem_B2.mp hbB).2
  rw [hL]
  refine ⟨fun x => merge_dg hg h1 hK1 h2 hK2 hb1 hb2 hbB x, ?_⟩
  have both1 : ∀ e ∈ K1, ∀ e' ∈ K1, e ≠ e' → ∀ x, x ∈ ends p.lab e → x ∈ ends p.lab e' →
      pa p.lab p.prt e x ≠ pa p.lab p.prt e' x := by
    intro e he e' he' hne x hx hx'
    by_cases hxS : x ∈ p.S
    · have hxw : x ≠ p.w := fun h => hg.hwS (h ▸ hxS)
      have a1 := h1.2 e he e' he' hne x ((ends1_mem hg (hK1 he) x).mpr (Or.inl ⟨hxS, hx⟩))
        ((ends1_mem hg (hK1 he') x).mpr (Or.inl ⟨hxS, hx'⟩))
      rwa [pa1_S hg (hK1 he) hxS hx, pa1_S hg (hK1 he') hxS hx'] at a1
    · exfalso
      have hX : e ∈ p.X := by
        rcases D1_cases (hK1 he) with h | h
        · exact absurd (Dm_noend h hx) hxS
        · exact h
      have hX' : e' ∈ p.X := by
        rcases D1_cases (hK1 he') with h | h
        · exact absurd (Dm_noend h hx') hxS
        · exact h
      have xe := (X_ends_mem hX hxS).mp hx
      have xe' := (X_ends_mem hX' hxS).mp hx'
      rcases hXe e he hX with rfl | rfl <;> rcases hXe e' he' hX' with rfl | rfl
      · exact hne rfl
      · exact hbu (xe'.symm.trans (xe.trans hwa))
      · exact hbu (xe.symm.trans (xe'.trans hwa))
      · exact hne rfl
  have both2 : ∀ e ∈ K2.erase b, ∀ e' ∈ K2.erase b, e ≠ e' → ∀ x, x ∈ ends p.lab e →
      x ∈ ends p.lab e' → pa p.lab p.prt e x ≠ pa p.lab p.prt e' x := by
    intro e he e' he' hne x hx hx'
    have hD := hK2' he
    have hD' := hK2' he'
    have hh : ∀ f ∈ p.Do, ends p.lab2 f = ends p.lab f := fun f hf => by
      unfold ends; rw [(lab2_Do hf 0).1, (lab2_Do hf 1).1]
    have a2 := h2.2 e (Finset.mem_of_mem_erase he) e' (Finset.mem_of_mem_erase he') hne x
      (by rw [hh e hD]; exact hx) (by rw [hh e' hD']; exact hx')
    rwa [pa2_Do hD, pa2_Do hD'] at a2
  have mixed : ∀ e ∈ K1, ∀ e' ∈ K2.erase b, ∀ x, x ∈ ends p.lab e → x ∈ ends p.lab e' →
      pa p.lab p.prt e x ≠ pa p.lab p.prt e' x := by
    intro e he e' he' x hx hx'
    have hD' := hK2' he'
    have hxS : x ∉ p.S := Do_noS hD' hx'
    have hX : e ∈ p.X := by
      rcases D1_cases (hK1 he) with h | h
      · exact absurd (Dm_noend h hx) hxS
      · exact h
    have xe := (X_ends_mem hX hxS).mp hx
    have hne' : e' ≠ b := Finset.ne_of_mem_erase he'
    have he'K2 := Finset.mem_of_mem_erase he'
    have hh : ends p.lab2 e' = ends p.lab e' := by
      unfold ends; rw [(lab2_Do hD' 0).1, (lab2_Do hD' 1).1]
    rcases hXe e he hX with hea | heb
    ·
      have hxw : x = p.w := by rw [xe, hea]; exact hwa
      have a2 := h2.2 e' he'K2 b hb2 hne' p.w (by rw [hh]; rw [hxw] at hx'; exact hx')
        (by rw [ends2_B2 hbB]; simp)
      rw [pa2_Do hD', pa2_w hg hbB] at a2
      have hpa : pa p.lab p.prt e p.w = p.F := by
        rw [hea]; exact ((X_wF hg (A_sub_X haA)).mpr haA).2
      rw [hxw, hpa]; exact fun h => a2 h.symm
    ·
      have hxu : x = p.lab b (p.oi b) := by rw [xe, heb]
      have a2 := h2.2 e' he'K2 b hb2 hne' x (by rw [hh]; exact hx')
        (by rw [ends2_B2 hbB]; simp [hxu])
      have hb_pa : pa p.lab2 p.prt2 b x = pa p.lab p.prt b x := by rw [hxu]; exact pa2_o hg hbB
      rw [pa2_Do hD', hb_pa] at a2
      rw [heb]; exact fun h => a2 h.symm
  intro e he e' he' hne x hx hx'
  rcases Finset.mem_union.mp he with h1e | h2e <;> rcases Finset.mem_union.mp he' with h1e' | h2e'
  · exact both1 e h1e e' h1e' hne x hx hx'
  · exact mixed e h1e e' h2e' x hx hx'
  · exact (mixed e' h1e' e h2e x hx' hx).symm
  · exact both2 e h2e e' h2e' hne x hx hx'
noncomputable def liftCol (p : Sp E) (c1 c2 : E → ℕ) (e : E) : ℕ :=
  if e ∈ p.Do then 2 * c2 e
  else if h : ∃ b ∈ p.B2, c1 b = c1 e then 2 * c2 (Classical.choose h) else 2 * c1 e + 1
lemma liftCol_Do (c1 c2 : E → ℕ) {e : E} (he : e ∈ p.Do) : liftCol p c1 c2 e = 2 * c2 e := by
  unfold liftCol; rw [if_pos he]
lemma liftCol_tag (c1 c2 : E → ℕ) {e : E} (he : e ∉ p.Do) (h : ∃ b ∈ p.B2, c1 b = c1 e) :
    ∃ b' ∈ p.B2, c1 b' = c1 e ∧ liftCol p c1 c2 e = 2 * c2 b' := by
  unfold liftCol
  rw [if_neg he, dif_pos h]
  exact ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2, rfl⟩
lemma liftCol_untag (c1 c2 : E → ℕ) {e : E} (he : e ∉ p.Do) (h : ¬ ∃ b ∈ p.B2, c1 b = c1 e) :
    liftCol p c1 c2 e = 2 * c1 e + 1 := by
  unfold liftCol
  rw [if_neg he, dif_neg h]
lemma B2_D1 {e : E} (he : e ∈ p.B2) : e ∈ p.D1 := X_D1 (B2_sub_X he)
lemma D1_not_Do {e : E} (he : e ∈ p.D1) : e ∉ p.Do := fun h => Finset.disjoint_left.mp D1_Do_disj he h
theorem lift (hg : Good p) (h1 : Decomp p.lab1 p.prt1 p.D1) (h2 : Decomp p.lab2 p.prt2 p.D2) :
    Decomp p.lab p.prt p.D := by
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  refine ⟨liftCol p c1 c2, fun j => ?_⟩
  rcases Nat.even_or_odd' j with ⟨n, rfl | rfl⟩
  ·
    by_cases hB : ∃ b ∈ p.B2, c2 b = n
    · obtain ⟨b, hbB, hbn⟩ := hB
      have hbD1 := B2_D1 hbB
      have hbD2 : b ∈ p.D2 := mem_D2.mpr (Or.inr hbB)
      have hK1 := hc1 (c1 b)
      have hK2 := hc2 n
      have hm := merge hg hK1 (Finset.filter_subset _ _) hK2 (Finset.filter_subset _ _)
        (Finset.mem_filter.mpr ⟨hbD1, rfl⟩) (Finset.mem_filter.mpr ⟨hbD2, hbn⟩) hbB
      convert hm using 1
      ext e
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨heD, hcol⟩
        rcases D_split e heD with he1 | heDo
        · have hnDo := D1_not_Do he1
          by_cases htag : ∃ b' ∈ p.B2, c1 b' = c1 e
          · obtain ⟨b', hb'B, hb'c, hb'col⟩ := liftCol_tag c1 c2 hnDo htag
            have hb'n : c2 b' = n := by omega
            have hb'D2 : b' ∈ p.D2 := mem_D2.mpr (Or.inr hb'B)
            have := uniq2 hg hK2 (Finset.mem_filter.mpr ⟨hb'D2, hb'n⟩) hb'B
              (Finset.mem_filter.mpr ⟨hbD2, hbn⟩) hbB
            left; exact ⟨he1, by rw [← hb'c, this]⟩
          · rw [liftCol_untag c1 c2 hnDo htag] at hcol; omega
        · rw [liftCol_Do c1 c2 heDo] at hcol
          right; exact ⟨mem_D2.mpr (Or.inl heDo), by omega⟩
      · rintro (⟨he1, hce⟩ | ⟨he2, hce⟩)
        · have hnDo := D1_not_Do he1
          have htag : ∃ b' ∈ p.B2, c1 b' = c1 e := ⟨b, hbB, hce.symm⟩
          obtain ⟨b', hb'B, hb'c, hb'col⟩ := liftCol_tag c1 c2 hnDo htag
          have := uniq1 hg hK1 (Finset.filter_subset _ _)
            (Finset.mem_filter.mpr ⟨B2_D1 hb'B, by rw [hb'c, hce]⟩) hb'B
            (Finset.mem_filter.mpr ⟨hbD1, rfl⟩) hbB
          exact ⟨D1_sub he1, by rw [hb'col, this, hbn]⟩
        · rcases mem_D2.mp he2 with heDo | heB
          · exact ⟨(mem_Do.mp heDo).1, by rw [liftCol_Do c1 c2 heDo, hce]⟩
          · have heD1 := B2_D1 heB
            have hnDo := D1_not_Do heD1
            have htag : ∃ b' ∈ p.B2, c1 b' = c1 e := ⟨e, heB, rfl⟩
            obtain ⟨b', hb'B, hb'c, hb'col⟩ := liftCol_tag c1 c2 hnDo htag
            have := uniq1 hg (hc1 (c1 e)) (Finset.filter_subset _ _)
              (Finset.mem_filter.mpr ⟨B2_D1 hb'B, hb'c⟩) hb'B
              (Finset.mem_filter.mpr ⟨heD1, rfl⟩) heB
            exact ⟨D1_sub heD1, by rw [hb'col, this, hce]⟩
    · push Not at hB
      have hK2 := hc2 n
      have hsub : p.D2.filter (fun e => c2 e = n) ⊆ p.Do := by
        intro e he
        have := Finset.mem_filter.mp he
        rcases mem_D2.mp this.1 with h | h
        · exact h
        · exact absurd this.2 (hB e h)
      have hm := classOK_Do hg hK2 hsub
      convert hm using 1
      ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨heD, hcol⟩
        rcases D_split e heD with he1 | heDo
        · have hnDo := D1_not_Do he1
          by_cases htag : ∃ b' ∈ p.B2, c1 b' = c1 e
          · obtain ⟨b', hb'B, hb'c, hb'col⟩ := liftCol_tag c1 c2 hnDo htag
            exact absurd (by omega : c2 b' = n) (hB b' hb'B)
          · rw [liftCol_untag c1 c2 hnDo htag] at hcol; omega
        · rw [liftCol_Do c1 c2 heDo] at hcol
          exact ⟨mem_D2.mpr (Or.inl heDo), by omega⟩
      · rintro ⟨he2, hce⟩
        have heDo := hsub (Finset.mem_filter.mpr ⟨he2, hce⟩)
        exact ⟨(mem_Do.mp heDo).1, by rw [liftCol_Do c1 c2 heDo, hce]⟩
  ·
    by_cases hB : ∃ b ∈ p.B2, c1 b = n
    · obtain ⟨b, hbB, hbn⟩ := hB
      have : p.D.filter (fun e => liftCol p c1 c2 e = 2 * n + 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e heD hcol
        rcases D_split e heD with he1 | heDo
        · have hnDo := D1_not_Do he1
          by_cases htag : ∃ b' ∈ p.B2, c1 b' = c1 e
          · obtain ⟨b', _, _, hb'col⟩ := liftCol_tag c1 c2 hnDo htag
            omega
          · rw [liftCol_untag c1 c2 hnDo htag] at hcol
            exact htag ⟨b, hbB, by omega⟩
        · rw [liftCol_Do c1 c2 heDo] at hcol; omega
      rw [this]; exact classOK_empty _ _
    · push Not at hB
      have hK1 := hc1 n
      have hm := plain hg hK1 (Finset.filter_subset _ _) (fun e he hBe => by
        have := Finset.mem_filter.mp he
        exact hB e hBe this.2)
      convert hm using 1
      ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨heD, hcol⟩
        rcases D_split e heD with he1 | heDo
        · have hnDo := D1_not_Do he1
          by_cases htag : ∃ b' ∈ p.B2, c1 b' = c1 e
          · obtain ⟨b', _, _, hb'col⟩ := liftCol_tag c1 c2 hnDo htag
            omega
          · rw [liftCol_untag c1 c2 hnDo htag] at hcol
            exact ⟨he1, by omega⟩
        · rw [liftCol_Do c1 c2 heDo] at hcol; omega
      · rintro ⟨he1, hce⟩
        have hnDo := D1_not_Do he1
        have htag : ¬ ∃ b' ∈ p.B2, c1 b' = c1 e := by
          rintro ⟨b', hb'B, hb'c⟩
          exact hB b' hb'B (hb'c.trans hce)
        exact ⟨D1_sub he1, by rw [liftCol_untag c1 c2 hnDo htag, hce]⟩
end Sp
end C2d
section C2e
open Classical
variable {E : Type}
theorem c2_aux (p : Sp E) (hg : p.Good) :
    ∃ (lab1 : E → Fin 2 → Fin 4) (prt1 : E → Fin 2 → ℕ) (D1 : Finset E)
      (lab2 : E → Fin 2 → Fin 4) (prt2 : E → Fin 2 → ℕ) (D2 : Finset E),
      (Loopless lab1 D1 ∧ Eul lab1 D1 ∧ Adm lab1 prt1 D1) ∧
      (Loopless lab2 D2 ∧ Eul lab2 D2 ∧ Adm lab2 prt2 D2) ∧ D1 ⊆ p.D ∧ D2 ⊆ p.D ∧
      nA lab1 D1 < nA p.lab p.D ∧ nA lab2 D2 < nA p.lab p.D ∧
      (Decomp lab1 prt1 D1 → Decomp lab2 prt2 D2 → Decomp p.lab p.prt p.D) :=
  ⟨p.lab1, p.prt1, p.D1, p.lab2, p.prt2, p.D2,
    ⟨Sp.loop1 hg, Sp.eul1 hg, Sp.adm1 hg⟩, ⟨Sp.loop2 hg, Sp.eul2 hg, Sp.adm2 hg⟩,
    Sp.D1_sub, Sp.D2_sub, Sp.nA1_lt hg, Sp.nA2_lt hg, fun h1 h2 => Sp.lift hg h1 h2⟩
theorem c2 (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E)
    (hl : Loopless lab D) (he : Eul lab D) (hadm : Adm lab prt D) (hH : H1 lab prt D) :
    ∃ (lab1 : E → Fin 2 → Fin 4) (prt1 : E → Fin 2 → ℕ) (D1 : Finset E)
      (lab2 : E → Fin 2 → Fin 4) (prt2 : E → Fin 2 → ℕ) (D2 : Finset E),
      (Loopless lab1 D1 ∧ Eul lab1 D1 ∧ Adm lab1 prt1 D1) ∧
      (Loopless lab2 D2 ∧ Eul lab2 D2 ∧ Adm lab2 prt2 D2) ∧ D1 ⊆ D ∧ D2 ⊆ D ∧
      nA lab1 D1 < nA lab D ∧ nA lab2 D2 < nA lab D ∧
      (Decomp lab1 prt1 D1 → Decomp lab2 prt2 D2 → Decomp lab prt D) := by
  obtain ⟨S, w, F, hS, hne, hw, hwS, h2, hT⟩ := hH
  exact c2_aux ⟨lab, prt, D, S, w, F⟩ ⟨hl, he, hadm, hS, hne, hw, hwS, h2, hT⟩
end C2e
section Bridge
open Classical
variable {E : Type}
lemma ncard_inc [Fintype E] (p : E → Fin 2 → Prop) :
    {i : E × Fin 2 | p i.1 i.2}.ncard = ∑ e : E, ∑ i : Fin 2, if p e i then 1 else 0 := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_setOf, Finset.card_filter, Fintype.sum_prod_type]
lemma sum_ec [Fintype E] (P : E → Prop) : (∑ e : E, if P e then 1 else 0) = ec Finset.univ P := by
  unfold ec; rw [Finset.card_filter]
lemma inc_sum (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (e : E) (hl : lab e 0 ≠ lab e 1)
    (x : Fin 4) (F : ℕ) (C : Prop) :
    (∑ i : Fin 2, if (lab e i = x ∧ prt e i = F ∧ C) then 1 else 0)
      = if (x ∈ ends lab e ∧ pa lab prt e x = F ∧ C) then 1 else 0 := by
  rw [Fin.sum_univ_two]
  by_cases h0 : lab e 0 = x
  · have h1 : lab e 1 ≠ x := fun h => hl (h0.trans h.symm)
    have := pa_eq lab prt e hl 0 x h0
    simp [ends, h0, h1, this]
  · by_cases h1 : lab e 1 = x
    · have := pa_eq lab prt e hl 1 x h1
      simp [ends, h0, h1, this]
    · simp [ends, h0, h1, Ne.symm h0, Ne.symm h1]
lemma inc_sum' (lab : E → Fin 2 → Fin 4) (e : E) (hl : lab e 0 ≠ lab e 1) (x : Fin 4) :
    (∑ i : Fin 2, if lab e i = x then 1 else 0) = if x ∈ ends lab e then 1 else 0 := by
  rw [Fin.sum_univ_two]
  by_cases h0 : lab e 0 = x
  · have h1 : lab e 1 ≠ x := fun h => hl (h0.trans h.symm)
    simp [ends, h0, h1]
  · by_cases h1 : lab e 1 = x
    · simp [ends, h0, h1]
    · simp [ends, h0, h1, Ne.symm h0, Ne.symm h1]
lemma Q1 [Fintype E] (lab : E → Fin 2 → Fin 4) (hl : ∀ e, lab e 0 ≠ lab e 1) (x : Fin 4) :
    {i : E × Fin 2 | lab i.1 i.2 = x}.ncard = dg lab Finset.univ x := by
  rw [ncard_inc (fun e i => lab e i = x), dg, ← sum_ec]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  convert inc_sum' lab e (hl e) x
lemma Q2 [Fintype E] (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (hl : ∀ e, lab e 0 ≠ lab e 1) (x : Fin 4)
    (F : ℕ) (S : Set (Fin 4)) :
    {i : E × Fin 2 | lab i.1 i.2 = x ∧ prt i.1 i.2 = F ∧ Cross lab S i.1}.ncard
      = pin lab prt Finset.univ x F S := by
  rw [ncard_inc (fun e i => lab e i = x ∧ prt e i = F ∧ Cross lab S e), pin, ← sum_ec]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  convert inc_sum lab prt e (hl e) x F (Cross lab S e)
lemma Q3 [Fintype E] (lab : E → Fin 2 → Fin 4) (S : Set (Fin 4)) :
    {e | Cross lab S e}.ncard = cutN lab Finset.univ S := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_setOf]; rfl
lemma bridge_eul [Fintype E] (lab : E → Fin 2 → Fin 4) (hl : ∀ e, lab e 0 ≠ lab e 1) (h : Eulerian lab) :
    Eul lab Finset.univ := by
  intro x; rw [← Q1 lab hl]; exact h x
lemma bridge_adm [Fintype E] (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (hl : ∀ e, lab e 0 ≠ lab e 1)
    (h : Admissible lab prt) : Adm lab prt Finset.univ := by
  intro S x F
  rw [← Q2 lab prt hl, ← Q3]; exact h S x F
lemma ncard_inc_K [Fintype E] (K : Finset E) (p : E → Fin 2 → Prop) :
    {i : E × Fin 2 | i.1 ∈ K ∧ p i.1 i.2}.ncard = ∑ e ∈ K, ∑ i : Fin 2, if p e i then 1 else 0 := by
  have h := ncard_inc (fun e i => e ∈ K ∧ p e i)
  rw [h]
  have e1 : ∀ e : E, (∑ i : Fin 2, @ite ℕ (e ∈ K ∧ p e i) (Classical.propDecidable _) 1 0)
      = if e ∈ K then ∑ i : Fin 2, (if p e i then 1 else 0) else 0 := by
    intro e; by_cases he : e ∈ K <;> simp [he]
  simp only [e1]
  rw [← Finset.sum_filter]
  congr 1
  ext e; simp
lemma bridge_class [Fintype E] (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (hl : ∀ e, lab e 0 ≠ lab e 1)
    (K : Finset E) (h : ClassOK lab prt K) : IsClass lab prt (K : Set E) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro x
    have : {i : E × Fin 2 | i.1 ∈ (K : Set E) ∧ lab i.1 i.2 = x}.ncard = dg lab K x := by
      have h := ncard_inc_K K (fun e i => lab e i = x)
      simp only [Finset.mem_coe] at h ⊢
      rw [h, dg, ec, Finset.card_filter]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      convert inc_sum' lab e (hl e) x
    rw [this]; rcases h1 x with h | h <;> simp [h]
  · intro i i' hne hi hi' hlab
    by_cases hee : i.1 = i'.1
    · exfalso
      obtain ⟨e, a⟩ := i
      obtain ⟨e', b⟩ := i'
      simp only at hee hlab
      subst hee
      have hab : a ≠ b := fun hab => hne (by rw [hab])
      apply hl e
      fin_cases a <;> fin_cases b <;> simp_all
    · have hx1 := mem_ends lab i.1 i.2
      have hx2 := mem_ends lab i'.1 i'.2
      rw [← pa_eq lab prt i.1 (hl _) i.2 _ rfl, ← pa_eq lab prt i'.1 (hl _) i'.2 _ hlab.symm]
      exact h2 i.1 hi i'.1 hi' hee _ hx1 (hlab ▸ hx2)
end Bridge
section Ind
open Classical
variable {E : Type}
theorem main_ind : ∀ N : ℕ, ∀ (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ) (D : Finset E),
    nA lab D + 5 * D.card = N → Loopless lab D → Eul lab D → Adm lab prt D → Decomp lab prt D := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro lab prt D hN hl he ha
  by_cases hD : D = ∅
  · subst hD; exact decomp_empty lab prt
  obtain ⟨prt', ha', hco, hdec⟩ := coarsen lab prt D hl ha
  apply hdec
  have hne : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr hD
  have h2le := two_le_nA lab D hl hne
  by_cases h2 : nA lab D = 2
  · exact two_labels lab prt' D hl he ha' h2
  have h3 : 3 ≤ nA lab D := by omega
  by_cases hH : H1 lab prt' D
  · obtain ⟨lab1, prt1, D1, lab2, prt2, D2, ⟨hl1, he1, ha1⟩, ⟨hl2, he2, ha2⟩, hs1, hs2, hn1, hn2, hlift⟩ :=
      c2 lab prt' D hl he ha' hH
    have hc1 := Finset.card_le_card hs1
    have hc2 := Finset.card_le_card hs2
    apply hlift
    · exact ih _ (by omega) lab1 prt1 D1 rfl hl1 he1 ha1
    · exact ih _ (by omega) lab2 prt2 D2 rfl hl2 he2 ha2
  · obtain ⟨hNT, hSF⟩ := not_H1 lab prt' D hl ha' h3 hH
    obtain ⟨K, hKD, hKne, hKc, hKok⟩ := c4 lab prt' D hl ha' h3 hSF
    have hadm' := c3 lab prt' D K hl he ha' hco hNT hKD hKok hKc
    have hl' : Loopless lab (D \ K) := fun e he' => hl e (Finset.sdiff_subset he')
    have hlt : (D \ K).card < D.card := by
      apply Finset.card_lt_card
      exact Finset.sdiff_ssubset hKD hKne
    have hm := act_mono lab D (D \ K) Finset.sdiff_subset
    have := ih _ (by omega) lab prt' (D \ K) rfl hl' (eul_sdiff lab prt' D K hKD hKok he) hadm'
    exact decomp_insert lab prt' D K hKD hKok this
end Ind
section Final
open Classical
variable {E : Type} [Fintype E]
theorem C5 (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ)
    (hloop : ∀ e, lab e 0 ≠ lab e 1) (hE : Eulerian lab) (hadm : Admissible lab prt) :
    HasDecomp lab prt := by
  have hl : Loopless lab Finset.univ := fun e _ => hloop e
  obtain ⟨col, hcol⟩ := main_ind _ lab prt Finset.univ rfl hl (bridge_eul lab hloop hE)
    (bridge_adm lab prt hloop hadm)
  refine ⟨col, fun j => ?_⟩
  have := bridge_class lab prt hloop (Finset.univ.filter (fun e => col e = j)) (hcol j)
  convert this using 1
  ext e; simp
end Final
end Circuits
theorem C5_site :
  ∀ (E : Type) [Fintype E] (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ),
    (∀ e, lab e 0 ≠ lab e 1) →
    (∀ x, Even {i : E × Fin 2 | lab i.1 i.2 = x}.ncard) →
    (∀ (S : Set (Fin 4)) (x : Fin 4) (F : ℕ),
      2 * {i : E × Fin 2 | lab i.1 i.2 = x ∧ prt i.1 i.2 = F ∧ (lab i.1 0 ∈ S ↔ lab i.1 1 ∉ S)}.ncard
        ≤ {e | lab e 0 ∈ S ↔ lab e 1 ∉ S}.ncard) →
    ∃ col : E → ℕ, (∀ j x, {i : E × Fin 2 | col i.1 = j ∧ lab i.1 i.2 = x}.ncard ∈ ({0, 2} : Set ℕ)) ∧
      ∀ i i' : E × Fin 2, i ≠ i' → col i.1 = col i'.1 → lab i.1 i.2 = lab i'.1 i'.2 →
        prt i.1 i.2 ≠ prt i'.1 i'.2 := by
  intro E _ lab prt h1 h2 h3
  obtain ⟨col, hcol⟩ := Circuits.C5 (E := E) lab prt h1 h2 h3
  exact ⟨col, fun j x => (hcol j).1 x,
    fun i i' hne hc hl => (hcol (col i.1)).2 i i' hne rfl hc.symm hl⟩
end OverfullExplicit.Leaves.Circuits
end

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R2_H1_R2_H2_R1_H1_R1.H1 :=
  OverfullExplicit.Leaves.Circuits.C5_site
