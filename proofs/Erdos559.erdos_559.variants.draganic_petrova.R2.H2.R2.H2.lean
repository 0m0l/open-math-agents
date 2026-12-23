import OMAReductions.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R2
import Mathlib

-- Step Erdos559.erdos_559.variants.draganic_petrova.R2.H2.R2.H2: Case II of Draganic-Petrova (block host and pair host), from any host engine and Lemma 5.13.
-- Credit: @fufufuyangyang-stack

open SimpleGraph
open scoped Classical
namespace OMA
section Basics
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def nbr (F : SimpleGraph V) (X : Finset V) : Finset V :=
 Finset.univ.filter (fun y => ∃ x ∈ X, F.Adj x y)
lemma mem_nbr {F : SimpleGraph V} {X : Finset V} {y : V} :
  y ∈ nbr F X ↔ ∃ x ∈ X, F.Adj x y := by
 classical simp [nbr]
lemma nbr_mono {F : SimpleGraph V} {A B : Finset V} (h : A ⊆ B) : nbr F A ⊆ nbr F B := by
 classical
 intro y hy
 rw [mem_nbr] at hy ⊢
 exact ⟨hy.choose, h hy.choose_spec.1, hy.choose_spec.2⟩
lemma nbr_union (F : SimpleGraph V) (A B : Finset V) :
  nbr F (A ∪ B) = nbr F A ∪ nbr F B := by
 classical
 ext y
 simp only [mem_nbr, Finset.mem_union]
 constructor
 · rintro ⟨x, hx | hx, hxy⟩
   exacts [Or.inl ⟨x, hx, hxy⟩, Or.inr ⟨x, hx, hxy⟩]
 · rintro (⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩)
   · exact ⟨x, Or.inl hx, hxy⟩
   · exact ⟨x, Or.inr hx, hxy⟩
lemma nbr_empty (F : SimpleGraph V) : nbr F ∅ = ∅ := by
 classical
 ext y
 simp [mem_nbr]
noncomputable def ext (F : SimpleGraph V) (X : Finset V) : Finset V := nbr F X \ X
noncomputable def extIn (F : SimpleGraph V) (W X : Finset V) : Finset V := (nbr F X \ X) ∩ W
lemma nbr_sdiff_submod (F : SimpleGraph V) (W A B : Finset V) :
  (nbr F (A ∪ B) \ W).card + (nbr F (A ∩ B) \ W).card ≤
   (nbr F A \ W).card + (nbr F B \ W).card := by
 classical
 have hun : nbr F (A ∪ B) \ W = (nbr F A \ W) ∪ (nbr F B \ W) := by
  rw [nbr_union, Finset.union_sdiff_distrib]
 have hsub : nbr F (A ∩ B) \ W ⊆ (nbr F A \ W) ∩ (nbr F B \ W) := by
  intro y hy
  simp only [Finset.mem_sdiff, mem_nbr, Finset.mem_inter] at hy ⊢
  obtain ⟨⟨x, hx, hxy⟩, hyW⟩ := hy
  exact ⟨⟨⟨x, hx.1, hxy⟩, hyW⟩, ⟨x, hx.2, hxy⟩, hyW⟩
 have h' : (nbr F (A ∩ B) \ W).card ≤ ((nbr F A \ W) ∩ (nbr F B \ W)).card :=
  Finset.card_le_card hsub
 have h := Finset.card_union_add_card_inter (nbr F A \ W) (nbr F B \ W)
 rw [hun]
 omega
lemma nbr_card_le_insert (F : SimpleGraph V) (X W : Finset V) (y : V) :
  (nbr F X \ W).card ≤ (nbr F X \ insert y W).card + 1 := by
 classical
 have h : nbr F X \ insert y W = (nbr F X \ W) \ {y} := by
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  tauto
 rw [h]
 have hcard := Finset.card_le_card_sdiff_add_card (s := nbr F X \ W) (t := ({y} : Finset V))
 simpa using hcard
def IsExpOn (F : SimpleGraph V) (U : Finset V) (s k : ℕ) : Prop :=
 ∀ X : Finset V, X ⊆ U → X.card ≤ s → k * X.card ≤ (extIn F U X).card
end Basics
section Embed
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {β : Type*} [Fintype β] [DecidableEq β]
noncomputable def Dsum (T : SimpleGraph β) (S : Finset β) (φ : β → V) (X : Finset V) : ℕ :=
 ∑ a ∈ S, if φ a ∈ X then (S.filter (fun b => T.Adj a b)).card else 0
lemma Dsum_empty (T : SimpleGraph β) (S : Finset β) (φ : β → V) : Dsum T S φ ∅ = 0 := by
 classical simp [Dsum]
def Inv (F : SimpleGraph V) (T : SimpleGraph β) (S : Finset β) (φ : β → V) (d n : ℕ) : Prop :=
 ∀ X : Finset V, X.card ≤ 2 * n →
  (d + 1) * X.card ≤ (nbr F X \ S.image φ).card + Dsum T S φ X
def Tight (F : SimpleGraph V) (T : SimpleGraph β) (S : Finset β) (φ : β → V) (d n : ℕ)
  (X : Finset V) : Prop :=
 (d + 1) * X.card = (nbr F X \ S.image φ).card + Dsum T S φ X
lemma Dsum_union_inter (T : SimpleGraph β) (S : Finset β) (φ : β → V) (A B : Finset V) :
  Dsum T S φ (A ∪ B) + Dsum T S φ (A ∩ B) = Dsum T S φ A + Dsum T S φ B := by
 classical
 simp only [Dsum, ← Finset.sum_add_distrib]
 refine Finset.sum_congr rfl (fun a _ => ?_)
 by_cases hA : φ a ∈ A <;> by_cases hB : φ a ∈ B <;> simp [hA, hB]
lemma Dsum_collapse (T : SimpleGraph β) (S : Finset β) (φ : β → V) (X : Finset V)
  {u : β} (hu : u ∈ S) (hXu : φ u ∉ X)
  (hinj : ∀ a ∈ S, ∀ b ∈ S, φ a = φ b → a = b) :
  Dsum T S φ (insert (φ u) X) = Dsum T S φ X + (S.filter (fun b => T.Adj u b)).card := by
 classical
 have hpt : ∀ a ∈ S,
   (if φ a ∈ insert (φ u) X then (S.filter (fun b => T.Adj a b)).card else 0)
    = (if φ a ∈ X then (S.filter (fun b => T.Adj a b)).card else 0)
     + (if φ a = φ u then (S.filter (fun b => T.Adj a b)).card else 0) := by
  intro a _
  by_cases hX : φ a ∈ X
  · have h1 : φ a ∈ insert (φ u) X := Finset.mem_insert_of_mem hX
    have h2 : φ a ≠ φ u := fun h => hXu (h ▸ hX)
    simp [h1, hX, h2]
  · by_cases he : φ a = φ u
    · rw [he] at hX ⊢
      simp [hX]
    · have h1 : ¬ (φ a ∈ insert (φ u) X) := by
       simp only [Finset.mem_insert, not_or]
       exact ⟨he, hX⟩
      simp [h1, hX, he]
 have hcollapse : (∑ a ∈ S, if φ a = φ u then (S.filter (fun b => T.Adj a b)).card else 0)
   = (S.filter (fun b => T.Adj u b)).card := by
  rw [Finset.sum_eq_single u]
  · simp
  · intro b hb hbu
    have hne : φ b ≠ φ u := fun h => hbu (hinj b hb u hu h)
    simp [hne]
  · intro h; exact absurd hu h
 unfold Dsum
 rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, hcollapse]
lemma tight_card_le (F : SimpleGraph V) (T : SimpleGraph β) (S : Finset β) (φ : β → V) (d n : ℕ)
  (hexp : ∀ X : Finset V, X.card ≤ 2 * n → (d + 2) * X.card ≤ (ext F X).card)
  {X : Finset V} (hX : Tight F T S φ d n X) (hc : X.card ≤ 2 * n) :
  X.card ≤ S.card := by
 classical
 have h2 : (d + 2) * X.card ≤ (ext F X).card := hexp X hc
 have h3 : (ext F X).card ≤ (nbr F X).card := Finset.card_le_card Finset.sdiff_subset
 have h4 : (nbr F X).card ≤ (nbr F X \ S.image φ).card + (S.image φ).card :=
  Finset.card_le_card_sdiff_add_card
 have h5 : (S.image φ).card ≤ S.card := Finset.card_image_le
 have h6 : (nbr F X \ S.image φ).card + Dsum T S φ X = (d + 1) * X.card := hX.symm
 have hmul : (d + 2) * X.card = (d + 1) * X.card + X.card := by ring
 omega
lemma tight_union (F : SimpleGraph V) (T : SimpleGraph β) (S : Finset β) (φ : β → V) (d n : ℕ)
  (hexp : ∀ X : Finset V, X.card ≤ 2 * n → (d + 2) * X.card ≤ (ext F X).card)
  (hS : S.card ≤ n)
  (hInv : Inv F T S φ d n) {A B : Finset V}
  (hA : Tight F T S φ d n A) (hB : Tight F T S φ d n B)
  (hAn : A.card ≤ n) (hBn : B.card ≤ n) :
  Tight F T S φ d n (A ∪ B) ∧ (A ∪ B).card ≤ n := by
 classical
 unfold Tight at hA hB ⊢
 have hca : (A ∪ B).card ≤ 2 * n := by
  have h := Finset.card_union_le A B
  omega
 have hci : (A ∩ B).card ≤ 2 * n := by
  have h1 : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  omega
 have hIA := hInv (A ∪ B) hca
 have hIB := hInv (A ∩ B) hci
 have hsub := nbr_sdiff_submod F (S.image φ) A B
 have hmod := Dsum_union_inter T S φ A B
 have hci2 := Finset.card_union_add_card_inter A B
 have hkeyN : (d + 1) * (A ∪ B).card + (d + 1) * (A ∩ B).card
   = (d + 1) * A.card + (d + 1) * B.card := by
  rw [← Nat.mul_add, ← Nat.mul_add, hci2]
 have htight : (d + 1) * (A ∪ B).card
   = (nbr F (A ∪ B) \ S.image φ).card + Dsum T S φ (A ∪ B) := by
  have hle : (nbr F (A ∪ B) \ S.image φ).card + Dsum T S φ (A ∪ B)
    + ((nbr F (A ∩ B) \ S.image φ).card + Dsum T S φ (A ∩ B))
    ≤ (d + 1) * (A ∪ B).card + (d + 1) * (A ∩ B).card := by
   rw [hkeyN, hA, hB]
   omega
  have hge : (d + 1) * (A ∪ B).card + (d + 1) * (A ∩ B).card
    ≤ (nbr F (A ∪ B) \ S.image φ).card + Dsum T S φ (A ∪ B)
     + ((nbr F (A ∩ B) \ S.image φ).card + Dsum T S φ (A ∩ B)) := by
   omega
  have heq := le_antisymm hle hge
  omega
 exact ⟨htight, (tight_card_le F T S φ d n hexp htight hca).trans hS⟩
lemma Dsum_insert_vertex (T : SimpleGraph β) (S : Finset β) (φ : β → V) (v : β) (y : V)
  (X : Finset V) (hv : v ∉ S) :
  Dsum T (insert v S) (Function.update φ v y) X
   = Dsum T S φ X + (if y ∈ X then (S.filter (fun b => T.Adj v b)).card else 0)
    + (S.filter (fun a => T.Adj a v ∧ φ a ∈ X)).card := by
 classical
 have hψ : ∀ a ∈ S, Function.update φ v y a = φ a := fun a ha =>
  Function.update_of_ne (fun h => hv (by rw [← h]; exact ha)) y φ
 have hcard : ∀ a : β, ((insert v S).filter (fun b => T.Adj a b)).card
   = (S.filter (fun b => T.Adj a b)).card + (if T.Adj a v then 1 else 0) := by
  intro a
  rw [Finset.filter_insert]
  by_cases ha : T.Adj a v
  · rw [if_pos ha, if_pos ha, Finset.card_insert_of_notMem (by simp [hv])]
  · rw [if_neg ha, if_neg ha, Nat.add_zero]
 have hvterm : ((insert v S).filter (fun b => T.Adj v b)).card
   = (S.filter (fun b => T.Adj v b)).card := by
  rw [hcard v, if_neg (SimpleGraph.irrefl T), Nat.add_zero]
 unfold Dsum
 rw [Finset.sum_insert hv, Function.update_self, hvterm]
 have hstep : ∀ a ∈ S,
   (if Function.update φ v y a ∈ X then ((insert v S).filter (fun b => T.Adj a b)).card else 0)
    = (if φ a ∈ X then (S.filter (fun b => T.Adj a b)).card else 0)
     + (if T.Adj a v ∧ φ a ∈ X then 1 else 0) := by
  intro a ha
  rw [hψ a ha, hcard a]
  by_cases hX : φ a ∈ X <;> by_cases hav : T.Adj a v <;> simp [hX, hav]
 have hsum2 : (∑ a ∈ S, (if T.Adj a v ∧ φ a ∈ X then 1 else 0))
   = (S.filter (fun a => T.Adj a v ∧ φ a ∈ X)).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
 rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, hsum2]
 omega
lemma fail_set (F : SimpleGraph V) (T : SimpleGraph β) (S : Finset β) (φ : β → V) (d n : ℕ)
  (v : β) (y : V) (hv : v ∉ S) (hInv : Inv F T S φ d n)
  (hyW : y ∉ S.image φ)
  (hfail : ¬ Inv F T (insert v S) (Function.update φ v y) d n) :
  ∃ X : Finset V, X.card ≤ 2 * n ∧ Tight F T S φ d n X ∧ y ∈ nbr F X ∧
   Disjoint X ((S.filter (fun b => T.Adj v b)).image φ) := by
 classical
 have hfail' : ∃ X : Finset V, X.card ≤ 2 * n ∧
   ¬ ((d + 1) * X.card ≤ (nbr F X \ (insert v S).image (Function.update φ v y)).card
     + Dsum T (insert v S) (Function.update φ v y) X) := by
  have h := hfail
  simp only [Inv, not_forall] at h
  obtain ⟨X, hXc, hXf⟩ := h
  exact ⟨X, hXc, hXf⟩
 obtain ⟨X, hXc, hXf⟩ := hfail'
 have hDv := Dsum_insert_vertex T S φ v y X hv
 have hWnew : (insert v S).image (Function.update φ v y) = insert y (S.image φ) := by
  rw [Finset.image_insert, Function.update_self]
  congr 1
  exact Finset.image_congr (fun a ha =>
   Function.update_of_ne (fun h => hv (by rw [← h]; exact ha)) y φ)
 rw [hDv, hWnew] at hXf
 set P : ℕ := (if y ∈ X then (S.filter (fun b => T.Adj v b)).card else 0) with hP
 set Q : ℕ := (S.filter (fun a => T.Adj a v ∧ φ a ∈ X)).card with hQ
 have hI := hInv X hXc
 have hA := nbr_card_le_insert F X (S.image φ) y
 have hlt := not_le.mp hXf
 have hPQ : P + Q = 0 := by omega
 have hP0 : (if y ∈ X then (S.filter (fun b => T.Adj v b)).card else 0) = 0 := by omega
 have hQ0 : Q = 0 := by omega
 have hyNbr : y ∈ nbr F X := by
  by_contra hyN
  have hsame : nbr F X \ insert y (S.image φ) = nbr F X \ S.image φ := by
   ext z
   simp only [Finset.mem_sdiff, Finset.mem_insert]
   constructor
   · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (Or.inr h)⟩
   · rintro ⟨h1, h2⟩
     refine ⟨h1, ?_⟩
     rintro (rfl | h3)
     · exact hyN h1
     · exact h2 h3
  rw [hsame] at hlt
  omega
 have htight : Tight F T S φ d n X := by
  have hmemy : y ∈ nbr F X \ S.image φ := Finset.mem_sdiff.mpr ⟨hyNbr, hyW⟩
  have hcard1 : (nbr F X \ S.image φ).card = (nbr F X \ insert y (S.image φ)).card + 1 := by
   rw [Finset.sdiff_insert]
   exact (Finset.card_erase_add_one hmemy).symm
  unfold Tight
  omega
 refine ⟨X, hXc, htight, hyNbr, ?_⟩
 rw [Finset.disjoint_left]
 intro a haX haIm
 obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp haIm
 have hb' : b ∈ S.filter (fun a => T.Adj a v ∧ φ a ∈ X) :=
  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2.symm, haX⟩
 have hpos := Finset.card_pos.mpr ⟨b, hb'⟩
 omega
lemma extend_step (F : SimpleGraph V) (T : SimpleGraph β) (d n : ℕ)
  (hexp : ∀ X : Finset V, X.card ≤ 2 * n → (d + 2) * X.card ≤ (ext F X).card)
  (hn : 1 ≤ n) (hdeg : ∀ v : β, (Finset.univ.filter (fun b => T.Adj v b)).card ≤ d)
  (S : Finset β) (φ : β → V) (v u : β)
  (hinj : ∀ a ∈ S, ∀ b ∈ S, φ a = φ b → a = b)
  (hhom : ∀ a ∈ S, ∀ b ∈ S, T.Adj a b → F.Adj (φ a) (φ b))
  (hInv : Inv F T S φ d n)
  (hS : S.card ≤ n) (hv : v ∉ S) (hu : u ∈ S) (hadj : T.Adj u v)
  (hleaf : ∀ b ∈ S, T.Adj v b → b = u) :
  ∃ φ' : β → V,
   (∀ a ∈ insert v S, ∀ b ∈ insert v S, φ' a = φ' b → a = b) ∧
   (∀ a ∈ insert v S, ∀ b ∈ insert v S, T.Adj a b → F.Adj (φ' a) (φ' b)) ∧
   Inv F T (insert v S) φ' d n := by
 classical
 have huniqS : ∀ a ∈ S, a ≠ u → φ a ≠ φ u := fun a ha hne h => hne (hinj a ha u hu h)
 have hdegS : (S.filter (fun b => T.Adj u b)).card ≤ d := (card_filter_adj_le T S u).trans (hdeg u)
 have hY : (nbr F {φ u} \ S.image φ).Nonempty := by
  have h1 := hInv ({φ u} : Finset V) (by simp only [Finset.card_singleton]; omega)
  have h2 : Dsum T S φ {φ u} = (S.filter (fun b => T.Adj u b)).card := by
   have hcol := Dsum_collapse (T := T) (S := S) (φ := φ) (X := ∅) (u := u) hu
    (by simp) hinj
   rw [Dsum_empty, Nat.zero_add] at hcol
   simpa using hcol
  rw [h2, Finset.card_singleton, Nat.mul_one] at h1
  have : 0 < (nbr F {φ u} \ S.image φ).card := by omega
  exact Finset.card_pos.mp this
 have hinjU : ∀ y ∈ nbr F {φ u} \ S.image φ, ∀ a ∈ insert v S, ∀ b ∈ insert v S,
   Function.update φ v y a = Function.update φ v y b → a = b := by
  intro y hy a ha b hb hab
  have hyW : y ∉ S.image φ := (Finset.mem_sdiff.mp hy).2
  have key : ∀ x ∈ S, Function.update φ v y x = φ x := fun x hx =>
   Function.update_of_ne (fun hh => hv (by rw [← hh]; exact hx)) y φ
  rcases Finset.mem_insert.mp ha with hva | haS
  · rcases Finset.mem_insert.mp hb with hvb | hbS
    · rw [hva, hvb]
    · exfalso
      rw [hva, Function.update_self, key b hbS] at hab
      exact hyW (by rw [hab]; exact Finset.mem_image_of_mem φ hbS)
  · rcases Finset.mem_insert.mp hb with hvb | hbS
    · exfalso
      rw [hvb, Function.update_self, key a haS] at hab
      exact hyW (by rw [← hab]; exact Finset.mem_image_of_mem φ haS)
    · rw [key a haS, key b hbS] at hab
      exact hinj a haS b hbS hab
 have hhomU : ∀ y ∈ nbr F {φ u} \ S.image φ, ∀ a ∈ insert v S, ∀ b ∈ insert v S,
   T.Adj a b → F.Adj (Function.update φ v y a) (Function.update φ v y b) := by
  intro y hy a ha b hb hab
  have hyN : F.Adj y (φ u) := by
   obtain ⟨x, hx, hxy⟩ := mem_nbr.mp (Finset.mem_sdiff.mp hy).1
   rw [Finset.mem_singleton] at hx
   rw [hx] at hxy
   exact hxy.symm
  have key : ∀ x ∈ S, Function.update φ v y x = φ x := fun x hx =>
   Function.update_of_ne (fun hh => hv (by rw [← hh]; exact hx)) y φ
  rcases Finset.mem_insert.mp ha with hva | haS
  · rcases Finset.mem_insert.mp hb with hvb | hbS
    · rw [hva, hvb] at hab
      exact absurd hab (SimpleGraph.irrefl T)
    · rw [hva] at hab ⊢
      rw [Function.update_self, key b hbS]
      rw [hleaf b hbS hab]
      exact hyN
  · rcases Finset.mem_insert.mp hb with hvb | hbS
    · rw [hvb] at hab ⊢
      rw [Function.update_self, key a haS]
      rw [hleaf a haS hab.symm]
      exact hyN.symm
    · rw [key a haS, key b hbS]
      exact hhom a haS b hbS hab
 by_contra hcon
 rw [not_exists] at hcon
 have hconU : ∀ y ∈ nbr F {φ u} \ S.image φ,
   ¬ Inv F T (insert v S) (Function.update φ v y) d n := by
  intro y hy hInv'
  exact hcon (Function.update φ v y) ⟨hinjU y hy, hhomU y hy, hInv'⟩
 set fam : Finset (Finset V) := (Finset.univ : Finset (Finset V)).filter
  (fun X => X.card ≤ 2 * n ∧ Tight F T S φ d n X ∧
   Disjoint X ((S.filter (fun b => T.Adj v b)).image φ)) with hfam
 have hmem : ∀ X ∈ fam, X.card ≤ 2 * n ∧ Tight F T S φ d n X ∧
   Disjoint X ((S.filter (fun b => T.Adj v b)).image φ) := by
  intro X hX
  simp only [hfam, Finset.mem_filter, Finset.mem_univ, true_and] at hX
  exact hX
 have hXn : ∀ X ∈ fam, X.card ≤ n := fun X hX =>
  (tight_card_le F T S φ d n hexp (hmem X hX).2.1 (hmem X hX).1).trans hS
 have hunion : ∀ t : Finset (Finset V), t ⊆ fam →
   Tight F T S φ d n (t.sup id) ∧ (t.sup id).card ≤ n := by
  intro t
  induction t using Finset.induction_on with
  | empty =>
   intro _
   constructor
   · unfold Tight
     simp [Finset.sup_empty, Dsum_empty, nbr_empty]
   · rw [Finset.sup_empty]
     simp
  | insert a t hat ih =>
   intro ht
   have ha : a ∈ fam := ht (Finset.mem_insert_self a t)
   have ht' : t ⊆ fam := fun x hx => ht (Finset.mem_insert_of_mem hx)
   have h1 := ih ht'
   have h2 : Tight F T S φ d n a := (hmem a ha).2.1
   have h3 : a.card ≤ n := hXn a ha
   rw [Finset.sup_insert]
   exact tight_union F T S φ d n hexp hS hInv h2 h1.1 h3 h1.2
 have hXstarTight : Tight F T S φ d n (fam.sup id) := (hunion fam (Finset.Subset.refl fam)).1
 have hXstarN : (fam.sup id).card ≤ n := (hunion fam (Finset.Subset.refl fam)).2
 have hXstarDisj : Disjoint (fam.sup id) ((S.filter (fun b => T.Adj v b)).image φ) := by
  rw [Finset.disjoint_left]
  intro a haX haIm
  rw [Finset.mem_sup] at haX
  obtain ⟨b, hb, hab⟩ := haX
  exact Finset.disjoint_left.mp (hmem b hb).2.2 hab haIm
 have hcov : ∀ y ∈ nbr F {φ u} \ S.image φ, y ∈ nbr F (fam.sup id) := by
  intro y hy
  have hyW : y ∉ S.image φ := (Finset.mem_sdiff.mp hy).2
  obtain ⟨X, hXc, hXt, hyN, hXd⟩ :=
   fail_set F T S φ d n v y hv hInv hyW (hconU y hy)
  have hXf : X ∈ fam := by
   simp only [hfam, Finset.mem_filter, Finset.mem_univ, true_and]
   exact ⟨hXc, hXt, hXd⟩
  exact nbr_mono (Finset.le_sup (f := id) hXf) hyN
 have hXu : φ u ∉ fam.sup id := by
  intro hmem'
  exact Finset.disjoint_left.mp hXstarDisj hmem'
   (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hadj.symm⟩, rfl⟩)
 have hsub : nbr F (insert (φ u) (fam.sup id)) \ S.image φ
   ⊆ nbr F (fam.sup id) \ S.image φ := by
  intro z hz
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hz
  refine Finset.mem_sdiff.mpr ⟨?_, h2⟩
  rw [← Finset.singleton_union, nbr_union] at h1
  rcases Finset.mem_union.mp h1 with h1 | h1
  · exact hcov z (Finset.mem_sdiff.mpr ⟨h1, h2⟩)
  · exact h1
 have hdegS' : (S.filter (fun b => T.Adj u b)).card + 1 ≤ d := by
  have h1 : (S.filter (fun b => T.Adj u b)).card + 1
    = ((insert v S).filter (fun b => T.Adj u b)).card := by
   rw [Finset.filter_insert, if_pos hadj, Finset.card_insert_of_notMem]
   simp only [Finset.mem_filter, hv, false_and, not_false_eq_true]
  rw [h1]
  exact (card_filter_adj_le T (insert v S) u).trans (hdeg u)
 have hXc : (insert (φ u) (fam.sup id)).card ≤ 2 * n := by
  rw [Finset.card_insert_of_notMem hXu]
  omega
 have hI := hInv (insert (φ u) (fam.sup id)) hXc
 have hcollapse := Dsum_collapse (T := T) (S := S) (φ := φ) (X := fam.sup id) hu hXu hinj
 have hNbrle : (nbr F (insert (φ u) (fam.sup id)) \ S.image φ).card
   ≤ (nbr F (fam.sup id) \ S.image φ).card :=
  Finset.card_le_card hsub
 have hins : (insert (φ u) (fam.sup id)).card = (fam.sup id).card + 1 :=
  Finset.card_insert_of_notMem hXu
 unfold Tight at hXstarTight
 rw [hcollapse] at hI
 have hL : (d + 1) * (insert (φ u) (fam.sup id)).card
   = (d + 1) * (fam.sup id).card + (d + 1) := by rw [hins, Nat.mul_succ]
 omega
theorem embed_tree (F : SimpleGraph V) (T : SimpleGraph β) (d n : ℕ)
  (hexp : ∀ X : Finset V, X.card ≤ 2 * n → (d + 2) * X.card ≤ (ext F X).card)
  (hn : 1 ≤ n) (hV : Nonempty V) (hT : T.IsTree)
  (hdeg : ∀ v : β, (Finset.univ.filter (fun b => T.Adj v b)).card ≤ d)
  (hcard : Fintype.card β ≤ n) :
  ∃ φ : β → V, Function.Injective φ ∧ ∀ a b, T.Adj a b → F.Adj (φ a) (φ b) := by
 classical
 have key : ∀ i : ℕ, ∀ S : Finset β, S.card = i → (T.induce (↑S : Set β)).Connected →
   ∃ φ : β → V, (∀ a ∈ S, ∀ b ∈ S, φ a = φ b → a = b) ∧
    (∀ a ∈ S, ∀ b ∈ S, T.Adj a b → F.Adj (φ a) (φ b)) ∧ Inv F T S φ d n := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
   intro S hScard hconn
   rcases Nat.eq_or_lt_of_le (Nat.zero_le i) with h0 | hpos
   · have hS0 : S.card = 0 := by omega
     rw [Finset.card_eq_zero] at hS0
     subst hS0
     exact absurd hconn.nonempty (by simp)
   rcases Nat.lt_or_ge 1 i with h2 | h1
   · obtain ⟨v, hvS, u, huS, hne, hadjv, huniq, hconn'⟩ :=
      peel_leaf T S hT hconn (by omega)
     have hu' : u ∈ S.erase v := Finset.mem_erase.mpr ⟨hne, huS⟩
     have hv' : v ∉ S.erase v := by simp
     have hcard' : (S.erase v).card = i - 1 := by
      rw [Finset.card_erase_of_mem hvS, hScard]
     obtain ⟨φ, hinj, hhom, hInv⟩ := ih (i - 1) (by omega) (S.erase v) hcard' hconn'
     obtain ⟨φ', hinj', hhom', hInv'⟩ :=
      extend_step F T d n hexp hn hdeg (S.erase v) φ v u hinj hhom hInv
       (by
        have hle : i ≤ Fintype.card β := hScard ▸ Finset.card_le_univ S
        rw [hcard']
        omega) hv' hu' hadjv (by
        intro b hb hba
        exact huniq b (Finset.mem_erase.mp hb).2 hba)
     refine ⟨φ', ?_, ?_, ?_⟩
     · intro a ha b hb
       refine hinj' a ?_ b ?_
       · rw [Finset.insert_erase hvS]; exact ha
       · rw [Finset.insert_erase hvS]; exact hb
     · intro a ha b hb
       refine hhom' a ?_ b ?_
       · rw [Finset.insert_erase hvS]; exact ha
       · rw [Finset.insert_erase hvS]; exact hb
     · have h : insert v (S.erase v) = S := Finset.insert_erase hvS
       rw [h] at hInv'
       exact hInv'
   ·
    have hi1 : i = 1 := by omega
    have hS1 : S.card = 1 := by omega
    obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hS1
    refine ⟨fun _ => hV.some, ?_, ?_, ?_⟩
    · intro a ha b hb _
      rw [Finset.mem_singleton] at ha hb
      rw [ha, hb]
    · intro a ha b hb hab
      rw [Finset.mem_singleton] at ha hb
      rw [ha, hb] at hab
      exact absurd hab (SimpleGraph.irrefl T)
    · intro X hXc
      have himg : ({(r)} : Finset β).image (fun _ => hV.some) = {hV.some} := by simp
      have hD : Dsum T {r} (fun _ => hV.some) X = 0 := by
       rw [Dsum, Finset.sum_singleton]
       simp [SimpleGraph.irrefl T]
      rw [himg, hD, Nat.add_zero]
      have h1 : (d + 2) * X.card ≤ (nbr F X).card := by
       have h2 := hexp X hXc
       have h3 : (ext F X).card ≤ (nbr F X).card :=
        Finset.card_le_card Finset.sdiff_subset
       exact h2.trans h3
      have h4 : (nbr F X).card ≤ (nbr F X \ {hV.some}).card + 1 := by
       have h5 := nbr_card_le_insert F X ∅ hV.some
       simpa using h5
      have hmul : (d + 2) * X.card = (d + 1) * X.card + X.card := by ring
      rcases Nat.eq_zero_or_pos X.card with hz | hzp
      · rw [hz, Nat.mul_zero]
        exact Nat.zero_le _
      · omega
 have hconnUniv : (T.induce (↑(Finset.univ : Finset β) : Set β)).Connected := by
  rw [Finset.coe_univ]
  exact (SimpleGraph.induceUnivIso T).connected_iff.mpr hT.connected
 obtain ⟨φ, hinj, hhom, _⟩ := key (Fintype.card β) Finset.univ rfl hconnUniv
 refine ⟨φ, ?_, ?_⟩
 · intro a b hab
   exact hinj a (Finset.mem_univ a) b (Finset.mem_univ b) hab
 · intro a b hab
   exact hhom a (Finset.mem_univ a) b (Finset.mem_univ b) hab
end Embed
section Bridge
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {β : Type*} [Fintype β] [DecidableEq β]
def Expander (F : SimpleGraph α) (d n : ℕ) : Prop :=
 ∀ X : Finset α, X.card ≤ 2 * n → (d + 2) * X.card ≤ (ext F X).card
lemma image_ext_induce (F : SimpleGraph α) (U : Finset α) (X : Finset ↥U) :
  (ext (F.induce (U : Set α)) X).image Subtype.val = extIn F U (X.image Subtype.val) := by
 classical
 ext z
 simp only [ext, extIn, Finset.mem_image, Finset.mem_sdiff, Finset.mem_inter, mem_nbr]
 constructor
 · rintro ⟨y, ⟨⟨x, hx, hxy⟩, hyX⟩, rfl⟩
   refine ⟨⟨⟨x.1, ⟨x, hx, rfl⟩, hxy⟩, ?_⟩, y.2⟩
   rintro ⟨x', hx', hx'z⟩
   exact hyX (Subtype.ext hx'z ▸ hx')
 · rintro ⟨⟨⟨x', hx', hxz⟩, hzX⟩, hzU⟩
   obtain ⟨x, hx, rfl⟩ := hx'
   exact ⟨⟨z, hzU⟩, ⟨⟨x, hx, hxz⟩, fun hy => hzX ⟨(⟨z, hzU⟩ : ↥U), hy, rfl⟩⟩, rfl⟩
lemma card_ext_induce (F : SimpleGraph α) (U : Finset α) (X : Finset ↥U) :
  (ext (F.induce (U : Set α)) X).card = (extIn F U (X.image Subtype.val)).card := by
 have h := congrArg Finset.card (image_ext_induce F U X)
 rwa [Finset.card_image_of_injective _ Subtype.val_injective] at h
lemma expander_induce {F : SimpleGraph α} {U : Finset α} {d n : ℕ}
  (h : IsExpOn F U (2 * n) (d + 2)) : Expander (F.induce (U : Set α)) d n := by
 classical
 intro X hX
 have himg : X.image Subtype.val ⊆ U := by
  intro z hz
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
  exact y.2
 have hcard : (X.image Subtype.val).card = X.card :=
  Finset.card_image_of_injective _ Subtype.val_injective
 have hstep := h _ himg (by rw [hcard]; exact hX)
 rw [hcard] at hstep
 rw [card_ext_induce]
 exact hstep
lemma isContained_of_expander {F : SimpleGraph α} {T : SimpleGraph β} {d n : ℕ}
  (hexp : Expander F d n) (hn : 1 ≤ n) (hV : Nonempty α) (hT : T.IsTree)
  (hdeg : ∀ v : β, (Finset.univ.filter (fun b => T.Adj v b)).card ≤ d)
  (hcard : Fintype.card β ≤ n) : SimpleGraph.IsContained T F := by
 obtain ⟨φ, hinj, hhom⟩ := embed_tree F T d n hexp hn hV hT hdeg hcard
 exact ⟨SimpleGraph.Copy.mk ⟨φ, fun {a b} h => hhom a b h⟩ hinj⟩
end Bridge
section Sparse
end Sparse
section Count
end Count
end OMA
namespace DPBlowup
open Finset
variable {β V : Type*} [Fintype β] [DecidableEq β] [DecidableEq V]
 (F : SimpleGraph β) [DecidableRel F.Adj] (H : SimpleGraph V) [DecidableRel H.Adj]
 (I : β → Finset V) (t b : ℕ)
end DPBlowup
namespace DPTruncation
open Finset
section Slots
variable {α ι V : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι] [DecidableEq V]
end Slots
section Tree
variable {β : Type*} [Fintype β] [DecidableEq β] (r : β) (par : β → β) (dep : β → ℕ)
def ch (x : β) : Finset β := univ.filter fun u => u ≠ r ∧ par u = x
def anchor (w : β) : β := if w = r then r else if Odd (dep w) then par (par w) else par w
variable {r par dep}
omit [Fintype β] in
lemma anchor_mem (hpr : par r = r)
  (hdep : ∀ u, u ≠ r → dep u = dep (par u) + 1) (w : β) :
  anchor r par dep w = r ∨ Odd (dep (anchor r par dep w)) := by
 unfold anchor
 by_cases hw : w = r
 · simp [hw]
 rw [if_neg hw]
 have h1 := hdep w hw
 by_cases ho : Odd (dep w)
 · rw [if_pos ho]
   by_cases hp : par w = r
   · left; rw [hp, hpr]
   · right
     have h2 := hdep (par w) hp
     rw [Nat.odd_iff] at ho ⊢
     omega
 · rw [if_neg ho]
   right
   rw [Nat.not_odd_iff_even, Nat.even_iff] at ho
   rw [Nat.odd_iff]
   omega
lemma mem_pop (hpr : par r = r) (w : β) :
  w ∈ ({anchor r par dep w} ∪ ch r par (anchor r par dep w)) ∪
   (ch r par (anchor r par dep w)).biUnion (ch r par) := by
 unfold anchor
 by_cases hw : w = r
 · simp [hw]
 rw [if_neg hw]
 by_cases ho : Odd (dep w)
 · rw [if_pos ho]
   by_cases hp : par w = r
   · rw [hp, hpr]
     apply mem_union_left; apply mem_union_right
     exact mem_filter.mpr ⟨mem_univ _, hw, hp⟩
   · apply mem_union_right
     exact mem_biUnion.mpr ⟨par w, mem_filter.mpr ⟨mem_univ _, hp, rfl⟩,
      mem_filter.mpr ⟨mem_univ _, hw, rfl⟩⟩
 · rw [if_neg ho]
   apply mem_union_left; apply mem_union_right
   exact mem_filter.mpr ⟨mem_univ _, hw, rfl⟩
lemma card_pop_le {d : ℕ} (hch : ∀ x, #(ch r par x) ≤ d) (A : β) :
  #(({A} ∪ ch r par A) ∪ (ch r par A).biUnion (ch r par)) ≤ 1 + d + d * d := by
 refine (card_union_le _ _).trans ?_
 have h1 : #({A} ∪ ch r par A) ≤ 1 + d :=
  (card_union_le _ _).trans (by rw [card_singleton]; have := hch A; omega)
 have h2 : #((ch r par A).biUnion (ch r par)) ≤ d * d := by
  refine card_biUnion_le.trans ?_
  calc ∑ c ∈ ch r par A, #(ch r par c) ≤ ∑ _c ∈ ch r par A, d := sum_le_sum fun c _ => hch c
    _ = #(ch r par A) * d := by rw [sum_const, smul_eq_mul]
    _ ≤ d * d := Nat.mul_le_mul_right _ (hch A)
 omega
variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]
theorem truncation_embedding (k d s : ℕ) (G : SimpleGraph V) (C : ι → Finset V) (g : β → ι)
  (L₁ L₂ : β → Finset V)
  (hpr : par r = r) (hdr : dep r = 0) (hdep : ∀ u, u ≠ r → dep u = dep (par u) + 1)
  (hch : ∀ x, #(ch r par x) ≤ d) (hs : (1 + d + d * d) * k ≤ s)
  (hCd : ∀ i j, i ≠ j → Disjoint (C i) (C j))
  (hCc : ∀ i, ∀ a ∈ C i, ∀ b ∈ C i, a ≠ b → G.Adj a b)
  (hCs : ∀ i, s ≤ #(C i))
  (hg : ∀ x y, (x = r ∨ Odd (dep x)) → (y = r ∨ Odd (dep y)) → g x = g y → x = y)
  (hL : ∀ x, Odd (dep x) → L₁ x ⊆ C (g (par (par x))) ∧ L₂ x ⊆ C (g x) ∧
   s ≤ #(L₁ x) ∧ s ≤ #(L₂ x) ∧ ∀ a ∈ L₁ x, ∀ b ∈ L₂ x, G.Adj a b) :
  ∃ f : β × Fin k → V, Function.Injective f ∧
   ∀ x y : β × Fin k, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.1 ≠ r ∧ par x.1 = y.1) ∨
    (y.1 ≠ r ∧ par y.1 = x.1)) → G.Adj (f x) (f y) := by
 classical
 set A := anchor r par dep with hA
 let κ : β → ι := fun u => g (A u)
 let P : β → Finset V := fun u =>
  if u = r then C (g r) else if Odd (dep u) then L₁ u else L₂ (par u)
 have hpar_odd (u : β) (hu : u ≠ r) (he : ¬ Odd (dep u)) : Odd (dep (par u)) := by
  have := hdep u hu
  rw [Nat.not_odd_iff_even, Nat.even_iff] at he
  rw [Nat.odd_iff]; omega
 have hodd_ne (u : β) (ho : Odd (dep u)) : u ≠ r := by
  rintro rfl; rw [hdr] at ho; exact absurd ho (by decide)
 have hPC (u : β) : P u ⊆ C (κ u) := by
  simp only [P, κ, hA, anchor]
  by_cases hu : u = r
  · simp [hu]
  · rw [if_neg hu, if_neg hu]
    by_cases ho : Odd (dep u)
    · rw [if_pos ho, if_pos ho]; exact (hL u ho).1
    · rw [if_neg ho, if_neg ho]; exact (hL _ (hpar_odd u hu ho)).2.1
 have hPs (u : β) : s ≤ #(P u) := by
  simp only [P]
  by_cases hu : u = r
  · rw [if_pos hu]; exact hCs _
  · rw [if_neg hu]
    by_cases ho : Odd (dep u)
    · rw [if_pos ho]; exact (hL u ho).2.2.1
    · rw [if_neg ho]; exact (hL _ (hpar_odd u hu ho)).2.2.2.1
 have hpop (u : β) : #(univ.filter fun w => κ w = κ u) ≤ 1 + d + d * d := by
  refine le_trans (card_le_card fun w hw => ?_) (card_pop_le hch (A u))
  have hw' : A w = A u :=
   hg _ _ (anchor_mem hpr hdep w) (anchor_mem hpr hdep u) (mem_filter.mp hw).2
  have := mem_pop (dep := dep) hpr w
  rw [← hA, hw'] at this
  exact this
 let κ' : β × Fin k → ι := fun a => κ a.1
 let P' : β × Fin k → Finset V := fun a => P a.1
 have hcnt (a : β × Fin k) : #(univ.filter fun a' => κ' a' = κ' a) ≤ #(P' a) := by
  have e : (univ.filter fun a' : β × Fin k => κ' a' = κ' a) =
    (univ.filter fun w => κ w = κ a.1) ×ˢ (univ : Finset (Fin k)) := by
   ext ⟨w, i⟩; simp [κ']
  rw [e, card_product, card_univ, Fintype.card_fin]
  calc #(univ.filter fun w => κ w = κ a.1) * k ≤ (1 + d + d * d) * k :=
        Nat.mul_le_mul_right _ (hpop a.1)
    _ ≤ s := hs
    _ ≤ #(P' a) := hPs a.1
 obtain ⟨f, hfi, hfP⟩ :=
  exists_injective_slots κ' C P' (fun a => hPC a.1) hCd hcnt
 refine ⟨f, hfi, ?_⟩
 have hfC (a : β × Fin k) : f a ∈ C (κ a.1) := hPC a.1 (hfP a)
 have same (x y : β × Fin k) (hxy : x ≠ y) (hκ : κ x.1 = κ y.1) : G.Adj (f x) (f y) := by
  have hy := hfC y
  rw [← hκ] at hy
  exact hCc _ _ (hfC x) _ hy (fun h => hxy (hfi h))
 have up (x y : β × Fin k) (hx : x.1 ≠ r) (hp : par x.1 = y.1) : G.Adj (f x) (f y) := by
  have hxy : x ≠ y := by
   intro h; exact par_ne hdep hx (by rw [hp, h])
  by_cases ho : Odd (dep x.1)
  ·
   apply same x y hxy
   simp only [κ, hA, anchor, if_neg hx, if_pos ho]
   by_cases hy : y.1 = r
   · rw [if_pos hy, hp, hy, hpr]
   · rw [if_neg hy]
     have hye : ¬ Odd (dep y.1) := by
      have := hdep x.1 hx
      rw [hp] at this
      rw [Nat.odd_iff] at ho ⊢; omega
     rw [if_neg hye, hp]
  ·
   have hyo : Odd (dep y.1) := hp ▸ hpar_odd x.1 hx ho
   have hfx : f x ∈ L₂ y.1 := by
    have := hfP x
    simp only [P', P, if_neg hx, if_neg ho, hp] at this
    exact this
   have hfy : f y ∈ L₁ y.1 := by
    have := hfP y
    simp only [P', P, if_neg (hodd_ne _ hyo), if_pos hyo] at this
    exact this
   exact ((hL y.1 hyo).2.2.2.2 _ hfy _ hfx).symm
 rintro x y (⟨h1, h2⟩ | ⟨hx, hp⟩ | ⟨hy, hp⟩)
 · exact same x y (fun h => h2 (by rw [h])) (by rw [h1])
 · exact up x y hx hp
 · exact (up y x hy hp).symm
end Tree
section Rooting
variable {β : Type*} {T : SimpleGraph β} (hT : T.IsTree) (r : β)
noncomputable def rpath (u : β) : T.Walk u r := (hT.existsUnique_path u r).choose
lemma rpath_isPath (u : β) : (rpath hT r u).IsPath := (hT.existsUnique_path u r).choose_spec.1
lemma rpath_unique {u : β} (q : T.Walk u r) (hq : q.IsPath) : q = rpath hT r u :=
 (hT.existsUnique_path u r).choose_spec.2 q hq
noncomputable def rpar (u : β) : β := (rpath hT r u).snd
noncomputable def rdep (u : β) : ℕ := (rpath hT r u).length
lemma rpath_root : rpath hT r r = SimpleGraph.Walk.nil :=
 SimpleGraph.Walk.isPath_iff_eq_nil.mp (rpath_isPath hT r r)
lemma rpar_root : rpar hT r r = r := by
 unfold rpar; rw [rpath_root]; rfl
lemma rdep_root : rdep hT r r = 0 := by
 unfold rdep; rw [rpath_root]; rfl
lemma not_nil_rpath {u : β} (hu : u ≠ r) : ¬ (rpath hT r u).Nil := fun h => hu h.eq
lemma adj_rpar {u : β} (hu : u ≠ r) : T.Adj u (rpar hT r u) :=
 (rpath hT r u).adj_snd (not_nil_rpath hT r hu)
lemma rdep_eq {u : β} (hu : u ≠ r) : rdep hT r u = rdep hT r (rpar hT r u) + 1 := by
 have h := rpath_unique hT r (rpath hT r u).tail (rpath_isPath hT r u).tail
 unfold rdep rpar
 rw [← h, SimpleGraph.Walk.length_tail_add_one (not_nil_rpath hT r hu)]
lemma rpar_of_adj [DecidableEq β] {u v : β} (huv : T.Adj u v) (hv : v ≠ rpar hT r u) :
  v ≠ r ∧ rpar hT r v = u := by
 set p := rpath hT r u with hp
 have hns : v ∉ p.support := by
  intro hvs
  have hq : (p.takeUntil v hvs) = SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil := by
   have e1 := (hT.existsUnique_path u v).unique ((rpath_isPath hT r u).takeUntil hvs)
    (show (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil).IsPath by
     simpa using huv.ne)
   exact e1
  apply hv
  have hspec := p.take_spec hvs
  rw [hq] at hspec
  unfold rpar
  rw [← hp, ← hspec]
  simp
 have hw : (SimpleGraph.Walk.cons huv.symm p).IsPath :=
  (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨rpath_isPath hT r u, hns⟩
 refine ⟨fun h => hns (h ▸ p.end_mem_support), ?_⟩
 have e := rpath_unique hT r _ hw
 unfold rpar
 rw [← e, SimpleGraph.Walk.snd_cons]
lemma adj_iff_rpar [DecidableEq β] (u v : β) :
  T.Adj u v ↔ (u ≠ r ∧ rpar hT r u = v) ∨ (v ≠ r ∧ rpar hT r v = u) := by
 constructor
 · intro huv
   by_cases hv : v = rpar hT r u
   · by_cases hu : u = r
     · exfalso
       rw [hu, rpar_root] at hv
       rw [hu, hv] at huv
       exact huv.ne rfl
     · exact Or.inl ⟨hu, hv.symm⟩
   · exact Or.inr (rpar_of_adj hT r huv hv)
 · rintro (⟨hu, h⟩ | ⟨hv, h⟩)
   · rw [← h]; exact adj_rpar hT r hu
   · rw [← h]; exact (adj_rpar hT r hv).symm
end Rooting
theorem truncation_embedding_isTree {β V ι : Type*} [Fintype β] [DecidableEq β]
  [DecidableEq V] [DecidableEq ι] {T : SimpleGraph β} [DecidableRel T.Adj]
  (hT : T.IsTree) (r : β) (k d s : ℕ) (hdeg : T.maxDegree ≤ d)
  (G : SimpleGraph V) (C : ι → Finset V) (g : β → ι) (L₁ L₂ : β → Finset V)
  (hs : (1 + d + d * d) * k ≤ s)
  (hCd : ∀ i j, i ≠ j → Disjoint (C i) (C j))
  (hCc : ∀ i, ∀ a ∈ C i, ∀ b ∈ C i, a ≠ b → G.Adj a b)
  (hCs : ∀ i, s ≤ #(C i))
  (hg : ∀ x y, (x = r ∨ Odd (rdep hT r x)) → (y = r ∨ Odd (rdep hT r y)) → g x = g y → x = y)
  (hL : ∀ x, Odd (rdep hT r x) →
   L₁ x ⊆ C (g (rpar hT r (rpar hT r x))) ∧ L₂ x ⊆ C (g x) ∧
   s ≤ #(L₁ x) ∧ s ≤ #(L₂ x) ∧ ∀ a ∈ L₁ x, ∀ b ∈ L₂ x, G.Adj a b) :
  ∃ f : β × Fin k → V, Function.Injective f ∧
   ∀ x y : β × Fin k, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → G.Adj (f x) (f y) := by
 have hch (x : β) : #(ch r (rpar hT r) x) ≤ d := by
  refine le_trans ?_ ((T.degree_le_maxDegree x).trans hdeg)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_le_card fun u hu => ?_
  obtain ⟨-, hur, hpu⟩ := mem_filter.mp hu
  rw [SimpleGraph.mem_neighborFinset]
  rw [← hpu]
  exact (adj_rpar hT r hur).symm
 obtain ⟨f, hfi, hf⟩ := truncation_embedding (r := r) (par := rpar hT r) (dep := rdep hT r)
  k d s G C g L₁ L₂ (rpar_root hT r) (rdep_root hT r) (fun u hu => rdep_eq hT r hu)
  hch hs hCd hCc hCs hg hL
 refine ⟨f, hfi, fun x y hxy => hf x y ?_⟩
 rcases hxy with h | h
 · exact Or.inl h
 · exact Or.inr ((adj_iff_rpar hT r x.1 y.1).mp h)
end DPTruncation
namespace DPKST
open Finset
variable {α β : Type*} (r : α → β → Prop)
 [∀ a b, Decidable (r a b)] (A : Finset α) (B : Finset β)
def nA (b : β) : Finset α := A.filter fun a => r a b
lemma card_powersetCard_nA (s : ℕ) (b : β) :
  #((A.powersetCard s).filter fun S => ∀ a ∈ S, r a b) = (#(nA r A b)).choose s := by
 rw [← card_powersetCard]
 congr 1
 ext S
 simp only [mem_filter, mem_powersetCard, nA, subset_iff]
 constructor
 · rintro ⟨⟨hSA, hS⟩, h⟩; exact ⟨fun a ha => ⟨hSA ha, h a ha⟩, hS⟩
 · rintro ⟨hS, hc⟩
   exact ⟨⟨fun a ha => (hS ha).1, hc⟩, fun a ha => (hS ha).2⟩
lemma sum_choose_eq (s : ℕ) :
  ∑ b ∈ B, (#(nA r A b)).choose s =
   ∑ S ∈ A.powersetCard s, #(B.filter fun b => ∀ a ∈ S, r a b) := by
 simp_rw [← card_powersetCard_nA r A s, card_filter]
 exact sum_comm
theorem kst_sum (s : ℕ)
  (hno : ∀ S ⊆ A, ∀ T ⊆ B, #S = s → #T = s → ¬ ∀ a ∈ S, ∀ b ∈ T, r a b) :
  ∑ b ∈ B, (#(nA r A b)).choose s ≤ (s - 1) * (#A).choose s := by
 rw [sum_choose_eq, ← card_powersetCard, mul_comm, ← smul_eq_mul, ← sum_const]
 refine sum_le_sum fun S hS => ?_
 obtain ⟨hSA, hSc⟩ := mem_powersetCard.mp hS
 by_contra hc
 rw [not_le] at hc
 obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (show s ≤ #(B.filter fun b => ∀ a ∈ S, r a b) by
  omega)
 exact hno S hSA T (hT.trans (filter_subset _ _)) hSc hTc
  fun a ha b hb => (mem_filter.mp (hT hb)).2 a ha
lemma card_rel_eq_sum :
  #((A ×ˢ B).filter fun p => r p.1 p.2) = ∑ b ∈ B, #(nA r A b) := by
 rw [card_filter, sum_product_right]
 refine sum_congr rfl fun b _ => ?_
 rw [nA, card_filter]
theorem kst_bound (s m : ℕ)
  (hno : ∀ S ⊆ A, ∀ T ⊆ B, #S = s → #T = s → ¬ ∀ a ∈ S, ∀ b ∈ T, r a b) :
  #((A ×ˢ B).filter fun p => r p.1 p.2) * m.choose s ≤
   (s - 1) * (#A).choose s * #A + #B * m * m.choose s := by
 set H := B.filter fun b => m ≤ #(nA r A b)
 set L := B.filter fun b => ¬ m ≤ #(nA r A b)
 have hdegA (b : β) : #(nA r A b) ≤ #A := card_le_card (filter_subset _ _)
 have hH : #H * m.choose s ≤ (s - 1) * (#A).choose s := by
  calc #H * m.choose s = ∑ _b ∈ H, m.choose s := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ b ∈ H, (#(nA r A b)).choose s :=
        sum_le_sum fun b hb => Nat.choose_le_choose s (mem_filter.mp hb).2
    _ ≤ ∑ b ∈ B, (#(nA r A b)).choose s :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
    _ ≤ (s - 1) * (#A).choose s := kst_sum r A B s hno
 have hsplit : ∑ b ∈ B, #(nA r A b) ≤ #H * #A + #B * m := by
  rw [← sum_filter_add_sum_filter_not B (fun b => m ≤ #(nA r A b))]
  have h1 : ∑ b ∈ H, #(nA r A b) ≤ #H * #A := by
   calc ∑ b ∈ H, #(nA r A b) ≤ ∑ _b ∈ H, #A := sum_le_sum fun b _ => hdegA b
     _ = #H * #A := by rw [sum_const, smul_eq_mul]
  have h2 : ∑ b ∈ L, #(nA r A b) ≤ #B * m := by
   calc ∑ b ∈ L, #(nA r A b) ≤ ∑ _b ∈ L, m :=
         sum_le_sum fun b hb => le_of_lt (not_le.mp (mem_filter.mp hb).2)
     _ = #L * m := by rw [sum_const, smul_eq_mul]
     _ ≤ #B * m := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
  exact add_le_add h1 h2
 rw [card_rel_eq_sum]
 calc (∑ b ∈ B, #(nA r A b)) * m.choose s ≤ (#H * #A + #B * m) * m.choose s :=
       Nat.mul_le_mul_right _ hsplit
   _ = #H * m.choose s * #A + #B * m * m.choose s := by ring
   _ ≤ (s - 1) * (#A).choose s * #A + #B * m * m.choose s := by
       gcongr
end DPKST
namespace DPDichotomy
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α] (B : SimpleGraph α) [DecidableRel B.Adj]
def nbr (X : Finset α) : Finset α := univ.filter fun y => ∃ x ∈ X, B.Adj x y
def extIn (W X : Finset α) : Finset α := (nbr B X \ X) ∩ W
def IsExpOn (U : Finset α) (s k : ℕ) : Prop :=
 ∀ X : Finset α, X ⊆ U → X.card ≤ s → k * X.card ≤ (extIn B U X).card
variable {B}
lemma extIn_union_subset {W U S : Finset α} :
  extIn B W (U ∪ S) ⊆ extIn B W U ∪ extIn B (W \ U) S := by
 intro y hy
 simp only [extIn, nbr, mem_inter, mem_sdiff, mem_filter, mem_univ, true_and, mem_union,
  not_or] at hy ⊢
 obtain ⟨⟨⟨x, hx, hxy⟩, hyU, hyS⟩, hyW⟩ := hy
 rcases hx with hx | hx
 · exact Or.inl ⟨⟨⟨x, hx, hxy⟩, hyU⟩, hyW⟩
 · exact Or.inr ⟨⟨⟨x, hx, hxy⟩, hyS⟩, hyW, hyU⟩
lemma extIn_subset (W X : Finset α) : extIn B W X ⊆ W := inter_subset_right
lemma dichotomy_in (W : Finset α) (d n M : ℕ) (hn : 1 ≤ n) (hM : M < #W) :
  (∃ W' ⊆ W, W'.Nonempty ∧ IsExpOn B W' (2 * n) (d + 2)) ∨
   ∃ U ⊆ W, M ≤ #U ∧ #U < M + 2 * n ∧ #(extIn B W U) ≤ (d + 2) * #U := by
 set 𝓕 := W.powerset.filter fun U => #U < M + 2 * n ∧ #(extIn B W U) ≤ (d + 2) * #U
 obtain ⟨U, hU𝓕, hUmax⟩ := exists_max_image 𝓕 (fun U => #U)
  ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by
   refine ⟨by rw [card_empty]; omega, ?_⟩
   rw [card_empty, mul_zero]
   exact (card_eq_zero.mpr (by ext y; simp [extIn, nbr])).le⟩⟩
 obtain ⟨hUW, hUc, hUe⟩ := mem_filter.mp hU𝓕
 rw [mem_powerset] at hUW
 rcases Nat.lt_or_ge #U M with hlt | hge
 · left
   refine ⟨W \ U, sdiff_subset, ?_, fun S hS hSc => ?_⟩
   · rw [← card_pos, card_sdiff_of_subset hUW]; omega
   · by_contra hcon
     rw [not_le] at hcon
     have hSpos : 0 < #S := by
      rcases Nat.eq_zero_or_pos #S with h0 | h0
      · rw [h0, mul_zero] at hcon; omega
      · exact h0
     have hdisj : Disjoint U S := by
      rw [Finset.disjoint_left]; intro x hxU hxS; exact (mem_sdiff.mp (hS hxS)).2 hxU
     have hmem : U ∪ S ∈ 𝓕 := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset hUW (hS.trans sdiff_subset)),
       ?_, ?_⟩
      · rw [card_union_of_disjoint hdisj]; omega
      · rw [card_union_of_disjoint hdisj]
        calc #(extIn B W (U ∪ S)) ≤ #(extIn B W U ∪ extIn B (W \ U) S) :=
              card_le_card extIn_union_subset
          _ ≤ #(extIn B W U) + #(extIn B (W \ U) S) := card_union_le _ _
          _ ≤ (d + 2) * #U + (d + 2) * #S := by omega
          _ = (d + 2) * (#U + #S) := by ring
     have := hUmax _ hmem
     rw [card_union_of_disjoint hdisj] at this
     omega
 · exact Or.inr ⟨U, hUW, hge, hUc, hUe⟩
theorem multipartite_dichotomy (d n M : ℕ) (hn : 1 ≤ n) :
  ∀ (q : ℕ) (W : Finset α), M + q * ((d + 3) * (M + 2 * n)) < #W →
   (∃ W' ⊆ W, W'.Nonempty ∧ IsExpOn B W' (2 * n) (d + 2)) ∨
    ∃ U : Fin q → Finset α, (∀ i, U i ⊆ W) ∧ (∀ i, M ≤ #(U i)) ∧
     (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
     (∀ i j, i ≠ j → ∀ a ∈ U i, ∀ b ∈ U j, ¬ B.Adj a b) := by
 intro q
 induction q with
 | zero =>
  intro W _
  exact Or.inr ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
   fun i => i.elim0, fun i => i.elim0⟩
 | succ q ih =>
  intro W hW
  set X := (d + 3) * (M + 2 * n)
  have hM : M < #W := by
   have : M ≤ M + (q + 1) * X := Nat.le_add_right _ _
   omega
  rcases dichotomy_in (B := B) W d n M hn hM with hexp | ⟨U₀, hU₀W, hU₀M, hU₀c, hU₀e⟩
  · exact Or.inl hexp
  set W' := W \ (U₀ ∪ extIn B W U₀) with hW'
  have hsub : U₀ ∪ extIn B W U₀ ⊆ W := union_subset hU₀W (extIn_subset W U₀)
  have hcardW : #W = #W' + #(U₀ ∪ extIn B W U₀) := by
   rw [hW', card_sdiff_of_subset hsub]
   have := card_le_card hsub
   omega
  have hrem : #(U₀ ∪ extIn B W U₀) ≤ X := by
   calc #(U₀ ∪ extIn B W U₀) ≤ #U₀ + #(extIn B W U₀) := card_union_le _ _
     _ ≤ #U₀ + (d + 2) * #U₀ := by omega
     _ = (d + 3) * #U₀ := by ring
     _ ≤ X := Nat.mul_le_mul_left _ (by omega)
  have hW'big : M + q * X < #W' := by
   have e : (q + 1) * X = q * X + X := by ring
   rw [e] at hW
   omega
  have hcross (a : α) (ha : a ∈ U₀) (b : α) (hb : b ∈ W') : ¬ B.Adj a b := by
   intro hab
   obtain ⟨hbW, hbn⟩ := mem_sdiff.mp hb
   apply hbn
   apply mem_union_right
   simp only [extIn, nbr, mem_inter, mem_sdiff, mem_filter, mem_univ, true_and]
   exact ⟨⟨⟨a, ha, hab⟩, fun hbU => hbn (mem_union_left _ hbU)⟩, hbW⟩
  have hdisj0 (S : Finset α) (hS : S ⊆ W') : Disjoint U₀ S := by
   rw [Finset.disjoint_left]
   intro x hx hxS
   exact (mem_sdiff.mp (hS hxS)).2 (mem_union_left _ hx)
  rcases ih W' hW'big with ⟨W'', hW'', hne, hexp⟩ | ⟨U', hU'W, hU'M, hU'd, hU'a⟩
  · exact Or.inl ⟨W'', hW''.trans sdiff_subset, hne, hexp⟩
  refine Or.inr ⟨Fin.cons U₀ U', fun i => ?_, fun i => ?_, fun i j hij => ?_,
   fun i j hij => ?_⟩
  · induction i using Fin.cases with
    | zero => exact hU₀W
    | succ i => exact (hU'W i).trans sdiff_subset
  · induction i using Fin.cases with
    | zero => exact hU₀M
    | succ i => exact hU'M i
  · induction i using Fin.cases with
    | zero =>
     induction j using Fin.cases with
     | zero => exact absurd rfl hij
     | succ j => exact hdisj0 _ (hU'W j)
    | succ i =>
     induction j using Fin.cases with
     | zero => exact (hdisj0 _ (hU'W i)).symm
     | succ j => exact hU'd i j (fun h => hij (by rw [h]))
  · induction i using Fin.cases with
    | zero =>
     induction j using Fin.cases with
     | zero => exact absurd rfl hij
     | succ j => exact fun a ha b hb => hcross a ha b (hU'W j hb)
    | succ i =>
     induction j using Fin.cases with
     | zero => exact fun a ha b hb hab => hcross b hb a (hU'W i ha) hab.symm
     | succ j => exact hU'a i j (fun h => hij (by rw [h]))
end DPDichotomy
namespace DPBlue
open Finset DPTruncation
section Truncated
variable {β : Type*} [Fintype β] [DecidableEq β] {T : SimpleGraph β} (hT : T.IsTree) (r : β)
noncomputable def gp (x : β) : β := rpar hT r (rpar hT r x)
abbrev Tv : Type _ := {x : β // x = r ∨ Odd (rdep hT r x)}
variable {hT r}
lemma rdep_rpar_le (x : β) : rdep hT r (rpar hT r x) ≤ rdep hT r x := by
 by_cases hx : x = r
 · rw [hx, rpar_root]
 · have := rdep_eq hT r hx; omega
lemma rdep_gp_lt {x : β} (hx : x ≠ r) : rdep hT r (gp hT r x) < rdep hT r x := by
 have h1 := rdep_rpar_le (hT := hT) (r := r) (rpar hT r x)
 have h2 := rdep_eq hT r hx
 unfold gp; omega
lemma gp_root : gp hT r r = r := by unfold gp; rw [rpar_root, rpar_root]
lemma gp_mem {x : β} (hx : x = r ∨ Odd (rdep hT r x)) :
  gp hT r x = r ∨ Odd (rdep hT r (gp hT r x)) := by
 by_cases hxr : x = r
 · left; rw [hxr, gp_root]
 have hxo : Odd (rdep hT r x) := hx.resolve_left hxr
 have h1 := rdep_eq hT r hxr
 by_cases hp : rpar hT r x = r
 · left; unfold gp; rw [hp, rpar_root]
 · right
   have h2 := rdep_eq hT r hp
   unfold gp
   rw [Nat.odd_iff] at hxo ⊢; omega
variable (hT r)
noncomputable def gpT (x : Tv hT r) : Tv hT r := ⟨gp hT r x.1, gp_mem x.2⟩
def rootT : Tv hT r := ⟨r, Or.inl rfl⟩
noncomputable def Tp : SimpleGraph (Tv hT r) := SimpleGraph.fromRel fun x y => gp hT r x.1 = y.1
noncomputable instance : DecidableRel (Tp hT r).Adj := Classical.decRel _
variable {hT r}
lemma Tp_adj {x y : Tv hT r} :
  (Tp hT r).Adj x y ↔ x ≠ y ∧ (gp hT r x.1 = y.1 ∨ gp hT r y.1 = x.1) := by
 simp [Tp, SimpleGraph.fromRel_adj]
lemma ne_rootT {x : Tv hT r} (hx : x ≠ rootT hT r) : x.1 ≠ r :=
 fun h => hx (Subtype.ext h)
lemma gpT_ne {x : Tv hT r} (hx : x ≠ rootT hT r) : x ≠ gpT hT r x := by
 intro h
 have := rdep_gp_lt (hT := hT) (ne_rootT hx)
 have e : (gpT hT r x).1 = x.1 := by rw [← h]
 simp only [gpT] at e
 rw [e] at this; omega
lemma adj_gpT {x : Tv hT r} (hx : x ≠ rootT hT r) : (Tp hT r).Adj x (gpT hT r x) :=
 Tp_adj.mpr ⟨gpT_ne hx, Or.inl rfl⟩
lemma Tp_connected : (Tp hT r).Connected := by
 have reach : ∀ n, ∀ x : Tv hT r, rdep hT r x.1 = n → (Tp hT r).Reachable x (rootT hT r) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
   intro x hn
   by_cases hx : x = rootT hT r
   · rw [hx]
   · exact (adj_gpT hx).reachable.trans
      (ih _ (hn ▸ rdep_gp_lt (ne_rootT hx)) _ rfl)
 haveI : Nonempty (Tv hT r) := ⟨rootT hT r⟩
 exact ⟨fun x y => (reach _ x rfl).trans (reach _ y rfl).symm⟩
lemma Tp_card : Nat.card (Tp hT r).edgeSet + 1 = Nat.card (Tv hT r) := by
 classical
 let f : {x : Tv hT r // x ≠ rootT hT r} → (Tp hT r).edgeSet := fun x =>
  ⟨s(x.1, gpT hT r x.1), (SimpleGraph.mem_edgeSet _).mpr (adj_gpT x.2)⟩
 have hbij : Function.Bijective f := by
  constructor
  · intro x y hxy
    have e : s(x.1, gpT hT r x.1) = s(y.1, gpT hT r y.1) := congrArg Subtype.val hxy
    rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h
    · exfalso
      have a1 := rdep_gp_lt (hT := hT) (ne_rootT x.2)
      have a2 := rdep_gp_lt (hT := hT) (ne_rootT y.2)
      have b1 : x.1.1 = gp hT r y.1.1 := congrArg Subtype.val h1
      have b2 : gp hT r x.1.1 = y.1.1 := congrArg Subtype.val h2
      rw [← b1] at a2; rw [b2] at a1; omega
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
     obtain ⟨hab, h⟩ := Tp_adj.mp ((SimpleGraph.mem_edgeSet _).mp he)
     rcases h with h | h
     · have ha : a ≠ rootT hT r := by
        rintro rfl
        exact hab (Subtype.ext (by rw [← h]; exact gp_root.symm))
       refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
       simp only [f]
       congr 1
       exact Subtype.ext h
     · have hb : b ≠ rootT hT r := by
        rintro rfl
        exact hab (Subtype.ext (by rw [← h]; exact gp_root))
       refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩
       simp only [f]
       rw [Sym2.eq_swap]
       congr 1
       exact Subtype.ext h
 rw [← Nat.card_eq_of_bijective f hbij, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
 have h1 := Fintype.card_subtype_compl (fun x : Tv hT r => x = rootT hT r)
 rw [Fintype.card_subtype_eq] at h1
 have hpos : 0 < Fintype.card (Tv hT r) := Fintype.card_pos_iff.mpr ⟨rootT hT r⟩
 simp only [ne_eq]
 rw [h1]; omega
theorem Tp_isTree : (Tp hT r).IsTree :=
 SimpleGraph.isTree_iff_connected_and_card.mpr ⟨Tp_connected, Tp_card⟩
lemma Tp_degree_le {d : ℕ} (hch : ∀ x, #(ch r (rpar hT r) x) ≤ d) (x : Tv hT r) :
  #(univ.filter fun y => (Tp hT r).Adj x y) ≤ d * d + d + 1 := by
 classical
 set N := univ.filter fun y => (Tp hT r).Adj x y
 set R := ({gp hT r x.1} ∪ ch r (rpar hT r) x.1) ∪
  (ch r (rpar hT r) x.1).biUnion (ch r (rpar hT r))
 have hmaps : ∀ y ∈ N, y.1 ∈ R := by
  intro y hyN
  obtain ⟨hxy, h⟩ := Tp_adj.mp (mem_filter.mp hyN).2
  rcases h with h | h
  · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr h.symm))
  · have hyr : y.1 ≠ r := by
     intro e; apply hxy; apply Subtype.ext; rw [← h, e, gp_root]
    have hy_ch : y.1 ∈ ch r (rpar hT r) (rpar hT r y.1) :=
     mem_filter.mpr ⟨mem_univ _, hyr, rfl⟩
    by_cases hc : rpar hT r y.1 = r
    · have hx : x.1 = rpar hT r y.1 := by rw [← h]; unfold gp; rw [hc, rpar_root]
      apply mem_union_left; apply mem_union_right
      rw [hx]; exact hy_ch
    · apply mem_union_right
      exact mem_biUnion.mpr ⟨rpar hT r y.1, mem_filter.mpr ⟨mem_univ _, hc, h⟩, hy_ch⟩
 refine (card_le_card_of_injOn (fun y => y.1) (fun y hy => hmaps y (mem_coe.mp hy))
  (fun a _ b _ h => Subtype.ext h)).trans ?_
 refine (card_union_le _ _).trans ?_
 have h1 : #({gp hT r x.1} ∪ ch r (rpar hT r) x.1) ≤ 1 + d :=
  (card_union_le _ _).trans (by rw [card_singleton]; have := hch x.1; omega)
 have h2 : #((ch r (rpar hT r) x.1).biUnion (ch r (rpar hT r))) ≤ d * d := by
  refine card_biUnion_le.trans ?_
  calc ∑ c ∈ ch r (rpar hT r) x.1, #(ch r (rpar hT r) c)
      ≤ ∑ _c ∈ ch r (rpar hT r) x.1, d := sum_le_sum fun c _ => hch c
    _ = #(ch r (rpar hT r) x.1) * d := by rw [sum_const, smul_eq_mul]
    _ ≤ d * d := Nat.mul_le_mul_right _ (hch x.1)
 omega
end Truncated
theorem blue_side {β α V : Type*} [Fintype β] [DecidableEq β] [DecidableEq α] [DecidableEq V]
  {T : SimpleGraph β} [DecidableRel T.Adj] (hT : T.IsTree) (r : β) (k d s : ℕ)
  (hdeg : T.maxDegree ≤ d) (Bl : SimpleGraph V) (B : α → Finset V)
  (hs : (1 + d + d * d) * k ≤ s)
  (hBd : ∀ u v, u ≠ v → Disjoint (B u) (B v))
  (hBc : ∀ v, ∀ a ∈ B v, ∀ b ∈ B v, a ≠ b → Bl.Adj a b)
  (hBs : ∀ v, s ≤ #(B v))
  (g : Tv hT r → α) (hg : Function.Injective g)
  (hlink : ∀ x y, (Tp hT r).Adj x y → ∃ L₁ ⊆ B (g x), ∃ L₂ ⊆ B (g y),
   s ≤ #L₁ ∧ s ≤ #L₂ ∧ ∀ a ∈ L₁, ∀ b ∈ L₂, Bl.Adj a b) :
  ∃ f : β × Fin k → V, Function.Injective f ∧
   ∀ x y : β × Fin k, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → Bl.Adj (f x) (f y) := by
 classical
 let g' : β → α := fun x => if h : x = r ∨ Odd (rdep hT r x) then g ⟨x, h⟩ else g (rootT hT r)
 have hg'T (x : Tv hT r) : g' x.1 = g x := by simp only [g']; rw [dif_pos x.2]
 have hex : ∀ x, Odd (rdep hT r x) → ∃ L₁ L₂ : Finset V,
   L₁ ⊆ B (g' (rpar hT r (rpar hT r x))) ∧ L₂ ⊆ B (g' x) ∧
   s ≤ #L₁ ∧ s ≤ #L₂ ∧ ∀ a ∈ L₁, ∀ b ∈ L₂, Bl.Adj a b := by
  intro x hx
  let xT : Tv hT r := ⟨x, Or.inr hx⟩
  have hxr : xT ≠ rootT hT r := by
   intro h
   have : x = r := congrArg Subtype.val h
   rw [this, rdep_root] at hx; exact absurd hx (by decide)
  obtain ⟨L₁, h1, L₂, h2, h3, h4, h5⟩ := hlink (gpT hT r xT) xT (adj_gpT hxr).symm
  refine ⟨L₁, L₂, ?_, ?_, h3, h4, h5⟩
  · have : g' (rpar hT r (rpar hT r x)) = g (gpT hT r xT) := hg'T (gpT hT r xT)
    rw [this]; exact h1
  · have : g' x = g xT := hg'T xT
    rw [this]; exact h2
 choose L₁ L₂ hL using hex
 let L₁' : β → Finset V := fun x => if h : Odd (rdep hT r x) then L₁ x h else ∅
 let L₂' : β → Finset V := fun x => if h : Odd (rdep hT r x) then L₂ x h else ∅
 refine truncation_embedding_isTree hT r k d s hdeg Bl B g' L₁' L₂' hs hBd hBc hBs ?_ ?_
 · intro x y hx hy hxy
   have := hg (show g (⟨x, hx⟩ : Tv hT r) = g (⟨y, hy⟩ : Tv hT r) by
    rw [← hg'T, ← hg'T]; exact hxy)
   exact congrArg Subtype.val this
 · intro x hx
   simp only [L₁', L₂', dif_pos hx]
   exact hL x hx
end DPBlue
namespace DPBridge
open Finset DPTruncation DPBlue
lemma isExpOn_oma {α : Type*} [Fintype α] [DecidableEq α] {A : SimpleGraph α}
  [DecidableRel A.Adj] {U : Finset α} {s k : ℕ} (h : DPDichotomy.IsExpOn A U s k) :
  OMA.IsExpOn A U s k := by
 intro X hX hXs
 have e : DPDichotomy.extIn A U X = OMA.extIn A U X := by
  ext y
  simp [DPDichotomy.extIn, DPDichotomy.nbr, OMA.extIn, OMA.nbr]
 rw [← e]
 exact h X hX hXs
theorem expander_to_blue {β α V : Type*} [Fintype β] [DecidableEq β] [Fintype α]
  [DecidableEq α] [DecidableEq V] {T : SimpleGraph β} [DecidableRel T.Adj] (hT : T.IsTree)
  (r : β) (k d s n : ℕ) (hdeg : T.maxDegree ≤ d) (Bl : SimpleGraph V) (B : α → Finset V)
  (A : SimpleGraph α) (hs : (1 + d + d * d) * k ≤ s)
  (hBd : ∀ u v, u ≠ v → Disjoint (B u) (B v))
  (W : Finset α)
  (hBc : ∀ v ∈ W, ∀ a ∈ B v, ∀ b ∈ B v, a ≠ b → Bl.Adj a b)
  (hBs : ∀ v, s ≤ #(B v))
  (hA : ∀ u ∈ W, ∀ v ∈ W, A.Adj u v → ∃ L₁ ⊆ B u, ∃ L₂ ⊆ B v,
   s ≤ #L₁ ∧ s ≤ #L₂ ∧ ∀ a ∈ L₁, ∀ b ∈ L₂, Bl.Adj a b)
  (hW : W.Nonempty) (hn : 1 ≤ n) (hTn : Fintype.card β ≤ n)
  (hexp : OMA.IsExpOn A W (2 * n) (d * d + d + 1 + 2)) :
  ∃ f : β × Fin k → V, Function.Injective f ∧
   ∀ x y : β × Fin k, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → Bl.Adj (f x) (f y) := by
 classical
 have hch (x : β) : #(ch r (rpar hT r) x) ≤ d := by
  refine le_trans ?_ ((T.degree_le_maxDegree x).trans hdeg)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_le_card fun u hu => ?_
  obtain ⟨-, hur, hpu⟩ := mem_filter.mp hu
  rw [SimpleGraph.mem_neighborFinset, ← hpu]
  exact (adj_rpar hT r hur).symm
 have hE := OMA.expander_induce hexp
 have hcardT : Fintype.card (Tv hT r) ≤ n :=
  (Fintype.card_subtype_le _).trans hTn
 obtain ⟨c⟩ := OMA.isContained_of_expander hE hn ⟨⟨_, hW.choose_spec⟩⟩ (Tp_isTree (hT := hT) (r := r))
  (fun v => by convert Tp_degree_le hch v) hcardT
 refine blue_side (α := W) hT r k d s hdeg Bl (fun w => B w.1) hs
  (fun u v h => hBd _ _ (fun e => h (Subtype.ext e))) (fun v => hBc v.1 v.2)
  (fun v => hBs v.1) (fun x => ⟨(c x).1, (c x).2⟩)
  (fun x y h => c.injective (Subtype.ext (congrArg Subtype.val h)))
  (fun x y hxy => hA _ (c x).2 _ (c y).2 ?_)
 exact (SimpleGraph.induce_adj).mp (c.toHom.map_adj hxy)
end DPBridge
namespace DPRamsey
open Finset
variable {V : Type*} [DecidableEq V]
def IsCl (R : SimpleGraph V) (Y : Finset V) : Prop := ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → R.Adj x y
theorem ramsey (R₁ R₂ : SimpleGraph V) [DecidableRel R₁.Adj] :
  ∀ n a b, a + b = n → ∀ X : Finset V, (a + b).choose a ≤ #X →
   (∀ x ∈ X, ∀ y ∈ X, x ≠ y → R₁.Adj x y ∨ R₂.Adj x y) →
   (∃ Y ⊆ X, #Y = a + 1 ∧ IsCl R₁ Y) ∨ (∃ Y ⊆ X, #Y = b + 1 ∧ IsCl R₂ Y) := by
 intro n
 induction n with
 | zero =>
  intro a b hab X hX _
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
  obtain ⟨x, hx⟩ : X.Nonempty := by rw [← card_pos]; simpa using hX
  exact Or.inl ⟨{x}, by simpa using hx, by simp, by simp [IsCl]⟩
 | succ n ih =>
  intro a b hab X hX hcov
  have hXne : X.Nonempty := by
   rw [← card_pos]; exact lt_of_lt_of_le (Nat.choose_pos (by omega)) hX
  rcases Nat.eq_zero_or_pos a with ha | ha
  · obtain ⟨x, hx⟩ := hXne
    exact Or.inl ⟨{x}, by simpa using hx, by simp [ha], by simp [IsCl]⟩
  rcases Nat.eq_zero_or_pos b with hb | hb
  · obtain ⟨x, hx⟩ := hXne
    exact Or.inr ⟨{x}, by simpa using hx, by simp [hb], by simp [IsCl]⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨v, hv⟩ := hXne
  set N₁ := (X.erase v).filter (R₁.Adj v)
  set N₂ := (X.erase v).filter (fun y => ¬ R₁.Adj v y)
  have hsplit : #N₁ + #N₂ + 1 = #X := by
   rw [card_filter_add_card_filter_not, card_erase_of_mem hv]
   have := card_pos.mpr ⟨v, hv⟩; omega
  have hpascal : (a' + 1 + (b' + 1)).choose (a' + 1) =
    (a' + (b' + 1)).choose a' + (a' + 1 + b').choose (a' + 1) := by
   have e1 : a' + 1 + (b' + 1) = (a' + b' + 1) + 1 := by ring
   have e2 : a' + (b' + 1) = a' + b' + 1 := by ring
   have e3 : a' + 1 + b' = a' + b' + 1 := by ring
   rw [e1, e2, e3, Nat.choose_succ_succ]
  have hN₁X : N₁ ⊆ X := (filter_subset _ _).trans (erase_subset _ _)
  have hN₂X : N₂ ⊆ X := (filter_subset _ _).trans (erase_subset _ _)
  have hcov₁ : ∀ x ∈ N₁, ∀ y ∈ N₁, x ≠ y → R₁.Adj x y ∨ R₂.Adj x y :=
   fun x hx y hy => hcov x (hN₁X hx) y (hN₁X hy)
  have hcov₂ : ∀ x ∈ N₂, ∀ y ∈ N₂, x ≠ y → R₁.Adj x y ∨ R₂.Adj x y :=
   fun x hx y hy => hcov x (hN₂X hx) y (hN₂X hy)
  by_cases h₁ : (a' + (b' + 1)).choose a' ≤ #N₁
  · rcases ih a' (b' + 1) (by omega) N₁ h₁ hcov₁ with ⟨Y, hY, hYc, hYcl⟩ | hR
    ·
     have hvY : v ∉ Y := fun h => by
      have := hY h; simp [N₁] at this
     refine Or.inl ⟨insert v Y, insert_subset hv (hY.trans hN₁X), ?_, ?_⟩
     · rw [card_insert_of_notMem hvY, hYc]
     · intro x hx y hy hxy
       rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
       · exact absurd rfl hxy
       · exact (mem_filter.mp (hY hy')).2
       · exact ((mem_filter.mp (hY hx')).2).symm
       · exact hYcl x hx' y hy' hxy
    · obtain ⟨Y, hY, hYc, hYcl⟩ := hR
      exact Or.inr ⟨Y, hY.trans hN₁X, hYc, hYcl⟩
  · have h₂ : (a' + 1 + b').choose (a' + 1) ≤ #N₂ := by omega
    rcases ih (a' + 1) b' (by omega) N₂ h₂ hcov₂ with hR | ⟨Y, hY, hYc, hYcl⟩
    · obtain ⟨Y, hY, hYc, hYcl⟩ := hR
      exact Or.inl ⟨Y, hY.trans hN₂X, hYc, hYcl⟩
    · have hvY : v ∉ Y := fun h => by
       have := hY h; simp [N₂] at this
      have hvadj (y : V) (hy : y ∈ Y) : R₂.Adj v y := by
       have hyN := hY hy
       obtain ⟨hyX, hnot⟩ := mem_filter.mp hyN
       obtain ⟨hyv, hyX'⟩ := mem_erase.mp hyX
       exact (hcov v hv y hyX' (Ne.symm hyv)).resolve_left hnot
      refine Or.inr ⟨insert v Y, insert_subset hv (hY.trans hN₂X), ?_, ?_⟩
      · rw [card_insert_of_notMem hvY, hYc]
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
        · exact absurd rfl hxy
        · exact hvadj y hy'
        · exact (hvadj x hx').symm
        · exact hYcl x hx' y hy' hxy
end DPRamsey
namespace DPClean
open Finset
variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
 (F : SimpleGraph α) [DecidableRel F.Adj] (P : ι → Finset α) (ε p : ℝ)
variable {F P ε p}
end DPClean
namespace DPUpper
open Finset
variable {N : ℕ}
def Epairs (N : ℕ) : Finset (Sym2 (Fin N)) := (univ : Finset (Fin N)).sym2.filter fun e => ¬ e.IsDiag
def Qpairs (U W : Finset (Fin N)) : Finset (Sym2 (Fin N)) := (U ×ˢ W).image fun p => s(p.1, p.2)
end DPUpper
namespace DPEnergy
open Finset
variable {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
def wit (Irr : Finset (Finset α × Finset α)) (Uw Ww : Finset α × Finset α → Finset α)
  (a : Finset α) : Finset (Finset α) :=
 (Irr.filter (·.1 = a)).image Uw ∪ (Irr.filter (·.2 = a)).image Ww
noncomputable def en (S : Finset (Finset α × Finset α)) : ℝ :=
 ∑ ab ∈ S, (#ab.1 : ℝ) * #ab.2 * (G.edgeDensity ab.1 ab.2 : ℝ) ^ 2
end DPEnergy
namespace DPEnergy
open Finset
variable {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
def Bounded (q m₀ : ℝ) : Prop :=
 ∀ X Y : Finset α, Disjoint X Y → m₀ ≤ #X → m₀ ≤ #Y → (#(G.interedges X Y) : ℝ) ≤ q * #X * #Y
variable {G}
lemma e_small {q m₀ : ℝ} (hb : Bounded G q m₀) {X a Y : Finset α} (hXa : X ⊆ a)
  (haY : Disjoint a Y) (k : ℕ) (hk1 : m₀ ≤ k) (hk2 : k ≤ #a) (hXk : #X ≤ k) (hY : m₀ ≤ #Y) :
  (#(G.interedges X Y) : ℝ) ≤ q * k * #Y := by
 obtain ⟨X', hXX', hX'a, hX'c⟩ := exists_subsuperset_card_eq hXa hXk hk2
 calc (#(G.interedges X Y) : ℝ) ≤ #(G.interedges X' Y) := by
       exact_mod_cast card_le_card (G.interedges_mono hXX' subset_rfl)
   _ ≤ q * #X' * #Y := hb X' Y (disjoint_of_subset_left hX'a haY) (by rw [hX'c]; exact hk1) hY
   _ = q * k * #Y := by rw [hX'c]
lemma e_drop {q m₀ : ℝ} (hb : Bounded G q m₀) {a a' c c' : Finset α} (ha' : a' ⊆ a)
  (hc' : c' ⊆ c) (hac : Disjoint a c) (k₁ k₂ : ℕ) (hk₁ : m₀ ≤ k₁) (hk₁a : k₁ ≤ #a)
  (hda : #(a \ a') ≤ k₁) (hk₂ : m₀ ≤ k₂) (hk₂c : k₂ ≤ #c) (hdc : #(c \ c') ≤ k₂)
  (ha : m₀ ≤ #a) (hc : m₀ ≤ #c) :
  (#(G.interedges a c) : ℝ) - q * k₁ * #c - q * k₂ * #a ≤ #(G.interedges a' c') := by
 have e1 : #(G.interedges a c) = #(G.interedges a' c) + #(G.interedges (a \ a') c) := by
  conv_lhs => rw [← union_sdiff_of_subset ha']
  exact card_union_left G disjoint_sdiff c
 have e2 : #(G.interedges a' c) = #(G.interedges a' c') + #(G.interedges a' (c \ c')) := by
  conv_lhs => rw [← union_sdiff_of_subset hc']
  exact card_union_right G a' disjoint_sdiff
 have h1 : (#(G.interedges (a \ a') c) : ℝ) ≤ q * k₁ * #c :=
  e_small hb sdiff_subset hac k₁ hk₁ hk₁a hda hc
 have h2 : (#(G.interedges a' (c \ c')) : ℝ) ≤ q * k₂ * #a := by
  have hm : #(G.interedges a' (c \ c')) ≤ #(G.interedges a (c \ c')) :=
   card_le_card (G.interedges_mono ha' subset_rfl)
  haveI : Std.Symm G.Adj := G.symm
  have hcomm : #(G.interedges a (c \ c')) = #(G.interedges (c \ c') a) :=
   Rel.card_interedges_comm (r := G.Adj) _ _
  rw [hcomm] at hm
  have := e_small hb (sdiff_subset : c \ c' ⊆ c) hac.symm k₂ hk₂ hk₂c hdc ha
  calc (#(G.interedges a' (c \ c')) : ℝ) ≤ #(G.interedges (c \ c') a) := by exact_mod_cast hm
    _ ≤ q * k₂ * #a := this
 have e1' : (#(G.interedges a c) : ℝ) = #(G.interedges a' c) + #(G.interedges (a \ a') c) := by
  exact_mod_cast e1
 have e2' : (#(G.interedges a' c) : ℝ) = #(G.interedges a' c') + #(G.interedges a' (c \ c')) := by
  exact_mod_cast e2
 linarith
theorem energy_drop {q m₀ : ℝ} (hb : Bounded G q m₀) (hq : 0 ≤ q) {a a' c c' : Finset α}
  (ha' : a' ⊆ a) (hc' : c' ⊆ c) (hac : Disjoint a c) (ha'ne : a'.Nonempty)
  (hc'ne : c'.Nonempty) (k₁ k₂ : ℕ) (hk₁ : m₀ ≤ k₁) (hk₁a : k₁ ≤ #a) (hda : #(a \ a') ≤ k₁)
  (hk₂ : m₀ ≤ k₂) (hk₂c : k₂ ≤ #c) (hdc : #(c \ c') ≤ k₂) (ha : m₀ ≤ #a) (hc : m₀ ≤ #c) :
  (#a : ℝ) * #c * (G.edgeDensity a c : ℝ) ^ 2 - 2 * q * (q * k₁ * #c + q * k₂ * #a) ≤
   (#a' : ℝ) * #c' * (G.edgeDensity a' c' : ℝ) ^ 2 := by
 set e : ℝ := (#(G.interedges a c) : ℝ)
 set e' : ℝ := (#(G.interedges a' c') : ℝ)
 set L := q * k₁ * #c + q * k₂ * #a
 have hL : 0 ≤ L := by positivity
 have hdrop : e - L ≤ e' := by have := e_drop hb ha' hc' hac k₁ k₂ hk₁ hk₁a hda hk₂ hk₂c hdc ha hc; linarith
 have he' : 0 ≤ e' := Nat.cast_nonneg _
 have he : 0 ≤ e := Nat.cast_nonneg _
 have hapos : (0 : ℝ) < #a' := Nat.cast_pos.mpr ha'ne.card_pos
 have hcpos : (0 : ℝ) < #c' := Nat.cast_pos.mpr hc'ne.card_pos
 have hAa : (#a' : ℝ) ≤ #a := by exact_mod_cast card_le_card ha'
 have hCc : (#c' : ℝ) ≤ #c := by exact_mod_cast card_le_card hc'
 have hAC : (0 : ℝ) < #a * #c := by nlinarith
 have hd : (G.edgeDensity a c : ℝ) = e / (#a * #c) := by
  rw [eq_div_iff hAC.ne']; linear_combination mul_density G a c
 have hd' : (G.edgeDensity a' c' : ℝ) = e' / (#a' * #c') := by
  rw [eq_div_iff (mul_pos hapos hcpos).ne']; linear_combination mul_density G a' c'
 have hdq : (G.edgeDensity a c : ℝ) ≤ q := by
  rw [hd, div_le_iff₀ hAC]
  have := hb a c hac ha hc
  linarith
 have hE : (#a : ℝ) * #c * (G.edgeDensity a c : ℝ) ^ 2 = e * G.edgeDensity a c := by
  rw [hd]; field_simp
 have hE' : (#a' : ℝ) * #c' * (G.edgeDensity a' c' : ℝ) ^ 2 = e' ^ 2 / (#a' * #c') := by
  rw [hd']; field_simp
 have hE'low : e' ^ 2 / (#a * #c) ≤ e' ^ 2 / (#a' * #c') :=
  div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hapos hcpos)
   (mul_le_mul hAa hCc hcpos.le (by positivity))
 rw [hE, hE']
 have hd0 : 0 ≤ (G.edgeDensity a c : ℝ) := by exact_mod_cast G.edgeDensity_nonneg a c
 rcases le_or_gt e L with hcase | hcase
 ·
  have : e * G.edgeDensity a c ≤ L * q := mul_le_mul hcase hdq hd0 hL
  have : 0 ≤ e' ^ 2 / (#a' * #c') := by positivity
  nlinarith
 ·
  have hsq : e ^ 2 - 2 * e * L ≤ e' ^ 2 := by nlinarith
  have : (e ^ 2 - 2 * e * L) / (#a * #c) ≤ e' ^ 2 / (#a * #c) :=
   div_le_div_of_nonneg_right hsq hAC.le
  have hdiv : (e ^ 2 - 2 * e * L) / (#a * #c) = e * G.edgeDensity a c - 2 * L * G.edgeDensity a c := by
   rw [hd]; field_simp
  have : 2 * L * G.edgeDensity a c ≤ 2 * q * L := by nlinarith
  linarith
end DPEnergy
namespace DPEnergy
open Finset
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
theorem density_perturb {q m₀ θ : ℝ} (hb : Bounded G q m₀) (hq : 0 ≤ q) (hθ : 0 ≤ θ)
  (hθ4 : θ ≤ 1 / 4) {X X' Y Y' : Finset α} (hX' : X' ⊆ X) (hY' : Y' ⊆ Y) (hXY : Disjoint X Y)
  (hX'ne : X'.Nonempty) (hY'ne : Y'.Nonempty) (k₁ k₂ : ℕ) (hk₁ : m₀ ≤ k₁) (hk₁X : k₁ ≤ #X)
  (hdX : #(X \ X') ≤ k₁) (hk₁θ : (k₁ : ℝ) ≤ θ * #X) (hk₂ : m₀ ≤ k₂) (hk₂Y : k₂ ≤ #Y)
  (hdY : #(Y \ Y') ≤ k₂) (hk₂θ : (k₂ : ℝ) ≤ θ * #Y) (hX : m₀ ≤ #X) (hY : m₀ ≤ #Y) :
  |(G.edgeDensity X' Y' : ℝ) - G.edgeDensity X Y| ≤ 4 * θ * q := by
 set e : ℝ := (#(G.interedges X Y) : ℝ)
 set e' : ℝ := (#(G.interedges X' Y') : ℝ)
 have hxpos : (0 : ℝ) < #X' := Nat.cast_pos.mpr hX'ne.card_pos
 have hypos : (0 : ℝ) < #Y' := Nat.cast_pos.mpr hY'ne.card_pos
 have hXX : (#X' : ℝ) ≤ #X := by exact_mod_cast card_le_card hX'
 have hYY : (#Y' : ℝ) ≤ #Y := by exact_mod_cast card_le_card hY'
 have hXpos : (0 : ℝ) < #X := lt_of_lt_of_le hxpos hXX
 have hYpos : (0 : ℝ) < #Y := lt_of_lt_of_le hypos hYY
 have hsX : (#X : ℝ) = #X' + #(X \ X') := by
  rw [← card_sdiff_add_card_eq_card hX']; push_cast; ring
 have hsY : (#Y : ℝ) = #Y' + #(Y \ Y') := by
  rw [← card_sdiff_add_card_eq_card hY']; push_cast; ring
 have hX'big : (1 - θ) * #X ≤ #X' := by
  have : (#(X \ X') : ℝ) ≤ θ * #X := le_trans (by exact_mod_cast hdX) hk₁θ
  linarith
 have hY'big : (1 - θ) * #Y ≤ #Y' := by
  have : (#(Y \ Y') : ℝ) ≤ θ * #Y := le_trans (by exact_mod_cast hdY) hk₂θ
  linarith
 have hd : (G.edgeDensity X Y : ℝ) = e / (#X * #Y) := by
  rw [eq_div_iff (mul_pos hXpos hYpos).ne']; linear_combination mul_density G X Y
 have hd' : (G.edgeDensity X' Y' : ℝ) = e' / (#X' * #Y') := by
  rw [eq_div_iff (mul_pos hxpos hypos).ne']; linear_combination mul_density G X' Y'
 have hdq : e ≤ q * #X * #Y := hb X Y hXY hX hY
 have hee' : e' ≤ e := Nat.cast_le.mpr (card_le_card (G.interedges_mono hX' hY'))
 have hθq : 0 ≤ θ * q := mul_nonneg hθ hq
 have hdrop := e_drop hb hX' hY' hXY k₁ k₂ hk₁ hk₁X hdX hk₂ hk₂Y hdY hX hY
 have he0 : 0 ≤ e := Nat.cast_nonneg _
 have he'0 : 0 ≤ e' := Nat.cast_nonneg _
 rw [abs_le, hd, hd']
 have hP : (0 : ℝ) < #X * #Y := mul_pos hXpos hYpos
 have hP' : (0 : ℝ) < #X' * #Y' := mul_pos hxpos hypos
 have hprod : (1 - 2 * θ) * (#X * #Y) ≤ #X' * #Y' := by
  have h1 : (1 - θ) * (1 - θ) * (#X * #Y) ≤ #X' * #Y' := by
   calc (1 - θ) * (1 - θ) * (#X * #Y) = ((1 - θ) * #X) * ((1 - θ) * #Y) := by ring
     _ ≤ #X' * #Y' := mul_le_mul hX'big hY'big (by nlinarith) hxpos.le
  nlinarith
 constructor
 ·
  have h1 : e / (#X * #Y) - 2 * θ * q ≤ e' / (#X * #Y) := by
   rw [div_sub' hP.ne', div_le_div_iff_of_pos_right hP]
   have : q * k₁ * #Y + q * k₂ * #X ≤ 2 * θ * q * (#X * #Y) := by
    have a1 : q * k₁ * #Y ≤ θ * q * (#X * #Y) := by
     calc q * k₁ * #Y ≤ q * (θ * #X) * #Y :=
           mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk₁θ hq) hYpos.le
       _ = θ * q * (#X * #Y) := by ring
    have a2 : q * k₂ * #X ≤ θ * q * (#X * #Y) := by
     calc q * k₂ * #X ≤ q * (θ * #Y) * #X :=
           mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk₂θ hq) hXpos.le
       _ = θ * q * (#X * #Y) := by ring
    linarith
   linarith
  have h2 : e' / (#X * #Y) ≤ e' / (#X' * #Y') :=
   div_le_div_of_nonneg_left he'0 hP' (mul_le_mul hXX hYY hypos.le hXpos.le)
  linarith
 ·
  have h12 : (0 : ℝ) < 1 - 2 * θ := by linarith
  have h1 : e' / (#X' * #Y') ≤ e / ((1 - 2 * θ) * (#X * #Y)) :=
   div_le_div₀ he0 hee' (mul_pos h12 hP) hprod
  have h2 : e / ((1 - 2 * θ) * (#X * #Y)) - e / (#X * #Y) ≤ 4 * θ * q := by
   have hd0 : e / (#X * #Y) ≤ q := by rw [div_le_iff₀ hP]; linarith
   have eq1 : e / ((1 - 2 * θ) * (#X * #Y)) - e / (#X * #Y) =
     (2 * θ / (1 - 2 * θ)) * (e / (#X * #Y)) := by
    field_simp; ring
   have hfrac : 2 * θ / (1 - 2 * θ) ≤ 4 * θ := by
    rw [div_le_iff₀ h12]; nlinarith
   rw [eq1]
   have hdn : 0 ≤ e / (#X * #Y) := div_nonneg he0 hP.le
   calc (2 * θ / (1 - 2 * θ)) * (e / (#X * #Y)) ≤ (4 * θ) * q :=
         mul_le_mul hfrac hd0 hdn (by positivity)
     _ = 4 * θ * q := rfl
  linarith
end DPEnergy
namespace DPEnergy
open Finset
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
set_option maxHeartbeats 1000000 in
theorem piece_increment {q m₀ ε θ p : ℝ} (hb : Bounded G q m₀) (hq : 0 ≤ q) (hp : 0 ≤ p)
  (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ : 0 ≤ θ) (hθε : θ ≤ ε / 2) (hθ4 : θ / ε ≤ 1 / 4)
  (hdevθ : 4 * (θ / ε) * q + 4 * θ * q ≤ ε * p / 2)
  {a c U₁ W₁ a' c' : Finset α} (hac : Disjoint a c) (hU₁ : U₁ ⊆ a) (hW₁ : W₁ ⊆ c)
  (ha' : a' ⊆ a) (hc' : c' ⊆ c) (hsU : ε * #a ≤ #U₁) (hsW : ε * #c ≤ #W₁)
  (hdev : ε * p ≤ |(G.edgeDensity U₁ W₁ : ℝ) - G.edgeDensity a c|)
  (k₁ k₂ : ℕ) (hk₁ : m₀ ≤ k₁) (hk₁θ : (k₁ : ℝ) ≤ θ * #a) (hda : #(a \ a') ≤ k₁)
  (hk₂ : m₀ ≤ k₂) (hk₂θ : (k₂ : ℝ) ≤ θ * #c) (hdc : #(c \ c') ≤ k₂)
  (hU₁m : m₀ ≤ #U₁) (hW₁m : m₀ ≤ #W₁)
  (hU₁ne : (U₁ ∩ a').Nonempty) (hW₁ne : (W₁ ∩ c').Nonempty)
  (A : Finpartition ((U₁ ∩ a') ∪ (a' \ U₁))) (B : Finpartition ((W₁ ∩ c') ∪ (c' \ W₁)))
  (hA : ∀ x ∈ A.parts, x ⊆ U₁ ∩ a' ∨ x ⊆ a' \ U₁)
  (hB : ∀ y ∈ B.parts, y ⊆ W₁ ∩ c' ∨ y ⊆ c' \ W₁) :
  (#a : ℝ) * #c * (G.edgeDensity a c : ℝ) ^ 2 + (ε / 2) ^ 4 * p ^ 2 * (#a' * #c') -
    2 * q * (q * k₁ * #c + q * k₂ * #a) ≤
   ∑ xy ∈ A.parts ×ˢ B.parts, (#xy.1 : ℝ) * #xy.2 * (G.edgeDensity xy.1 xy.2 : ℝ) ^ 2 := by
 have eA : (U₁ ∩ a') ∪ (a' \ U₁) = a' := by ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
 have eC : (W₁ ∩ c') ∪ (c' \ W₁) = c' := by ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
 have dA : Disjoint (U₁ ∩ a') (a' \ U₁) :=
  disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
 have dC : Disjoint (W₁ ∩ c') (c' \ W₁) :=
  disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
 have hUa : (#U₁ : ℝ) ≤ #a := by exact_mod_cast card_le_card hU₁
 have hWc : (#W₁ : ℝ) ≤ #c := by exact_mod_cast card_le_card hW₁
 have hU1d : U₁ \ (U₁ ∩ a') ⊆ a \ a' := fun x hx => by
  obtain ⟨hxU, hxn⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨hU₁ hxU, fun h => hxn (mem_inter.mpr ⟨hxU, h⟩)⟩
 have hW1d : W₁ \ (W₁ ∩ c') ⊆ c \ c' := fun x hx => by
  obtain ⟨hxW, hxn⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨hW₁ hxW, fun h => hxn (mem_inter.mpr ⟨hxW, h⟩)⟩
 have hdU1 : #(U₁ \ (U₁ ∩ a')) ≤ k₁ := (card_le_card hU1d).trans hda
 have hdW1 : #(W₁ \ (W₁ ∩ c')) ≤ k₂ := (card_le_card hW1d).trans hdc
 have hU1big : (ε / 2) * #a ≤ #(U₁ ∩ a') := by
  have h1 : (#U₁ : ℝ) = #(U₁ ∩ a') + #(U₁ \ (U₁ ∩ a')) := by
   rw [← card_sdiff_add_card_eq_card (inter_subset_left : U₁ ∩ a' ⊆ U₁)]; push_cast; ring
  have h2 : (#(U₁ \ (U₁ ∩ a')) : ℝ) ≤ θ * #a := le_trans (by exact_mod_cast hdU1) hk₁θ
  have h3 : θ * #a ≤ ε / 2 * #a := mul_le_mul_of_nonneg_right hθε (Nat.cast_nonneg _)
  linarith
 have hW1big : (ε / 2) * #c ≤ #(W₁ ∩ c') := by
  have h1 : (#W₁ : ℝ) = #(W₁ ∩ c') + #(W₁ \ (W₁ ∩ c')) := by
   rw [← card_sdiff_add_card_eq_card (inter_subset_left : W₁ ∩ c' ⊆ W₁)]; push_cast; ring
  have h2 : (#(W₁ \ (W₁ ∩ c')) : ℝ) ≤ θ * #c := le_trans (by exact_mod_cast hdW1) hk₂θ
  have h3 : θ * #c ≤ ε / 2 * #c := mul_le_mul_of_nonneg_right hθε (Nat.cast_nonneg _)
  linarith
 have ha'a : (#a' : ℝ) ≤ #a := by exact_mod_cast card_le_card ha'
 have hc'c : (#c' : ℝ) ≤ #c := by exact_mod_cast card_le_card hc'
 have hε2 : 0 ≤ ε / 2 := by positivity
 have hsU' : ε / 2 * #((U₁ ∩ a') ∪ (a' \ U₁)) ≤ #(U₁ ∩ a') := by
  rw [eA]; exact le_trans (mul_le_mul_of_nonneg_left ha'a hε2) hU1big
 have hsW' : ε / 2 * #((W₁ ∩ c') ∪ (c' \ W₁)) ≤ #(W₁ ∩ c') := by
  rw [eC]; exact le_trans (mul_le_mul_of_nonneg_left hc'c hε2) hW1big
 have hm₀a : m₀ ≤ #a := le_trans hU₁m (by exact_mod_cast card_le_card hU₁)
 have hm₀c : m₀ ≤ #c := le_trans hW₁m (by exact_mod_cast card_le_card hW₁)
 have hεa : ε * #a ≤ #U₁ := hsU
 have hk₁U : (k₁ : ℝ) ≤ θ / ε * #U₁ := by
  calc (k₁ : ℝ) ≤ θ * #a := hk₁θ
    _ = θ / ε * (ε * #a) := by field_simp
    _ ≤ θ / ε * #U₁ := mul_le_mul_of_nonneg_left hsU (by positivity)
 have hk₂W : (k₂ : ℝ) ≤ θ / ε * #W₁ := by
  calc (k₂ : ℝ) ≤ θ * #c := hk₂θ
    _ = θ / ε * (ε * #c) := by field_simp
    _ ≤ θ / ε * #W₁ := mul_le_mul_of_nonneg_left hsW (by positivity)
 have hk₁Un : k₁ ≤ #U₁ := by
  have h3 : θ * #a ≤ ε * #a := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have : (k₁ : ℝ) ≤ #U₁ := by linarith
  exact_mod_cast this
 have hk₂Wn : k₂ ≤ #W₁ := by
  have h3 : θ * #c ≤ ε * #c := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have : (k₂ : ℝ) ≤ #W₁ := by linarith
  exact_mod_cast this
 have hk₁a : k₁ ≤ #a := le_trans hk₁Un (card_le_card hU₁)
 have hk₂c : k₂ ≤ #c := le_trans hk₂Wn (card_le_card hW₁)
 have hUW : Disjoint U₁ W₁ := disjoint_of_subset_left hU₁ (disjoint_of_subset_right hW₁ hac)
 have hθε0 : 0 ≤ θ / ε := by positivity
 have hp1 := density_perturb hb hq hθε0 hθ4 (inter_subset_left : U₁ ∩ a' ⊆ U₁)
  (inter_subset_left : W₁ ∩ c' ⊆ W₁) hUW hU₁ne hW₁ne k₁ k₂ hk₁ hk₁Un hdU1 hk₁U hk₂ hk₂Wn hdW1
  hk₂W hU₁m hW₁m
 have ha'ne : a'.Nonempty := hU₁ne.mono inter_subset_right
 have hc'ne : c'.Nonempty := hW₁ne.mono inter_subset_right
 have hθ4' : θ ≤ 1 / 4 := by
  have h := (div_le_iff₀ hε).mp hθ4
  linarith
 have hp2 := density_perturb hb hq hθ hθ4' ha' hc' hac ha'ne hc'ne k₁ k₂ hk₁ hk₁a hda hk₁θ hk₂
  hk₂c hdc hk₂θ hm₀a hm₀c
 have hdev' : ε / 2 * p ≤ |(G.edgeDensity (U₁ ∩ a') (W₁ ∩ c') : ℝ) -
   G.edgeDensity ((U₁ ∩ a') ∪ (a' \ U₁)) ((W₁ ∩ c') ∪ (c' \ W₁))| := by
  rw [eA, eC]
  have t1 := abs_sub_abs_le_abs_sub ((G.edgeDensity U₁ W₁ : ℝ) - G.edgeDensity a c)
   ((G.edgeDensity (U₁ ∩ a') (W₁ ∩ c') : ℝ) - G.edgeDensity a' c')
  have t2 : |((G.edgeDensity U₁ W₁ : ℝ) - G.edgeDensity a c) -
    ((G.edgeDensity (U₁ ∩ a') (W₁ ∩ c') : ℝ) - G.edgeDensity a' c')| ≤
    |(G.edgeDensity (U₁ ∩ a') (W₁ ∩ c') : ℝ) - G.edgeDensity U₁ W₁| +
     |(G.edgeDensity a' c' : ℝ) - G.edgeDensity a c| := by
   have := abs_sub_le ((G.edgeDensity U₁ W₁ : ℝ) - G.edgeDensity a c)
    ((G.edgeDensity (U₁ ∩ a') (W₁ ∩ c') : ℝ) - G.edgeDensity a c)
    ((G.edgeDensity (U₁ ∩ a') (W₁ ∩ c') : ℝ) - G.edgeDensity a' c')
   calc _ ≤ |((G.edgeDensity U₁ W₁ : ℝ) - G.edgeDensity a c) -
           ((G.edgeDensity (U₁ ∩ a') (W₁ ∩ c') : ℝ) - G.edgeDensity a c)| +
         |((G.edgeDensity (U₁ ∩ a') (W₁ ∩ c') : ℝ) - G.edgeDensity a c) -
           ((G.edgeDensity (U₁ ∩ a') (W₁ ∩ c') : ℝ) - G.edgeDensity a' c')| := this
     _ = _ := by
       congr 1
       · rw [abs_sub_comm]; ring_nf
       · ring_nf
  linarith
 have hgain := refine_gain G (U₁ ∩ a') (a' \ U₁) (W₁ ∩ c') (c' \ W₁) dA dC hU₁ne hW₁ne (ε / 2) p
  hε2 hp hsU' hsW' hdev' A B hA hB
 have c1 : (#((U₁ ∩ a') ∪ (a' \ U₁)) : ℝ) = #a' := by rw [eA]
 have c2 : (#((W₁ ∩ c') ∪ (c' \ W₁)) : ℝ) = #c' := by rw [eC]
 have c3 : (G.edgeDensity ((U₁ ∩ a') ∪ (a' \ U₁)) ((W₁ ∩ c') ∪ (c' \ W₁)) : ℝ) =
   G.edgeDensity a' c' := by rw [eA, eC]
 rw [c1, c2, c3] at hgain
 have hdrop := energy_drop hb hq ha' hc' hac ha'ne hc'ne k₁ k₂ hk₁ hk₁a hda hk₂ hk₂c hdc hm₀a hm₀c
 linarith
end DPEnergy
namespace DPEnergy
open Finset
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
def ofPieces (P : Finset (Finset α)) (hd : (P : Set (Finset α)).PairwiseDisjoint id)
  (hne : ∀ u ∈ P, u.Nonempty) : Finpartition (P.biUnion id) where
 parts := P
 supIndep := (Finset.supIndep_iff_pairwiseDisjoint).mpr hd
 sup_parts := (Finset.sup_eq_biUnion P id)
 bot_notMem := fun h => by
  obtain ⟨x, hx⟩ := hne ⊥ h
  exact absurd hx (notMem_empty x)
set_option maxHeartbeats 2000000 in
theorem refine_family {q m₀ ε θ p : ℝ} (hb : Bounded G q m₀) (hq : 0 ≤ q) (hp : 0 ≤ p)
  (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ : 0 ≤ θ) (hθε : θ ≤ ε / 2) (hθ4 : θ / ε ≤ 1 / 4)
  (hdevθ : 4 * (θ / ε) * q + 4 * θ * q ≤ ε * p / 2)
  (F : Finset (Finset α)) (hFd : (F : Set (Finset α)).PairwiseDisjoint id)
  (hFne : ∀ x ∈ F, x.Nonempty)
  (Irr : Finset (Finset α × Finset α)) (hIrr : Irr ⊆ F.offDiag)
  (Uw Ww : Finset α × Finset α → Finset α)
  (hU : ∀ xy ∈ Irr, Uw xy ⊆ xy.1 ∧ ε * #xy.1 ≤ #(Uw xy) ∧ m₀ ≤ #(Uw xy))
  (hW : ∀ xy ∈ Irr, Ww xy ⊆ xy.2 ∧ ε * #xy.2 ≤ #(Ww xy) ∧ m₀ ≤ #(Ww xy))
  (hdev : ∀ xy ∈ Irr,
   ε * p ≤ |(G.edgeDensity (Uw xy) (Ww xy) : ℝ) - G.edgeDensity xy.1 xy.2|)
  (P : Finset α → Finset (Finset α))
  (hPd : ∀ x ∈ F, ((P x : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint id)
  (hPne : ∀ x ∈ F, ∀ u ∈ P x, u.Nonempty) (hPsub : ∀ x ∈ F, ∀ u ∈ P x, u ⊆ x)
  (hPresp : ∀ xy ∈ Irr, (∀ u ∈ P xy.1, u ⊆ Uw xy ∨ Disjoint u (Uw xy)) ∧
   (∀ v ∈ P xy.2, v ⊆ Ww xy ∨ Disjoint v (Ww xy)))
  (k : ℕ) (hk : m₀ ≤ k) (hkθ : ∀ x ∈ F, (k : ℝ) ≤ θ * #x)
  (hleft : ∀ x ∈ F, #(x \ (P x).biUnion id) ≤ k) (hm₀ : ∀ x ∈ F, m₀ ≤ #x) :
  ∑ xy ∈ F.offDiag, ((#xy.1 : ℝ) * #xy.2 * (G.edgeDensity xy.1 xy.2 : ℝ) ^ 2 -
    2 * q * (q * k * #xy.2 + q * k * #xy.1)) +
   (ε / 2) ^ 4 * p ^ 2 * ∑ xy ∈ Irr, (#((P xy.1).biUnion id) : ℝ) * #((P xy.2).biUnion id) ≤
   ∑ uv ∈ (F.biUnion P).offDiag, (#uv.1 : ℝ) * #uv.2 * (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 := by
 classical
 set f : Finset α × Finset α → ℝ := fun uv => (#uv.1 : ℝ) * #uv.2 * (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2
 have hf : ∀ uv, 0 ≤ f uv := fun uv => by simp only [f]; positivity
 set star : Finset α → Finset α := fun x => (P x).biUnion id
 have hstar_sub (x : Finset α) (hx : x ∈ F) : star x ⊆ x := fun z hz => by
  obtain ⟨u, hu, hzu⟩ := mem_biUnion.mp hz
  exact hPsub x hx u hu hzu
 have hdisjF (x y : Finset α) (hx : x ∈ F) (hy : y ∈ F) (hne : x ≠ y) : Disjoint x y :=
  hFd hx hy hne
 have hstar_big (x : Finset α) (hx : x ∈ F) : (1 - θ) * #x ≤ #(star x) := by
  have h1 : (#x : ℝ) = #(star x) + #(x \ star x) := by
   rw [← card_sdiff_add_card_eq_card (hstar_sub x hx)]; push_cast; ring
  have h2 : (#(x \ star x) : ℝ) ≤ θ * #x := le_trans (by exact_mod_cast hleft x hx) (hkθ x hx)
  linarith
 have hxpos (x : Finset α) (hx : x ∈ F) : (0 : ℝ) < #x := Nat.cast_pos.mpr (hFne x hx).card_pos
 have hθ1 : θ < 1 := by
  have h := (div_le_iff₀ hε).mp hθ4; linarith
 have hstar_ne (x : Finset α) (hx : x ∈ F) : (star x).Nonempty := by
  rw [← card_pos]
  have := hstar_big x hx
  have : (0 : ℝ) < #(star x) := lt_of_lt_of_le (mul_pos (by linarith) (hxpos x hx)) this
  exact_mod_cast this
 let Ppart (x : Finset α) (hx : x ∈ F) : Finpartition (star x) :=
  ofPieces (P x) (hPd x hx) (hPne x hx)
 have hblocks_sub : F.offDiag.biUnion (fun xy => P xy.1 ×ˢ P xy.2) ⊆ (F.biUnion P).offDiag := by
  intro uv huv
  obtain ⟨xy, hxy, huvxy⟩ := mem_biUnion.mp huv
  obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hxy
  obtain ⟨hu, hv⟩ := mem_product.mp huvxy
  refine mem_offDiag.mpr ⟨mem_biUnion.mpr ⟨_, hx, hu⟩, mem_biUnion.mpr ⟨_, hy, hv⟩, fun e => ?_⟩
  obtain ⟨z, hz⟩ := hPne _ hx _ hu
  have h1 := hPsub _ hx _ hu hz
  have h2 := hPsub _ hy _ hv (e ▸ hz)
  exact Finset.disjoint_left.mp (hdisjF _ _ hx hy hne) h1 h2
 have hPdisjoint (x y : Finset α) (hx : x ∈ F) (hy : y ∈ F) (hne : x ≠ y) : Disjoint (P x) (P y) := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  obtain ⟨z, hz⟩ := hPne x hx u hu
  exact Finset.disjoint_left.mp (hdisjF x y hx hy hne) (hPsub x hx u hu hz) (hPsub y hy u hu' hz)
 have hbd : (F.offDiag : Set (Finset α × Finset α)).PairwiseDisjoint fun xy => P xy.1 ×ˢ P xy.2 := by
  intro xy hxy xy' hxy' hne
  obtain ⟨hx, hy, -⟩ := mem_offDiag.mp hxy
  obtain ⟨hx', hy', -⟩ := mem_offDiag.mp hxy'
  by_cases h1 : xy.1 = xy'.1
  · have h2 : xy.2 ≠ xy'.2 := fun h2 => hne (Prod.ext h1 h2)
    exact disjoint_product.mpr (Or.inr (hPdisjoint _ _ hy hy' h2))
  · exact disjoint_product.mpr (Or.inl (hPdisjoint _ _ hx hx' h1))
 have hsum : ∑ xy ∈ F.offDiag, ∑ uv ∈ P xy.1 ×ˢ P xy.2, f uv ≤
   ∑ uv ∈ (F.biUnion P).offDiag, f uv := by
  rw [← sum_biUnion hbd]
  exact sum_le_sum_of_subset_of_nonneg hblocks_sub fun _ _ _ => hf _
 have hpair (xy : Finset α × Finset α) (hxy : xy ∈ F.offDiag) :
   f xy - 2 * q * (q * k * #xy.2 + q * k * #xy.1) +
    (if xy ∈ Irr then (ε / 2) ^ 4 * p ^ 2 *
     ((#(star xy.1) : ℝ) * #(star xy.2)) else 0) ≤
    ∑ uv ∈ P xy.1 ×ˢ P xy.2, f uv := by
  obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hxy
  have hac := hdisjF _ _ hx hy hne
  have hk1a : k ≤ #xy.1 := by
   have : (k : ℝ) ≤ #xy.1 := le_trans (hkθ _ hx) (by nlinarith [hxpos _ hx])
   exact_mod_cast this
  have hk2c : k ≤ #xy.2 := by
   have : (k : ℝ) ≤ #xy.2 := le_trans (hkθ _ hy) (by nlinarith [hxpos _ hy])
   exact_mod_cast this
  split_ifs with hI
  · obtain ⟨hUa, hUs, hUm⟩ := hU xy hI
    obtain ⟨hWc, hWs, hWm⟩ := hW xy hI
    obtain ⟨hr1, hr2⟩ := hPresp xy hI
    have eA : (Uw xy ∩ star xy.1) ∪ (star xy.1 \ Uw xy) = star xy.1 := by
     ext z; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    have eC : (Ww xy ∩ star xy.2) ∪ (star xy.2 \ Ww xy) = star xy.2 := by
     ext z; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    have hUne : (Uw xy ∩ star xy.1).Nonempty := by
     rw [← card_pos]
     have h1 : (#(Uw xy) : ℝ) ≤ #(Uw xy ∩ star xy.1) + #(xy.1 \ star xy.1) := by
      have : Uw xy ⊆ (Uw xy ∩ star xy.1) ∪ (xy.1 \ star xy.1) := fun z hz => by
       by_cases h : z ∈ star xy.1
       · exact mem_union_left _ (mem_inter.mpr ⟨hz, h⟩)
       · exact mem_union_right _ (mem_sdiff.mpr ⟨hUa hz, h⟩)
      exact_mod_cast (card_le_card this).trans (card_union_le _ _)
     have h2 : (#(xy.1 \ star xy.1) : ℝ) ≤ θ * #xy.1 :=
      le_trans (by exact_mod_cast hleft _ hx) (hkθ _ hx)
     have h3 : θ * #xy.1 < ε * #xy.1 :=
      mul_lt_mul_of_pos_right (by linarith) (hxpos _ hx)
     have : (0 : ℝ) < #(Uw xy ∩ star xy.1) := by linarith
     exact_mod_cast this
    have hWne : (Ww xy ∩ star xy.2).Nonempty := by
     rw [← card_pos]
     have h1 : (#(Ww xy) : ℝ) ≤ #(Ww xy ∩ star xy.2) + #(xy.2 \ star xy.2) := by
      have : Ww xy ⊆ (Ww xy ∩ star xy.2) ∪ (xy.2 \ star xy.2) := fun z hz => by
       by_cases h : z ∈ star xy.2
       · exact mem_union_left _ (mem_inter.mpr ⟨hz, h⟩)
       · exact mem_union_right _ (mem_sdiff.mpr ⟨hWc hz, h⟩)
      exact_mod_cast (card_le_card this).trans (card_union_le _ _)
     have h2 : (#(xy.2 \ star xy.2) : ℝ) ≤ θ * #xy.2 :=
      le_trans (by exact_mod_cast hleft _ hy) (hkθ _ hy)
     have h3 : θ * #xy.2 < ε * #xy.2 :=
      mul_lt_mul_of_pos_right (by linarith) (hxpos _ hy)
     have : (0 : ℝ) < #(Ww xy ∩ star xy.2) := by linarith
     exact_mod_cast this
    have hA : ∀ u ∈ ((Ppart xy.1 hx).copy eA.symm).parts,
      u ⊆ Uw xy ∩ star xy.1 ∨ u ⊆ star xy.1 \ Uw xy := by
     intro u hu
     simp only [Finpartition.copy_parts, Ppart, ofPieces] at hu
     have husub : u ⊆ star xy.1 := fun z hz => mem_biUnion.mpr ⟨u, hu, hz⟩
     rcases hr1 u hu with h | h
     · exact Or.inl (subset_inter h husub)
     · exact Or.inr fun z hz => mem_sdiff.mpr ⟨husub hz, Finset.disjoint_left.mp h hz⟩
    have hB : ∀ v ∈ ((Ppart xy.2 hy).copy eC.symm).parts,
      v ⊆ Ww xy ∩ star xy.2 ∨ v ⊆ star xy.2 \ Ww xy := by
     intro v hv
     simp only [Finpartition.copy_parts, Ppart, ofPieces] at hv
     have hvsub : v ⊆ star xy.2 := fun z hz => mem_biUnion.mpr ⟨v, hv, hz⟩
     rcases hr2 v hv with h | h
     · exact Or.inl (subset_inter h hvsub)
     · exact Or.inr fun z hz => mem_sdiff.mpr ⟨hvsub hz, Finset.disjoint_left.mp h hz⟩
    have h := piece_increment hb hq hp hε hε1 hθ hθε hθ4 hdevθ hac hUa hWc (hstar_sub _ hx)
     (hstar_sub _ hy) hUs hWs (hdev xy hI) k k hk (hkθ _ hx) (hleft _ hx) hk (hkθ _ hy)
     (hleft _ hy) hUm hWm hUne hWne ((Ppart xy.1 hx).copy eA.symm)
     ((Ppart xy.2 hy).copy eC.symm) hA hB
    simp only [Finpartition.copy_parts, Ppart, ofPieces] at h
    simp only [f]
    linarith
  · have h1 := energy_refine G (Ppart xy.1 hx) (Ppart xy.2 hy)
    simp only [Ppart, ofPieces] at h1
    have h2 := energy_drop hb hq (hstar_sub _ hx) (hstar_sub _ hy) hac (hstar_ne _ hx)
     (hstar_ne _ hy) k k hk hk1a (hleft _ hx) hk hk2c (hleft _ hy) (hm₀ _ hx) (hm₀ _ hy)
    simp only [f, add_zero]
    linarith
 calc ∑ xy ∈ F.offDiag, ((#xy.1 : ℝ) * #xy.2 * (G.edgeDensity xy.1 xy.2 : ℝ) ^ 2 -
         2 * q * (q * k * #xy.2 + q * k * #xy.1)) +
       (ε / 2) ^ 4 * p ^ 2 * ∑ xy ∈ Irr, (#(star xy.1) : ℝ) * #(star xy.2)
     = ∑ xy ∈ F.offDiag, (f xy - 2 * q * (q * k * #xy.2 + q * k * #xy.1) +
         (if xy ∈ Irr then (ε / 2) ^ 4 * p ^ 2 * ((#(star xy.1) : ℝ) * #(star xy.2)) else 0)) := by
       rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hIrr, mul_sum]
   _ ≤ ∑ xy ∈ F.offDiag, ∑ uv ∈ P xy.1 ×ˢ P xy.2, f uv := sum_le_sum hpair
   _ ≤ _ := hsum
end DPEnergy
namespace DPEnergy
open Finset
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
theorem family_energy_le {q m₀ : ℝ} (hb : Bounded G q m₀) (hq : 0 ≤ q) (F : Finset (Finset α))
  (hFd : (F : Set (Finset α)).PairwiseDisjoint id) (hm : ∀ x ∈ F, m₀ ≤ #x) :
  ∑ xy ∈ F.offDiag, (#xy.1 : ℝ) * #xy.2 * (G.edgeDensity xy.1 xy.2 : ℝ) ^ 2 ≤
   q ^ 2 * (∑ x ∈ F, (#x : ℝ)) ^ 2 := by
 have hd (xy : Finset α × Finset α) (h : xy ∈ F.offDiag) : (G.edgeDensity xy.1 xy.2 : ℝ) ≤ q := by
  obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp h
  rcases eq_or_lt_of_le (Nat.cast_nonneg (#xy.1 * #xy.2) : (0 : ℝ) ≤ (#xy.1 * #xy.2 : ℕ)) with h0 | hpos
  · rw [SimpleGraph.edgeDensity_def]
    have : ((#xy.1 : ℚ) * #xy.2) = 0 := by exact_mod_cast h0.symm
    rw [this, div_zero]; push_cast; exact hq
  · push_cast at hpos
    have e := mul_density G xy.1 xy.2
    have hbd := hb xy.1 xy.2 (hFd hx hy hne) (hm _ hx) (hm _ hy)
    have : (#xy.1 : ℝ) * #xy.2 * G.edgeDensity xy.1 xy.2 ≤ (#xy.1 : ℝ) * #xy.2 * q := by
     rw [e]; linarith
    exact le_of_mul_le_mul_left this hpos
 calc ∑ xy ∈ F.offDiag, (#xy.1 : ℝ) * #xy.2 * (G.edgeDensity xy.1 xy.2 : ℝ) ^ 2
     ≤ ∑ xy ∈ F.offDiag, (#xy.1 : ℝ) * #xy.2 * q ^ 2 := by
       refine sum_le_sum fun xy h => ?_
       have h0 : (0 : ℝ) ≤ G.edgeDensity xy.1 xy.2 := by exact_mod_cast G.edgeDensity_nonneg _ _
       exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (hd xy h) 2) (by positivity)
   _ ≤ ∑ xy ∈ F ×ˢ F, (#xy.1 : ℝ) * #xy.2 * q ^ 2 :=
       sum_le_sum_of_subset_of_nonneg (fun xy h => by
         obtain ⟨h1, h2, -⟩ := mem_offDiag.mp h; exact mem_product.mpr ⟨h1, h2⟩)
         fun _ _ _ => by positivity
   _ = q ^ 2 * (∑ x ∈ F, (#x : ℝ)) ^ 2 := by
       rw [← sum_mul, sum_product, sq (∑ x ∈ F, (#x : ℝ)), sum_mul_sum]; ring
end DPEnergy
namespace DPEnergy
open Finset
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
lemma card_wit_le (F : Finset (Finset α)) (Irr : Finset (Finset α × Finset α))
  (hIrr : Irr ⊆ F.offDiag) (Uw Ww : Finset α × Finset α → Finset α) (x : Finset α) :
  #(wit Irr Uw Ww x) ≤ 2 * #F := by
 have h1 : #(Irr.filter (·.1 = x)) ≤ #F := by
  refine (card_le_card_of_injOn (fun xy => xy.2) (fun xy h => ?_) ?_).trans le_rfl
  · obtain ⟨h1, -⟩ := mem_filter.mp (mem_coe.mp h)
    exact mem_coe.mpr (mem_offDiag.mp (hIrr h1)).2.1
  · intro a ha b hb e
    have ha' := (mem_filter.mp (mem_coe.mp ha)).2
    have hb' := (mem_filter.mp (mem_coe.mp hb)).2
    exact Prod.ext (ha'.trans hb'.symm) e
 have h2 : #(Irr.filter (·.2 = x)) ≤ #F := by
  refine (card_le_card_of_injOn (fun xy => xy.1) (fun xy h => ?_) ?_).trans le_rfl
  · obtain ⟨h1, -⟩ := mem_filter.mp (mem_coe.mp h)
    exact mem_coe.mpr (mem_offDiag.mp (hIrr h1)).1
  · intro a ha b hb e
    have ha' := (mem_filter.mp (mem_coe.mp ha)).2
    have hb' := (mem_filter.mp (mem_coe.mp hb)).2
    exact Prod.ext e (ha'.trans hb'.symm)
 calc #(wit Irr Uw Ww x) ≤ #((Irr.filter (·.1 = x)).image Uw) + #((Irr.filter (·.2 = x)).image Ww) :=
       card_union_le _ _
   _ ≤ #(Irr.filter (·.1 = x)) + #(Irr.filter (·.2 = x)) := add_le_add card_image_le card_image_le
   _ ≤ 2 * #F := by omega
set_option maxHeartbeats 2000000 in
theorem srl_step {q m₀ ε θ p : ℝ} (hb : Bounded G q m₀) (hq : 0 ≤ q) (hp : 0 ≤ p)
  (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ : 0 ≤ θ) (hθε : θ ≤ ε / 2) (hθ4 : θ / ε ≤ 1 / 4)
  (hdevθ : 4 * (θ / ε) * q + 4 * θ * q ≤ ε * p / 2)
  (F : Finset (Finset α)) (hFd : (F : Set (Finset α)).PairwiseDisjoint id) (m : ℕ)
  (hFm : ∀ x ∈ F, #x = m) (hm₀m : m₀ ≤ m)
  (Irr : Finset (Finset α × Finset α)) (hIrr : Irr ⊆ F.offDiag)
  (Uw Ww : Finset α × Finset α → Finset α)
  (hU : ∀ xy ∈ Irr, Uw xy ⊆ xy.1 ∧ ε * #xy.1 ≤ #(Uw xy) ∧ m₀ ≤ #(Uw xy))
  (hW : ∀ xy ∈ Irr, Ww xy ⊆ xy.2 ∧ ε * #xy.2 ≤ #(Ww xy) ∧ m₀ ≤ #(Ww xy))
  (hdev : ∀ xy ∈ Irr,
   ε * p ≤ |(G.edgeDensity (Uw xy) (Ww xy) : ℝ) - G.edgeDensity xy.1 xy.2|)
  (m' k : ℕ) (hm' : 0 < m') (hk : m₀ ≤ k) (hkθ : (k : ℝ) ≤ θ * m)
  (hm'k : 2 ^ (2 * #F) * m' ≤ k) (hm0 : 0 < m) :
  ∃ F' : Finset (Finset α), ((F' : Set (Finset α)).PairwiseDisjoint id) ∧
   (∀ u ∈ F', #u = m') ∧ (∀ u ∈ F', ∃ x ∈ F, u ⊆ x) ∧
   (∀ x ∈ F, ((m : ℝ) - k) ≤ #((F'.filter (· ⊆ x)).biUnion id)) ∧
   en G F.offDiag - 4 * q ^ 2 * k * m * (#F : ℝ) ^ 2 +
     (ε / 2) ^ 4 * p ^ 2 * (((m : ℝ) - k) ^ 2 * #Irr) ≤ en G F'.offDiag := by
 classical
 have hP (x : Finset α) : ∃ P : Finset (Finset α), ((P : Set (Finset α)).PairwiseDisjoint id) ∧
   (∀ u ∈ P, u ⊆ x ∧ #u = m') ∧ (∀ u ∈ P, ∀ t ∈ wit Irr Uw Ww x, u ⊆ t ∨ Disjoint u t) ∧
   #(x \ P.biUnion id) ≤ 2 ^ #(wit Irr Uw Ww x) * m' :=
  exists_respecting_pieces x _ m' hm'
 choose P hPd hPs hPr hPl using hP
 have hleft (x : Finset α) (hx : x ∈ F) : #(x \ (P x).biUnion id) ≤ k := by
  refine (hPl x).trans (le_trans ?_ hm'k)
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (card_wit_le F Irr hIrr Uw Ww x))
 have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
 have hFne (x : Finset α) (hx : x ∈ F) : x.Nonempty := by rw [← card_pos, hFm x hx]; exact hm0
 have hPne (x : Finset α) (hx : x ∈ F) (u : Finset α) (hu : u ∈ P x) : u.Nonempty := by
  rw [← card_pos, (hPs x u hu).2]; exact hm'
 have hresp : ∀ xy ∈ Irr, (∀ u ∈ P xy.1, u ⊆ Uw xy ∨ Disjoint u (Uw xy)) ∧
   (∀ v ∈ P xy.2, v ⊆ Ww xy ∨ Disjoint v (Ww xy)) := by
  intro xy hxy
  refine ⟨fun u hu => hPr xy.1 u hu (Uw xy) ?_, fun v hv => hPr xy.2 v hv (Ww xy) ?_⟩
  · exact mem_union_left _ (mem_image.mpr ⟨xy, mem_filter.mpr ⟨hxy, rfl⟩, rfl⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨xy, mem_filter.mpr ⟨hxy, rfl⟩, rfl⟩)
 have hkθx : ∀ x ∈ F, (k : ℝ) ≤ θ * #x := fun x hx => by rw [hFm x hx]; exact hkθ
 have hm₀x : ∀ x ∈ F, m₀ ≤ #x := fun x hx => by rw [hFm x hx]; exact hm₀m
 have hfam := refine_family hb hq hp hε hε1 hθ hθε hθ4 hdevθ F hFd hFne Irr hIrr Uw Ww hU hW hdev
  P (fun x _ => hPd x) hPne (fun x _ u hu => (hPs x u hu).1) hresp k hk hkθx hleft hm₀x
 have hPdis (x y : Finset α) (hx : x ∈ F) (hy : y ∈ F) (hne : x ≠ y) (u : Finset α) (hu : u ∈ P x)
   (v : Finset α) (hv : v ∈ P y) : Disjoint u v :=
  disjoint_of_subset_left (hPs x u hu).1 (disjoint_of_subset_right (hPs y v hv).1 (hFd hx hy hne))
 refine ⟨F.biUnion P, ?_, ?_, ?_, ?_, ?_⟩
 · intro u hu v hv huv
   obtain ⟨x, hx, hux⟩ := mem_biUnion.mp (mem_coe.mp hu)
   obtain ⟨y, hy, hvy⟩ := mem_biUnion.mp (mem_coe.mp hv)
   by_cases hxy : x = y
   · subst hxy; exact hPd x (mem_coe.mpr hux) (mem_coe.mpr hvy) huv
   · exact hPdis x y hx hy hxy u hux v hvy
 · intro u hu
   obtain ⟨x, -, hux⟩ := mem_biUnion.mp hu
   exact (hPs x u hux).2
 · intro u hu
   obtain ⟨x, hx, hux⟩ := mem_biUnion.mp hu
   exact ⟨x, hx, (hPs x u hux).1⟩
 · intro x hx
   have hsub : (P x).biUnion id ⊆ ((F.biUnion P).filter (· ⊆ x)).biUnion id := by
    intro z hz
    obtain ⟨u, hu, hzu⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨mem_biUnion.mpr ⟨x, hx, hu⟩, (hPs x u hu).1⟩, hzu⟩
   have h1 : (#x : ℝ) ≤ #((P x).biUnion id) + #(x \ (P x).biUnion id) := by
    have : x ⊆ (P x).biUnion id ∪ (x \ (P x).biUnion id) := fun z hz => by
     by_cases h : z ∈ (P x).biUnion id
     · exact mem_union_left _ h
     · exact mem_union_right _ (mem_sdiff.mpr ⟨hz, h⟩)
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
   have h2 : (#(x \ (P x).biUnion id) : ℝ) ≤ k := by exact_mod_cast hleft x hx
   have h3 : (#((P x).biUnion id) : ℝ) ≤ #(((F.biUnion P).filter (· ⊆ x)).biUnion id) := by
    exact_mod_cast card_le_card hsub
   rw [hFm x hx] at h1
   linarith
 ·
  have hloss : ∑ xy ∈ F.offDiag, 2 * q * (q * k * #xy.2 + q * k * #xy.1) ≤
    4 * q ^ 2 * k * m * (#F : ℝ) ^ 2 := by
   calc ∑ xy ∈ F.offDiag, 2 * q * (q * k * #xy.2 + q * k * #xy.1)
       = ∑ xy ∈ F.offDiag, 4 * q ^ 2 * k * m := by
         refine sum_congr rfl fun xy h => ?_
         obtain ⟨hx, hy, -⟩ := mem_offDiag.mp h
         rw [hFm _ hx, hFm _ hy]; ring
     _ = #F.offDiag * (4 * q ^ 2 * k * m) := by rw [sum_const, nsmul_eq_mul]
     _ ≤ (#F : ℝ) ^ 2 * (4 * q ^ 2 * k * m) := by
         gcongr
         have : #F.offDiag ≤ #F * #F := by rw [offDiag_card]; exact Nat.sub_le _ _
         rw [sq]; exact_mod_cast this
     _ = 4 * q ^ 2 * k * m * (#F : ℝ) ^ 2 := by ring
  have hgain : ((m : ℝ) - k) ^ 2 * #Irr ≤
    ∑ xy ∈ Irr, (#((P xy.1).biUnion id) : ℝ) * #((P xy.2).biUnion id) := by
   have hstar (x : Finset α) (hx : x ∈ F) : (m : ℝ) - k ≤ #((P x).biUnion id) := by
    have h1 : (#x : ℝ) ≤ #((P x).biUnion id) + #(x \ (P x).biUnion id) := by
     have : x ⊆ (P x).biUnion id ∪ (x \ (P x).biUnion id) := fun z hz => by
      by_cases h : z ∈ (P x).biUnion id
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hz, h⟩)
     exact_mod_cast (card_le_card this).trans (card_union_le _ _)
    have h2 : (#(x \ (P x).biUnion id) : ℝ) ≤ k := by exact_mod_cast hleft x hx
    rw [hFm x hx] at h1
    linarith
   have hmk : (0 : ℝ) ≤ m - k := by
    have : (k : ℝ) ≤ m := le_trans hkθ (by nlinarith)
    linarith
   calc ((m : ℝ) - k) ^ 2 * #Irr = ∑ _xy ∈ Irr, ((m : ℝ) - k) * ((m : ℝ) - k) := by
         rw [sum_const, nsmul_eq_mul]; ring
     _ ≤ _ := sum_le_sum fun xy h => by
         obtain ⟨hx, hy, -⟩ := mem_offDiag.mp (hIrr h)
         exact mul_le_mul (hstar _ hx) (hstar _ hy) hmk (by positivity)
  have hen : ∑ xy ∈ F.offDiag, ((#xy.1 : ℝ) * #xy.2 * (G.edgeDensity xy.1 xy.2 : ℝ) ^ 2 -
    2 * q * (q * k * #xy.2 + q * k * #xy.1)) =
    en G F.offDiag - ∑ xy ∈ F.offDiag, 2 * q * (q * k * #xy.2 + q * k * #xy.1) := by
   rw [sum_sub_distrib]; rfl
  have hfam' : en G F.offDiag - ∑ xy ∈ F.offDiag, 2 * q * (q * k * #xy.2 + q * k * #xy.1) +
    (ε / 2) ^ 4 * p ^ 2 * ∑ xy ∈ Irr, (#((P xy.1).biUnion id) : ℝ) * #((P xy.2).biUnion id) ≤
    en G (F.biUnion P).offDiag := by rw [← hen]; exact hfam
  have hc : (0 : ℝ) ≤ (ε / 2) ^ 4 * p ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hgain hc
  linarith
end DPEnergy
namespace DPEnergy
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
def Reg (G : SimpleGraph α) [DecidableRel G.Adj] (ε p : ℝ) (x y : Finset α) : Prop :=
 ¬ ∃ U ⊆ x, ∃ W ⊆ y, ε * #x ≤ #U ∧ ε * #y ≤ #W ∧
  ε * p ≤ |(G.edgeDensity U W : ℝ) - G.edgeDensity x y|
noncomputable def irr (G : SimpleGraph α) [DecidableRel G.Adj] (ε p : ℝ) (F : Finset (Finset α)) :
  Finset (Finset α × Finset α) :=
 by classical exact F.offDiag.filter fun xy => ¬ Reg G ε p xy.1 xy.2
noncomputable def kk (θ : ℝ) (m : ℕ) : ℕ := ⌊θ * m⌋₊
noncomputable def mm (θ : ℝ) (t m : ℕ) : ℕ := kk θ m / 2 ^ (2 * t)
def StepOK (m₀ ε θ : ℝ) (t m : ℕ) : Prop :=
 0 < m ∧ m₀ ≤ ε * m ∧ m₀ ≤ kk θ m ∧ 0 < mm θ t m ∧ m₀ ≤ mm θ t m
def Adm (m₀ ε θ : ℝ) : ℕ → ℕ → ℕ → Prop
 | 0, t, m => StepOK m₀ ε θ t m
 | r + 1, t, m => StepOK m₀ ε θ t m ∧ ∀ t', t' * mm θ t m ≤ t * m → Adm m₀ ε θ r t' (mm θ t m)
set_option maxHeartbeats 4000000 in
theorem one_round {q m₀ ε θ p : ℝ} (hb : Bounded G q m₀) (hq : 0 ≤ q) (hp : 0 ≤ p)
  (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ : 0 ≤ θ) (hθε : θ ≤ ε / 2) (hθ4 : θ / ε ≤ 1 / 4)
  (hdevθ : 4 * (θ / ε) * q + 4 * θ * q ≤ ε * p / 2) (n : ℝ) (hn : (Fintype.card α : ℝ) ≤ n)
  (g : ℝ) (hg : g = ε ^ 5 * p ^ 2 * n ^ 2 / 1024 - 4 * θ * q ^ 2 * n ^ 2)
  (F : Finset (Finset α)) (m : ℕ) (hFd : (F : Set (Finset α)).PairwiseDisjoint id)
  (hFm : ∀ x ∈ F, #x = m) (hok : StepOK m₀ ε θ #F m) (hcov : n / 2 ≤ #F * m)
  (hirr : ¬ (#(irr G ε p F) : ℝ) < ε * #F ^ 2) :
  ∃ F' : Finset (Finset α), ((F' : Set (Finset α)).PairwiseDisjoint id) ∧
   (∀ u ∈ F', #u = mm θ #F m) ∧ #F' * mm θ #F m ≤ #F * m ∧
   (#F : ℝ) * m - θ * n ≤ #F' * mm θ #F m ∧ en G F.offDiag + g ≤ en G F'.offDiag := by
 classical
 obtain ⟨hm0, hεm, hk, hm', hm'0⟩ := hok
 set Irr := irr G ε p F
 have hIrr : Irr ⊆ F.offDiag := filter_subset _ _
 have hw : ∀ xy ∈ Irr, ∃ U, U ⊆ xy.1 ∧ ∃ W, W ⊆ xy.2 ∧ ε * #xy.1 ≤ #U ∧ ε * #xy.2 ≤ #W ∧
   ε * p ≤ |(G.edgeDensity U W : ℝ) - G.edgeDensity xy.1 xy.2| := by
  intro xy hxy
  have := (mem_filter.mp hxy).2
  simp only [Reg, not_not] at this
  obtain ⟨U, hU, W, hW, h1, h2, h3⟩ := this
  exact ⟨U, hU, W, hW, h1, h2, h3⟩
 choose! Uw hUw Ww hWw hUs hWs hdv using hw
 have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
 have hm₀m : m₀ ≤ m := le_trans hεm (by nlinarith)
 have hU : ∀ xy ∈ Irr, Uw xy ⊆ xy.1 ∧ ε * #xy.1 ≤ #(Uw xy) ∧ m₀ ≤ #(Uw xy) := fun xy h => by
  refine ⟨hUw xy h, hUs xy h, le_trans ?_ (hUs xy h)⟩
  rw [hFm _ (mem_offDiag.mp (hIrr h)).1]; exact hεm
 have hW : ∀ xy ∈ Irr, Ww xy ⊆ xy.2 ∧ ε * #xy.2 ≤ #(Ww xy) ∧ m₀ ≤ #(Ww xy) := fun xy h => by
  refine ⟨hWw xy h, hWs xy h, le_trans ?_ (hWs xy h)⟩
  rw [hFm _ (mem_offDiag.mp (hIrr h)).2.1]; exact hεm
 have hkθ : (kk θ m : ℝ) ≤ θ * m := Nat.floor_le (by positivity)
 have hm'k : 2 ^ (2 * #F) * mm θ #F m ≤ kk θ m := by
  rw [mul_comm]; exact Nat.div_mul_le_self _ _
 obtain ⟨F', hF'd, hF'm, hF'sub, hF'cov, hE⟩ := srl_step hb hq hp hε hε1 hθ hθε hθ4 hdevθ F hFd m
  hFm hm₀m Irr hIrr Uw Ww hU hW hdv (mm θ #F m) (kk θ m) hm' hk hkθ hm'k hm0
 have hCF : (#F : ℝ) * m ≤ n := by
  have := card_union_pieces F hFd m hFm
  have h2 : #(F.biUnion id) ≤ Fintype.card α := card_le_univ _
  have : ((#F * m : ℕ) : ℝ) ≤ n := le_trans (by exact_mod_cast this ▸ h2) hn
  exact_mod_cast this
 have hsub : F'.biUnion id ⊆ F.biUnion id := by
  intro z hz
  obtain ⟨u, hu, hzu⟩ := mem_biUnion.mp hz
  obtain ⟨x, hx, hux⟩ := hF'sub u hu
  exact mem_biUnion.mpr ⟨x, hx, hux hzu⟩
 have hup : #F' * mm θ #F m ≤ #F * m := by
  rw [← card_union_pieces F' hF'd _ hF'm, ← card_union_pieces F hFd m hFm]
  exact card_le_card hsub
 refine ⟨F', hF'd, hF'm, hup, ?_, ?_⟩
 ·
  set S : Finset α → Finset α := fun x => (F'.filter (· ⊆ x)).biUnion id
  have hSd : (F : Set (Finset α)).PairwiseDisjoint S := by
   intro x hx y hy hne
   refine disjoint_left.mpr fun z hzx hzy => ?_
   obtain ⟨u, hu, hzu⟩ := mem_biUnion.mp hzx
   obtain ⟨v, hv, hzv⟩ := mem_biUnion.mp hzy
   exact Finset.disjoint_left.mp (hFd hx hy hne) ((mem_filter.mp hu).2 hzu) ((mem_filter.mp hv).2 hzv)
  have hSsub : F.biUnion S ⊆ F'.biUnion id := by
   intro z hz
   obtain ⟨x, -, hzx⟩ := mem_biUnion.mp hz
   obtain ⟨u, hu, hzu⟩ := mem_biUnion.mp hzx
   exact mem_biUnion.mpr ⟨u, (mem_filter.mp hu).1, hzu⟩
  have h1 : ∑ x ∈ F, (#(S x) : ℝ) ≤ #F' * mm θ #F m := by
   have := card_le_card hSsub
   rw [card_biUnion hSd, card_union_pieces F' hF'd _ hF'm] at this
   exact_mod_cast this
  have h2 : (#F : ℝ) * ((m : ℝ) - kk θ m) ≤ ∑ x ∈ F, (#(S x) : ℝ) := by
   calc (#F : ℝ) * ((m : ℝ) - kk θ m) = ∑ _x ∈ F, ((m : ℝ) - kk θ m) := by
         rw [sum_const, nsmul_eq_mul]
     _ ≤ _ := sum_le_sum fun x hx => hF'cov x hx
  have h3 : (#F : ℝ) * kk θ m ≤ θ * n := by
   calc (#F : ℝ) * kk θ m ≤ #F * (θ * m) := mul_le_mul_of_nonneg_left hkθ (Nat.cast_nonneg _)
     _ = θ * (#F * m) := by ring
     _ ≤ θ * n := mul_le_mul_of_nonneg_left hCF hθ
  nlinarith
 ·
  have hIrrc : ε * (#F : ℝ) ^ 2 ≤ #Irr := not_lt.mp hirr
  have hmk : (m : ℝ) / 2 ≤ m - kk θ m := by
   have : θ * m ≤ m / 2 := by nlinarith
   linarith
  have hmk0 : (0 : ℝ) ≤ m / 2 := by positivity
  have hgain : ε ^ 5 * p ^ 2 * n ^ 2 / 1024 ≤
    (ε / 2) ^ 4 * p ^ 2 * (((m : ℝ) - kk θ m) ^ 2 * #Irr) := by
   have hsq : ((m : ℝ) / 2) ^ 2 ≤ ((m : ℝ) - kk θ m) ^ 2 := pow_le_pow_left₀ hmk0 hmk 2
   have hn2 : (n / 2) ^ 2 ≤ ((#F : ℝ) * m) ^ 2 := pow_le_pow_left₀ (by
    have : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
    linarith) hcov 2
   have e : (ε / 2) ^ 4 * p ^ 2 * (((m : ℝ) / 2) ^ 2 * (ε * ((n / 2) ^ 2 / m ^ 2))) =
     ε ^ 5 * p ^ 2 * n ^ 2 / 256 := by field_simp; ring
   calc ε ^ 5 * p ^ 2 * n ^ 2 / 1024 ≤ ε ^ 5 * p ^ 2 * n ^ 2 / 256 := by
         have : 0 ≤ ε ^ 5 * p ^ 2 * n ^ 2 := by positivity
         linarith
     _ = (ε / 2) ^ 4 * p ^ 2 * (((m : ℝ) / 2) ^ 2 * (ε * ((n / 2) ^ 2 / m ^ 2))) := e.symm
     _ ≤ (ε / 2) ^ 4 * p ^ 2 * (((m : ℝ) / 2) ^ 2 * (ε * (#F : ℝ) ^ 2)) := by
         gcongr
         rw [div_le_iff₀ (by positivity)]
         nlinarith
     _ ≤ (ε / 2) ^ 4 * p ^ 2 * (((m : ℝ) - kk θ m) ^ 2 * #Irr) := by
         gcongr
  have hloss : 4 * q ^ 2 * kk θ m * m * (#F : ℝ) ^ 2 ≤ 4 * θ * q ^ 2 * n ^ 2 := by
   have h1 : (kk θ m : ℝ) * m * (#F : ℝ) ^ 2 ≤ θ * ((#F : ℝ) * m) ^ 2 := by
    calc (kk θ m : ℝ) * m * (#F : ℝ) ^ 2 ≤ (θ * m) * m * (#F : ℝ) ^ 2 := by gcongr
      _ = θ * ((#F : ℝ) * m) ^ 2 := by ring
   have h2 : ((#F : ℝ) * m) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by positivity) hCF 2
   calc 4 * q ^ 2 * kk θ m * m * (#F : ℝ) ^ 2 = 4 * q ^ 2 * ((kk θ m : ℝ) * m * (#F : ℝ) ^ 2) := by ring
     _ ≤ 4 * q ^ 2 * (θ * ((#F : ℝ) * m) ^ 2) := by gcongr
     _ ≤ 4 * q ^ 2 * (θ * n ^ 2) := by gcongr
     _ = 4 * θ * q ^ 2 * n ^ 2 := by ring
  rw [hg]
  linarith
set_option maxHeartbeats 4000000 in
lemma mm_le (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (t m : ℕ) : mm θ t m ≤ m := by
 unfold mm kk
 refine (Nat.div_le_self _ _).trans (Nat.floor_le_of_le ?_)
 have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
 nlinarith
end DPEnergy
namespace DPEnergy
open Finset
lemma mm_ge (θ : ℝ) (hθ : 0 ≤ θ) (t m : ℕ) :
  θ * m / 2 ^ (2 * t) - 2 ≤ (mm θ t m : ℝ) := by
 have hpos : 0 < 2 ^ (2 * t) := by positivity
 have h1 := nat_div_ge (kk θ m) (2 ^ (2 * t)) hpos
 have h2 : θ * m - 1 < (kk θ m : ℝ) := Nat.sub_one_lt_floor _
 have hP : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * t) := one_le_pow₀ (by norm_num)
 have hP0 : (0 : ℝ) < (2 : ℝ) ^ (2 * t) := by positivity
 have h3 : (θ * m - 1) / (2 : ℝ) ^ (2 * t) ≤ (kk θ m : ℝ) / (2 : ℝ) ^ (2 * t) :=
  div_le_div_of_nonneg_right h2.le hP0.le
 have h4 : (θ * m - 1) / (2 : ℝ) ^ (2 * t) ≥ θ * m / (2 : ℝ) ^ (2 * t) - 1 := by
  rw [sub_div]
  have : 1 / (2 : ℝ) ^ (2 * t) ≤ 1 := by rw [div_le_one hP0]; exact hP
  linarith
 simp only [mm] at h1 ⊢
 push_cast at h1 ⊢
 linarith
theorem adm_of_large {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) :
  ∀ r T : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ m₀ : ℝ, 0 ≤ m₀ → ∀ t ≤ T, ∀ m : ℕ, C * (m₀ + 1) ≤ m →
   Adm m₀ ε θ r t m := by
 have base : ∀ T : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ m₀ : ℝ, 0 ≤ m₀ → ∀ t ≤ T, ∀ m : ℕ, C * (m₀ + 1) ≤ m →
   StepOK m₀ ε θ t m ∧ θ * m / 2 ^ (2 * T + 1) ≤ (mm θ t m : ℝ) := by
  intro T
  have hC1 : (1 : ℝ) ≤ (8 * 2 ^ (2 * T) + 4) / θ + 1 / ε + 1 := by
   have : 0 ≤ (8 * 2 ^ (2 * T) + 4) / θ + 1 / ε := by positivity
   linarith
  refine ⟨(8 * 2 ^ (2 * T) + 4) / θ + 1 / ε + 1, hC1, fun m₀ hm₀ t ht m hm => ?_⟩
  have hP0 : (0 : ℝ) < 2 ^ (2 * T) := by positivity
  have hPt : (2 : ℝ) ^ (2 * t) ≤ 2 ^ (2 * T) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hm1 : (1 : ℝ) ≤ m := by
   have : (1 : ℝ) ≤ ((8 * 2 ^ (2 * T) + 4) / θ + 1 / ε + 1) * (m₀ + 1) :=
    one_le_mul_of_one_le_of_one_le hC1 (by linarith)
   linarith
  have hθm : (8 * 2 ^ (2 * T) + 4) * (m₀ + 1) ≤ θ * m := by
   have h1 : (8 * 2 ^ (2 * T) + 4) / θ * (m₀ + 1) ≤ m := by
    have : 0 ≤ (1 / ε + 1) * (m₀ + 1) := by positivity
    nlinarith
   rw [div_mul_eq_mul_div, div_le_iff₀ hθ] at h1
   linarith
  have hεm : m₀ ≤ ε * m := by
   have h1 : 1 / ε * (m₀ + 1) ≤ m := by
    have : 0 ≤ ((8 * 2 ^ (2 * T) + 4) / θ + 1) * (m₀ + 1) := by positivity
    nlinarith
   rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hε] at h1
   linarith
  have hmmT : θ * m / 2 ^ (2 * T + 1) ≤ (mm θ t m : ℝ) := by
   have h1 := mm_ge θ hθ.le t m
   have h2 : θ * m / 2 ^ (2 * T) ≤ θ * m / 2 ^ (2 * t) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hPt
   have h3 : θ * m / 2 ^ (2 * T + 1) + 2 ≤ θ * m / 2 ^ (2 * T) := by
    rw [pow_succ]
    have : 4 * 2 ^ (2 * T) ≤ θ * m := by nlinarith
    rw [div_add' _ _ _ (by positivity), div_le_div_iff₀ (by positivity) hP0]
    nlinarith
   linarith
  have hmm0 : (m₀ + 1 : ℝ) ≤ (mm θ t m : ℝ) := by
   have : (m₀ + 1) * 2 ^ (2 * T + 1) ≤ θ * m := by
    rw [pow_succ]; nlinarith
   have h' : (m₀ + 1) ≤ θ * m / 2 ^ (2 * T + 1) := by
    rw [le_div_iff₀ (by positivity)]; exact this
   linarith
  refine ⟨⟨?_, hεm, ?_, ?_, ?_⟩, hmmT⟩
  · exact_mod_cast (show (0 : ℝ) < m by linarith)
  · have h2 : θ * m - 1 < (kk θ m : ℝ) := Nat.sub_one_lt_floor _
    nlinarith
  · have : (0 : ℝ) < (mm θ t m : ℝ) := by linarith
    exact_mod_cast this
  · linarith
 intro r
 induction r with
 | zero =>
  intro T
  obtain ⟨C, hC, h⟩ := base T
  exact ⟨C, hC, fun m₀ hm₀ t ht m hm => (h m₀ hm₀ t ht m hm).1⟩
 | succ r ih =>
  intro T
  obtain ⟨C₀, hC₀, h₀⟩ := base T
  set T' : ℕ := ⌈(T : ℝ) * 2 ^ (2 * T + 1) / θ⌉₊
  obtain ⟨C', hC', h'⟩ := ih T'
  refine ⟨C₀ + C' * 2 ^ (2 * T + 1) / θ, by
   have : 0 ≤ C' * 2 ^ (2 * T + 1) / θ := by positivity
   linarith, fun m₀ hm₀ t ht m hm => ?_⟩
  have hm₀1 : (0 : ℝ) < m₀ + 1 := by linarith
  have hmC₀ : C₀ * (m₀ + 1) ≤ m := by
   have : 0 ≤ C' * 2 ^ (2 * T + 1) / θ * (m₀ + 1) := by positivity
   nlinarith
  obtain ⟨hok, hmm⟩ := h₀ m₀ hm₀ t ht m hmC₀
  refine ⟨hok, fun t' ht' => h' m₀ hm₀ t' ?_ _ ?_⟩
  ·
   have hmmpos : (0 : ℝ) < (mm θ t m : ℝ) := by exact_mod_cast hok.2.2.2.1
   have hmR : (0 : ℝ) < m := by exact_mod_cast hok.1
   have h1 : (t' : ℝ) * (mm θ t m : ℝ) ≤ t * m := by exact_mod_cast ht'
   have h2 : (t' : ℝ) * (θ * m / 2 ^ (2 * T + 1)) ≤ T * m := by
    have htT : (t : ℝ) ≤ T := by exact_mod_cast ht
    calc (t' : ℝ) * (θ * m / 2 ^ (2 * T + 1)) ≤ t' * (mm θ t m : ℝ) :=
          mul_le_mul_of_nonneg_left hmm (Nat.cast_nonneg _)
      _ ≤ t * m := h1
      _ ≤ T * m := mul_le_mul_of_nonneg_right htT hmR.le
   have h3 : (t' : ℝ) ≤ T * 2 ^ (2 * T + 1) / θ := by
    rw [le_div_iff₀ hθ]
    have : (t' : ℝ) * (θ * m / 2 ^ (2 * T + 1)) * 2 ^ (2 * T + 1) ≤ T * m * 2 ^ (2 * T + 1) :=
     mul_le_mul_of_nonneg_right h2 (by positivity)
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity)] at this
    nlinarith
   exact Nat.cast_le.mp (le_trans h3 (Nat.le_ceil _))
  ·
   have : C' * (m₀ + 1) ≤ θ * m / 2 ^ (2 * T + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : C' * 2 ^ (2 * T + 1) / θ * (m₀ + 1) ≤ m := by
     have : 0 ≤ C₀ * (m₀ + 1) := by positivity
     nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hθ] at h1
    nlinarith
   linarith
end DPEnergy
namespace DPChernoff
open Finset
variable {β : Type*} [DecidableEq β]
def wt (E : Finset β) (p : ℝ) (S : Finset β) : ℝ := p ^ #S * (1 - p) ^ #(E \ S)
lemma wt_nonneg {E : Finset β} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset β) : 0 ≤ wt E p S := by
 unfold wt; have : 0 ≤ 1 - p := by linarith
 positivity
theorem mgf (E Q : Finset β) (hQ : Q ⊆ E) (p l : ℝ) :
  ∑ S ∈ E.powerset, wt E p S * l ^ #(S ∩ Q) = (1 - p + p * l) ^ #Q := by
 classical
 have hterm (S : Finset β) (hS : S ∈ E.powerset) : wt E p S * l ^ #(S ∩ Q) =
   (∏ e ∈ S, (p * (if e ∈ Q then l else 1))) * ∏ e ∈ E \ S, (1 - p) := by
  rw [prod_mul_distrib, prod_const, prod_const, prod_ite, prod_const, prod_const_one, mul_one,
   filter_mem_eq_inter]
  unfold wt; ring
 rw [sum_congr rfl hterm, ← prod_add]
 have hfac (e : β) (he : e ∈ E) : p * (if e ∈ Q then l else 1) + (1 - p) =
   if e ∈ Q then 1 - p + p * l else 1 := by
  split_ifs <;> ring
 rw [prod_congr rfl hfac, prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter,
  inter_eq_right.mpr hQ]
theorem total_wt (E : Finset β) (p : ℝ) : ∑ S ∈ E.powerset, wt E p S = 1 := by
 have := mgf E ∅ (empty_subset _) p 1
 simpa using this
theorem markov_upper (E Q : Finset β) (hQ : Q ⊆ E) {p l : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
  (hl : 1 ≤ l) (k : ℕ) :
  ∑ S ∈ E.powerset.filter (fun S => k ≤ #(S ∩ Q)), wt E p S ≤ (1 - p + p * l) ^ #Q / l ^ k := by
 have hlk : 0 < l ^ k := pow_pos (by linarith) k
 rw [le_div_iff₀ hlk, sum_mul]
 calc ∑ S ∈ E.powerset.filter (fun S => k ≤ #(S ∩ Q)), wt E p S * l ^ k
     ≤ ∑ S ∈ E.powerset.filter (fun S => k ≤ #(S ∩ Q)), wt E p S * l ^ #(S ∩ Q) :=
       sum_le_sum fun S hS => mul_le_mul_of_nonneg_left
         (pow_le_pow_right₀ hl (mem_filter.mp hS).2) (wt_nonneg hp0 hp1 S)
   _ ≤ ∑ S ∈ E.powerset, wt E p S * l ^ #(S ∩ Q) :=
       sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
         mul_nonneg (wt_nonneg hp0 hp1 S) (pow_nonneg (by linarith) _)
   _ = (1 - p + p * l) ^ #Q := mgf E Q hQ p l
end DPChernoff
namespace DPChernoff
open Finset DPUpper
variable {N : ℕ}
lemma card_inter_Qpairs (S : Finset (Sym2 (Fin N))) (hS : S ⊆ Epairs N) {U W : Finset (Fin N)}
  (hUW : Disjoint U W) :
  #((U ×ˢ W).filter fun p => (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin N)))).Adj p.1 p.2) =
   #(S ∩ Qpairs U W) := by
 classical
 refine card_bij (fun p _ => s(p.1, p.2)) (fun p hp => ?_) (fun p hp p' hp' h => ?_) (fun e he => ?_)
 · obtain ⟨hpUW, hadj⟩ := mem_filter.mp hp
   rw [SimpleGraph.fromEdgeSet_adj] at hadj
   exact mem_inter.mpr ⟨hadj.1, mem_image.mpr ⟨p, hpUW, rfl⟩⟩
 · obtain ⟨hpUW, -⟩ := mem_filter.mp hp
   obtain ⟨hp'UW, -⟩ := mem_filter.mp hp'
   obtain ⟨h1, h2⟩ := mem_product.mp hpUW
   obtain ⟨h1', h2'⟩ := mem_product.mp hp'UW
   rcases Sym2.eq_iff.mp h with ⟨e1, e2⟩ | ⟨e1, e2⟩
   · exact Prod.ext e1 e2
   · exact absurd (e1 ▸ h1) (Finset.disjoint_left.mp hUW · h2')
 · obtain ⟨heS, heQ⟩ := mem_inter.mp he
   obtain ⟨⟨u, w⟩, huw, rfl⟩ := mem_image.mp heQ
   obtain ⟨hu, hw⟩ := mem_product.mp huw
   refine ⟨(u, w), mem_filter.mpr ⟨huw, ?_⟩, rfl⟩
   rw [SimpleGraph.fromEdgeSet_adj]
   exact ⟨heS, fun h => Finset.disjoint_left.mp hUW hu (h ▸ hw)⟩
end DPChernoff
namespace GKRS
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
section
variable (E : α → β → Prop) [DecidableRel E]
def eC (A : Finset α) (B : Finset β) : ℕ := #((A ×ˢ B).filter fun xy => E xy.1 xy.2)
lemma eC_eq_sum (A : Finset α) (B : Finset β) : eC E A B = ∑ v ∈ A, #(B.filter (E v)) := by
 unfold eC
 rw [card_filter, sum_product]
 refine sum_congr rfl fun v _ => ?_
 rw [card_filter]
end
end GKRS
namespace DPInherit
open Finset DPChernoff
theorem wt_superset {β : Type*} [DecidableEq β] (E F : Finset β) (hF : F ⊆ E) (p : ℝ) :
  ∑ S ∈ E.powerset.filter (fun S => F ⊆ S), wt E p S = p ^ #F := by
 have himg : E.powerset.filter (fun S => F ⊆ S) = (E \ F).powerset.image fun T => T ∪ F := by
  ext S
  simp only [mem_filter, mem_powerset, mem_image]
  constructor
  · rintro ⟨hSE, hFS⟩
    exact ⟨S \ F, sdiff_subset_sdiff hSE le_rfl, sdiff_union_of_subset hFS⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨union_subset (hT.trans sdiff_subset) hF, subset_union_right⟩
 rw [himg, sum_image]
 · have : ∀ T ∈ (E \ F).powerset, wt E p (T ∪ F) = p ^ #F * wt (E \ F) p T := by
    intro T hT
    have hTF : Disjoint T F := disjoint_of_subset_left (mem_powerset.mp hT) sdiff_disjoint
    unfold wt
    rw [card_union_of_disjoint hTF, pow_add]
    have : E \ (T ∪ F) = (E \ F) \ T := by
     ext a; simp only [mem_sdiff, mem_union]; tauto
    rw [this]; ring
   rw [sum_congr rfl this, ← mul_sum, total_wt, mul_one]
 · intro T hT T' hT' h
   have hTF : Disjoint T F := disjoint_of_subset_left (mem_powerset.mp hT) sdiff_disjoint
   have hTF' : Disjoint T' F := disjoint_of_subset_left (mem_powerset.mp hT') sdiff_disjoint
   have := congrArg (· \ F) h
   simp only at this
   rwa [union_sdiff_cancel_right hTF, union_sdiff_cancel_right hTF'] at this
end DPInherit
namespace DPKLR
open Finset
def DisjFam {β : Type*} [DecidableEq β] (V : Finset β) : Finset (Finset (Finset β)) :=
 V.powerset.powerset.filter fun F => ∅ ∉ F ∧ ∀ W ∈ F, ∀ W' ∈ F, W ≠ W' → Disjoint W W'
end DPKLR
namespace DPKLR
open Finset DPChernoff
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
def nbS (V1 : Finset α) (S : Finset (α × β)) (W : Finset β) : Finset α :=
 V1.filter fun v => ∃ w ∈ W, (v, w) ∈ S
open Classical in
noncomputable def badE (V1 : Finset α) (V2 : Finset β) (Marked : Finset α → Prop) (q δ c : ℝ) :
  Finset (Finset (α × β)) :=
 (V1 ×ˢ V2).powerset.filter fun S => ∃ F ∈ DisjFam V2, δ * #V2 < ∑ W ∈ F, (#W : ℝ) ∧
  ∀ W ∈ F, max (#W * q * #V1 / 2) c ≤ #(nbS V1 S W) ∧ Marked (nbS V1 S W)
end DPKLR
namespace DPKLR
open Finset DPChernoff
theorem wt_marginal {β : Type*} [DecidableEq β] (U U' : Finset β) (hU' : U' ⊆ U) (p : ℝ)
  (T : Finset (Finset β)) (hT : T ⊆ U'.powerset) :
  ∑ S ∈ U.powerset.filter (fun S => S ∩ U' ∈ T), wt U p S = ∑ S' ∈ T, wt U' p S' := by
 classical
 set R := U \ U'
 have himg : U.powerset.filter (fun S => S ∩ U' ∈ T) = (T ×ˢ R.powerset).image fun x => x.1 ∪ x.2 := by
  ext S
  simp only [mem_filter, mem_powerset, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨hSU, hST⟩
    refine ⟨S ∩ U', S \ U', ⟨hST, ?_⟩, ?_⟩
    · intro x hx; exact mem_sdiff.mpr ⟨hSU (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    · ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  · rintro ⟨a, b, ⟨haT, hbR⟩, rfl⟩
    have haU' : a ⊆ U' := mem_powerset.mp (hT haT)
    refine ⟨union_subset (haU'.trans hU') (hbR.trans sdiff_subset), ?_⟩
    have : (a ∪ b) ∩ U' = a := by
     ext x; simp only [mem_union, mem_inter]
     constructor
     · rintro ⟨hx | hx, hxU⟩
       · exact hx
       · exact absurd hxU (mem_sdiff.mp (hbR hx)).2
     · intro hx; exact ⟨Or.inl hx, haU' hx⟩
    rw [this]; exact haT
 rw [himg, sum_image]
 · rw [sum_product]
   refine sum_congr rfl fun a haT => ?_
   have haU' : a ⊆ U' := mem_powerset.mp (hT haT)
   have : ∀ b ∈ R.powerset, wt U p (a ∪ b) = wt U' p a * wt R p b := by
    intro b hbR
    have hbR' := mem_powerset.mp hbR
    have hab : Disjoint a b := by
     rw [Finset.disjoint_left]; intro x hxa hxb
     exact (mem_sdiff.mp (hbR' hxb)).2 (haU' hxa)
    unfold wt
    rw [card_union_of_disjoint hab]
    have hsplit : U \ (a ∪ b) = (U' \ a) ∪ (R \ b) := by
     ext x; simp only [mem_sdiff, mem_union, R]
     constructor
     · rintro ⟨hxU, hxab⟩
       by_cases hx : x ∈ U'
       · exact Or.inl ⟨hx, fun h => hxab (Or.inl h)⟩
       · exact Or.inr ⟨⟨hxU, hx⟩, fun h => hxab (Or.inr h)⟩
     · rintro (⟨hxU', hxa⟩ | ⟨⟨hxU, hxU'⟩, hxb⟩)
       · refine ⟨hU' hxU', ?_⟩
         rintro (h | h)
         · exact hxa h
         · exact (mem_sdiff.mp (hbR' h)).2 hxU'
       · refine ⟨hxU, ?_⟩
         rintro (h | h)
         · exact hxU' (haU' h)
         · exact hxb h
    have hd : Disjoint (U' \ a) (R \ b) := by
     rw [Finset.disjoint_left]; intro x hx hx'
     exact (mem_sdiff.mp (mem_sdiff.mp hx').1).2 (mem_sdiff.mp hx).1
    rw [hsplit, card_union_of_disjoint hd, pow_add, pow_add]; ring
   rw [sum_congr rfl this, ← mul_sum, total_wt, mul_one]
 · rintro ⟨a, b⟩ hx ⟨a', b'⟩ hx' h
   simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset] at hx hx'
   have hdisj : ∀ (a b : Finset β), a ⊆ U' → b ⊆ R → (a ∪ b) ∩ U' = a ∧ (a ∪ b) \ U' = b := by
    intro a b ha hb
    constructor
    · ext x; simp only [mem_union, mem_inter]
      constructor
      · rintro ⟨hx | hx, hxU⟩
        · exact hx
        · exact absurd hxU (mem_sdiff.mp (hb hx)).2
      · intro hx; exact ⟨Or.inl hx, ha hx⟩
    · ext x; simp only [mem_union, mem_sdiff]
      constructor
      · rintro ⟨hx | hx, hxU⟩
        · exact absurd (ha hx) hxU
        · exact hx
      · intro hx; exact ⟨Or.inr hx, (mem_sdiff.mp (hb hx)).2⟩
   have h1 := hdisj a b (mem_powerset.mp (hT hx.1)) hx.2
   have h2 := hdisj a' b' (mem_powerset.mp (hT hx'.1)) hx'.2
   simp only at h
   rw [h] at h1
   exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
end DPKLR
namespace DPKLR
open Finset DPChernoff
variable {β : Type*} [DecidableEq β]
theorem wt_split (U U' : Finset β) (hU' : U' ⊆ U) (p : ℝ) (g h : Finset β → ℝ) :
  ∑ S ∈ U.powerset, wt U p S * (g (S ∩ U') * h (S \ U')) =
   (∑ T ∈ U'.powerset, wt U' p T * g T) * ∑ R ∈ (U \ U').powerset, wt (U \ U') p R * h R := by
 set Rr := U \ U'
 have himg : U.powerset = (U'.powerset ×ˢ Rr.powerset).image fun x => x.1 ∪ x.2 := by
  ext S
  simp only [mem_powerset, mem_image, mem_product, Prod.exists]
  constructor
  · intro hSU
    refine ⟨S ∩ U', S \ U', ⟨inter_subset_right, ?_⟩, ?_⟩
    · intro x hx; exact mem_sdiff.mpr ⟨hSU (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    · ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact union_subset (ha.trans hU') (hb.trans sdiff_subset)
 have hparts : ∀ a ⊆ U', ∀ b ⊆ Rr, (a ∪ b) ∩ U' = a ∧ (a ∪ b) \ U' = b := by
  intro a ha b hb
  constructor
  · ext x; simp only [mem_union, mem_inter]
    constructor
    · rintro ⟨hx | hx, hxU⟩
      · exact hx
      · exact absurd hxU (mem_sdiff.mp (hb hx)).2
    · intro hx; exact ⟨Or.inl hx, ha hx⟩
  · ext x; simp only [mem_union, mem_sdiff]
    constructor
    · rintro ⟨hx | hx, hxU⟩
      · exact absurd (ha hx) hxU
      · exact hx
    · intro hx; exact ⟨Or.inr hx, (mem_sdiff.mp (hb hx)).2⟩
 rw [himg, sum_image]
 · rw [sum_product, sum_mul_sum]
   refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
   have ha' := mem_powerset.mp ha
   have hb' := mem_powerset.mp hb
   obtain ⟨h1, h2⟩ := hparts a ha' b hb'
   simp only [h1, h2]
   have hab : Disjoint a b := by
    rw [Finset.disjoint_left]; intro x hxa hxb
    exact (mem_sdiff.mp (hb' hxb)).2 (ha' hxa)
   have hsplit : U \ (a ∪ b) = (U' \ a) ∪ (Rr \ b) := by
    ext x; simp only [mem_sdiff, mem_union, Rr]
    constructor
    · rintro ⟨hxU, hxab⟩
      by_cases hx : x ∈ U'
      · exact Or.inl ⟨hx, fun h => hxab (Or.inl h)⟩
      · exact Or.inr ⟨⟨hxU, hx⟩, fun h => hxab (Or.inr h)⟩
    · rintro (⟨hxU', hxa⟩ | ⟨⟨hxU, hxU'⟩, hxb⟩)
      · refine ⟨hU' hxU', ?_⟩
        rintro (h | h)
        · exact hxa h
        · exact (mem_sdiff.mp (hb' h)).2 hxU'
      · refine ⟨hxU, ?_⟩
        rintro (h | h)
        · exact hxU' (ha' h)
        · exact hxb h
   have hd : Disjoint (U' \ a) (Rr \ b) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    exact (mem_sdiff.mp (mem_sdiff.mp hx').1).2 (mem_sdiff.mp hx).1
   unfold wt
   rw [card_union_of_disjoint hab, hsplit, card_union_of_disjoint hd, pow_add, pow_add]
   ring
 · rintro ⟨a, b⟩ hx ⟨a', b'⟩ hx' heq
   simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset] at hx hx'
   have h1 := hparts a hx.1 b hx.2
   have h2 := hparts a' hx'.1 b' hx'.2
   simp only at heq
   rw [heq] at h1
   exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
theorem wt_prod_blocks (p : ℝ) {ι : Type*} [DecidableEq ι] (B : ι → Finset β) (f : ι → Finset β → ℝ) :
  ∀ (I : Finset ι) (U : Finset β), (∀ i ∈ I, B i ⊆ U) →
   (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) →
   ∑ S ∈ U.powerset, wt U p S * ∏ i ∈ I, f i (S ∩ B i) =
    ∏ i ∈ I, ∑ T ∈ (B i).powerset, wt (B i) p T * f i T := by
 intro I
 induction I using Finset.induction_on with
 | empty => intro U _ _; simp [total_wt]
 | insert i0 I hi0 ih =>
  intro U hsub hdisj
  have hB0 : B i0 ⊆ U := hsub i0 (mem_insert_self _ _)
  have hsubI : ∀ i ∈ I, B i ⊆ U \ B i0 := by
   intro i hi x hx
   exact mem_sdiff.mpr ⟨hsub i (mem_insert_of_mem hi) hx, fun h =>
    Finset.disjoint_left.mp (hdisj i (mem_insert_of_mem hi) i0 (mem_insert_self _ _)
     (fun e => hi0 (e ▸ hi))) hx h⟩
  have hrest : ∀ S, ∀ i ∈ I, S ∩ B i = (S \ B i0) ∩ B i := by
   intro S i hi
   ext x; simp only [mem_inter, mem_sdiff]
   constructor
   · rintro ⟨hxS, hxB⟩; exact ⟨⟨hxS, (mem_sdiff.mp (hsubI i hi hxB)).2⟩, hxB⟩
   · rintro ⟨⟨hxS, -⟩, hxB⟩; exact ⟨hxS, hxB⟩
  rw [prod_insert hi0]
  have := wt_split U (B i0) hB0 p (f i0) (fun R => ∏ i ∈ I, f i (R ∩ B i))
  rw [← ih (U \ B i0) hsubI (fun i hi j hj hij => hdisj i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij),
   ← this]
  refine sum_congr rfl fun S _ => ?_
  have hp : ∏ i ∈ I, f i (S ∩ B i) = ∏ i ∈ I, f i ((S \ B i0) ∩ B i) :=
   prod_congr rfl fun i hi => by rw [hrest S i hi]
  rw [prod_insert hi0, hp]
end DPKLR
namespace DPKLR
noncomputable def CsSeq (C q x : ℝ) : ℕ → ℕ
 | 0 => ⌈C / q⌉₊
 | 1 => ⌈C / q⌉₊
 | j + 2 => max 1 ⌈4 * (CsSeq C q x (j + 1) : ℝ) / (q * x)⌉₊
end DPKLR
namespace DPCouple
open Finset DPChernoff
variable {β : Type*} [DecidableEq β] {ι : Type*} [DecidableEq ι]
lemma block_sum (B : Finset β) (pt : ℝ) (b : Prop) [Decidable b] :
  ∑ T ∈ B.powerset, wt B pt T * (if (T.Nonempty ↔ b) then 1 else 0) =
   if b then 1 - (1 - pt) ^ #B else (1 - pt) ^ #B := by
 have hempty : ∑ T ∈ B.powerset, wt B pt T * (if T = ∅ then 1 else 0) = (1 - pt) ^ #B := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' B.powerset ∅ (fun T => wt B pt T), if_pos (empty_mem_powerset B)]
  simp [wt]
 by_cases hb : b
 · simp only [hb, iff_true, if_true]
   have htot := total_wt B pt
   have hsplit : ∑ T ∈ B.powerset, wt B pt T =
     ∑ T ∈ B.powerset, wt B pt T * (if T.Nonempty then 1 else 0) +
      ∑ T ∈ B.powerset, wt B pt T * (if T = ∅ then 1 else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun T _ => ?_
    by_cases h : T = ∅
    · subst h; simp
    · have : T.Nonempty := nonempty_iff_ne_empty.mpr h
      simp [this, h]
   linarith
 · simp only [hb, iff_false, if_false, not_nonempty_iff_eq_empty]
   exact hempty
noncomputable def Full (I : Finset ι) (E : ι → Finset β) (𝒮 : Finset ι) : Finset (Finset β) :=
 by classical exact (I.biUnion E).powerset.filter fun T => ∀ i ∈ I, ((T ∩ E i).Nonempty ↔ i ∈ 𝒮)
theorem sum_Full (I : Finset ι) (E : ι → Finset β)
  (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (E i) (E j)) (c : ℕ) (hc : ∀ i ∈ I, #(E i) = c)
  (pt : ℝ) (𝒮 : Finset ι) (h𝒮 : 𝒮 ⊆ I) :
  ∑ T ∈ Full I E 𝒮, wt (I.biUnion E) pt T = wt I (1 - (1 - pt) ^ c) 𝒮 := by
 classical
 set U := I.biUnion E
 have hEU : ∀ i ∈ I, E i ⊆ U := fun i hi => subset_biUnion_of_mem E hi
 have h1 := DPKLR.wt_prod_blocks pt E (fun i X => if (X.Nonempty ↔ i ∈ 𝒮) then (1 : ℝ) else 0) I U hEU hdisj
 have hL : ∑ S ∈ U.powerset, wt U pt S * ∏ i ∈ I, (if ((S ∩ E i).Nonempty ↔ i ∈ 𝒮) then (1 : ℝ) else 0) =
   ∑ T ∈ Full I E 𝒮, wt U pt T := by
  unfold Full
  rw [sum_filter]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_boole]
  split_ifs <;> simp_all
 have hR : ∏ i ∈ I, ∑ T ∈ (E i).powerset, wt (E i) pt T * (if (T.Nonempty ↔ i ∈ 𝒮) then (1 : ℝ) else 0) =
   wt I (1 - (1 - pt) ^ c) 𝒮 := by
  rw [prod_congr rfl fun i hi => by rw [block_sum (E i) pt (i ∈ 𝒮), hc i hi]]
  rw [prod_ite, prod_const, prod_const]
  have e1 : I.filter (fun i => i ∈ 𝒮) = 𝒮 := by
   ext i; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨h𝒮 h, h⟩⟩
  have e2 : I.filter (fun i => i ∉ 𝒮) = I \ 𝒮 := by
   ext i; simp only [mem_filter, mem_sdiff]
  rw [e1, e2, wt]
  congr 1
  ring_nf
 rw [← hL, h1, hR]
end DPCouple
namespace DPAffine
open Finset
variable {q d : ℕ} [Fact q.Prime]
def line (x y : Fin d → ZMod q) : Finset (Fin d → ZMod q) :=
 univ.image fun t : ZMod q => x + t • (y - x)
lemma mem_line_left (x y : Fin d → ZMod q) : x ∈ line x y :=
 mem_image.mpr ⟨0, mem_univ _, by simp⟩
lemma mem_line_right (x y : Fin d → ZMod q) : y ∈ line x y :=
 mem_image.mpr ⟨1, mem_univ _, by simp⟩
lemma card_line {x y : Fin d → ZMod q} (h : x ≠ y) : #(line x y) = q := by
 unfold line
 rw [card_image_of_injective, card_univ, ZMod.card]
 intro t s hts
 have hw : y - x ≠ 0 := sub_ne_zero.mpr h.symm
 have h1 : (t - s) • (y - x) = 0 := by
  rw [sub_smul]; simpa [sub_eq_zero] using hts
 rcases smul_eq_zero.mp h1 with h2 | h2
 · exact sub_eq_zero.mp h2
 · exact absurd h2 hw
lemma line_eq {x y u v : Fin d → ZMod q} (hxy : x ≠ y) (hu : u ∈ line x y) (hv : v ∈ line x y)
  (huv : u ≠ v) : line u v = line x y := by
 obtain ⟨a, -, rfl⟩ := mem_image.mp hu
 obtain ⟨b, -, rfl⟩ := mem_image.mp hv
 refine eq_of_subset_of_card_le (fun z hz => ?_) (by rw [card_line hxy, card_line huv])
 obtain ⟨t, -, rfl⟩ := mem_image.mp hz
 refine mem_image.mpr ⟨a + t * (b - a), mem_univ _, ?_⟩
 simp only [add_smul, mul_smul, sub_smul]
 abel
open Classical in
noncomputable def blocks (q d : ℕ) [Fact q.Prime] : Finset (Finset (Fin d → ZMod q)) :=
 ((univ : Finset ((Fin d → ZMod q) × (Fin d → ZMod q))).filter fun xy => xy.1 ≠ xy.2).image
  fun xy => line xy.1 xy.2
lemma mem_blocks {B : Finset (Fin d → ZMod q)} :
  B ∈ blocks q d ↔ ∃ x y, x ≠ y ∧ B = line x y := by
 classical
 unfold blocks
 simp only [mem_image, mem_filter, mem_univ, true_and, Prod.exists]
 constructor
 · rintro ⟨x, y, h, rfl⟩; exact ⟨x, y, h, rfl⟩
 · rintro ⟨x, y, h, rfl⟩; exact ⟨x, y, h, rfl⟩
lemma card_block {B : Finset (Fin d → ZMod q)} (hB : B ∈ blocks q d) : #B = q := by
 obtain ⟨x, y, h, rfl⟩ := mem_blocks.mp hB
 exact card_line h
theorem steiner {u v : Fin d → ZMod q} (huv : u ≠ v) :
  line u v ∈ blocks q d ∧ u ∈ line u v ∧ v ∈ line u v ∧
   ∀ B ∈ blocks q d, u ∈ B → v ∈ B → B = line u v := by
 refine ⟨mem_blocks.mpr ⟨u, v, huv, rfl⟩, mem_line_left u v, mem_line_right u v, fun B hB hu hv => ?_⟩
 obtain ⟨x, y, hxy, rfl⟩ := mem_blocks.mp hB
 exact (line_eq hxy hu hv huv).symm
end DPAffine
namespace DPWeighted
open Finset DPChernoff
variable {β : Type*} [DecidableEq β]
theorem mgf_weighted (E : Finset β) (p : ℝ) (y : β → ℝ) :
  ∑ S ∈ E.powerset, wt E p S * ∏ i ∈ S, y i = ∏ i ∈ E, (1 - p + p * y i) := by
 have h := DPKLR.wt_prod_blocks p (fun i => ({i} : Finset β))
  (fun i T => if i ∈ T then y i else 1) E E (fun i hi => singleton_subset_iff.mpr hi)
  (fun i _ j _ hij => disjoint_singleton.mpr hij)
 have hL : ∀ S ∈ E.powerset, ∏ i ∈ E, (if i ∈ S ∩ {i} then y i else 1) = ∏ i ∈ S, y i := by
  intro S hS
  have e : ∀ i, (i ∈ S ∩ {i}) ↔ i ∈ S := fun i => by simp
  simp only [e]
  rw [prod_ite_mem, inter_eq_right.mpr (mem_powerset.mp hS)]
 rw [sum_congr rfl fun S hS => by rw [hL S hS]] at h
 rw [h]
 refine prod_congr rfl fun i _ => ?_
 have hps : ({i} : Finset β).powerset = {∅, {i}} := by
  ext T; simp [Finset.subset_singleton_iff]
 rw [hps, sum_pair (by simp : (∅ : Finset β) ≠ {i})]
 simp [wt]
theorem weighted_upper (E : Finset β) (w : β → ℝ) {W : ℝ} (hW : 0 < W)
  (hw : ∀ i ∈ E, 0 ≤ w i ∧ w i ≤ W) {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ)
  (hγ1 : γ ≤ 1) (a : ℝ) (ha : (1 + γ) * (p * ∑ i ∈ E, w i) ≤ a) :
  ∑ S ∈ E.powerset.filter (fun S => a ≤ ∑ i ∈ S, w i), wt E p S ≤
   Real.exp (-(γ ^ 2 * (p * ∑ i ∈ E, w i) / (6 * W))) := by
 set μ := p * ∑ i ∈ E, w i with hμ
 set l : ℝ := 1 + γ / 2 with hl
 have hl1 : 1 ≤ l := by linarith
 have hlpos : 0 < l := by linarith
 set L := Real.log l
 have hL0 : 0 ≤ L := Real.log_nonneg hl1
 set y : β → ℝ := fun i => Real.exp (w i / W * L)
 have hwt : ∀ S, 0 ≤ wt E p S := wt_nonneg hp0 hp1
 have hprod : ∀ S : Finset β, ∏ i ∈ S, y i = Real.exp ((∑ i ∈ S, w i) / W * L) := by
  intro S
  rw [← Real.exp_sum, sum_div, sum_mul]
 have hμ0 : 0 ≤ μ := mul_nonneg hp0 (sum_nonneg fun i hi => (hw i hi).1)
 have hmark : ∑ S ∈ E.powerset.filter (fun S => a ≤ ∑ i ∈ S, w i), wt E p S ≤
   (∏ i ∈ E, (1 - p + p * y i)) / Real.exp (a / W * L) := by
  rw [le_div_iff₀ (Real.exp_pos _), sum_mul, ← mgf_weighted E p y]
  calc ∑ S ∈ E.powerset.filter (fun S => a ≤ ∑ i ∈ S, w i), wt E p S * Real.exp (a / W * L)
      ≤ ∑ S ∈ E.powerset.filter (fun S => a ≤ ∑ i ∈ S, w i), wt E p S * ∏ i ∈ S, y i := by
        refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (hwt S)
        rw [hprod]
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hL0)
        exact div_le_div_of_nonneg_right (mem_filter.mp hS).2 hW.le
    _ ≤ ∑ S ∈ E.powerset, wt E p S * ∏ i ∈ S, y i := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
          mul_nonneg (hwt S) (prod_nonneg fun i _ => (Real.exp_pos _).le)
 have hfac : ∀ i ∈ E, 1 - p + p * y i ≤ Real.exp (p * w i * (γ / 2) / W) := by
  intro i hi
  obtain ⟨hw0, hwW⟩ := hw i hi
  have ht0 : 0 ≤ w i / W := div_nonneg hw0 hW.le
  have ht1 : w i / W ≤ 1 := (div_le_one hW).mpr hwW
  have hy : y i ≤ 1 + w i / W * (γ / 2) := by
   have h := rpow_one_add_le_one_add_mul_self (s := γ / 2) (by linarith) ht0 ht1
   rw [Real.rpow_def_of_pos (by linarith)] at h
   simp only [y, L, l]
   rw [mul_comm (w i / W)]
   linarith
  have h2 : 1 - p + p * y i ≤ 1 + p * w i * (γ / 2) / W := by
   have := mul_le_mul_of_nonneg_left hy hp0
   have e : p * (1 + w i / W * (γ / 2)) = p + p * w i * (γ / 2) / W := by field_simp
   linarith
  linarith [Real.add_one_le_exp (p * w i * (γ / 2) / W)]
 have hP : ∏ i ∈ E, (1 - p + p * y i) ≤ Real.exp (μ * (γ / 2) / W) := by
  calc ∏ i ∈ E, (1 - p + p * y i) ≤ ∏ i ∈ E, Real.exp (p * w i * (γ / 2) / W) := by
        refine prod_le_prod (fun i hi => ?_) hfac
        have : 0 ≤ y i := (Real.exp_pos _).le
        nlinarith
    _ = Real.exp (μ * (γ / 2) / W) := by
        rw [← Real.exp_sum]; congr 1
        rw [hμ, ← sum_div, ← sum_mul, mul_sum]
 have hlog : γ / (2 + γ) ≤ L := by
  have h := Real.add_one_le_exp (-L)
  have hexp : Real.exp (-L) = l⁻¹ := by rw [Real.exp_neg, Real.exp_log hlpos]
  rw [hexp] at h
  have : l⁻¹ = 2 / (2 + γ) := by rw [hl]; field_simp
  rw [this] at h
  have e : γ / (2 + γ) = 1 - 2 / (2 + γ) := by field_simp; ring
  linarith
 refine hmark.trans ?_
 rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
 refine hP.trans (Real.exp_le_exp.mpr ?_)
 have hγ2 : 0 < 2 + γ := by linarith
 have h1 : (1 + γ) * μ / W * (γ / (2 + γ)) ≤ a / W * L := by
  have : (1 + γ) * μ / W ≤ a / W := div_le_div_of_nonneg_right ha hW.le
  calc (1 + γ) * μ / W * (γ / (2 + γ)) ≤ a / W * (γ / (2 + γ)) :=
        mul_le_mul_of_nonneg_right this (div_nonneg hγ0 hγ2.le)
    _ ≤ a / W * L := mul_le_mul_of_nonneg_left hlog
        (le_trans (div_nonneg (mul_nonneg (by linarith) hμ0) hW.le) this)
 have h2 : μ * (γ / 2) / W - (1 + γ) * μ / W * (γ / (2 + γ)) ≤ -(γ ^ 2 * μ / (6 * W)) := by
  have hk : μ * (γ / 2) / W - (1 + γ) * μ / W * (γ / (2 + γ)) = -(γ ^ 2 * μ / (2 * (2 + γ) * W)) := by
   field_simp; ring
  rw [hk, neg_le_neg_iff]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith
 linarith
end DPWeighted
namespace DPWeighted
open Finset DPChernoff
variable {α : Type*} [DecidableEq α]
def eBlk (𝒮 : Finset (Finset α)) (U W : Finset α) : Finset (α × α) :=
 (U ×ˢ W).filter fun uw => ∃ B ∈ 𝒮, uw.1 ∈ B ∧ uw.2 ∈ B
theorem card_eBlk (𝔅 : Finset (Finset α))
  (hst : ∀ B ∈ 𝔅, ∀ B' ∈ 𝔅, ∀ u v, u ≠ v → u ∈ B → v ∈ B → u ∈ B' → v ∈ B' → B = B')
  (U W : Finset α) (hUW : Disjoint U W) (𝒮 : Finset (Finset α)) (h𝒮 : 𝒮 ⊆ 𝔅) :
  #(eBlk 𝒮 U W) = ∑ B ∈ 𝒮, #(U ∩ B) * #(W ∩ B) := by
 have e : eBlk 𝒮 U W = 𝒮.biUnion fun B => (U ∩ B) ×ˢ (W ∩ B) := by
  ext ⟨u, w⟩
  simp only [eBlk, mem_filter, mem_product, mem_biUnion, mem_inter]
  constructor
  · rintro ⟨⟨hu, hw⟩, B, hB, h1, h2⟩; exact ⟨B, hB, ⟨hu, h1⟩, hw, h2⟩
  · rintro ⟨B, hB, ⟨hu, h1⟩, hw, h2⟩; exact ⟨⟨hu, hw⟩, B, hB, h1, h2⟩
 rw [e, card_biUnion]
 · exact sum_congr rfl fun B _ => card_product _ _
 · intro B hB B' hB' hne
   simp only [Function.onFun]
   rw [Finset.disjoint_left]
   rintro ⟨u, w⟩ h1 h2
   simp only [mem_product, mem_inter] at h1 h2
   have huw : u ≠ w := fun h => Finset.disjoint_left.mp hUW h1.1.1 (h ▸ h1.2.1)
   exact hne (hst B (h𝒮 hB) B' (h𝒮 hB') u w huw h1.1.2 h1.2.2 h2.1.2 h2.2.2)
theorem sum_blocks_eq (𝔅 : Finset (Finset α))
  (hst : ∀ B ∈ 𝔅, ∀ B' ∈ 𝔅, ∀ u v, u ≠ v → u ∈ B → v ∈ B → u ∈ B' → v ∈ B' → B = B')
  (hcov : ∀ u v, u ≠ v → ∃ B ∈ 𝔅, u ∈ B ∧ v ∈ B)
  (U W : Finset α) (hUW : Disjoint U W) : ∑ B ∈ 𝔅, #(U ∩ B) * #(W ∩ B) = #U * #W := by
 rw [← card_eBlk 𝔅 hst U W hUW 𝔅 subset_rfl, ← card_product]
 congr 1
 refine filter_true_of_mem fun uw huw => ?_
 obtain ⟨hu, hw⟩ := mem_product.mp huw
 exact hcov _ _ fun h => Finset.disjoint_left.mp hUW hu (h ▸ hw)
theorem blk_upper (𝔅 : Finset (Finset α))
  (hst : ∀ B ∈ 𝔅, ∀ B' ∈ 𝔅, ∀ u v, u ≠ v → u ∈ B → v ∈ B → u ∈ B' → v ∈ B' → B = B')
  (hcov : ∀ u v, u ≠ v → ∃ B ∈ 𝔅, u ∈ B ∧ v ∈ B) (C : ℕ) (hC : 0 < C) (hBC : ∀ B ∈ 𝔅, #B ≤ C)
  (U W : Finset α) (hUW : Disjoint U W) {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ)
  (hγ1 : γ ≤ 1) (a : ℝ) (ha : (1 + γ) * (p * (#U * #W)) ≤ a) :
  ∑ 𝒮 ∈ 𝔅.powerset.filter (fun 𝒮 => a ≤ #(eBlk 𝒮 U W)), wt 𝔅 p 𝒮 ≤
   Real.exp (-(γ ^ 2 * (p * (#U * #W)) / (6 * (C * C)))) := by
 set w : Finset α → ℝ := fun B => (#(U ∩ B) : ℝ) * #(W ∩ B)
 have hsum : ∑ B ∈ 𝔅, w B = (#U : ℝ) * #W := by
  have := sum_blocks_eq 𝔅 hst hcov U W hUW
  show ∑ B ∈ 𝔅, (#(U ∩ B) : ℝ) * #(W ∩ B) = _
  exact_mod_cast this
 have hw : ∀ B ∈ 𝔅, 0 ≤ w B ∧ w B ≤ C * C := by
  intro B hB
  refine ⟨by positivity, ?_⟩
  have h1 : #(U ∩ B) ≤ C := (card_le_card inter_subset_right).trans (hBC B hB)
  have h2 : #(W ∩ B) ≤ C := (card_le_card inter_subset_right).trans (hBC B hB)
  have : #(U ∩ B) * #(W ∩ B) ≤ C * C := Nat.mul_le_mul h1 h2
  show (#(U ∩ B) : ℝ) * #(W ∩ B) ≤ _
  exact_mod_cast this
 have hsub : 𝔅.powerset.filter (fun 𝒮 => a ≤ #(eBlk 𝒮 U W)) ⊆
   𝔅.powerset.filter (fun 𝒮 => a ≤ ∑ B ∈ 𝒮, w B) := by
  intro 𝒮 h
  obtain ⟨h1, h2⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨h1, ?_⟩
  rw [card_eBlk 𝔅 hst U W hUW 𝒮 (mem_powerset.mp h1)] at h2
  simpa [w] using h2
 refine (sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => wt_nonneg hp0 hp1 S).trans ?_
 have hCC : (0 : ℝ) < C * C := by positivity
 have := weighted_upper 𝔅 w hCC hw hp0 hp1 hγ0 hγ1 a (by rw [hsum]; exact ha)
 rw [hsum] at this
 exact this
end DPWeighted
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
def cnt (S : Finset (Sym2 (Fin N))) (A B : Finset (Fin N)) : ℕ :=
 #((A ×ˢ B).filter fun ab => s(ab.1, ab.2) ∈ S)
end DPKLR
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
abbrev gS (S : Finset (Sym2 (Fin N))) : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin N)))
open Classical in
lemma interedges_gS (S : Finset (Sym2 (Fin N))) (A B : Finset (Fin N)) (hAB : Disjoint A B) :
  #((gS S).interedges A B) = cnt S A B := by
 unfold SimpleGraph.interedges Rel.interedges cnt
 congr 1
 refine filter_congr fun ab hab => ?_
 obtain ⟨ha, hb⟩ := mem_product.mp hab
 rw [SimpleGraph.fromEdgeSet_adj]
 simp only [mem_coe]
 exact ⟨fun h => h.1, fun h => ⟨h, fun e => Finset.disjoint_left.mp hAB ha (e ▸ hb)⟩⟩
open Classical in
lemma dens_gS (S : Finset (Sym2 (Fin N))) (A B : Finset (Fin N)) (hAB : Disjoint A B) :
  ((gS S).edgeDensity A B : ℝ) = (cnt S A B : ℝ) / ((#A : ℝ) * #B) := by
 rw [SimpleGraph.edgeDensity_def, interedges_gS S A B hAB]
 push_cast; rfl
end DPKLR
namespace DPKLR
open Finset DPEnergy
lemma eC_eq_interedges {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
  (A B : Finset α) : GKRS.eC G.Adj A B = #(G.interedges A B) := by
 unfold GKRS.eC SimpleGraph.interedges Rel.interedges
 rfl
end DPKLR
namespace DPIterClean
open Finset DPEnergy
variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
 (G : SimpleGraph α) [DecidableRel G.Adj] (P : ι → Finset α) (Z₀ : Finset α) (D : ℝ)
variable {G P Z₀ D}
end DPIterClean
namespace DPIterClean
open Finset DPEnergy
variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
 {G : SimpleGraph α} [DecidableRel G.Adj] {P : ι → Finset α} {Z₀ : Finset α} {D : ℝ}
end DPIterClean
namespace DPWeighted
open Finset DPChernoff
variable {α : Type*} [Fintype α] [DecidableEq α]
def blkG (𝒮 : Finset (Finset α)) : SimpleGraph α :=
 SimpleGraph.fromRel fun u v => ∃ B ∈ 𝒮, u ∈ B ∧ v ∈ B
open Classical in
lemma interedges_blkG (𝒮 : Finset (Finset α)) (U W : Finset α) (hUW : Disjoint U W) :
  #((blkG 𝒮).interedges U W) = #(eBlk 𝒮 U W) := by
 unfold SimpleGraph.interedges Rel.interedges eBlk
 congr 1
 refine filter_congr fun uw huw => ?_
 obtain ⟨hu, hw⟩ := mem_product.mp huw
 simp only [blkG, SimpleGraph.fromRel_adj]
 constructor
 · rintro ⟨-, h | ⟨B, hB, h1, h2⟩⟩
   · exact h
   · exact ⟨B, hB, h2, h1⟩
 · intro h
   exact ⟨fun e => Finset.disjoint_left.mp hUW hu (e ▸ hw), Or.inl h⟩
end DPWeighted
namespace DPCaseI
open Finset DPEnergy DPKLR DPChernoff DPUpper
variable {N : ℕ}
open Classical in
def TreeProp (ℓ : ℕ) (cN : ℝ) (C : SimpleGraph (Fin N)) (U : Finset (Fin N)) : Prop :=
 ∀ (m : ℕ) (T : SimpleGraph (Fin m)), 1 ≤ m → (m : ℝ) ≤ cN → T.IsTree → T.maxDegree ≤ 400 * ℓ →
  ∃ ψ : Fin m × Fin (400 * ℓ) ↪ U,
   ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → C.Adj (ψ x).1 (ψ y).1
open Classical in
def H2Body (ℓ : ℕ) (c : ℝ) (Γ R : SimpleGraph (Fin N)) : Prop :=
 ∃ (F₀ : SimpleGraph (Fin N)) (V : Fin 10 → Fin 2 → Finset (Fin N)) (V₂₁ : Finset (Fin N))
  (nt : ℕ) (p d K₀ : ℝ),
  (F₀ ≤ R ∨ F₀ ≤ Γ \ R) ∧ 0 < p ∧ 0 < d ∧ 0 < K₀ ∧
  16 * c * N * p < nt * d ∧ 3 * K₀ / p ≤ nt * d / 4 ∧ 1 ≤ nt * d / 20 ∧
  2 * c * N ≤ V₂₁.card ∧ (∀ a b, (V a b).card = nt ∧ Disjoint (V a b) V₂₁) ∧
  (∀ a₁ b₁ a₂ b₂, (a₁, b₁) ≠ (a₂, b₂) → Disjoint (V a₁ b₁) (V a₂ b₂)) ∧
  (∀ (m : ℕ) (T : SimpleGraph (Fin m)), 1 ≤ m → (m : ℝ) ≤ c * N →
   T.IsTree → T.maxDegree ≤ 400 * ℓ →
   ∃ ψ : Fin m × Fin (400 * ℓ) ↪ V₂₁,
    ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → F₀.Adj (ψ x).1 (ψ y).1) ∧
  (∀ u a b, (u ∈ V₂₁ ∨ ∃ a' b', a' ≠ a ∧ u ∈ V a' b') →
   nt * d / 2 ≤ ((V a b).filter (F₀.Adj u)).card) ∧
  (∀ U' X' : Finset (Fin N), K₀ / p ≤ U'.card → (X'.card : ℝ) ≤ c * N →
   Disjoint X' V₂₁ →
   ((U' ×ˢ X').filter (fun e => F₀.Adj e.1 e.2)).card ≤ 4 * U'.card * (c * N) * p) ∧
  (∀ (L : ℕ) [NeZero L], ℓ ≤ L → (L : ℝ) ≤ c * N →
   ∀ (col : Fin L → Fin 10) (bit : Fin L → Fin 2) (u : Fin L → Fin N)
    (S : Fin L → Finset (Fin N)),
    (∀ r, col r ≠ col (r + 1)) →
    (∀ x, (Finset.univ.filter (u · = x)).card ≤ 3) →
    (∀ r, u r ∈ V₂₁ ∨ ∃ a' b', a' ≠ col r ∧ a' ≠ col (r + 1) ∧ a' ≠ col (r - 1) ∧ u r ∈ V a' b') →
    (∀ r, S r ⊆ (V (col r) (bit r)).filter (F₀.Adj (u r)) ∧ nt * d / 20 ≤ (S r).card) →
    ∃ f : Fin L ↪ Fin N, (∀ r, f r ∈ S r) ∧ ∀ r, F₀.Adj (f r) (f (r + 1)))
end DPCaseI
namespace DPLemma59
open Finset
variable {α : Type*} [DecidableEq α]
lemma blue_pairs_le (Bl : SimpleGraph α) [DecidableRel Bl.Adj] (W : Finset α) (r : ℕ) (hr : 0 < r)
  (hfree : ∀ X ⊆ W, ¬ Bl.IsNClique (r + 1) X) :
  r * GKRS.eC Bl.Adj W W ≤ (r - 1) * #W ^ 2 + r ^ 3 := by
 classical
 set Gd : SimpleGraph {x // x ∈ W} := SimpleGraph.comap (fun x => x.1) Bl with hGd
 have h2 : GKRS.eC Bl.Adj W W = 2 * #Gd.edgeFinset := by
  rw [← Gd.sum_degrees_eq_twice_card_edges, GKRS.eC_eq_sum,
   ← Finset.sum_attach W (fun v => #(W.filter (Bl.Adj v))), univ_eq_attach]
  refine sum_congr rfl fun v _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  symm
  refine card_bij (fun w _ => w.1) ?_ ?_ ?_
  · intro w hw
    rw [mem_filter] at hw
    exact mem_filter.mpr ⟨w.2, hw.2⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro y hy
    obtain ⟨hyW, hy⟩ := mem_filter.mp hy
    exact ⟨⟨y, hyW⟩, mem_filter.mpr ⟨mem_univ _, hy⟩, rfl⟩
 by_contra hcon
 push_neg at hcon
 have hmany : (r - 1) * Fintype.card {x // x ∈ W} ^ 2 + r ^ 3 < 2 * r * #Gd.edgeFinset := by
  rw [Fintype.card_coe]
  rw [h2] at hcon
  have : r * (2 * #Gd.edgeFinset) = 2 * r * #Gd.edgeFinset := by ring
  omega
 obtain ⟨X, hX⟩ := DPReduced2.clique_of_many_edges Gd r hr hmany
 refine hfree (X.map (Function.Embedding.subtype _)) ?_ ?_
 · intro a ha
   obtain ⟨w, -, rfl⟩ := mem_map.mp ha
   exact w.2
 · rw [SimpleGraph.isNClique_iff] at hX ⊢
   refine ⟨?_, by rw [card_map]; exact hX.2⟩
   intro a ha b hb hab
   obtain ⟨w, hw, rfl⟩ := mem_map.mp (mem_coe.mp ha)
   obtain ⟨w', hw', rfl⟩ := mem_map.mp (mem_coe.mp hb)
   have hne : w ≠ w' := fun e => hab (by rw [e])
   exact hX.1 (mem_coe.mpr hw) (mem_coe.mpr hw') hne
lemma eC_biUnion (E : α → α → Prop) [DecidableRel E] {b : ℕ} (U : Fin b → Finset α)
  (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) :
  GKRS.eC E (univ.biUnion U) (univ.biUnion U) = ∑ i, ∑ j, GKRS.eC E (U i) (U j) := by
 have hpd : ((univ : Finset (Fin b)) : Set (Fin b)).PairwiseDisjoint U := by
  intro i _ j _ hij; exact hd i j hij
 rw [GKRS.eC_eq_sum, sum_biUnion hpd]
 refine sum_congr rfl fun i _ => ?_
 have hv : ∀ v, #((univ.biUnion U).filter (E v)) = ∑ j, #((U j).filter (E v)) := by
  intro v
  rw [filter_biUnion, card_biUnion]
  intro j _ k _ hjk
  exact disjoint_filter_filter (hd j k hjk)
 simp_rw [hv]
 rw [sum_comm]
 refine sum_congr rfl fun j _ => ?_
 rw [GKRS.eC_eq_sum]
lemma eC_self_le (E : α → α → Prop) [DecidableRel E] (A : Finset α) : GKRS.eC E A A ≤ #A ^ 2 := by
 unfold GKRS.eC
 refine (card_filter_le _ _).trans (le_of_eq ?_)
 rw [card_product]; ring
theorem red_between (Rd Bl : SimpleGraph α) [DecidableRel Rd.Adj] [DecidableRel Bl.Adj]
  {b : ℕ} (s r : ℕ) (hr : 0 < r) (U : Fin b → Finset α)
  (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (hs : ∀ i, #(U i) = s)
  (hcov : ∀ x ∈ univ.biUnion U, ∀ y ∈ univ.biUnion U, x ≠ y → Rd.Adj x y ∨ Bl.Adj x y)
  (hfree : ∀ X ⊆ univ.biUnion U, ¬ Bl.IsNClique (r + 1) X) :
  r * ((b * s) ^ 2 - b * s) ≤
   r * (∑ i, ∑ j ∈ univ.filter (· ≠ i), GKRS.eC Rd.Adj (U i) (U j)) + r * (b * s ^ 2) +
    ((r - 1) * (b * s) ^ 2 + r ^ 3) := by
 set W := univ.biUnion U with hW
 have hpd : ((univ : Finset (Fin b)) : Set (Fin b)).PairwiseDisjoint U := by
  intro i _ j _ hij; exact hd i j hij
 have hWc : #W = b * s := by
  rw [hW, card_biUnion hpd]; simp [hs]
 have hcount : #W ^ 2 - #W ≤ GKRS.eC Rd.Adj W W + GKRS.eC Bl.Adj W W := by
  have h1 : (W ×ˢ W).filter (fun xy => xy.1 ≠ xy.2) ⊆
    ((W ×ˢ W).filter fun xy => Rd.Adj xy.1 xy.2) ∪ ((W ×ˢ W).filter fun xy => Bl.Adj xy.1 xy.2) := by
   intro xy hxy
   obtain ⟨hxyW, hne⟩ := mem_filter.mp hxy
   obtain ⟨hx, hy⟩ := mem_product.mp hxyW
   rcases hcov _ hx _ hy hne with h | h
   · exact mem_union_left _ (mem_filter.mpr ⟨hxyW, h⟩)
   · exact mem_union_right _ (mem_filter.mpr ⟨hxyW, h⟩)
  have h2 : #((W ×ˢ W).filter (fun xy => xy.1 ≠ xy.2)) = #W ^ 2 - #W := by
   have e1 := card_filter_add_card_filter_not (s := W ×ˢ W) (fun xy : α × α => xy.1 ≠ xy.2)
   have e2 : #((W ×ˢ W).filter (fun xy : α × α => ¬ xy.1 ≠ xy.2)) = #W := by
    refine card_bij (fun xy _ => xy.1) ?_ ?_ ?_
    · intro xy hxy
      exact (mem_product.mp (mem_filter.mp hxy).1).1
    · intro a ha a' ha' h
      have h1 := not_not.mp (mem_filter.mp ha).2
      have h2 := not_not.mp (mem_filter.mp ha').2
      exact Prod.ext h (by rw [← h1, ← h2]; exact h)
    · intro x hx
      exact ⟨(x, x), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hx⟩, by simp⟩, rfl⟩
   rw [card_product] at e1
   have : #W * #W = #W ^ 2 := by ring
   omega
  rw [← h2]
  refine (card_le_card h1).trans ((card_union_le _ _).trans (le_of_eq ?_))
  rfl
 have hblue := blue_pairs_le Bl W r hr hfree
 have hred : GKRS.eC Rd.Adj W W ≤
   (∑ i, ∑ j ∈ univ.filter (· ≠ i), GKRS.eC Rd.Adj (U i) (U j)) + b * s ^ 2 := by
  rw [hW, eC_biUnion Rd.Adj U hd]
  have hsplit : ∀ i, ∑ j, GKRS.eC Rd.Adj (U i) (U j) =
    (∑ j ∈ univ.filter (· ≠ i), GKRS.eC Rd.Adj (U i) (U j)) + GKRS.eC Rd.Adj (U i) (U i) := by
   intro i
   rw [← sum_filter_add_sum_filter_not univ (· ≠ i)]
   congr 1
   rw [show univ.filter (fun j => ¬ j ≠ i) = {i} by ext j; simp, sum_singleton]
  simp_rw [hsplit]
  rw [sum_add_distrib]
  have : ∑ i, GKRS.eC Rd.Adj (U i) (U i) ≤ b * s ^ 2 := by
   calc ∑ i, GKRS.eC Rd.Adj (U i) (U i) ≤ ∑ _i : Fin b, s ^ 2 :=
         sum_le_sum fun i _ => (eC_self_le Rd.Adj (U i)).trans (by rw [hs i])
     _ = b * s ^ 2 := by simp
  omega
 rw [hWc] at hcount hblue
 have h3 : r * ((b * s) ^ 2 - b * s) ≤ r * GKRS.eC Rd.Adj W W + r * GKRS.eC Bl.Adj W W := by
  rw [← mul_add]; exact Nat.mul_le_mul_left _ hcount
 have h4 : r * GKRS.eC Rd.Adj W W ≤
   r * (∑ i, ∑ j ∈ univ.filter (· ≠ i), GKRS.eC Rd.Adj (U i) (U j)) + r * (b * s ^ 2) := by
  rw [← mul_add]; exact Nat.mul_le_mul_left _ hred
 omega
end DPLemma59
namespace DPLemma59
open Finset
variable {α : Type*} [DecidableEq α]
lemma eC_symm (G : SimpleGraph α) [DecidableRel G.Adj] (A B : Finset α) :
  GKRS.eC G.Adj A B = GKRS.eC G.Adj B A := by
 unfold GKRS.eC
 refine card_bij (fun p _ => p.swap) ?_ ?_ ?_
 · intro p hp
   simp only [mem_filter, mem_product] at hp ⊢
   exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
 · intro p _ q _ h
   exact Prod.swap_injective h
 · intro q hq
   refine ⟨q.swap, ?_, Prod.swap_swap q⟩
   simp only [mem_filter, mem_product] at hq ⊢
   exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩
lemma sum_blocks_eC_le (E : α → α → Prop) [DecidableRel E] (𝔅 : Finset (Finset α))
  (hlin : ∀ B ∈ 𝔅, ∀ B' ∈ 𝔅, B ≠ B' → ∀ x y, x ≠ y → x ∈ B → y ∈ B → x ∈ B' → y ∈ B' → False)
  (A C : Finset α) (hAC : Disjoint A C) (AB CB : Finset α → Finset α)
  (hA : ∀ B ∈ 𝔅, AB B ⊆ A ∩ B) (hC : ∀ B ∈ 𝔅, CB B ⊆ C ∩ B) :
  ∑ B ∈ 𝔅, GKRS.eC E (AB B) (CB B) ≤ GKRS.eC E A C := by
 unfold GKRS.eC
 have hpd : (𝔅 : Set (Finset α)).PairwiseDisjoint
   (fun B => (AB B ×ˢ CB B).filter fun xy => E xy.1 xy.2) := by
  intro B hB B' hB' hne
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro xy h1 h2
  obtain ⟨h1p, -⟩ := mem_filter.mp h1
  obtain ⟨h2p, -⟩ := mem_filter.mp h2
  obtain ⟨hx1, hy1⟩ := mem_product.mp h1p
  obtain ⟨hx2, hy2⟩ := mem_product.mp h2p
  have hxA := (mem_inter.mp (hA B hB hx1))
  have hyC := (mem_inter.mp (hC B hB hy1))
  have hxA' := (mem_inter.mp (hA B' hB' hx2))
  have hyC' := (mem_inter.mp (hC B' hB' hy2))
  have hxy : xy.1 ≠ xy.2 := fun e => Finset.disjoint_left.mp hAC hxA.1 (e ▸ hyC.1)
  exact hlin B hB B' hB' hne xy.1 xy.2 hxy hxA.2 hyC.2 hxA'.2 hyC'.2
 rw [← card_biUnion hpd]
 refine card_le_card fun xy hxy => ?_
 obtain ⟨B, hB, h⟩ := mem_biUnion.mp hxy
 obtain ⟨hp, he⟩ := mem_filter.mp h
 obtain ⟨hx, hy⟩ := mem_product.mp hp
 exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp (hA B hB hx)).1, (mem_inter.mp (hC B hB hy)).1⟩, he⟩
set_option maxHeartbeats 4000000 in
theorem claim2_ramsey (Rd Bl : SimpleGraph α) [DecidableRel Rd.Adj] [DecidableRel Bl.Adj]
  (r0 b s r Lb T : ℕ) (hr : 0 < r) (hb : 2 ≤ b) (V : Fin r0 → Finset α)
  (hVd : ∀ i j, i ≠ j → Disjoint (V i) (V j)) (𝔅 : Finset (Finset α)) (B0 : Finset α → Finset α)
  (hlin : ∀ B ∈ 𝔅, ∀ B' ∈ 𝔅, B ≠ B' → ∀ x y, x ≠ y → x ∈ B → y ∈ B → x ∈ B' → y ∈ B' → False)
  (hB0 : ∀ B ∈ 𝔅, B0 B ⊆ B)
  (hcov : ∀ B ∈ 𝔅, ∀ x ∈ B0 B, ∀ y ∈ B0 B, x ≠ y → Rd.Adj x y ∨ Bl.Adj x y)
  (hfree : ∀ B ∈ 𝔅, ∀ X ⊆ B0 B, ¬ Bl.IsNClique (r + 1) X)
  (hnice : ∀ B ∈ 𝔅, ∀ i, s ≤ #(B0 B ∩ V i))
  (hLb : r * Lb + r * (b * s ^ 2) + ((r - 1) * (b * s) ^ 2 + r ^ 3) < r * ((b * s) ^ 2 - b * s) + r)
  (hT : b * (b - 1) * T ≤ #𝔅 * Lb) (hr0 : (20 + (b - 1)).choose 20 ≤ r0) :
  ∃ Y : Finset (Fin r0), #Y = 21 ∧ ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → T ≤ GKRS.eC Rd.Adj (V i) (V j) := by
 classical
 set Hv : SimpleGraph (Fin r0) := SimpleGraph.fromRel fun i j => T ≤ GKRS.eC Rd.Adj (V i) (V j)
  with hHv
 have hadj : ∀ i j, Hv.Adj i j → T ≤ GKRS.eC Rd.Adj (V i) (V j) := by
  intro i j h
  rw [hHv, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h' | h'
  · exact h'
  · rw [eC_symm]; exact h'
 rcases DPRamsey.ramsey Hv Hvᶜ (20 + (b - 1)) 20 (b - 1) rfl univ (by rw [card_univ, Fintype.card_fin]; exact hr0)
   (fun i _ j _ hij => by
    by_cases h : Hv.Adj i j
    · exact Or.inl h
    · exact Or.inr ((SimpleGraph.compl_adj _ _ _).mpr ⟨hij, h⟩)) with ⟨Y, -, hYc, hY⟩ | ⟨Y, -, hYc, hY⟩
 · exact ⟨Y, hYc, fun i hi j hj hij => hadj i j (hY i hi j hj hij)⟩
 · exfalso
   have hbY : #Y = b := by omega
   have hlight : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → GKRS.eC Rd.Adj (V i) (V j) < T := by
    intro i hi j hj hij
    have h := (SimpleGraph.compl_adj _ _ _).mp (hY i hi j hj hij)
    by_contra hc
    push_neg at hc
    exact h.2 ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hij, Or.inl hc⟩)
   set σ : Fin b → Fin r0 := fun i => (Y.equivFin.symm (Fin.cast hbY.symm i)).1 with hσ
   have hσY : ∀ i, σ i ∈ Y := fun i => (Y.equivFin.symm (Fin.cast hbY.symm i)).2
   have hσinj : ∀ i j, i ≠ j → σ i ≠ σ j := by
    intro i j hij e
    apply hij
    have h1 := Subtype.ext e
    exact Fin.cast_injective _ (Y.equivFin.symm.injective h1)
   have hUex : ∀ B i, ∃ U : Finset α, B ∈ 𝔅 → U ⊆ B0 B ∩ V (σ i) ∧ #U = s := by
    intro B i
    by_cases hB : B ∈ 𝔅
    · obtain ⟨U, hU, hUc⟩ := exists_subset_card_eq (hnice B hB (σ i))
      exact ⟨U, fun _ => ⟨hU, hUc⟩⟩
    · exact ⟨∅, fun h => absurd h hB⟩
   choose U hU using hUex
   have hblock : ∀ B ∈ 𝔅, Lb ≤ ∑ i, ∑ j ∈ univ.filter (· ≠ i), GKRS.eC Rd.Adj (U B i) (U B j) := by
    intro B hB
    have hUd : ∀ i j, i ≠ j → Disjoint (U B i) (U B j) := by
     intro i j hij
     exact disjoint_of_subset_left ((hU B i hB).1.trans inter_subset_right)
      (disjoint_of_subset_right ((hU B j hB).1.trans inter_subset_right) (hVd _ _ (hσinj i j hij)))
    have hsub : univ.biUnion (U B) ⊆ B0 B := by
     intro x hx
     obtain ⟨i, -, hi⟩ := mem_biUnion.mp hx
     exact (mem_inter.mp ((hU B i hB).1 hi)).1
    have h := red_between Rd Bl s r hr (U B) hUd (fun i => (hU B i hB).2)
     (fun x hx y hy hxy => hcov B hB x (hsub hx) y (hsub hy) hxy)
     (fun X hX => hfree B hB X (hX.trans hsub))
    by_contra hc
    push_neg at hc
    have : r * (∑ i, ∑ j ∈ univ.filter (· ≠ i), GKRS.eC Rd.Adj (U B i) (U B j)) + r ≤ r * Lb := by
     rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hc
    omega
   have htot : #𝔅 * Lb ≤ ∑ B ∈ 𝔅, ∑ i, ∑ j ∈ univ.filter (· ≠ i), GKRS.eC Rd.Adj (U B i) (U B j) := by
    rw [mul_comm]
    calc Lb * #𝔅 = ∑ _B ∈ 𝔅, Lb := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum hblock
   have hswap : ∑ B ∈ 𝔅, ∑ i, ∑ j ∈ univ.filter (· ≠ i), GKRS.eC Rd.Adj (U B i) (U B j) =
     ∑ i, ∑ j ∈ univ.filter (· ≠ i), ∑ B ∈ 𝔅, GKRS.eC Rd.Adj (U B i) (U B j) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
   have hpair : ∀ i, ∀ j ∈ univ.filter (· ≠ i), ∑ B ∈ 𝔅, GKRS.eC Rd.Adj (U B i) (U B j) + 1 ≤ T := by
    intro i j hj
    have hij : j ≠ i := (mem_filter.mp hj).2
    have h1 := sum_blocks_eC_le Rd.Adj 𝔅 hlin (V (σ i)) (V (σ j)) (hVd _ _ (hσinj i j hij.symm))
     (fun B => U B i) (fun B => U B j)
     (fun B hB => fun x hx => mem_inter.mpr ⟨(mem_inter.mp ((hU B i hB).1 hx)).2,
      hB0 B hB (mem_inter.mp ((hU B i hB).1 hx)).1⟩)
     (fun B hB => fun x hx => mem_inter.mpr ⟨(mem_inter.mp ((hU B j hB).1 hx)).2,
      hB0 B hB (mem_inter.mp ((hU B j hB).1 hx)).1⟩)
    have h2 := hlight (σ i) (hσY i) (σ j) (hσY j) (hσinj i j hij.symm)
    omega
   have hup : ∑ i, ∑ j ∈ univ.filter (· ≠ i), ∑ B ∈ 𝔅, GKRS.eC Rd.Adj (U B i) (U B j) + b * (b - 1) ≤
     b * (b - 1) * T := by
    have hcnt : ∀ i : Fin b, #(univ.filter (· ≠ i)) = b - 1 := by
     intro i
     rw [filter_ne' univ i, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    calc ∑ i, ∑ j ∈ univ.filter (· ≠ i), ∑ B ∈ 𝔅, GKRS.eC Rd.Adj (U B i) (U B j) + b * (b - 1)
        = ∑ i, ∑ j ∈ univ.filter (· ≠ i), (∑ B ∈ 𝔅, GKRS.eC Rd.Adj (U B i) (U B j) + 1) := by
          simp only [sum_add_distrib, sum_const, hcnt, smul_eq_mul, card_univ, Fintype.card_fin]
          ring
      _ ≤ ∑ _i : Fin b, ∑ _j ∈ univ.filter (· ≠ _i), T := sum_le_sum fun i _ => sum_le_sum (hpair i)
      _ = b * (b - 1) * T := by
          simp only [sum_const, hcnt, smul_eq_mul, card_univ, Fintype.card_fin]
          ring
   have hbpos : 0 < b * (b - 1) := Nat.mul_pos (by omega) (by omega)
   omega
end DPLemma59
namespace DPLemma59
open Finset
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 4000000 in
theorem lemma59_det (Rd Bl : SimpleGraph α) [DecidableRel Rd.Adj] [DecidableRel Bl.Adj]
  (t r0 k b s r Lb T : ℕ) (hr : 0 < r) (hb : 2 ≤ b) (V : Fin t → Finset α)
  (hVd : ∀ i j, i ≠ j → Disjoint (V i) (V j)) (Irr : Finset (Fin t × Fin t))
  (𝔅 : Finset (Finset α)) (B0 : Finset α → Finset α) (nice : Finset α → Finset (Fin t))
  (hnice : ∀ B ∈ 𝔅, ∀ i ∈ nice B, s ≤ #(B0 B ∩ V i)) (hk : ∀ B ∈ 𝔅, k ≤ #(nice B))
  (f : ℝ) (hf0 : 0 ≤ f) (hf : f * (t.choose r0) + #Irr * ((t - 2).choose (r0 - 2)) < k.choose r0)
  (h𝔅 : 0 < #𝔅)
  (hlin : ∀ B ∈ 𝔅, ∀ B' ∈ 𝔅, B ≠ B' → ∀ x y, x ≠ y → x ∈ B → y ∈ B → x ∈ B' → y ∈ B' → False)
  (hB0 : ∀ B ∈ 𝔅, B0 B ⊆ B)
  (hcov : ∀ B ∈ 𝔅, ∀ x ∈ B0 B, ∀ y ∈ B0 B, x ≠ y → Rd.Adj x y ∨ Bl.Adj x y)
  (hfree : ∀ B ∈ 𝔅, ∀ X ⊆ B0 B, ¬ Bl.IsNClique (r + 1) X)
  (hLb : r * Lb + r * (b * s ^ 2) + ((r - 1) * (b * s) ^ 2 + r ^ 3) < r * ((b * s) ^ 2 - b * s) + r)
  (hT : ((b * (b - 1) * T : ℕ) : ℝ) ≤ f * #𝔅 * Lb) (hr0 : (20 + (b - 1)).choose 20 ≤ r0) :
  ∃ Y : Finset (Fin t), #Y = 21 ∧ ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j →
   (i, j) ∉ Irr ∧ T ≤ GKRS.eC Rd.Adj (V i) (V j) := by
 classical
 obtain ⟨Q, hQc, hQreg, hQcnt⟩ := claim1 t r0 k Irr 𝔅 nice hk f hf0 hf h𝔅
 set σ : Fin r0 → Fin t := fun i => (Q.equivFin.symm (Fin.cast hQc.symm i)).1 with hσ
 have hσQ : ∀ i, σ i ∈ Q := fun i => (Q.equivFin.symm (Fin.cast hQc.symm i)).2
 have hσinj : Function.Injective σ := by
  intro i j e
  exact Fin.cast_injective _ (Q.equivFin.symm.injective (Subtype.ext e))
 set 𝔅' := 𝔅.filter fun B => Q ⊆ nice B with h𝔅'
 have hsub : ∀ B ∈ 𝔅', B ∈ 𝔅 := fun B hB => (mem_filter.mp hB).1
 have hT' : b * (b - 1) * T ≤ #𝔅' * Lb := by
  have h1 : f * #𝔅 * Lb ≤ #𝔅' * (Lb : ℝ) :=
   mul_le_mul_of_nonneg_right hQcnt (Nat.cast_nonneg _)
  have h2 : ((b * (b - 1) * T : ℕ) : ℝ) ≤ ((#𝔅' * Lb : ℕ) : ℝ) := by rw [Nat.cast_mul (#𝔅') Lb]; linarith
  exact_mod_cast h2
 obtain ⟨Y', hY'c, hY'⟩ := claim2_ramsey Rd Bl r0 b s r Lb T hr hb (fun i => V (σ i))
  (fun i j hij => hVd _ _ (fun e => hij (hσinj e))) 𝔅' B0
  (fun B hB B' hB' hne => hlin B (hsub B hB) B' (hsub B' hB') hne)
  (fun B hB => hB0 B (hsub B hB)) (fun B hB => hcov B (hsub B hB))
  (fun B hB => hfree B (hsub B hB))
  (fun B hB i => hnice B (hsub B hB) (σ i) ((mem_filter.mp hB).2 (hσQ i))) hLb hT' hr0
 refine ⟨Y'.map ⟨σ, hσinj⟩, by rw [card_map, hY'c], fun i hi j hj hij => ?_⟩
 obtain ⟨i', hi', rfl⟩ := mem_map.mp hi
 obtain ⟨j', hj', rfl⟩ := mem_map.mp hj
 have hne : i' ≠ j' := fun e => hij (by rw [e])
 exact ⟨hQreg _ (hσQ i') _ (hσQ j') hij, hY' i' hi' j' hj' hne⟩
end DPLemma59
namespace DPHoeff
open Finset MeasureTheory ProbabilityTheory
open DPChernoff in
theorem block_mgf {β : Type*} [DecidableEq β] (E : Finset β) {pt : ℝ} (hp0 : 0 < pt) (hp1 : pt ≤ 1)
  (hne : E.Nonempty) (X : Finset β → ℝ) (a b : ℝ) (hX : ∀ T ⊆ E, a ≤ X T ∧ X T ≤ b) (t : ℝ) :
  ∑ T ∈ E.powerset.filter Finset.Nonempty, wt E pt T * Real.exp (t * (X T -
    (∑ T' ∈ E.powerset.filter Finset.Nonempty, wt E pt T' * X T') / (1 - (1 - pt) ^ #E))) ≤
   (1 - (1 - pt) ^ #E) * Real.exp ((b - a) ^ 2 * t ^ 2 / 8) := by
 set A := E.powerset.filter Finset.Nonempty with hA
 set Z : ℝ := 1 - (1 - pt) ^ #E with hZ
 have hZsum : ∑ T ∈ A, wt E pt T = Z := by
  have h1 := total_wt E pt
  rw [← sum_filter_add_sum_filter_not E.powerset Finset.Nonempty] at h1
  have h2 : E.powerset.filter (fun T => ¬ T.Nonempty) = {∅} := by
   ext T
   simp only [mem_filter, mem_powerset, not_nonempty_iff_eq_empty, mem_singleton]
   exact ⟨fun h => h.2, fun h => ⟨h ▸ empty_subset _, h⟩⟩
  rw [h2, sum_singleton] at h1
  have h3 : wt E pt ∅ = (1 - pt) ^ #E := by simp [wt]
  rw [hZ]; linarith
 have hZpos : 0 < Z := by
  have hT : (1 - pt) ^ #E < 1 := by
   have h0 : 0 ≤ 1 - pt := by linarith
   have h1 : 1 - pt < 1 := by linarith
   exact pow_lt_one₀ h0 h1 (card_pos.mpr hne).ne'
  rw [hZ]; linarith
 have hw0 : ∀ T ∈ A, 0 ≤ wt E pt T / Z := fun T _ => div_nonneg (wt_nonneg hp0.le hp1 T) hZpos.le
 have hw1 : ∑ T ∈ A, wt E pt T / Z = 1 := by rw [← sum_div, hZsum, div_self hZpos.ne']
 have h := fin_hoeffding_set A (fun T => wt E pt T / Z) hw0 hw1 X a b
  (fun T hT => hX T (mem_powerset.mp (mem_filter.mp hT).1)) t
 have hmean : ∑ y ∈ A, wt E pt y / Z * X y = (∑ T' ∈ A, wt E pt T' * X T') / Z := by
  rw [sum_div]; refine sum_congr rfl fun y _ => by ring
 rw [hmean] at h
 have : ∑ T ∈ A, wt E pt T * Real.exp (t * (X T - (∑ T' ∈ A, wt E pt T' * X T') / Z)) =
   Z * ∑ T ∈ A, wt E pt T / Z * Real.exp (t * (X T - (∑ T' ∈ A, wt E pt T' * X T') / Z)) := by
  rw [mul_sum]; refine sum_congr rfl fun T _ => by field_simp
 rw [this]
 exact mul_le_mul_of_nonneg_left h hZpos.le
end DPHoeff
namespace DPCouple
open Finset DPChernoff
variable {β : Type*} [DecidableEq β] {ι : Type*} [DecidableEq ι]
noncomputable def bmean (E : Finset β) (pt : ℝ) (X : Finset β → ℝ) : ℝ :=
 (∑ T' ∈ E.powerset.filter Finset.Nonempty, wt E pt T' * X T') / (1 - (1 - pt) ^ #E)
set_option maxHeartbeats 2000000 in
theorem full_mgf (I : Finset ι) (E : ι → Finset β)
  (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (E i) (E j)) (c : ℕ) (hc : ∀ i ∈ I, #(E i) = c)
  (hc0 : 0 < c) {pt : ℝ} (hp0 : 0 < pt) (hp1 : pt ≤ 1) (𝒮 : Finset ι) (h𝒮 : 𝒮 ⊆ I)
  (X : ι → Finset β → ℝ) (a b : ι → ℝ) (hX : ∀ i ∈ 𝒮, ∀ T ⊆ E i, a i ≤ X i T ∧ X i T ≤ b i)
  (t : ℝ) :
  ∑ T ∈ Full I E 𝒮, wt (I.biUnion E) pt T *
    Real.exp (t * ∑ i ∈ 𝒮, (X i (T ∩ E i) - bmean (E i) pt (X i))) ≤
   wt I (1 - (1 - pt) ^ c) 𝒮 * Real.exp (t ^ 2 * ∑ i ∈ 𝒮, (b i - a i) ^ 2 / 8) := by
 classical
 set U := I.biUnion E
 have hEU : ∀ i ∈ I, E i ⊆ U := fun i hi => subset_biUnion_of_mem E hi
 set f : ι → Finset β → ℝ := fun i T => if i ∈ 𝒮 then
   (if T.Nonempty then Real.exp (t * (X i T - bmean (E i) pt (X i))) else 0)
  else (if T.Nonempty then 0 else 1) with hf
 have h1 := DPKLR.wt_prod_blocks pt E f I U hEU hdisj
 have hL : ∑ T ∈ Full I E 𝒮, wt U pt T *
    Real.exp (t * ∑ i ∈ 𝒮, (X i (T ∩ E i) - bmean (E i) pt (X i))) =
   ∑ S ∈ U.powerset, wt U pt S * ∏ i ∈ I, f i (S ∩ E i) := by
  unfold Full
  rw [sum_filter]
  refine sum_congr rfl fun S _ => ?_
  split_ifs with hS
  · congr 1
    rw [mul_sum, Real.exp_sum, ← prod_sdiff h𝒮]
    have e1 : ∏ i ∈ I \ 𝒮, f i (S ∩ E i) = 1 := by
     refine prod_eq_one fun i hi => ?_
     obtain ⟨hiI, hi𝒮⟩ := mem_sdiff.mp hi
     have : ¬ (S ∩ E i).Nonempty := fun h => hi𝒮 ((hS i hiI).mp h)
     simp only [hf, if_neg hi𝒮, if_neg this]
    rw [e1, one_mul]
    refine prod_congr rfl fun i hi => ?_
    have : (S ∩ E i).Nonempty := (hS i (h𝒮 hi)).mpr hi
    simp only [hf, if_pos hi, if_pos this]
  · simp only [not_forall] at hS
    obtain ⟨i, hiI, hi⟩ := hS
    have h0 : f i (S ∩ E i) = 0 := by
     simp only [hf]
     by_cases h𝒮i : i ∈ 𝒮
     · have : ¬ (S ∩ E i).Nonempty := by tauto
       simp [h𝒮i, this]
     · have : (S ∩ E i).Nonempty := by tauto
       simp [h𝒮i, this]
    rw [prod_eq_zero hiI h0, mul_zero]
 rw [hL, h1, ← prod_sdiff h𝒮]
 have hZ : 1 - (1 - (1 - pt) ^ c) = (1 - pt) ^ c := by ring
 have hout : ∏ i ∈ I \ 𝒮, ∑ T ∈ (E i).powerset, wt (E i) pt T * f i T = ((1 - pt) ^ c) ^ #(I \ 𝒮) := by
  rw [← prod_const]
  refine prod_congr rfl fun i hi => ?_
  obtain ⟨hiI, hi𝒮⟩ := mem_sdiff.mp hi
  have : ∑ T ∈ (E i).powerset, wt (E i) pt T * f i T = wt (E i) pt ∅ := by
   rw [← sum_filter_add_sum_filter_not (E i).powerset Finset.Nonempty]
   have e1 : ∑ T ∈ (E i).powerset.filter Finset.Nonempty, wt (E i) pt T * f i T = 0 := by
    refine sum_eq_zero fun T hT => ?_
    simp [hf, hi𝒮, (mem_filter.mp hT).2]
   have e2 : (E i).powerset.filter (fun T => ¬ T.Nonempty) = {∅} := by
    ext T
    simp only [mem_filter, mem_powerset, not_nonempty_iff_eq_empty, mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ empty_subset _, h⟩⟩
   rw [e1, e2, sum_singleton]
   simp [hf, hi𝒮]
  rw [this]
  simp [wt, hc i hiI]
 have hin : ∏ i ∈ 𝒮, ∑ T ∈ (E i).powerset, wt (E i) pt T * f i T ≤
   ∏ i ∈ 𝒮, ((1 - (1 - pt) ^ c) * Real.exp ((b i - a i) ^ 2 * t ^ 2 / 8)) := by
  refine prod_le_prod (fun i hi => ?_) (fun i hi => ?_)
  · refine sum_nonneg fun T _ => mul_nonneg (wt_nonneg hp0.le hp1 T) ?_
    simp only [hf, if_pos hi]
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  · have hne : (E i).Nonempty := by rw [← card_pos, hc i (h𝒮 hi)]; exact hc0
    have hb := DPHoeff.block_mgf (E i) hp0 hp1 hne (X i) (a i) (b i) (hX i hi) t
    rw [hc i (h𝒮 hi)] at hb
    have : ∑ T ∈ (E i).powerset, wt (E i) pt T * f i T =
      ∑ T ∈ (E i).powerset.filter Finset.Nonempty, wt (E i) pt T *
       Real.exp (t * (X i T - bmean (E i) pt (X i))) := by
     rw [sum_filter]
     refine sum_congr rfl fun T _ => ?_
     simp only [hf, if_pos hi]
     split_ifs <;> simp
    rw [this]
    unfold bmean
    rw [hc i (h𝒮 hi)]
    exact hb
 have hpos : 0 ≤ ((1 - pt) ^ c) ^ #(I \ 𝒮) := by
  have : 0 ≤ 1 - pt := by linarith
  positivity
 rw [hout, mul_comm]
 calc (∏ i ∈ 𝒮, ∑ T ∈ (E i).powerset, wt (E i) pt T * f i T) * ((1 - pt) ^ c) ^ #(I \ 𝒮)
     ≤ (∏ i ∈ 𝒮, ((1 - (1 - pt) ^ c) * Real.exp ((b i - a i) ^ 2 * t ^ 2 / 8))) *
         ((1 - pt) ^ c) ^ #(I \ 𝒮) := mul_le_mul_of_nonneg_right hin hpos
   _ = wt I (1 - (1 - pt) ^ c) 𝒮 * Real.exp (t ^ 2 * ∑ i ∈ 𝒮, (b i - a i) ^ 2 / 8) := by
     rw [prod_mul_distrib, prod_const, ← Real.exp_sum, wt, hZ]
     have : ∑ i ∈ 𝒮, (b i - a i) ^ 2 * t ^ 2 / 8 = t ^ 2 * ∑ i ∈ 𝒮, (b i - a i) ^ 2 / 8 := by
       rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
     rw [this]
     ring
theorem full_tail (I : Finset ι) (E : ι → Finset β)
  (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (E i) (E j)) (c : ℕ) (hc : ∀ i ∈ I, #(E i) = c)
  (hc0 : 0 < c) {pt : ℝ} (hp0 : 0 < pt) (hp1 : pt ≤ 1) (𝒮 : Finset ι) (h𝒮 : 𝒮 ⊆ I)
  (X : ι → Finset β → ℝ) (a b : ι → ℝ) (hX : ∀ i ∈ 𝒮, ∀ T ⊆ E i, a i ≤ X i T ∧ X i T ≤ b i)
  (t : ℝ) (ht : 0 ≤ t) (lam : ℝ) :
  ∑ T ∈ (Full I E 𝒮).filter (fun T => lam ≤ ∑ i ∈ 𝒮, (X i (T ∩ E i) - bmean (E i) pt (X i))),
    wt (I.biUnion E) pt T ≤
   wt I (1 - (1 - pt) ^ c) 𝒮 * Real.exp (-(t * lam) + t ^ 2 * ∑ i ∈ 𝒮, (b i - a i) ^ 2 / 8) := by
 have hm := full_mgf I E hdisj c hc hc0 hp0 hp1 𝒮 h𝒮 X a b hX t
 set Y : Finset β → ℝ := fun T => ∑ i ∈ 𝒮, (X i (T ∩ E i) - bmean (E i) pt (X i)) with hY
 calc ∑ T ∈ (Full I E 𝒮).filter (fun T => lam ≤ Y T), wt (I.biUnion E) pt T
     ≤ ∑ T ∈ (Full I E 𝒮).filter (fun T => lam ≤ Y T),
         wt (I.biUnion E) pt T * Real.exp (t * Y T) * Real.exp (-(t * lam)) := by
       refine sum_le_sum fun T hT => ?_
       have hl := (mem_filter.mp hT).2
       have h1 : 1 ≤ Real.exp (t * Y T) * Real.exp (-(t * lam)) := by
         rw [← Real.exp_add]
         exact Real.one_le_exp (by nlinarith)
       have h2 := wt_nonneg hp0.le hp1 (E := I.biUnion E) T
       nlinarith
   _ ≤ ∑ T ∈ Full I E 𝒮, wt (I.biUnion E) pt T * Real.exp (t * Y T) * Real.exp (-(t * lam)) := by
       refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T _ _ => ?_
       have h2 := wt_nonneg hp0.le hp1 (E := I.biUnion E) T
       positivity
   _ = (∑ T ∈ Full I E 𝒮, wt (I.biUnion E) pt T * Real.exp (t * Y T)) * Real.exp (-(t * lam)) := by
       rw [sum_mul]
   _ ≤ (wt I (1 - (1 - pt) ^ c) 𝒮 * Real.exp (t ^ 2 * ∑ i ∈ 𝒮, (b i - a i) ^ 2 / 8)) *
         Real.exp (-(t * lam)) := mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
   _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf
end DPCouple
namespace DPCouple
open Finset DPChernoff
variable {β : Type*} [DecidableEq β] {ι : Type*} [DecidableEq ι]
lemma marg (E : Finset β) (p : ℝ) (e : β) (he : e ∈ E) :
  ∑ S ∈ E.powerset, wt E p S * (if e ∈ S then (1 : ℝ) else 0) = p := by
 have h1 := mgf E {e} (singleton_subset_iff.mpr he) p 0
 have h2 := total_wt E p
 have h3 : ∀ S : Finset β, (0 : ℝ) ^ #(S ∩ {e}) = 1 - (if e ∈ S then (1 : ℝ) else 0) := by
  intro S
  by_cases h : e ∈ S
  · have hs : S ∩ {e} = {e} := by
     ext x
     constructor
     · intro hx; exact (mem_inter.mp hx).2
     · intro hx
       rw [mem_singleton] at hx
       subst hx
       exact mem_inter.mpr ⟨h, mem_singleton_self _⟩
    rw [hs, card_singleton, if_pos h]; norm_num
  · have hs : S ∩ {e} = ∅ := by
     ext x
     constructor
     · intro hx
       obtain ⟨hxS, hxe⟩ := mem_inter.mp hx
       rw [mem_singleton] at hxe
       subst hxe
       exact absurd hxS h
     · intro hx; simp at hx
    rw [hs, card_empty, if_neg h]; norm_num
 have h4 : ∑ S ∈ E.powerset, wt E p S * (0 : ℝ) ^ #(S ∩ {e}) = ∑ S ∈ E.powerset, wt E p S -
   ∑ S ∈ E.powerset, wt E p S * (if e ∈ S then (1 : ℝ) else 0) := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [h3]; ring
 rw [h4, h2, card_singleton, pow_one] at h1
 linarith
theorem exp_card (E Q : Finset β) (hQ : Q ⊆ E) (p : ℝ) :
  ∑ S ∈ E.powerset, wt E p S * (#(S ∩ Q) : ℝ) = p * #Q := by
 have hc : ∀ S : Finset β, (#(S ∩ Q) : ℝ) = ∑ e ∈ Q, (if e ∈ S then (1 : ℝ) else 0) := by
  intro S
  rw [sum_boole]
  congr 2
  ext e; simp only [mem_inter, mem_filter]; tauto
 simp_rw [hc, mul_sum]
 rw [sum_comm]
 rw [sum_congr rfl fun e he => marg E p e (hQ he), sum_const, nsmul_eq_mul]
 ring
theorem bmean_card (E F : Finset β) (hF : F ⊆ E) (pt : ℝ) :
  bmean E pt (fun T => (#(T ∩ F) : ℝ)) = pt * #F / (1 - (1 - pt) ^ #E) := by
 unfold bmean
 congr 1
 rw [← exp_card E F hF pt, ← sum_filter_add_sum_filter_not E.powerset Finset.Nonempty]
 have : ∑ T ∈ E.powerset.filter (fun T => ¬ T.Nonempty), wt E pt T * (#(T ∩ F) : ℝ) = 0 := by
  refine sum_eq_zero fun T hT => ?_
  have : T = ∅ := not_nonempty_iff_eq_empty.mp (mem_filter.mp hT).2
  simp [this]
 rw [this, add_zero]
set_option maxHeartbeats 2000000 in
theorem claim3_upper (I : Finset ι) (E : ι → Finset β)
  (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (E i) (E j)) (c : ℕ) (hc : ∀ i ∈ I, #(E i) = c)
  (hc0 : 0 < c) {pt : ℝ} (hp0 : 0 < pt) (hp1 : pt ≤ 1) (𝒮 : Finset ι) (h𝒮 : 𝒮 ⊆ I)
  (F : Finset β) (hF : F ⊆ 𝒮.biUnion E) (t : ℝ) (ht : 0 ≤ t) (lam : ℝ) :
  ∑ T ∈ (Full I E 𝒮).filter
    (fun T => pt * #F / (1 - (1 - pt) ^ c) + lam ≤ #(T ∩ F)), wt (I.biUnion E) pt T ≤
   wt I (1 - (1 - pt) ^ c) 𝒮 * Real.exp (-(t * lam) + t ^ 2 * (c * #F) / 8) := by
 set X : ι → Finset β → ℝ := fun i T => (#(T ∩ (E i ∩ F)) : ℝ) with hX
 have hmean : ∀ i ∈ 𝒮, bmean (E i) pt (X i) = pt * #(E i ∩ F) / (1 - (1 - pt) ^ c) := by
  intro i hi
  rw [hX, bmean_card (E i) (E i ∩ F) inter_subset_left pt, hc i (h𝒮 hi)]
 have hsumF : ∑ i ∈ 𝒮, (#(E i ∩ F) : ℝ) = #F := by
  have := card_split I E hdisj 𝒮 h𝒮 F hF F
  rw [inter_self] at this
  have e : ∀ i, F ∩ E i ∩ F = E i ∩ F := fun i => by ext e; simp only [mem_inter]; tauto
  simp_rw [e] at this
  exact_mod_cast this
 have hsumT : ∀ T, ∑ i ∈ 𝒮, X i (T ∩ E i) = #(T ∩ F) := by
  intro T
  have e : ∀ i, T ∩ E i ∩ (E i ∩ F) = T ∩ E i ∩ F := fun i => by
   ext x; simp only [mem_inter]; tauto
  simp only [hX, e]
  exact_mod_cast card_split I E hdisj 𝒮 h𝒮 F hF T
 have hY : ∀ T, ∑ i ∈ 𝒮, (X i (T ∩ E i) - bmean (E i) pt (X i)) =
   #(T ∩ F) - pt * #F / (1 - (1 - pt) ^ c) := by
  intro T
  rw [sum_sub_distrib, hsumT, sum_congr rfl hmean, ← sum_div, ← mul_sum, hsumF]
 have hb := full_tail I E hdisj c hc hc0 hp0 hp1 𝒮 h𝒮 X (fun _ => 0) (fun i => (#(E i ∩ F) : ℝ))
  (fun i hi T hT => ⟨Nat.cast_nonneg _, by
   simp only [hX]; exact_mod_cast card_le_card inter_subset_right⟩) t ht lam
 have hfilt : (Full I E 𝒮).filter (fun T => pt * #F / (1 - (1 - pt) ^ c) + lam ≤ #(T ∩ F)) =
   (Full I E 𝒮).filter (fun T => lam ≤ ∑ i ∈ 𝒮, (X i (T ∩ E i) - bmean (E i) pt (X i))) := by
  refine filter_congr fun T _ => ?_
  rw [hY]; constructor <;> intro h <;> linarith
 rw [hfilt]
 refine hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ?_)
 · have h1 : ∑ i ∈ 𝒮, ((#(E i ∩ F) : ℝ) - 0) ^ 2 / 8 ≤ (c : ℝ) * #F / 8 := by
    rw [← hsumF, mul_sum, sum_div]
    refine sum_le_sum fun i hi => ?_
    have h2 : (#(E i ∩ F) : ℝ) ≤ c := by
     rw [← hc i (h𝒮 hi)]; exact_mod_cast card_le_card inter_subset_left
    have h3 : (0 : ℝ) ≤ #(E i ∩ F) := Nat.cast_nonneg _
    have h4 : ((#(E i ∩ F) : ℝ) - 0) ^ 2 ≤ c * #(E i ∩ F) := by nlinarith
    linarith
   have : t ^ 2 * ∑ i ∈ 𝒮, ((#(E i ∩ F) : ℝ) - 0) ^ 2 / 8 ≤ t ^ 2 * ((c : ℝ) * #F / 8) :=
    mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
   linarith
 · exact wt_nonneg (by have := pow_le_one₀ (by linarith : (0:ℝ) ≤ 1 - pt) (by linarith : 1 - pt ≤ 1) (n := c); linarith)
    (by have := pow_nonneg (by linarith : (0:ℝ) ≤ 1 - pt) c; linarith) 𝒮
end DPCouple
namespace DPCouple
open Finset DPChernoff
variable {β : Type*} [DecidableEq β] {ι : Type*} [DecidableEq ι]
set_option maxHeartbeats 2000000 in
theorem claim3_lower (I : Finset ι) (E : ι → Finset β)
  (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (E i) (E j)) (c : ℕ) (hc : ∀ i ∈ I, #(E i) = c)
  (hc0 : 0 < c) {pt : ℝ} (hp0 : 0 < pt) (hp1 : pt ≤ 1) (𝒮 : Finset ι) (h𝒮 : 𝒮 ⊆ I)
  (F : Finset β) (hF : F ⊆ 𝒮.biUnion E) (t : ℝ) (ht : 0 ≤ t) (lam : ℝ) :
  ∑ T ∈ (Full I E 𝒮).filter
    (fun T => (#(T ∩ F) : ℝ) + lam ≤ pt * #F / (1 - (1 - pt) ^ c)), wt (I.biUnion E) pt T ≤
   wt I (1 - (1 - pt) ^ c) 𝒮 * Real.exp (-(t * lam) + t ^ 2 * (c * #F) / 8) := by
 set X : ι → Finset β → ℝ := fun i T => -(#(T ∩ (E i ∩ F)) : ℝ) with hX
 have hmean : ∀ i ∈ 𝒮, bmean (E i) pt (X i) = -(pt * #(E i ∩ F) / (1 - (1 - pt) ^ c)) := by
  intro i hi
  have h0 := bmean_card (E i) (E i ∩ F) inter_subset_left pt
  rw [hc i (h𝒮 hi)] at h0
  rw [← h0, hX]
  unfold bmean
  simp only [mul_neg, sum_neg_distrib, neg_div]
 have hsumF : ∑ i ∈ 𝒮, (#(E i ∩ F) : ℝ) = #F := by
  have := card_split I E hdisj 𝒮 h𝒮 F hF F
  rw [inter_self] at this
  have e : ∀ i, F ∩ E i ∩ F = E i ∩ F := fun i => by ext e; simp only [mem_inter]; tauto
  simp_rw [e] at this
  exact_mod_cast this
 have hsumT : ∀ T, ∑ i ∈ 𝒮, X i (T ∩ E i) = -(#(T ∩ F) : ℝ) := by
  intro T
  have e : ∀ i, T ∩ E i ∩ (E i ∩ F) = T ∩ E i ∩ F := fun i => by
   ext x; simp only [mem_inter]; tauto
  simp only [hX, e, sum_neg_distrib]
  rw [neg_inj]
  exact_mod_cast card_split I E hdisj 𝒮 h𝒮 F hF T
 have hY : ∀ T, ∑ i ∈ 𝒮, (X i (T ∩ E i) - bmean (E i) pt (X i)) =
   pt * #F / (1 - (1 - pt) ^ c) - #(T ∩ F) := by
  intro T
  rw [sum_sub_distrib, hsumT, sum_congr rfl hmean, sum_neg_distrib, ← sum_div, ← mul_sum, hsumF]
  ring
 have hb := full_tail I E hdisj c hc hc0 hp0 hp1 𝒮 h𝒮 X (fun i => -(#(E i ∩ F) : ℝ)) (fun _ => 0)
  (fun i hi T hT => ⟨by
   simp only [hX, neg_le_neg_iff]; exact_mod_cast card_le_card inter_subset_right, by
   simp only [hX, Left.neg_nonpos_iff]; exact Nat.cast_nonneg _⟩) t ht lam
 have hfilt : (Full I E 𝒮).filter (fun T => (#(T ∩ F) : ℝ) + lam ≤ pt * #F / (1 - (1 - pt) ^ c)) =
   (Full I E 𝒮).filter (fun T => lam ≤ ∑ i ∈ 𝒮, (X i (T ∩ E i) - bmean (E i) pt (X i))) := by
  refine filter_congr fun T _ => ?_
  rw [hY]; constructor <;> intro h <;> linarith
 rw [hfilt]
 refine hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ?_)
 · have h1 : ∑ i ∈ 𝒮, ((0 : ℝ) - -(#(E i ∩ F) : ℝ)) ^ 2 / 8 ≤ (c : ℝ) * #F / 8 := by
    rw [← hsumF, mul_sum, sum_div]
    refine sum_le_sum fun i hi => ?_
    have h2 : (#(E i ∩ F) : ℝ) ≤ c := by
     rw [← hc i (h𝒮 hi)]; exact_mod_cast card_le_card inter_subset_left
    have h3 : (0 : ℝ) ≤ #(E i ∩ F) := Nat.cast_nonneg _
    have h4 : ((0 : ℝ) - -(#(E i ∩ F) : ℝ)) ^ 2 ≤ c * #(E i ∩ F) := by nlinarith
    linarith
   have : t ^ 2 * ∑ i ∈ 𝒮, ((0 : ℝ) - -(#(E i ∩ F) : ℝ)) ^ 2 / 8 ≤ t ^ 2 * ((c : ℝ) * #F / 8) :=
    mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
   linarith
 · exact wt_nonneg (by have := pow_le_one₀ (by linarith : (0:ℝ) ≤ 1 - pt) (by linarith : 1 - pt ≤ 1) (n := c); linarith)
    (by have := pow_nonneg (by linarith : (0:ℝ) ≤ 1 - pt) c; linarith) 𝒮
end DPCouple
namespace DPKLR
open Finset DPEnergy
variable {N : ℕ}
set_option maxHeartbeats 2000000 in
open Classical in
theorem reg_transfer (Rs St : Finset (Sym2 (Fin N))) (U W : Finset (Fin N)) (hUW : Disjoint U W)
  {ε p κ ν γ γ' : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hκ : 0 < κ) (hp : 0 < p) (hν0 : 0 ≤ ν)
  (hν1 : ν ≤ 1) (hνε : ν ≤ ε) (hγ' : γ' ≤ 1 / 2) (hU : 0 < #U) (hW : 0 < #W)
  (hreg : Reg (gS Rs) ε p U W) (hden : γ * p ≤ ((gS Rs).edgeDensity U W : ℝ))
  (hup : ∀ U' ⊆ U, ∀ W' ⊆ W, ε * #U ≤ #U' → ε * #W ≤ #W' →
   (cnt Rs U' W' : ℝ) ≤ (1 + γ') * p * (#U' * #W'))
  (h3 : ∀ U' ⊆ U, ∀ W' ⊆ W, ε * #U ≤ #U' → ε * #W ≤ #W' →
   |(cnt St U' W' : ℝ) - κ * cnt Rs U' W'| ≤ ν * κ * cnt Rs U' W') :
  Reg (gS St) (4 * ε) (κ * p) U W ∧ (1 - ν) * γ * (κ * p) ≤ ((gS St).edgeDensity U W : ℝ) := by
 have hdisj : ∀ U' ⊆ U, ∀ W' ⊆ W, Disjoint U' W' := fun U' hU' W' hW' =>
  disjoint_of_subset_left hU' (disjoint_of_subset_right hW' hUW)
 have key : ∀ U' ⊆ U, ∀ W' ⊆ W, ε * #U ≤ #U' → ε * #W ≤ #W' →
   |((gS St).edgeDensity U' W' : ℝ) - κ * (gS Rs).edgeDensity U' W'| ≤ ν * κ * ((1 + γ') * p) := by
  intro U' hU' W' hW' h1 h2
  have hpos : (0 : ℝ) < #U' * #W' := by
   have a1 : (0 : ℝ) < #U' := lt_of_lt_of_le (by positivity) h1
   have a2 : (0 : ℝ) < #W' := lt_of_lt_of_le (by positivity) h2
   positivity
  rw [dens_gS St U' W' (hdisj U' hU' W' hW'), dens_gS Rs U' W' (hdisj U' hU' W' hW')]
  have e1 := h3 U' hU' W' hW' h1 h2
  have e2 := hup U' hU' W' hW' h1 h2
  have e3 : (cnt St U' W' : ℝ) / (#U' * #W') - κ * ((cnt Rs U' W' : ℝ) / (#U' * #W')) =
    ((cnt St U' W' : ℝ) - κ * cnt Rs U' W') / (#U' * #W') := by ring
  rw [e3, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have e4 : ν * κ * (cnt Rs U' W' : ℝ) ≤ ν * κ * ((1 + γ') * p * (#U' * #W')) :=
   mul_le_mul_of_nonneg_left e2 (by positivity)
  nlinarith
 have hUs : ε * #U ≤ (#U : ℝ) := by
  have : (0 : ℝ) ≤ #U := Nat.cast_nonneg _
  nlinarith
 have hWs : ε * #W ≤ (#W : ℝ) := by
  have : (0 : ℝ) ≤ #W := Nat.cast_nonneg _
  nlinarith
 have kUW := key U subset_rfl W subset_rfl hUs hWs
 refine ⟨?_, ?_⟩
 · rintro ⟨U', hU', W', hW', h1, h2, h3'⟩
   have hU1 : ε * #U ≤ #U' := le_trans (by nlinarith [(Nat.cast_nonneg #U : (0 : ℝ) ≤ #U)]) h1
   have hW1 : ε * #W ≤ #W' := le_trans (by nlinarith [(Nat.cast_nonneg #W : (0 : ℝ) ≤ #W)]) h2
   have k1 := key U' hU' W' hW' hU1 hW1
   have hr : |((gS Rs).edgeDensity U' W' : ℝ) - (gS Rs).edgeDensity U W| < ε * p := by
    by_contra hc
    push_neg at hc
    exact hreg ⟨U', hU', W', hW', hU1, hW1, hc⟩
   have k2 : κ * |((gS Rs).edgeDensity U' W' : ℝ) - (gS Rs).edgeDensity U W| < κ * (ε * p) :=
    mul_lt_mul_of_pos_left hr hκ
   rw [← abs_of_pos hκ, ← abs_mul, abs_of_pos hκ] at k2
   have tri : |((gS St).edgeDensity U' W' : ℝ) - (gS St).edgeDensity U W| ≤
     |((gS St).edgeDensity U' W' : ℝ) - κ * (gS Rs).edgeDensity U' W'| +
     |κ * (((gS Rs).edgeDensity U' W' : ℝ) - (gS Rs).edgeDensity U W)| +
     |((gS St).edgeDensity U W : ℝ) - κ * (gS Rs).edgeDensity U W| := by
    have := abs_sub_le ((gS St).edgeDensity U' W' : ℝ) (κ * (gS Rs).edgeDensity U' W')
     ((gS St).edgeDensity U W)
    have h' := abs_sub_le (κ * ((gS Rs).edgeDensity U' W' : ℝ)) (κ * (gS Rs).edgeDensity U W)
     ((gS St).edgeDensity U W)
    have e : κ * ((gS Rs).edgeDensity U' W' : ℝ) - κ * (gS Rs).edgeDensity U W =
      κ * (((gS Rs).edgeDensity U' W' : ℝ) - (gS Rs).edgeDensity U W) := by ring
    rw [e] at h'
    rw [abs_sub_comm (κ * ((gS Rs).edgeDensity U W : ℝ))] at h'
    linarith
   have hb : ν * κ * ((1 + γ') * p) ≤ ε * κ * (3 / 2 * p) := by
    have a1 : ν * κ ≤ ε * κ := mul_le_mul_of_nonneg_right hνε hκ.le
    have a2 : (1 + γ') * p ≤ 3 / 2 * p := by nlinarith
    have a3 : 0 ≤ (1 + γ') * p := by
     by_cases hg : 0 ≤ 1 + γ'
     · positivity
     · exfalso
       have : ν * κ * ((1 + γ') * p) ≤ 0 := by
        have : (1 + γ') * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
       linarith [abs_nonneg (((gS St).edgeDensity U W : ℝ) - κ * (gS Rs).edgeDensity U W), kUW,
        abs_nonneg (((gS St).edgeDensity U' W' : ℝ) - κ * (gS Rs).edgeDensity U' W'), k1, h3',
        k2, tri, abs_nonneg (κ * (((gS Rs).edgeDensity U' W' : ℝ) - (gS Rs).edgeDensity U W))]
    calc ν * κ * ((1 + γ') * p) ≤ ε * κ * ((1 + γ') * p) :=
          mul_le_mul_of_nonneg_right a1 a3
      _ ≤ ε * κ * (3 / 2 * p) := mul_le_mul_of_nonneg_left a2 (by positivity)
   nlinarith
 · have e := (abs_le.mp kUW).1
   rw [dens_gS St U W hUW] at e ⊢
   rw [dens_gS Rs U W hUW] at e hden
   have hpos : (0 : ℝ) < #U * #W := by
    have a1 : (0 : ℝ) < #U := by exact_mod_cast hU
    have a2 : (0 : ℝ) < #W := by exact_mod_cast hW
    positivity
   have e3 := h3 U subset_rfl W subset_rfl hUs hWs
   have e5 : (1 - ν) * κ * (cnt Rs U W : ℝ) ≤ cnt St U W := by
    have := (abs_le.mp e3).1; nlinarith
   have e6 : (1 - ν) * κ * ((cnt Rs U W : ℝ) / (#U * #W)) ≤ (cnt St U W : ℝ) / (#U * #W) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right e5 hpos.le
   have h1ν : 0 ≤ 1 - ν := by linarith
   have h1νκ : 0 ≤ (1 - ν) * κ := mul_nonneg h1ν hκ.le
   have e7 : (1 - ν) * κ * (γ * p) ≤ (1 - ν) * κ * ((cnt Rs U W : ℝ) / (#U * #W)) :=
    mul_le_mul_of_nonneg_left hden h1νκ
   nlinarith
end DPKLR
namespace DPCouple
open Finset DPChernoff
variable {β : Type*} [DecidableEq β] {ι : Type*} [DecidableEq ι]
set_option maxHeartbeats 2000000 in
theorem transfer_tail (I : Finset ι) (E : ι → Finset β)
  (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (E i) (E j)) (c : ℕ) (hc : ∀ i ∈ I, #(E i) = c)
  (hc0 : 0 < c) {pt : ℝ} (hp0 : 0 < pt) (hp1 : pt ≤ 1) (𝒮 : Finset ι) (h𝒮 : 𝒮 ⊆ I)
  (F : Finset β) (hF : F ⊆ 𝒮.biUnion E) {ν : ℝ} (hν : 0 ≤ ν) :
  ∑ T ∈ (Full I E 𝒮).filter (fun T => ν * (pt / (1 - (1 - pt) ^ c)) * #F <
    |(#(T ∩ F) : ℝ) - pt / (1 - (1 - pt) ^ c) * #F|), wt (I.biUnion E) pt T ≤
   2 * wt I (1 - (1 - pt) ^ c) 𝒮 *
    Real.exp (-(2 * ν ^ 2 * (pt / (1 - (1 - pt) ^ c)) ^ 2 * #F / c)) := by
 set κ : ℝ := pt / (1 - (1 - pt) ^ c) with hκ
 have hZpos : 0 < 1 - (1 - pt) ^ c := by
  have : (1 - pt) ^ c < 1 := pow_lt_one₀ (by linarith) (by linarith) hc0.ne'
  linarith
 have hκ0 : 0 ≤ κ := div_nonneg hp0.le hZpos.le
 have hcR : (0 : ℝ) < c := by exact_mod_cast hc0
 set t : ℝ := 4 * ν * κ / c with ht
 have ht0 : 0 ≤ t := by positivity
 set lam : ℝ := ν * κ * #F with hlam
 have hexp : -(t * lam) + t ^ 2 * (c * #F) / 8 = -(2 * ν ^ 2 * κ ^ 2 * #F / c) := by
  rw [ht, hlam]; field_simp; ring
 have hU := claim3_upper I E hdisj c hc hc0 hp0 hp1 𝒮 h𝒮 F hF t ht0 lam
 have hL := claim3_lower I E hdisj c hc hc0 hp0 hp1 𝒮 h𝒮 F hF t ht0 lam
 rw [hexp] at hU hL
 have hκdef : pt * #F / (1 - (1 - pt) ^ c) = κ * #F := by rw [hκ]; ring
 rw [hκdef] at hU hL
 have hsub : (Full I E 𝒮).filter (fun T => ν * κ * #F < |(#(T ∩ F) : ℝ) - κ * #F|) ⊆
   (Full I E 𝒮).filter (fun T => κ * #F + lam ≤ #(T ∩ F)) ∪
    (Full I E 𝒮).filter (fun T => (#(T ∩ F) : ℝ) + lam ≤ κ * #F) := by
  intro T hT
  obtain ⟨hTF, hab⟩ := mem_filter.mp hT
  rcases le_or_gt 0 ((#(T ∩ F) : ℝ) - κ * #F) with h | h
  · rw [abs_of_nonneg h] at hab
    exact mem_union_left _ (mem_filter.mpr ⟨hTF, by rw [hlam]; linarith⟩)
  · rw [abs_of_neg h] at hab
    exact mem_union_right _ (mem_filter.mpr ⟨hTF, by rw [hlam]; linarith⟩)
 have hw : ∀ T, 0 ≤ wt (I.biUnion E) pt T := wt_nonneg hp0.le hp1
 calc ∑ T ∈ (Full I E 𝒮).filter (fun T => ν * κ * #F < |(#(T ∩ F) : ℝ) - κ * #F|),
       wt (I.biUnion E) pt T
     ≤ ∑ T ∈ (Full I E 𝒮).filter (fun T => κ * #F + lam ≤ #(T ∩ F)) ∪
         (Full I E 𝒮).filter (fun T => (#(T ∩ F) : ℝ) + lam ≤ κ * #F), wt (I.biUnion E) pt T :=
       sum_le_sum_of_subset_of_nonneg hsub fun T _ _ => hw T
   _ ≤ ∑ T ∈ (Full I E 𝒮).filter (fun T => κ * #F + lam ≤ #(T ∩ F)), wt (I.biUnion E) pt T +
         ∑ T ∈ (Full I E 𝒮).filter (fun T => (#(T ∩ F) : ℝ) + lam ≤ κ * #F), wt (I.biUnion E) pt T :=
       by
         have h := sum_union_inter (s₁ := (Full I E 𝒮).filter (fun T => κ * #F + lam ≤ #(T ∩ F)))
           (s₂ := (Full I E 𝒮).filter (fun T => (#(T ∩ F) : ℝ) + lam ≤ κ * #F))
           (f := fun T => wt (I.biUnion E) pt T)
         have h0 : 0 ≤ ∑ T ∈ (Full I E 𝒮).filter (fun T => κ * #F + lam ≤ #(T ∩ F)) ∩
             (Full I E 𝒮).filter (fun T => (#(T ∩ F) : ℝ) + lam ≤ κ * #F), wt (I.biUnion E) pt T :=
           sum_nonneg fun T _ => hw T
         linarith
   _ ≤ _ := by linarith
end DPCouple
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
lemma cnt_eq_inter (S : Finset (Sym2 (Fin N))) (hS : S ⊆ Epairs N) {U W : Finset (Fin N)}
  (hUW : Disjoint U W) : cnt S U W = #(S ∩ Qpairs U W) := by
 classical
 rw [← card_inter_Qpairs S hS hUW]
 unfold cnt
 congr 1
 refine filter_congr fun p hp => ?_
 obtain ⟨hu, hw⟩ := mem_product.mp hp
 rw [SimpleGraph.fromEdgeSet_adj]
 exact ⟨fun h => ⟨h, fun e => Finset.disjoint_left.mp hUW hu (e ▸ hw)⟩, fun h => h.1⟩
end DPKLR
namespace DPKLR
open Finset DPChernoff DPUpper DPEnergy DPCouple
variable {N : ℕ}
set_option maxHeartbeats 4000000 in
open Classical in
theorem lemma510 {ι : Type*} [DecidableEq ι] (I : Finset ι) (E : ι → Finset (Sym2 (Fin N)))
  (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (E i) (E j)) (c : ℕ) (hc : ∀ i ∈ I, #(E i) = c)
  (hc0 : 0 < c) {pt : ℝ} (hp0 : 0 < pt) (hp1 : pt ≤ 1) (𝒮 : Finset ι) (h𝒮 : 𝒮 ⊆ I)
  (Rs : Finset (Sym2 (Fin N))) (hRs : Rs ⊆ 𝒮.biUnion E) (hRE : Rs ⊆ Epairs N)
  (K : ℕ) (V : Fin K → Finset (Fin N)) (hVd : ∀ i j, i ≠ j → Disjoint (V i) (V j))
  (hVpos : ∀ i, 0 < #(V i))
  {ε p ν γ γ' fmin : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hp : 0 < p) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
  (hνε : ν ≤ ε) (hγ' : γ' ≤ 1 / 2)
  (hreg : ∀ i j, i ≠ j → Reg (gS Rs) ε p (V i) (V j) ∧ γ * p ≤ ((gS Rs).edgeDensity (V i) (V j) : ℝ))
  (hup : ∀ i j, i ≠ j → ∀ U' ⊆ V i, ∀ W' ⊆ V j, ε * #(V i) ≤ #U' → ε * #(V j) ≤ #W' →
   (cnt Rs U' W' : ℝ) ≤ (1 + γ') * p * (#U' * #W'))
  (hfmin : ∀ i j, i ≠ j → ∀ U' ⊆ V i, ∀ W' ⊆ V j, ε * #(V i) ≤ #U' → ε * #(V j) ≤ #W' →
   fmin ≤ (cnt Rs U' W' : ℝ)) :
  ∑ T ∈ (Full I E 𝒮).filter (fun T => ¬ ∀ i j, i ≠ j →
    Reg (gS (T ∩ Rs)) (4 * ε) (pt / (1 - (1 - pt) ^ c) * p) (V i) (V j) ∧
    (1 - ν) * γ * (pt / (1 - (1 - pt) ^ c) * p) ≤
     ((gS (T ∩ Rs)).edgeDensity (V i) (V j) : ℝ)), wt (I.biUnion E) pt T ≤
   (K : ℝ) ^ 2 * 4 ^ N * (2 * wt I (1 - (1 - pt) ^ c) 𝒮 *
    Real.exp (-(2 * ν ^ 2 * (pt / (1 - (1 - pt) ^ c)) ^ 2 * fmin / c))) := by
 set κ : ℝ := pt / (1 - (1 - pt) ^ c) with hκ
 have hZpos : 0 < 1 - (1 - pt) ^ c := by
  have : (1 - pt) ^ c < 1 := pow_lt_one₀ (by linarith) (by linarith) hc0.ne'
  linarith
 have hκpos : 0 < κ := div_pos hp0 hZpos
 set J : Finset ((Fin K × Fin K) × (Finset (Fin N) × Finset (Fin N))) :=
  (univ.filter (fun ij : Fin K × Fin K => ij.1 ≠ ij.2)) ×ˢ
   ((univ : Finset (Fin N)).powerset ×ˢ (univ : Finset (Fin N)).powerset) with hJ
 set Bd : (Fin K × Fin K) × (Finset (Fin N) × Finset (Fin N)) → Finset (Finset (Sym2 (Fin N))) :=
  fun x => if x.2.1 ⊆ V x.1.1 ∧ x.2.2 ⊆ V x.1.2 ∧ ε * #(V x.1.1) ≤ #x.2.1 ∧ ε * #(V x.1.2) ≤ #x.2.2
   then (Full I E 𝒮).filter (fun T => ν * κ * #(Rs ∩ Qpairs x.2.1 x.2.2) <
    |(#(T ∩ (Rs ∩ Qpairs x.2.1 x.2.2)) : ℝ) - κ * #(Rs ∩ Qpairs x.2.1 x.2.2)|)
   else ∅ with hBd
 have hsub : (Full I E 𝒮).filter (fun T => ¬ ∀ i j, i ≠ j →
    Reg (gS (T ∩ Rs)) (4 * ε) (κ * p) (V i) (V j) ∧
    (1 - ν) * γ * (κ * p) ≤ ((gS (T ∩ Rs)).edgeDensity (V i) (V j) : ℝ)) ⊆ J.biUnion Bd := by
  intro T hT
  obtain ⟨hTF, hbad⟩ := mem_filter.mp hT
  push_neg at hbad
  obtain ⟨i, j, hij, hfail⟩ := hbad
  have hT3 : ¬ ∀ U' ⊆ V i, ∀ W' ⊆ V j, ε * #(V i) ≤ #U' → ε * #(V j) ≤ #W' →
    |(cnt (T ∩ Rs) U' W' : ℝ) - κ * cnt Rs U' W'| ≤ ν * κ * cnt Rs U' W' := by
   intro h3
   obtain ⟨r1, r2⟩ := reg_transfer Rs (T ∩ Rs) (V i) (V j) (hVd i j hij) hε0 hε1 hκpos hp hν0 hν1
    hνε hγ' (hVpos i) (hVpos j) (hreg i j hij).1 (hreg i j hij).2 (hup i j hij) h3
   exact absurd r2 (not_le.mpr (hfail (by convert r1)))
  push_neg at hT3
  obtain ⟨U', hU', W', hW', h1, h2, hlt⟩ := hT3
  have hdUW : Disjoint U' W' := disjoint_of_subset_left hU' (disjoint_of_subset_right hW' (hVd i j hij))
  have e1 : cnt Rs U' W' = #(Rs ∩ Qpairs U' W') := cnt_eq_inter Rs hRE hdUW
  have e2 : cnt (T ∩ Rs) U' W' = #(T ∩ (Rs ∩ Qpairs U' W')) := by
   rw [cnt_eq_inter (T ∩ Rs) (inter_subset_right.trans hRE) hdUW, inter_assoc]
  refine mem_biUnion.mpr ⟨((i, j), (U', W')), ?_, ?_⟩
  · rw [hJ]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hij⟩,
     mem_product.mpr ⟨mem_powerset.mpr (subset_univ _), mem_powerset.mpr (subset_univ _)⟩⟩
  · simp only [hBd]
    rw [if_pos ⟨hU', hW', h1, h2⟩]
    refine mem_filter.mpr ⟨hTF, ?_⟩
    rw [← e1, ← e2]
    linarith
 have hw : ∀ T, 0 ≤ wt (I.biUnion E) pt T := wt_nonneg hp0.le hp1
 have hWI : 0 ≤ wt I (1 - (1 - pt) ^ c) 𝒮 := wt_nonneg hZpos.le (by
  have := pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - pt) c; linarith) 𝒮
 have hcR : (0 : ℝ) < c := by exact_mod_cast hc0
 have hterm : ∀ x ∈ J, ∑ T ∈ Bd x, wt (I.biUnion E) pt T ≤
   2 * wt I (1 - (1 - pt) ^ c) 𝒮 * Real.exp (-(2 * ν ^ 2 * κ ^ 2 * fmin / c)) := by
  intro x hx
  simp only [hBd]
  split_ifs with hcond
  · obtain ⟨hU', hW', h1, h2⟩ := hcond
    have hij : x.1.1 ≠ x.1.2 := (mem_filter.mp (mem_product.mp hx).1).2
    have hF : Rs ∩ Qpairs x.2.1 x.2.2 ⊆ 𝒮.biUnion E := inter_subset_left.trans hRs
    refine (transfer_tail I E hdisj c hc hc0 hp0 hp1 𝒮 h𝒮 _ hF hν0).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hdUW : Disjoint x.2.1 x.2.2 :=
     disjoint_of_subset_left hU' (disjoint_of_subset_right hW' (hVd _ _ hij))
    have hfm := hfmin _ _ hij _ hU' _ hW' h1 h2
    rw [cnt_eq_inter Rs hRE hdUW] at hfm
    have : 2 * ν ^ 2 * κ ^ 2 * fmin / c ≤ 2 * ν ^ 2 * κ ^ 2 * #(Rs ∩ Qpairs x.2.1 x.2.2) / c := by
     refine div_le_div_of_nonneg_right ?_ hcR.le
     exact mul_le_mul_of_nonneg_left hfm (by positivity)
    linarith
  · rw [sum_empty]; positivity
 have hJc : (#J : ℝ) ≤ (K : ℝ) ^ 2 * 4 ^ N := by
  rw [hJ, card_product, card_product, card_powerset, card_univ, Fintype.card_fin]
  have : #(univ.filter (fun ij : Fin K × Fin K => ij.1 ≠ ij.2)) ≤ K ^ 2 := by
   refine (card_filter_le _ _).trans (le_of_eq ?_)
   rw [card_univ, Fintype.card_prod, Fintype.card_fin]; ring
  have h4 : (2 : ℝ) ^ N * 2 ^ N = 4 ^ N := by rw [← mul_pow]; norm_num
  push_cast
  rw [h4]
  have : (#(univ.filter (fun ij : Fin K × Fin K => ij.1 ≠ ij.2)) : ℝ) ≤ (K : ℝ) ^ 2 := by
   exact_mod_cast this
  exact mul_le_mul_of_nonneg_right this (by positivity)
 calc ∑ T ∈ (Full I E 𝒮).filter (fun T => ¬ ∀ i j, i ≠ j →
       Reg (gS (T ∩ Rs)) (4 * ε) (κ * p) (V i) (V j) ∧
       (1 - ν) * γ * (κ * p) ≤ ((gS (T ∩ Rs)).edgeDensity (V i) (V j) : ℝ)), wt (I.biUnion E) pt T
     ≤ ∑ T ∈ J.biUnion Bd, wt (I.biUnion E) pt T := sum_le_sum_of_subset_of_nonneg hsub fun T _ _ => hw T
   _ ≤ ∑ x ∈ J, ∑ T ∈ Bd x, wt (I.biUnion E) pt T := sum_biUnion_le' J Bd _ hw
   _ ≤ ∑ _x ∈ J, 2 * wt I (1 - (1 - pt) ^ c) 𝒮 * Real.exp (-(2 * ν ^ 2 * κ ^ 2 * fmin / c)) :=
       sum_le_sum hterm
   _ = #J * (2 * wt I (1 - (1 - pt) ^ c) 𝒮 * Real.exp (-(2 * ν ^ 2 * κ ^ 2 * fmin / c))) := by
       rw [sum_const, nsmul_eq_mul]
   _ ≤ _ := mul_le_mul_of_nonneg_right hJc (by positivity)
end DPKLR
namespace DPNibble
open Finset DPChernoff
variable {β : Type*} [DecidableEq β]
theorem markov_wt (U : Finset β) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Finset β → ℝ)
  (hf : ∀ S, 0 ≤ f S) (τ : ℝ) (hτ : 0 < τ) :
  ∑ S ∈ U.powerset.filter (fun S => τ ≤ f S), wt U p S ≤ (∑ S ∈ U.powerset, wt U p S * f S) / τ := by
 rw [le_div_iff₀ hτ, sum_mul]
 calc ∑ S ∈ U.powerset.filter (fun S => τ ≤ f S), wt U p S * τ
     ≤ ∑ S ∈ U.powerset.filter (fun S => τ ≤ f S), wt U p S * f S :=
       sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (mem_filter.mp hS).2 (wt_nonneg hp0 hp1 S)
   _ ≤ ∑ S ∈ U.powerset, wt U p S * f S :=
       sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
         mul_nonneg (wt_nonneg hp0 hp1 S) (hf S)
variable {α : Type*} [DecidableEq α]
end DPNibble
namespace DP66
open Finset
def Link {α V : Type*} (Bl : SimpleGraph V) (B : α → Finset V) (s : ℕ) (u v : α) : Prop :=
 ∃ L₁ ⊆ B u, ∃ L₂ ⊆ B v, s ≤ #L₁ ∧ s ≤ #L₂ ∧ ∀ a ∈ L₁, ∀ b ∈ L₂, Bl.Adj a b
theorem thm66 {α V β : Type*} [Fintype α] [DecidableEq α] [DecidableEq V] [Fintype β] [DecidableEq β]
  (k d q s n M : ℕ) (hs : (1 + d + d * d) * k ≤ s) (hn : 1 ≤ n)
  (Bl : SimpleGraph V) (B : α → Finset V)
  (hBd : ∀ u v, u ≠ v → Disjoint (B u) (B v))
  (hBc : ∀ v, ∀ a ∈ B v, ∀ b ∈ B v, a ≠ b → Bl.Adj a b) (hBs : ∀ v, s ≤ #(B v))
  (hW : M + q * ((d * d + d + 1 + 3) * (M + 2 * n)) < Fintype.card α)
  (T : SimpleGraph β) [DecidableRel T.Adj] (hT : T.IsTree) (hdeg : T.maxDegree ≤ d)
  (hTn : Fintype.card β ≤ n) :
  (∃ f : β × Fin k → V, Function.Injective f ∧
   ∀ x y : β × Fin k, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → Bl.Adj (f x) (f y)) ∨
  ∃ U : Fin q → Finset α, (∀ i, M ≤ #(U i)) ∧ (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
   ∀ i j, i ≠ j → ∀ a ∈ U i, ∀ b ∈ U j, ¬ Link Bl B s a b := by
 classical
 let A : SimpleGraph α := SimpleGraph.fromRel (Link Bl B s)
 have hA : ∀ u v, A.Adj u v → Link Bl B s u v ∨ Link Bl B s v u := by
  intro u v h
  exact ((SimpleGraph.fromRel_adj _ _ _).mp h).2
 have hW' : M + q * ((d * d + d + 1 + 3) * (M + 2 * n)) < #(univ : Finset α) := by
  rw [card_univ]; exact hW
 rcases DPDichotomy.multipartite_dichotomy (B := A) (d * d + d + 1) n M hn q univ hW' with
  ⟨W', _, hne, hexp⟩ | ⟨U, _, hUM, hUd, hUe⟩
 · left
   obtain ⟨r⟩ := hT.connected.nonempty
   refine DPBridge.expander_to_blue hT r k d s n hdeg Bl B A hs hBd W'
    (fun v _ => hBc v) hBs ?_ hne hn hTn (DPBridge.isExpOn_oma hexp)
   intro u _ v _ huv
   rcases hA u v huv with h | ⟨L₁, h1, L₂, h2, h3, h4, h5⟩
   · exact h
   · exact ⟨L₂, h2, L₁, h1, h4, h3, fun a ha b hb => (h5 b hb a ha).symm⟩
 · right
   refine ⟨U, hUM, hUd, fun i j hij a ha b hb hL => ?_⟩
   have hab : a ≠ b := fun e => Finset.disjoint_left.mp (hUd i j hij) ha (e ▸ hb)
   exact hUe i j hij a ha b hb ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hab, Or.inl hL⟩)
end DP66
namespace DP67
open Finset
variable {V : Type*} [DecidableEq V]
def IsBC (Bl : SimpleGraph V) (K : Finset V) : Prop := ∀ a ∈ K, ∀ b ∈ K, a ≠ b → Bl.Adj a b
theorem greedy_cliques (Bl : SimpleGraph V) (X : Finset V) (c L : ℕ) (hc : 1 ≤ c) :
  (∃ 𝓕 : Finset (Finset V), #𝓕 = L ∧ (∀ K ∈ 𝓕, K ⊆ X ∧ #K = c ∧ IsBC Bl K) ∧
   (∀ K ∈ 𝓕, ∀ K' ∈ 𝓕, K ≠ K' → Disjoint K K')) ∨
  (∃ B' ⊆ X, #B' < L * c ∧ ∀ K ⊆ X \ B', #K = c → ¬ IsBC Bl K) := by
 classical
 set 𝒦 := (X.powersetCard c).filter (IsBC Bl) with h𝒦
 set Fam := 𝒦.powerset.filter (fun 𝓕 => ∀ K ∈ 𝓕, ∀ K' ∈ 𝓕, K ≠ K' → Disjoint K K') with hFam
 have hne : Fam.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩
 obtain ⟨𝓕, h𝓕, hmax⟩ := exists_max_image Fam card hne
 obtain ⟨h𝓕𝒦, h𝓕d⟩ := mem_filter.mp h𝓕
 have h𝓕𝒦' := mem_powerset.mp h𝓕𝒦
 have hmem : ∀ K ∈ 𝓕, K ⊆ X ∧ #K = c ∧ IsBC Bl K := by
  intro K hK
  obtain ⟨h1, h2⟩ := mem_filter.mp (h𝓕𝒦' hK)
  obtain ⟨h3, h4⟩ := mem_powersetCard.mp h1
  exact ⟨h3, h4, h2⟩
 by_cases hL : L ≤ #𝓕
 · left
   obtain ⟨𝓖, h𝓖, h𝓖c⟩ := exists_subset_card_eq hL
   exact ⟨𝓖, h𝓖c, fun K hK => hmem K (h𝓖 hK), fun K hK K' hK' h => h𝓕d K (h𝓖 hK) K' (h𝓖 hK') h⟩
 · right
   push_neg at hL
   refine ⟨𝓕.biUnion id, biUnion_subset.mpr fun K hK => (hmem K hK).1, ?_, ?_⟩
   · calc #(𝓕.biUnion id) ≤ ∑ K ∈ 𝓕, #(id K) := card_biUnion_le
       _ = #𝓕 * c := by
           rw [sum_congr rfl (fun K hK => (show #(id K) = c from (hmem K hK).2.1)), sum_const,
             smul_eq_mul]
       _ < L * c := Nat.mul_lt_mul_of_pos_right hL (by omega)
   · intro K hKX hKc hKb
     have hKd : ∀ K' ∈ 𝓕, Disjoint K K' := by
      intro K' hK'
      rw [Finset.disjoint_left]
      intro a haK haK'
      have := hKX haK
      rw [mem_sdiff] at this
      exact this.2 (mem_biUnion.mpr ⟨K', hK', haK'⟩)
     have hKn : K ∉ 𝓕 := by
      intro hK
      obtain ⟨a, ha⟩ : K.Nonempty := by rw [← card_pos, hKc]; omega
      exact Finset.disjoint_left.mp (hKd K hK) ha ha
     have hK𝒦 : K ∈ 𝒦 := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hKX.trans sdiff_subset, hKc⟩, hKb⟩
     have hnew : insert K 𝓕 ∈ Fam := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hK𝒦 h𝓕𝒦'), ?_⟩
      intro A hA A' hA' hAA'
      rcases mem_insert.mp hA with e1 | h1 <;> rcases mem_insert.mp hA' with e2 | h2
      · exact absurd (e1.trans e2.symm) hAA'
      · rw [e1]; exact hKd A' h2
      · rw [e2]; exact (hKd A h1).symm
      · exact h𝓕d A h1 A' h2 hAA'
     have := hmax _ hnew
     rw [card_insert_of_notMem hKn] at this
     omega
end DP67
namespace DP67
open Finset
set_option maxHeartbeats 4000000 in
theorem prop67 {V β : Type*} [DecidableEq V] [Fintype β] [DecidableEq β]
  (k d q s n M C' L : ℕ) (hs : (1 + d + d * d) * k ≤ s) (hsC : s ≤ C') (hC' : 1 ≤ C') (hn : 1 ≤ n)
  (Bl : SimpleGraph V) (S : Finset V) (W : Finset (Finset V))
  (hWd : ∀ b ∈ W, ∀ b' ∈ W, b ≠ b' → Disjoint b b')
  (T : SimpleGraph β) [DecidableRel T.Adj] (hT : T.IsTree) (hdeg : T.maxDegree ≤ d)
  (hTn : Fintype.card β ≤ n)
  (hnoT : ¬ ∃ f : β × Fin k → V, Function.Injective f ∧
   ∀ x y : β × Fin k, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → Bl.Adj (f x) (f y))
  (hW : 2 * (M + q * ((d * d + d + 1 + 3) * (M + 2 * n))) < #W * L) :
  (∃ Wb ⊆ W, #W ≤ 2 * #Wb ∧ ∀ b ∈ Wb, ∃ B' ⊆ b ∩ S, #B' < L * C' ∧
   ∀ K ⊆ (b ∩ S) \ B', #K = C' → ¬ IsBC Bl K) ∨
  (∃ U : Fin q → Finset (Finset V), (∀ i, M ≤ #(U i)) ∧
   (∀ i, ∀ K ∈ U i, #K = C' ∧ IsBC Bl K ∧ ∃ b ∈ W, K ⊆ b ∩ S) ∧
   (∀ i j, ∀ K ∈ U i, ∀ K' ∈ U j, K ≠ K' → Disjoint K K') ∧
   (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
   ∀ i j, i ≠ j → ∀ K ∈ U i, ∀ K' ∈ U j, ¬ DP66.Link Bl id s K K') := by
 classical
 set Wb := W.filter fun b => ∃ B' ⊆ b ∩ S, #B' < L * C' ∧ ∀ K ⊆ (b ∩ S) \ B', #K = C' → ¬ IsBC Bl K
  with hWb
 by_cases hcase : #W ≤ 2 * #Wb
 · left
   exact ⟨Wb, filter_subset _ _, hcase, fun b hb => (mem_filter.mp hb).2⟩
 right
 push_neg at hcase
 set Wa := W.filter fun b => ¬ ∃ B' ⊆ b ∩ S, #B' < L * C' ∧ ∀ K ⊆ (b ∩ S) \ B', #K = C' → ¬ IsBC Bl K
  with hWa
 have hab : #Wb + #Wa = #W := by rw [hWb, hWa, card_filter_add_card_filter_not]
 have hex : ∀ b ∈ Wa, ∃ 𝓕 : Finset (Finset V), #𝓕 = L ∧ (∀ K ∈ 𝓕, K ⊆ b ∩ S ∧ #K = C' ∧ IsBC Bl K) ∧
   (∀ K ∈ 𝓕, ∀ K' ∈ 𝓕, K ≠ K' → Disjoint K K') := by
  intro b hb
  rcases greedy_cliques Bl (b ∩ S) C' L hC' with h | h
  · exact h
  · exact absurd h (mem_filter.mp hb).2
 choose! F hFc hFm hFd using hex
 have hWaW : Wa ⊆ W := filter_subset _ _
 have hKne : ∀ K : Finset V, #K = C' → K.Nonempty := fun K hK => by rw [← card_pos, hK]; omega
 have hFdisj : ((Wa : Set (Finset V))).PairwiseDisjoint F := by
  intro b hb b' hb' hbb'
  rw [Function.onFun, Finset.disjoint_left]
  intro K hK hK'
  obtain ⟨h1, h2, _⟩ := hFm b hb K hK
  obtain ⟨h1', _, _⟩ := hFm b' hb' K hK'
  obtain ⟨a, ha⟩ := hKne K h2
  exact Finset.disjoint_left.mp (hWd b (hWaW hb) b' (hWaW hb') hbb')
   (mem_of_mem_inter_left (h1 ha)) (mem_of_mem_inter_left (h1' ha))
 set P := Wa.biUnion F with hP
 have hPc : #P = #Wa * L := by
  rw [hP, card_biUnion hFdisj, sum_congr rfl (fun b hb => hFc b hb), sum_const, smul_eq_mul]
 have hPm : ∀ K ∈ P, ∃ b ∈ Wa, K ⊆ b ∩ S ∧ #K = C' ∧ IsBC Bl K := by
  intro K hK
  obtain ⟨b, hb, hKb⟩ := mem_biUnion.mp hK
  exact ⟨b, hb, hFm b hb K hKb⟩
 have hPd : ∀ K ∈ P, ∀ K' ∈ P, K ≠ K' → Disjoint K K' := by
  intro K hK K' hK' hKK'
  obtain ⟨b, hb, hKb⟩ := mem_biUnion.mp hK
  obtain ⟨b', hb', hKb'⟩ := mem_biUnion.mp hK'
  by_cases hbb : b = b'
  · subst hbb; exact hFd b hb K hKb K' hKb' hKK'
  · exact disjoint_of_subset_left ((hFm b hb K hKb).1.trans inter_subset_left)
     (disjoint_of_subset_right ((hFm b' hb' K' hKb').1.trans inter_subset_left)
      (hWd b (hWaW hb) b' (hWaW hb') hbb))
 have hPsize : M + q * ((d * d + d + 1 + 3) * (M + 2 * n)) < Fintype.card {K // K ∈ P} := by
  rw [Fintype.card_coe, hPc]
  have h1 : #W * L ≤ 2 * #Wa * L := by
   have : #W ≤ 2 * #Wa := by omega
   exact Nat.mul_le_mul_right L this
  have h2 : 2 * (M + q * ((d * d + d + 1 + 3) * (M + 2 * n))) < 2 * (#Wa * L) := by
   calc _ < #W * L := hW
     _ ≤ 2 * #Wa * L := h1
     _ = 2 * (#Wa * L) := by ring
  omega
 rcases DP66.thm66 (α := {K // K ∈ P}) k d q s n M hs hn Bl (fun K => K.1)
  (fun u v huv => hPd u.1 u.2 v.1 v.2 (fun h => huv (Subtype.ext h)))
  (fun v => (hPm v.1 v.2).choose_spec.2.2.2)
  (fun v => by rw [(hPm v.1 v.2).choose_spec.2.2.1]; exact hsC) hPsize T hT hdeg hTn with
  hblue | ⟨U, hUM, hUd, hUe⟩
 · exact absurd hblue hnoT
 · refine ⟨fun i => (U i).map (Function.Embedding.subtype _), fun i => by rw [card_map]; exact hUM i,
    ?_, ?_, ?_, ?_⟩
   · intro i K hK
     obtain ⟨K', _, rfl⟩ := mem_map.mp hK
     obtain ⟨b, hb, h1, h2, h3⟩ := hPm K'.1 K'.2
     exact ⟨h2, h3, b, hWaW hb, h1⟩
   · intro i j K hK K' hK' hKK'
     obtain ⟨A, _, rfl⟩ := mem_map.mp hK
     obtain ⟨A', _, rfl⟩ := mem_map.mp hK'
     exact hPd A.1 A.2 A'.1 A'.2 hKK'
   · intro i j hij
     exact (disjoint_map _).mpr (hUd i j hij)
   · intro i j hij K hK K' hK'
     obtain ⟨A, hA, rfl⟩ := mem_map.mp hK
     obtain ⟨A', hA', rfl⟩ := mem_map.mp hK'
     exact hUe i j hij A hA A' hA'
end DP67
namespace DPKST
open Finset
theorem blue_half {α β : Type*} (r : α → β → Prop) [∀ a b, Decidable (r a b)] (A : Finset α)
  (B : Finset β) (s m : ℕ)
  (hno : ∀ S ⊆ A, ∀ T ⊆ B, #S = s → #T = s → ¬ ∀ a ∈ S, ∀ b ∈ T, r a b)
  (hm : 0 < m.choose s)
  (hnum : 2 * ((s - 1) * (#A).choose s * #A + #B * m * m.choose s) ≤ #A * #B * m.choose s) :
  2 * #((A ×ˢ B).filter fun p => r p.1 p.2) ≤ #A * #B := by
 have h := kst_bound r A B s m hno
 have h2 : 2 * #((A ×ˢ B).filter fun p => r p.1 p.2) * m.choose s ≤ #A * #B * m.choose s := by
  calc 2 * #((A ×ˢ B).filter fun p => r p.1 p.2) * m.choose s
      = 2 * (#((A ×ˢ B).filter fun p => r p.1 p.2) * m.choose s) := by ring
    _ ≤ 2 * ((s - 1) * (#A).choose s * #A + #B * m * m.choose s) := Nat.mul_le_mul_left 2 h
    _ ≤ _ := hnum
 exact Nat.le_of_mul_le_mul_right h2 hm
end DPKST
namespace DPWeighted
open Finset DPChernoff
variable {β : Type*} [DecidableEq β]
theorem weighted_lower (E : Finset β) (w : β → ℝ) {W : ℝ} (hW : 0 < W)
  (hw : ∀ i ∈ E, 0 ≤ w i ∧ w i ≤ W) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : ℝ)
  (ha : a ≤ p * (∑ i ∈ E, w i) / 4) :
  ∑ S ∈ E.powerset.filter (fun S => ∑ i ∈ S, w i ≤ a), wt E p S ≤
   Real.exp (-(p * (∑ i ∈ E, w i) / (4 * W))) := by
 set μ := p * ∑ i ∈ E, w i with hμ
 set y : β → ℝ := fun i => Real.exp (-(w i / W))
 have hwt : ∀ S, 0 ≤ wt E p S := wt_nonneg hp0 hp1
 have hprod : ∀ S : Finset β, ∏ i ∈ S, y i = Real.exp (-((∑ i ∈ S, w i) / W)) := by
  intro S
  rw [← Real.exp_sum, sum_div, ← sum_neg_distrib]
 have hmark : ∑ S ∈ E.powerset.filter (fun S => ∑ i ∈ S, w i ≤ a), wt E p S ≤
   (∏ i ∈ E, (1 - p + p * y i)) / Real.exp (-(a / W)) := by
  rw [le_div_iff₀ (Real.exp_pos _), sum_mul, ← mgf_weighted E p y]
  calc ∑ S ∈ E.powerset.filter (fun S => ∑ i ∈ S, w i ≤ a), wt E p S * Real.exp (-(a / W))
      ≤ ∑ S ∈ E.powerset.filter (fun S => ∑ i ∈ S, w i ≤ a), wt E p S * ∏ i ∈ S, y i := by
        refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (hwt S)
        rw [hprod]
        refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        exact div_le_div_of_nonneg_right (mem_filter.mp hS).2 hW.le
    _ ≤ ∑ S ∈ E.powerset, wt E p S * ∏ i ∈ S, y i := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
          mul_nonneg (hwt S) (prod_nonneg fun i _ => (Real.exp_pos _).le)
 have hfac : ∀ i ∈ E, 1 - p + p * y i ≤ Real.exp (-(p * w i / (2 * W))) := by
  intro i hi
  obtain ⟨hw0, hwW⟩ := hw i hi
  have ht0 : 0 ≤ w i / W := div_nonneg hw0 hW.le
  have ht1 : w i / W ≤ 1 := (div_le_one hW).mpr hwW
  have hy : y i ≤ 1 - w i / W / 2 := exp_neg_le_half ht0 ht1
  have h2 : 1 - p + p * y i ≤ 1 + (-(p * w i / (2 * W))) := by
   have := mul_le_mul_of_nonneg_left hy hp0
   have e : p * (1 - w i / W / 2) = p - p * w i / (2 * W) := by field_simp
   linarith
  linarith [Real.add_one_le_exp (-(p * w i / (2 * W)))]
 have hP : ∏ i ∈ E, (1 - p + p * y i) ≤ Real.exp (-(μ / (2 * W))) := by
  calc ∏ i ∈ E, (1 - p + p * y i) ≤ ∏ i ∈ E, Real.exp (-(p * w i / (2 * W))) := by
        refine prod_le_prod (fun i hi => ?_) hfac
        have : 0 ≤ y i := (Real.exp_pos _).le
        nlinarith
    _ = Real.exp (-(μ / (2 * W))) := by
        rw [← Real.exp_sum]; congr 1
        rw [hμ, sum_neg_distrib, ← sum_div, ← mul_sum]
 refine hmark.trans ?_
 rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
 refine hP.trans (Real.exp_le_exp.mpr ?_)
 have h1 : a / W ≤ μ / (4 * W) := by
  rw [div_le_div_iff₀ hW (by positivity)]
  nlinarith
 have h2 : μ / (2 * W) = 2 * (μ / (4 * W)) := by field_simp; ring
 linarith
end DPWeighted
namespace DPBlow
open Finset DPChernoff
variable {V : Type*} [DecidableEq V] {n : ℕ}
def Pr (n : ℕ) : Finset (Fin n × Fin n) := univ.filter fun e => e.1 < e.2
def bw (b : Fin n → Finset V) (U U' : Finset V) (e : Fin n × Fin n) : ℝ :=
 #(U ∩ b e.1) * #(U' ∩ b e.2) + #(U ∩ b e.2) * #(U' ∩ b e.1)
lemma sum_swap_lt (f : Fin n → Fin n → ℝ) :
  ∑ e ∈ Pr n, f e.2 e.1 = ∑ e ∈ univ.filter (fun e : Fin n × Fin n => e.2 < e.1), f e.1 e.2 := by
 refine sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
 · intro e he; simp only [Pr, mem_filter, mem_univ, true_and] at he ⊢; exact he
 · intro e he; simp only [Pr, mem_filter, mem_univ, true_and] at he ⊢; exact he
 · intro e _; rfl
 · intro e _; rfl
 · intro e _; rfl
lemma sum_bw (b : Fin n → Finset V) (U U' : Finset V) :
  ∑ e ∈ Pr n, bw b U U' e =
   (∑ a, (#(U ∩ b a) : ℝ)) * (∑ c, (#(U' ∩ b c) : ℝ)) - ∑ a, (#(U ∩ b a) : ℝ) * #(U' ∩ b a) := by
 set f : Fin n → Fin n → ℝ := fun a c => (#(U ∩ b a) : ℝ) * #(U' ∩ b c)
 have h1 : ∑ e ∈ Pr n, bw b U U' e = ∑ e ∈ Pr n, f e.1 e.2 + ∑ e ∈ Pr n, f e.2 e.1 := by
  rw [← sum_add_distrib]; rfl
 rw [h1, sum_swap_lt f, sum_mul_sum]
 have hall : ∑ a, ∑ c, f a c = ∑ e : Fin n × Fin n, f e.1 e.2 := by
  rw [← Finset.sum_product']; rfl
 have hsplit : ∑ e : Fin n × Fin n, f e.1 e.2 = ∑ e ∈ Pr n, f e.1 e.2 +
   ∑ e ∈ univ.filter (fun e : Fin n × Fin n => e.2 < e.1), f e.1 e.2 +
   ∑ e ∈ univ.filter (fun e : Fin n × Fin n => e.1 = e.2), f e.1 e.2 := by
  rw [Pr, sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rcases lt_trichotomy e.1 e.2 with h | h | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.mpr h.le]
 have hdiag : ∑ e ∈ univ.filter (fun e : Fin n × Fin n => e.1 = e.2), f e.1 e.2 = ∑ a, f a a := by
  refine sum_nbij' (fun e => e.1) (fun a => (a, a)) ?_ ?_ ?_ ?_ ?_
  · intro e _; exact mem_univ _
  · intro a _; simp
  · intro e he; simp only [mem_filter, mem_univ, true_and] at he; exact Prod.ext rfl he
  · intro a _; rfl
  · intro e he; simp only [mem_filter, mem_univ, true_and] at he; simp only [f]; rw [he]
 show _ = ∑ a, ∑ c, f a c - ∑ a, f a a
 rw [hall, hsplit, hdiag]; ring
lemma bw_bounds (b : Fin n → Finset V) (C : ℕ) (hC : ∀ a, #(b a) ≤ C) (U U' : Finset V)
  (e : Fin n × Fin n) : 0 ≤ bw b U U' e ∧ bw b U U' e ≤ 2 * (C : ℝ) ^ 2 := by
 have h : ∀ (X : Finset V) a, (#(X ∩ b a) : ℝ) ≤ C := fun X a => by
  exact_mod_cast (card_le_card inter_subset_right).trans (hC a)
 unfold bw
 refine ⟨by positivity, ?_⟩
 have h1 := mul_le_mul (h U e.1) (h U' e.2) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 have h2 := mul_le_mul (h U e.2) (h U' e.1) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 nlinarith
theorem blow_lower (b : Fin n → Finset V) (C : ℕ) (hC0 : 0 < C) (hC : ∀ a, #(b a) ≤ C)
  (U U' : Finset V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
  ∑ S ∈ (Pr n).powerset.filter (fun S => ∑ e ∈ S, bw b U U' e ≤
    p * (∑ e ∈ Pr n, bw b U U' e) / 4), wt (Pr n) p S ≤
   Real.exp (-(p * (∑ e ∈ Pr n, bw b U U' e) / (4 * (2 * (C : ℝ) ^ 2)))) :=
 DPWeighted.weighted_lower (Pr n) (bw b U U') (by positivity)
  (fun e _ => bw_bounds b C hC U U' e) hp0 hp1 _ le_rfl
end DPBlow
namespace DPBlow
open Finset DPChernoff
variable {V : Type*} [DecidableEq V] {n : ℕ}
lemma mean_lower (b : Fin n → Finset V) (hbd : ∀ a c, a ≠ c → Disjoint (b a) (b c)) (C : ℕ)
  (hC : ∀ a, #(b a) ≤ C) (U U' : Finset V) (hU : U ⊆ univ.biUnion b) (hU' : U' ⊆ univ.biUnion b) :
  ((#U : ℝ) - C) * #U' ≤ ∑ e ∈ Pr n, bw b U U' e := by
 rw [sum_bw, sum_inter_blocks b hbd U hU, sum_inter_blocks b hbd U' hU']
 have h : ∑ a, (#(U ∩ b a) : ℝ) * #(U' ∩ b a) ≤ ∑ a, (C : ℝ) * #(U' ∩ b a) :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
   (by exact_mod_cast (card_le_card inter_subset_right).trans (hC a)) (Nat.cast_nonneg _)
 rw [← mul_sum, sum_inter_blocks b hbd U' hU'] at h
 linarith
end DPBlow
namespace DPBlow
open Finset
variable {V : Type*} [DecidableEq V] {n : ℕ}
lemma pair_red (R Bl : SimpleGraph V) (X Y : Finset V) (Sz m : ℕ)
  (hcol : ∀ u ∈ X, ∀ v ∈ Y, R.Adj u v ∨ Bl.Adj u v)
  (hno : ∀ A ⊆ X, ∀ B ⊆ Y, #A = Sz → #B = Sz → ¬ ∀ a ∈ A, ∀ b ∈ B, Bl.Adj a b)
  (hm : 0 < m.choose Sz)
  (hnum : 2 * ((Sz - 1) * (#X).choose Sz * #X + #Y * m * m.choose Sz) ≤ #X * #Y * m.choose Sz) :
  #X * #Y ≤ 2 * #((X ×ˢ Y).filter fun uv => R.Adj uv.1 uv.2) := by
 classical
 have hb := DPKST.blue_half (fun a b => Bl.Adj a b) X Y Sz m hno hm hnum
 have hcov : X ×ˢ Y ⊆ (X ×ˢ Y).filter (fun uv => R.Adj uv.1 uv.2) ∪
   (X ×ˢ Y).filter (fun uv => Bl.Adj uv.1 uv.2) := by
  intro uv huv
  obtain ⟨hu, hv⟩ := mem_product.mp huv
  rcases hcol _ hu _ hv with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨huv, h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨huv, h⟩)
 have h1 := (card_le_card hcov).trans (card_union_le _ _)
 rw [card_product] at h1
 have h2 : #((X ×ˢ Y).filter (fun uv => Bl.Adj uv.1 uv.2)) =
   #((X ×ˢ Y).filter fun p => (fun a b => Bl.Adj a b) p.1 p.2) := rfl
 omega
end DPBlow
namespace DPEnergy
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
set_option maxHeartbeats 4000000 in
theorem srl_iterate_L {q m₀ ε θ p : ℝ} (hb : Bounded G q m₀) (hq : 0 ≤ q) (hp : 0 ≤ p)
  (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ : 0 ≤ θ) (hθε : θ ≤ ε / 2) (hθ4 : θ / ε ≤ 1 / 4)
  (hdevθ : 4 * (θ / ε) * q + 4 * θ * q ≤ ε * p / 2) (n : ℝ) (hn : (Fintype.card α : ℝ) ≤ n)
  (g : ℝ) (hg : g = ε ^ 5 * p ^ 2 * n ^ 2 / 1024 - 4 * θ * q ^ 2 * n ^ 2) (L : ℝ) (hL : n / 2 ≤ L) :
  ∀ r : ℕ, ∀ (F : Finset (Finset α)) (m : ℕ), ((F : Set (Finset α)).PairwiseDisjoint id) →
   (∀ x ∈ F, #x = m) → Adm m₀ ε θ r #F m → L + r * θ * n ≤ #F * m →
   q ^ 2 * n ^ 2 - (r + 1) * g < en G F.offDiag →
   ∃ (F' : Finset (Finset α)) (m' : ℕ), ((F' : Set (Finset α)).PairwiseDisjoint id) ∧
    (∀ x ∈ F', #x = m') ∧ m₀ ≤ ε * m' ∧ L ≤ #F' * m' ∧
    (#(irr G ε p F') : ℝ) < ε * #F' ^ 2 ∧ m' ≤ m := by
 classical
 intro r
 induction r with
 | zero =>
  intro F m hFd hFm hadm hcov hE
  have hok : StepOK m₀ ε θ #F m := hadm
  obtain ⟨hm0, hεm, -, -, hm'0⟩ := hok
  by_cases hreg : (#(irr G ε p F) : ℝ) < ε * #F ^ 2
  · exact ⟨F, m, hFd, hFm, hεm, by simpa using hcov, hreg, le_rfl⟩
  · exfalso
    have hcov' : n / 2 ≤ #F * m := by
     have : L ≤ #F * m := by simpa using hcov
     linarith
    obtain ⟨F', hF'd, hF'm, hup, -, hE'⟩ := one_round hb hq hp hε hε1 hθ hθε hθ4 hdevθ n hn g hg
     F m hFd hFm hadm hcov' hreg
    have hbound := family_energy_le hb hq F' hF'd (fun x hx => by rw [hF'm x hx]; exact hm'0)
    have hsum : ∑ x ∈ F', (#x : ℝ) = #F' * mm θ #F m := by
     rw [sum_congr rfl fun x hx => by rw [hF'm x hx], sum_const, nsmul_eq_mul]
    have hCF : (#F : ℝ) * m ≤ n := by
     have := card_union_pieces F hFd m hFm
     have h2 : #(F.biUnion id) ≤ Fintype.card α := card_le_univ _
     have : ((#F * m : ℕ) : ℝ) ≤ n := le_trans (by exact_mod_cast this ▸ h2) hn
     exact_mod_cast this
    have hC' : (#F' : ℝ) * mm θ #F m ≤ n := le_trans (by exact_mod_cast hup) hCF
    have : (∑ x ∈ F', (#x : ℝ)) ^ 2 ≤ n ^ 2 := by
     rw [hsum]; exact pow_le_pow_left₀ (by positivity) hC' 2
    unfold en at hE hE'
    have hq2 : 0 ≤ q ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left this hq2
    push_cast at hE
    linarith
 | succ r ih =>
  intro F m hFd hFm hadm hcov hE
  obtain ⟨hok, hnext⟩ := hadm
  have hok' := hok
  obtain ⟨hm0, hεm, -, -, -⟩ := hok'
  have hθn : 0 ≤ θ * n := by
   have : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
   nlinarith
  by_cases hreg : (#(irr G ε p F) : ℝ) < ε * #F ^ 2
  · refine ⟨F, m, hFd, hFm, hεm, ?_, hreg, le_rfl⟩
    have : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * θ * n := by
     rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hθn
    linarith
  · have hcov' : n / 2 ≤ #F * m := by
     have : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * θ * n := by
      rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hθn
     linarith
    obtain ⟨F', hF'd, hF'm, hup, hlow, hE'⟩ := one_round hb hq hp hε hε1 hθ hθε hθ4 hdevθ n hn g hg
     F m hFd hFm hok hcov' hreg
    obtain ⟨F'', m'', h1, h2, h3, h4, h5, h6⟩ := ih F' (mm θ #F m) hF'd hF'm (hnext #F' hup)
     (by push_cast at hcov ⊢; nlinarith) (by push_cast at hE ⊢; linarith)
    have hθ1 : θ ≤ 1 := by linarith
    exact ⟨F'', m'', h1, h2, h3, h4, h5, h6.trans (mm_le θ hθ hθ1 #F m)⟩
end DPEnergy
namespace DPEnergy
open Finset
set_option maxHeartbeats 4000000 in
theorem sparse_regularity_cov (ε b κ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 ≤ b) (hκ : 0 < κ)
  (hκ1 : κ ≤ 1 / 2) (t₀ : ℕ) (ht₀ : 8 ≤ t₀) (ht₀κ : 4 ≤ κ * t₀) : ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ (α : Type) [Fintype α] [DecidableEq α]
   (G : SimpleGraph α) [DecidableRel G.Adj] (p : ℝ), 0 < p → n₀ ≤ Fintype.card α →
   Bounded G (b * p) (η * Fintype.card α) →
   ∃ (F : Finset (Finset α)) (m : ℕ), ((F : Set (Finset α)).PairwiseDisjoint id) ∧
    (∀ x ∈ F, #x = m) ∧ η * Fintype.card α ≤ ε * m ∧ (1 - κ) * (Fintype.card α : ℝ) ≤ #F * m ∧
    (#(irr G ε p F) : ℝ) < ε * #F ^ 2 ∧ (m : ℝ) ≤ Fintype.card α / t₀ := by
 set θ₀ : ℝ := ε ^ 5 / (8192 * (b + 1) ^ 2) with hθ₀def
 set θ : ℝ := θ₀ * κ with hθdef
 have hb1 : (0 : ℝ) < b + 1 := by linarith
 have hb1' : (1 : ℝ) ≤ (b + 1) ^ 2 := by nlinarith
 have hθ₀ : 0 < θ₀ := by positivity
 have hθ : 0 < θ := by positivity
 have hθθ₀ : θ ≤ θ₀ := by
  have : θ₀ * κ ≤ θ₀ * 1 := mul_le_mul_of_nonneg_left (by linarith) hθ₀.le
  simpa [hθdef] using this
 have hε5 : ε ^ 5 ≤ ε := by
  calc ε ^ 5 = ε * ε ^ 4 := by ring
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hε.le hε1) hε.le
    _ = ε := mul_one ε
 have hθle₀ : θ₀ ≤ ε ^ 5 / 8192 := div_le_div_of_nonneg_left (by positivity) (by norm_num)
  (by nlinarith)
 have hθle : θ ≤ ε ^ 5 / 8192 := hθθ₀.trans hθle₀
 set R : ℕ := ⌈2048 * (b + 1) ^ 2 / ε ^ 5⌉₊
 set T : ℕ := 2 * t₀
 obtain ⟨C, hC1, hC⟩ := adm_of_large hε hθ R T
 have ht₀R : (8 : ℝ) ≤ t₀ := by exact_mod_cast ht₀
 set η : ℝ := 1 / (4 * C * t₀)
 have hη : 0 < η := by positivity
 refine ⟨η, hη, ⌈2 * t₀ * (C + 1)⌉₊ + 2 * t₀, fun α _ _ G _ p hp hn₀ hbd => ?_⟩
 classical
 set N := Fintype.card α
 set n : ℝ := (N : ℝ) with hn_def
 have hNbig : (2 * t₀ * (C + 1) : ℝ) ≤ N := by
  have h1 : (2 * t₀ * (C + 1) : ℝ) ≤ ⌈2 * t₀ * (C + 1)⌉₊ := Nat.le_ceil _
  have h2 : ((⌈2 * t₀ * (C + 1)⌉₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast le_trans (Nat.le_add_right _ _) hn₀
  linarith
 have hN2t : 2 * t₀ ≤ N := le_trans (Nat.le_add_left _ _) hn₀
 have hnpos : (0 : ℝ) < n := by
  have : (0 : ℝ) < 2 * t₀ * (C + 1) := by positivity
  linarith
 set m₁ : ℕ := N / t₀
 have hm₁ : (n / t₀ - 1 : ℝ) ≤ m₁ := nat_div_ge N t₀ (by omega)
 have hm₁le : (m₁ : ℝ) ≤ n / t₀ := by
  rw [le_div_iff₀ (by positivity), hn_def]; exact_mod_cast Nat.div_mul_le_self N t₀
 have hm₁pos : 0 < m₁ := Nat.div_pos (by omega) (by omega)
 obtain ⟨F₀, hF₀, hF₀d, hF₀r⟩ := exists_pieces m₁ hm₁pos (univ : Finset α)
 have hF₀m : ∀ x ∈ F₀, #x = m₁ := fun x hx => (hF₀ x hx).2
 have hcov0 : n - m₁ ≤ #F₀ * m₁ := by
  have h1 := card_union_pieces F₀ hF₀d m₁ hF₀m
  have h2 : #(univ \ F₀.biUnion id) + #(F₀.biUnion id) = N := by
   rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ]
  have : (N : ℝ) ≤ m₁ + #F₀ * m₁ := by
   have h3 : #(univ \ F₀.biUnion id) ≤ m₁ := hF₀r.le
   have : N ≤ m₁ + #F₀ * m₁ := by omega
   exact_mod_cast this
  linarith
 have hupper0 : (#F₀ : ℝ) * m₁ ≤ n := by
  have h1 := card_union_pieces F₀ hF₀d m₁ hF₀m
  have h2 : #(F₀.biUnion id) ≤ N := card_le_univ _
  have : #F₀ * m₁ ≤ N := h1 ▸ h2
  rw [hn_def]; exact_mod_cast this
 have hF₀T : #F₀ ≤ T := by
  have hm₁half : n / (2 * t₀) ≤ m₁ := by
   have : n / (2 * t₀) ≤ n / t₀ - 1 := by
    rw [div_sub_one (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 * t₀ : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hN2t
    nlinarith
   linarith
  have : (#F₀ : ℝ) * (n / (2 * t₀)) ≤ n := le_trans (mul_le_mul_of_nonneg_left hm₁half (Nat.cast_nonneg _)) hupper0
  have : (#F₀ : ℝ) ≤ 2 * t₀ := by
   rw [mul_div_assoc', div_le_iff₀ (by positivity)] at this
   nlinarith
  exact_mod_cast this
 have hηn : 0 ≤ η * n := by positivity
 have hadm : Adm (η * n) ε θ R #F₀ m₁ := by
  refine hC (η * n) hηn #F₀ hF₀T m₁ ?_
  have h1 : C * (η * n) = n / (4 * t₀) := by simp only [η]; field_simp
  have h2 : C + 1 ≤ 3 * n / (4 * t₀) := by
   rw [le_div_iff₀ (by positivity)]; nlinarith
  have h3 : n / (4 * t₀) + 3 * n / (4 * t₀) = n / t₀ := by field_simp; ring
  nlinarith
 set g : ℝ := ε ^ 5 * p ^ 2 * n ^ 2 / 1024 - 4 * θ * (b * p) ^ 2 * n ^ 2
 have hg2 : ε ^ 5 * p ^ 2 * n ^ 2 / 2048 ≤ g := by
  have h1 : 4 * θ * (b * p) ^ 2 * n ^ 2 ≤ ε ^ 5 * p ^ 2 * n ^ 2 / 2048 := by
   have hbb : b ^ 2 ≤ (b + 1) ^ 2 := by nlinarith
   have e0 : 4 * θ₀ * b ^ 2 = ε ^ 5 * b ^ 2 / (2048 * (b + 1) ^ 2) := by
    simp only [hθ₀def]; field_simp; ring
   have : 4 * θ * b ^ 2 ≤ ε ^ 5 * b ^ 2 / (2048 * (b + 1) ^ 2) := by
    rw [← e0]; nlinarith [mul_le_mul_of_nonneg_right hθθ₀ (sq_nonneg b)]
   calc 4 * θ * (b * p) ^ 2 * n ^ 2 = (4 * θ * b ^ 2) * (p ^ 2 * n ^ 2) := by ring
     _ ≤ ε ^ 5 * b ^ 2 / (2048 * (b + 1) ^ 2) * (p ^ 2 * n ^ 2) :=
         mul_le_mul_of_nonneg_right this (by positivity)
     _ ≤ ε ^ 5 / 2048 * (p ^ 2 * n ^ 2) := by
         refine mul_le_mul_of_nonneg_right ?_ (by positivity)
         rw [div_le_div_iff₀ (by positivity) (by norm_num)]
         nlinarith [pow_pos hε 5]
     _ = ε ^ 5 * p ^ 2 * n ^ 2 / 2048 := by ring
  simp only [g]; linarith
 have hRg : (b * p) ^ 2 * n ^ 2 - (R + 1) * g < en G F₀.offDiag := by
  have h0 : 0 ≤ en G F₀.offDiag := sum_nonneg fun _ _ => by positivity
  have hR : 2048 * (b + 1) ^ 2 / ε ^ 5 ≤ R := Nat.le_ceil _
  have h1 : (b + 1) ^ 2 * p ^ 2 * n ^ 2 ≤ (R + 1) * g := by
   have hRe : 2048 * (b + 1) ^ 2 ≤ R * ε ^ 5 := by
    rw [div_le_iff₀ (by positivity)] at hR; exact hR
   have hgp : 0 ≤ g := le_trans (by positivity) hg2
   calc (b + 1) ^ 2 * p ^ 2 * n ^ 2 = (2048 * (b + 1) ^ 2) * (p ^ 2 * n ^ 2 / 2048) := by ring
     _ ≤ (R * ε ^ 5) * (p ^ 2 * n ^ 2 / 2048) := by gcongr
     _ = R * (ε ^ 5 * p ^ 2 * n ^ 2 / 2048) := by ring
     _ ≤ R * g := mul_le_mul_of_nonneg_left hg2 (Nat.cast_nonneg _)
     _ ≤ (R + 1) * g := by nlinarith
  have h2 : (b * p) ^ 2 * n ^ 2 < (b + 1) ^ 2 * p ^ 2 * n ^ 2 := by
   have : (b * p) ^ 2 * n ^ 2 = b ^ 2 * p ^ 2 * n ^ 2 := by ring
   rw [this]
   have hpn : 0 < p ^ 2 * n ^ 2 := by positivity
   nlinarith
  linarith
 have hcovR : (1 - κ) * n + R * θ * n ≤ #F₀ * m₁ := by
  have hR : (R : ℝ) ≤ 2048 * (b + 1) ^ 2 / ε ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h1 : (R : ℝ) * θ ≤ κ / 4 + θ := by
   calc (R : ℝ) * θ ≤ (2048 * (b + 1) ^ 2 / ε ^ 5 + 1) * θ := mul_le_mul_of_nonneg_right hR hθ.le
     _ = κ / 4 + θ := by simp only [hθdef, hθ₀def]; field_simp; ring
  have h2 : θ ≤ κ / 8 := by
   have : θ₀ ≤ 1 / 8 := le_trans hθle₀ (by nlinarith)
   simp only [hθdef]; nlinarith
  have h3 : (m₁ : ℝ) ≤ κ * n / 4 := by
   refine le_trans hm₁le ?_
   rw [div_le_iff₀ (by positivity)]
   nlinarith
  nlinarith
 have hθε : θ ≤ ε / 2 := le_trans hθle (by nlinarith)
 have hθ4 : θ / ε ≤ 1 / 4 := by
  rw [div_le_iff₀ hε]; nlinarith
 have hdevθ₀ : 4 * (θ₀ / ε) * (b * p) + 4 * θ₀ * (b * p) ≤ ε * p / 2 := by
  have hbb : b ≤ (b + 1) ^ 2 := by nlinarith
  have e1 : 4 * (θ₀ / ε) * b = ε ^ 4 * b / (2048 * (b + 1) ^ 2) := by
   simp only [hθ₀def]; field_simp; ring
  have e2 : 4 * θ₀ * b = ε ^ 5 * b / (2048 * (b + 1) ^ 2) := by simp only [hθ₀def]; field_simp; ring
  have h1 : ε ^ 4 * b / (2048 * (b + 1) ^ 2) ≤ ε / 4 := by
   rw [div_le_div_iff₀ (by positivity) (by norm_num)]
   have : ε ^ 4 ≤ ε := by
    calc ε ^ 4 = ε * ε ^ 3 := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hε.le hε1) hε.le
      _ = ε := mul_one ε
   nlinarith [pow_pos hε 4]
  have h2 : ε ^ 5 * b / (2048 * (b + 1) ^ 2) ≤ ε / 4 := by
   rw [div_le_div_iff₀ (by positivity) (by norm_num)]
   nlinarith [pow_pos hε 5]
  calc 4 * (θ₀ / ε) * (b * p) + 4 * θ₀ * (b * p) = (4 * (θ₀ / ε) * b) * p + (4 * θ₀ * b) * p := by ring
    _ = (ε ^ 4 * b / (2048 * (b + 1) ^ 2)) * p + (ε ^ 5 * b / (2048 * (b + 1) ^ 2)) * p := by
        rw [e1, e2]
    _ ≤ (ε / 4) * p + (ε / 4) * p := by gcongr
    _ = ε * p / 2 := by ring
 have hbp : 0 ≤ b * p := by positivity
 have hdevθ : 4 * (θ / ε) * (b * p) + 4 * θ * (b * p) ≤ ε * p / 2 := by
  have h1 : θ / ε ≤ θ₀ / ε := div_le_div_of_nonneg_right hθθ₀ hε.le
  have h2 : 4 * (θ / ε) * (b * p) ≤ 4 * (θ₀ / ε) * (b * p) :=
   mul_le_mul_of_nonneg_right (by linarith) hbp
  have h3 : 4 * θ * (b * p) ≤ 4 * θ₀ * (b * p) := mul_le_mul_of_nonneg_right (by linarith) hbp
  linarith
 obtain ⟨F, m, hFd, hFm, hεm, hcov, hreg, hmle⟩ := srl_iterate_L hbd hbp hp.le hε hε1 hθ.le hθε hθ4 hdevθ
  n le_rfl g rfl ((1 - κ) * n) (by nlinarith) R F₀ m₁ hF₀d hF₀m hadm hcovR hRg
 refine ⟨F, m, hFd, hFm, hεm, hcov, hreg, ?_⟩
 have : (m : ℝ) ≤ m₁ := by exact_mod_cast hmle
 linarith
end DPEnergy
namespace DPChernoff
open Finset
variable {β : Type*} [DecidableEq β]
theorem small_tail (E Q : Finset β) (hQ : Q ⊆ E) {p z : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
  (hQz : (#Q : ℝ) ≤ z) (hzp0 : 0 < z * p) (hzp : z * p ≤ 1) (k : ℕ) :
  ∑ S ∈ E.powerset.filter (fun S => k ≤ #(S ∩ Q)), wt E p S ≤ Real.exp 1 * (z * p) ^ k := by
 set l : ℝ := 1 / (z * p) with hl
 have hl1 : 1 ≤ l := by rw [hl, le_div_iff₀ hzp0]; linarith
 have h := markov_upper E Q hQ hp0.le hp1 (l := l) hl1 k
 refine h.trans ?_
 have hz0 : 0 < z := by
  by_contra hc; push_neg at hc; nlinarith
 have hbase : 0 ≤ 1 - p + p * l := by nlinarith
 have h1 : (1 - p + p * l) ^ #Q ≤ Real.exp (p * l * #Q) := by
  have : 1 - p + p * l ≤ Real.exp (p * l) := by
   have := Real.add_one_le_exp (p * l); linarith
  calc (1 - p + p * l) ^ #Q ≤ Real.exp (p * l) ^ #Q := pow_le_pow_left₀ hbase this _
    _ = Real.exp (p * l * #Q) := by rw [← Real.exp_nat_mul]; ring_nf
 have h2 : p * l * #Q ≤ 1 := by
  have : p * l = 1 / z := by rw [hl]; field_simp
  rw [this, div_mul_eq_mul_div, one_mul, div_le_one hz0]; exact hQz
 have h3 : Real.exp (p * l * #Q) ≤ Real.exp 1 := Real.exp_le_exp.mpr h2
 have hlk : 0 < l ^ k := pow_pos (by linarith) k
 rw [div_le_iff₀ hlk]
 have h4 : (z * p) ^ k * l ^ k = 1 := by
  rw [← mul_pow, hl, mul_one_div_cancel hzp0.ne', one_pow]
 calc (1 - p + p * l) ^ #Q ≤ Real.exp 1 := h1.trans h3
   _ = Real.exp 1 * ((z * p) ^ k * l ^ k) := by rw [h4, mul_one]
   _ = Real.exp 1 * (z * p) ^ k * l ^ k := by ring
end DPChernoff
namespace DPBlow
open Finset
variable {V : Type*} [DecidableEq V] {n : ℕ}
noncomputable def goodU (W : Finset (Finset V)) (P : Finset V) (g : ℕ) : Finset V :=
 ((W.filter fun I => ((g : ℕ) : ℝ) ≤ (#(I ∩ P) : ℝ)).biUnion id) ∩ P
lemma goodU_block (b : Fin n → Finset V) (hbd : ∀ a c, a ≠ c → Disjoint (b a) (b c))
  (W : Finset (Finset V)) (hWb : ∀ I ∈ W, ∃ j, I ⊆ b j) (P : Finset V) (g : ℕ) (j : Fin n) :
  goodU W P g ∩ b j ⊆ ((W.filter fun I => ((g : ℕ) : ℝ) ≤ (#(I ∩ P) : ℝ)).filter
   (fun I => I ⊆ b j)).biUnion id := by
 intro x hx
 obtain ⟨hxU, hxb⟩ := mem_inter.mp hx
 obtain ⟨hxG, _⟩ := mem_inter.mp hxU
 obtain ⟨I, hI, hxI⟩ := mem_biUnion.mp hxG
 obtain ⟨j', hj'⟩ := hWb I (mem_filter.mp hI).1
 have hjj : j' = j := by
  by_contra hc
  exact Finset.disjoint_left.mp (hbd j' j hc) (hj' hxI) hxb
 subst hjj
 exact mem_biUnion.mpr ⟨I, mem_filter.mpr ⟨hI, hj'⟩, hxI⟩
end DPBlow
namespace DPChernoff
open Finset
theorem mult_union {β γ : Type*} [DecidableEq β] (E : Finset β) (Pairs : Finset γ) (Q : γ → Finset β)
  (hQ : ∀ x ∈ Pairs, Q x ⊆ E) {p z : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
  (hQz : ∀ x ∈ Pairs, (#(Q x) : ℝ) ≤ z) (hzp0 : 0 < z * p) (hzp : z * p ≤ 1) (k : ℕ) :
  ∑ S ∈ E.powerset.filter (fun S => ∃ x ∈ Pairs, k ≤ #(S ∩ Q x)), wt E p S ≤
   #Pairs * (Real.exp 1 * (z * p) ^ k) := by
 classical
 have hw : ∀ S, 0 ≤ wt E p S := wt_nonneg hp0.le hp1
 have hsub : E.powerset.filter (fun S => ∃ x ∈ Pairs, k ≤ #(S ∩ Q x)) ⊆
   Pairs.biUnion fun x => E.powerset.filter (fun S => k ≤ #(S ∩ Q x)) := by
  intro S hS
  obtain ⟨hSE, x, hx, hk⟩ := mem_filter.mp hS
  exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hSE, hk⟩⟩
 have h1 := sum_le_sum_of_subset_of_nonneg (f := wt E p) hsub (fun S _ _ => hw S)
 refine h1.trans ((sum_biUnion_le' Pairs _ (wt E p) hw).trans ?_)
 rw [← nsmul_eq_mul, ← sum_const]
 exact sum_le_sum fun x hx => small_tail E (Q x) (hQ x hx) hp0 hp1 (hQz x hx) hzp0 hzp k
end DPChernoff
namespace DPSub
open Finset
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
def emb : {v // v ∈ R} ↪ V := Function.Embedding.subtype _
def Gs : SimpleGraph {v // v ∈ R} := G.comap (emb R)
instance : DecidableRel (Gs G R).Adj := fun a b => by unfold Gs; infer_instance
lemma interedges_map (U W : Finset {v // v ∈ R}) :
  #((Gs G R).interedges U W) = #(G.interedges (U.map (emb R)) (W.map (emb R))) := by
 unfold SimpleGraph.interedges Rel.interedges
 rw [← card_map (Function.Embedding.prodMap (emb R) (emb R))]
 congr 1
 ext ⟨a, b⟩
 simp only [mem_map, mem_filter, mem_product, Function.Embedding.prodMap, Prod.exists]
 constructor
 · rintro ⟨x, y, ⟨⟨hx, hy⟩, hxy⟩, h⟩
   simp only [Function.Embedding.coeFn_mk, Prod.map, Prod.mk.injEq] at h
   obtain ⟨rfl, rfl⟩ := h
   exact ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, hxy⟩
 · rintro ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, hxy⟩
   exact ⟨x, y, ⟨⟨hx, hy⟩, hxy⟩, rfl⟩
lemma edgeDensity_map (U W : Finset {v // v ∈ R}) :
  ((Gs G R).edgeDensity U W : ℝ) = G.edgeDensity (U.map (emb R)) (W.map (emb R)) := by
 unfold SimpleGraph.edgeDensity Rel.edgeDensity
 rw [card_map, card_map]
 have := interedges_map G R U W
 unfold SimpleGraph.interedges at this
 rw [this]
end DPSub
namespace DPSub
open Finset
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
lemma map_preimage (x : Finset {v // v ∈ R}) (U : Finset V) (hU : U ⊆ x.map (emb R)) :
  (x.filter fun a => emb R a ∈ U).map (emb R) = U := by
 ext v
 simp only [mem_map, mem_filter]
 constructor
 · rintro ⟨a, ⟨_, ha⟩, rfl⟩; exact ha
 · intro hv
   obtain ⟨a, ha, rfl⟩ := mem_map.mp (hU hv)
   exact ⟨a, ⟨ha, hv⟩, rfl⟩
theorem reg_map {ε p : ℝ} (x y : Finset {v // v ∈ R}) (h : DPEnergy.Reg (Gs G R) ε p x y) :
  DPEnergy.Reg G ε p (x.map (emb R)) (y.map (emb R)) := by
 rintro ⟨U, hU, W, hW, h1, h2, h3⟩
 apply h
 refine ⟨x.filter fun a => emb R a ∈ U, filter_subset _ _, y.filter fun a => emb R a ∈ W,
  filter_subset _ _, ?_, ?_, ?_⟩
 · have e : #(x.filter fun a => emb R a ∈ U) = #U := by
    rw [← card_map (emb R), map_preimage R x U hU]
   rw [e]; rw [card_map] at h1; exact h1
 · have e : #(y.filter fun a => emb R a ∈ W) = #W := by
    rw [← card_map (emb R), map_preimage R y W hW]
   rw [e]; rw [card_map] at h2; exact h2
 · rw [edgeDensity_map, edgeDensity_map, map_preimage R x U hU, map_preimage R y W hW]; exact h3
end DPSub
namespace DPSub
open Finset
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
theorem bounded_sub {q m₀ : ℝ}
  (hb : ∀ X ⊆ R, ∀ Y ⊆ R, Disjoint X Y → m₀ ≤ #X → m₀ ≤ #Y →
   (#(G.interedges X Y) : ℝ) ≤ q * #X * #Y) :
  DPEnergy.Bounded (Gs G R) q m₀ := by
 intro X Y hXY hX hY
 have hXs : X.map (emb R) ⊆ R := by
  intro v hv; obtain ⟨a, _, rfl⟩ := mem_map.mp hv; exact a.2
 have hYs : Y.map (emb R) ⊆ R := by
  intro v hv; obtain ⟨a, _, rfl⟩ := mem_map.mp hv; exact a.2
 have h := hb _ hXs _ hYs ((disjoint_map _).mpr hXY) (by rw [card_map]; exact hX)
  (by rw [card_map]; exact hY)
 rw [card_map, card_map] at h
 rw [interedges_map]
 exact h
end DPSub
namespace DPSub
open Finset
set_option maxHeartbeats 4000000 in
theorem srl_on_set (ε b κ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 ≤ b) (hκ : 0 < κ)
  (hκ1 : κ ≤ 1 / 2) (t₀ : ℕ) (ht₀ : 8 ≤ t₀) (ht₀κ : 4 ≤ κ * t₀) :
  ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
   (R : Finset V) (p : ℝ), 0 < p → n₀ ≤ #R →
   (∀ X ⊆ R, ∀ Y ⊆ R, Disjoint X Y → η * #R ≤ #X → η * #R ≤ #Y →
    (#(G.interedges X Y) : ℝ) ≤ b * p * #X * #Y) →
   ∃ (F : Finset (Finset V)) (m : ℕ), (∀ x ∈ F, x ⊆ R) ∧
    ((F : Set (Finset V)).PairwiseDisjoint id) ∧ (∀ x ∈ F, #x = m) ∧ η * #R ≤ ε * m ∧
    (1 - κ) * (#R : ℝ) ≤ #F * m ∧ (#(DPEnergy.irr G ε p F) : ℝ) < ε * #F ^ 2 ∧
    (m : ℝ) ≤ #R / t₀ := by
 obtain ⟨η, hη, n₀, hsrl⟩ := DPEnergy.sparse_regularity_cov ε b κ hε hε1 hb hκ hκ1 t₀ ht₀ ht₀κ
 refine ⟨η, hη, n₀, fun V _ G _ R p hp hn₀ hbd => ?_⟩
 classical
 have hcard : Fintype.card {v // v ∈ R} = #R := Fintype.card_coe R
 have hB : DPEnergy.Bounded (Gs G R) (b * p) (η * Fintype.card {v // v ∈ R}) := by
  rw [hcard]; exact bounded_sub G R hbd
 obtain ⟨F', m, hFd, hFm, hεm, hcov, hirr, hmle⟩ := hsrl {v // v ∈ R} (Gs G R) p hp
  (by rw [hcard]; exact hn₀) hB
 rw [hcard] at hεm hcov hmle
 set φ : Finset {v // v ∈ R} ↪ Finset V := (mapEmbedding (emb R)).toEmbedding with hφ
 have hφx : ∀ x, φ x = x.map (emb R) := fun x => rfl
 refine ⟨F'.map φ, m, ?_, ?_, ?_, hεm, ?_, ?_, hmle⟩
 · intro x hx
   obtain ⟨x', _, rfl⟩ := mem_map.mp hx
   intro v hv
   rw [hφx] at hv
   obtain ⟨a, _, rfl⟩ := mem_map.mp hv
   exact a.2
 · intro x hx y hy hxy
   obtain ⟨x', hx', rfl⟩ := mem_map.mp (mem_coe.mp hx)
   obtain ⟨y', hy', rfl⟩ := mem_map.mp (mem_coe.mp hy)
   have hne : x' ≠ y' := fun h => hxy (by rw [h])
   have := hFd hx' hy' hne
   simp only [Function.onFun, id, hφx] at this ⊢
   exact (disjoint_map _).mpr this
 · intro x hx
   obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
   rw [hφx, card_map]; exact hFm x' hx'
 · rw [card_map]; exact hcov
 · rw [card_map]
   refine lt_of_le_of_lt ?_ hirr
   have hsub : DPEnergy.irr G ε p (F'.map φ) ⊆
     (DPEnergy.irr (Gs G R) ε p F').map (Function.Embedding.prodMap φ φ) := by
    intro xy hxy
    unfold DPEnergy.irr at hxy ⊢
    obtain ⟨hoff, hnreg⟩ := mem_filter.mp hxy
    obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hoff
    obtain ⟨x', hx', hx'e⟩ := mem_map.mp hx
    obtain ⟨y', hy', hy'e⟩ := mem_map.mp hy
    refine mem_map.mpr ⟨(x', y'), mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx', hy', fun h => hne ?_⟩, ?_⟩, ?_⟩
    · rw [← hx'e, ← hy'e]; exact congrArg φ h
    · intro hreg
      apply hnreg
      have := reg_map G R x' y' hreg
      rw [← hx'e, ← hy'e]
      exact this
    · simp only [Function.Embedding.prodMap, Function.Embedding.coeFn_mk, Prod.map, hx'e, hy'e]
   have := card_le_card hsub
   rw [card_map] at this
   exact_mod_cast this
end DPSub
namespace DPBlow
open Finset
variable {V : Type*} [DecidableEq V] {n : ℕ}
set_option maxHeartbeats 4000000 in
theorem red_blocks' (R : SimpleGraph V) [DecidableRel R.Adj] (b : Fin n → Finset V)
  (hbd : ∀ a c, a ≠ c → Disjoint (b a) (b c)) (Ua Ub : Finset V) (S : Finset (Fin n × Fin n))
  (hS : S ⊆ Pr n)
  (hhalf : ∀ e ∈ S, #(Ua ∩ b e.1) * #(Ub ∩ b e.2) ≤
    2 * #(((Ua ∩ b e.1) ×ˢ (Ub ∩ b e.2)).filter fun uv => R.Adj uv.1 uv.2) ∧
   #(Ua ∩ b e.2) * #(Ub ∩ b e.1) ≤
    2 * #(((Ua ∩ b e.2) ×ˢ (Ub ∩ b e.1)).filter fun uv => R.Adj uv.1 uv.2)) :
  ∑ e ∈ S, bw b Ua Ub e ≤ 2 * (#((Ua ×ˢ Ub).filter fun uv => R.Adj uv.1 uv.2) : ℝ) := by
 set rD : Fin n → Fin n → Finset (V × V) := fun j h =>
  ((Ua ∩ b j) ×ˢ (Ub ∩ b h)).filter fun uv => R.Adj uv.1 uv.2 with hrD
 have hlt : ∀ e ∈ S, e.1 < e.2 := fun e he => by
  have := hS he; simp only [Pr, mem_filter, mem_univ, true_and] at this; exact this
 have hpair : ∀ e ∈ S, #(Ua ∩ b e.1) * #(Ub ∩ b e.2) + #(Ua ∩ b e.2) * #(Ub ∩ b e.1) ≤
   2 * #(rD e.1 e.2 ∪ rD e.2 e.1) := by
  intro e he
  have hne : e.1 ≠ e.2 := (hlt e he).ne
  obtain ⟨h1, h2⟩ := hhalf e he
  have hd : Disjoint (rD e.1 e.2) (rD e.2 e.1) :=
   disjoint_filter_filter (D_disj b hbd Ua Ub (fun h => hne (Prod.ext_iff.mp h).1))
  rw [card_union_of_disjoint hd]
  simp only [hrD]
  omega
 have hpd : (S : Set (Fin n × Fin n)).PairwiseDisjoint fun e => rD e.1 e.2 ∪ rD e.2 e.1 := by
  intro e he e' he' hee
  have h1 := hlt e he
  have h2 := hlt e' he'
  simp only [Function.onFun]
  refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨?_, ?_⟩,
   disjoint_union_right.mpr ⟨?_, ?_⟩⟩ <;>
   refine disjoint_filter_filter (D_disj b hbd Ua Ub ?_) <;> intro hc <;>
   simp only [Prod.mk.injEq] at hc
  · exact hee (Prod.ext hc.1 hc.2)
  · rw [hc.1, hc.2] at h1; exact absurd h1 (not_lt.mpr h2.le)
  · rw [hc.1, hc.2] at h1; exact absurd h1 (not_lt.mpr h2.le)
  · exact hee (Prod.ext hc.2 hc.1)
 have hsub : S.biUnion (fun e => rD e.1 e.2 ∪ rD e.2 e.1) ⊆
   (Ua ×ˢ Ub).filter fun uv => R.Adj uv.1 uv.2 := by
  intro uv huv
  obtain ⟨e, _, hx⟩ := mem_biUnion.mp huv
  rcases mem_union.mp hx with hx | hx <;>
  · obtain ⟨hD', hR⟩ := mem_filter.mp hx
    obtain ⟨hu, hv⟩ := mem_product.mp hD'
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp hu).1, (mem_inter.mp hv).1⟩, hR⟩
 have hN : ∑ e ∈ S, (#(Ua ∩ b e.1) * #(Ub ∩ b e.2) + #(Ua ∩ b e.2) * #(Ub ∩ b e.1)) ≤
   2 * #((Ua ×ˢ Ub).filter fun uv => R.Adj uv.1 uv.2) := by
  calc _ ≤ ∑ e ∈ S, 2 * #(rD e.1 e.2 ∪ rD e.2 e.1) := sum_le_sum hpair
    _ = 2 * #(S.biUnion (fun e => rD e.1 e.2 ∪ rD e.2 e.1)) := by
        rw [card_biUnion hpd, mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left 2 (card_le_card hsub)
 have hR : ∑ e ∈ S, bw b Ua Ub e =
   ((∑ e ∈ S, (#(Ua ∩ b e.1) * #(Ub ∩ b e.2) + #(Ua ∩ b e.2) * #(Ub ∩ b e.1)) : ℕ) : ℝ) := by
  push_cast; rfl
 rw [hR]
 exact_mod_cast hN
end DPBlow
namespace DPBlow
open Finset
variable {V : Type*} [DecidableEq V] {n : ℕ}
noncomputable def pcs (b : Fin n → Finset V) (W : Finset (Finset V)) (P : Finset V) (g : ℕ)
  (j : Fin n) : Finset (Finset V) :=
 (((W.filter fun I => ((g : ℕ) : ℝ) ≤ (#(I ∩ P) : ℝ)).filter fun I => I ⊆ b j)).image fun I => I ∩ P
lemma goodU_eq (b : Fin n → Finset V) (hbd : ∀ a c, a ≠ c → Disjoint (b a) (b c))
  (W : Finset (Finset V)) (hWb : ∀ I ∈ W, ∃ j, I ⊆ b j) (P : Finset V) (g : ℕ) (j : Fin n) :
  goodU W P g ∩ b j = (pcs b W P g j).biUnion id := by
 ext x
 constructor
 · intro hx
   have hxP : x ∈ P := (mem_inter.mp (mem_inter.mp hx).1).2
   obtain ⟨I, hI, hxI⟩ := mem_biUnion.mp (goodU_block b hbd W hWb P g j hx)
   exact mem_biUnion.mpr ⟨I ∩ P, mem_image_of_mem _ hI, mem_inter.mpr ⟨hxI, hxP⟩⟩
 · intro hx
   obtain ⟨Q, hQ, hxQ⟩ := mem_biUnion.mp hx
   obtain ⟨I, hI, rfl⟩ := mem_image.mp hQ
   obtain ⟨hIG, hIb⟩ := mem_filter.mp hI
   obtain ⟨hxI, hxP⟩ := mem_inter.mp hxQ
   exact mem_inter.mpr ⟨mem_inter.mpr ⟨mem_biUnion.mpr ⟨I, hIG, hxI⟩, hxP⟩, hIb hxI⟩
lemma pcs_disj (b : Fin n → Finset V) (W : Finset (Finset V))
  (hWd : ∀ I ∈ W, ∀ I' ∈ W, I ≠ I' → Disjoint I I') (P : Finset V) (g : ℕ) (j : Fin n) :
  ∀ Q ∈ pcs b W P g j, ∀ Q' ∈ pcs b W P g j, Q ≠ Q' → Disjoint Q Q' := by
 intro Q hQ Q' hQ' hne
 obtain ⟨I, hI, rfl⟩ := mem_image.mp hQ
 obtain ⟨I', hI', rfl⟩ := mem_image.mp hQ'
 have hII : I ≠ I' := fun h => hne (by rw [h])
 exact disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left
  (hWd I (mem_filter.mp (mem_filter.mp hI).1).1 I' (mem_filter.mp (mem_filter.mp hI').1).1 hII))
set_option maxHeartbeats 4000000 in
theorem densifier_density (R Bl : SimpleGraph V) (b : Fin n → Finset V)
  (hbd : ∀ a c, a ≠ c → Disjoint (b a) (b c)) (C C' : ℕ)
  (S : Finset (Fin n × Fin n)) (hS : S ⊆ Pr n) {p β : ℝ} (m : ℕ)
  (hhost : ∀ U ⊆ univ.biUnion b, ∀ U' ⊆ univ.biUnion b, β * m / 2 ≤ #U → β * m / 2 ≤ #U' →
   p * (β * m / 2 * (β * m / 2 - C)) / 4 < ∑ e ∈ S, bw b U U' e)
  (hcol : ∀ e ∈ S, ∀ u ∈ b e.1, ∀ v ∈ b e.2, R.Adj u v ∨ Bl.Adj u v)
  (Pa Pb : Finset V) (Wa Wb : Finset (Finset V))
  (hWa : ∀ I ∈ Wa, ∃ j, I ⊆ b j) (hWb : ∀ I ∈ Wb, ∃ j, I ⊆ b j)
  (hWaC : ∀ I ∈ Wa, #I ≤ C') (hWbC : ∀ I ∈ Wb, #I ≤ C')
  (hWad : ∀ I ∈ Wa, ∀ I' ∈ Wa, I ≠ I' → Disjoint I I')
  (hWbd : ∀ I ∈ Wb, ∀ I' ∈ Wb, I ≠ I' → Disjoint I I')
  (s : ℕ)
  (hlink : ∀ I ∈ Wa, ∀ I' ∈ Wb, ∀ A ⊆ I, ∀ B ⊆ I', #A = s → #B = s →
   ¬ ∀ a ∈ A, ∀ c ∈ B, Bl.Adj a c)
  (g : ℕ) (hga : β * m ≤ #((Wa.biUnion id) ∩ Pa)) (hgb : β * m ≤ #((Wb.biUnion id) ∩ Pb))
  (hWag : (#Wa : ℝ) * g ≤ β * m / 2) (hWbg : (#Wb : ℝ) * g ≤ β * m / 2)
  (m' : ℕ) (hm' : 0 < m'.choose s)
  (hnum : ∀ x y : ℕ, g ≤ x → x ≤ C' → g ≤ y → y ≤ C' →
   2 * ((s - 1) * x.choose s * x + y * m' * m'.choose s) ≤ x * y * m'.choose s) :
  p * (β * m / 2 * (β * m / 2 - C)) / 8 < #((Pa ×ˢ Pb).filter fun uv => R.Adj uv.1 uv.2) := by
 classical
 set Ua := goodU Wa Pa g
 set Ub := goodU Wb Pb g
 have hUa : Ua ⊆ univ.biUnion b := by
  intro x hx
  obtain ⟨hxG, _⟩ := mem_inter.mp hx
  obtain ⟨I, hI, hxI⟩ := mem_biUnion.mp hxG
  obtain ⟨j, hj⟩ := hWa I (mem_filter.mp hI).1
  exact mem_biUnion.mpr ⟨j, mem_univ _, hj hxI⟩
 have hUb : Ub ⊆ univ.biUnion b := by
  intro x hx
  obtain ⟨hxG, _⟩ := mem_inter.mp hx
  obtain ⟨I, hI, hxI⟩ := mem_biUnion.mp hxG
  obtain ⟨j, hj⟩ := hWb I (mem_filter.mp hI).1
  exact mem_biUnion.mpr ⟨j, mem_univ _, hj hxI⟩
 have hθa : β * m / 2 ≤ #Ua := DP522.claim5 Wa Pa (Nat.cast_nonneg g) hga hWag
 have hθb : β * m / 2 ≤ #Ub := DP522.claim5 Wb Pb (Nat.cast_nonneg g) hgb hWbg
 have hbl : ∀ j h, (∀ u ∈ b j, ∀ v ∈ b h, R.Adj u v ∨ Bl.Adj u v) →
   #(Ua ∩ b j) * #(Ub ∩ b h) ≤
    2 * #(((Ua ∩ b j) ×ˢ (Ub ∩ b h)).filter fun uv => R.Adj uv.1 uv.2) := by
  intro j h hc
  have ea : Ua ∩ b j = (pcs b Wa Pa g j).biUnion id := goodU_eq b hbd Wa hWa Pa g j
  have eb : Ub ∩ b h = (pcs b Wb Pb g h).biUnion id := goodU_eq b hbd Wb hWb Pb g h
  rw [ea, eb]
  refine pieces_half R _ _ (pcs_disj b Wa hWad Pa g j) (pcs_disj b Wb hWbd Pb g h) ?_
  intro Q hQ Q' hQ'
  obtain ⟨I, hI, rfl⟩ := mem_image.mp hQ
  obtain ⟨I', hI', rfl⟩ := mem_image.mp hQ'
  obtain ⟨hIG, hIb⟩ := mem_filter.mp hI
  obtain ⟨hIG', hIb'⟩ := mem_filter.mp hI'
  obtain ⟨hIW, hIg⟩ := mem_filter.mp hIG
  obtain ⟨hIW', hIg'⟩ := mem_filter.mp hIG'
  have hg1 : g ≤ #(I ∩ Pa) := by exact_mod_cast hIg
  have hg2 : g ≤ #(I' ∩ Pb) := by exact_mod_cast hIg'
  have := pair_red R Bl (I ∩ Pa) (I' ∩ Pb) s m'
   (fun u hu v hv => hc u (hIb (mem_inter.mp hu).1) v (hIb' (mem_inter.mp hv).1))
   (fun A hA B hB => hlink I hIW I' hIW' A (hA.trans inter_subset_left) B
    (hB.trans inter_subset_left)) hm'
   (hnum _ _ hg1 ((card_le_card inter_subset_left).trans (hWaC I hIW)) hg2
    ((card_le_card inter_subset_left).trans (hWbC I' hIW')))
  convert this
 have h1 := hhost Ua hUa Ub hUb hθa hθb
 have h2 := red_blocks' R b hbd Ua Ub S hS (fun e he => ⟨hbl e.1 e.2 (hcol e he),
  hbl e.2 e.1 (fun u hu v hv => (hcol e he v hv u hu).imp (fun h => h.symm) (fun h => h.symm))⟩)
 have h3 : #((Ua ×ˢ Ub).filter fun uv => R.Adj uv.1 uv.2) ≤
   #((Pa ×ˢ Pb).filter fun uv => R.Adj uv.1 uv.2) :=
  card_le_card (filter_subset_filter _ (product_subset_product inter_subset_right inter_subset_right))
 have h4 : (#((Ua ×ˢ Ub).filter fun uv => R.Adj uv.1 uv.2) : ℝ) ≤
   #((Pa ×ˢ Pb).filter fun uv => R.Adj uv.1 uv.2) := by exact_mod_cast h3
 have h5 : p * (β * m / 2 * (β * m / 2 - C)) / 8 <
   (#((Pa ×ˢ Pb).filter fun uv => R.Adj uv.1 uv.2) : ℝ) := by linarith
 convert h5
end DPBlow
namespace DP522
open Finset
def Agr {V : Type*} {n : ℕ} (b : Fin n → Finset V) (S : Finset (Fin n × Fin n)) : SimpleGraph V :=
 SimpleGraph.fromRel fun u v => ∃ e ∈ S, u ∈ b e.1 ∧ v ∈ b e.2
open Classical in
set_option maxHeartbeats 4000000 in
theorem lemma522_det {V κ : Type*} [DecidableEq V] (R Bl : SimpleGraph V)
  (nn : κ → ℕ) (b : ∀ i, Fin (nn i) → Finset V) (S : ∀ i, Finset (Fin (nn i) × Fin (nn i)))
  (C C' s k g m m' : ℕ) {p q ε β : ℝ} (hβ : 0 < β) (Z : Finset κ) (hZ : Z.Nonempty)
  (hS : ∀ i ∈ Z, S i ⊆ DPBlow.Pr (nn i))
  (hbd : ∀ i ∈ Z, ∀ a c, a ≠ c → Disjoint (b i a) (b i c))
  (hhost : ∀ i ∈ Z, ∀ U ⊆ univ.biUnion (b i), ∀ U' ⊆ univ.biUnion (b i), β * m / 2 ≤ #U →
   β * m / 2 ≤ #U' → p * (β * m / 2 * (β * m / 2 - C)) / 4 < ∑ e ∈ S i, DPBlow.bw (b i) U U' e)
  (hcol : ∀ i ∈ Z, ∀ e ∈ S i, ∀ u ∈ b i e.1, ∀ v ∈ b i e.2, R.Adj u v ∨ Bl.Adj u v)
  (hmult : ∀ u v, #(Z.filter fun i => (Agr (b i) (S i)).Adj u v) ≤ k)
  (W : κ → Fin 21 → Finset (Finset V))
  (hWb : ∀ i ∈ Z, ∀ a, ∀ I ∈ W i a, ∃ j, I ⊆ b i j)
  (hWC : ∀ i ∈ Z, ∀ a, ∀ I ∈ W i a, #I ≤ C')
  (hWd : ∀ i ∈ Z, ∀ a, ∀ I ∈ W i a, ∀ I' ∈ W i a, I ≠ I' → Disjoint I I')
  (hlink : ∀ i ∈ Z, ∀ a c, a ≠ c → ∀ I ∈ W i a, ∀ I' ∈ W i c, ∀ A ⊆ I, ∀ B ⊆ I', #A = s → #B = s →
   ¬ ∀ x ∈ A, ∀ y ∈ B, Bl.Adj x y)
  (hWg : ∀ i ∈ Z, ∀ a, (#(W i a) : ℝ) * g ≤ β * m / 2) (hm' : 0 < m'.choose s)
  (hnum : ∀ x y : ℕ, g ≤ x → x ≤ C' → g ≤ y → y ≤ C' →
   2 * ((s - 1) * x.choose s * x + y * m' * m'.choose s) ≤ x * y * m'.choose s)
  (F : Finset (Finset V)) (hF : 0 < #F) (hFm : ∀ x ∈ F, #x = m)
  (hirr : (#(DPEnergy.irr R ε q F) : ℝ) ≤ ε * #F ^ 2) (hFε : 1 ≤ ε * #F)
  (hsmall : 882 * ε ≤ β ^ 21 / 2) (hT : 0 ≤ p * (β * m / 2 * (β * m / 2 - C)) / 8)
  (hXbig : ∀ i ∈ Z, ∀ a, 2 * β * #F * m < #((W i a).biUnion id ∩ F.biUnion id)) :
  ∃ τ : Fin 21 → Finset V, (∀ a, τ a ∈ F) ∧ ∀ a c, a ≠ c → τ a ≠ τ c ∧
   DPEnergy.Reg R ε q (τ a) (τ c) ∧
   β ^ 21 / 2 * #Z * (p * (β * m / 2 * (β * m / 2 - C)) / 8) ≤
    k * (#((τ a ×ˢ τ c).filter fun uv => R.Adj uv.1 uv.2) : ℝ) := by
 set irrP : Finset V → Finset V → Prop := fun x y => ¬ DPEnergy.Reg R ε q x y with hirrP
 have hcount : (#((F ×ˢ F).filter fun r => irrP r.1 r.2 ∨ r.1 = r.2) : ℝ) ≤ (2 * ε) * #F ^ 2 := by
  have hsub : ((F ×ˢ F).filter fun r => irrP r.1 r.2 ∨ r.1 = r.2) ⊆
    DPEnergy.irr R ε q F ∪ F.diag := by
   intro r hr
   obtain ⟨h1, h2⟩ := mem_filter.mp hr
   obtain ⟨ha, hc⟩ := mem_product.mp h1
   by_cases he : r.1 = r.2
   · exact mem_union_right _ (mem_diag.mpr ⟨ha, he⟩)
   · refine mem_union_left _ ?_
     unfold DPEnergy.irr
     exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha, hc, he⟩, h2.resolve_right he⟩
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [diag_card] at h1
  have h2 : (#((F ×ˢ F).filter fun r => irrP r.1 r.2 ∨ r.1 = r.2) : ℝ) ≤
    #(DPEnergy.irr R ε q F) + #F := by exact_mod_cast h1
  have h3 : (0 : ℝ) < #F := by exact_mod_cast hF
  nlinarith
 obtain ⟨τ, hτF, hτ, hτZ⟩ := select21 F m hFm irrP hβ hcount (by linarith) Z hZ hF
  (fun i a => (W i a).biUnion id ∩ F.biUnion id) (fun i _ a => inter_subset_right) hXbig
 refine ⟨τ, hτF, fun a c hac => ?_⟩
 obtain ⟨hreg, hne⟩ := hτ a c hac
 refine ⟨hne, not_not.mp hreg, ?_⟩
 set Z' := Z.filter fun i => ∀ a, β * m ≤ (#(τ a ∩ ((W i a).biUnion id ∩ F.biUnion id)) : ℝ)
 have hZ'Z : Z' ⊆ Z := filter_subset _ _
 have hper : ∀ i ∈ Z', p * (β * m / 2 * (β * m / 2 - C)) / 8 ≤
   (#((τ a ×ˢ τ c).filter fun uv => R.Adj uv.1 uv.2 ∧ (Agr (b i) (S i)).Adj uv.1 uv.2) : ℝ) := by
  intro i hi
  obtain ⟨hiZ, hal⟩ := mem_filter.mp hi
  have hbig : ∀ a, β * m ≤ (#((W i a).biUnion id ∩ τ a) : ℝ) := fun a => by
   refine (hal a).trans ?_
   have : τ a ∩ ((W i a).biUnion id ∩ F.biUnion id) ⊆ (W i a).biUnion id ∩ τ a := fun x hx =>
    mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).2).1, (mem_inter.mp hx).1⟩
   exact_mod_cast card_le_card this
  have hcol' : ∀ e ∈ S i, ∀ u ∈ b i e.1, ∀ v ∈ b i e.2,
    (R ⊓ Agr (b i) (S i)).Adj u v ∨ Bl.Adj u v := by
   intro e he u hu v hv
   rcases hcol i hiZ e he u hu v hv with h | h
   · refine Or.inl ⟨h, (SimpleGraph.fromRel_adj _ _ _).mpr ⟨h.ne, Or.inl ⟨e, he, hu, hv⟩⟩⟩
   · exact Or.inr h
  have := DPBlow.densifier_density (R ⊓ Agr (b i) (S i)) Bl (b i) (hbd i hiZ) C C' (S i) (hS i hiZ) m
   (hhost i hiZ) hcol' (τ a) (τ c) (W i a) (W i c) (hWb i hiZ a) (hWb i hiZ c) (hWC i hiZ a)
   (hWC i hiZ c) (hWd i hiZ a) (hWd i hiZ c) s (hlink i hiZ a c hac) g (hbig a) (hbig c)
   (hWg i hiZ a) (hWg i hiZ c) m' hm' hnum
  refine this.le.trans (le_of_eq ?_)
  norm_cast
  congr 1
  ext uv
  simp only [mem_filter, SimpleGraph.inf_adj]
 have hsum := DPBlow.mult_sum Z' (τ a ×ˢ τ c) (fun uv => R.Adj uv.1 uv.2)
  (fun i uv => (Agr (b i) (S i)).Adj uv.1 uv.2) k
  (fun uv _ _ => (card_le_card (filter_subset_filter _ hZ'Z)).trans (hmult uv.1 uv.2))
 have hsumR : ∑ i ∈ Z', (#((τ a ×ˢ τ c).filter fun uv => R.Adj uv.1 uv.2 ∧
   (Agr (b i) (S i)).Adj uv.1 uv.2) : ℝ) ≤
   k * (#((τ a ×ˢ τ c).filter fun uv => R.Adj uv.1 uv.2) : ℝ) := by exact_mod_cast hsum
 have hlow := sum_le_sum hper
 rw [sum_const, nsmul_eq_mul] at hlow
 have hZ'c := mul_le_mul_of_nonneg_right hτZ hT
 linarith
end DP522
namespace DPBlow
open Finset DPChernoff
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (nn : κ → ℕ)
def Eall : Finset (Σ i, Fin (nn i) × Fin (nn i)) := univ.sigma fun i => Pr (nn i)
def slice (S : Finset (Σ i, Fin (nn i) × Fin (nn i))) (i : κ) : Finset (Fin (nn i) × Fin (nn i)) :=
 (Pr (nn i)).filter fun e => (⟨i, e⟩ : Σ i, Fin (nn i) × Fin (nn i)) ∈ S
lemma slice_subset (S : Finset (Σ i, Fin (nn i) × Fin (nn i))) (i : κ) : slice nn S i ⊆ Pr (nn i) :=
 filter_subset _ _
lemma wt_map {β γ : Type*} [DecidableEq β] [DecidableEq γ] (f : β ↪ γ) (E S : Finset β) (p : ℝ) :
  wt (E.map f) p (S.map f) = wt E p S := by
 unfold wt
 rw [← Finset.map_sdiff, card_map, card_map]
theorem slice_marginal (p : ℝ) (i : κ) (T : Finset (Finset (Fin (nn i) × Fin (nn i))))
  (hT : T ⊆ (Pr (nn i)).powerset) :
  ∑ S ∈ (Eall nn).powerset.filter (fun S => slice nn S i ∈ T), wt (Eall nn) p S =
   ∑ S' ∈ T, wt (Pr (nn i)) p S' := by
 set f : (Fin (nn i) × Fin (nn i)) ↪ (Σ i, Fin (nn i) × Fin (nn i)) :=
  Function.Embedding.sigmaMk (β := fun i => Fin (nn i) × Fin (nn i)) i with hf
 set U' := (Pr (nn i)).map f with hU'
 have hU'E : U' ⊆ Eall nn := by
  intro x hx
  obtain ⟨e, he, rfl⟩ := mem_map.mp hx
  exact mem_sigma.mpr ⟨mem_univ _, he⟩
 set T' := T.map (mapEmbedding f).toEmbedding with hT'
 have hT'U : T' ⊆ U'.powerset := by
  intro x hx
  obtain ⟨S', hS', rfl⟩ := mem_map.mp hx
  exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp (hT hS')))
 have hsl : ∀ S, S ∩ U' = (slice nn S i).map f := by
  intro S
  ext x
  simp only [mem_inter, hU', mem_map, slice, mem_filter]
  constructor
  · rintro ⟨hx, e, he, rfl⟩; exact ⟨e, ⟨he, hx⟩, rfl⟩
  · rintro ⟨e, ⟨he, hx⟩, rfl⟩; exact ⟨hx, e, he, rfl⟩
 have hfilt : (Eall nn).powerset.filter (fun S => slice nn S i ∈ T) =
   (Eall nn).powerset.filter (fun S => S ∩ U' ∈ T') := by
  refine filter_congr fun S _ => ?_
  rw [hsl, hT', mem_map]
  constructor
  · intro h; exact ⟨_, h, rfl⟩
  · rintro ⟨S', hS', h⟩
    have : S' = slice nn S i := (mapEmbedding f).injective h
    rwa [← this]
 rw [hfilt, DPKLR.wt_marginal (Eall nn) U' hU'E p T' hT'U, hT', sum_map]
 exact sum_congr rfl fun S' _ => wt_map f _ _ p
end DPBlow
namespace DPBlow
open Finset DPChernoff
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (nn : κ → ℕ) {V : Type*} [DecidableEq V]
def Quv (b : ∀ i, Fin (nn i) → Finset V) (u v : V) : Finset (Σ i, Fin (nn i) × Fin (nn i)) :=
 (Eall nn).filter fun x => (u ∈ b x.1 x.2.1 ∧ v ∈ b x.1 x.2.2) ∨ (v ∈ b x.1 x.2.1 ∧ u ∈ b x.1 x.2.2)
lemma card_Quv (b : ∀ i, Fin (nn i) → Finset V)
  (hbd : ∀ i, ∀ a c, a ≠ c → Disjoint (b i a) (b i c)) (u v : V) :
  #(Quv nn b u v) ≤ Fintype.card κ := by
 rw [← card_univ]
 refine card_le_card_of_injOn (fun x => x.1) (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
 rintro ⟨i, e⟩ hx ⟨i', e'⟩ hy (rfl : i = i')
 have key : ∀ (w : V) (a c : Fin (nn i)), w ∈ b i a → w ∈ b i c → a = c := fun w a c h1 h2 => by
  by_contra hc; exact Finset.disjoint_left.mp (hbd i a c hc) h1 h2
 obtain ⟨h1, h2⟩ := mem_filter.mp (mem_coe.mp hx)
 obtain ⟨h1', h2'⟩ := mem_filter.mp (mem_coe.mp hy)
 have hl : e.1 < e.2 := by
  have := (mem_sigma.mp h1).2; simp only [Pr, mem_filter, mem_univ, true_and] at this; exact this
 have hl' : e'.1 < e'.2 := by
  have := (mem_sigma.mp h1').2; simp only [Pr, mem_filter, mem_univ, true_and] at this; exact this
 have he : e = e' := by
  rcases h2 with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases h2' with ⟨q1, q2⟩ | ⟨q1, q2⟩
  · exact Prod.ext (key u _ _ p1 q1) (key v _ _ p2 q2)
  · have a1 := key u _ _ p1 q2
    have a2 := key v _ _ p2 q1
    rw [a1, a2] at hl; exact absurd hl (not_lt.mpr hl'.le)
  · have a1 := key v _ _ p1 q2
    have a2 := key u _ _ p2 q1
    rw [a1, a2] at hl; exact absurd hl (not_lt.mpr hl'.le)
  · exact Prod.ext (key v _ _ p1 q1) (key u _ _ p2 q2)
 rw [he]
open Classical in
lemma mult_le (b : ∀ i, Fin (nn i) → Finset V) (S : Finset (Σ i, Fin (nn i) × Fin (nn i))) (u v : V) :
  #(univ.filter fun i => (DP522.Agr (b i) (slice nn S i)).Adj u v) ≤ #(S ∩ Quv nn b u v) := by
 have hsub : (univ.filter fun i => (DP522.Agr (b i) (slice nn S i)).Adj u v) ⊆
   (S ∩ Quv nn b u v).image fun x => x.1 := by
  intro i hi
  have h := ((SimpleGraph.fromRel_adj _ _ _).mp (mem_filter.mp hi).2).2
  rcases h with ⟨e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩ <;>
  · obtain ⟨hP, hS⟩ := mem_filter.mp he
    refine mem_image.mpr ⟨⟨i, e⟩, mem_inter.mpr ⟨hS, mem_filter.mpr
     ⟨mem_sigma.mpr ⟨mem_univ _, hP⟩, ?_⟩⟩, rfl⟩
    first
     | exact Or.inl ⟨h1, h2⟩
     | exact Or.inr ⟨h1, h2⟩
 exact (card_le_card hsub).trans card_image_le
open Classical in
theorem lemma520 [Fintype V] (b : ∀ i, Fin (nn i) → Finset V)
  (hbd : ∀ i, ∀ a c, a ≠ c → Disjoint (b i a) (b i c)) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
  (hz : 0 < Fintype.card κ) (hzp : Fintype.card κ * p ≤ 1) :
  ∑ S ∈ (Eall nn).powerset.filter (fun S => ∃ u v : V, 6 ≤
    #(univ.filter fun i => (DP522.Agr (b i) (slice nn S i)).Adj u v)), wt (Eall nn) p S ≤
   (Fintype.card V : ℝ) ^ 2 * (Real.exp 1 * (Fintype.card κ * p) ^ 6) := by
 have hzR : (0 : ℝ) < Fintype.card κ := by exact_mod_cast hz
 have h := mult_union (Eall nn) (univ : Finset (V × V)) (fun uv => Quv nn b uv.1 uv.2)
  (fun _ _ => filter_subset _ _) hp0 hp1 (z := Fintype.card κ)
  (fun uv _ => by exact_mod_cast card_Quv nn b hbd uv.1 uv.2) (mul_pos hzR hp0) hzp 6
 have hsub : (Eall nn).powerset.filter (fun S => ∃ u v : V, 6 ≤
   #(univ.filter fun i => (DP522.Agr (b i) (slice nn S i)).Adj u v)) ⊆
   (Eall nn).powerset.filter (fun S => ∃ x ∈ (univ : Finset (V × V)), 6 ≤ #(S ∩ Quv nn b x.1 x.2)) := by
  intro S hS
  obtain ⟨h1, u, v, h2⟩ := mem_filter.mp hS
  exact mem_filter.mpr ⟨h1, (u, v), mem_univ _, h2.trans (mult_le nn b S u v)⟩
 refine (sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => wt_nonneg hp0.le hp1 S).trans ?_
 rw [card_univ, Fintype.card_prod] at h
 push_cast at h
 rw [sq]
 convert h
end DPBlow
namespace DPWeighted
open Finset DPChernoff
theorem weighted_upper_M {β : Type*} [DecidableEq β] (E : Finset β) (w : β → ℝ) {W : ℝ} (hW : 0 < W)
  (hw : ∀ i ∈ E, 0 ≤ w i ∧ w i ≤ W) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (M : ℝ)
  (hM : p * (∑ i ∈ E, w i) ≤ M) :
  ∑ S ∈ E.powerset.filter (fun S => 4 * M ≤ ∑ i ∈ S, w i), wt E p S ≤ Real.exp (-(2 * M / W)) := by
 set y : β → ℝ := fun i => Real.exp (w i / W)
 have hwt : ∀ S, 0 ≤ wt E p S := wt_nonneg hp0 hp1
 have hprod : ∀ S : Finset β, ∏ i ∈ S, y i = Real.exp ((∑ i ∈ S, w i) / W) := by
  intro S; rw [← Real.exp_sum, sum_div]
 have hmark : ∑ S ∈ E.powerset.filter (fun S => 4 * M ≤ ∑ i ∈ S, w i), wt E p S ≤
   (∏ i ∈ E, (1 - p + p * y i)) / Real.exp (4 * M / W) := by
  rw [le_div_iff₀ (Real.exp_pos _), sum_mul, ← mgf_weighted E p y]
  calc ∑ S ∈ E.powerset.filter (fun S => 4 * M ≤ ∑ i ∈ S, w i), wt E p S * Real.exp (4 * M / W)
      ≤ ∑ S ∈ E.powerset.filter (fun S => 4 * M ≤ ∑ i ∈ S, w i), wt E p S * ∏ i ∈ S, y i := by
        refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (hwt S)
        rw [hprod]
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mem_filter.mp hS).2 hW.le)
    _ ≤ ∑ S ∈ E.powerset, wt E p S * ∏ i ∈ S, y i :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
          mul_nonneg (hwt S) (prod_nonneg fun i _ => (Real.exp_pos _).le)
 have hP : ∏ i ∈ E, (1 - p + p * y i) ≤ Real.exp (2 * M / W) := by
  calc ∏ i ∈ E, (1 - p + p * y i) ≤ ∏ i ∈ E, Real.exp (2 * p * w i / W) := by
        refine prod_le_prod (fun i _ => ?_) fun i hi => ?_
        · have : 0 ≤ y i := (Real.exp_pos _).le
          nlinarith
        · obtain ⟨hw0, hwW⟩ := hw i hi
          have ht0 : 0 ≤ w i / W := div_nonneg hw0 hW.le
          have ht1 : w i / W ≤ 1 := (div_le_one hW).mpr hwW
          have hy : y i ≤ 1 + 2 * (w i / W) := by
            have h := Real.abs_exp_sub_one_sub_id_le (x := w i / W) (by rw [abs_of_nonneg ht0]; exact ht1)
            have h2 := (abs_le.mp h).2
            simp only [y]; nlinarith
          have h2 := mul_le_mul_of_nonneg_left hy hp0
          have e : 2 * p * w i / W = p * (2 * (w i / W)) := by ring
          have h3 := Real.add_one_le_exp (2 * p * w i / W)
          rw [e] at h3 ⊢
          linarith
    _ = Real.exp (2 * (p * ∑ i ∈ E, w i) / W) := by
        rw [← Real.exp_sum]; congr 1
        rw [mul_sum, mul_sum, sum_div]
        exact sum_congr rfl fun i _ => by ring
    _ ≤ Real.exp (2 * M / W) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hW.le)
 refine hmark.trans ?_
 rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
 refine hP.trans (Real.exp_le_exp.mpr (le_of_eq ?_))
 ring
end DPWeighted
namespace DPBlow
open Finset DPChernoff
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (nn : κ → ℕ) {V : Type*} [DecidableEq V]
def bwA (b : ∀ i, Fin (nn i) → Finset V) (X Y : Finset V) (x : Σ i, Fin (nn i) × Fin (nn i)) : ℝ :=
 bw (b x.1) X Y x.2
lemma sum_bwA_le (b : ∀ i, Fin (nn i) → Finset V)
  (hbd : ∀ i, ∀ a c, a ≠ c → Disjoint (b i a) (b i c)) (X Y : Finset V) :
  ∑ x ∈ Eall nn, bwA nn b X Y x ≤ Fintype.card κ * (#X * #Y) := by
 unfold Eall
 rw [sum_sigma, ← nsmul_eq_mul, ← card_univ, ← sum_const]
 refine sum_le_sum fun i _ => ?_
 simp only [bwA]
 rw [sum_bw]
 have h1 := sum_inter_le (b i) (hbd i) X
 have h2 := sum_inter_le (b i) (hbd i) Y
 have h3 : 0 ≤ ∑ a, (#(X ∩ b i a) : ℝ) * #(Y ∩ b i a) := sum_nonneg fun _ _ => by positivity
 have h4 := mul_le_mul h1 h2 (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
 linarith
def Atot (b : ∀ i, Fin (nn i) → Finset V) (S : Finset (Σ i, Fin (nn i) × Fin (nn i))) :
  SimpleGraph V := ⨆ i, DP522.Agr (b i) (slice nn S i)
open Classical in
lemma interedges_le (b : ∀ i, Fin (nn i) → Finset V) (S : Finset (Σ i, Fin (nn i) × Fin (nn i)))
  (hS : S ⊆ Eall nn) (X Y : Finset V) :
  (#((Atot nn b S).interedges X Y) : ℝ) ≤ ∑ x ∈ S, bwA nn b X Y x := by
 have hsub : (Atot nn b S).interedges X Y ⊆ S.biUnion fun x =>
   ((X ∩ b x.1 x.2.1) ×ˢ (Y ∩ b x.1 x.2.2)) ∪ ((X ∩ b x.1 x.2.2) ×ˢ (Y ∩ b x.1 x.2.1)) := by
  intro uv huv
  rw [SimpleGraph.interedges, Rel.mem_interedges_iff] at huv
  obtain ⟨hu, hv, hadj⟩ := huv
  unfold Atot at hadj
  rw [SimpleGraph.iSup_adj] at hadj
  obtain ⟨i, hi⟩ := hadj
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp hi).2 with ⟨e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩
  · exact mem_biUnion.mpr ⟨⟨i, e⟩, (mem_filter.mp he).2, mem_union_left _ (mem_product.mpr
     ⟨mem_inter.mpr ⟨hu, h1⟩, mem_inter.mpr ⟨hv, h2⟩⟩)⟩
  · exact mem_biUnion.mpr ⟨⟨i, e⟩, (mem_filter.mp he).2, mem_union_right _ (mem_product.mpr
     ⟨mem_inter.mpr ⟨hu, h2⟩, mem_inter.mpr ⟨hv, h1⟩⟩)⟩
 have h1 := (card_le_card hsub).trans card_biUnion_le
 have h2 : ∑ x ∈ S, #(((X ∩ b x.1 x.2.1) ×ˢ (Y ∩ b x.1 x.2.2)) ∪
   ((X ∩ b x.1 x.2.2) ×ˢ (Y ∩ b x.1 x.2.1))) ≤
   ∑ x ∈ S, (#(X ∩ b x.1 x.2.1) * #(Y ∩ b x.1 x.2.2) + #(X ∩ b x.1 x.2.2) * #(Y ∩ b x.1 x.2.1)) :=
  sum_le_sum fun x _ => (card_union_le _ _).trans (by rw [card_product, card_product])
 have h3 : (#((Atot nn b S).interedges X Y) : ℝ) ≤ ((∑ x ∈ S, (#(X ∩ b x.1 x.2.1) *
   #(Y ∩ b x.1 x.2.2) + #(X ∩ b x.1 x.2.2) * #(Y ∩ b x.1 x.2.1)) : ℕ) : ℝ) := by
  exact_mod_cast h1.trans h2
 refine h3.trans (le_of_eq ?_)
 push_cast; rfl
open Classical in
set_option maxHeartbeats 4000000 in
theorem lemma519 [Fintype V] (b : ∀ i, Fin (nn i) → Finset V)
  (hbd : ∀ i, ∀ a c, a ≠ c → Disjoint (b i a) (b i c)) (C : ℕ) (hC0 : 0 < C)
  (hC : ∀ i a, #(b i a) ≤ C) {p m₀ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hm₀ : 0 ≤ m₀) :
  ∑ S ∈ (Eall nn).powerset.filter (fun S => ∃ X Y : Finset V, m₀ ≤ #X ∧ m₀ ≤ #Y ∧
    4 * (Fintype.card κ * p) * #X * #Y ≤ (#((Atot nn b S).interedges X Y) : ℝ)),
    wt (Eall nn) p S ≤
   4 ^ Fintype.card V * Real.exp (-(Fintype.card κ * p * m₀ ^ 2 / (C : ℝ) ^ 2)) := by
 have hw : ∀ S, 0 ≤ wt (Eall nn) p S := wt_nonneg hp0 hp1
 set 𝒰 := (univ : Finset (Finset V × Finset V)).filter fun q => m₀ ≤ #q.1 ∧ m₀ ≤ #q.2
 set Bad : Finset V × Finset V → Finset (Finset (Σ i, Fin (nn i) × Fin (nn i))) := fun q =>
  (Eall nn).powerset.filter fun S => 4 * (Fintype.card κ * p * (#q.1 * #q.2)) ≤
   ∑ x ∈ S, bwA nn b q.1 q.2 x
 have hsub : (Eall nn).powerset.filter (fun S => ∃ X Y : Finset V, m₀ ≤ #X ∧ m₀ ≤ #Y ∧
   4 * (Fintype.card κ * p) * #X * #Y ≤ (#((Atot nn b S).interedges X Y) : ℝ)) ⊆ 𝒰.biUnion Bad := by
  intro S hS
  obtain ⟨hSE, X, Y, h1, h2, h3⟩ := mem_filter.mp hS
  refine mem_biUnion.mpr ⟨(X, Y), mem_filter.mpr ⟨mem_univ _, h1, h2⟩, mem_filter.mpr ⟨hSE, ?_⟩⟩
  have := h3.trans (interedges_le nn b S (mem_powerset.mp hSE) X Y)
  refine le_trans (le_of_eq ?_) this
  ring
 refine (sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => hw S).trans ?_
 refine (sum_biUnion_le' 𝒰 Bad (wt (Eall nn) p) hw).trans ?_
 have hterm : ∀ q ∈ 𝒰, ∑ S ∈ Bad q, wt (Eall nn) p S ≤
   Real.exp (-(Fintype.card κ * p * m₀ ^ 2 / (C : ℝ) ^ 2)) := by
  intro q hq
  obtain ⟨-, h1, h2⟩ := mem_filter.mp hq
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC0
  refine (DPWeighted.weighted_upper_M (Eall nn) (bwA nn b q.1 q.2) (W := 2 * (C : ℝ) ^ 2)
   (by positivity) (fun x _ => bw_bounds (b x.1) C (hC x.1) q.1 q.2 x.2) hp0 hp1
   (Fintype.card κ * p * (#q.1 * #q.2)) ?_).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  · have := mul_le_mul_of_nonneg_left (sum_bwA_le nn b hbd q.1 q.2) hp0
    linarith
  · have e : 2 * (Fintype.card κ * p * (#q.1 * #q.2)) / (2 * (C : ℝ) ^ 2) =
      Fintype.card κ * p * (#q.1 * #q.2) / (C : ℝ) ^ 2 := by field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [sq]; exact mul_le_mul h1 h2 hm₀ (Nat.cast_nonneg _)
 refine (sum_le_sum hterm).trans ?_
 rw [sum_const, nsmul_eq_mul]
 refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
 have h1 : #𝒰 ≤ #(univ : Finset (Finset V × Finset V)) := card_le_card (filter_subset _ _)
 rw [card_univ, Fintype.card_prod, Fintype.card_finset, ← mul_pow] at h1
 norm_num at h1
 exact_mod_cast h1
end DPBlow
namespace DPKLR
open Finset DPChernoff DPUpper DPEnergy DPCouple
variable {N : ℕ}
set_option maxHeartbeats 8000000 in
open Classical in
theorem lemma523 {ι κ' : Type*} [DecidableEq ι] [DecidableEq κ'] (I : Finset ι)
  (E : ι → Finset (Sym2 (Fin N) × κ'))
  (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (E i) (E j)) (c : ℕ) (hc : ∀ i ∈ I, #(E i) = c)
  (hc0 : 0 < c) {pt : ℝ} (hp0 : 0 < pt) (hp1 : pt ≤ 1) (𝒮 : Finset ι) (h𝒮 : 𝒮 ⊆ I)
  (Rs : Finset (Sym2 (Fin N))) (hRs : Rs ⊆ (𝒮.biUnion E).image Prod.fst) (hRE : Rs ⊆ Epairs N)
  (Ov : ℕ) (hOv : #(𝒮.biUnion E) ≤ #((𝒮.biUnion E).image Prod.fst) + Ov)
  (K : ℕ) (V : Fin K → Finset (Fin N)) (hVd : ∀ i j, i ≠ j → Disjoint (V i) (V j))
  (hVpos : ∀ i, 0 < #(V i))
  {ε p ν γ γ' fmin : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hp : 0 < p) (hν0 : 0 ≤ ν) (hν1 : 2 * ν ≤ 1)
  (hνε : 2 * ν ≤ ε) (hγ' : γ' ≤ 1 / 2)
  (hreg : ∀ i j, i ≠ j → Reg (gS Rs) ε p (V i) (V j) ∧ γ * p ≤ ((gS Rs).edgeDensity (V i) (V j) : ℝ))
  (hup : ∀ i j, i ≠ j → ∀ U' ⊆ V i, ∀ W' ⊆ V j, ε * #(V i) ≤ #U' → ε * #(V j) ≤ #W' →
   (cnt Rs U' W' : ℝ) ≤ (1 + γ') * p * (#U' * #W'))
  (hfmin : ∀ i j, i ≠ j → ∀ U' ⊆ V i, ∀ W' ⊆ V j, ε * #(V i) ≤ #U' → ε * #(V j) ≤ #W' →
   fmin ≤ (cnt Rs U' W' : ℝ))
  (hOvs : 3 * (Ov : ℝ) ≤ ν * (pt / (1 - (1 - pt) ^ c)) * fmin) :
  ∑ T ∈ (Full I E 𝒮).filter (fun T => ¬ ∀ i j, i ≠ j →
    Reg (gS (T.image Prod.fst ∩ Rs)) (4 * ε) (pt / (1 - (1 - pt) ^ c) * p) (V i) (V j) ∧
    (1 - 2 * ν) * γ * (pt / (1 - (1 - pt) ^ c) * p) ≤
     ((gS (T.image Prod.fst ∩ Rs)).edgeDensity (V i) (V j) : ℝ)), wt (I.biUnion E) pt T ≤
   (K : ℝ) ^ 2 * 4 ^ N * (2 * wt I (1 - (1 - pt) ^ c) 𝒮 *
    Real.exp (-(2 * ν ^ 2 * (pt / (1 - (1 - pt) ^ c)) ^ 2 * fmin / c))) := by
 set κ : ℝ := pt / (1 - (1 - pt) ^ c) with hκ
 have hZpos : 0 < 1 - (1 - pt) ^ c := by
  have : (1 - pt) ^ c < 1 := pow_lt_one₀ (by linarith) (by linarith) hc0.ne'
  linarith
 have hκpos : 0 < κ := div_pos hp0 hZpos
 have hκ1 : κ ≤ 1 := by
  rw [hκ, div_le_one hZpos]
  have : (1 - pt) ^ c ≤ 1 - pt := pow_le_of_le_one (by linarith) (by linarith) hc0.ne'
  linarith
 set Fc : Finset (Fin N) → Finset (Fin N) → Finset (Sym2 (Fin N) × κ') := fun U' W' =>
  (𝒮.biUnion E).filter fun x => x.1 ∈ Rs ∩ Qpairs U' W' with hFc
 have hFcE : ∀ U' W', Fc U' W' ⊆ 𝒮.biUnion E := fun _ _ => filter_subset _ _
 have hFimg : ∀ U' W', (Fc U' W').image Prod.fst = Rs ∩ Qpairs U' W' := by
  intro U' W'
  ext e
  simp only [mem_image, hFc, mem_filter]
  constructor
  · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
  · intro he
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (hRs (mem_inter.mp he).1)
    exact ⟨x, ⟨hx, he⟩, rfl⟩
 have hTimg : ∀ T ⊆ 𝒮.biUnion E, ∀ U' W', (T ∩ Fc U' W').image Prod.fst =
   T.image Prod.fst ∩ Rs ∩ Qpairs U' W' := by
  intro T hT U' W'
  ext e
  simp only [mem_image, mem_inter, hFc, mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, _, h1, h2⟩, rfl⟩; exact ⟨⟨⟨x, hx, rfl⟩, h1⟩, h2⟩
  · rintro ⟨⟨⟨x, hx, rfl⟩, h1⟩, h2⟩; exact ⟨x, ⟨hx, hT hx, h1, h2⟩, rfl⟩
 have hov : ∀ X ⊆ 𝒮.biUnion E, (#X : ℝ) ≤ #(X.image Prod.fst) + Ov := by
  intro X hX
  have := excess_mono Prod.fst hX
  have h' : #X ≤ #(X.image Prod.fst) + Ov := by omega
  exact_mod_cast h'
 have hFullsub : ∀ T ∈ Full I E 𝒮, T ⊆ 𝒮.biUnion E := by
  intro T hT x hx
  unfold Full at hT
  obtain ⟨h1, h2⟩ := mem_filter.mp hT
  obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp (mem_powerset.mp h1 hx)
  exact mem_biUnion.mpr ⟨i, (h2 i hi).mp ⟨x, mem_inter.mpr ⟨hx, hxi⟩⟩, hxi⟩
 set J : Finset ((Fin K × Fin K) × (Finset (Fin N) × Finset (Fin N))) :=
  (univ.filter (fun ij : Fin K × Fin K => ij.1 ≠ ij.2)) ×ˢ
   ((univ : Finset (Fin N)).powerset ×ˢ (univ : Finset (Fin N)).powerset) with hJ
 set Bd : (Fin K × Fin K) × (Finset (Fin N) × Finset (Fin N)) →
   Finset (Finset (Sym2 (Fin N) × κ')) :=
  fun x => if x.2.1 ⊆ V x.1.1 ∧ x.2.2 ⊆ V x.1.2 ∧ ε * #(V x.1.1) ≤ #x.2.1 ∧ ε * #(V x.1.2) ≤ #x.2.2
   then (Full I E 𝒮).filter (fun T => ν * κ * #(Fc x.2.1 x.2.2) <
    |(#(T ∩ Fc x.2.1 x.2.2) : ℝ) - κ * #(Fc x.2.1 x.2.2)|)
   else ∅ with hBd
 have hsub : (Full I E 𝒮).filter (fun T => ¬ ∀ i j, i ≠ j →
    Reg (gS (T.image Prod.fst ∩ Rs)) (4 * ε) (κ * p) (V i) (V j) ∧
    (1 - 2 * ν) * γ * (κ * p) ≤
     ((gS (T.image Prod.fst ∩ Rs)).edgeDensity (V i) (V j) : ℝ)) ⊆ J.biUnion Bd := by
  intro T hT
  obtain ⟨hTF, hbad⟩ := mem_filter.mp hT
  have hTE := hFullsub T hTF
  push_neg at hbad
  obtain ⟨i, j, hij, hfail⟩ := hbad
  have hT3 : ¬ ∀ U' ⊆ V i, ∀ W' ⊆ V j, ε * #(V i) ≤ #U' → ε * #(V j) ≤ #W' →
    |(cnt (T.image Prod.fst ∩ Rs) U' W' : ℝ) - κ * cnt Rs U' W'| ≤ 2 * ν * κ * cnt Rs U' W' := by
   intro h3
   obtain ⟨r1, r2⟩ := reg_transfer Rs (T.image Prod.fst ∩ Rs) (V i) (V j) (hVd i j hij) hε0 hε1
    hκpos hp (by linarith) hν1 hνε hγ' (hVpos i) (hVpos j) (hreg i j hij).1 (hreg i j hij).2
    (hup i j hij) h3
   exact absurd r2 (not_le.mpr (hfail (by convert r1)))
  push_neg at hT3
  obtain ⟨U', hU', W', hW', h1, h2, hlt⟩ := hT3
  have hdUW : Disjoint U' W' := disjoint_of_subset_left hU' (disjoint_of_subset_right hW' (hVd i j hij))
  have e1 : cnt Rs U' W' = #((Fc U' W').image Prod.fst) := by
   rw [cnt_eq_inter Rs hRE hdUW, hFimg]
  have e2 : cnt (T.image Prod.fst ∩ Rs) U' W' = #((T ∩ Fc U' W').image Prod.fst) := by
   rw [cnt_eq_inter _ (inter_subset_right.trans hRE) hdUW, hTimg T hTE]
  have hfm := hfmin i j hij U' hU' W' hW' h1 h2
  refine mem_biUnion.mpr ⟨((i, j), (U', W')), ?_, ?_⟩
  · rw [hJ]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hij⟩,
     mem_product.mpr ⟨mem_powerset.mpr (subset_univ _), mem_powerset.mpr (subset_univ _)⟩⟩
  · simp only [hBd]
    rw [if_pos ⟨hU', hW', h1, h2⟩]
    refine mem_filter.mpr ⟨hTF, ?_⟩
    by_contra hc'
    push_neg at hc'
    have a1 := hov (Fc U' W') (hFcE U' W')
    have a2 := hov (T ∩ Fc U' W') (inter_subset_left.trans hTE)
    have a3 : (#((Fc U' W').image Prod.fst) : ℝ) ≤ #(Fc U' W') := by exact_mod_cast card_image_le
    have a4 : (#((T ∩ Fc U' W').image Prod.fst) : ℝ) ≤ #(T ∩ Fc U' W') := by
     exact_mod_cast card_image_le
    rw [e1, e2] at hlt
    rw [e1] at hfm
    have hνκ : 0 ≤ ν * κ := by positivity
    have hOv0 : (0 : ℝ) ≤ Ov := Nat.cast_nonneg _
    have hνκ1 : ν * κ ≤ 1 := by nlinarith
    have b1 : ν * κ * (#(Fc U' W') : ℝ) ≤ ν * κ * #((Fc U' W').image Prod.fst) + Ov := by
     have := mul_le_mul_of_nonneg_left a1 hνκ
     nlinarith
    have b2 : ν * κ * fmin ≤ ν * κ * #((Fc U' W').image Prod.fst) :=
     mul_le_mul_of_nonneg_left hfm hνκ
    have b3 : κ * (#(Fc U' W') : ℝ) ≤ κ * #((Fc U' W').image Prod.fst) + Ov := by
     have := mul_le_mul_of_nonneg_left a1 hκpos.le
     nlinarith
    have b4 : κ * (#((Fc U' W').image Prod.fst) : ℝ) ≤ κ * #(Fc U' W') :=
     mul_le_mul_of_nonneg_left a3 hκpos.le
    obtain ⟨c1, c2⟩ := abs_le.mp hc'
    refine absurd hlt (not_lt.mpr (abs_le.mpr ⟨?_, ?_⟩))
    · linarith
    · linarith
 have hw : ∀ T, 0 ≤ wt (I.biUnion E) pt T := wt_nonneg hp0.le hp1
 have hWI : 0 ≤ wt I (1 - (1 - pt) ^ c) 𝒮 := wt_nonneg hZpos.le (by
  have := pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - pt) c; linarith) 𝒮
 have hcR : (0 : ℝ) < c := by exact_mod_cast hc0
 have hterm : ∀ x ∈ J, ∑ T ∈ Bd x, wt (I.biUnion E) pt T ≤
   2 * wt I (1 - (1 - pt) ^ c) 𝒮 * Real.exp (-(2 * ν ^ 2 * κ ^ 2 * fmin / c)) := by
  intro x hx
  simp only [hBd]
  split_ifs with hcond
  · obtain ⟨hU', hW', h1, h2⟩ := hcond
    have hij : x.1.1 ≠ x.1.2 := (mem_filter.mp (mem_product.mp hx).1).2
    refine (transfer_tail I E hdisj c hc hc0 hp0 hp1 𝒮 h𝒮 _ (hFcE x.2.1 x.2.2) hν0).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hdUW : Disjoint x.2.1 x.2.2 :=
     disjoint_of_subset_left hU' (disjoint_of_subset_right hW' (hVd _ _ hij))
    have hfm := hfmin _ _ hij _ hU' _ hW' h1 h2
    rw [cnt_eq_inter Rs hRE hdUW, ← hFimg] at hfm
    have hfm2 : fmin ≤ (#(Fc x.2.1 x.2.2) : ℝ) := hfm.trans (by exact_mod_cast card_image_le)
    have : 2 * ν ^ 2 * κ ^ 2 * fmin / c ≤ 2 * ν ^ 2 * κ ^ 2 * #(Fc x.2.1 x.2.2) / c :=
     div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfm2 (by positivity)) hcR.le
    linarith
  · rw [sum_empty]; positivity
 have hJc : (#J : ℝ) ≤ (K : ℝ) ^ 2 * 4 ^ N := by
  rw [hJ, card_product, card_product, card_powerset, card_univ, Fintype.card_fin]
  have : #(univ.filter (fun ij : Fin K × Fin K => ij.1 ≠ ij.2)) ≤ K ^ 2 := by
   refine (card_filter_le _ _).trans (le_of_eq ?_)
   rw [card_univ, Fintype.card_prod, Fintype.card_fin]; ring
  have h4 : (2 : ℝ) ^ N * 2 ^ N = 4 ^ N := by rw [← mul_pow]; norm_num
  push_cast
  rw [h4]
  have : (#(univ.filter (fun ij : Fin K × Fin K => ij.1 ≠ ij.2)) : ℝ) ≤ (K : ℝ) ^ 2 := by
   exact_mod_cast this
  exact mul_le_mul_of_nonneg_right this (by positivity)
 refine (sum_le_sum_of_subset_of_nonneg hsub fun T _ _ => hw T).trans ?_
 refine (sum_biUnion_le' J Bd _ hw).trans ((sum_le_sum hterm).trans ?_)
 rw [sum_const, nsmul_eq_mul]
 exact mul_le_mul_of_nonneg_right hJc (by positivity)
end DPKLR
namespace DPBlow
open Finset DPChernoff
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (nn : κ → ℕ) {V : Type*} [DecidableEq V]
def coinE (b : ∀ i, Fin (nn i) → Finset V) (x : Σ i, Fin (nn i) × Fin (nn i)) :
  Finset (Sym2 V × κ) :=
 (b x.1 x.2.1 ×ˢ b x.1 x.2.2).image fun uv => (s(uv.1, uv.2), x.1)
def edgE (b : ∀ i, Fin (nn i) → Finset V) (x : Σ i, Fin (nn i) × Fin (nn i)) : Finset (Sym2 V) :=
 (b x.1 x.2.1 ×ˢ b x.1 x.2.2).image fun uv => s(uv.1, uv.2)
lemma lt_of_mem_Eall {x : Σ i, Fin (nn i) × Fin (nn i)} (hx : x ∈ Eall nn) : x.2.1 < x.2.2 := by
 have := (mem_sigma.mp hx).2
 simp only [Pr, mem_filter, mem_univ, true_and] at this; exact this
variable (b : ∀ i, Fin (nn i) → Finset V) (hbd : ∀ i, ∀ a c, a ≠ c → Disjoint (b i a) (b i c))
include hbd in
lemma edge_inj {x : Σ i, Fin (nn i) × Fin (nn i)} (hx : x ∈ Eall nn) :
  Set.InjOn (fun uv : V × V => s(uv.1, uv.2)) ↑(b x.1 x.2.1 ×ˢ b x.1 x.2.2) := by
 rintro ⟨u, v⟩ h ⟨u', v'⟩ h' he
 obtain ⟨h1, h2⟩ := mem_product.mp (mem_coe.mp h)
 obtain ⟨h1', h2'⟩ := mem_product.mp (mem_coe.mp h')
 rcases Sym2.eq_iff.mp he with ⟨e1, e2⟩ | ⟨e1, e2⟩
 · exact Prod.ext e1 e2
 · exfalso
   simp only at e1 e2 h1 h2 h1' h2'
   rw [e1] at h1
   have := blk_unique nn b hbd h1 h2'
   exact absurd this (lt_of_mem_Eall nn hx).ne
include hbd in
lemma card_edgE {x : Σ i, Fin (nn i) × Fin (nn i)} (hx : x ∈ Eall nn) :
  #(edgE nn b x) = #(b x.1 x.2.1) * #(b x.1 x.2.2) := by
 unfold edgE
 rw [card_image_of_injOn (edge_inj nn b hbd hx), card_product]
include hbd in
lemma card_coinE {x : Σ i, Fin (nn i) × Fin (nn i)} (hx : x ∈ Eall nn) :
  #(coinE nn b x) = #(b x.1 x.2.1) * #(b x.1 x.2.2) := by
 unfold coinE
 rw [card_image_of_injOn, card_product]
 intro uv h uv' h' he
 exact edge_inj nn b hbd hx h h' (Prod.ext_iff.mp he).1
lemma coinE_fst (x : Σ i, Fin (nn i) × Fin (nn i)) : (coinE nn b x).image Prod.fst = edgE nn b x := by
 unfold coinE edgE; rw [image_image]; rfl
include hbd in
lemma coinE_disj : ∀ x ∈ Eall nn, ∀ y ∈ Eall nn, x ≠ y → Disjoint (coinE nn b x) (coinE nn b y) := by
 rintro ⟨i, e⟩ hx ⟨i', e'⟩ hy hne
 rw [Finset.disjoint_left]
 intro q hq hq'
 obtain ⟨uv, huv, rfl⟩ := mem_image.mp hq
 obtain ⟨uv', huv', h⟩ := mem_image.mp hq'
 obtain ⟨he, hi⟩ := Prod.ext_iff.mp h
 simp only at he hi
 subst hi
 have hl := lt_of_mem_Eall nn hx
 have hl' := lt_of_mem_Eall nn hy
 obtain ⟨h1, h2⟩ := mem_product.mp huv
 obtain ⟨h1', h2'⟩ := mem_product.mp huv'
 simp only at h1 h2 h1' h2' hl hl'
 apply hne
 rcases Sym2.eq_iff.mp he with ⟨e1, e2⟩ | ⟨e1, e2⟩
 · rw [e1] at h1'; rw [e2] at h2'
   rw [Prod.ext (blk_unique nn b hbd h1 h1') (blk_unique nn b hbd h2 h2')]
 · rw [e1] at h1'; rw [e2] at h2'
   have a1 := blk_unique nn b hbd h2 h1'
   have a2 := blk_unique nn b hbd h1 h2'
   rw [a1, a2] at hl; exact absurd hl (not_lt.mpr hl'.le)
lemma mem_Atot_iff (S : Finset (Σ i, Fin (nn i) × Fin (nn i))) (hS : S ⊆ Eall nn) {u v : V}
  (huv : u ≠ v) : (Atot nn b S).Adj u v ↔ s(u, v) ∈ (S.biUnion (coinE nn b)).image Prod.fst := by
 unfold Atot
 rw [SimpleGraph.iSup_adj]
 constructor
 · rintro ⟨i, hi⟩
   rcases ((SimpleGraph.fromRel_adj _ _ _).mp hi).2 with ⟨e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩
   · exact mem_image.mpr ⟨(s(u, v), i), mem_biUnion.mpr ⟨⟨i, e⟩, (mem_filter.mp he).2,
      mem_image.mpr ⟨(u, v), mem_product.mpr ⟨h1, h2⟩, rfl⟩⟩, rfl⟩
   · exact mem_image.mpr ⟨(s(v, u), i), mem_biUnion.mpr ⟨⟨i, e⟩, (mem_filter.mp he).2,
      mem_image.mpr ⟨(v, u), mem_product.mpr ⟨h1, h2⟩, rfl⟩⟩, Sym2.eq_swap⟩
 · intro h
   obtain ⟨q, hq, hqe⟩ := mem_image.mp h
   obtain ⟨⟨i, e⟩, hx, hqx⟩ := mem_biUnion.mp hq
   obtain ⟨uv, huv', rfl⟩ := mem_image.mp hqx
   obtain ⟨h1, h2⟩ := mem_product.mp huv'
   have he : e ∈ slice nn S i := mem_filter.mpr ⟨(mem_sigma.mp (hS hx)).2, hx⟩
   refine ⟨i, (SimpleGraph.fromRel_adj _ _ _).mpr ⟨huv, ?_⟩⟩
   rcases Sym2.eq_iff.mp hqe with ⟨e1, e2⟩ | ⟨e1, e2⟩
   · exact Or.inl ⟨e, he, e1 ▸ h1, e2 ▸ h2⟩
   · exact Or.inr ⟨e, he, e1 ▸ h1, e2 ▸ h2⟩
def ovl (S : Finset (Σ i, Fin (nn i) × Fin (nn i))) : ℕ :=
 ∑ q ∈ S.offDiag, #(edgE nn b q.1 ∩ edgE nn b q.2)
include hbd in
lemma overlap_le (S : Finset (Σ i, Fin (nn i) × Fin (nn i))) (hS : S ⊆ Eall nn) :
  #(S.biUnion (coinE nn b)) ≤ #((S.biUnion (coinE nn b)).image Prod.fst) + ovl nn b S := by
 have h1 : #(S.biUnion (coinE nn b)) ≤ ∑ x ∈ S, #(edgE nn b x) := by
  refine card_biUnion_le.trans (le_of_eq (sum_congr rfl fun x hx => ?_))
  rw [card_coinE nn b hbd (hS hx), card_edgE nn b hbd (hS hx)]
 have h2 : (S.biUnion (coinE nn b)).image Prod.fst = S.biUnion (edgE nn b) := by
  rw [biUnion_image]; exact biUnion_congr rfl fun x _ => coinE_fst nn b x
 rw [h2]
 exact h1.trans (bonf (edgE nn b) S)
include hbd in
lemma ovl_total [Fintype V] : ovl nn b (Eall nn) ≤ Fintype.card V ^ 2 * Fintype.card κ ^ 2 := by
 have hz : ∀ uv : V × V, #((Eall nn).filter fun x => s(uv.1, uv.2) ∈ edgE nn b x) ≤
   Fintype.card κ := by
  intro uv
  refine (card_le_card fun x hx => ?_).trans (card_Quv nn b hbd uv.1 uv.2)
  obtain ⟨h1, h2⟩ := mem_filter.mp hx
  obtain ⟨w, hw, he⟩ := mem_image.mp h2
  obtain ⟨k1, k2⟩ := mem_product.mp hw
  refine mem_filter.mpr ⟨h1, ?_⟩
  rcases Sym2.eq_iff.mp he with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inl ⟨e1 ▸ k1, e2 ▸ k2⟩
  · exact Or.inr ⟨e1 ▸ k1, e2 ▸ k2⟩
 have h1 : ∀ q ∈ (Eall nn).offDiag, #(edgE nn b q.1 ∩ edgE nn b q.2) ≤
   ∑ uv : V × V, if s(uv.1, uv.2) ∈ edgE nn b q.1 ∧ s(uv.1, uv.2) ∈ edgE nn b q.2 then 1 else 0 := by
  intro q _
  rw [← card_filter]
  refine (card_le_card fun e he => ?_).trans
   (card_image_le (s := (univ : Finset (V × V)).filter fun uv => s(uv.1, uv.2) ∈ edgE nn b q.1 ∧
    s(uv.1, uv.2) ∈ edgE nn b q.2) (f := fun uv => s(uv.1, uv.2)))
  obtain ⟨h1, h2⟩ := mem_inter.mp he
  induction e using Sym2.ind with
  | _ u v => exact mem_image.mpr ⟨(u, v), mem_filter.mpr ⟨mem_univ _, h1, h2⟩, rfl⟩
 unfold ovl
 refine (sum_le_sum h1).trans ?_
 rw [sum_comm]
 calc _ ≤ ∑ _uv : V × V, Fintype.card κ ^ 2 := by
       refine sum_le_sum fun uv _ => ?_
       rw [← card_filter]
       refine (card_le_card (t := ((Eall nn).filter fun x => s(uv.1, uv.2) ∈ edgE nn b x) ×ˢ
         ((Eall nn).filter fun x => s(uv.1, uv.2) ∈ edgE nn b x)) fun q hq => ?_).trans ?_
       · obtain ⟨h1, h2, h3⟩ := mem_filter.mp hq
         obtain ⟨k1, k2, _⟩ := mem_offDiag.mp h1
         exact mem_product.mpr ⟨mem_filter.mpr ⟨k1, h2⟩, mem_filter.mpr ⟨k2, h3⟩⟩
       · rw [card_product, sq]; exact Nat.mul_le_mul (hz uv) (hz uv)
   _ = _ := by rw [sum_const, card_univ, Fintype.card_prod, smul_eq_mul]; ring
include hbd in
theorem ovl_markov [Fintype V] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (τ : ℝ) (hτ : 0 < τ) :
  ∑ S ∈ (Eall nn).powerset.filter (fun S => τ ≤ (ovl nn b S : ℝ)), wt (Eall nn) p S ≤
   p ^ 2 * ((Fintype.card V : ℝ) ^ 2 * (Fintype.card κ : ℝ) ^ 2) / τ := by
 refine (DPNibble.markov_wt (Eall nn) hp0 hp1 (fun S => (ovl nn b S : ℝ))
  (fun S => Nat.cast_nonneg _) τ hτ).trans (div_le_div_of_nonneg_right ?_ hτ.le)
 have hpt : ∀ S ∈ (Eall nn).powerset, (ovl nn b S : ℝ) = ∑ q ∈ (Eall nn).offDiag,
   (#(edgE nn b q.1 ∩ edgE nn b q.2) : ℝ) *
    (if ({q.1, q.2} : Finset (Σ i, Fin (nn i) × Fin (nn i))) ⊆ S then (1 : ℝ) else 0) := by
  intro S hS
  have hS' := mem_powerset.mp hS
  have e : S.offDiag = (Eall nn).offDiag.filter fun q => ({q.1, q.2} : Finset _) ⊆ S := by
   ext q
   simp only [mem_offDiag, mem_filter, insert_subset_iff, singleton_subset_iff]
   constructor
   · rintro ⟨h1, h2, h3⟩; exact ⟨⟨hS' h1, hS' h2, h3⟩, h1, h2⟩
   · rintro ⟨⟨_, _, h3⟩, h1, h2⟩; exact ⟨h1, h2, h3⟩
  unfold ovl
  push_cast
  rw [e, sum_filter]
  exact sum_congr rfl fun q _ => by split_ifs <;> simp
 rw [sum_congr rfl fun S hS => by rw [hpt S hS]]
 simp only [mul_sum]
 rw [sum_comm]
 have hterm : ∀ q ∈ (Eall nn).offDiag, ∑ S ∈ (Eall nn).powerset, wt (Eall nn) p S *
   ((#(edgE nn b q.1 ∩ edgE nn b q.2) : ℝ) *
    (if ({q.1, q.2} : Finset (Σ i, Fin (nn i) × Fin (nn i))) ⊆ S then (1 : ℝ) else 0)) =
   p ^ 2 * #(edgE nn b q.1 ∩ edgE nn b q.2) := by
  intro q hq
  obtain ⟨h1, h2, h3⟩ := mem_offDiag.mp hq
  have hF : ({q.1, q.2} : Finset (Σ i, Fin (nn i) × Fin (nn i))) ⊆ Eall nn := by
   rw [insert_subset_iff, singleton_subset_iff]; exact ⟨h1, h2⟩
  have hw := DPInherit.wt_superset (Eall nn) _ hF p
  rw [card_pair h3, sum_filter] at hw
  rw [← hw, sum_mul]
  refine sum_congr rfl fun S _ => ?_
  split_ifs <;> ring
 rw [sum_congr rfl hterm, ← mul_sum]
 refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg p)
 have := ovl_total nn b hbd
 unfold ovl at this
 exact_mod_cast this
end DPBlow
namespace DPBlow
open Finset DPChernoff DPCouple
open Classical in
theorem coin_law {β κ : Type*} [DecidableEq β] [DecidableEq κ] [Fintype κ] (Ed : Finset β) (pt : ℝ)
  (Bad : Finset (Finset β)) (hBad : Bad ⊆ Ed.powerset) :
  ∑ T ∈ (Ed ×ˢ (univ : Finset κ)).powerset.filter (fun T => T.image Prod.fst ∈ Bad),
   wt (Ed ×ˢ (univ : Finset κ)) pt T =
   ∑ G ∈ Bad, wt Ed (1 - (1 - pt) ^ Fintype.card κ) G := by
 set E : β → Finset (β × κ) := fun e => {e} ×ˢ univ with hE
 have hU : Ed.biUnion E = Ed ×ˢ (univ : Finset κ) := by
  ext x
  simp only [mem_biUnion, hE, mem_product, mem_singleton, mem_univ, and_true]
  constructor
  · rintro ⟨e, he, rfl⟩; exact he
  · intro h; exact ⟨x.1, h, rfl⟩
 have hdisj : ∀ i ∈ Ed, ∀ j ∈ Ed, i ≠ j → Disjoint (E i) (E j) := by
  intro i _ j _ hij
  rw [Finset.disjoint_left]
  intro x h1 h2
  exact hij ((mem_singleton.mp (mem_product.mp h1).1).symm.trans (mem_singleton.mp (mem_product.mp h2).1))
 have hc : ∀ i ∈ Ed, #(E i) = Fintype.card κ := by
  intro i _; simp only [hE]; rw [card_product, card_singleton, one_mul, card_univ]
 have hFull : ∀ G ∈ Bad, Full Ed E G =
   (Ed ×ˢ (univ : Finset κ)).powerset.filter (fun T => T.image Prod.fst = G) := by
  intro G hG
  have hGE := mem_powerset.mp (hBad hG)
  unfold Full
  rw [hU]
  refine filter_congr fun T hT => ?_
  have hT' := mem_powerset.mp hT
  have hne : ∀ e, (T ∩ E e).Nonempty ↔ e ∈ T.image Prod.fst := by
   intro e
   constructor
   · rintro ⟨x, hx⟩
     obtain ⟨h1, h2⟩ := mem_inter.mp hx
     exact mem_image.mpr ⟨x, h1, mem_singleton.mp (mem_product.mp h2).1⟩
   · intro h
     obtain ⟨x, hx, rfl⟩ := mem_image.mp h
     exact ⟨x, mem_inter.mpr ⟨hx, mem_product.mpr ⟨mem_singleton_self _, mem_univ _⟩⟩⟩
  constructor
  · intro h
    ext e
    constructor
    · intro he
      have : e ∈ Ed := by
       obtain ⟨x, hx, rfl⟩ := mem_image.mp he
       exact (mem_product.mp (hT' hx)).1
      exact (h e this).mp ((hne e).mpr he)
    · intro he; exact (hne e).mp ((h e (hGE he)).mpr he)
  · rintro rfl e _; exact hne e
 have hun : (Ed ×ˢ (univ : Finset κ)).powerset.filter (fun T => T.image Prod.fst ∈ Bad) =
   Bad.biUnion fun G => Full Ed E G := by
  ext T
  simp only [mem_filter, mem_biUnion]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨_, h2, by rw [hFull _ h2]; exact mem_filter.mpr ⟨h1, rfl⟩⟩
  · rintro ⟨G, hG, hT⟩
    rw [hFull G hG] at hT
    obtain ⟨h1, h2⟩ := mem_filter.mp hT
    exact ⟨h1, h2 ▸ hG⟩
 have hpd : (Bad : Set (Finset β)).PairwiseDisjoint fun G => Full Ed E G := by
  intro G hG G' hG' hne
  simp only [Function.onFun]
  rw [hFull G hG, hFull G' hG', Finset.disjoint_left]
  intro T h1 h2
  exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
 rw [hun, sum_biUnion hpd]
 refine sum_congr rfl fun G hG => ?_
 have := sum_Full Ed E hdisj (Fintype.card κ) hc pt G (mem_powerset.mp (hBad hG))
 rw [hU] at this
 exact this
end DPBlow
namespace DP64
open Finset
def onS {V : Type*} (S : Finset V) (G : SimpleGraph V) : SimpleGraph V :=
 SimpleGraph.fromRel fun u v => u ∈ S ∧ v ∈ S ∧ G.Adj u v
lemma onS_adj {V : Type*} {S : Finset V} {G : SimpleGraph V} {u v : V} :
  (onS S G).Adj u v ↔ u ∈ S ∧ v ∈ S ∧ G.Adj u v := by
 unfold onS
 rw [SimpleGraph.fromRel_adj]
 constructor
 · rintro ⟨_, h | ⟨h1, h2, h3⟩⟩
   · exact h
   · exact ⟨h2, h1, h3.symm⟩
 · rintro ⟨h1, h2, h3⟩; exact ⟨h3.ne, Or.inl ⟨h1, h2, h3⟩⟩
lemma into_S {V β : Type*} {k : ℕ} (hk : 2 ≤ k) (S : Finset V) (G : SimpleGraph V) (T : SimpleGraph β)
  (f : β × Fin k → V) (hf : Function.Injective f)
  (h : ∀ x y : β × Fin k, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) → (onS S G).Adj (f x) (f y)) :
  ∃ ψ : β × Fin k ↪ S, ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) →
   G.Adj (ψ x).1 (ψ y).1 := by
 have hS : ∀ x, f x ∈ S := by
  intro x
  have : ∃ j : Fin k, x.2 ≠ j := by
   by_cases h0 : x.2 = ⟨0, by omega⟩
   · exact ⟨⟨1, by omega⟩, by rw [h0]; intro hc; exact absurd (Fin.ext_iff.mp hc) (by norm_num)⟩
   · exact ⟨_, h0⟩
  obtain ⟨j, hj⟩ := this
  exact (onS_adj.mp (h x (x.1, j) (Or.inl ⟨rfl, hj⟩))).1
 exact ⟨⟨fun x => ⟨f x, hS x⟩, fun x y e => hf (Subtype.ext_iff.mp e)⟩,
  fun x y hxy => (onS_adj.mp (h x y hxy)).2.2⟩
end DP64
namespace DPFrag
open Finset DPChernoff
variable {α : Type*} [Fintype α] [DecidableEq α] {t : ℕ}
def cls (c : α → Fin t) (i : Fin t) : Finset α := univ.filter fun x => c x = i
def frag (A k : ℕ) (θ : ℝ) (c : α → Fin t) (B : Finset α) : Prop :=
 ∃ B0 ⊆ B, #B0 = A ∧ ∃ J : Finset (Fin t), #J = k ∧ ∀ i ∈ J, (#(B0 ∩ cls c i) : ℝ) < θ
lemma cls_disj (c : α → Fin t) {i j : Fin t} (h : i ≠ j) : Disjoint (cls c i) (cls c j) := by
 rw [Finset.disjoint_left]
 intro x h1 h2
 exact h ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
open Classical in
set_option maxHeartbeats 4000000 in
theorem frag_count (𝔅 : Finset (Finset α)) (C A k m : ℕ) (hAC : A ≤ C) (hB : ∀ B ∈ 𝔅, #B = C)
  (hst : ∀ B ∈ 𝔅, ∀ B' ∈ 𝔅, ∀ u v, u ≠ v → u ∈ B → v ∈ B → u ∈ B' → v ∈ B' → B = B')
  (hcov : ∀ u v, u ≠ v → ∃ B ∈ 𝔅, u ∈ B ∧ v ∈ B) (hk : k < t) {θ β : ℝ} (hθ : 0 ≤ θ)
  (hAk : k * θ ≤ A) (hΦ : 0 < ((A : ℝ) - k * θ) ^ 2 / (t - k) - (A : ℝ) ^ 2 / t)
  (hnum : (m : ℝ) * Fintype.card α - #𝔅 * ((A : ℝ) ^ 2 / t - A) ≤
   β * #𝔅 * (((A : ℝ) - k * θ) ^ 2 / (t - k) - (A : ℝ) ^ 2 / t))
  (c : α → Fin t) (hc : ∀ i, #(cls c i) ≤ m) :
  (#(𝔅.filter (frag A k θ c)) : ℝ) ≤ β * #𝔅 := by
 have hex : ∀ B ∈ 𝔅, ∃ B0 ⊆ B, #B0 = A ∧ (frag A k θ c B →
   ∃ J : Finset (Fin t), #J = k ∧ ∀ i ∈ J, (#(B0 ∩ cls c i) : ℝ) < θ) := by
  intro B hBB
  by_cases hf : frag A k θ c B
  · obtain ⟨B0, h1, h2, h3⟩ := hf
    exact ⟨B0, h1, h2, fun _ => h3⟩
  · obtain ⟨B0, h1, h2⟩ := exists_subset_card_eq (hAC.trans (hB B hBB).ge)
    exact ⟨B0, h1, h2, fun h => absurd h hf⟩
 choose! B0 hB0 hB0c hB0f using hex
 have huniv : (univ : Finset (Fin t)).biUnion (cls c) = univ := by
  ext x; simp [cls]
 have h58 := DPLemma58.lemma58 𝔅 hst hcov (univ : Finset (Fin t)) (cls c)
  (fun i _ j _ hij => cls_disj c hij) B0 hB0 A
  (fun B hBB => by rw [huniv, univ_inter]; exact hB0c B hBB) k (by rw [card_univ, Fintype.card_fin]; exact hk)
  θ hθ hAk
 rw [card_univ, Fintype.card_fin] at h58
 have key : ∀ D : Finset (Finset α), (∀ B, B ∈ D ↔ B ∈ 𝔅 ∧ ∃ J ⊆ (univ : Finset (Fin t)), #J = k ∧
   ∀ i ∈ J, (#(B0 B ∩ cls c i) : ℝ) < θ) → (#(𝔅.filter (frag A k θ c)) : ℝ) ≤ #D := by
  intro D hD
  have hsub : 𝔅.filter (frag A k θ c) ⊆ D := by
   intro B hBf
   obtain ⟨h1, h2⟩ := mem_filter.mp hBf
   obtain ⟨J, hJ, hJ'⟩ := hB0f B h1 h2
   exact (hD B).mpr ⟨h1, J, subset_univ _, hJ, hJ'⟩
  exact Nat.cast_le.mpr (card_le_card hsub)
 have hsq : ∑ i : Fin t, ((#(cls c i) : ℝ) ^ 2 - #(cls c i)) ≤ m * Fintype.card α := by
  have h1 : ∑ i : Fin t, ((#(cls c i) : ℝ) ^ 2 - #(cls c i)) ≤ ∑ i : Fin t, (m : ℝ) * #(cls c i) := by
   refine sum_le_sum fun i _ => ?_
   have a1 : (#(cls c i) : ℝ) ≤ m := by exact_mod_cast hc i
   have a2 : (0 : ℝ) ≤ #(cls c i) := Nat.cast_nonneg _
   nlinarith
  have h2 : ∑ i : Fin t, (#(cls c i) : ℝ) = Fintype.card α := by
   have := card_biUnion (s := (univ : Finset (Fin t))) (t := cls c) fun i _ j _ hij => cls_disj c hij
   rw [huniv, card_univ] at this
   exact_mod_cast this.symm
  rw [← mul_sum, h2] at h1
  exact h1
 have hnum' : ∑ i : Fin t, ((#(cls c i) : ℝ) ^ 2 - #(cls c i)) - #𝔅 * ((A : ℝ) ^ 2 / t - A) ≤
   β * #𝔅 * (((A : ℝ) - k * θ) ^ 2 / (t - k) - (A : ℝ) ^ 2 / t) := by linarith
 have h3 := h58.trans hnum'
 have h4 := le_of_mul_le_mul_right h3 hΦ
 refine le_trans ?_ h4
 exact key _ fun B => @Finset.mem_filter _ _ (_) _ _
open Classical in
set_option maxHeartbeats 4000000 in
theorem frag_union (𝔅 : Finset (Finset α)) (C A k m : ℕ) (hAC : A ≤ C) (hB : ∀ B ∈ 𝔅, #B = C)
  (hst : ∀ B ∈ 𝔅, ∀ B' ∈ 𝔅, ∀ u v, u ≠ v → u ∈ B → v ∈ B → u ∈ B' → v ∈ B' → B = B')
  (hcov : ∀ u v, u ≠ v → ∃ B ∈ 𝔅, u ∈ B ∧ v ∈ B) (hk : k < t) {θ β : ℝ} (hθ : 0 ≤ θ)
  (hAk : k * θ ≤ A) (hΦ : 0 < ((A : ℝ) - k * θ) ^ 2 / (t - k) - (A : ℝ) ^ 2 / t)
  (hnum : (m : ℝ) * Fintype.card α - #𝔅 * ((A : ℝ) ^ 2 / t - A) ≤
   β * #𝔅 * (((A : ℝ) - k * θ) ^ 2 / (t - k) - (A : ℝ) ^ 2 / t))
  {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
  ∑ 𝒮 ∈ 𝔅.powerset.filter (fun 𝒮 => ∃ c : α → Fin t, (∀ i, #(cls c i) ≤ m) ∧
    4 * (p * (β * #𝔅)) ≤ (#(𝒮.filter (frag A k θ c)) : ℝ)), wt 𝔅 p 𝒮 ≤
   (t : ℝ) ^ Fintype.card α * Real.exp (-(2 * (p * (β * #𝔅)))) := by
 have hw : ∀ S, 0 ≤ wt 𝔅 p S := wt_nonneg hp0 hp1
 set 𝒞 := (univ : Finset (α → Fin t)).filter fun c => ∀ i, #(cls c i) ≤ m
 set w : (α → Fin t) → Finset α → ℝ := fun c B => if frag A k θ c B then 1 else 0
 have hsum : ∀ c (𝒮 : Finset (Finset α)), ∑ B ∈ 𝒮, w c B = (#(𝒮.filter (frag A k θ c)) : ℝ) := by
  intro c 𝒮; simp only [w]; rw [sum_boole]
 have hsub : 𝔅.powerset.filter (fun 𝒮 => ∃ c : α → Fin t, (∀ i, #(cls c i) ≤ m) ∧
    4 * (p * (β * #𝔅)) ≤ (#(𝒮.filter (frag A k θ c)) : ℝ)) ⊆
   𝒞.biUnion fun c => 𝔅.powerset.filter fun 𝒮 => 4 * (p * (β * #𝔅)) ≤ ∑ B ∈ 𝒮, w c B := by
  intro 𝒮 h
  obtain ⟨h1, c, h2, h3⟩ := mem_filter.mp h
  refine mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, h2⟩, mem_filter.mpr ⟨h1, ?_⟩⟩
  rw [hsum]; exact h3
 refine (sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => hw S).trans ?_
 refine (sum_biUnion_le' 𝒞 _ (wt 𝔅 p) hw).trans ?_
 have hterm : ∀ c ∈ 𝒞, ∑ 𝒮 ∈ 𝔅.powerset.filter (fun 𝒮 => 4 * (p * (β * #𝔅)) ≤ ∑ B ∈ 𝒮, w c B),
   wt 𝔅 p 𝒮 ≤ Real.exp (-(2 * (p * (β * #𝔅)))) := by
  intro c hc
  have := DPWeighted.weighted_upper_M 𝔅 (w c) (W := 1) one_pos (fun B _ => by
   simp only [w]; split_ifs <;> norm_num) hp0 hp1 (p * (β * #𝔅)) (by
    rw [hsum]
    exact mul_le_mul_of_nonneg_left (frag_count 𝔅 C A k m hAC hB hst hcov hk hθ hAk hΦ hnum c
     (mem_filter.mp hc).2) hp0)
  rwa [div_one] at this
 refine (sum_le_sum hterm).trans ?_
 rw [sum_const, nsmul_eq_mul]
 refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
 have h1 : #𝒞 ≤ #(univ : Finset (α → Fin t)) := card_le_card (filter_subset _ _)
 rw [card_univ, Fintype.card_fun, Fintype.card_fin] at h1
 exact_mod_cast h1
end DPFrag
namespace DPFrag
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α] {t : ℕ}
lemma nice_count (A k : ℕ) (θ : ℝ) (c : α → Fin t) (B D : Finset α) (hD : D ⊆ B) (hDA : #D = A)
  (hB : ¬ frag A k θ c B) {t1 : ℕ} (P : Fin t1 → Fin t) (hP : Function.Injective P) :
  t1 ≤ #((univ : Finset (Fin t1)).filter fun j => ¬ (#(D ∩ cls c (P j)) : ℝ) < θ) + k := by
 by_contra hlt
 have hlt := not_le.mp hlt
 have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin t1)))
  (fun j => (#(D ∩ cls c (P j)) : ℝ) < θ)
 rw [card_univ, Fintype.card_fin] at h1
 have h2 : k ≤ #((univ : Finset (Fin t1)).filter fun j => (#(D ∩ cls c (P j)) : ℝ) < θ) := by omega
 obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq h2
 refine hB ⟨D, hD, hDA, J.map ⟨P, hP⟩, by rw [card_map]; exact hJc, fun i hi => ?_⟩
 obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
 exact (mem_filter.mp (hJ hj)).2
set_option maxHeartbeats 4000000 in
theorem lemma59_fin (Rd Bl : SimpleGraph α) [DecidableRel Rd.Adj] [DecidableRel Bl.Adj]
  (A k : ℕ) (θ : ℝ) (c : α → Fin t) {t1 : ℕ} (P : Fin t1 → Fin t) (hP : Function.Injective P)
  (R : Finset α) (hPR : ∀ j, cls c (P j) ⊆ R)
  (r0 b s r Lb T : ℕ) (hr : 0 < r) (hb : 2 ≤ b) (hs : (s : ℝ) ≤ θ)
  (Irr : Finset (Fin t1 × Fin t1)) (𝔅 : Finset (Finset α)) (D : Finset α → Finset α)
  (hD : ∀ B ∈ 𝔅, D B ⊆ B) (hDA : ∀ B ∈ 𝔅, #(D B) = A) (hfrag : ∀ B ∈ 𝔅, ¬ frag A k θ c B)
  (f : ℝ) (hf0 : 0 ≤ f)
  (hf : f * (t1.choose r0) + #Irr * ((t1 - 2).choose (r0 - 2)) < (t1 - k).choose r0)
  (h𝔅 : 0 < #𝔅)
  (hlin : ∀ B ∈ 𝔅, ∀ B' ∈ 𝔅, B ≠ B' → ∀ x y, x ≠ y → x ∈ B → y ∈ B → x ∈ B' → y ∈ B' → False)
  (hcov : ∀ B ∈ 𝔅, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → Rd.Adj x y ∨ Bl.Adj x y)
  (hfree : ∀ B ∈ 𝔅, ∀ X ⊆ D B ∩ R, ¬ Bl.IsNClique (r + 1) X)
  (hLb : r * Lb + r * (b * s ^ 2) + ((r - 1) * (b * s) ^ 2 + r ^ 3) < r * ((b * s) ^ 2 - b * s) + r)
  (hT : ((b * (b - 1) * T : ℕ) : ℝ) ≤ f * #𝔅 * Lb) (hr0 : (20 + (b - 1)).choose 20 ≤ r0) :
  ∃ Y : Finset (Fin t1), #Y = 21 ∧ ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j →
   (i, j) ∉ Irr ∧ T ≤ GKRS.eC Rd.Adj (cls c (P i)) (cls c (P j)) := by
 classical
 refine DPLemma59.lemma59_det Rd Bl t1 r0 (t1 - k) b s r Lb T hr hb (fun j => cls c (P j))
  (fun i j hij => cls_disj c (fun h => hij (hP h))) Irr 𝔅 (fun B => D B ∩ R)
  (fun B => univ.filter fun j => ¬ (#(D B ∩ cls c (P j)) : ℝ) < θ) ?_ ?_ f hf0 hf h𝔅 hlin
  (fun B hB => inter_subset_left.trans (hD B hB)) ?_ hfree hLb hT hr0
 · intro B _ j hj
   have h1 := not_lt.mp (mem_filter.mp hj).2
   have h2 : D B ∩ R ∩ cls c (P j) = D B ∩ cls c (P j) := by
    rw [inter_assoc, inter_eq_right.mpr (hPR j)]
   rw [h2]
   exact_mod_cast hs.trans h1
 · intro B hB
   have := nice_count A k θ c B (D B) (hD B hB) (hDA B hB) (hfrag B hB) P hP
   omega
 · intro B hB x hx y hy hxy
   exact hcov B hB x (hD B hB (mem_inter.mp hx).1) y (hD B hB (mem_inter.mp hy).1) hxy
end DPFrag
namespace DPBlow
open Finset DPChernoff
open Classical in
set_option maxHeartbeats 4000000 in
theorem blow_union2 {V : Type*} [DecidableEq V] {n : ℕ} (b : Fin n → Finset V)
  (hbd : ∀ a c, a ≠ c → Disjoint (b a) (b c)) (C : ℕ)
  (hC0 : 0 < C) (hC : ∀ a, #(b a) ≤ C) {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ : (C : ℝ) ≤ θ) :
  ∑ S ∈ (Pr n).powerset.filter (fun S => ∃ U ⊆ univ.biUnion b, ∃ U' ⊆ univ.biUnion b,
    θ ≤ #U ∧ θ ≤ #U' ∧ ∑ e ∈ S, bw b U U' e ≤ p * (((#U : ℝ) - C) * #U') / 4), wt (Pr n) p S ≤
   4 ^ #(univ.biUnion b) * Real.exp (-(p * (θ * (θ - C)) / (4 * (2 * (C : ℝ) ^ 2)))) := by
 set Vs := univ.biUnion b
 set 𝒰 := (Vs.powerset ×ˢ Vs.powerset).filter fun UU : Finset V × Finset V =>
  θ ≤ #UU.1 ∧ θ ≤ #UU.2
 set Bad : Finset V × Finset V → Finset (Finset (Fin n × Fin n)) := fun UU =>
  (Pr n).powerset.filter (fun S => ∑ e ∈ S, bw b UU.1 UU.2 e ≤ p * (∑ e ∈ Pr n, bw b UU.1 UU.2 e) / 4)
 have hw : ∀ S, 0 ≤ wt (Pr n) p S := wt_nonneg hp0 hp1
 have hsub : (Pr n).powerset.filter (fun S => ∃ U ⊆ Vs, ∃ U' ⊆ Vs,
   θ ≤ #U ∧ θ ≤ #U' ∧ ∑ e ∈ S, bw b U U' e ≤ p * (((#U : ℝ) - C) * #U') / 4) ⊆ 𝒰.biUnion Bad := by
  intro S hS
  obtain ⟨hSP, U, hU, U', hU', h1, h2, h3⟩ := mem_filter.mp hS
  refine mem_biUnion.mpr ⟨(U, U'), mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr hU,
   mem_powerset.mpr hU'⟩, h1, h2⟩, mem_filter.mpr ⟨hSP, h3.trans ?_⟩⟩
  have h5 := mul_le_mul_of_nonneg_left (mean_lower b hbd C hC U U' hU hU') hp0
  linarith
 have hA := sum_le_sum_of_subset_of_nonneg (f := wt (Pr n) p) hsub (fun S _ _ => hw S)
 have hterm : ∀ UU ∈ 𝒰, ∑ S ∈ Bad UU, wt (Pr n) p S ≤
   Real.exp (-(p * (θ * (θ - C)) / (4 * (2 * (C : ℝ) ^ 2)))) := by
  intro UU hUU
  obtain ⟨hUU1, h1, h2⟩ := mem_filter.mp hUU
  obtain ⟨hU, hU'⟩ := mem_product.mp hUU1
  refine (blow_lower b C hC0 hC UU.1 UU.2 hp0 hp1).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  have hm := mean_lower b hbd C hC UU.1 UU.2 (mem_powerset.mp hU) (mem_powerset.mp hU')
  have h4 : θ * (θ - C) ≤ ((#UU.1 : ℝ) - C) * #UU.2 := by
   have : 0 ≤ θ - C := by linarith
   nlinarith
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h4.trans hm) hp0) (by positivity)
 have hB : ∑ S ∈ 𝒰.biUnion Bad, wt (Pr n) p S ≤
   4 ^ #Vs * Real.exp (-(p * (θ * (θ - C)) / (4 * (2 * (C : ℝ) ^ 2)))) := by
  refine (sum_biUnion_le' 𝒰 Bad (wt (Pr n) p) hw).trans ((sum_le_sum hterm).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h1 : #𝒰 ≤ #(Vs.powerset ×ˢ Vs.powerset) := card_le_card (filter_subset _ _)
  rw [card_product, card_powerset] at h1
  have h2 : 2 ^ #Vs * 2 ^ #Vs = 4 ^ #Vs := by rw [← mul_pow]; norm_num
  rw [h2] at h1
  exact_mod_cast h1
 convert hA.trans hB using 3
 all_goals rfl
end DPBlow
namespace DPCaseII
open Finset DPBlow
open Classical in
set_option maxHeartbeats 16000000 in
theorem caseIIa_parts (γ α ε : ℝ) (s : ℕ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hα : 0 < α) (hε : 0 < ε)
  (hε1 : ε ≤ 1) (hsmall : 882 * ε ≤ (γ / 4) ^ 21 / 2) :
  ∃ η : ℝ, 0 < η ∧ ∃ C₀ : ℕ, ∀ C' C : ℕ, C₀ ≤ C' → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
   ∀ (z : ℕ) (nn : Fin z → ℕ) (b : ∀ i, Fin (nn i) → Finset (Fin N))
    (S : Finset (Σ i, Fin (nn i) × Fin (nn i))) (p : ℝ), 0 < p → 0 < z →
    (∀ i, ∀ a c, a ≠ c → Disjoint (b i a) (b i c)) →
    (∀ X Y : Finset (Fin N), η * N ≤ #X → η * N ≤ #Y →
     (#((Atot nn b S).interedges X Y) : ℝ) ≤ 4 * (z * p) * #X * #Y) →
    (∀ i, ∀ U ⊆ univ.biUnion (b i), ∀ U' ⊆ univ.biUnion (b i), γ / 8 * (η * N) ≤ #U →
     γ / 8 * (η * N) ≤ #U' →
     p * (((#U : ℝ) - C) * #U') / 4 < ∑ e ∈ slice nn S i, bw (b i) U U' e) →
    (∀ u v, #(univ.filter fun i => (DP522.Agr (b i) (slice nn S i)).Adj u v) ≤ 5) →
    ∀ (Rd Bl : SimpleGraph (Fin N)), (∀ u v, (Atot nn b S).Adj u v → Rd.Adj u v ∨ Bl.Adj u v) →
    ∀ (R : Finset (Fin N)), α * N ≤ #R →
    ∀ (Z : Finset (Fin z)), (z : ℝ) / 2 ≤ #Z → ∀ (W : Fin z → Fin 21 → Finset (Finset (Fin N))),
    (∀ i ∈ Z, ∀ a, ∀ I ∈ W i a, (∃ j, I ⊆ b i j) ∧ #I = C' ∧ I ⊆ R) →
    (∀ i ∈ Z, ∀ a, ∀ I ∈ W i a, ∀ I' ∈ W i a, I ≠ I' → Disjoint I I') →
    (∀ i ∈ Z, ∀ a c, a ≠ c → ∀ I ∈ W i a, ∀ I' ∈ W i c, ∀ A ⊆ I, ∀ B ⊆ I', #A = s → #B = s →
     ¬ ∀ x ∈ A, ∀ y ∈ B, Bl.Adj x y) →
    (∀ i ∈ Z, ∀ a, γ * N ≤ #((W i a).biUnion id)) →
    ∃ (τ : Fin 21 → Finset (Fin N)) (m : ℕ), (∀ a, #(τ a) = m ∧ τ a ⊆ R) ∧ η * N ≤ m ∧
     ∀ a c, a ≠ c → Disjoint (τ a) (τ c) ∧
      DPEnergy.Reg (Rd ⊓ Atot nn b S) ε (z * p) (τ a) (τ c) ∧
      (γ / 4) ^ 23 / 1280 * (z * p) ≤ ((Rd ⊓ Atot nn b S).edgeDensity (τ a) (τ c) : ℝ) := by
 set β : ℝ := γ / 4 with hβ
 have hβ0 : 0 < β := by positivity
 set κ : ℝ := γ / 4 with hκ
 obtain ⟨t₀, ht₀⟩ := exists_nat_ge (max 8 (max (4 / κ) (2 / ε)))
 have ht8 : 8 ≤ t₀ := by
  have : (8 : ℝ) ≤ t₀ := (le_max_left _ _).trans ht₀
  exact_mod_cast this
 have htκ : 4 ≤ κ * t₀ := by
  have : 4 / κ ≤ t₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans ht₀
  rw [div_le_iff₀ (by positivity)] at this; linarith
 have htε : 2 ≤ ε * t₀ := by
  have : 2 / ε ≤ t₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans ht₀
  rw [div_le_iff₀ hε] at this; linarith
 obtain ⟨η₁, hη₁, n₀, hsrl⟩ := DPSub.srl_on_set ε 4 κ hε hε1 (by norm_num) (by positivity)
  (by rw [hκ]; linarith) t₀ ht8 htκ
 set η : ℝ := η₁ * α with hη
 have hη0 : 0 < η := by positivity
 set ω : ℝ := β * η / 2 with hω
 have hω0 : 0 < ω := by positivity
 obtain ⟨K, hK⟩ := exists_nat_ge (2 / ω)
 obtain ⟨g₀, hg₀⟩ := kst_numerics s K
 obtain ⟨C₀, hC₀⟩ := exists_nat_ge (2 * (g₀ + 1) / ω)
 refine ⟨η, hη0, C₀, fun C' C hC' => ?_⟩
 have hωC' : 2 * ((g₀ : ℝ) + 1) ≤ ω * C' := by
  have h1 : 2 * ((g₀ : ℝ) + 1) / ω ≤ C' := hC₀.trans (by exact_mod_cast hC')
  rw [div_le_iff₀ hω0] at h1; linarith
 have hC'0 : (0 : ℝ) < C' := by
  by_contra h
  have : (C' : ℝ) ≤ 0 := not_lt.mp h
  have h0 : (0 : ℝ) ≤ g₀ := Nat.cast_nonneg _
  nlinarith
 set g : ℕ := ⌊ω * C'⌋₊ with hg
 have hgle : (g : ℝ) ≤ ω * C' := Nat.floor_le (by positivity)
 have hglt : ω * C' < g + 1 := Nat.lt_floor_add_one _
 have hgg₀ : g₀ ≤ g := by
  have : (g₀ : ℝ) ≤ g := by have h0 : (0 : ℝ) ≤ g₀ := Nat.cast_nonneg _; linarith
  exact_mod_cast this
 have hC'K : C' ≤ K * g := by
  have h0 : (0 : ℝ) ≤ g₀ := Nat.cast_nonneg _
  have h1 : ω * C' / 2 ≤ g := by linarith
  have h2 : 2 ≤ K * ω := by rw [div_le_iff₀ hω0] at hK; linarith
  have h3 : (C' : ℝ) ≤ K * g := by
   calc (C' : ℝ) = 2 * (C' / 2) := by ring
     _ ≤ (K * ω) * (C' / 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
     _ = K * (ω * C' / 2) := by ring
     _ ≤ K * g := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  exact_mod_cast h3
 obtain ⟨m', hm', hnum⟩ := hg₀ g hgg₀
 obtain ⟨N₁, hN₁⟩ := exists_nat_ge (max (n₀ / α) (4 * C / ω + 1))
 refine ⟨N₁ + 1, fun N hN z nn b S p hp hz hbd h519 hblow hmult Rd Bl hcol R hR Z hZ W hWb hWd hlink hWbig => ?_⟩
 have hNR : (N₁ : ℝ) + 1 ≤ N := by exact_mod_cast hN
 have hN0 : (0 : ℝ) < N := by have : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _; linarith
 have hnR : n₀ ≤ #R := by
  have h1 : n₀ / α ≤ (N : ℝ) := ((le_max_left _ _).trans hN₁).trans (by linarith)
  rw [div_le_iff₀ hα] at h1
  have : (n₀ : ℝ) ≤ #R := by linarith
  exact_mod_cast this
 have hCN : 4 * (C : ℝ) ≤ ω * N := by
  have h1 : 4 * C / ω + 1 ≤ (N : ℝ) := ((le_max_right _ _).trans hN₁).trans (by linarith)
  have h2 : 4 * C / ω ≤ (N : ℝ) := by linarith
  rw [div_le_iff₀ hω0] at h2; linarith
 have hzR : (0 : ℝ) < z := by exact_mod_cast hz
 have hRN : (#R : ℝ) ≤ N := by
  have : #R ≤ Fintype.card (Fin N) := card_le_univ _
  rw [Fintype.card_fin] at this; exact_mod_cast this
 have hRpos : (0 : ℝ) < #R := lt_of_lt_of_le (by positivity) hR
 have hηR : η * N ≤ η₁ * #R := by rw [hη, mul_assoc]; exact mul_le_mul_of_nonneg_left hR hη₁.le
 set G : SimpleGraph (Fin N) := Rd ⊓ Atot nn b S with hG
 obtain ⟨F, m, hFR, hFd, hFm, hεm, hcov, hirr, hmle⟩ := hsrl (Fin N) G R (z * p) (by positivity) hnR (by
  intro X _ Y _ _ hX hY
  have h1 := h519 X Y (hηR.trans hX) (hηR.trans hY)
  have h2 : #(G.interedges X Y) ≤ #((Atot nn b S).interedges X Y) := by
   refine card_le_card fun e he => ?_
   rw [SimpleGraph.interedges, Rel.mem_interedges_iff] at he ⊢
   exact ⟨he.1, he.2.1, he.2.2.2⟩
  have h3 : (#(G.interedges X Y) : ℝ) ≤ #((Atot nn b S).interedges X Y) := by exact_mod_cast h2
  exact h3.trans h1)
 have hmη : η * N ≤ m := by
  have h1 : ε * (m : ℝ) ≤ m := by
   have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
   nlinarith
  linarith
 have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hmη
 have hFbig : (t₀ : ℝ) / 2 ≤ #F := by
  have ht0 : (0 : ℝ) < t₀ := by exact_mod_cast (by omega : 0 < t₀)
  have h1 : (1 - κ) * (#R : ℝ) ≤ #F * (#R / t₀) :=
   hcov.trans (mul_le_mul_of_nonneg_left hmle (Nat.cast_nonneg _))
  have h2 : (1 : ℝ) / 2 * #R ≤ #F * (#R / t₀) := by
   refine le_trans (mul_le_mul_of_nonneg_right ?_ hRpos.le) h1
   rw [hκ]; linarith
  rw [mul_div_assoc', le_div_iff₀ ht0] at h2
  have h3 : (1 / 2 * (t₀ : ℝ)) * #R ≤ #F * #R := by linarith
  have := le_of_mul_le_mul_right h3 hRpos
  linarith
 have hFε : 1 ≤ ε * #F := by nlinarith
 have hF0 : 0 < #F := by
  have : (0 : ℝ) < #F := by
   by_contra h
   have : (#F : ℝ) ≤ 0 := not_lt.mp h
   nlinarith
  exact_mod_cast this
 have hFcard : #(F.biUnion id) = #F * m := DPEnergy.card_union_pieces F hFd m hFm
 have hFsub : F.biUnion id ⊆ R := biUnion_subset.mpr hFR
 have hFmN : (#F : ℝ) * m ≤ N := by
  have : #F * m ≤ #R := hFcard ▸ card_le_card hFsub
  have : (#F : ℝ) * m ≤ #R := by exact_mod_cast this
  linarith
 have hZne : Z.Nonempty := by
  rw [← card_pos]
  have : (0 : ℝ) < #Z := by linarith
  exact_mod_cast this
 have hWsub : ∀ i ∈ Z, ∀ a, (W i a).biUnion id ⊆ R := fun i hi a =>
  biUnion_subset.mpr fun I hI => (hWb i hi a I hI).2.2
 have hWcard : ∀ i ∈ Z, ∀ a, (#(W i a) : ℝ) * C' ≤ N := by
  intro i hi a
  have h1 := card_biUnion (s := W i a) (t := id) fun I hI I' hI' h => hWd i hi a I hI I' hI' h
  have h2 : ∑ I ∈ W i a, #(id I) = #(W i a) * C' := by
   rw [sum_congr rfl fun I hI => (show #(id I) = C' from (hWb i hi a I hI).2.1), sum_const, smul_eq_mul]
  have h3 : #(W i a) * C' ≤ #R := by rw [← h2, ← h1]; exact card_le_card (hWsub i hi a)
  have : (#(W i a) : ℝ) * C' ≤ #R := by exact_mod_cast h3
  linarith
 have hbm : γ / 8 * (η * N) ≤ β * m / 2 := by rw [hβ]; nlinarith
 have hω2 : ω * N ≤ β * m / 2 := by rw [hω]; nlinarith
 obtain ⟨τ, hτF, hτ⟩ := DP522.lemma522_det G Bl nn b (slice nn S) C C' s 5 g m m' (p := p) (q := z * p)
  (ε := ε) hβ0 Z hZne (fun i _ => slice_subset nn S i) (fun i _ => hbd i)
  (fun i _ U hU U' hU' h1 h2 => by
   have h3 := hblow i U hU U' hU' (hbm.trans h1) (hbm.trans h2)
   refine lt_of_le_of_lt ?_ h3
   have h4 : β * m / 2 * (β * m / 2 - C) ≤ ((#U : ℝ) - C) * #U' := by
    have a1 : 0 ≤ β * m / 2 - C := by
     have : (0 : ℝ) ≤ C := Nat.cast_nonneg _
     linarith
    nlinarith
   have := mul_le_mul_of_nonneg_left h4 hp.le
   linarith)
  (fun i _ e he u hu v hv => by
   have huv : u ≠ v := fun h => Finset.disjoint_left.mp (hbd i e.1 e.2 (by
    have h' := slice_subset nn S i he
    simp only [Pr, mem_filter, mem_univ, true_and] at h'
    exact h'.ne)) hu (h ▸ hv)
   have hA : (Atot nn b S).Adj u v := by
    unfold Atot
    rw [SimpleGraph.iSup_adj]
    exact ⟨i, (SimpleGraph.fromRel_adj _ _ _).mpr ⟨huv, Or.inl ⟨e, he, hu, hv⟩⟩⟩
   exact (hcol u v hA).imp (fun h => ⟨h, hA⟩) id)
  (fun u v => (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hmult u v))
  W (fun i hi a I hI => (hWb i hi a I hI).1) (fun i hi a I hI => (hWb i hi a I hI).2.1.le) hWd hlink
  (fun i hi a => by
   have h1 := hWcard i hi a
   have h2 : (#(W i a) : ℝ) * g ≤ #(W i a) * (ω * C') :=
    mul_le_mul_of_nonneg_left hgle (Nat.cast_nonneg _)
   have h3 : (#(W i a) : ℝ) * (ω * C') = ω * (#(W i a) * C') := by ring
   have h4 : ω * ((#(W i a) : ℝ) * C') ≤ ω * N := mul_le_mul_of_nonneg_left h1 hω0.le
   linarith)
  hm' (fun x y h1 h2 h3 _ => hnum x y h1 (h2.trans hC'K) h3) F hF0 hFm (by
   refine le_trans (le_of_eq ?_) hirr.le
   congr!) hFε hsmall
  (by
   have a1 : 0 ≤ β * m / 2 - C := by
    have : (0 : ℝ) ≤ C := Nat.cast_nonneg _
    linarith
   positivity)
  (fun i hi a => by
   have h1 := hWbig i hi a
   have h2 : #((W i a).biUnion id) ≤ #((W i a).biUnion id ∩ F.biUnion id) + #(R \ F.biUnion id) := by
    refine (card_le_card (t := ((W i a).biUnion id ∩ F.biUnion id) ∪ (R \ F.biUnion id))
     fun x hx => ?_).trans (card_union_le _ _)
    by_cases hxF : x ∈ F.biUnion id
    · exact mem_union_left _ (mem_inter.mpr ⟨hx, hxF⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hWsub i hi a hx, hxF⟩)
   have h3 := card_sdiff_add_card_eq_card hFsub
   rw [hFcard] at h3
   have h3' : (#(R \ F.biUnion id) : ℝ) + #F * m = #R := by exact_mod_cast h3
   have h2' : (#((W i a).biUnion id) : ℝ) ≤ #((W i a).biUnion id ∩ F.biUnion id) +
     #(R \ F.biUnion id) := by exact_mod_cast h2
   have h4 : κ * (#R : ℝ) ≤ κ * N := mul_le_mul_of_nonneg_left hRN (by positivity)
   have h5 : β * ((#F : ℝ) * m) ≤ β * N := mul_le_mul_of_nonneg_left hFmN hβ0.le
   have h6 : κ * (N : ℝ) = γ / 4 * N := by rw [hκ]
   have h7 : β * (N : ℝ) = γ / 4 * N := by rw [hβ]
   have h8 : 0 < γ * (N : ℝ) := by positivity
   nlinarith)
 refine ⟨τ, m, fun a => ⟨hFm _ (hτF a), hFR _ (hτF a)⟩, hmη, fun a c hac => ?_⟩
 obtain ⟨hne, hreg, hden⟩ := hτ a c hac
 refine ⟨hFd (hτF a) (hτF c) hne, by convert hreg, ?_⟩
 have hdisj : Disjoint (τ a) (τ c) := hFd (hτF a) (hτF c) hne
 rw [SimpleGraph.edgeDensity_def]
 push_cast
 rw [hFm _ (hτF a), hFm _ (hτF c), le_div_iff₀ (by positivity)]
 have e1 : #((Rd ⊓ Atot nn b S).interedges (τ a) (τ c)) =
   #((τ a ×ˢ τ c).filter fun uv => G.Adj uv.1 uv.2) := by
  congr 1
 rw [e1]
 have h1 : β * m / 4 ≤ β * m / 2 - C := by
  have : 4 * (C : ℝ) ≤ β * m / 2 := by linarith
  have : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  linarith
 have h2 : p * (β * m / 2 * (β * m / 4)) / 8 ≤ p * (β * m / 2 * (β * m / 2 - C)) / 8 := by
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ β * m / 2)) hp.le
  linarith
 have h3 : β ^ 21 / 2 * (z / 2) * (p * (β * m / 2 * (β * m / 4)) / 8) ≤
   β ^ 21 / 2 * #Z * (p * (β * m / 2 * (β * m / 2 - C)) / 8) := by
  refine mul_le_mul (mul_le_mul_of_nonneg_left hZ (by positivity)) h2 (by positivity) (by positivity)
 have h4 := h3.trans hden
 have e2 : β ^ 21 / 2 * (z / 2) * (p * (β * m / 2 * (β * m / 4)) / 8) =
   5 * (β ^ 23 / 1280 * (z * p) * (m * m)) := by ring
 rw [e2] at h4
 push_cast at h4
 have h5 := le_of_mul_le_mul_left h4 (by norm_num : (0 : ℝ) < 5)
 refine le_trans h5 (le_of_eq ?_)
 congr!
end DPCaseII
namespace DPCaseII
open Finset
lemma class_colouring {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (Finset α)) (m : ℕ)
  (hm : 0 < m) (hFd : (F : Set (Finset α)).PairwiseDisjoint id) (hFm : ∀ x ∈ F, #x = m) :
  ∃ (t : ℕ) (c : α → Fin t) (P : Fin #F → Fin t), Function.Injective P ∧
   (∀ j, DPFrag.cls c (P j) = (F.equivFin.symm j).1) ∧ (∀ i, #(DPFrag.cls c i) ≤ m) ∧
   #F < t ∧ m * (t - 1) ≤ Fintype.card α := by
 classical
 obtain ⟨F₁, hF₁, hF₁d, hF₁r⟩ := DPEnergy.exists_pieces m hm (univ \ F.biUnion id)
 have hcross : ∀ x ∈ F, ∀ y ∈ F₁, Disjoint x y := fun x hx y hy =>
  Finset.disjoint_left.mpr fun a ha hb =>
   (mem_sdiff.mp ((hF₁ y hy).1 hb)).2 (mem_biUnion.mpr ⟨x, hx, ha⟩)
 set Q := F ∪ F₁
 have hQm : ∀ x ∈ Q, #x = m := fun x hx => (mem_union.mp hx).elim (hFm x) (fun h => (hF₁ x h).2)
 have hQd : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Disjoint x y := by
  intro x hx y hy hxy
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact hFd hx hy hxy
  · exact hcross x hx y hy
  · exact (hcross y hy x hx).symm
  · exact hF₁d hx hy hxy
 set e := Q.equivFin with he
 let c : α → Fin (#Q + 1) := fun a =>
  if h : ∃ q : Q, a ∈ q.1 then (e h.choose).castSucc else Fin.last _
 have hc : ∀ (q : Q) a, a ∈ q.1 → c a = (e q).castSucc := by
  intro q a ha
  have hex : ∃ q : Q, a ∈ q.1 := ⟨q, ha⟩
  have : hex.choose = q := by
   by_contra hne
   exact Finset.disjoint_left.mp (hQd _ hex.choose.2 _ q.2 (fun h => hne (Subtype.ext h)))
    hex.choose_spec ha
  simp only [c, dif_pos hex, this]
 have hcls : ∀ q : Q, DPFrag.cls c (e q).castSucc = q.1 := by
  intro q
  ext a
  simp only [DPFrag.cls, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    by_cases hex : ∃ q : Q, a ∈ q.1
    · obtain ⟨q', ha⟩ := hex
      rw [hc q' a ha] at h
      have : q' = q := e.injective (Fin.castSucc_injective _ h)
      rw [← this]; exact ha
    · simp only [c, dif_neg hex] at h
      exact absurd h.symm (Fin.castSucc_lt_last _).ne
  · exact hc q a
 have hlast : #(DPFrag.cls c (Fin.last _)) ≤ m := by
  have : DPFrag.cls c (Fin.last _) ⊆ (univ \ F.biUnion id) \ F₁.biUnion id := by
   intro a ha
   have h := (mem_filter.mp ha).2
   have hno : ∀ q ∈ Q, a ∉ q := by
    intro q hq haq
    rw [hc ⟨q, hq⟩ a haq] at h
    exact absurd h (Fin.castSucc_lt_last _).ne
   refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun h' => ?_⟩, fun h' => ?_⟩
   · obtain ⟨q, hq, hx⟩ := mem_biUnion.mp h'
     exact hno q (mem_union_left _ hq) hx
   · obtain ⟨q, hq, hx⟩ := mem_biUnion.mp h'
     exact hno q (mem_union_right _ hq) hx
  exact (card_le_card this).trans hF₁r.le
 refine ⟨#Q + 1, c, fun j => (e ⟨(F.equivFin.symm j).1, mem_union_left _ (F.equivFin.symm j).2⟩).castSucc,
  ?_, fun j => hcls _, ?_, ?_, ?_⟩
 · intro i j hij
   have h1 := e.injective (Fin.castSucc_injective _ hij)
   have h2 := congrArg Subtype.val h1
   exact F.equivFin.symm.injective (Subtype.ext h2)
 · intro i
   refine Fin.lastCases hlast (fun k => ?_) i
   have := hcls (e.symm k)
   rw [Equiv.apply_symm_apply] at this
   rw [this, hQm _ (e.symm k).2]
 · have : #F ≤ #Q := card_le_card subset_union_left
   omega
 · have h1 := card_biUnion (s := Q) (t := id) fun x hx y hy h => hQd x hx y hy h
   have h2 : ∑ x ∈ Q, #(id x) = #Q * m := by
    rw [sum_congr rfl fun x hx => (show #(id x) = m from hQm x hx), sum_const, smul_eq_mul]
   have h3 : #(Q.biUnion id) ≤ Fintype.card α := card_le_univ _
   rw [h1, h2] at h3
   have : #Q + 1 - 1 = #Q := by omega
   rw [this, mul_comm]; exact h3
def FragOK {N : ℕ} (α φ p : ℝ) (A tmin Tmax : ℕ) (𝔅 𝒮 : Finset (Finset (Fin N))) : Prop :=
 ∀ t, tmin ≤ t → t ≤ Tmax → ∀ c : Fin N → Fin t, (∀ i, #(DPFrag.cls c i) ≤ N / (t - 1)) →
  ∀ X ⊆ 𝒮, (∀ B ∈ X, DPFrag.frag A ⌊α * t / 16⌋₊ ((A : ℝ) / (4 * t)) c B) →
   (#X : ℝ) ≤ 4 * (p * (φ / 8 * #𝔅))
open Classical in
set_option maxHeartbeats 16000000 in
theorem caseIIb_parts (α φ : ℝ) (C' : ℕ) (hα : 0 < α) (hα1 : α ≤ 1) (hφ : 0 < φ) (hφ1 : φ ≤ 1)
  (hC' : 2 ≤ C') : ∃ ρ : ℝ, ρ = φ * α / 32768 ∧ 0 < ρ ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
   ∃ η : ℝ, 0 < η ∧ ∃ tmin Tmax C₀ : ℕ, 2 ≤ tmin ∧ ∀ C : ℕ, C₀ ≤ C → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
   ∀ (𝔅 : Finset (Finset (Fin N))), (∀ B ∈ 𝔅, #B = C) →
    (∀ B ∈ 𝔅, ∀ B' ∈ 𝔅, ∀ u v, u ≠ v → u ∈ B → v ∈ B → u ∈ B' → v ∈ B' → B = B') →
    (∀ u v, u ≠ v → ∃ B ∈ 𝔅, u ∈ B ∧ v ∈ B) → #𝔅 * (C * (C - 1)) = N * (N - 1) →
   ∀ p : ℝ, 0 < p → p ≤ 1 →
   (∑ 𝒮 ∈ 𝔅.powerset.filter (fun 𝒮 => ¬ FragOK α φ p (C - ⌊ρ * C⌋₊) tmin Tmax 𝔅 𝒮),
    DPChernoff.wt 𝔅 p 𝒮 ≤ Tmax * ((Tmax : ℝ) ^ N * Real.exp (-(2 * (p * (φ / 8 * #𝔅)))))) ∧
   (1 ≤ p * N → ∀ 𝒮 ⊆ 𝔅, FragOK α φ p (C - ⌊ρ * C⌋₊) tmin Tmax 𝔅 𝒮 →
    (∀ X Y : Finset (Fin N), Disjoint X Y → η * N ≤ #X → η * N ≤ #Y →
     (#((DPWeighted.blkG 𝒮).interedges X Y) : ℝ) ≤ 2 * p * #X * #Y) →
    ∀ (Rd Bl : SimpleGraph (Fin N)), (∀ u v, (DPWeighted.blkG 𝒮).Adj u v → Rd.Adj u v ∨ Bl.Adj u v) →
    ∀ (R : Finset (Fin N)), α * N ≤ #R → ∀ 𝔅g ⊆ 𝒮, φ * p * #𝔅 ≤ #𝔅g →
    ∀ D : Finset (Fin N) → Finset (Fin N), (∀ B ∈ 𝔅g, D B ⊆ B ∧ #(D B) = C - ⌊ρ * C⌋₊ ∧
     ∀ X ⊆ D B ∩ R, ¬ Bl.IsNClique C' X) →
    ∃ (τ : Fin 21 → Finset (Fin N)) (m : ℕ), (∀ a, #(τ a) = m ∧ τ a ⊆ R) ∧ η * N ≤ m ∧
     ∀ a c, a ≠ c → Disjoint (τ a) (τ c) ∧
      DPEnergy.Reg (Rd ⊓ DPWeighted.blkG 𝒮) ε p (τ a) (τ c) ∧
      τ₀ * p ≤ ((Rd ⊓ DPWeighted.blkG 𝒮).edgeDensity (τ a) (τ c) : ℝ)) := by
 set r0 : ℕ := (20 + (2 * C' - 1)).choose 20 with hr0
 have hr02 : 2 ≤ r0 := by
  have h1 : 21 ≤ 20 + (2 * C' - 1) := by omega
  have h2 : (21 : ℕ).choose 20 ≤ r0 := Nat.choose_le_choose 20 h1
  have h3 : (21 : ℕ).choose 20 = 21 := by decide
  omega
 set f : ℝ := 1 / 2 ^ r0 / 4 with hf
 have hf0 : 0 < f := by positivity
 have hC'R : (2 : ℝ) ≤ C' := by exact_mod_cast hC'
 set ρ : ℝ := φ * α / 32768 with hρ
 have hρ0 : 0 < ρ := by positivity
 have hφα : φ * α ≤ 1 := by nlinarith
 have hρ8 : ρ ≤ 1 / 8 := by rw [hρ]; linarith
 refine ⟨ρ, rfl, hρ0, f * φ / (32768 * (C' : ℝ) ^ 2), by positivity,
  min 1 (1 / 2 ^ r0 / (8 * (r0 : ℝ) ^ 2)), by positivity, fun ε hε hεle => ?_⟩
 have hε1 : ε ≤ 1 := hεle.trans (min_le_left _ _)
 have hεr : ε * (8 * (r0 : ℝ) ^ 2) ≤ 1 / 2 ^ r0 := by
  have h := hεle.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h; exact h
 obtain ⟨u, hu⟩ := exists_nat_ge (16384 / (φ * α) + 32 / α)
 set t₀ : ℕ := 2 * (u + 2 * r0 + 8) with ht₀
 obtain ⟨η₁, hη₁, n₀, hsrl⟩ := DPSub.srl_on_set ε 2 (1 / 2) hε hε1 (by norm_num) (by norm_num)
  (by norm_num) t₀ (by omega) (by
   have : (8 : ℝ) ≤ t₀ := by exact_mod_cast (by omega : 8 ≤ t₀)
   linarith)
 set η : ℝ := η₁ * α with hη
 have hη0 : 0 < η := by positivity
 obtain ⟨Tmax, hTmax⟩ := exists_nat_ge (1 / η + 1)
 set tmin : ℕ := u + 2 * r0 + 8 with htmin
 obtain ⟨C₀, hC₀⟩ := exists_nat_ge (max (32768 * Tmax / (φ * α)) (8 * Tmax * (4 * C' + 1) + 2))
 refine ⟨η, hη0, tmin, Tmax, C₀, by omega, fun C hC => ?_⟩
 have hCR : (C₀ : ℝ) ≤ C := by exact_mod_cast hC
 have hC1 : 32768 * Tmax / (φ * α) ≤ (C : ℝ) := ((le_max_left _ _).trans hC₀).trans hCR
 have hC2 : 8 * Tmax * (4 * C' + 1) + 2 ≤ (C : ℝ) := ((le_max_right _ _).trans hC₀).trans hCR
 have hT0 : (0 : ℝ) < Tmax := lt_of_lt_of_le (by positivity) hTmax
 have hC2' : (2 : ℝ) ≤ C := le_trans (by
  have : (0 : ℝ) ≤ 8 * Tmax * (4 * C' + 1) := by positivity
  linarith) hC2
 have hC0 : (0 : ℝ) < C := by linarith
 set A : ℕ := C - ⌊ρ * C⌋₊ with hA
 have hfl : (⌊ρ * C⌋₊ : ℝ) ≤ ρ * C := Nat.floor_le (by positivity)
 have hflC : ⌊ρ * C⌋₊ ≤ C := by
  have : (⌊ρ * C⌋₊ : ℝ) ≤ C := by nlinarith
  exact_mod_cast this
 have hAR : (A : ℝ) = C - ⌊ρ * C⌋₊ := by rw [hA, Nat.cast_sub hflC]
 have hA1 : (1 - ρ) * C ≤ (A : ℝ) := by rw [hAR]; linarith
 have hA2 : (A : ℝ) ≤ C := by rw [hAR]; have : (0 : ℝ) ≤ ⌊ρ * C⌋₊ := Nat.cast_nonneg _; linarith
 have hAC : A ≤ C := Nat.sub_le _ _
 have hAhalf : (C : ℝ) / 2 ≤ A := by
  have := mul_le_mul_of_nonneg_right hρ8 hC0.le
  linarith
 obtain ⟨N₁, hN₁⟩ := exists_nat_ge (max (n₀ / α) (max (16384 / (φ * α) + 2)
  (16384 * (C' : ℝ) ^ 2 * Tmax ^ 2 / (f * φ) + 2)))
 have hnumt : ∀ N : ℕ, N₁ ≤ N → ∀ 𝔅 : Finset (Finset (Fin N)), #𝔅 * (C * (C - 1)) = N * (N - 1) →
   ∀ t : ℕ, tmin ≤ t → t ≤ Tmax → ∀ m : ℕ, m * (t - 1) ≤ N →
   ⌊α * t / 16⌋₊ < t ∧ (⌊α * t / 16⌋₊ : ℝ) * ((A : ℝ) / (4 * t)) ≤ A ∧
   0 < ((A : ℝ) - ⌊α * t / 16⌋₊ * ((A : ℝ) / (4 * t))) ^ 2 / (t - ⌊α * t / 16⌋₊) - (A : ℝ) ^ 2 / t ∧
   (m : ℝ) * N - #𝔅 * ((A : ℝ) ^ 2 / t - A) ≤ φ / 8 * #𝔅 *
    (((A : ℝ) - ⌊α * t / 16⌋₊ * ((A : ℝ) / (4 * t))) ^ 2 / (t - ⌊α * t / 16⌋₊) - (A : ℝ) ^ 2 / t) := by
  intro N hN 𝔅 h𝔅 t ht1 ht2 m hm
  have hNR : (N₁ : ℝ) ≤ N := by exact_mod_cast hN
  have hN2 : 16384 / (φ * α) + 2 ≤ (N : ℝ) :=
   (((le_max_left _ _).trans (le_max_right _ _)).trans hN₁).trans hNR
  have htR : (u : ℝ) + 8 ≤ t := by
   have : u + 8 ≤ t := by omega
   exact_mod_cast this
  have htT : (t : ℝ) ≤ Tmax := by exact_mod_cast ht2
  have hp1 : 0 < 16384 / (φ * α) := by positivity
  have hp2 : 0 < 32 / α := by positivity
  have ht0 : (0 : ℝ) < t := by linarith
  have h16 : 32 ≤ α * t := by
   have : 32 / α ≤ (t : ℝ) := by linarith
   rw [div_le_iff₀ hα] at this; linarith
  have hkle : (⌊α * t / 16⌋₊ : ℝ) ≤ α * t / 16 := Nat.floor_le (by positivity)
  have hklt := Nat.lt_floor_add_one (α * t / 16)
  have hk4 : 4 * (⌊α * t / 16⌋₊ : ℝ) ≤ t := by nlinarith
  have hk32 : α / 32 * t ≤ (⌊α * t / 16⌋₊ : ℝ) := by linarith
  have h𝔅R : (#𝔅 : ℝ) * (C * (C - 1)) = N * (N - 1) := by
   have hc1 : 1 ≤ C := by
    have : (1 : ℝ) ≤ C := by linarith
    exact_mod_cast this
   have hn1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := by linarith
    exact_mod_cast this
   have h1 : ((C - 1 : ℕ) : ℝ) = C - 1 := by rw [Nat.cast_sub hc1]; norm_num
   have h2 : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub hn1]; norm_num
   rw [← h1, ← h2]; exact_mod_cast h𝔅
  have hmR : (m : ℝ) * (t - 1) ≤ N := by
   have h1 : ((t - 1 : ℕ) : ℝ) = t - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
   rw [← h1]; exact_mod_cast hm
  have hu1 : 16384 / (φ * α) ≤ t - 1 := by linarith
  have hbr : 1 / ((t : ℝ) - 1) + 1 / N + 2 * ρ + 2 * t / C ≤ φ / 8 * α / 512 := by
   have hφα0 : 0 < φ * α := by positivity
   have a1 : 1 / ((t : ℝ) - 1) ≤ φ * α / 16384 := by
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hφα0] at hu1; linarith
   have a2 : 1 / (N : ℝ) ≤ φ * α / 16384 := by
    rw [div_le_iff₀ (by linarith)]
    have : 16384 / (φ * α) ≤ (N : ℝ) := by linarith
    rw [div_le_iff₀ hφα0] at this; linarith
   have a3 : 2 * (t : ℝ) / C ≤ φ * α / 16384 := by
    rw [div_le_iff₀ hC0]
    rw [div_le_iff₀ hφα0] at hC1; nlinarith
   have a4 : 2 * ρ = φ * α / 16384 := by rw [hρ]; ring
   linarith
  obtain ⟨h1, h2⟩ := frag_num (N := N) (C := C) (A := A) (t := t) (k := (⌊α * t / 16⌋₊ : ℝ)) (m := m)
   (B := #𝔅) (α := α) (β := φ / 8) (ρ := ρ) (by linarith) hC2' hA1 hA2 hρ0.le hρ8 (by linarith) h𝔅R
   (Nat.cast_nonneg _) hmR hk32 hk4 hα (by positivity) hbr
  refine ⟨?_, ?_, h1, h2⟩
  · have : (⌊α * t / 16⌋₊ : ℝ) < t := by linarith
    exact_mod_cast this
  · have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
 refine ⟨N₁ + 1, fun N hN 𝔅 hBC hst hcov h𝔅 p hp0 hp1 => ⟨?_, ?_⟩⟩
 ·
  have hw : ∀ S, 0 ≤ DPChernoff.wt 𝔅 p S := DPChernoff.wt_nonneg hp0.le hp1
  set Ev : ℕ → Finset (Finset (Finset (Fin N))) := fun t => 𝔅.powerset.filter fun 𝒮 =>
   ∃ c : Fin N → Fin t, (∀ i, #(DPFrag.cls c i) ≤ N / (t - 1)) ∧ 4 * (p * (φ / 8 * #𝔅)) ≤
    (#(𝒮.filter (DPFrag.frag A ⌊α * t / 16⌋₊ ((A : ℝ) / (4 * t)) c)) : ℝ)
  have hsub : 𝔅.powerset.filter (fun 𝒮 => ¬ FragOK α φ p A tmin Tmax 𝔅 𝒮) ⊆
    (Icc tmin Tmax).biUnion Ev := by
   intro 𝒮 h
   obtain ⟨h1, h2⟩ := mem_filter.mp h
   unfold FragOK at h2
   push_neg at h2
   obtain ⟨t, ht1, ht2, c, hc, X, hX, hXf, hlt⟩ := h2
   refine mem_biUnion.mpr ⟨t, mem_Icc.mpr ⟨ht1, ht2⟩, mem_filter.mpr ⟨h1, c, hc, hlt.le.trans ?_⟩⟩
   have : X ⊆ 𝒮.filter (DPFrag.frag A ⌊α * t / 16⌋₊ ((A : ℝ) / (4 * t)) c) := fun B hB =>
    mem_filter.mpr ⟨hX hB, hXf B hB⟩
   exact_mod_cast card_le_card this
  refine (sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => hw S).trans ?_
  refine (DPChernoff.sum_biUnion_le' (Icc tmin Tmax) Ev (DPChernoff.wt 𝔅 p) hw).trans ?_
  have hterm : ∀ t ∈ Icc tmin Tmax, ∑ 𝒮 ∈ Ev t, DPChernoff.wt 𝔅 p 𝒮 ≤
    (Tmax : ℝ) ^ N * Real.exp (-(2 * (p * (φ / 8 * #𝔅)))) := by
   intro t ht
   obtain ⟨ht1, ht2⟩ := mem_Icc.mp ht
   obtain ⟨n1, n2, n3, n4⟩ := hnumt N (by omega) 𝔅 h𝔅 t ht1 ht2 (N / (t - 1)) (Nat.div_mul_le_self _ _)
   have hfu := DPFrag.frag_union 𝔅 C A ⌊α * t / 16⌋₊ (N / (t - 1)) hAC hBC hst hcov n1 (by positivity)
    n2 n3 (by rw [Fintype.card_fin]; exact n4) hp0.le hp1
   rw [Fintype.card_fin] at hfu
   refine hfu.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
   exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast ht2) N
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : Tmax + 1 - tmin ≤ Tmax := by omega
  exact_mod_cast this
 ·
  intro hpN 𝒮 h𝒮 hfrag hbd Rd Bl hcol R hR 𝔅g h𝔅g hgc D hD
  have hNR : (N₁ : ℝ) + 1 ≤ N := by exact_mod_cast hN
  have hN1' : (N₁ : ℝ) ≤ N := by linarith
  have hN3 : 16384 * (C' : ℝ) ^ 2 * Tmax ^ 2 / (f * φ) + 2 ≤ (N : ℝ) :=
   (((le_max_right _ _).trans (le_max_right _ _)).trans hN₁).trans hN1'
  have hN2 : (2 : ℝ) ≤ N := by
   have : 0 ≤ 16384 * (C' : ℝ) ^ 2 * Tmax ^ 2 / (f * φ) := by positivity
   linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hnR : n₀ ≤ #R := by
   have h1 : n₀ / α ≤ (N : ℝ) := ((le_max_left _ _).trans hN₁).trans hN1'
   rw [div_le_iff₀ hα] at h1
   have : (n₀ : ℝ) ≤ #R := by linarith
   exact_mod_cast this
  have hRpos : (0 : ℝ) < #R := lt_of_lt_of_le (by positivity) hR
  have hRN : (#R : ℝ) ≤ N := by
   have : #R ≤ Fintype.card (Fin N) := card_le_univ _
   rw [Fintype.card_fin] at this; exact_mod_cast this
  have hηR : η * N ≤ η₁ * #R := by rw [hη, mul_assoc]; exact mul_le_mul_of_nonneg_left hR hη₁.le
  obtain ⟨G, hG⟩ : ∃ G : SimpleGraph (Fin N), G = Rd ⊓ DPWeighted.blkG 𝒮 := ⟨_, rfl⟩
  obtain ⟨F, m, hFR, hFd, hFm, hεm, hcovF, hirr, hmle⟩ := hsrl (Fin N) G R p hp0 hnR (by
   intro X _ Y _ hXY hX hY
   have h1 := hbd X Y hXY (hηR.trans hX) (hηR.trans hY)
   have h2 : #(G.interedges X Y) ≤ #((DPWeighted.blkG 𝒮).interedges X Y) := by
    refine card_le_card fun e he => ?_
    rw [SimpleGraph.interedges, Rel.mem_interedges_iff] at he ⊢
    refine ⟨he.1, he.2.1, ?_⟩
    have := he.2.2
    rw [hG] at this
    exact this.2
   have h3 : (#(G.interedges X Y) : ℝ) ≤ #((DPWeighted.blkG 𝒮).interedges X Y) := by
    exact_mod_cast h2
   exact h3.trans h1)
  have hmη : η * N ≤ m := by
   have h1 : ε * (m : ℝ) ≤ m := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith
   linarith
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hmη
  have hm0' : 0 < m := by exact_mod_cast hm0
  have ht₀R : (t₀ : ℝ) = 2 * tmin := by rw [ht₀, htmin]; push_cast; ring
  have htm0 : (8 : ℝ) ≤ tmin := by exact_mod_cast (by omega : 8 ≤ tmin)
  have hFbig : (tmin : ℝ) ≤ #F := by
   have ht0 : (0 : ℝ) < t₀ := by rw [ht₀R]; linarith
   have h1 : (1 - 1 / 2) * (#R : ℝ) ≤ #F * (#R / t₀) :=
    hcovF.trans (mul_le_mul_of_nonneg_left hmle (Nat.cast_nonneg _))
   rw [mul_div_assoc', le_div_iff₀ ht0, ht₀R] at h1
   have h3 : (tmin : ℝ) * #R ≤ #F * #R := by linarith
   exact le_of_mul_le_mul_right h3 hRpos
  have hFbig' : tmin ≤ #F := by exact_mod_cast hFbig
  obtain ⟨t, c, P, hPinj, hPcls, hcm, hFt, hmt⟩ := class_colouring F m hm0' hFd hFm
  rw [Fintype.card_fin] at hmt
  have htmin' : tmin ≤ t := by omega
  have ht1R : ((t - 1 : ℕ) : ℝ) = t - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hmtR : (m : ℝ) * (t - 1) ≤ N := by rw [← ht1R]; exact_mod_cast hmt
  have htT : t ≤ Tmax := by
   have h1 : η * N * ((t : ℝ) - 1) ≤ N := by
    have : (0 : ℝ) ≤ (t : ℝ) - 1 := by rw [← ht1R]; exact Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_right hmη this).trans hmtR
   have h2 : η * ((t : ℝ) - 1) ≤ 1 := by
    by_contra h
    push_neg at h
    have := mul_lt_mul_of_pos_right h hN0
    linarith
   have h3 : (t : ℝ) - 1 ≤ 1 / η := by rw [le_div_iff₀ hη0]; linarith
   have : (t : ℝ) ≤ Tmax := by linarith
   exact_mod_cast this
  have htTR : (t : ℝ) ≤ Tmax := by exact_mod_cast htT
  have htR8 : (8 : ℝ) ≤ t := by exact_mod_cast (by omega : 8 ≤ t)
  have hcm' : ∀ i, #(DPFrag.cls c i) ≤ N / (t - 1) := fun i =>
   (hcm i).trans ((Nat.le_div_iff_mul_le (by omega)).mpr hmt)
  obtain ⟨n1, n2, -, -⟩ := hnumt N (by omega) 𝔅 h𝔅 t htmin' htT m hmt
  set k := ⌊α * t / 16⌋₊ with hk
  have hkle : (k : ℝ) ≤ α * t / 16 := Nat.floor_le (by positivity)
  have hk4 : 4 * k ≤ #F := by
   have h1 : α * N / 2 ≤ #F * m := by
    have : (1 - 1 / 2 : ℝ) * #R ≤ #F * m := hcovF
    linarith
   have h2 : α * (m * ((t : ℝ) - 1)) ≤ α * N := mul_le_mul_of_nonneg_left hmtR hα.le
   have h3 : α * ((t : ℝ) - 1) / 2 * m ≤ #F * m := by
    have e : α * ((t : ℝ) - 1) / 2 * m = α * (m * ((t : ℝ) - 1)) / 2 := by ring
    rw [e]; linarith
   have h4 := le_of_mul_le_mul_right h3 hm0
   have h5 : 8 * α ≤ α * t := by
    have := mul_le_mul_of_nonneg_left htR8 hα.le
    linarith
   have : 4 * (k : ℝ) ≤ #F := by
    have e : α * ((t : ℝ) - 1) / 2 = α * t / 2 - α / 2 := by ring
    rw [e] at h4; linarith
   exact_mod_cast this
  set 𝔅' := 𝔅g.filter fun B => ¬ DPFrag.frag A k ((A : ℝ) / (4 * t)) c B with h𝔅'
  have hbad := hfrag t htmin' htT c hcm' (𝔅g.filter fun B => DPFrag.frag A k ((A : ℝ) / (4 * t)) c B)
   ((filter_subset _ _).trans h𝔅g) (fun B hB => (mem_filter.mp hB).2)
  have h𝔅'c : φ * p * #𝔅 / 2 ≤ #𝔅' := by
   have h1 := card_filter_add_card_filter_not (s := 𝔅g)
    (fun B => DPFrag.frag A k ((A : ℝ) / (4 * t)) c B)
   have h2 : (#(𝔅g.filter fun B => DPFrag.frag A k ((A : ℝ) / (4 * t)) c B) : ℝ) + #𝔅' = #𝔅g := by
    have h1' : #(𝔅g.filter fun B => DPFrag.frag A k ((A : ℝ) / (4 * t)) c B) + #𝔅' = #𝔅g := h1
    rw [← h1', Nat.cast_add]
   linarith
  have hc1 : 1 ≤ C := by
   have : (1 : ℝ) ≤ C := by linarith
   exact_mod_cast this
  have hn1 : 1 ≤ N := by
   have : (1 : ℝ) ≤ N := by linarith
   exact_mod_cast this
  have h𝔅R : (#𝔅 : ℝ) * (C * (C - 1)) = N * (N - 1) := by
   have h1 : ((C - 1 : ℕ) : ℝ) = C - 1 := by rw [Nat.cast_sub hc1]; norm_num
   have h2 : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub hn1]; norm_num
   rw [← h1, ← h2]; exact_mod_cast h𝔅
  have h𝔅low : (N : ℝ) ^ 2 / (2 * C ^ 2) ≤ #𝔅 := by
   rw [div_le_iff₀ (by positivity)]
   have h1 : (N : ℝ) ^ 2 ≤ 2 * (N * (N - 1)) := by
    have := mul_nonneg hN0.le (sub_nonneg.mpr hN2)
    linarith
   rw [← h𝔅R] at h1
   have h2 : (#𝔅 : ℝ) * (C * (C - 1)) ≤ #𝔅 * C ^ 2 :=
    mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hC0.le)
     (Nat.cast_nonneg _)
   linarith
  set s := ⌊(A : ℝ) / (4 * t)⌋₊ with hs
  have hsle : (s : ℝ) ≤ (A : ℝ) / (4 * t) := Nat.floor_le (by positivity)
  have hslt := Nat.lt_floor_add_one ((A : ℝ) / (4 * t))
  have ht0 : (0 : ℝ) < t := by linarith
  have hAt : (4 * C' + 1 : ℝ) ≤ (A : ℝ) / (4 * t) := by
   rw [le_div_iff₀ (by positivity)]
   have h1 := hAhalf
   have h2 : (t : ℝ) * (4 * C' + 1) ≤ Tmax * (4 * C' + 1) :=
    mul_le_mul_of_nonneg_right htTR (by positivity)
   linarith
  have hs4 : 4 * C' ≤ s := Nat.le_floor (by push_cast; linarith)
  have hslow : (C : ℝ) / (16 * t) ≤ s := by
   have h1 : (A : ℝ) / (4 * t) / 2 ≤ s := by
    have : (1 : ℝ) ≤ (A : ℝ) / (4 * t) / 2 := by linarith
    linarith
   refine le_trans ?_ h1
   rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
   have := mul_le_mul_of_nonneg_left hAhalf (by positivity : (0 : ℝ) ≤ 16 * t)
   linarith
  have hX0 : (1 : ℝ) ≤ p * N := hpN
  set X : ℝ := f * #𝔅' * ((s ^ 2 : ℕ) : ℝ) / ((2 * C' * (2 * C' - 1) : ℕ) : ℝ) with hX
  have hden : (0 : ℝ) < ((2 * C' * (2 * C' - 1) : ℕ) : ℝ) := by
   have : 0 < 2 * C' * (2 * C' - 1) := Nat.mul_pos (by omega) (by omega)
   exact_mod_cast this
  have hdenle : ((2 * C' * (2 * C' - 1) : ℕ) : ℝ) ≤ 4 * (C' : ℝ) ^ 2 := by
   have : 2 * C' * (2 * C' - 1) ≤ 4 * C' ^ 2 := by
    calc 2 * C' * (2 * C' - 1) ≤ 2 * C' * (2 * C') := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = 4 * C' ^ 2 := by ring
   exact_mod_cast this
  have hXlow : f * φ * p * N ^ 2 / (4096 * (C' : ℝ) ^ 2 * t ^ 2) ≤ X := by
   have a1 : φ * p * (N ^ 2 / (2 * C ^ 2)) / 2 ≤ (#𝔅' : ℝ) := by
    refine le_trans ?_ h𝔅'c
    have := mul_le_mul_of_nonneg_left h𝔅low (by positivity : 0 ≤ φ * p)
    linarith
   have a2 : ((C : ℝ) / (16 * t)) ^ 2 ≤ ((s ^ 2 : ℕ) : ℝ) := by
    push_cast; exact pow_le_pow_left₀ (by positivity) hslow 2
   have a3 : f * (φ * p * (N ^ 2 / (2 * C ^ 2)) / 2) * ((C : ℝ) / (16 * t)) ^ 2 ≤
     f * #𝔅' * ((s ^ 2 : ℕ) : ℝ) :=
    mul_le_mul (mul_le_mul_of_nonneg_left a1 hf0.le) a2 (by positivity) (by positivity)
   rw [hX, le_div_iff₀ hden]
   refine le_trans ?_ a3
   have e : f * (φ * p * (N ^ 2 / (2 * C ^ 2)) / 2) * ((C : ℝ) / (16 * t)) ^ 2 =
     f * φ * p * N ^ 2 / (4096 * (C' : ℝ) ^ 2 * t ^ 2) * (4 * (C' : ℝ) ^ 2) := by
    field_simp; ring
   rw [e]
   exact mul_le_mul_of_nonneg_left hdenle (by positivity)
  have hX2 : 2 ≤ X := by
   refine le_trans ?_ hXlow
   rw [le_div_iff₀ (by positivity)]
   have h1 : 16384 * (C' : ℝ) ^ 2 * Tmax ^ 2 / (f * φ) ≤ N := by linarith
   rw [div_le_iff₀ (by positivity)] at h1
   have h2 : (t : ℝ) ^ 2 ≤ Tmax ^ 2 := pow_le_pow_left₀ ht0.le htTR 2
   have h3 : (N : ℝ) ≤ p * N ^ 2 := by
    have := mul_le_mul_of_nonneg_right hpN hN0.le
    linarith
   have h4 : (C' : ℝ) ^ 2 * t ^ 2 ≤ (C' : ℝ) ^ 2 * Tmax ^ 2 :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
   have h5 : N * (f * φ) ≤ p * N ^ 2 * (f * φ) := mul_le_mul_of_nonneg_right h3 (by positivity)
   have h6 : 0 ≤ (C' : ℝ) ^ 2 * Tmax ^ 2 := by positivity
   linarith
  set T : ℕ := ⌊X⌋₊ with hT
  have hTX : (T : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hTX2 : X / 2 ≤ T := by have := Nat.lt_floor_add_one X; linarith
  have h𝔅'0 : 0 < #𝔅' := by
   have : (0 : ℝ) < #𝔅' := lt_of_lt_of_le (by
    have : (0 : ℝ) < (N : ℝ) ^ 2 / (2 * C ^ 2) := by positivity
    have : (0 : ℝ) < #𝔅 := lt_of_lt_of_le this h𝔅low
    positivity) h𝔅'c
   exact_mod_cast this
  set Irr : Finset (Fin #F × Fin #F) := univ.filter fun q => q.1 ≠ q.2 ∧
   ¬ DPEnergy.Reg G ε p (F.equivFin.symm q.1).1 (F.equivFin.symm q.2).1 with hIrr
  have hIrrc : (#Irr : ℝ) ≤ ε * #F ^ 2 := by
   have h1 : #Irr ≤ #(DPEnergy.irr G ε p F) := by
    refine card_le_card_of_injOn (fun q => ((F.equivFin.symm q.1).1, (F.equivFin.symm q.2).1)) ?_ ?_
    · intro q hq
      obtain ⟨-, h2, h3⟩ := mem_filter.mp (mem_coe.mp hq)
      unfold DPEnergy.irr
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_offDiag.mpr ⟨(F.equivFin.symm q.1).2,
       (F.equivFin.symm q.2).2, fun h => h2 (F.equivFin.symm.injective (Subtype.ext h))⟩, h3⟩)
    · intro q _ q' _ h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      exact Prod.ext (F.equivFin.symm.injective (Subtype.ext h1))
       (F.equivFin.symm.injective (Subtype.ext h2))
   have : (#Irr : ℝ) ≤ #(DPEnergy.irr G ε p F) := by exact_mod_cast h1
   linarith
  have hblk : ∀ B ∈ 𝒮, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y ∨ Bl.Adj x y := by
   intro B hB x hx y hy hxy
   have hA : (DPWeighted.blkG 𝒮).Adj x y :=
    (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hxy, Or.inl ⟨B, hB, hx, hy⟩⟩
   rw [hG]
   exact (hcol x y hA).imp (fun h => ⟨h, hA⟩) id
  have hsub : ∀ B ∈ 𝔅', B ∈ 𝔅g := fun B hB => (mem_filter.mp hB).1
  obtain ⟨Y, hYc, hY⟩ := DPFrag.lemma59_fin G Bl A k ((A : ℝ) / (4 * t)) c P hPinj R
   (fun j => by rw [hPcls]; exact hFR _ (F.equivFin.symm j).2) r0 (2 * C') s (C' - 1) (s ^ 2) T
   (by omega) (by omega) hsle Irr 𝔅' D (fun B hB => (hD B (hsub B hB)).1)
   (fun B hB => (hD B (hsub B hB)).2.1) (fun B hB => (mem_filter.mp hB).2) f hf0.le
   (claim1_num #F k r0 #Irr ε hk4 (by omega) hr02 hIrrc hε.le hεr) h𝔅'0
   (fun B hB B' hB' hne x y hxy h1 h2 h3 h4 => hne (hst B (h𝒮 (h𝔅g (hsub B hB))) B'
    (h𝒮 (h𝔅g (hsub B' hB'))) x y hxy h1 h2 h3 h4))
   (fun B hB => hblk B (h𝔅g (hsub B hB)))
   (fun B hB X hX => by
    have e : C' - 1 + 1 = C' := by omega
    rw [e]; exact (hD B (hsub B hB)).2.2 X hX)
   (Lb_num C' s hC' hs4)
   (by
    have h1 : X * ((2 * C' * (2 * C' - 1) : ℕ) : ℝ) = f * #𝔅' * ((s ^ 2 : ℕ) : ℝ) := by
     rw [hX, div_mul_cancel₀ _ hden.ne']
    rw [Nat.cast_mul, ← h1, mul_comm]
    exact mul_le_mul_of_nonneg_right hTX hden.le)
   le_rfl
  set e := Y.equivFin.symm with he
  refine ⟨fun a => (F.equivFin.symm (e (Fin.cast hYc.symm a)).1).1, m, fun a =>
   ⟨hFm _ (F.equivFin.symm _).2, hFR _ (F.equivFin.symm _).2⟩, hmη, fun a a' haa => ?_⟩
  have hne : (e (Fin.cast hYc.symm a)).1 ≠ (e (Fin.cast hYc.symm a')).1 := fun h =>
   haa (Fin.cast_injective _ (e.injective (Subtype.ext h)))
  obtain ⟨hnI, hTe⟩ := hY _ (e (Fin.cast hYc.symm a)).2 _ (e (Fin.cast hYc.symm a')).2 hne
  have hneF : (F.equivFin.symm (e (Fin.cast hYc.symm a)).1).1 ≠
    (F.equivFin.symm (e (Fin.cast hYc.symm a')).1).1 := fun h =>
   hne (F.equivFin.symm.injective (Subtype.ext h))
  have hreg : DPEnergy.Reg G ε p (F.equivFin.symm (e (Fin.cast hYc.symm a)).1).1
    (F.equivFin.symm (e (Fin.cast hYc.symm a')).1).1 := by
   by_contra h
   exact hnI (mem_filter.mpr ⟨mem_univ _, hne, h⟩)
  rw [hPcls, hPcls, DPKLR.eC_eq_interedges] at hTe
  refine ⟨hFd (F.equivFin.symm _).2 (F.equivFin.symm _).2 hneF, ?_, ?_⟩
  · subst hG; convert hreg
  · have hden2 : f * φ / (32768 * (C' : ℝ) ^ 2) * p ≤ (G.edgeDensity
      (F.equivFin.symm (e (Fin.cast hYc.symm a)).1).1
      (F.equivFin.symm (e (Fin.cast hYc.symm a')).1).1 : ℝ) := by
     rw [SimpleGraph.edgeDensity_def]
     push_cast
     rw [hFm _ (F.equivFin.symm _).2, hFm _ (F.equivFin.symm _).2, le_div_iff₀ (by positivity)]
     have hTe' : (T : ℝ) ≤ #(G.interedges (F.equivFin.symm (e (Fin.cast hYc.symm a)).1).1
      (F.equivFin.symm (e (Fin.cast hYc.symm a')).1).1) := by exact_mod_cast hTe
     refine le_trans ?_ hTe'
     refine le_trans ?_ hTX2
     have h1 : (m : ℝ) * t ≤ 2 * N := by
      have := mul_le_mul_of_nonneg_left (by linarith : (t : ℝ) ≤ 2 * (t - 1)) hm0.le
      linarith
     have h2 : ((m : ℝ) * t) ^ 2 ≤ (2 * N) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
     have h3 : f * φ / (32768 * (C' : ℝ) ^ 2) * p * (m * m) ≤
       f * φ * p * N ^ 2 / (4096 * (C' : ℝ) ^ 2 * t ^ 2) / 2 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      have e1 : f * φ / (32768 * (C' : ℝ) ^ 2) * p * (m * m) * (4096 * (C' : ℝ) ^ 2 * t ^ 2 * 2) =
        f * φ * p * (((m : ℝ) * t) ^ 2 / 4) := by field_simp; ring
      rw [e1]
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ f * φ * p)
      linarith
     linarith
    subst hG
    refine hden2.trans (le_of_eq ?_)
    congr!
end DPCaseII
namespace DPCaseII
open Finset
open Classical in
set_option maxHeartbeats 4000000 in
theorem glue_one {N n : ℕ} (ℓ C C' : ℕ) (hℓ : 1 ≤ ℓ) {α ρ cN : ℝ} (hα : 0 < α) (hρ0 : 0 < ρ)
  (b : Fin n → Finset (Fin N)) (hbd : ∀ a c, a ≠ c → Disjoint (b a) (b c)) (hbC : ∀ a, #(b a) = C)
  (hcov : (1 - α / 4) * N ≤ #(univ.biUnion b)) (hC0 : 0 < C)
  (hs : (1 + 400 * ℓ + 400 * ℓ * (400 * ℓ)) * (400 * ℓ) ≤ C') (hρC : C' ≤ ρ * C)
  (Bl : SimpleGraph (Fin N)) (U : Finset (Fin N)) (hU : α * N ≤ #U)
  (hfail : ¬ DPCaseI.TreeProp ℓ cN Bl U)
  (E : ℝ) (hE : E = 1 + 21 * ((400 * ℓ : ℝ) * (400 * ℓ) + 400 * ℓ + 1 + 3))
  (hc : cN ≤ α * ρ * N / (64 * E * C')) (hN : 64 * E * C' ≤ α * ρ * N) :
  (∃ Wb : Finset (Fin n), α * N / (4 * C) ≤ #Wb ∧ ∀ a ∈ Wb, ∃ D ⊆ b a, #D = C - ⌊ρ * C⌋₊ ∧
   ∀ X ⊆ D ∩ U, ¬ Bl.IsNClique C' X) ∨
  (∃ W : Fin 21 → Finset (Finset (Fin N)),
   (∀ a, ∀ I ∈ W a, (∃ j, I ⊆ b j) ∧ #I = C' ∧ I ⊆ U) ∧
   (∀ a, ∀ I ∈ W a, ∀ I' ∈ W a, I ≠ I' → Disjoint I I') ∧
   (∀ a c, a ≠ c → ∀ I ∈ W a, ∀ I' ∈ W c, ∀ A ⊆ I, ∀ B ⊆ I',
    #A = (1 + 400 * ℓ + 400 * ℓ * (400 * ℓ)) * (400 * ℓ) →
    #B = (1 + 400 * ℓ + 400 * ℓ * (400 * ℓ)) * (400 * ℓ) → ¬ ∀ x ∈ A, ∀ y ∈ B, Bl.Adj x y) ∧
   ∀ a, α * ρ / (64 * E) * N ≤ #((W a).biUnion id)) := by
 set d : ℕ := 400 * ℓ with hd
 set s : ℕ := (1 + d + d * d) * d with hsdef
 have hd2 : 2 ≤ d := by omega
 have hC'1 : 1 ≤ C' := by
  have : 1 ≤ s := Nat.mul_pos (by positivity) (by omega)
  omega
 have hC'R : (1 : ℝ) ≤ C' := by exact_mod_cast hC'1
 have hCR : (0 : ℝ) < C := by exact_mod_cast hC0
 have hE0 : 0 < E := by rw [hE]; positivity
 have hαρN : 0 < α * ρ * N := lt_of_lt_of_le (by positivity) hN
 unfold DPCaseI.TreeProp at hfail
 push_neg at hfail
 obtain ⟨m₂, T, hm₂, hm₂c, hT, hdT, hno⟩ := hfail
 set n₀ : ℕ := ⌊cN⌋₊ with hn₀
 have hm₂n : m₂ ≤ n₀ := Nat.le_floor hm₂c
 have hcN0 : 0 ≤ cN := le_trans (Nat.cast_nonneg _) hm₂c
 have hn₀c : (n₀ : ℝ) ≤ cN := Nat.floor_le hcN0
 set MM : Finset (Finset (Fin N)) := univ.image b with hMM
 have hbinj : Function.Injective b := by
  intro a c h
  by_contra hne
  have := hbd a c hne
  rw [h, Finset.disjoint_self_iff_empty] at this
  have h2 := hbC c
  rw [this, card_empty] at h2; omega
 have hgood := DPMatchSet.many_good_blocks (univ : Finset (Fin N)) MM C hC0 (by
   intro h hh
   obtain ⟨a, _, rfl⟩ := mem_image.mp hh
   exact ⟨subset_univ _, hbC a⟩) (by
   intro h hh h' hh' hne
   obtain ⟨a, _, rfl⟩ := mem_image.mp hh
   obtain ⟨c, _, rfl⟩ := mem_image.mp hh'
   exact hbd a c (fun e => hne (by rw [e]))) (γ := α / 4) (by positivity) (by
   rw [card_univ, Fintype.card_fin]
   have : MM.biUnion id = univ.biUnion b := by rw [hMM, image_biUnion]; rfl
   rw [this]; exact hcov) U (subset_univ _) (by
   rw [card_univ, Fintype.card_fin]; linarith)
 set Wh := MM.filter fun h => α / 4 * C / 2 ≤ (#(h ∩ U) : ℝ) with hWh
 have hWhc : α * N / (2 * C) ≤ #Wh := by
  refine le_trans ?_ hgood
  exact div_le_div_of_nonneg_right hU (by positivity)
 set L : ℕ := ⌊ρ * C / C'⌋₊ with hL
 have hx1 : 1 ≤ ρ * C / C' := by rw [le_div_iff₀ (by linarith)]; linarith
 have hLle : (L : ℝ) ≤ ρ * C / C' := Nat.floor_le (by linarith)
 have hLhalf : ρ * C / C' / 2 ≤ L := by
  have h1 := Nat.lt_floor_add_one (ρ * C / C')
  have h2 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.le_floor (by simpa using hx1)
  linarith
 have hLC : L * C' ≤ ⌊ρ * C⌋₊ := by
  refine Nat.le_floor ?_
  push_cast
  rw [le_div_iff₀ (by linarith)] at hLle; exact hLle
 set M : ℕ := ⌈α * ρ / (64 * E) * N / C'⌉₊ with hM
 have hMge : α * ρ / (64 * E) * N / C' ≤ M := Nat.le_ceil _
 have hMlt : (M : ℝ) < α * ρ / (64 * E) * N / C' + 1 := Nat.ceil_lt_add_one (by positivity)
 set Q : ℝ := α * ρ * N / (64 * E * C') with hQ
 have hQ1 : 1 ≤ Q := by rw [hQ, le_div_iff₀ (by positivity)]; linarith
 have hQe : α * ρ / (64 * E) * N / C' = Q := by rw [hQ]; field_simp
 rw [hQe] at hMlt hMge
 have hnum : 2 * (M + 21 * ((d * d + d + 1 + 3) * (M + 2 * n₀))) < #Wh * L := by
  have h1 : α * N / (2 * C) * (ρ * C / C' / 2) ≤ #Wh * (L : ℝ) :=
   mul_le_mul hWhc hLhalf (by positivity) (Nat.cast_nonneg _)
  have e1 : α * N / (2 * C) * (ρ * C / C' / 2) = 16 * E * Q := by rw [hQ]; field_simp; ring
  rw [e1] at h1
  have hdR : (d : ℝ) = 400 * ℓ := by rw [hd]; push_cast; ring
  have hD0 : 0 ≤ (d : ℝ) * d + d + 1 + 3 := by positivity
  have e2 : E = 1 + 21 * ((d : ℝ) * d + d + 1 + 3) := by rw [hE, hdR]
  have h2 : (M : ℝ) + 2 * n₀ ≤ 4 * Q := by linarith
  have h3 : (2 : ℝ) * (M + 21 * ((d * d + d + 1 + 3) * (M + 2 * n₀))) ≤ 8 * E * Q := by
   have h4 := mul_le_mul_of_nonneg_left h2 hD0
   have h5 : (M : ℝ) ≤ 4 * Q := by
    have : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
    linarith
   rw [e2]
   nlinarith
  have h4 : (2 : ℝ) * (M + 21 * ((d * d + d + 1 + 3) * (M + 2 * n₀))) < #Wh * L := by
   have : 0 < E * Q := by positivity
   linarith
  exact_mod_cast h4
 have hnoT : ¬ ∃ f : Fin m₂ × Fin d → Fin N, Function.Injective f ∧
   ∀ x y : Fin m₂ × Fin d, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T.Adj x.1 y.1) →
    (DP64.onS U Bl).Adj (f x) (f y) := by
  rintro ⟨f, hf, h⟩
  obtain ⟨ψ, hψ⟩ := DP64.into_S hd2 U Bl T f hf h
  obtain ⟨x, y, hxy, hbad⟩ := hno ψ
  exact hbad (hψ x y hxy)
 have hWhd : ∀ h ∈ Wh, ∀ h' ∈ Wh, h ≠ h' → Disjoint h h' := by
  intro h hh h' hh' hne
  obtain ⟨a, _, rfl⟩ := mem_image.mp (mem_filter.mp hh).1
  obtain ⟨c, _, rfl⟩ := mem_image.mp (mem_filter.mp hh').1
  exact hbd a c (fun e => hne (by rw [e]))
 rcases DP67.prop67 d d 21 s n₀ M C' L le_rfl hs hC'1 (hm₂.trans hm₂n) (DP64.onS U Bl) U Wh hWhd T hT
  (by convert hdT) (by rw [Fintype.card_fin]; exact hm₂n) hnoT hnum with
  ⟨Wb, hWb, hWbc, hWbp⟩ | ⟨W, hWM, hWp, hWd, -, hWl⟩
 · left
   refine ⟨univ.filter fun a => b a ∈ Wb, ?_, ?_⟩
   · have h1 : #Wb ≤ #(univ.filter fun a => b a ∈ Wb) := by
      refine (card_le_card fun h hh => ?_).trans (card_image_le (f := b))
      obtain ⟨a, _, rfl⟩ := mem_image.mp (mem_filter.mp (hWb hh)).1
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hh⟩)
     have h2 : (#Wh : ℝ) ≤ 2 * #(univ.filter fun a => b a ∈ Wb) := by exact_mod_cast hWbc.trans (by omega)
     have e : α * N / (2 * C) = 2 * (α * N / (4 * C)) := by field_simp; ring
     linarith
   · intro a ha
     obtain ⟨B', hB', hB'c, hB'K⟩ := hWbp (b a) (mem_filter.mp ha).2
     have hsz : C - ⌊ρ * C⌋₊ ≤ #(b a \ B') := by
      have := le_card_sdiff B' (b a)
      rw [hbC] at this
      omega
     obtain ⟨D, hD, hDc⟩ := exists_subset_card_eq hsz
     refine ⟨D, hD.trans sdiff_subset, hDc, fun X hX hcl => ?_⟩
     refine hB'K X (fun x hx => ?_) hcl.card_eq ?_
     · obtain ⟨h1, h2⟩ := mem_inter.mp (hX hx)
       obtain ⟨h3, h4⟩ := mem_sdiff.mp (hD h1)
       exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨h3, h2⟩, h4⟩
     · intro x hx y hy hxy
       exact DP64.onS_adj.mpr ⟨(mem_inter.mp (hX hx)).2, (mem_inter.mp (hX hy)).2,
        hcl.isClique hx hy hxy⟩
 · right
   refine ⟨W, ?_, ?_, ?_, ?_⟩
   · intro a I hI
     obtain ⟨h1, _, B, hB, hIB⟩ := hWp a I hI
     obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_filter.mp hB).1
     exact ⟨⟨j, hIB.trans inter_subset_left⟩, h1, hIB.trans inter_subset_right⟩
   · intro a I hI I' hI' h
     exact hWd a a I hI I' hI' h
   · intro a c hac I hI I' hI' A hA B hB hAc hBc hall
     refine hWl a c hac I hI I' hI' ⟨A, hA, B, hB, hAc.ge, hBc.ge, fun x hx y hy => ?_⟩
     obtain ⟨_, _, B1, _, hIB⟩ := hWp a I hI
     obtain ⟨_, _, B2, _, hIB'⟩ := hWp c I' hI'
     exact DP64.onS_adj.mpr ⟨(mem_inter.mp (hIB (hA hx))).2, (mem_inter.mp (hIB' (hB hy))).2,
      hall x hx y hy⟩
   · intro a
     have h1 := card_biUnion (s := W a) (t := id) fun I hI I' hI' h => hWd a a I hI I' hI' h
     have h2 : ∑ I ∈ W a, #(id I) = #(W a) * C' := by
      rw [sum_congr rfl fun I hI => (show #(id I) = C' from (hWp a I hI).1), sum_const, smul_eq_mul]
     rw [h1, h2]
     push_cast
     have h3 : (M : ℝ) ≤ #(W a) := by exact_mod_cast hWM a
     have h4 : Q * C' ≤ #(W a) * C' := mul_le_mul_of_nonneg_right (hMge.trans h3) (by linarith)
     have e : α * ρ / (64 * E) * N = Q * C' := by rw [hQ]; field_simp
     rw [e]; exact h4
open Classical in
theorem glue_all {N z : ℕ} (nn : Fin z → ℕ) (ℓ C C' : ℕ) (hℓ : 1 ≤ ℓ) {α ρ cN : ℝ} (hα : 0 < α)
  (hρ0 : 0 < ρ) (b : ∀ i, Fin (nn i) → Finset (Fin N))
  (hbd : ∀ i, ∀ a c, a ≠ c → Disjoint (b i a) (b i c)) (hbC : ∀ i a, #(b i a) = C)
  (hbinj : ∀ i j a c, b i a = b j c → i = j)
  (hcov : ∀ i, (1 - α / 4) * N ≤ #(univ.biUnion (b i))) (hC0 : 0 < C)
  (hs : (1 + 400 * ℓ + 400 * ℓ * (400 * ℓ)) * (400 * ℓ) ≤ C') (hρC : C' ≤ ρ * C)
  (Bl : SimpleGraph (Fin N)) (U : Finset (Fin N)) (hU : α * N ≤ #U)
  (hfail : ¬ DPCaseI.TreeProp ℓ cN Bl U)
  (E : ℝ) (hE : E = 1 + 21 * ((400 * ℓ : ℝ) * (400 * ℓ) + 400 * ℓ + 1 + 3))
  (hc : cN ≤ α * ρ * N / (64 * E * C')) (hN : 64 * E * C' ≤ α * ρ * N) :
  (∃ (𝔅g : Finset (Finset (Fin N))) (D : Finset (Fin N) → Finset (Fin N)),
   (∀ B ∈ 𝔅g, ∃ i a, B = b i a) ∧ z * (α * N) / (8 * C) ≤ #𝔅g ∧
   ∀ B ∈ 𝔅g, D B ⊆ B ∧ #(D B) = C - ⌊ρ * C⌋₊ ∧ ∀ X ⊆ D B ∩ U, ¬ Bl.IsNClique C' X) ∨
  (∃ (Z : Finset (Fin z)) (W : Fin z → Fin 21 → Finset (Finset (Fin N))), (z : ℝ) / 2 ≤ #Z ∧
   (∀ i ∈ Z, ∀ a, ∀ I ∈ W i a, (∃ j, I ⊆ b i j) ∧ #I = C' ∧ I ⊆ U) ∧
   (∀ i ∈ Z, ∀ a, ∀ I ∈ W i a, ∀ I' ∈ W i a, I ≠ I' → Disjoint I I') ∧
   (∀ i ∈ Z, ∀ a c, a ≠ c → ∀ I ∈ W i a, ∀ I' ∈ W i c, ∀ A ⊆ I, ∀ B ⊆ I',
    #A = (1 + 400 * ℓ + 400 * ℓ * (400 * ℓ)) * (400 * ℓ) →
    #B = (1 + 400 * ℓ + 400 * ℓ * (400 * ℓ)) * (400 * ℓ) → ¬ ∀ x ∈ A, ∀ y ∈ B, Bl.Adj x y) ∧
   ∀ i ∈ Z, ∀ a, α * ρ / (64 * E) * N ≤ #((W i a).biUnion id)) := by
 have hone := fun i => glue_one ℓ C C' hℓ hα hρ0 (b i) (hbd i) (hbC i) (hcov i) hC0 hs hρC Bl U hU hfail
  E hE hc hN
 set P : Fin z → Prop := fun i => ∃ Wb : Finset (Fin (nn i)), α * N / (4 * C) ≤ #Wb ∧ ∀ a ∈ Wb,
  ∃ D ⊆ b i a, #D = C - ⌊ρ * C⌋₊ ∧ ∀ X ⊆ D ∩ U, ¬ Bl.IsNClique C' X with hP
 have hcnt := card_filter_add_card_filter_not (s := (univ : Finset (Fin z))) P
 rw [card_univ, Fintype.card_fin] at hcnt
 have hcntR : (#(univ.filter P) : ℝ) + #(univ.filter fun i => ¬ P i) = z := by exact_mod_cast hcnt
 by_cases hcase : (z : ℝ) / 2 ≤ #(univ.filter P)
 · left
   have hch : ∀ i : Fin z, ∃ Wb : Finset (Fin (nn i)), P i → (α * N / (4 * C) ≤ #Wb ∧ ∀ a ∈ Wb,
     ∃ D ⊆ b i a, #D = C - ⌊ρ * C⌋₊ ∧ ∀ X ⊆ D ∩ U, ¬ Bl.IsNClique C' X) := by
    intro i
    by_cases h : P i
    · obtain ⟨Wb, hWb⟩ := h
      exact ⟨Wb, fun _ => hWb⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
   choose Wb hWb using hch
   set 𝔅g := (univ.filter P).biUnion fun i => (Wb i).image (b i) with h𝔅g
   have hDex : ∀ B : Finset (Fin N), ∃ D : Finset (Fin N), B ∈ 𝔅g →
     (D ⊆ B ∧ #D = C - ⌊ρ * C⌋₊ ∧ ∀ X ⊆ D ∩ U, ¬ Bl.IsNClique C' X) := by
    intro B
    by_cases h : B ∈ 𝔅g
    · obtain ⟨i, hi, hB⟩ := mem_biUnion.mp h
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hB
      obtain ⟨D, h1, h2, h3⟩ := (hWb i (mem_filter.mp hi).2).2 a ha
      exact ⟨D, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
   choose D hD using hDex
   refine ⟨𝔅g, D, ?_, ?_, hD⟩
   · intro B hB
     obtain ⟨i, _, hB⟩ := mem_biUnion.mp hB
     obtain ⟨a, _, rfl⟩ := mem_image.mp hB
     exact ⟨i, a, rfl⟩
   · have hpd : ((univ.filter P : Finset (Fin z)) : Set (Fin z)).PairwiseDisjoint
       fun i => (Wb i).image (b i) := by
      intro i _ j _ hij
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro B h1 h2
      obtain ⟨a, _, rfl⟩ := mem_image.mp h1
      obtain ⟨c, _, h⟩ := mem_image.mp h2
      exact hij (hbinj j i c a h).symm
     have hinj : ∀ i, Function.Injective (b i) := by
      intro i a c h
      by_contra hne
      have h1 := hbd i a c hne
      rw [h, Finset.disjoint_self_iff_empty] at h1
      have h2 := hbC i c
      rw [h1, card_empty] at h2; omega
     rw [h𝔅g, card_biUnion hpd]
     push_cast
     have h1 : ∑ _i ∈ univ.filter P, α * N / (4 * C) ≤
       ∑ i ∈ univ.filter P, (#((Wb i).image (b i)) : ℝ) := by
      refine sum_le_sum fun i hi => ?_
      rw [card_image_of_injective _ (hinj i)]
      exact (hWb i (mem_filter.mp hi).2).1
     rw [sum_const, nsmul_eq_mul] at h1
     have h2 : (z : ℝ) / 2 * (α * N / (4 * C)) ≤ #(univ.filter P) * (α * N / (4 * C)) :=
      mul_le_mul_of_nonneg_right hcase (by positivity)
     have e : (z : ℝ) * (α * N) / (8 * C) = z / 2 * (α * N / (4 * C)) := by ring
     rw [e]; exact h2.trans h1
 · right
   push_neg at hcase
   have hex : ∀ i : Fin z, ∃ W : Fin 21 → Finset (Finset (Fin N)), ¬ P i →
     ((∀ a, ∀ I ∈ W a, (∃ j, I ⊆ b i j) ∧ #I = C' ∧ I ⊆ U) ∧
     (∀ a, ∀ I ∈ W a, ∀ I' ∈ W a, I ≠ I' → Disjoint I I') ∧
     (∀ a c, a ≠ c → ∀ I ∈ W a, ∀ I' ∈ W c, ∀ A ⊆ I, ∀ B ⊆ I',
      #A = (1 + 400 * ℓ + 400 * ℓ * (400 * ℓ)) * (400 * ℓ) →
      #B = (1 + 400 * ℓ + 400 * ℓ * (400 * ℓ)) * (400 * ℓ) → ¬ ∀ x ∈ A, ∀ y ∈ B, Bl.Adj x y) ∧
     ∀ a, α * ρ / (64 * E) * N ≤ #((W a).biUnion id)) := by
    intro i
    by_cases h : P i
    · exact ⟨fun _ => ∅, fun h' => absurd h h'⟩
    · rcases hone i with h' | ⟨W, hW⟩
      · exact absurd h' h
      · exact ⟨W, fun _ => hW⟩
   choose W hW using hex
   refine ⟨univ.filter fun i => ¬ P i, W, by linarith, ?_, ?_, ?_, ?_⟩
   · exact fun i hi => (hW i (mem_filter.mp hi).2).1
   · exact fun i hi => (hW i (mem_filter.mp hi).2).2.1
   · exact fun i hi => (hW i (mem_filter.mp hi).2).2.2.1
   · exact fun i hi => (hW i (mem_filter.mp hi).2).2.2.2
end DPCaseII
namespace DPCouple
open Finset DPChernoff
variable {β : Type*} [DecidableEq β] {ι : Type*} [DecidableEq ι]
lemma Full_disj (I : Finset ι) (E : ι → Finset β) {𝒮 𝒮' : Finset ι} (h1 : 𝒮 ⊆ I) (h2 : 𝒮' ⊆ I)
  (hne : 𝒮 ≠ 𝒮') : Disjoint (Full I E 𝒮) (Full I E 𝒮') := by
 rw [Finset.disjoint_left]
 intro T hT hT'
 apply hne
 unfold Full at hT hT'
 have k1 := (mem_filter.mp hT).2
 have k2 := (mem_filter.mp hT').2
 ext i
 by_cases hi : i ∈ I
 · exact (k1 i hi).symm.trans (k2 i hi)
 · exact ⟨fun h => absurd (h1 h) hi, fun h => absurd (h2 h) hi⟩
theorem cond_markov (I : Finset ι) (E : ι → Finset β) {pt pb : ℝ} (hp0 : 0 ≤ pt) (hp1 : pt ≤ 1)
  (Bad : Finset (Finset β)) {q' : ℝ} (hq' : 0 < q') :
  ∑ 𝒮 ∈ I.powerset.filter (fun 𝒮 => q' * wt I pb 𝒮 <
    ∑ T ∈ (Full I E 𝒮).filter (· ∈ Bad), wt (I.biUnion E) pt T), wt I pb 𝒮 ≤
   (∑ T ∈ Bad, wt (I.biUnion E) pt T) / q' := by
 classical
 set A := I.powerset.filter (fun 𝒮 => q' * wt I pb 𝒮 <
  ∑ T ∈ (Full I E 𝒮).filter (· ∈ Bad), wt (I.biUnion E) pt T) with hA
 have hpd : (A : Set (Finset ι)).PairwiseDisjoint (fun 𝒮 => (Full I E 𝒮).filter (· ∈ Bad)) := by
  intro 𝒮 h𝒮 𝒮' h𝒮' hne
  simp only [Function.onFun]
  exact disjoint_filter_filter (Full_disj I E (mem_powerset.mp (mem_filter.mp (mem_coe.mp h𝒮)).1)
   (mem_powerset.mp (mem_filter.mp (mem_coe.mp h𝒮')).1) hne)
 have h1 : ∑ 𝒮 ∈ A, wt I pb 𝒮 ≤
   ∑ 𝒮 ∈ A, (∑ T ∈ (Full I E 𝒮).filter (· ∈ Bad), wt (I.biUnion E) pt T) / q' :=
  sum_le_sum fun 𝒮 h𝒮 => by
   have := (mem_filter.mp h𝒮).2
   rw [le_div_iff₀ hq']; linarith
 rw [← sum_div, ← sum_biUnion hpd] at h1
 refine h1.trans ((div_le_div_iff_of_pos_right hq').mpr ?_)
 refine sum_le_sum_of_subset_of_nonneg ?_ fun T _ _ => wt_nonneg hp0 hp1 T
 intro T hT
 obtain ⟨𝒮, -, hT'⟩ := mem_biUnion.mp hT
 exact (mem_filter.mp hT').2
end DPCouple
namespace DPCaseII
open Finset DPChernoff DPUpper DPEnergy DPCouple DPKLR
variable {N : ℕ}
def bE (B : Finset (Fin N)) : Finset (Sym2 (Fin N)) := B.sym2.filter fun e => ¬ e.IsDiag
lemma mem_bE {B : Finset (Fin N)} {u v : Fin N} : s(u, v) ∈ bE B ↔ u ∈ B ∧ v ∈ B ∧ u ≠ v := by
 unfold bE
 rw [mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff]
 tauto
lemma card_bE (B : Finset (Fin N)) : #(bE B) = (#B).choose 2 := by
 have h1 := card_filter_add_card_filter_not (s := B.sym2) (fun e => e.IsDiag)
 have h2 : B.sym2.filter (fun e => e.IsDiag) = B.image Sym2.diag := by
  ext e
  refine Sym2.ind (fun x y => ?_) e
  rw [mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff, mem_image]
  constructor
  · rintro ⟨⟨hx, -⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨a, ha, h⟩
    have h' : s(a, a) = s(x, y) := h
    rw [Sym2.eq_iff] at h'
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨⟨ha, ha⟩, rfl⟩
 have h3 : #(B.image Sym2.diag) = #B := card_image_of_injective _ Sym2.diag_injective
 rw [h2, h3, Finset.card_sym2] at h1
 have h4 : (#B + 1).choose 2 = #B + (#B).choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
 unfold bE
 omega
lemma bE_disj (𝔅 : Finset (Finset (Fin N)))
  (hst : ∀ B ∈ 𝔅, ∀ B' ∈ 𝔅, ∀ u v, u ≠ v → u ∈ B → v ∈ B → u ∈ B' → v ∈ B' → B = B') :
  ∀ B ∈ 𝔅, ∀ B' ∈ 𝔅, B ≠ B' → Disjoint (bE B) (bE B') := by
 intro B hB B' hB' hne
 rw [Finset.disjoint_left]
 intro e
 refine Sym2.ind (fun u v => ?_) e
 intro he he'
 obtain ⟨hu, hv, huv⟩ := mem_bE.mp he
 obtain ⟨hu', hv', -⟩ := mem_bE.mp he'
 exact hne (hst B hB B' hB' u v huv hu hv hu' hv')
lemma bE_sub (B : Finset (Fin N)) : bE B ⊆ Epairs N := by
 intro e
 refine Sym2.ind (fun u v => ?_) e
 intro he
 obtain ⟨-, -, huv⟩ := mem_bE.mp he
 exact mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨mem_univ _, mem_univ _⟩, by
  rw [Sym2.mk_isDiag_iff]; exact huv⟩
lemma biUnion_bE (𝔅 : Finset (Finset (Fin N))) (hcov : ∀ u v, u ≠ v → ∃ B ∈ 𝔅, u ∈ B ∧ v ∈ B) :
  𝔅.biUnion bE = Epairs N := by
 refine Finset.Subset.antisymm (biUnion_subset.mpr fun B _ => bE_sub B) ?_
 intro e
 refine Sym2.ind (fun u v => ?_) e
 intro he
 have huv : u ≠ v := by
  have := (mem_filter.mp he).2
  rwa [Sym2.mk_isDiag_iff] at this
 obtain ⟨B, hB, hu, hv⟩ := hcov u v huv
 exact mem_biUnion.mpr ⟨B, hB, mem_bE.mpr ⟨hu, hv, huv⟩⟩
open Classical in
lemma gS_Rs_adj (𝒮 : Finset (Finset (Fin N))) (Rd : SimpleGraph (Fin N)) (u v : Fin N) :
  (gS ((𝒮.biUnion bE).filter (fun e => e ∈ Rd.edgeSet))).Adj u v ↔
   (Rd ⊓ DPWeighted.blkG 𝒮).Adj u v := by
 rw [SimpleGraph.fromEdgeSet_adj, mem_coe, mem_filter, mem_biUnion, SimpleGraph.inf_adj,
  SimpleGraph.mem_edgeSet]
 simp only [DPWeighted.blkG, SimpleGraph.fromRel_adj, mem_bE]
 constructor
 · rintro ⟨⟨⟨B, hB, hu, hv, -⟩, hR⟩, huv⟩
   exact ⟨hR, huv, Or.inl ⟨B, hB, hu, hv⟩⟩
 · rintro ⟨hR, huv, ⟨B, hB, hu, hv⟩ | ⟨B, hB, hv, hu⟩⟩
   · exact ⟨⟨⟨B, hB, hu, hv, huv⟩, hR⟩, huv⟩
   · exact ⟨⟨⟨B, hB, hu, hv, huv⟩, hR⟩, huv⟩
open Classical in
set_option maxHeartbeats 8000000 in
theorem transfer_IIb (𝔅 : Finset (Finset (Fin N))) (C : ℕ) (hC : 2 ≤ C) (hBC : ∀ B ∈ 𝔅, #B = C)
  (hst : ∀ B ∈ 𝔅, ∀ B' ∈ 𝔅, ∀ u v, u ≠ v → u ∈ B → v ∈ B → u ∈ B' → v ∈ B' → B = B')
  (𝒮 : Finset (Finset (Fin N))) (h𝒮 : 𝒮 ⊆ 𝔅) {pt : ℝ} (hpt0 : 0 < pt) (hpt1 : pt < 1)
  (BadH : Finset (Finset (Sym2 (Fin N))))
  (hcond : ∑ T ∈ (Full 𝔅 bE 𝒮).filter (· ∈ BadH), wt (𝔅.biUnion bE) pt T ≤
   1 / 10 * wt 𝔅 (1 - (1 - pt) ^ (C.choose 2)) 𝒮)
  (Rd : SimpleGraph (Fin N)) (V : Fin 21 → Finset (Fin N)) (m : ℕ)
  (hVd : ∀ i j, i ≠ j → Disjoint (V i) (V j)) (hVm : ∀ i, #(V i) = m) (hm : 1 ≤ m)
  {ε τ₀ ν γ' : ℝ} (hε0 : 0 < ε) (hετ : ε ≤ τ₀ / 2) (hε1 : ε ≤ 1) (hν0 : 0 < ν) (hνε : ν ≤ ε)
  (hγ' : γ' ≤ 1 / 2)
  (hreg : ∀ i j, i ≠ j → Reg (Rd ⊓ DPWeighted.blkG 𝒮) ε (1 - (1 - pt) ^ (C.choose 2)) (V i) (V j) ∧
   τ₀ * (1 - (1 - pt) ^ (C.choose 2)) ≤ ((Rd ⊓ DPWeighted.blkG 𝒮).edgeDensity (V i) (V j) : ℝ))
  (hup : ∀ U W : Finset (Fin N), Disjoint U W → ε * m ≤ #U → ε * m ≤ #W →
   (#(DPWeighted.eBlk 𝒮 U W) : ℝ) ≤ (1 + γ') * (1 - (1 - pt) ^ (C.choose 2)) * (#U * #W))
  (hnum : 882 * 4 ^ N * Real.exp (-(2 * ν ^ 2 * (pt / (1 - (1 - pt) ^ (C.choose 2))) ^ 2 *
   (τ₀ / 2 * (1 - (1 - pt) ^ (C.choose 2)) * (ε * m * (ε * m))) / (C.choose 2 : ℕ))) ≤ 1 / 4) :
  ∃ T, T ∈ Full 𝔅 bE 𝒮 ∧ T ∉ BadH ∧ ∀ i j, i ≠ j →
   Reg (gS (T ∩ (𝒮.biUnion bE).filter (fun e => e ∈ Rd.edgeSet))) (4 * ε) pt (V i) (V j) ∧
   (1 - ν) * τ₀ * pt ≤
    ((gS (T ∩ (𝒮.biUnion bE).filter (fun e => e ∈ Rd.edgeSet))).edgeDensity (V i) (V j) : ℝ) := by
 set c : ℕ := C.choose 2 with hc
 have hc0 : 0 < c := Nat.choose_pos hC
 set pb : ℝ := 1 - (1 - pt) ^ c with hpb
 have hq0 : 0 < (1 - pt) ^ c := pow_pos (by linarith) _
 have hq1 : (1 - pt) ^ c < 1 := pow_lt_one₀ (by linarith) (by linarith) hc0.ne'
 have hpb0 : 0 < pb := by rw [hpb]; linarith
 have hpb1 : pb < 1 := by rw [hpb]; linarith
 have hκ : pt / pb * pb = pt := div_mul_cancel₀ _ hpb0.ne'
 set Rs := (𝒮.biUnion bE).filter (fun e => e ∈ Rd.edgeSet) with hRs
 have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
 have hτ0 : 0 < τ₀ := by linarith
 have hie : ∀ U W, (gS Rs).interedges U W = (Rd ⊓ DPWeighted.blkG 𝒮).interedges U W := by
  intro U W; ext ⟨a, b⟩
  simp only [SimpleGraph.interedges, Rel.mk_mem_interedges_iff]
  exact and_congr_right fun _ => and_congr_right fun _ => gS_Rs_adj 𝒮 Rd a b
 have hd : ∀ U W, ((gS Rs).edgeDensity U W : ℝ) = ((Rd ⊓ DPWeighted.blkG 𝒮).edgeDensity U W : ℝ) := by
  intro U W; rw [SimpleGraph.edgeDensity_def, SimpleGraph.edgeDensity_def, hie]
 have hRegE : ∀ x y, Reg (gS Rs) ε pb x y ↔ Reg (Rd ⊓ DPWeighted.blkG 𝒮) ε pb x y := by
  intro x y; unfold Reg; simp only [hd]
 have hreg' : ∀ i j, i ≠ j → Reg (gS Rs) ε pb (V i) (V j) ∧
   τ₀ * pb ≤ ((gS Rs).edgeDensity (V i) (V j) : ℝ) := by
  intro i j hij
  exact ⟨(hRegE _ _).mpr (hreg i j hij).1, by rw [hd]; exact (hreg i j hij).2⟩
 have hdisjUW : ∀ i j, i ≠ j → ∀ U' ⊆ V i, ∀ W' ⊆ V j, Disjoint U' W' :=
  fun i j hij U' hU' W' hW' => (hVd i j hij).mono hU' hW'
 have hup' : ∀ i j, i ≠ j → ∀ U' ⊆ V i, ∀ W' ⊆ V j, ε * #(V i) ≤ #U' → ε * #(V j) ≤ #W' →
   (cnt Rs U' W' : ℝ) ≤ (1 + γ') * pb * (#U' * #W') := by
  intro i j hij U' hU' W' hW' h1 h2
  have hdj := hdisjUW i j hij U' hU' W' hW'
  rw [← interedges_gS Rs U' W' hdj, hie]
  have hsub : (Rd ⊓ DPWeighted.blkG 𝒮).interedges U' W' ⊆ (DPWeighted.blkG 𝒮).interedges U' W' := by
   intro e he
   rw [SimpleGraph.interedges, Rel.mem_interedges_iff] at he ⊢
   exact ⟨he.1, he.2.1, ((SimpleGraph.inf_adj _ _ _ _).mp he.2.2).2⟩
  have h3 := card_le_card hsub
  rw [DPWeighted.interedges_blkG 𝒮 U' W' hdj] at h3
  have h4 := hup U' W' hdj (by rw [hVm] at h1; exact h1) (by rw [hVm] at h2; exact h2)
  have h5 : ((#((Rd ⊓ DPWeighted.blkG 𝒮).interedges U' W') : ℕ) : ℝ) ≤ #(DPWeighted.eBlk 𝒮 U' W') := by
   exact_mod_cast h3
  linarith
 have hfmin : ∀ i j, i ≠ j → ∀ U' ⊆ V i, ∀ W' ⊆ V j, ε * #(V i) ≤ #U' → ε * #(V j) ≤ #W' →
   τ₀ / 2 * pb * (ε * m * (ε * m)) ≤ (cnt Rs U' W' : ℝ) := by
  intro i j hij U' hU' W' hW' h1 h2
  have hdj := hdisjUW i j hij U' hU' W' hW'
  rw [hVm] at h1 h2
  have hU0 : (0 : ℝ) < #U' := lt_of_lt_of_le (by positivity) h1
  have hW0 : (0 : ℝ) < #W' := lt_of_lt_of_le (by positivity) h2
  rw [← interedges_gS Rs U' W' hdj]
  obtain ⟨hr, hden⟩ := hreg' i j hij
  have hlt : |((gS Rs).edgeDensity U' W' : ℝ) - (gS Rs).edgeDensity (V i) (V j)| < ε * pb := by
   by_contra hc'
   exact hr ⟨U', hU', W', hW', by rw [hVm]; exact h1, by rw [hVm]; exact h2, not_lt.mp hc'⟩
  have hge : τ₀ / 2 * pb ≤ ((gS Rs).edgeDensity U' W' : ℝ) := by
   have := neg_abs_le (((gS Rs).edgeDensity U' W' : ℝ) - (gS Rs).edgeDensity (V i) (V j))
   have h6 : ε * pb ≤ τ₀ / 2 * pb := mul_le_mul_of_nonneg_right hετ hpb0.le
   linarith
  have e : ((gS Rs).edgeDensity U' W' : ℝ) * (#U' * #W') = #((gS Rs).interedges U' W') := by
   rw [SimpleGraph.edgeDensity_def]; push_cast; field_simp
  rw [← e]
  have h7 : ε * m * (ε * m) ≤ (#U' : ℝ) * #W' := mul_le_mul h1 h2 (by positivity) hU0.le
  calc τ₀ / 2 * pb * (ε * m * (ε * m)) ≤ τ₀ / 2 * pb * (#U' * #W') :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hge (by positivity)
 have hcard : ∀ B ∈ 𝔅, #(bE B) = c := fun B hB => by rw [card_bE, hBC B hB]
 have hRsE : Rs ⊆ 𝒮.biUnion bE := filter_subset _ _
 have hRsP : Rs ⊆ Epairs N := hRsE.trans (biUnion_subset.mpr fun B _ => bE_sub B)
 have hL := lemma510 𝔅 bE (bE_disj 𝔅 hst) c hcard hc0 hpt0 hpt1.le 𝒮 h𝒮 Rs hRsE hRsP 21 V hVd
  (fun i => by rw [hVm]; omega) hε0 hε1 hpb0 hν0.le (hνε.trans hε1) hνε hγ' hreg' hup' hfmin
 rw [hκ] at hL
 have hsumF := sum_Full 𝔅 bE (bE_disj 𝔅 hst) c hcard pt 𝒮 h𝒮
 have hw : ∀ T, 0 ≤ wt (𝔅.biUnion bE) pt T := wt_nonneg hpt0.le hpt1.le
 have hwS : 0 < wt 𝔅 pb 𝒮 := by
  unfold wt; exact mul_pos (pow_pos hpb0 _) (pow_pos (by linarith) _)
 by_contra hno
 set Gd : Finset (Sym2 (Fin N)) → Prop := fun T => ∀ i j, i ≠ j →
  Reg (gS (T ∩ Rs)) (4 * ε) pt (V i) (V j) ∧
   (1 - ν) * τ₀ * pt ≤ ((gS (T ∩ Rs)).edgeDensity (V i) (V j) : ℝ) with hGd
 have hsub : Full 𝔅 bE 𝒮 ⊆ (Full 𝔅 bE 𝒮).filter (· ∈ BadH) ∪ (Full 𝔅 bE 𝒮).filter (fun T => ¬ Gd T) := by
  intro T hT
  by_cases hB : T ∈ BadH
  · exact mem_union_left _ (mem_filter.mpr ⟨hT, hB⟩)
  · refine mem_union_right _ (mem_filter.mpr ⟨hT, fun hg => hno ⟨T, hT, hB, hg⟩⟩)
 have h1 := sum_le_sum_of_subset_of_nonneg hsub (fun T _ _ => hw T)
 have h2 : ∑ T ∈ (Full 𝔅 bE 𝒮).filter (· ∈ BadH) ∪ (Full 𝔅 bE 𝒮).filter (fun T => ¬ Gd T),
   wt (𝔅.biUnion bE) pt T ≤ ∑ T ∈ (Full 𝔅 bE 𝒮).filter (· ∈ BadH), wt (𝔅.biUnion bE) pt T +
    ∑ T ∈ (Full 𝔅 bE 𝒮).filter (fun T => ¬ Gd T), wt (𝔅.biUnion bE) pt T := by
  rw [← sum_union_inter]
  have : 0 ≤ ∑ T ∈ (Full 𝔅 bE 𝒮).filter (· ∈ BadH) ∩ (Full 𝔅 bE 𝒮).filter (fun T => ¬ Gd T),
   wt (𝔅.biUnion bE) pt T := sum_nonneg fun T _ => hw T
  linarith
 have h3 : ∑ T ∈ (Full 𝔅 bE 𝒮).filter (fun T => ¬ Gd T), wt (𝔅.biUnion bE) pt T ≤
   1 / 4 * wt 𝔅 pb 𝒮 := by
  refine le_trans (le_of_eq ?_) (hL.trans ?_)
  · rfl
  · have hE := Real.exp_pos (-(2 * ν ^ 2 * (pt / pb) ^ 2 * (τ₀ / 2 * pb * (ε * m * (ε * m))) / (c : ℝ)))
    have e21 : ((21 : ℕ) : ℝ) ^ 2 = 441 := by norm_num
    rw [e21]
    have h4 : (441 : ℝ) * 4 ^ N * (2 * wt 𝔅 pb 𝒮 *
      Real.exp (-(2 * ν ^ 2 * (pt / pb) ^ 2 * (τ₀ / 2 * pb * (ε * m * (ε * m))) / (c : ℝ)))) =
      (882 * 4 ^ N * Real.exp (-(2 * ν ^ 2 * (pt / pb) ^ 2 *
       (τ₀ / 2 * pb * (ε * m * (ε * m))) / (c : ℝ)))) * wt 𝔅 pb 𝒮 := by ring
    rw [h4]
    exact mul_le_mul_of_nonneg_right hnum hwS.le
 rw [hsumF] at h1
 linarith
end DPCaseII
namespace DPCaseII
open Finset DPChernoff DPUpper DPEnergy DPCouple DPKLR
open Classical in
def AQ (Q : (N : ℕ) → ℕ → ℝ → SimpleGraph (Fin N) → SimpleGraph (Fin N) → Prop) : Prop :=
 ∀ (ℓ : ℕ) (_ : 3 ≤ ℓ) (δ₁ τ : ℝ) (_ : 0 < δ₁) (_ : 1 < δ₁ * (4 * ℓ - 6)) (_ : 0 < τ) (_ : τ ≤ 1),
  ∃ εm : ℝ, 0 < εm ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
   ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c : ℝ, 0 < c → c ≤ c₁ → ∃ N₀ : ℕ, ∀ (N : ℕ) (p : ℝ),
   N₀ ≤ N → (N : ℝ) ^ (-(1 / 2 : ℝ) + δ₁) ≤ p → p ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) →
   ∃ Bad : Finset (Finset (Sym2 (Fin N))), ∑ S ∈ Bad, DPChernoff.wt (DPUpper.Epairs N) p S ≤ 1 / 100 ∧
    ∀ S ∈ (DPUpper.Epairs N).powerset, S ∉ Bad →
    ∀ Γ R C F : SimpleGraph (Fin N), (C = R ∨ C = Γ \ R) → F ≤ DPKLR.gS S → F ≤ C →
    ∀ (P : Fin 21 → Finset (Fin N)) (m : ℕ), (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
     (∀ i, #(P i) = m) → η * N ≤ m → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ εm →
     (∀ i j, i ≠ j → DPEnergy.Reg F ε₂ p (P i) (P j) ∧ τ * p ≤ (F.edgeDensity (P i) (P j) : ℝ)) →
     (∀ U ⊆ P (Fin.last 20), η * N / 2 ≤ #U → DPCaseI.TreeProp ℓ (c * N) C U) →
     Q N ℓ c Γ R
open Classical in
set_option maxHeartbeats 16000000 in
theorem caseIIb_final {Q : (N : ℕ) → ℕ → ℝ → SimpleGraph (Fin N) → SimpleGraph (Fin N) → Prop} (hA : AQ Q) (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (δ₁ : ℝ) (hδ₁ : 0 < δ₁) (hδℓ : 1 < δ₁ * (4 * ℓ - 6))
  (α φ : ℝ) (C' : ℕ) (hα : 0 < α) (hα1 : α ≤ 1) (hφ : 0 < φ) (hφ1 : φ ≤ 1) (hC' : 2 ≤ C') :
  ∃ ρ : ℝ, ρ = φ * α / 32768 ∧ 0 < ρ ∧ ∃ εu : ℝ, 0 < εu ∧ ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∃ tmin Tmax C₀ : ℕ, 2 ≤ tmin ∧
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c : ℝ, 0 < c → c ≤ c₁ → ∀ C : ℕ, C₀ ≤ C → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
   ∀ (𝔅 : Finset (Finset (Fin N))), (∀ B ∈ 𝔅, #B = C) →
    (∀ B ∈ 𝔅, ∀ B' ∈ 𝔅, ∀ u v, u ≠ v → u ∈ B → v ∈ B → u ∈ B' → v ∈ B' → B = B') →
    (∀ u v, u ≠ v → ∃ B ∈ 𝔅, u ∈ B ∧ v ∈ B) → #𝔅 * (C * (C - 1)) = N * (N - 1) →
   ∀ pt : ℝ, (N : ℝ) ^ (-(1 / 2 : ℝ) + δ₁) ≤ pt → pt ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) →
   ∃ BadH : Finset (Finset (Sym2 (Fin N))), ∑ S ∈ BadH, wt (Epairs N) pt S ≤ 1 / 100 ∧
   (∑ 𝒮 ∈ 𝔅.powerset.filter (fun 𝒮 => ¬ FragOK α φ (1 - (1 - pt) ^ (C.choose 2)) (C - ⌊ρ * C⌋₊)
     tmin Tmax 𝔅 𝒮), wt 𝔅 (1 - (1 - pt) ^ (C.choose 2)) 𝒮 ≤
    Tmax * ((Tmax : ℝ) ^ N * Real.exp (-(2 * ((1 - (1 - pt) ^ (C.choose 2)) * (φ / 8 * #𝔅)))))) ∧
   ∀ 𝒮 ⊆ 𝔅, FragOK α φ (1 - (1 - pt) ^ (C.choose 2)) (C - ⌊ρ * C⌋₊) tmin Tmax 𝔅 𝒮 →
    ∑ T ∈ (Full 𝔅 bE 𝒮).filter (· ∈ BadH), wt (𝔅.biUnion bE) pt T ≤
     1 / 10 * wt 𝔅 (1 - (1 - pt) ^ (C.choose 2)) 𝒮 →
    (∀ X Y : Finset (Fin N), Disjoint X Y → η * N ≤ #X → η * N ≤ #Y →
     (#((DPWeighted.blkG 𝒮).interedges X Y) : ℝ) ≤ 2 * (1 - (1 - pt) ^ (C.choose 2)) * #X * #Y) →
    (∀ U W : Finset (Fin N), Disjoint U W → εu * (η * N) ≤ #U → εu * (η * N) ≤ #W →
     (#(DPWeighted.eBlk 𝒮 U W) : ℝ) ≤ (1 + 1 / 2) * (1 - (1 - pt) ^ (C.choose 2)) * (#U * #W)) →
    ∀ Γ R0 : SimpleGraph (Fin N), DPWeighted.blkG 𝒮 ≤ Γ → R0 ≤ Γ →
    ∀ Rd Bl : SimpleGraph (Fin N), (Rd = R0 ∧ Bl = Γ \ R0) ∨ (Rd = Γ \ R0 ∧ Bl = R0) →
    ∀ R : Finset (Fin N), α * N ≤ #R →
    (∀ U ⊆ R, η * N / 2 ≤ #U → DPCaseI.TreeProp ℓ (c * N) Rd U) →
    ∀ 𝔅g ⊆ 𝒮, φ * (1 - (1 - pt) ^ (C.choose 2)) * #𝔅 ≤ #𝔅g →
    ∀ D : Finset (Fin N) → Finset (Fin N), (∀ B ∈ 𝔅g, D B ⊆ B ∧ #(D B) = C - ⌊ρ * C⌋₊ ∧
     ∀ X ⊆ D B ∩ R, ¬ Bl.IsNClique C' X) →
    Q N ℓ c Γ R0 := by
 unfold AQ at hA
 obtain ⟨ρ, hρdef, hρ, τ₀, hτ₀, ε₁, hε₁, hIIb⟩ := caseIIb_parts α φ C' hα hα1 hφ hφ1 hC'
 set τ : ℝ := min (τ₀ / 2) 1 with hτ
 have hτ0 : 0 < τ := lt_min (by positivity) one_pos
 have hτ1 : τ ≤ 1 := min_le_right _ _
 have hττ : τ ≤ τ₀ / 2 := min_le_left _ _
 obtain ⟨εm, hεm, hg⟩ := hA ℓ hℓ δ₁ τ hδ₁ hδℓ hτ0 hτ1
 set ε : ℝ := min ε₁ (min (εm / 4) (min (τ₀ / 2) (1 / 2))) with hε
 have hε0 : 0 < ε := lt_min hε₁ (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
 have hεε₁ : ε ≤ ε₁ := min_le_left _ _
 have hεm4 : ε ≤ εm / 4 := (min_le_right _ _).trans (min_le_left _ _)
 have hετ : ε ≤ τ₀ / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
 have hε12 : ε ≤ 1 / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
 obtain ⟨η, hη, tmin, Tmax, C₀, htmin, hC⟩ := hIIb ε hε0 hεε₁
 set η' : ℝ := min η 1 with hη'
 have hη'0 : 0 < η' := lt_min hη one_pos
 have hη'1 : η' ≤ 1 := min_le_right _ _
 have hη'η : η' ≤ η := min_le_left _ _
 obtain ⟨c₁, hc₁, hgc⟩ := hg η' hη'0 hη'1
 refine ⟨ρ, hρdef, hρ, ε, hε0, η', hη'0, hη'1, tmin, Tmax, max C₀ 2, htmin, c₁, hc₁, ?_⟩
 intro c hc hcc C hCC
 have hC₀ : C₀ ≤ C := (le_max_left _ _).trans hCC
 have hC2 : 2 ≤ C := (le_max_right _ _).trans hCC
 obtain ⟨N₁, hN₁⟩ := hC C hC₀
 obtain ⟨N₂, hN₂⟩ := hgc c hc hcc
 set cc : ℝ := ((C.choose 2 : ℕ) : ℝ) with hcc'
 have hcc1 : (1 : ℝ) ≤ cc := by rw [hcc']; exact_mod_cast Nat.choose_pos hC2
 have hcc0 : 0 < cc := by linarith
 set K₁ : ℝ := ε ^ 4 * τ₀ * η' ^ 2 / cc ^ 2 with hK₁
 have hK₁0 : 0 < K₁ := by positivity
 obtain ⟨n5, hn5⟩ := DPHost.ev_pow (1 / 2) (3 / K₁ + 16 + 1 / η') (by norm_num)
 refine ⟨max (max N₁ N₂) (max n5 16), fun N hN 𝔅 hBC hst hcov hcnt pt hpt1 hpt2 => ?_⟩
 have hNN₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
 have hNN₂ : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
 have hNn5 : n5 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
 have hN16 : 16 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
 have hNR : (16 : ℝ) ≤ N := by exact_mod_cast hN16
 have hN0 : (0 : ℝ) < N := by linarith
 have hN1 : (1 : ℝ) ≤ N := by linarith
 have hpt0 : 0 < pt := lt_of_lt_of_le (by positivity) hpt1
 have hptl1 : pt < 1 := hpt2.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num))
 have hpN : (N : ℝ) ^ (1 / 2 : ℝ) ≤ pt * N := by
  have h1 : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ pt :=
   (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans hpt1
  have h2 := mul_le_mul_of_nonneg_right h1 hN0.le
  have h3 : (N : ℝ) ^ (-(1 / 2 : ℝ)) * N = (N : ℝ) ^ (1 / 2 : ℝ) := by
   nth_rewrite 2 [← Real.rpow_one (N : ℝ)]
   rw [← Real.rpow_add hN0]; norm_num
  linarith
 have hptN : 3 / K₁ + 16 + 1 / η' ≤ pt * N := ((hn5 N hNn5).1).trans hpN
 set pb : ℝ := 1 - (1 - pt) ^ (C.choose 2) with hpb
 have hc0 : C.choose 2 ≠ 0 := (Nat.choose_pos hC2).ne'
 have hpbpt : pt ≤ pb := by
  have := pow_le_of_le_one (by linarith : (0 : ℝ) ≤ 1 - pt) (by linarith) hc0
  rw [hpb]; linarith
 have hpbc : pb ≤ cc * pt := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -pt by linarith) (C.choose 2)
  rw [hpb, hcc']
  have e : (1 : ℝ) + -pt = 1 - pt := by ring
  rw [e] at h
  linarith
 have hpb0 : 0 < pb := lt_of_lt_of_le hpt0 hpbpt
 have hpb1 : pb ≤ 1 := by
  have : 0 ≤ (1 - pt) ^ (C.choose 2) := pow_nonneg (by linarith) _
  rw [hpb]; linarith
 have hpbN : 1 ≤ pb * N := by
  have : 16 ≤ pt * N := by
   have : 0 ≤ 3 / K₁ := by positivity
   have : 0 ≤ 1 / η' := by positivity
   linarith
  have := mul_le_mul_of_nonneg_right hpbpt hN0.le
  linarith
 obtain ⟨BadH, hBadH, hBadP⟩ := hN₂ N pt hNN₂ hpt1 hpt2
 obtain ⟨hFrag, hdet⟩ := hN₁ N hNN₁ 𝔅 hBC hst hcov hcnt pb hpb0 hpb1
 refine ⟨BadH, hBadH, hFrag, ?_⟩
 intro 𝒮 h𝒮 hFok hcond hBdd hup Γ R0 hΓ hR0 Rd Bl hRB R hR hTree 𝔅g h𝔅g hcard D hD
 have hcover : ∀ u v, (DPWeighted.blkG 𝒮).Adj u v → Rd.Adj u v ∨ Bl.Adj u v := by
  intro u v huv
  have hG := hΓ huv
  rcases hRB with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    by_cases h : R0.Adj u v
    · exact Or.inl h
    · exact Or.inr (by rw [SimpleGraph.sdiff_adj]; exact ⟨hG, h⟩)
  · rw [h1, h2]
    by_cases h : R0.Adj u v
    · exact Or.inr h
    · exact Or.inl (by rw [SimpleGraph.sdiff_adj]; exact ⟨hG, h⟩)
 have hBdd' : ∀ X Y : Finset (Fin N), Disjoint X Y → η * N ≤ #X → η * N ≤ #Y →
   (#((DPWeighted.blkG 𝒮).interedges X Y) : ℝ) ≤ 2 * pb * #X * #Y := by
  intro X Y hXY hX hY
  have h1 : η' * N ≤ η * N := mul_le_mul_of_nonneg_right hη'η hN0.le
  exact hBdd X Y hXY (h1.trans hX) (h1.trans hY)
 obtain ⟨V, m, hVm, hm, hVreg⟩ := hdet hpbN 𝒮 h𝒮 hFok hBdd' Rd Bl hcover R hR 𝔅g h𝔅g hcard D hD
 have hmη' : η' * N ≤ m := (mul_le_mul_of_nonneg_right hη'η hN0.le).trans hm
 have hm1 : 1 ≤ m := by
  have h1 : 1 / η' ≤ (N : ℝ) := by
   have : pt * N ≤ N := by nlinarith
   have : 0 ≤ 3 / K₁ := by positivity
   linarith
  rw [div_le_iff₀ hη'0] at h1
  have : (1 : ℝ) ≤ m := by linarith
  exact_mod_cast this
 have hnum : 882 * 4 ^ N * Real.exp (-(2 * ε ^ 2 * (pt / pb) ^ 2 *
   (τ₀ / 2 * pb * (ε * m * (ε * m))) / cc)) ≤ 1 / 4 := by
  set E : ℝ := 2 * ε ^ 2 * (pt / pb) ^ 2 * (τ₀ / 2 * pb * (ε * m * (ε * m))) / cc with hE
  have hpbne : pb ≠ 0 := hpb0.ne'
  have hccne : cc ≠ 0 := hcc0.ne'
  have e1 : E = ε ^ 2 * τ₀ * (ε * m * (ε * m)) / cc * (pt ^ 2 / pb) := by
   rw [hE]; field_simp
  have e2 : pt / cc ≤ pt ^ 2 / pb := by
   rw [div_le_div_iff₀ (by positivity) hpb0]
   have := mul_le_mul_of_nonneg_left hpbc hpt0.le
   nlinarith
  have hmm : η' * N * (η' * N) ≤ (m : ℝ) * m := mul_le_mul hmη' hmη' (by positivity) (by positivity)
  have hE1 : K₁ * (pt * N) * N ≤ E := by
   rw [e1]
   have h1 : ε ^ 2 * τ₀ * (ε * (η' * N) * (ε * (η' * N))) / cc * (pt / cc) ≤
     ε ^ 2 * τ₀ * (ε * m * (ε * m)) / cc * (pt ^ 2 / pb) := by
    refine mul_le_mul ?_ e2 (by positivity) (by positivity)
    refine (div_le_div_iff_of_pos_right hcc0).mpr ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left hmm (sq_nonneg ε)
    linarith
   refine le_trans (le_of_eq ?_) h1
   rw [hK₁]; field_simp
  have hE2 : 2 * (N : ℝ) + 9 ≤ E := by
   have h1 : 3 ≤ K₁ * (pt * N) := by
    have h2 : 3 / K₁ ≤ pt * N := by
     have : (0 : ℝ) ≤ 1 / η' := by positivity
     linarith
    rw [div_le_iff₀ hK₁0] at h2; linarith
   have h3 : 3 * (N : ℝ) ≤ K₁ * (pt * N) * N := mul_le_mul_of_nonneg_right h1 hN0.le
   linarith
  have h4 := four_pow_le N
  have h5 : Real.exp (-E) ≤ Real.exp (-(2 * N + 9)) := Real.exp_le_exp.mpr (by linarith)
  have h6 : Real.exp (-(2 * (N : ℝ) + 9)) * Real.exp (2 * N) * Real.exp 9 = 1 := by
   rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h7 := exp9
  have h8 : 0 < Real.exp (-(2 * (N : ℝ) + 9)) := Real.exp_pos _
  calc 882 * 4 ^ N * Real.exp (-E) ≤ 882 * Real.exp (2 * N) * Real.exp (-(2 * N + 9)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h4 (by norm_num)) h5 (Real.exp_pos _).le
          (by positivity)
    _ ≤ 1 / 4 := by
        have ha : 0 < Real.exp (2 * (N : ℝ)) * Real.exp (-(2 * N + 9)) := by positivity
        have := mul_le_mul_of_nonneg_left h7 ha.le
        have e : Real.exp (2 * (N : ℝ)) * Real.exp (-(2 * N + 9)) * Real.exp 9 = 1 := by
          rw [← h6]; ring
        linarith
 have hup' : ∀ U W : Finset (Fin N), Disjoint U W → ε * m ≤ #U → ε * m ≤ #W →
   (#(DPWeighted.eBlk 𝒮 U W) : ℝ) ≤ (1 + 1 / 2) * pb * (#U * #W) := by
  intro U W hUW hU hW
  have h1 : ε * (η' * N) ≤ ε * m := mul_le_mul_of_nonneg_left hmη' hε0.le
  exact hup U W hUW (h1.trans hU) (h1.trans hW)
 obtain ⟨T, hTF, hTB, hTreg⟩ := transfer_IIb 𝔅 C hC2 hBC hst 𝒮 h𝒮 hpt0 hptl1 BadH hcond Rd V m
  (fun i j hij => (hVreg i j hij).1) (fun i => (hVm i).1) hm1 hε0 hετ (by linarith) hε0 le_rfl
  (by norm_num) (fun i j hij => (hVreg i j hij).2) hup' hnum
 have hTE : T ∈ (Epairs N).powerset := by
  unfold Full at hTF
  rw [← biUnion_bE 𝔅 hcov]
  exact ((@Finset.mem_filter _ _ (_) _ _).mp hTF).1
 set F := gS (T ∩ (𝒮.biUnion bE).filter (fun e => e ∈ Rd.edgeSet)) with hF
 have hFT : F ≤ gS T := by
  intro u v huv
  rw [hF, SimpleGraph.fromEdgeSet_adj] at huv
  rw [SimpleGraph.fromEdgeSet_adj]
  exact ⟨mem_coe.mpr (mem_inter.mp (mem_coe.mp huv.1)).1, huv.2⟩
 have hFR : F ≤ Rd := by
  intro u v huv
  rw [hF, SimpleGraph.fromEdgeSet_adj] at huv
  have := (mem_filter.mp (mem_inter.mp (mem_coe.mp huv.1)).2).2
  exact (SimpleGraph.mem_edgeSet _).mp this
 have hCR : Rd = R0 ∨ Rd = Γ \ R0 := by
  rcases hRB with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h
 refine hBadP T hTE hTB Γ R0 Rd F hCR hFT hFR V m (fun i j hij => (hVreg i j hij).1) (fun i => (hVm i).1)
  hmη' (4 * ε) (by positivity) (by linarith) (fun i j hij => ⟨by convert (hTreg i j hij).1, ?_⟩) ?_
 · have h2 : τ * pt ≤ (1 - ε) * τ₀ * pt := by
    have : τ ≤ (1 - ε) * τ₀ := by nlinarith
    exact mul_le_mul_of_nonneg_right this hpt0.le
   refine le_trans h2 ?_
   convert (hTreg i j hij).2
   all_goals rfl
 · intro U hU hUs
   exact hTree U (hU.trans (hVm _).2) hUs
end DPCaseII
namespace DPCouple
open Finset DPChernoff
theorem ext_good {β : Type*} [DecidableEq β] (E U : Finset β) (hU : U ⊆ E) {pt : ℝ} (hp0 : 0 ≤ pt)
  (hp1 : pt ≤ 1) (Bad : Finset (Finset β)) :
  ∑ T ∈ U.powerset.filter (fun T => ∀ T' ∈ E.powerset, T' ∩ U = T → T' ∈ Bad), wt U pt T ≤
   ∑ S ∈ Bad, wt E pt S := by
 rw [← DPKLR.wt_marginal E U hU pt _ (filter_subset _ _)]
 refine sum_le_sum_of_subset_of_nonneg ?_ fun S _ _ => wt_nonneg hp0 hp1 S
 intro S hS
 obtain ⟨hSE, hSB⟩ := mem_filter.mp hS
 exact (mem_filter.mp hSB).2 S hSE rfl
end DPCouple
namespace DPKLR
open Finset DPEnergy
lemma reg_rescale {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
  {ε p ε' p' : ℝ} {x y : Finset α} (h : Reg G ε p x y) (hεε : ε ≤ ε') (hpp : ε * p ≤ ε' * p') :
  Reg G ε' p' x y := by
 rintro ⟨U, hU, W, hW, h1, h2, h3⟩
 refine h ⟨U, hU, W, hW, le_trans ?_ h1, le_trans ?_ h2, le_trans hpp h3⟩
 · exact mul_le_mul_of_nonneg_right hεε (Nat.cast_nonneg _)
 · exact mul_le_mul_of_nonneg_right hεε (Nat.cast_nonneg _)
end DPKLR
namespace DPCaseII
open Finset DPChernoff DPUpper DPEnergy DPCouple DPKLR DPBlow
variable {N : ℕ}
open Classical in
lemma gS_RsA_adj {z : ℕ} (nn : Fin z → ℕ) (b : ∀ i, Fin (nn i) → Finset (Fin N))
  (𝒮 : Finset (Σ i, Fin (nn i) × Fin (nn i))) (h𝒮 : 𝒮 ⊆ Eall nn) (Rd : SimpleGraph (Fin N))
  (u v : Fin N) :
  (gS (((𝒮.biUnion (coinE nn b)).image Prod.fst).filter (fun e => e ∈ Rd.edgeSet))).Adj u v ↔
   (Rd ⊓ Atot nn b 𝒮).Adj u v := by
 rw [SimpleGraph.fromEdgeSet_adj, mem_coe, mem_filter, SimpleGraph.inf_adj, SimpleGraph.mem_edgeSet]
 constructor
 · rintro ⟨⟨h1, hR⟩, huv⟩
   exact ⟨hR, (mem_Atot_iff nn b 𝒮 h𝒮 huv).mpr h1⟩
 · rintro ⟨hR, hA⟩
   have huv : u ≠ v := hA.ne
   exact ⟨⟨(mem_Atot_iff nn b 𝒮 h𝒮 huv).mp hA, hR⟩, huv⟩
open Classical in
set_option maxHeartbeats 8000000 in
theorem transfer_IIa {z : ℕ} (nn : Fin z → ℕ) (b : ∀ i, Fin (nn i) → Finset (Fin N))
  (hbd : ∀ i, ∀ a c, a ≠ c → Disjoint (b i a) (b i c)) (C : ℕ) (hC : 1 ≤ C)
  (hbC : ∀ i a, #(b i a) = C)
  (𝒮 : Finset (Σ i, Fin (nn i) × Fin (nn i))) (h𝒮 : 𝒮 ⊆ Eall nn) {pt : ℝ} (hpt0 : 0 < pt)
  (hpt1 : pt < 1) (hz : 1 ≤ z)
  (BadU : Finset (Finset (Sym2 (Fin N) × Fin z)))
  (hcond : ∑ T ∈ (Full (Eall nn) (coinE nn b) 𝒮).filter (· ∈ BadU),
    wt ((Eall nn).biUnion (coinE nn b)) pt T ≤ 1 / 10 * wt (Eall nn) (1 - (1 - pt) ^ (C * C)) 𝒮)
  (Rd : SimpleGraph (Fin N)) (V : Fin 21 → Finset (Fin N)) (m : ℕ)
  (hVd : ∀ i j, i ≠ j → Disjoint (V i) (V j)) (hVm : ∀ i, #(V i) = m) (hm : 1 ≤ m)
  {ε τ₀ ν : ℝ} (hε0 : 0 < ε) (hετ : ε ≤ τ₀ / 2) (hε1 : ε ≤ 1) (hν0 : 0 < ν) (hνε : 2 * ν ≤ ε)
  (hreg : ∀ i j, i ≠ j → Reg (Rd ⊓ Atot nn b 𝒮) ε (z * (1 - (1 - pt) ^ (C * C))) (V i) (V j) ∧
   τ₀ * (z * (1 - (1 - pt) ^ (C * C))) ≤ ((Rd ⊓ Atot nn b 𝒮).edgeDensity (V i) (V j) : ℝ))
  (hup : ∀ X Y : Finset (Fin N), ε * m ≤ #X → ε * m ≤ #Y →
   (#((Atot nn b 𝒮).interedges X Y) : ℝ) ≤ 4 * (z * (1 - (1 - pt) ^ (C * C))) * #X * #Y)
  (hOvs : 3 * (ovl nn b 𝒮 : ℝ) ≤ ν * (pt / (1 - (1 - pt) ^ (C * C))) *
   (τ₀ / 2 * (z * (1 - (1 - pt) ^ (C * C))) * (ε * m * (ε * m))))
  (hnum : 882 * 4 ^ N * Real.exp (-(2 * ν ^ 2 * (pt / (1 - (1 - pt) ^ (C * C))) ^ 2 *
   (τ₀ / 2 * (z * (1 - (1 - pt) ^ (C * C))) * (ε * m * (ε * m))) / ((C * C : ℕ) : ℝ))) ≤ 1 / 4) :
  ∃ T, T ∈ Full (Eall nn) (coinE nn b) 𝒮 ∧ T ∉ BadU ∧ ∀ i j, i ≠ j →
   Reg (gS (T.image Prod.fst ∩ ((𝒮.biUnion (coinE nn b)).image Prod.fst).filter
    (fun e => e ∈ Rd.edgeSet))) (4 * ε) (8 / 3 * (z * pt)) (V i) (V j) ∧
   (1 - 2 * ν) * (3 / 8 * τ₀) * (8 / 3 * (z * pt)) ≤
    ((gS (T.image Prod.fst ∩ ((𝒮.biUnion (coinE nn b)).image Prod.fst).filter
     (fun e => e ∈ Rd.edgeSet))).edgeDensity (V i) (V j) : ℝ) := by
 set c : ℕ := C * C with hc
 have hc0 : 0 < c := Nat.mul_pos hC hC
 set pG : ℝ := 1 - (1 - pt) ^ c with hpG
 have hq0 : 0 < (1 - pt) ^ c := pow_pos (by linarith) _
 have hq1 : (1 - pt) ^ c < 1 := pow_lt_one₀ (by linarith) (by linarith) hc0.ne'
 have hpG0 : 0 < pG := by rw [hpG]; linarith
 have hpG1 : pG < 1 := by rw [hpG]; linarith
 have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz
 set p' : ℝ := 8 / 3 * (z * pG) with hp'
 have hp'0 : 0 < p' := by positivity
 have hκ : pt / pG * p' = 8 / 3 * (z * pt) := by
  rw [hp']; field_simp
 set Rs := ((𝒮.biUnion (coinE nn b)).image Prod.fst).filter (fun e => e ∈ Rd.edgeSet) with hRs
 have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
 have hτ0 : 0 < τ₀ := by linarith
 have hie : ∀ U W, (gS Rs).interedges U W = (Rd ⊓ Atot nn b 𝒮).interedges U W := by
  intro U W; ext ⟨a, b'⟩
  simp only [SimpleGraph.interedges, Rel.mk_mem_interedges_iff]
  exact and_congr_right fun _ => and_congr_right fun _ => gS_RsA_adj nn b 𝒮 h𝒮 Rd a b'
 have hd : ∀ U W, ((gS Rs).edgeDensity U W : ℝ) = ((Rd ⊓ Atot nn b 𝒮).edgeDensity U W : ℝ) := by
  intro U W; rw [SimpleGraph.edgeDensity_def, SimpleGraph.edgeDensity_def, hie]
 have hRegE : ∀ x y, Reg (gS Rs) ε (z * pG) x y ↔ Reg (Rd ⊓ Atot nn b 𝒮) ε (z * pG) x y := by
  intro x y; unfold Reg; simp only [hd]
 have hreg0 : ∀ i j, i ≠ j → Reg (gS Rs) ε (z * pG) (V i) (V j) ∧
   τ₀ * (z * pG) ≤ ((gS Rs).edgeDensity (V i) (V j) : ℝ) := by
  intro i j hij
  exact ⟨(hRegE _ _).mpr (hreg i j hij).1, by rw [hd]; exact (hreg i j hij).2⟩
 have hreg' : ∀ i j, i ≠ j → Reg (gS Rs) ε p' (V i) (V j) ∧
   3 / 8 * τ₀ * p' ≤ ((gS Rs).edgeDensity (V i) (V j) : ℝ) := by
  intro i j hij
  obtain ⟨h1, h2⟩ := hreg0 i j hij
  refine ⟨reg_rescale h1 le_rfl ?_, ?_⟩
  · rw [hp']
    have : z * pG ≤ 8 / 3 * (z * pG) := by nlinarith
    exact mul_le_mul_of_nonneg_left this hε0.le
  · have e : 3 / 8 * τ₀ * p' = τ₀ * (z * pG) := by rw [hp']; ring
    rw [e]; exact h2
 have hdisjUW : ∀ i j, i ≠ j → ∀ U' ⊆ V i, ∀ W' ⊆ V j, Disjoint U' W' :=
  fun i j hij U' hU' W' hW' => (hVd i j hij).mono hU' hW'
 have hup' : ∀ i j, i ≠ j → ∀ U' ⊆ V i, ∀ W' ⊆ V j, ε * #(V i) ≤ #U' → ε * #(V j) ≤ #W' →
   (cnt Rs U' W' : ℝ) ≤ (1 + 1 / 2) * p' * (#U' * #W') := by
  intro i j hij U' hU' W' hW' h1 h2
  have hdj := hdisjUW i j hij U' hU' W' hW'
  rw [← interedges_gS Rs U' W' hdj, hie]
  have hsub : (Rd ⊓ Atot nn b 𝒮).interedges U' W' ⊆ (Atot nn b 𝒮).interedges U' W' := by
   intro e he
   rw [SimpleGraph.interedges, Rel.mem_interedges_iff] at he ⊢
   exact ⟨he.1, he.2.1, ((SimpleGraph.inf_adj _ _ _ _).mp he.2.2).2⟩
  have h3 := card_le_card hsub
  have h4 := hup U' W' (by rw [hVm] at h1; exact h1) (by rw [hVm] at h2; exact h2)
  have h5 : ((#((Rd ⊓ Atot nn b 𝒮).interedges U' W') : ℕ) : ℝ) ≤ #((Atot nn b 𝒮).interedges U' W') := by
   exact_mod_cast h3
  have e : (1 + 1 / 2) * p' * ((#U' : ℝ) * #W') = 4 * (z * pG) * #U' * #W' := by rw [hp']; ring
  rw [e]; linarith
 have hfmin : ∀ i j, i ≠ j → ∀ U' ⊆ V i, ∀ W' ⊆ V j, ε * #(V i) ≤ #U' → ε * #(V j) ≤ #W' →
   τ₀ / 2 * (z * pG) * (ε * m * (ε * m)) ≤ (cnt Rs U' W' : ℝ) := by
  intro i j hij U' hU' W' hW' h1 h2
  have hdj := hdisjUW i j hij U' hU' W' hW'
  rw [hVm] at h1 h2
  have hU0 : (0 : ℝ) < #U' := lt_of_lt_of_le (by positivity) h1
  have hW0 : (0 : ℝ) < #W' := lt_of_lt_of_le (by positivity) h2
  rw [← interedges_gS Rs U' W' hdj]
  obtain ⟨hr, hden⟩ := hreg0 i j hij
  have hlt : |((gS Rs).edgeDensity U' W' : ℝ) - (gS Rs).edgeDensity (V i) (V j)| < ε * (z * pG) := by
   by_contra hc'
   exact hr ⟨U', hU', W', hW', by rw [hVm]; exact h1, by rw [hVm]; exact h2, not_lt.mp hc'⟩
  have hge : τ₀ / 2 * (z * pG) ≤ ((gS Rs).edgeDensity U' W' : ℝ) := by
   have := neg_abs_le (((gS Rs).edgeDensity U' W' : ℝ) - (gS Rs).edgeDensity (V i) (V j))
   have h6 : ε * (z * pG) ≤ τ₀ / 2 * (z * pG) := mul_le_mul_of_nonneg_right hετ (by positivity)
   linarith
  have e : ((gS Rs).edgeDensity U' W' : ℝ) * (#U' * #W') = #((gS Rs).interedges U' W') := by
   rw [SimpleGraph.edgeDensity_def]; push_cast; field_simp
  rw [← e]
  have h7 : ε * m * (ε * m) ≤ (#U' : ℝ) * #W' := mul_le_mul h1 h2 (by positivity) hU0.le
  calc τ₀ / 2 * (z * pG) * (ε * m * (ε * m)) ≤ τ₀ / 2 * (z * pG) * (#U' * #W') :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hge (by positivity)
 have hcard : ∀ x ∈ Eall nn, #(coinE nn b x) = c := fun x hx => by
  rw [card_coinE nn b hbd hx, hbC, hbC]
 have hRsE : Rs ⊆ (𝒮.biUnion (coinE nn b)).image Prod.fst := filter_subset _ _
 have hRsP : Rs ⊆ Epairs N := by
  intro e he
  obtain ⟨q, hq, rfl⟩ := mem_image.mp (hRsE he)
  obtain ⟨x, hx, hqx⟩ := mem_biUnion.mp hq
  obtain ⟨uv, huv, rfl⟩ := mem_image.mp hqx
  obtain ⟨h1, h2⟩ := mem_product.mp huv
  have hlt := lt_of_mem_Eall nn (h𝒮 hx)
  have hne : uv.1 ≠ uv.2 := by
   intro h
   exact Finset.disjoint_left.mp (hbd x.1 x.2.1 x.2.2 hlt.ne) h1 (h ▸ h2)
  exact mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨mem_univ _, mem_univ _⟩, by
   rw [Sym2.mk_isDiag_iff]; exact hne⟩
 have hL := lemma523 (Eall nn) (coinE nn b) (coinE_disj nn b hbd) c hcard hc0 hpt0 hpt1.le 𝒮 h𝒮 Rs hRsE
  hRsP (ovl nn b 𝒮) (overlap_le nn b hbd 𝒮 h𝒮) 21 V hVd (fun i => by rw [hVm]; omega) hε0 hε1 hp'0
  hν0.le (by linarith) hνε (by norm_num) hreg' hup' hfmin hOvs
 rw [hκ] at hL
 have hsumF := sum_Full (Eall nn) (coinE nn b) (coinE_disj nn b hbd) c hcard pt 𝒮 h𝒮
 have hw : ∀ T, 0 ≤ wt ((Eall nn).biUnion (coinE nn b)) pt T := wt_nonneg hpt0.le hpt1.le
 have hwS : 0 < wt (Eall nn) pG 𝒮 := by
  unfold wt; exact mul_pos (pow_pos hpG0 _) (pow_pos (by linarith) _)
 by_contra hno
 set Gd : Finset (Sym2 (Fin N) × Fin z) → Prop := fun T => ∀ i j, i ≠ j →
  Reg (gS (T.image Prod.fst ∩ Rs)) (4 * ε) (8 / 3 * (z * pt)) (V i) (V j) ∧
   (1 - 2 * ν) * (3 / 8 * τ₀) * (8 / 3 * (z * pt)) ≤
    ((gS (T.image Prod.fst ∩ Rs)).edgeDensity (V i) (V j) : ℝ) with hGd
 have hsub : Full (Eall nn) (coinE nn b) 𝒮 ⊆ (Full (Eall nn) (coinE nn b) 𝒮).filter (· ∈ BadU) ∪
   (Full (Eall nn) (coinE nn b) 𝒮).filter (fun T => ¬ Gd T) := by
  intro T hT
  by_cases hB : T ∈ BadU
  · exact mem_union_left _ (mem_filter.mpr ⟨hT, hB⟩)
  · refine mem_union_right _ (mem_filter.mpr ⟨hT, fun hg => hno ⟨T, hT, hB, hg⟩⟩)
 have h1 := sum_le_sum_of_subset_of_nonneg hsub (fun T _ _ => hw T)
 have h2 : ∑ T ∈ (Full (Eall nn) (coinE nn b) 𝒮).filter (· ∈ BadU) ∪
   (Full (Eall nn) (coinE nn b) 𝒮).filter (fun T => ¬ Gd T), wt ((Eall nn).biUnion (coinE nn b)) pt T ≤
   ∑ T ∈ (Full (Eall nn) (coinE nn b) 𝒮).filter (· ∈ BadU), wt ((Eall nn).biUnion (coinE nn b)) pt T +
    ∑ T ∈ (Full (Eall nn) (coinE nn b) 𝒮).filter (fun T => ¬ Gd T),
     wt ((Eall nn).biUnion (coinE nn b)) pt T := by
  rw [← sum_union_inter]
  have : 0 ≤ ∑ T ∈ (Full (Eall nn) (coinE nn b) 𝒮).filter (· ∈ BadU) ∩
   (Full (Eall nn) (coinE nn b) 𝒮).filter (fun T => ¬ Gd T), wt ((Eall nn).biUnion (coinE nn b)) pt T :=
   sum_nonneg fun T _ => hw T
  linarith
 have h3 : ∑ T ∈ (Full (Eall nn) (coinE nn b) 𝒮).filter (fun T => ¬ Gd T),
   wt ((Eall nn).biUnion (coinE nn b)) pt T ≤ 1 / 4 * wt (Eall nn) pG 𝒮 := by
  refine le_trans (le_of_eq ?_) (hL.trans ?_)
  · rfl
  · have e21 : ((21 : ℕ) : ℝ) ^ 2 = 441 := by norm_num
    rw [e21]
    have h4 : (441 : ℝ) * 4 ^ N * (2 * wt (Eall nn) pG 𝒮 *
      Real.exp (-(2 * ν ^ 2 * (pt / pG) ^ 2 * (τ₀ / 2 * (z * pG) * (ε * m * (ε * m))) / (c : ℝ)))) =
      (882 * 4 ^ N * Real.exp (-(2 * ν ^ 2 * (pt / pG) ^ 2 *
       (τ₀ / 2 * (z * pG) * (ε * m * (ε * m))) / (c : ℝ)))) * wt (Eall nn) pG 𝒮 := by ring
    rw [h4]
    exact mul_le_mul_of_nonneg_right hnum hwS.le
 rw [hsumF] at h1
 linarith
end DPCaseII
namespace DPCaseII
open Finset DPChernoff DPUpper DPEnergy DPCouple DPKLR DPBlow
open Classical in
set_option maxHeartbeats 16000000 in
theorem caseIIa_final {Q : (N : ℕ) → ℕ → ℝ → SimpleGraph (Fin N) → SimpleGraph (Fin N) → Prop} (hA : AQ Q) (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (δ₁ : ℝ) (hδ₁ : 0 < δ₁) (hδℓ : 1 < δ₁ * (4 * ℓ - 6))
  (γ α : ℝ) (s : ℕ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hα : 0 < α) :
  ∃ εa : ℝ, 0 < εa ∧ ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∃ C₀ : ℕ, ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c : ℝ, 0 < c → c ≤ c₁ →
  ∀ C' C : ℕ, C₀ ≤ C' → 1 ≤ C → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
  ∀ (z : ℕ) (nn : Fin z → ℕ) (b : ∀ i, Fin (nn i) → Finset (Fin N)), 1 ≤ z →
   (∀ i, ∀ a c, a ≠ c → Disjoint (b i a) (b i c)) → (∀ i a, #(b i a) = C) →
  ∀ pt : ℝ, 0 < pt → pt < 1 → (N : ℝ) ^ (-(1 / 2 : ℝ) + δ₁) ≤ 1 - (1 - pt) ^ z →
   1 - (1 - pt) ^ z ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) →
  ∃ BadU : Finset (Finset (Sym2 (Fin N) × Fin z)),
   ∑ T ∈ BadU, wt ((Eall nn).biUnion (coinE nn b)) pt T ≤ 1 / 100 ∧
   ∀ 𝒮 ⊆ Eall nn,
    ∑ T ∈ (Full (Eall nn) (coinE nn b) 𝒮).filter (· ∈ BadU), wt ((Eall nn).biUnion (coinE nn b)) pt T ≤
     1 / 10 * wt (Eall nn) (1 - (1 - pt) ^ (C * C)) 𝒮 →
    (∀ X Y : Finset (Fin N), εa * (η * N) ≤ #X → εa * (η * N) ≤ #Y →
     (#((Atot nn b 𝒮).interedges X Y) : ℝ) ≤ 4 * (z * (1 - (1 - pt) ^ (C * C))) * #X * #Y) →
    (∀ i, ∀ U ⊆ univ.biUnion (b i), ∀ U' ⊆ univ.biUnion (b i), γ / 8 * (η * N) ≤ #U →
     γ / 8 * (η * N) ≤ #U' →
     (1 - (1 - pt) ^ (C * C)) * (((#U : ℝ) - C) * #U') / 4 < ∑ e ∈ slice nn 𝒮 i, bw (b i) U U' e) →
    (∀ u v, #(univ.filter fun i => (DP522.Agr (b i) (slice nn 𝒮 i)).Adj u v) ≤ 5) →
    3 * (ovl nn b 𝒮 : ℝ) ≤ εa / 2 * (pt / (1 - (1 - pt) ^ (C * C))) *
     ((γ / 4) ^ 23 / 1280 / 2 * (z * (1 - (1 - pt) ^ (C * C))) * (εa * (η * N) * (εa * (η * N)))) →
    ∀ Γ R0 : SimpleGraph (Fin N), Atot nn b 𝒮 ≤ Γ → R0 ≤ Γ →
    ∀ Rd Bl : SimpleGraph (Fin N), (Rd = R0 ∧ Bl = Γ \ R0) ∨ (Rd = Γ \ R0 ∧ Bl = R0) →
    ∀ R : Finset (Fin N), α * N ≤ #R →
    (∀ U ⊆ R, η * N / 2 ≤ #U → DPCaseI.TreeProp ℓ (c * N) Rd U) →
    ∀ (Z : Finset (Fin z)), (z : ℝ) / 2 ≤ #Z → ∀ (W : Fin z → Fin 21 → Finset (Finset (Fin N))),
    (∀ i ∈ Z, ∀ a, ∀ I ∈ W i a, (∃ j, I ⊆ b i j) ∧ #I = C' ∧ I ⊆ R) →
    (∀ i ∈ Z, ∀ a, ∀ I ∈ W i a, ∀ I' ∈ W i a, I ≠ I' → Disjoint I I') →
    (∀ i ∈ Z, ∀ a c, a ≠ c → ∀ I ∈ W i a, ∀ I' ∈ W i c, ∀ A ⊆ I, ∀ B ⊆ I', #A = s → #B = s →
     ¬ ∀ x ∈ A, ∀ y ∈ B, Bl.Adj x y) →
    (∀ i ∈ Z, ∀ a, γ * N ≤ #((W i a).biUnion id)) →
    Q N ℓ c Γ R0 := by
 unfold AQ at hA
 set τ₀ : ℝ := (γ / 4) ^ 23 / 1280 with hτ₀
 have hτ₀0 : 0 < τ₀ := by positivity
 set τ : ℝ := min (τ₀ / 2) 1 with hτ
 have hτ0 : 0 < τ := lt_min (by positivity) one_pos
 have hτ1 : τ ≤ 1 := min_le_right _ _
 have hττ : τ ≤ τ₀ / 2 := min_le_left _ _
 obtain ⟨εm, hεm, hg⟩ := hA ℓ hℓ δ₁ τ hδ₁ hδℓ hτ0 hτ1
 set ε : ℝ := min ((γ / 4) ^ 21 / 1764) (min (3 * εm / 64) (min (τ₀ / 2) (1 / 2))) with hε
 have hε0 : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
 have hεs : 882 * ε ≤ (γ / 4) ^ 21 / 2 := by
  have := min_le_left ((γ / 4) ^ 21 / 1764) (min (3 * εm / 64) (min (τ₀ / 2) (1 / 2)))
  rw [← hε] at this; linarith
 have hεm4 : 64 * ε / 3 ≤ εm := by
  have := (min_le_right _ _).trans (min_le_left _ _) |>.trans_eq' hε.symm
  linarith [show ε ≤ 3 * εm / 64 from (le_of_eq hε).trans ((min_le_right _ _).trans (min_le_left _ _))]
 have hετ : ε ≤ τ₀ / 2 := (le_of_eq hε).trans
  (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
 have hε12 : ε ≤ 1 / 2 := (le_of_eq hε).trans
  (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
 obtain ⟨η, hη, C₀, hIIa⟩ := caseIIa_parts γ α ε s hγ hγ1 hα hε0 (by linarith) hεs
 set η' : ℝ := min η 1 with hη'
 have hη'0 : 0 < η' := lt_min hη one_pos
 have hη'1 : η' ≤ 1 := min_le_right _ _
 have hη'η : η' ≤ η := min_le_left _ _
 obtain ⟨c₁, hc₁, hgc⟩ := hg η' hη'0 hη'1
 refine ⟨ε, hε0, η', hη'0, hη'1, C₀, c₁, hc₁, ?_⟩
 intro c hc hcc C' C hC' hC1
 obtain ⟨N₁, hN₁⟩ := hIIa C' C hC'
 obtain ⟨N₂, hN₂⟩ := hgc c hc hcc
 set cc : ℝ := ((C * C : ℕ) : ℝ) with hcc'
 have hcc1 : (1 : ℝ) ≤ cc := by rw [hcc']; exact_mod_cast Nat.mul_pos hC1 hC1
 have hcc0 : 0 < cc := by linarith
 set K₁ : ℝ := ε ^ 4 * τ₀ * η' ^ 2 / (4 * cc ^ 2) with hK₁
 have hK₁0 : 0 < K₁ := by positivity
 obtain ⟨n5, hn5⟩ := DPHost.ev_pow (1 / 2) (3 / K₁ + 16 + 1 / η') (by norm_num)
 refine ⟨max (max N₁ N₂) (max n5 16), ?_⟩
 intro N hN z nn b hz hbd hbC pt hpt0 hpt1 hp''1 hp''2
 have hNN₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
 have hNN₂ : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
 have hNn5 : n5 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
 have hN16 : 16 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
 have hNR : (16 : ℝ) ≤ N := by exact_mod_cast hN16
 have hN0 : (0 : ℝ) < N := by linarith
 have hN1 : (1 : ℝ) ≤ N := by linarith
 set p'' : ℝ := 1 - (1 - pt) ^ z with hp''
 have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz
 have hp''0 : 0 < p'' := lt_of_lt_of_le (by positivity) hp''1
 have hp''half : p'' ≤ 1 / 2 := by
  refine hp''2.trans ?_
  have h1 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
   rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2 : (16 : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
   Real.rpow_le_rpow (by norm_num) hNR (by norm_num)
  rw [Real.rpow_neg hN0.le, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (h1 ▸ h2)
 obtain ⟨hzp1, hzp2⟩ := pz_half pt z hpt0.le hpt1.le hp''half
 have hpN : (N : ℝ) ^ (1 / 2 : ℝ) ≤ p'' * N := by
  have h1 : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ p'' :=
   (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans hp''1
  have h2 := mul_le_mul_of_nonneg_right h1 hN0.le
  have h3 : (N : ℝ) ^ (-(1 / 2 : ℝ)) * N = (N : ℝ) ^ (1 / 2 : ℝ) := by
   nth_rewrite 2 [← Real.rpow_one (N : ℝ)]
   rw [← Real.rpow_add hN0]; norm_num
  linarith
 have hptN : 3 / K₁ + 16 + 1 / η' ≤ p'' * N := ((hn5 N hNn5).1).trans hpN
 set pG : ℝ := 1 - (1 - pt) ^ (C * C) with hpG
 have hcne : C * C ≠ 0 := (Nat.mul_pos hC1 hC1).ne'
 have hpGpt : pt ≤ pG := by
  have := pow_le_of_le_one (by linarith : (0 : ℝ) ≤ 1 - pt) (by linarith) hcne
  rw [hpG]; linarith
 have hpGc : pG ≤ cc * pt := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -pt by linarith) (C * C)
  rw [hpG, hcc']
  have e : (1 : ℝ) + -pt = 1 - pt := by ring
  rw [e] at h
  push_cast at h ⊢
  linarith
 have hpG0 : 0 < pG := lt_of_lt_of_le hpt0 hpGpt
 obtain ⟨BadH, hBadH, hBadP⟩ := hN₂ N p'' hNN₂ hp''1 hp''2
 set Ed : Finset (Sym2 (Fin N) × Fin z) := Epairs N ×ˢ (univ : Finset (Fin z)) with hEd
 set BadH' := BadH.filter (fun S => S ⊆ Epairs N) with hBadH'
 set BadAll := Ed.powerset.filter (fun T => T.image Prod.fst ∈ BadH') with hBadAll
 have hcoin := coin_law (κ := Fin z) (Epairs N) pt BadH' (fun S hS => mem_powerset.mpr (mem_filter.mp hS).2)
 rw [Fintype.card_fin] at hcoin
 have hBadAllw : ∑ T ∈ BadAll, wt Ed pt T ≤ 1 / 100 := by
  rw [hBadAll, hEd, hcoin]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
   wt_nonneg hp''0.le (by linarith) S) hBadH
 set U := (Eall nn).biUnion (coinE nn b) with hU
 have hUEd : U ⊆ Ed := by
  intro q hq
  obtain ⟨x, hx, hqx⟩ := mem_biUnion.mp hq
  obtain ⟨uv, huv, rfl⟩ := mem_image.mp hqx
  obtain ⟨h1, h2⟩ := mem_product.mp huv
  have hlt := lt_of_mem_Eall nn hx
  have hne : uv.1 ≠ uv.2 := by
   intro h
   exact Finset.disjoint_left.mp (hbd x.1 x.2.1 x.2.2 hlt.ne) h1 (h ▸ h2)
  refine mem_product.mpr ⟨mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨mem_univ _, mem_univ _⟩, ?_⟩,
   mem_univ _⟩
  rw [Sym2.mk_isDiag_iff]; exact hne
 have hBadUw := ext_good Ed U hUEd hpt0.le hpt1.le BadAll
 set BadU := U.powerset.filter (fun T => ∀ T' ∈ Ed.powerset, T' ∩ U = T → T' ∈ BadAll) with hBadU
 have hBUw : ∑ T ∈ BadU, wt U pt T ≤ 1 / 100 := by
  rw [hBadU]; convert hBadUw.trans hBadAllw
  all_goals rfl
 refine ⟨BadU, hBUw, ?_⟩
 intro 𝒮 h𝒮 hcond h519 hblow hmult hOv Γ R0 hΓ hR0 Rd Bl hRB R hR hTree Z hZ W hW1 hW2 hW3 hW4
 have hcover : ∀ u v, (Atot nn b 𝒮).Adj u v → Rd.Adj u v ∨ Bl.Adj u v := by
  intro u v huv
  have hG := hΓ huv
  rcases hRB with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    by_cases h : R0.Adj u v
    · exact Or.inl h
    · exact Or.inr (by rw [SimpleGraph.sdiff_adj]; exact ⟨hG, h⟩)
  · rw [h1, h2]
    by_cases h : R0.Adj u v
    · exact Or.inr h
    · exact Or.inl (by rw [SimpleGraph.sdiff_adj]; exact ⟨hG, h⟩)
 have hεη : ε * (η' * N) ≤ η * N := by
  have h1 : η' * N ≤ η * N := mul_le_mul_of_nonneg_right hη'η hN0.le
  have h2 : ε * (η' * N) ≤ 1 * (η' * N) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith
 have h519' : ∀ X Y : Finset (Fin N), η * N ≤ #X → η * N ≤ #Y →
   (#((Atot nn b 𝒮).interedges X Y) : ℝ) ≤ 4 * (z * pG) * #X * #Y :=
  fun X Y hX hY => h519 X Y (hεη.trans hX) (hεη.trans hY)
 have hblow' : ∀ i, ∀ U ⊆ univ.biUnion (b i), ∀ U' ⊆ univ.biUnion (b i), γ / 8 * (η * N) ≤ #U →
   γ / 8 * (η * N) ≤ #U' → pG * (((#U : ℝ) - C) * #U') / 4 < ∑ e ∈ slice nn 𝒮 i, bw (b i) U U' e := by
  intro i U hU U' hU' h1 h2
  have h3 : γ / 8 * (η' * N) ≤ γ / 8 * (η * N) :=
   mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη'η hN0.le) (by positivity)
  exact hblow i U hU U' hU' (h3.trans h1) (h3.trans h2)
 obtain ⟨V, m, hVm, hm, hVreg⟩ := hN₁ N hNN₁ z nn b 𝒮 pG hpG0 (by omega) hbd h519' hblow' hmult Rd Bl
  hcover R hR Z hZ W hW1 hW2 hW3 hW4
 have hmη' : η' * N ≤ m := (mul_le_mul_of_nonneg_right hη'η hN0.le).trans hm
 have hm1 : 1 ≤ m := by
  have h1 : 1 / η' ≤ (N : ℝ) := by
   have : p'' * N ≤ N := by nlinarith
   have : 0 ≤ 3 / K₁ := by positivity
   linarith
  rw [div_le_iff₀ hη'0] at h1
  have : (1 : ℝ) ≤ m := by linarith
  exact_mod_cast this
 have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
 have hnum : 882 * 4 ^ N * Real.exp (-(2 * (ε / 2) ^ 2 * (pt / pG) ^ 2 *
   (τ₀ / 2 * (z * pG) * (ε * m * (ε * m))) / cc)) ≤ 1 / 4 := by
  set E : ℝ := 2 * (ε / 2) ^ 2 * (pt / pG) ^ 2 * (τ₀ / 2 * (z * pG) * (ε * m * (ε * m))) / cc with hE
  have hpGne : pG ≠ 0 := hpG0.ne'
  have hccne : cc ≠ 0 := hcc0.ne'
  have e1 : E = ε ^ 2 * τ₀ * z * (ε * m * (ε * m)) / (4 * cc) * (pt ^ 2 / pG) := by
   rw [hE]; field_simp; ring
  have e2 : pt / cc ≤ pt ^ 2 / pG := by
   rw [div_le_div_iff₀ hcc0 hpG0]
   have := mul_le_mul_of_nonneg_left hpGc hpt0.le
   nlinarith
  have hmm : η' * N * (η' * N) ≤ (m : ℝ) * m := mul_le_mul hmη' hmη' (by positivity) (by positivity)
  have hE1 : K₁ * (p'' * N) * N ≤ E := by
   rw [e1]
   have h1 : ε ^ 2 * τ₀ * z * (ε * (η' * N) * (ε * (η' * N))) / (4 * cc) * (pt / cc) ≤
     ε ^ 2 * τ₀ * z * (ε * m * (ε * m)) / (4 * cc) * (pt ^ 2 / pG) := by
    refine mul_le_mul ?_ e2 (by positivity) (by positivity)
    refine (div_le_div_iff_of_pos_right (by positivity)).mpr ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left hmm (sq_nonneg ε)
    linarith
   refine le_trans ?_ h1
   have hz' : p'' ≤ z * pt := hzp2
   have e3 : ε ^ 2 * τ₀ * z * (ε * (η' * N) * (ε * (η' * N))) / (4 * cc) * (pt / cc) =
     K₁ * (z * pt * N) * N := by rw [hK₁]; field_simp
   rw [e3]
   have := mul_le_mul_of_nonneg_right hz' hN0.le
   have h4 : K₁ * (p'' * N) ≤ K₁ * (z * pt * N) := mul_le_mul_of_nonneg_left this hK₁0.le
   exact mul_le_mul_of_nonneg_right h4 hN0.le
  have hE2 : 2 * (N : ℝ) + 9 ≤ E := by
   have h1 : 3 ≤ K₁ * (p'' * N) := by
    have h2 : 3 / K₁ ≤ p'' * N := by
     have : (0 : ℝ) ≤ 1 / η' := by positivity
     linarith
    rw [div_le_iff₀ hK₁0] at h2; linarith
   have h3 : 3 * (N : ℝ) ≤ K₁ * (p'' * N) * N := mul_le_mul_of_nonneg_right h1 hN0.le
   linarith
  have h4 := four_pow_le N
  have h5 : Real.exp (-E) ≤ Real.exp (-(2 * N + 9)) := Real.exp_le_exp.mpr (by linarith)
  have h6 : Real.exp (-(2 * (N : ℝ) + 9)) * Real.exp (2 * N) * Real.exp 9 = 1 := by
   rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h7 := exp9
  calc 882 * 4 ^ N * Real.exp (-E) ≤ 882 * Real.exp (2 * N) * Real.exp (-(2 * N + 9)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h4 (by norm_num)) h5 (Real.exp_pos _).le
          (by positivity)
    _ ≤ 1 / 4 := by
        have ha : 0 < Real.exp (2 * (N : ℝ)) * Real.exp (-(2 * N + 9)) := by positivity
        have := mul_le_mul_of_nonneg_left h7 ha.le
        have e : Real.exp (2 * (N : ℝ)) * Real.exp (-(2 * N + 9)) * Real.exp 9 = 1 := by
          rw [← h6]; ring
        linarith
 have hup : ∀ X Y : Finset (Fin N), ε * m ≤ #X → ε * m ≤ #Y →
   (#((Atot nn b 𝒮).interedges X Y) : ℝ) ≤ 4 * (z * pG) * #X * #Y := by
  intro X Y hX hY
  have h1 : ε * (η' * N) ≤ ε * m := mul_le_mul_of_nonneg_left hmη' hε0.le
  exact h519 X Y (h1.trans hX) (h1.trans hY)
 have hOvs : 3 * (ovl nn b 𝒮 : ℝ) ≤ ε / 2 * (pt / pG) * (τ₀ / 2 * (z * pG) * (ε * m * (ε * m))) := by
  refine hOv.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : ε * (η' * N) ≤ ε * m := mul_le_mul_of_nonneg_left hmη' hε0.le
  exact mul_le_mul h1 h1 (by positivity) (by positivity)
 obtain ⟨T, hTF, hTB, hTreg⟩ := transfer_IIa nn b hbd C hC1 hbC 𝒮 h𝒮 hpt0 hpt1 hz BadU hcond Rd V m
  (fun i j hij => (hVreg i j hij).1) (fun i => (hVm i).1) hm1 hε0 hετ (by linarith) (by positivity)
  (by linarith) (fun i j hij => (hVreg i j hij).2) hup hOvs hnum
 have hTU : T ∈ U.powerset := by
  unfold Full at hTF
  exact ((@Finset.mem_filter _ _ (_) _ _).mp hTF).1
 have hext : ∃ T' ∈ Ed.powerset, T' ∩ U = T ∧ T' ∉ BadAll := by
  by_contra hne
  push_neg at hne
  exact hTB (mem_filter.mpr ⟨hTU, fun T' hT' he => hne T' hT' he⟩)
 obtain ⟨T', hT'E, hT'U, hT'B⟩ := hext
 set S := T'.image Prod.fst with hS
 have hSE : S ⊆ Epairs N := by
  intro e he
  obtain ⟨q, hq, rfl⟩ := mem_image.mp he
  exact (mem_product.mp (mem_powerset.mp hT'E hq)).1
 have hSB : S ∉ BadH := by
  intro h
  exact hT'B (mem_filter.mpr ⟨hT'E, mem_filter.mpr ⟨h, hSE⟩⟩)
 set Rs := ((𝒮.biUnion (coinE nn b)).image Prod.fst).filter (fun e => e ∈ Rd.edgeSet) with hRs
 set F := gS (T.image Prod.fst ∩ Rs) with hF
 have hFS : F ≤ gS S := by
  intro u v huv
  rw [hF, SimpleGraph.fromEdgeSet_adj] at huv
  rw [SimpleGraph.fromEdgeSet_adj]
  refine ⟨mem_coe.mpr ?_, huv.2⟩
  have h1 := (mem_inter.mp (mem_coe.mp huv.1)).1
  obtain ⟨q, hq, hqe⟩ := mem_image.mp h1
  rw [← hT'U] at hq
  exact mem_image.mpr ⟨q, (mem_inter.mp hq).1, hqe⟩
 have hFR : F ≤ Rd := by
  intro u v huv
  rw [hF, SimpleGraph.fromEdgeSet_adj] at huv
  have := (mem_filter.mp (mem_inter.mp (mem_coe.mp huv.1)).2).2
  exact (SimpleGraph.mem_edgeSet _).mp this
 have hCR : Rd = R0 ∨ Rd = Γ \ R0 := by
  rcases hRB with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h
 refine hBadP S (mem_powerset.mpr hSE) hSB Γ R0 Rd F hCR hFS hFR V m (fun i j hij => (hVreg i j hij).1)
  (fun i => (hVm i).1) hmη' (64 * ε / 3) (by positivity) hεm4 (fun i j hij => ⟨?_, ?_⟩) ?_
 · have h1 := (hTreg i j hij).1
   have h2 := reg_rescale (p' := p'') h1 (show 4 * ε ≤ 64 * ε / 3 by linarith) (by
    have : 8 / 3 * (z * pt) ≤ 16 / 3 * p'' := by linarith
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * ε)
    linarith)
   convert h2
 · have h2 : τ * p'' ≤ (1 - 2 * (ε / 2)) * (3 / 8 * τ₀) * (8 / 3 * (z * pt)) := by
    have a1 : τ * p'' ≤ τ₀ / 2 * (z * pt) :=
     mul_le_mul hττ hzp2 hp''0.le (by positivity)
    have a2 : τ₀ / 2 * (z * pt) ≤ (1 - 2 * (ε / 2)) * (3 / 8 * τ₀) * (8 / 3 * (z * pt)) := by
     have : (1 - 2 * (ε / 2)) * (3 / 8 * τ₀) * (8 / 3 * (z * pt)) = (1 - ε) * τ₀ * (z * pt) := by ring
     rw [this]
     have : τ₀ / 2 ≤ (1 - ε) * τ₀ := by nlinarith
     exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith
   refine le_trans h2 ?_
   convert (hTreg i j hij).2
   all_goals rfl
 · intro U' hU' hUs
   exact hTree U' (hU'.trans (hVm _).2) hUs
end DPCaseII
namespace DPTree
open Finset DPCaseI DPChernoff
lemma exists_avoid {β : Type*} [DecidableEq β] (E : Finset β) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
  (Bad : Finset (Finset β)) (h : ∑ S ∈ Bad, wt E p S < 1) : ∃ S ∈ E.powerset, S ∉ Bad := by
 by_contra hno
 push_neg at hno
 have hsub : E.powerset ⊆ Bad := fun S hS => hno S hS
 have := sum_le_sum_of_subset_of_nonneg (f := fun S => wt E p S) hsub
  (fun S _ _ => wt_nonneg hp0 hp1 S)
 rw [total_wt] at this
 linarith
end DPTree
namespace DPAffine
open Finset
theorem steiner_fin (q d : ℕ) [Fact q.Prime] : ∃ 𝔅 : Finset (Finset (Fin (q ^ d))),
  (∀ B ∈ 𝔅, #B = q) ∧
  (∀ B ∈ 𝔅, ∀ B' ∈ 𝔅, ∀ u v, u ≠ v → u ∈ B → v ∈ B → u ∈ B' → v ∈ B' → B = B') ∧
  (∀ u v, u ≠ v → ∃ B ∈ 𝔅, u ∈ B ∧ v ∈ B) := by
 classical
 let e : (Fin d → ZMod q) ≃ Fin (q ^ d) := Fintype.equivFinOfCardEq card_points
 refine ⟨(blocks q d).image (fun B => B.map e.toEmbedding), ?_, ?_, ?_⟩
 · intro B hB
   obtain ⟨B₀, hB₀, rfl⟩ := mem_image.mp hB
   rw [card_map]; exact card_block hB₀
 · intro B hB B' hB' u v huv hu hv hu' hv'
   obtain ⟨B₀, hB₀, rfl⟩ := mem_image.mp hB
   obtain ⟨B₁, hB₁, rfl⟩ := mem_image.mp hB'
   obtain ⟨x, hx, rfl⟩ := mem_map.mp hu
   obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
   have hx' := (mem_map' _).mp hu'
   have hy' := (mem_map' _).mp hv'
   have hxy : x ≠ y := fun h => huv (by rw [h])
   have hst := steiner hxy
   rw [hst.2.2.2 B₀ hB₀ hx hy, hst.2.2.2 B₁ hB₁ hx' hy']
 · intro u v huv
   have hxy : e.symm u ≠ e.symm v := fun h => huv (e.symm.injective h)
   have hst := steiner hxy
   refine ⟨(line (e.symm u) (e.symm v)).map e.toEmbedding, mem_image.mpr ⟨_, hst.1, rfl⟩,
    mem_map.mpr ⟨e.symm u, hst.2.1, by simp⟩, mem_map.mpr ⟨e.symm v, hst.2.2.1, by simp⟩⟩
end DPAffine
namespace DPFinal
open Finset DPCaseI
end DPFinal
namespace DPFinal
open Finset DPChernoff
lemma size_markov {β : Type*} [DecidableEq β] (U : Finset β) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
  (hU : 0 < #U) :
  ∑ S ∈ U.powerset.filter (fun S => 4 * (p * #U) ≤ (#S : ℝ)), wt U p S ≤ 1 / 4 := by
 have hU' : (0 : ℝ) < #U := by exact_mod_cast hU
 have h := DPNibble.markov_wt U hp0.le hp1 (fun S => (#S : ℝ)) (fun S => Nat.cast_nonneg _)
  (4 * (p * #U)) (by positivity)
 have he := DPCouple.exp_card U U subset_rfl p
 have hE : ∑ S ∈ U.powerset, wt U p S * (#S : ℝ) = p * #U := by
  rw [← he]
  refine sum_congr rfl fun S hS => ?_
  rw [inter_eq_left.mpr (mem_powerset.mp hS)]
 rw [hE] at h
 refine h.trans (le_of_eq ?_)
 field_simp <;> ring
end DPFinal
namespace DPFinal
open Finset DPChernoff
open Classical in
theorem eblk_union {N C : ℕ} (𝔅 : Finset (Finset (Fin N)))
  (hst : ∀ B ∈ 𝔅, ∀ B' ∈ 𝔅, ∀ u v, u ≠ v → u ∈ B → v ∈ B → u ∈ B' → v ∈ B' → B = B')
  (hcov : ∀ u v, u ≠ v → ∃ B ∈ 𝔅, u ∈ B ∧ v ∈ B) (hC : 0 < C) (hBC : ∀ B ∈ 𝔅, #B ≤ C)
  {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ : 0 ≤ θ) :
  ∑ 𝒮 ∈ 𝔅.powerset.filter (fun 𝒮 => ∃ U W : Finset (Fin N), Disjoint U W ∧ θ ≤ #U ∧ θ ≤ #W ∧
    (1 + 1 / 2) * p * (#U * #W) < #(DPWeighted.eBlk 𝒮 U W)), wt 𝔅 p 𝒮 ≤
   4 ^ N * Real.exp (-(p * (θ * θ) / (24 * (C * C)))) := by
 have hw : ∀ S, 0 ≤ wt 𝔅 p S := wt_nonneg hp0 hp1
 set 𝒰 := (univ : Finset (Finset (Fin N) × Finset (Fin N))).filter fun q =>
  Disjoint q.1 q.2 ∧ θ ≤ #q.1 ∧ θ ≤ #q.2
 have hsub : 𝔅.powerset.filter (fun 𝒮 => ∃ U W : Finset (Fin N), Disjoint U W ∧ θ ≤ #U ∧ θ ≤ #W ∧
    (1 + 1 / 2) * p * (#U * #W) < #(DPWeighted.eBlk 𝒮 U W)) ⊆
   𝒰.biUnion fun q => 𝔅.powerset.filter (fun 𝒮 =>
    (1 + 1 / 2) * (p * (#q.1 * #q.2)) ≤ (#(DPWeighted.eBlk 𝒮 q.1 q.2) : ℝ)) := by
  intro S hS
  obtain ⟨h1, U, W, hd, hU, hW, hlt⟩ := mem_filter.mp hS
  refine mem_biUnion.mpr ⟨(U, W), mem_filter.mpr ⟨mem_univ _, hd, hU, hW⟩, mem_filter.mpr ⟨h1, ?_⟩⟩
  linarith
 refine (sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => hw S).trans ?_
 refine (sum_biUnion_le' 𝒰 _ (wt 𝔅 p) hw).trans ?_
 have hterm : ∀ q ∈ 𝒰, ∑ S ∈ 𝔅.powerset.filter (fun 𝒮 =>
   (1 + 1 / 2) * (p * (#q.1 * #q.2)) ≤ (#(DPWeighted.eBlk 𝒮 q.1 q.2) : ℝ)), wt 𝔅 p S ≤
   Real.exp (-(p * (θ * θ) / (24 * (C * C)))) := by
  intro q hq
  obtain ⟨-, hd, h1, h2⟩ := mem_filter.mp hq
  refine (DPWeighted.blk_upper 𝔅 hst hcov C hC hBC q.1 q.2 hd hp0 hp1
   (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) _ le_rfl).trans ?_
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  have hUW : θ * θ ≤ (#q.1 : ℝ) * #q.2 := mul_le_mul h1 h2 hθ (by positivity)
  have hC' : (0 : ℝ) < C * C := by positivity
  have hpp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUW hp0) hC'.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith
 refine (sum_le_sum hterm).trans ?_
 rw [sum_const, nsmul_eq_mul]
 refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
 have h1 : #𝒰 ≤ #(univ : Finset (Finset (Fin N) × Finset (Fin N))) := card_le_card (filter_subset _ _)
 rw [card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, ← mul_pow] at h1
 norm_num at h1
 exact_mod_cast h1
end DPFinal
namespace DPFinal
open Finset DPChernoff
open Classical in
theorem pick_IIb {N C : ℕ} (hC : 0 < C) (𝔅 : Finset (Finset (Fin N))) (hBC : ∀ B ∈ 𝔅, #B = C)
  (hst : ∀ B ∈ 𝔅, ∀ B' ∈ 𝔅, ∀ u v, u ≠ v → u ∈ B → v ∈ B → u ∈ B' → v ∈ B' → B = B')
  (hcov : ∀ u v, u ≠ v → ∃ B ∈ 𝔅, u ∈ B ∧ v ∈ B) (h𝔅 : 0 < #𝔅)
  {pt pb : ℝ} (hpt0 : 0 ≤ pt) (hpt1 : pt ≤ 1) (hpb0 : 0 < pb) (hpb1 : pb ≤ 1)
  (BadH : Finset (Finset (Sym2 (Fin N)))) (hBadH : ∑ S ∈ BadH, wt (DPUpper.Epairs N) pt S ≤ 1 / 100)
  (P Q : Finset (Finset (Fin N)) → Prop)
  (hP : ∑ 𝒮 ∈ 𝔅.powerset.filter (fun 𝒮 => ¬ P 𝒮), wt 𝔅 pb 𝒮 ≤ 1 / 10)
  (hQ : ∑ 𝒮 ∈ 𝔅.powerset.filter (fun 𝒮 => ¬ Q 𝒮), wt 𝔅 pb 𝒮 ≤ 1 / 10)
  (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : 4 ^ N * Real.exp (-(pb * (θ * θ) / (24 * (C * C)))) ≤ 1 / 10) :
  ∃ 𝒮 ⊆ 𝔅, P 𝒮 ∧ Q 𝒮 ∧
   ∑ T ∈ (DPCouple.Full 𝔅 DPCaseII.bE 𝒮).filter (· ∈ BadH), wt (𝔅.biUnion DPCaseII.bE) pt T ≤
    1 / 10 * wt 𝔅 pb 𝒮 ∧
   (∀ U W : Finset (Fin N), Disjoint U W → θ ≤ #U → θ ≤ #W →
    (#(DPWeighted.eBlk 𝒮 U W) : ℝ) ≤ (1 + 1 / 2) * pb * (#U * #W)) ∧
   (#𝒮 : ℝ) ≤ 4 * (pb * #𝔅) := by
 have hw : ∀ S, 0 ≤ wt 𝔅 pb S := wt_nonneg hpb0.le hpb1
 set A₁ := 𝔅.powerset.filter (fun 𝒮 => ¬ P 𝒮) with hA₁
 set A₂ := 𝔅.powerset.filter (fun 𝒮 => 1 / 10 * wt 𝔅 pb 𝒮 <
  ∑ T ∈ (DPCouple.Full 𝔅 DPCaseII.bE 𝒮).filter (· ∈ BadH), wt (𝔅.biUnion DPCaseII.bE) pt T) with hA₂
 set A₃ := 𝔅.powerset.filter (fun 𝒮 => ∃ U W : Finset (Fin N), Disjoint U W ∧ θ ≤ #U ∧ θ ≤ #W ∧
  (1 + 1 / 2) * pb * (#U * #W) < #(DPWeighted.eBlk 𝒮 U W)) with hA₃
 set A₄ := 𝔅.powerset.filter (fun 𝒮 => 4 * (pb * #𝔅) ≤ (#𝒮 : ℝ)) with hA₄
 set A₅ := 𝔅.powerset.filter (fun 𝒮 => ¬ Q 𝒮) with hA₅
 have h₂ : ∑ 𝒮 ∈ A₂, wt 𝔅 pb 𝒮 ≤ 1 / 10 := by
  have hcm := DPCouple.cond_markov 𝔅 DPCaseII.bE (pb := pb) hpt0 hpt1 BadH
   (q' := 1 / 10) (by norm_num)
  have he : ∑ T ∈ BadH, wt (𝔅.biUnion DPCaseII.bE) pt T ≤ 1 / 100 := by
   rw [DPCaseII.biUnion_bE 𝔅 hcov]; exact hBadH
  refine (le_of_eq ?_).trans (hcm.trans ?_)
  · rfl
  · rw [div_le_iff₀ (by norm_num)]; linarith
 have h₃ : ∑ 𝒮 ∈ A₃, wt 𝔅 pb 𝒮 ≤ 1 / 10 :=
  (eblk_union 𝔅 hst hcov hC (fun B hB => (hBC B hB).le) hpb0.le hpb1 hθ0).trans hθ
 have h₄ : ∑ 𝒮 ∈ A₄, wt 𝔅 pb 𝒮 ≤ 1 / 4 := size_markov 𝔅 hpb0 hpb1 h𝔅
 have hu : ∀ X Y : Finset (Finset (Finset (Fin N))),
   ∑ 𝒮 ∈ X ∪ Y, wt 𝔅 pb 𝒮 ≤ ∑ 𝒮 ∈ X, wt 𝔅 pb 𝒮 + ∑ 𝒮 ∈ Y, wt 𝔅 pb 𝒮 :=
  fun X Y => DPTree.sum_union_le_of_nonneg X Y _ hw
 obtain ⟨𝒮, h𝒮, hno⟩ := DPTree.exists_avoid 𝔅 hpb0.le hpb1 (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅) (by
  have := hu (A₁ ∪ A₂ ∪ A₃ ∪ A₄) A₅
  have := hu (A₁ ∪ A₂ ∪ A₃) A₄
  have := hu (A₁ ∪ A₂) A₃
  have := hu A₁ A₂
  linarith)
 have n₁ : 𝒮 ∉ A₁ := fun h => hno (mem_union_left _ (mem_union_left _ (mem_union_left _
  (mem_union_left _ h))))
 have n₂ : 𝒮 ∉ A₂ := fun h => hno (mem_union_left _ (mem_union_left _ (mem_union_left _
  (mem_union_right _ h))))
 have n₃ : 𝒮 ∉ A₃ := fun h => hno (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
 have n₄ : 𝒮 ∉ A₄ := fun h => hno (mem_union_left _ (mem_union_right _ h))
 have n₅ : 𝒮 ∉ A₅ := fun h => hno (mem_union_right _ h)
 refine ⟨𝒮, mem_powerset.mp h𝒮, ?_, ?_, ?_, ?_, ?_⟩
 · by_contra h; exact n₁ (mem_filter.mpr ⟨h𝒮, h⟩)
 · by_contra h; exact n₅ (mem_filter.mpr ⟨h𝒮, h⟩)
 · by_contra h; exact n₂ (mem_filter.mpr ⟨h𝒮, not_le.mp h⟩)
 · intro U W hUW hU hW
   by_contra h
   exact n₃ (mem_filter.mpr ⟨h𝒮, U, W, hUW, hU, hW, not_le.mp h⟩)
 · by_contra h; exact n₄ (mem_filter.mpr ⟨h𝒮, (not_le.mp h).le⟩)
end DPFinal
namespace DPFinal
open Finset DPChernoff DPBlow
open Classical in
theorem pick_IIa {N z C : ℕ} (nn : Fin z → ℕ) (b : ∀ i, Fin (nn i) → Finset (Fin N))
  (hbd : ∀ i, ∀ a c, a ≠ c → Disjoint (b i a) (b i c)) (hbC : ∀ i a, #(b i a) = C) (hC : 0 < C)
  (hz : 0 < z) (hE : 0 < #(Eall nn))
  {pt pG : ℝ} (hpt0 : 0 ≤ pt) (hpt1 : pt ≤ 1) (hpG0 : 0 < pG) (hpG1 : pG ≤ 1) (hzp : z * pG ≤ 1)
  (BadU : Finset (Finset (Sym2 (Fin N) × Fin z)))
  (hBadU : ∑ T ∈ BadU, wt ((Eall nn).biUnion (coinE nn b)) pt T ≤ 1 / 100)
  (m₀ : ℝ) (hm₀ : 0 ≤ m₀)
  (h519 : 4 ^ N * Real.exp (-(z * pG * m₀ ^ 2 / (C : ℝ) ^ 2)) ≤ 1 / 10)
  (θ : ℝ) (hθ : (C : ℝ) ≤ θ)
  (hblow : z * (4 ^ N * Real.exp (-(pG * (θ * (θ - C)) / (4 * (2 * (C : ℝ) ^ 2))))) ≤ 1 / 10)
  (h520 : (N : ℝ) ^ 2 * (Real.exp 1 * (z * pG) ^ 6) ≤ 1 / 10)
  (τ : ℝ) (hτ : 0 < τ) (hovl : pG ^ 2 * ((N : ℝ) ^ 2 * (z : ℝ) ^ 2) / τ ≤ 1 / 10) :
  ∃ 𝒮 ⊆ Eall nn,
   ∑ T ∈ (DPCouple.Full (Eall nn) (coinE nn b) 𝒮).filter (· ∈ BadU),
    wt ((Eall nn).biUnion (coinE nn b)) pt T ≤ 1 / 10 * wt (Eall nn) pG 𝒮 ∧
   (∀ X Y : Finset (Fin N), m₀ ≤ #X → m₀ ≤ #Y →
    (#((Atot nn b 𝒮).interedges X Y) : ℝ) ≤ 4 * (z * pG) * #X * #Y) ∧
   (∀ i, ∀ U ⊆ univ.biUnion (b i), ∀ U' ⊆ univ.biUnion (b i), θ ≤ #U → θ ≤ #U' →
    pG * (((#U : ℝ) - C) * #U') / 4 < ∑ e ∈ slice nn 𝒮 i, bw (b i) U U' e) ∧
   (∀ u v, #(univ.filter fun i => (DP522.Agr (b i) (slice nn 𝒮 i)).Adj u v) ≤ 5) ∧
   (ovl nn b 𝒮 : ℝ) < τ ∧
   (#𝒮 : ℝ) ≤ 4 * (pG * #(Eall nn)) := by
 have hw : ∀ S, 0 ≤ wt (Eall nn) pG S := wt_nonneg hpG0.le hpG1
 have hzR : (z : ℝ) = Fintype.card (Fin z) := by rw [Fintype.card_fin]
 have hNR : (N : ℝ) = Fintype.card (Fin N) := by rw [Fintype.card_fin]
 set A₁ := (Eall nn).powerset.filter (fun 𝒮 => 1 / 10 * wt (Eall nn) pG 𝒮 <
  ∑ T ∈ (DPCouple.Full (Eall nn) (coinE nn b) 𝒮).filter (· ∈ BadU),
   wt ((Eall nn).biUnion (coinE nn b)) pt T) with hA₁
 set A₂ := (Eall nn).powerset.filter (fun S => ∃ X Y : Finset (Fin N), m₀ ≤ #X ∧ m₀ ≤ #Y ∧
  4 * (Fintype.card (Fin z) * pG) * #X * #Y ≤ (#((Atot nn b S).interedges X Y) : ℝ)) with hA₂
 set T : (i : Fin z) → Finset (Finset (Fin (nn i) × Fin (nn i))) := fun i =>
  (Pr (nn i)).powerset.filter (fun S => ∃ U ⊆ univ.biUnion (b i), ∃ U' ⊆ univ.biUnion (b i),
   θ ≤ #U ∧ θ ≤ #U' ∧ ∑ e ∈ S, bw (b i) U U' e ≤ pG * (((#U : ℝ) - C) * #U') / 4) with hT
 set A₃ := (univ : Finset (Fin z)).biUnion fun i =>
  (Eall nn).powerset.filter (fun S => slice nn S i ∈ T i) with hA₃
 set A₄ := (Eall nn).powerset.filter (fun S => ∃ u v : Fin N, 6 ≤
  #(univ.filter fun i => (DP522.Agr (b i) (slice nn S i)).Adj u v)) with hA₄
 set A₅ := (Eall nn).powerset.filter (fun S => τ ≤ (ovl nn b S : ℝ)) with hA₅
 set A₆ := (Eall nn).powerset.filter (fun S => 4 * (pG * #(Eall nn)) ≤ (#S : ℝ)) with hA₆
 have h₁ : ∑ 𝒮 ∈ A₁, wt (Eall nn) pG 𝒮 ≤ 1 / 10 := by
  have hcm := DPCouple.cond_markov (Eall nn) (coinE nn b) (pb := pG) hpt0 hpt1 BadU
   (q' := 1 / 10) (by norm_num)
  refine hcm.trans ?_
  rw [div_le_iff₀ (by norm_num)]; linarith
 have h₂ : ∑ 𝒮 ∈ A₂, wt (Eall nn) pG 𝒮 ≤ 1 / 10 := by
  refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl))
   ((lemma519 nn b hbd C hC (fun i a => (hbC i a).le) hpG0.le hpG1 hm₀).trans ?_)
  · ext x; simp only [hA₂, mem_filter]
  rw [Fintype.card_fin, Fintype.card_fin]
  exact h519
 have h₃ : ∑ 𝒮 ∈ A₃, wt (Eall nn) pG 𝒮 ≤ 1 / 10 := by
  refine (sum_biUnion_le' _ _ _ hw).trans ?_
  have hterm : ∀ i ∈ (univ : Finset (Fin z)),
    ∑ S ∈ (Eall nn).powerset.filter (fun S => slice nn S i ∈ T i), wt (Eall nn) pG S ≤
     4 ^ N * Real.exp (-(pG * (θ * (θ - C)) / (4 * (2 * (C : ℝ) ^ 2)))) := by
   intro i _
   rw [slice_marginal nn pG i (T i) (by intro x hx; simp only [hT, mem_filter] at hx; exact hx.1)]
   refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl))
    ((blow_union2 (b i) (hbd i) C hC (fun a => (hbC i a).le) hpG0.le hpG1 hθ).trans ?_)
   · ext x; simp only [hT, mem_filter]
   refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
   have h4 : #(univ.biUnion (b i)) ≤ N := by
    have := card_le_univ (univ.biUnion (b i))
    rwa [Fintype.card_fin] at this
   exact pow_le_pow_right₀ (by norm_num) h4
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact hblow
 have h₄ : ∑ 𝒮 ∈ A₄, wt (Eall nn) pG 𝒮 ≤ 1 / 10 := by
  refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl))
   ((lemma520 nn b hbd hpG0 hpG1 (by rw [Fintype.card_fin]; exact hz)
   (by rw [Fintype.card_fin]; exact hzp)).trans ?_)
  · ext x; simp only [hA₄, mem_filter]
  rw [Fintype.card_fin, Fintype.card_fin]
  exact h520
 have h₅ : ∑ 𝒮 ∈ A₅, wt (Eall nn) pG 𝒮 ≤ 1 / 10 := by
  refine (ovl_markov nn b hbd hpG0.le hpG1 τ hτ).trans ?_
  rw [Fintype.card_fin, Fintype.card_fin]
  exact hovl
 have h₆ : ∑ 𝒮 ∈ A₆, wt (Eall nn) pG 𝒮 ≤ 1 / 4 := size_markov (Eall nn) hpG0 hpG1 hE
 have hu : ∀ X Y : Finset (Finset (Σ i, Fin (nn i) × Fin (nn i))),
   ∑ 𝒮 ∈ X ∪ Y, wt (Eall nn) pG 𝒮 ≤ ∑ 𝒮 ∈ X, wt (Eall nn) pG 𝒮 + ∑ 𝒮 ∈ Y, wt (Eall nn) pG 𝒮 :=
  fun X Y => DPTree.sum_union_le_of_nonneg X Y _ hw
 obtain ⟨𝒮, h𝒮, hno⟩ := DPTree.exists_avoid (Eall nn) hpG0.le hpG1
  (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅ ∪ A₆) (by
   have := hu (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅) A₆
   have := hu (A₁ ∪ A₂ ∪ A₃ ∪ A₄) A₅
   have := hu (A₁ ∪ A₂ ∪ A₃) A₄
   have := hu (A₁ ∪ A₂) A₃
   have := hu A₁ A₂
   linarith)
 have n₁ : 𝒮 ∉ A₁ := fun h => hno (mem_union_left _ (mem_union_left _ (mem_union_left _
  (mem_union_left _ (mem_union_left _ h)))))
 have n₂ : 𝒮 ∉ A₂ := fun h => hno (mem_union_left _ (mem_union_left _ (mem_union_left _
  (mem_union_left _ (mem_union_right _ h)))))
 have n₃ : 𝒮 ∉ A₃ := fun h => hno (mem_union_left _ (mem_union_left _ (mem_union_left _
  (mem_union_right _ h))))
 have n₄ : 𝒮 ∉ A₄ := fun h => hno (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
 have n₅ : 𝒮 ∉ A₅ := fun h => hno (mem_union_left _ (mem_union_right _ h))
 have n₆ : 𝒮 ∉ A₆ := fun h => hno (mem_union_right _ h)
 refine ⟨𝒮, mem_powerset.mp h𝒮, ?_, ?_, ?_, ?_, ?_, ?_⟩
 · by_contra h; exact n₁ (mem_filter.mpr ⟨h𝒮, not_le.mp h⟩)
 · intro X Y hX hY
   by_contra h
   refine n₂ (mem_filter.mpr ⟨h𝒮, X, Y, hX, hY, ?_⟩)
   rw [Fintype.card_fin]
   exact (not_le.mp h).le
 · intro i U hU U' hU' h1 h2
   by_contra h
   refine n₃ (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨h𝒮, ?_⟩⟩)
   simp only [hT, mem_filter]
   exact ⟨mem_powerset.mpr (slice_subset nn 𝒮 i), U, hU, U', hU', h1, h2, not_lt.mp h⟩
 · intro u v
   by_contra h
   exact n₄ (mem_filter.mpr ⟨h𝒮, u, v, by omega⟩)
 · by_contra h; exact n₅ (mem_filter.mpr ⟨h𝒮, not_lt.mp h⟩)
 · by_contra h; exact n₆ (mem_filter.mpr ⟨h𝒮, (not_le.mp h).le⟩)
end DPFinal
namespace DPFinal
open Finset DPBlow
open Classical in
theorem union_host {N z C : ℕ} (S : Finset (Sym2 (Fin N))) (𝒮b : Finset (Finset (Fin N)))
  (hb : ∀ B ∈ 𝒮b, #B = C) (nn : Fin z → ℕ) (b : ∀ i, Fin (nn i) → Finset (Fin N))
  (hbC : ∀ i a, #(b i a) = C) (𝒮a : Finset (Σ i, Fin (nn i) × Fin (nn i))) (h𝒮a : 𝒮a ⊆ Eall nn)
  (ET : Finset (Sym2 (Fin N))) :
  ∃ Γ : SimpleGraph (Fin N),
   (Γ.edgeSet.ncard : ℝ) ≤ #S + #𝒮b * (C * C) + #𝒮a * (C * C) + #ET ∧
   DPKLR.gS S ≤ Γ ∧ DPWeighted.blkG 𝒮b ≤ Γ ∧ Atot nn b 𝒮a ≤ Γ ∧
   (∀ u v, u ≠ v → s(u, v) ∈ ET → Γ.Adj u v) := by
 set Etot : Finset (Sym2 (Fin N)) := S ∪ 𝒮b.biUnion DPCaseII.bE ∪
  (𝒮a.biUnion (coinE nn b)).image Prod.fst ∪ ET with hEtot
 refine ⟨SimpleGraph.fromEdgeSet (Etot : Set (Sym2 (Fin N))), ?_, ?_, ?_, ?_, ?_⟩
 · have h1 : (SimpleGraph.fromEdgeSet (Etot : Set (Sym2 (Fin N)))).edgeSet.ncard ≤ #Etot := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, ← Set.ncard_coe_finset Etot]
    exact Set.ncard_le_ncard Set.sdiff_subset (Etot.finite_toSet)
   have h2 : #(𝒮b.biUnion DPCaseII.bE) ≤ #𝒮b * (C * C) := by
    refine card_biUnion_le_card_mul _ _ _ fun B hB => ?_
    rw [DPCaseII.card_bE, hb B hB]
    exact (Nat.choose_le_pow C 2).trans (by rw [sq]) |>.trans (le_refl _)
   have h3 : #((𝒮a.biUnion (coinE nn b)).image Prod.fst) ≤ #𝒮a * (C * C) := by
    refine card_image_le.trans (card_biUnion_le_card_mul _ _ _ fun x _ => ?_)
    unfold coinE
    refine card_image_le.trans ?_
    rw [card_product, hbC, hbC]
   have h4 : #Etot ≤ #S + #𝒮b * (C * C) + #𝒮a * (C * C) + #ET := by
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ h3)
    exact (card_union_le _ _).trans (Nat.add_le_add_left h2 _)
   have := h1.trans h4
   exact_mod_cast this
 · intro u v huv
   rw [SimpleGraph.fromEdgeSet_adj] at huv ⊢
   exact ⟨mem_union_left _ (mem_union_left _ (mem_union_left _ huv.1)), huv.2⟩
 · intro u v huv
   have hne := (DPWeighted.blkG 𝒮b).ne_of_adj huv
   rw [SimpleGraph.fromEdgeSet_adj]
   refine ⟨mem_union_left _ (mem_union_left _ (mem_union_right _ ?_)), hne⟩
   rcases (SimpleGraph.fromRel_adj _ _ _).mp huv with ⟨-, ⟨B, hB, hu, hv⟩ | ⟨B, hB, hv, hu⟩⟩
   · exact mem_biUnion.mpr ⟨B, hB, DPCaseII.mem_bE.mpr ⟨hu, hv, hne⟩⟩
   · exact mem_biUnion.mpr ⟨B, hB, DPCaseII.mem_bE.mpr ⟨hu, hv, hne⟩⟩
 · intro u v huv
   have hne := (Atot nn b 𝒮a).ne_of_adj huv
   rw [SimpleGraph.fromEdgeSet_adj]
   exact ⟨mem_union_left _ (mem_union_right _ ((mem_Atot_iff nn b 𝒮a h𝒮a hne).mp huv)), hne⟩
 · intro u v huv h
   rw [SimpleGraph.fromEdgeSet_adj]
   exact ⟨mem_union_right _ h, huv⟩
end DPFinal
namespace DPFinal
open Finset DPChernoff DPBlow
lemma card_Eall_le {N z C : ℕ} (nn : Fin z → ℕ) (h : ∀ i, C * nn i ≤ N) :
  #(Eall nn) * (C * C) ≤ z * (N * N) := by
 unfold Eall
 rw [card_sigma, sum_mul]
 have hi : ∀ i, #(Pr (nn i)) * (C * C) ≤ N * N := fun i => by
  have h1 : #(Pr (nn i)) ≤ nn i * nn i := by
   have := card_le_univ (Pr (nn i))
   simpa [Fintype.card_prod, Fintype.card_fin] using this
  calc #(Pr (nn i)) * (C * C) ≤ nn i * nn i * (C * C) := Nat.mul_le_mul_right _ h1
    _ = (C * nn i) * (C * nn i) := by ring
    _ ≤ N * N := Nat.mul_le_mul (h i) (h i)
 refine (sum_le_sum fun i _ => hi i).trans ?_
 simp
lemma Eall_pos {z : ℕ} (nn : Fin z → ℕ) (i : Fin z) (h : 2 ≤ nn i) : 0 < #(Eall nn) := by
 apply card_pos.mpr
 refine ⟨⟨i, (⟨0, by omega⟩, ⟨1, by omega⟩)⟩, ?_⟩
 simp [Eall, Pr]
end DPFinal
namespace DPFinal
open Finset DPChernoff
def Q513 {α : Type*} [DecidableEq α] (C : ℕ) (η p : ℝ) (t₀ : ℕ) (V : Finset α)
  (𝒮 : Finset (Finset α)) : Prop :=
 ∃ (K : ℕ) (Mc : ℕ → Finset (Finset α)) (G : Finset ℕ),
  G ⊆ range K ∧ (∀ c, Mc c ⊆ 𝒮) ∧ (∀ c, ∀ e ∈ Mc c, ∀ f ∈ Mc c, e ≠ f → Disjoint e f) ∧
  (∀ c c', c ≠ c' → Disjoint (Mc c) (Mc c')) ∧ (1 - η) * (p * t₀) ≤ #G ∧
  (K : ℝ) ≤ p * t₀ ∧ ∀ c ∈ G, (#V : ℝ) - C * #(Mc c) ≤ η * #V
end DPFinal
namespace DPFinal
open Finset DPChernoff DPBlow Filter
lemma card_Epairs_le (N : ℕ) : #(DPUpper.Epairs N) ≤ N * N := by
 have h1 : #(DPUpper.Epairs N) ≤ #((univ : Finset (Fin N)).sym2) := by
  unfold DPUpper.Epairs; exact card_le_card (filter_subset _ _)
 rw [Finset.card_sym2, card_univ, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel] at h1
 have h2 : (N + 1) * N / 2 ≤ N * N := by
  apply Nat.div_le_of_le_mul
  rcases N with _ | n
  · simp
  · nlinarith
 exact h1.trans h2
lemma Epairs_pos {N : ℕ} (hN : 2 ≤ N) : 0 < #(DPUpper.Epairs N) := by
 apply card_pos.mpr
 refine ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
 simp [DPUpper.Epairs]
end DPFinal
open Finset DPChernoff DPBlow Filter DPFinal
open Classical in
set_option maxHeartbeats 64000000 in
theorem OMA.solution : OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R2.H2 := by
 delta OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R2.H2
 intro Q Tr hA0 hL ℓ hℓ δ hδ hδ1 hδℓ α hα0 hα1
 have hA : DPCaseII.AQ Q := by
  intro ℓ hℓ δ τ hδ hδℓ hτ hτ1
  obtain ⟨e, he, h⟩ := hA0 ℓ hℓ δ τ hδ hδℓ hτ hτ1
  refine ⟨e, he, fun η hη hη1 => ?_⟩
  obtain ⟨c₁, hc₁, h⟩ := h η hη hη1
  refine ⟨c₁, hc₁, fun c hc hcc => ?_⟩
  obtain ⟨N₀, h⟩ := h c hc hcc
  refine ⟨N₀, fun N p hN hp1 hp2 => ?_⟩
  obtain ⟨B, hB, h⟩ := h N p hN hp1 hp2
  refine ⟨B, by simpa only [DPChernoff.wt, DPUpper.Epairs] using hB, ?_⟩
  intro S hS hSB Γ R C F hC hF hFC P m hP hm hηm ε hε hεe hreg htr
  exact h S (by rw [DPUpper.Epairs, Finset.mem_powerset] at hS; exact hS) hSB Γ R C F hC hF hFC P m hP hm hηm
   ε hε hεe (fun i j hij => ⟨by have := (hreg i j hij).1; unfold DPEnergy.Reg at this; convert this using 0,
    (hreg i j hij).2⟩) (fun U hU hUc => by have := htr U hU hUc; unfold DPCaseI.TreeProp at this; convert this using 0)
 have hℓ3 : 3 ≤ ℓ := by omega
 have hℓ1 : 1 ≤ ℓ := by omega
 -- constants
 obtain ⟨φ, hφdef⟩ : ∃ φ : ℝ, φ = α / 32 := ⟨_, rfl⟩
 have hφ0 : 0 < φ := by rw [hφdef]; positivity
 have hφ1 : φ ≤ 1 := by rw [hφdef]; linarith
 obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = φ * α / 32768 := ⟨_, rfl⟩
 have hρ0 : 0 < ρ := by rw [hρdef]; positivity
 obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = 1 + 21 * ((400 * ℓ : ℝ) * (400 * ℓ) + 400 * ℓ + 1 + 3) :=
  ⟨_, rfl⟩
 have hE0 : 0 < E := by rw [hEdef]; positivity
 obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = min (α * ρ / (64 * E)) 1 := ⟨_, rfl⟩
 have hγ0 : 0 < γ := by rw [hγdef]; exact lt_min (by positivity) one_pos
 have hγ1 : γ ≤ 1 := by rw [hγdef]; exact min_le_right _ _
 have hγle : γ ≤ α * ρ / (64 * E) := by rw [hγdef]; exact min_le_left _ _
 obtain ⟨εa, hεa, ηa, hηa, hηa1, C₀a, c₁a, hc₁a, hIIafin⟩ :=
  DPCaseII.caseIIa_final hA ℓ hℓ3 δ hδ hδℓ γ α ((1 + 400 * ℓ + 400 * ℓ * (400 * ℓ)) * (400 * ℓ))
   hγ0 hγ1 hα0
 obtain ⟨C', hC'def⟩ : ∃ C' : ℕ,
   C' = max ((1 + 400 * ℓ + 400 * ℓ * (400 * ℓ)) * (400 * ℓ)) (max C₀a 2) := ⟨_, rfl⟩
 have hC's : (1 + 400 * ℓ + 400 * ℓ * (400 * ℓ)) * (400 * ℓ) ≤ C' := by
  rw [hC'def]; exact le_max_left _ _
 have hC'a : C₀a ≤ C' := by rw [hC'def]; exact (le_max_left _ _).trans (le_max_right _ _)
 have hC'2 : 2 ≤ C' := by rw [hC'def]; exact (le_max_right _ _).trans (le_max_right _ _)
 have hC'0 : (0 : ℝ) < C' := by exact_mod_cast (by omega : 0 < C')
 obtain ⟨ρ', hρ', -, εu, hεu, ηb, hηb, hηb1, tmin, Tmax, C₀b, -, c₁b, hc₁b, hIIbfin⟩ :=
  DPCaseII.caseIIb_final hA ℓ hℓ3 δ hδ hδℓ α φ C' hα0 (by linarith) hφ0 hφ1 hC'2
 have hρρ : ρ' = ρ := by rw [hρ', hρdef]
 clear hρ'
 subst ρ'
 obtain ⟨ηT, hηTdef⟩ : ∃ ηT : ℝ, ηT = min ηb ηa := ⟨_, rfl⟩
 have hηT0 : 0 < ηT := by rw [hηTdef]; exact lt_min hηb hηa
 have hηT1 : ηT ≤ 1 := by rw [hηTdef]; exact (min_le_left _ _).trans hηb1
 have hTb : ηT ≤ ηb := by rw [hηTdef]; exact min_le_left _ _
 have hTa : ηT ≤ ηa := by rw [hηTdef]; exact min_le_right _ _
 refine ⟨ηT, hηT0, hηT1, min (min c₁a c₁b) (α * ρ / (64 * E * C')), by positivity, fun c hc0 hcc => ?_⟩
 have hca : c ≤ c₁a := hcc.trans ((min_le_left _ _).trans (min_le_left _ _))
 have hcb : c ≤ c₁b := hcc.trans ((min_le_left _ _).trans (min_le_right _ _))
 have hcs : c ≤ α * ρ / (64 * E * C') := hcc.trans (min_le_right _ _)
 -- the prime `q`
 obtain ⟨q, hqge, hqp⟩ := Nat.exists_infinite_primes (max (max C₀b 3) ⌈(C' : ℝ) / ρ⌉₊)
 haveI : Fact q.Prime := ⟨hqp⟩
 have hq3 : 3 ≤ q := (le_max_right _ _).trans ((le_max_left _ _).trans hqge)
 have hq2 : 2 ≤ q := by omega
 have hqb : C₀b ≤ q := (le_max_left _ _).trans ((le_max_left _ _).trans hqge)
 have hqρ : (C' : ℝ) ≤ ρ * q := by
  have h1 : ⌈(C' : ℝ) / ρ⌉₊ ≤ q := (le_max_right _ _).trans hqge
  have h2 : (C' : ℝ) / ρ ≤ q := (Nat.le_ceil _).trans (by exact_mod_cast h1)
  rw [div_le_iff₀ hρ0] at h2; linarith
 have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
 have hq0R : (0 : ℝ) < q := by linarith
 obtain ⟨β, hβ, -, t0, h513⟩ := hL q hq2 (α / 4) (by positivity) (by linarith)
 obtain ⟨Na, hNa⟩ := hIIafin c hc0 hca C' q hC'a (by omega)
 obtain ⟨Nb, hNb⟩ := hIIbfin c hc0 hcb q hqb
 obtain ⟨Kτ, hKτdef⟩ : ∃ Kτ : ℝ, Kτ = εa / 2 * ((γ / 4) ^ 23 / 1280 / 2) * (εa * ηa) ^ 2 :=
  ⟨_, rfl⟩
 have hKτ0 : 0 < Kτ := by rw [hKτdef]; positivity
 have hmb : 0 < min εu 1 * ηb := mul_pos (lt_min hεu one_pos) hηb
 -- all eventual numerics
 have hev : ∀ᶠ N : ℕ in atTop,
   Na ≤ N ∧ Nb ≤ N ∧
   (16 * q / (γ * ηa) + 64 * E * C' / (α * ρ) + Tmax + 4 * q + 2 : ℝ) ≤ N ∧
   ((q.choose 2 : ℕ) : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ) ≤ 1 / 2 ∧
   ((q * q : ℕ) : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ + δ / 2) ≤ 1 / 2 ∧
   2 ≤ (N : ℝ) ^ (δ / 2) ∧
   (∀ y : ℝ, φ / 32 * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ + 2) ≤ y →
    ((Tmax : ℝ) + 1) ^ N * ((N : ℝ) + 1) * Real.exp (-y) ≤ 1 / 10) ∧
   (∀ y : ℝ, (min εu 1 * ηb) ^ 2 / 192 * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ + 2) ≤ y →
    (4 : ℝ) ^ N * ((N : ℝ) + 1) * Real.exp (-y) ≤ 1 / 10) ∧
   (∀ y : ℝ, (εa * ηa) ^ 2 / 2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ + δ / 2 + 2) ≤ y →
    (4 : ℝ) ^ N * ((N : ℝ) + 1) * Real.exp (-y) ≤ 1 / 10) ∧
   (∀ y : ℝ, (γ / 8 * ηa) ^ 2 / (16 * q) * (N : ℝ) ^ (δ / 2 + 1) ≤ y →
    (4 : ℝ) ^ N * ((N : ℝ) + 1) * Real.exp (-y) ≤ 1 / 10) ∧
   (∀ y : ℝ, β ^ 2 * (q / 8) / 6 * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ + 1) ≤ y →
    ((N : ℝ) + 1) ^ 2 * Real.exp (-y) ≤ 1 / 10) ∧
   8 * t0 / q ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + δ + 1) ∧
   Real.exp 1 * (q : ℝ) ^ 12 * (N : ℝ) ^ (2 + (-(1 / 2 : ℝ) + δ + δ / 2) * 6) ≤ 1 / 10 ∧
   3 * (q : ℝ) ^ 4 / Kτ * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ + δ / 2) ≤ 1 / 10 ∧
   2 * (6 * (q : ℝ) ^ 2 + 5) ≤ (N : ℝ) ^ (δ / 2) := by
  filter_upwards [eventually_ge_atTop Na, eventually_ge_atTop Nb,
   evN (16 * q / (γ * ηa) + 64 * E * C' / (α * ρ) + Tmax + 4 * q + 2),
   evP ((q.choose 2 : ℕ) : ℝ) (-(1 / 2 : ℝ) + δ) (1 / 2) (by linarith) (by norm_num),
   evP ((q * q : ℕ) : ℝ) (-(1 / 2 : ℝ) + δ + δ / 2) (1 / 2) (by linarith) (by norm_num),
   evG 2 (δ / 2) (by linarith),
   evA (φ / 32) ((Tmax : ℝ) + 1) (-(1 / 2 : ℝ) + δ + 2) (by positivity)
    (by linarith [(Nat.cast_nonneg Tmax : (0 : ℝ) ≤ Tmax)]) (by linarith),
   evA ((min εu 1 * ηb) ^ 2 / 192) 4 (-(1 / 2 : ℝ) + δ + 2) (by positivity) (by norm_num)
    (by linarith),
   evA ((εa * ηa) ^ 2 / 2) 4 (-(1 / 2 : ℝ) + δ + δ / 2 + 2) (by positivity) (by norm_num)
    (by linarith),
   evA ((γ / 8 * ηa) ^ 2 / (16 * q)) 4 (δ / 2 + 1) (by positivity) (by norm_num) (by linarith),
   evB (β ^ 2 * (q / 8) / 6) (-(1 / 2 : ℝ) + δ + 1) (by positivity) (by linarith),
   evG (8 * t0 / q) (-(1 / 2 : ℝ) + δ + 1) (by linarith),
   evP (Real.exp 1 * (q : ℝ) ^ 12) (2 + (-(1 / 2 : ℝ) + δ + δ / 2) * 6) (1 / 10) (by linarith)
    (by norm_num),
   evP (3 * (q : ℝ) ^ 4 / Kτ) (-(1 / 2 : ℝ) + δ + δ / 2) (1 / 10) (by linarith) (by norm_num),
   evG (2 * (6 * (q : ℝ) ^ 2 + 5)) (δ / 2) (by linarith)]
   with N e2 e3 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17
  exact ⟨e2, e3, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17⟩
 obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
 refine ⟨q, hq2, N₀, fun d hd => ?_⟩
 dsimp only
 obtain ⟨hNaN, hNbN, hNK, hc2, hqqw, h2M, hfrag, heblk, h519n, hblown, h513n, ht0n,
  h520n, hovln, hedgen⟩ := hN₀ (q ^ d) hd
 set N : ℕ := q ^ d with hNdef
 -- basic size facts
 have hT0 : (0 : ℝ) ≤ Tmax := Nat.cast_nonneg _
 have hK1 : 0 ≤ 16 * (q : ℝ) / (γ * ηa) := by positivity
 have hK2 : 0 ≤ 64 * E * (C' : ℝ) / (α * ρ) := by positivity
 have hN2R : (2 : ℝ) ≤ N := by linarith
 have hN2 : 2 ≤ N := by exact_mod_cast hN2R
 have hN1 : 1 ≤ N := by omega
 have hNpos : 0 < N := by omega
 have hN0R : (0 : ℝ) < N := by linarith
 have hN4q : 4 * (q : ℝ) + 2 ≤ N := by linarith
 have hTN : (Tmax : ℝ) ≤ N := by linarith
 have hθa : 2 * (q : ℝ) ≤ γ / 8 * (ηa * N) := by
  have h1 : 16 * (q : ℝ) / (γ * ηa) ≤ N := by linarith
  rw [div_le_iff₀ (by positivity)] at h1
  nlinarith only [h1]
 have hNsplit : 64 * E * C' ≤ α * ρ * N := by
  have h1 : 64 * E * (C' : ℝ) / (α * ρ) ≤ N := by linarith
  rw [div_le_iff₀ (by positivity)] at h1
  linarith
 have hcN : c * N ≤ α * ρ * N / (64 * E * C') := by
  rw [show α * ρ * N / (64 * E * C') = α * ρ / (64 * E * C') * N by ring]
  exact mul_le_mul_of_nonneg_right hcs (Nat.cast_nonneg N)
 -- the Steiner system
 obtain ⟨𝔅, hBq, hst, hcov⟩ := DPAffine.steiner_fin q d
 obtain ⟨h𝔅c, hdeg⟩ := DPAffine.steiner_count 𝔅 hBq hst hcov
 obtain ⟨t₀, ht₀q, ht₀⟩ := steiner_t0 hq2 hN1 𝔅 hdeg
 have hBR : (#𝔅 : ℝ) * (q * (q - 1)) = N * (N - 1) := by
  have h' : ((#𝔅 * (q * (q - 1)) : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) := by rw [h𝔅c]
  push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub hN1] at h'
  exact h'
 have htR : (t₀ : ℝ) * (q - 1) = N - 1 := by
  have h' : ((t₀ * (q - 1) : ℕ) : ℝ) = ((N - 1 : ℕ) : ℝ) := by rw [ht₀q]
  push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub hN1] at h'
  exact h'
 have hq1R : (0 : ℝ) < q - 1 := by linarith
 have hBqR : (#𝔅 : ℝ) * q = N * t₀ := by
  have h1 : (#𝔅 : ℝ) * q * (q - 1) = N * t₀ * (q - 1) := by
   rw [mul_assoc, hBR, mul_assoc, htR]
  exact mul_right_cancel₀ hq1R.ne' h1
 have h𝔅pos : 0 < #𝔅 := by
  rcases Nat.eq_zero_or_pos #𝔅 with h | h
  · rw [h] at h𝔅c
    have : N * (N - 1) = 0 := h𝔅c.symm.trans (by simp)
    rcases Nat.mul_eq_zero.mp this with h' | h' <;> omega
  · exact h
 have hpair : ∀ x y : Fin N, x ≠ y → #(𝔅.filter fun B => x ∈ B ∧ y ∈ B) ≤ 1 := by
  intro x y hxy
  apply card_le_one.mpr
  intro B₁ h₁ B₂ h₂
  obtain ⟨hB₁, hx₁, hy₁⟩ := mem_filter.mp h₁
  obtain ⟨hB₂, hx₂, hy₂⟩ := mem_filter.mp h₂
  exact hst B₁ hB₁ B₂ hB₂ x y hxy hx₁ hy₁ hx₂ hy₂
 have ht₀N : (t₀ : ℝ) ≤ N := by nlinarith only [htR, hqR, (Nat.cast_nonneg t₀ : (0 : ℝ) ≤ t₀)]
 -- `pt` and `pb`
 set pt : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ) + δ) with hptdef
 have hpt0 : 0 < pt := rp_pos hN1 _
 have hpt14 : pt ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := rp_mono hN1 (by linarith)
 have hpt1 : pt ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1) (by linarith)
 obtain ⟨hpb_lo, hpb_hi⟩ := bern2 pt (q.choose 2) hpt0.le hpt1 hc2
 have hqc2 : ((q.choose 2 : ℕ) : ℝ) = q * (q - 1) / 2 := Nat.cast_choose_two ℝ q
 rw [hqc2] at hpb_lo hpb_hi
 have hpbl : 0 < (q : ℝ) * (q - 1) / 2 * pt / 2 := by
  apply div_pos _ two_pos; apply mul_pos _ hpt0; apply div_pos _ two_pos
  exact mul_pos hq0R hq1R
 -- Case II(b) host
 obtain ⟨BadH, hBadH, hFrag, hIIbgood⟩ := hNb N hNbN 𝔅 hBq hst hcov h𝔅c pt le_rfl hpt14
 set pb : ℝ := 1 - (1 - pt) ^ (q.choose 2) with hpbdef
 have hpb0 : 0 < pb := lt_of_lt_of_le hpbl hpb_lo
 have hpb1 : pb ≤ 1 := bern_le_one pt _ hpt0.le hpt1
 have hP : ∑ 𝒮 ∈ 𝔅.powerset.filter
   (fun 𝒮 => ¬ DPCaseII.FragOK α φ pb (q - ⌊ρ * q⌋₊) tmin Tmax 𝔅 𝒮), wt 𝔅 pb 𝒮 ≤ 1 / 10 := by
  refine hFrag.trans ?_
  have hy := frag_lo hqR hpt0.le (Nat.cast_nonneg _) hN2R hφ0.le hpb_lo hBR
  rw [hptdef, rp_NN hN1] at hy
  have h1 := hfrag _ hy
  have hT1 : (Tmax : ℝ) ≤ (N : ℝ) + 1 := by linarith
  have hT2 : (Tmax : ℝ) ^ N ≤ ((Tmax : ℝ) + 1) ^ N := pow_le_pow_left₀ hT0 (by linarith) N
  calc (Tmax : ℝ) * ((Tmax : ℝ) ^ N * Real.exp (-(2 * (pb * (φ / 8 * #𝔅)))))
      ≤ ((N : ℝ) + 1) * (((Tmax : ℝ) + 1) ^ N * Real.exp (-(2 * (pb * (φ / 8 * #𝔅))))) :=
        mul_le_mul hT1 (mul_le_mul_of_nonneg_right hT2 (Real.exp_pos _).le) (by positivity)
          (by positivity)
    _ = ((Tmax : ℝ) + 1) ^ N * ((N : ℝ) + 1) * Real.exp (-(2 * (pb * (φ / 8 * #𝔅)))) := by ring
    _ ≤ 1 / 10 := h1
 have hpbt := pbt_lo hqR hpt0.le (Nat.cast_nonneg t₀) hN2R hpb_lo htR
 rw [hptdef, rp_mulN hN1] at hpbt
 have hQ : ∑ 𝒮 ∈ 𝔅.powerset.filter (fun 𝒮 => ¬ Q513 q (α / 4) pb t₀ univ 𝒮), wt 𝔅 pb 𝒮 ≤
   1 / 10 := by
  have ht0' : t0 ≤ pb * t₀ := by
   have h1 : t0 ≤ q / 8 * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ + 1) := by
    rw [div_le_iff₀ hq0R] at ht0n; linarith
   linarith
  have key := h513 N 𝔅 t₀ pb hpb0.le hpb1 ht0' hNpos hBq hpair ht₀
  have e : ∑ 𝒮 ∈ 𝔅.powerset.filter (fun 𝒮 => ¬ Q513 q (α / 4) pb t₀ univ 𝒮), wt 𝔅 pb 𝒮 ≤
    N * (Real.exp (-(β ^ 2 * pb * t₀ / 6)) + Real.exp (-(β ^ 2 * pb * t₀ / 4))) := by
   simp only [Q513, wt, card_univ, Fintype.card_fin]
   convert key using 0
  refine e.trans ?_
  have hy : β ^ 2 * (q / 8) / 6 * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ + 1) ≤ β ^ 2 * pb * t₀ / 6 := by
   have := mul_le_mul_of_nonneg_left hpbt (sq_nonneg β); nlinarith only [this]
  have h1 := h513n _ hy
  have h2 : Real.exp (-(β ^ 2 * pb * t₀ / 4)) ≤ Real.exp (-(β ^ 2 * pb * t₀ / 6)) := by
   apply Real.exp_le_exp.mpr
   have : 0 ≤ β ^ 2 * pb * t₀ := by positivity
   linarith
  have h3 : 2 * (N : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith only [sq_nonneg (N : ℝ)]
  have hex : 0 ≤ Real.exp (-(β ^ 2 * pb * t₀ / 6)) := (Real.exp_pos _).le
  calc (N : ℝ) * (Real.exp (-(β ^ 2 * pb * t₀ / 6)) + Real.exp (-(β ^ 2 * pb * t₀ / 4)))
      ≤ (N : ℝ) * (2 * Real.exp (-(β ^ 2 * pb * t₀ / 6))) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N); linarith
    _ = 2 * N * Real.exp (-(β ^ 2 * pb * t₀ / 6)) := by ring
    _ ≤ ((N : ℝ) + 1) ^ 2 * Real.exp (-(β ^ 2 * pb * t₀ / 6)) :=
        mul_le_mul_of_nonneg_right h3 hex
    _ ≤ 1 / 10 := h1
 have hθb : (4 : ℝ) ^ N * Real.exp (-(pb * ((min εu 1 * ηb * N) * (min εu 1 * ηb * N)) /
   (24 * ((q : ℝ) * q)))) ≤ 1 / 10 := by
  have hy := eblk_lo hqR hpt0.le hpb_lo (rfl : min εu 1 * ηb * (N : ℝ) = min εu 1 * ηb * N)
  rw [hptdef, rp_NN hN1] at hy
  have h1 := heblk _ hy
  refine le_trans (le_mul_succ (by positivity) N) (le_trans (le_of_eq (by ring)) h1)
 obtain ⟨𝒮b, h𝒮b, hP𝒮, hQ𝒮, hcondb, heBlkb, hsizeb⟩ := pick_IIb (by omega : 0 < q) 𝔅 hBq hst
  hcov h𝔅pos hpt0.le hpt1 hpb0 hpb1 BadH hBadH
  (fun 𝒮 => DPCaseII.FragOK α φ pb (q - ⌊ρ * q⌋₊) tmin Tmax 𝔅 𝒮) (fun 𝒮 => Q513 q (α / 4) pb t₀ univ 𝒮)
  hP hQ (min εu 1 * ηb * N) (by positivity) hθb
 obtain ⟨K, Mc, G, hGK, hMc, hd, hD, hG, hK, hcovG⟩ := hQ𝒮
 obtain ⟨z, hz1, hz2, nn, b, hbd, hbC, hbinj, hcovb, hCnn, hb𝒮⟩ :=
  blocks_of_Q 𝒮b (fun B hB => hBq B (h𝒮b hB)) K Mc G hGK hMc hd hD hG hK hcovG
 have hpbt0 : 0 < pb * t₀ := lt_of_lt_of_le (mul_pos (by positivity) (rp_pos hN1 _)) hpbt
 have hzpos : (0 : ℝ) < z := lt_of_lt_of_le (mul_pos (by linarith) hpbt0) hz1
 have hz0 : 0 < z := by exact_mod_cast hzpos
 have hz1' : (1 : ℝ) ≤ z := by exact_mod_cast hz0
 have hzN : (z : ℝ) ≤ q / 2 * (pt * N) :=
  pbt_hi (by linarith) hpt0.le (Nat.cast_nonneg _) (by linarith) hpb_hi htR hz2
 have hzN1 : (z : ℝ) ≤ N := by
  have : pb * t₀ ≤ t₀ := by nlinarith only [hpb1, (Nat.cast_nonneg t₀ : (0 : ℝ) ≤ t₀)]
  linarith
 -- `pt_a` for Case II(a)
 set w : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ) + δ + δ / 2) with hwdef
 have hw0 : 0 < w := rp_pos hN1 _
 have hwM : w = pt * (N : ℝ) ^ (δ / 2) := by rw [hwdef, hptdef, rp_add hN1]
 have hqq : ((q * q : ℕ) : ℝ) = (q : ℝ) * q := by push_cast; ring
 rw [hqq] at hqqw
 have hw12 : w ≤ 1 / 2 := by
  nlinarith only [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ q * q by nlinarith only [hqR]) hw0.le, hqqw, hw0]
 have hptw2 : pt ≤ w / 2 := by
  rw [hwM]; nlinarith only [mul_le_mul_of_nonneg_left h2M hpt0.le, hpt0]
 set pta : ℝ := w / z with hptadef
 have hptaz : pta * z = w := by rw [hptadef]; field_simp
 have hpta0 : 0 < pta := by rw [hptadef]; exact div_pos hw0 hzpos
 have hpta_w : pta ≤ w := by rw [hptadef]; exact div_le_self hw0.le hz1'
 have hpta1 : pta ≤ 1 := by linarith
 obtain ⟨hpa_lo, hpa_hi⟩ := bern2 pta z hpta0.le hpta1 (by rw [mul_comm, hptaz]; exact hw12)
 rw [mul_comm (z : ℝ) pta, hptaz] at hpa_lo hpa_hi
 have hpa1 : (N : ℝ) ^ (-(1 / 2 : ℝ) + δ) ≤ 1 - (1 - pta) ^ z := by
  rw [← hptdef]; linarith
 have hpa2 : 1 - (1 - pta) ^ z ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) :=
  hpa_hi.trans (by rw [hwdef]; exact rp_mono hN1 (by linarith))
 obtain ⟨BadU, hBadU, hIIagood⟩ := hNa N hNaN z nn b (by omega) hbd hbC pta hpta0 (by linarith)
  hpa1 hpa2
 obtain ⟨hpG_lo, hpG_hi⟩ := bern2 pta (q * q) hpta0.le hpta1 (by
  rw [hqq]; nlinarith only [mul_le_mul_of_nonneg_left hpta_w (by positivity : (0 : ℝ) ≤ q * q), hqqw])
 rw [hqq] at hpG_lo hpG_hi
 set pG : ℝ := 1 - (1 - pta) ^ (q * q) with hpGdef
 have hpG0 : 0 < pG := lt_of_lt_of_le (div_pos (mul_pos (mul_pos hq0R hq0R) hpta0) two_pos) hpG_lo
 have hpG1 : pG ≤ 1 := bern_le_one pta _ hpta0.le hpta1
 have hzpG : (z : ℝ) * pG ≤ (q : ℝ) * q * w := by
  rw [← hptaz]; nlinarith only [mul_le_mul_of_nonneg_left hpG_hi (Nat.cast_nonneg z)]
 have hzp : (z : ℝ) * pG ≤ 1 := by nlinarith only [hzpG, hqqw]
 have hnn2 : ∀ i, 2 ≤ nn i := by
  intro i
  have h1 := hcovb i
  have h2 : #(univ.biUnion (b i)) ≤ nn i * q := by
   refine card_biUnion_le.trans ?_
   rw [sum_congr rfl (fun a _ => hbC i a), sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have h3 : ((1 : ℝ) - α / 4) * N ≤ (nn i : ℝ) * q := le_trans h1 (by exact_mod_cast h2)
  by_contra hlt
  push_neg at hlt
  have h4 : (nn i : ℝ) ≤ 1 := by exact_mod_cast (by omega : nn i ≤ 1)
  have h5 : (7 / 8 : ℝ) * N ≤ (1 - α / 4) * N := by nlinarith only [hα1, hN0R]
  have h6 : (nn i : ℝ) * q ≤ q := by nlinarith only [h4, hq0R]
  linarith
 have hEpos : 0 < #(Eall nn) := Eall_pos nn ⟨0, hz0⟩ (hnn2 _)
 have h519 : (4 : ℝ) ^ N * Real.exp (-((z : ℝ) * pG * (εa * (ηa * N)) ^ 2 / (q : ℝ) ^ 2)) ≤
   1 / 10 := by
  have hy := l519_lo (q := (q : ℝ)) (e := εa * ηa) (N := (N : ℝ)) (m₀ := εa * (ηa * N)) hq0R
   (Nat.cast_nonneg z) hpG_lo hptaz (by ring)
  rw [hwdef, rp_NN hN1] at hy
  have h1 := h519n _ hy
  exact le_trans (le_mul_succ (by positivity) N) (le_trans (le_of_eq (by ring)) h1)
 have hblow : (z : ℝ) * ((4 : ℝ) ^ N * Real.exp (-(pG * ((γ / 8 * (ηa * N)) *
   ((γ / 8 * (ηa * N)) - q)) / (4 * (2 * (q : ℝ) ^ 2))))) ≤ 1 / 10 := by
  have hy := blow_num (g := γ / 8 * ηa) hq0R hpt0 hN0R (rp_pos hN1 (δ / 2)) hpta0 hzpos hpG_lo
   hptaz hwM hzN (by ring) hθa
  rw [rp_mulN hN1] at hy
  have h1 := hblown _ hy
  have hx : 0 ≤ (4 : ℝ) ^ N * Real.exp (-(pG * ((γ / 8 * (ηa * N)) *
   ((γ / 8 * (ηa * N)) - q)) / (4 * (2 * (q : ℝ) ^ 2)))) := by positivity
  calc (z : ℝ) * ((4 : ℝ) ^ N * Real.exp (-(pG * ((γ / 8 * (ηa * N)) *
        ((γ / 8 * (ηa * N)) - q)) / (4 * (2 * (q : ℝ) ^ 2)))))
      ≤ ((N : ℝ) + 1) * ((4 : ℝ) ^ N * Real.exp (-(pG * ((γ / 8 * (ηa * N)) *
        ((γ / 8 * (ηa * N)) - q)) / (4 * (2 * (q : ℝ) ^ 2))))) :=
        mul_le_mul_of_nonneg_right (by linarith) hx
    _ = _ := by ring
    _ ≤ 1 / 10 := h1
 have h520 := l520 hN1 (a := -(1 / 2 : ℝ) + δ + δ / 2) hq0R.le (mul_nonneg (Nat.cast_nonneg z) hpG0.le)
  (by rw [← hwdef]; exact hzpG) h520n
 obtain ⟨hτ0, hovl⟩ := ovl_num hεa hγ0 hηa hN0R hq0R hpta0 hpG0 hpG_hi hzpos hptaz hKτdef
  hovln rfl
 obtain ⟨𝒮a, h𝒮a, hconda, h519a, hblowa, hmulta, hovla, hsizea⟩ :=
  pick_IIa nn b hbd hbC (by omega : 0 < q) hz0 hEpos hpta0.le hpta1 hpG0 hpG1 hzp BadU hBadU
   (εa * (ηa * N)) (by positivity) h519 (γ / 8 * (ηa * N)) (by linarith) hblow h520 _ hτ0 hovl
 -- the union host (blocks and pairs only)
 obtain ⟨Γ0, hΓc, -, hbΓ, haΓ, -⟩ :=
  union_host ∅ 𝒮b (fun B hB => hBq B (h𝒮b hB)) nn b hbC 𝒮a h𝒮a ∅
 refine ⟨Γ0.edgeFinset, ?_, ?_⟩
 · rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
   have hEaR : (#(Eall nn) : ℝ) * (q * q) ≤ z * (N * N) := by
    exact_mod_cast card_Eall_le nn hCnn
   have hEpR : (#(DPUpper.Epairs N) : ℝ) ≤ N * N := by exact_mod_cast card_Epairs_le N
   have hX : (N : ℝ) ^ (3 / 2 : ℝ) ≤ w * (N * N) := by
    rw [hwdef, rp_NN hN1]; exact rp_mono hN1 (by linarith)
   have hptw : pt ≤ w := by linarith
   refine hΓc.trans ((edge_total hqR (by linarith : (1 : ℝ) ≤ N) hpt0.le hpta0.le (Nat.cast_nonneg z)
    (by rw [card_empty, Nat.cast_zero]; positivity) hEpR hsizeb hpb_hi hBR (Nat.cast_nonneg _) hsizea
    hpG_hi hEaR (Nat.cast_nonneg _) hptaz (by rw [card_empty, Nat.cast_zero]; positivity) hX hptw).trans ?_)
   rw [hwdef, rp_NN hN1]
   have hp := rp_pos hN1 (-(1 / 2 : ℝ) + δ + δ / 2 + 2)
   have h2 : (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ + δ / 2 + 2) = (N : ℝ) ^ (3 / 2 + 2 * δ) := by
    rw [rp_add hN1]; congr 1; ring
   rw [← h2]
   nlinarith [mul_le_mul_of_nonneg_right hedgen hp.le]
 · intro Γ hXΓ R hR A Bl hAB U hU hnot htr
   have hΓ0 : Γ0 ≤ Γ := fun u v huv =>
    hXΓ u v (Γ0.ne_of_adj huv) (by rw [SimpleGraph.mem_edgeFinset]; exact huv)
   have hfail : ¬ DPCaseI.TreeProp ℓ (c * N) Bl U := fun h => hnot (by
    unfold DPCaseI.TreeProp at h; convert h using 0)
   have htree : ∀ η' : ℝ, ηT ≤ η' → ∀ S ⊆ U, η' * N / 2 ≤ #S → DPCaseI.TreeProp ℓ (c * N) A S := by
    intro η' hη' S hS hSc
    have h1 : ηT * N / 2 ≤ η' * N / 2 := by gcongr
    have := htr S hS (h1.trans hSc)
    unfold DPCaseI.TreeProp; convert this using 0
   have hθle1 : min εu 1 * ηb * N ≤ ηb * N := by
    have := min_le_right εu 1
    have h0 : 0 ≤ ηb * N := by positivity
    nlinarith only [this, h0]
   have hθle2 : min εu 1 * ηb * N ≤ εu * (ηb * N) := by
    have := min_le_left εu 1
    have h0 : 0 ≤ ηb * N := by positivity
    nlinarith only [this, h0]
   rcases DPCaseII.glue_all nn ℓ q C' hℓ1 hα0 hρ0 b hbd hbC hbinj hcovb (by omega) hC's hqρ Bl U hU hfail
    E hEdef hcN hNsplit with ⟨𝔅g, D, h𝔅g, hcnt, hD⟩ | ⟨Z, W, hZ, hW1, hW2, hW3, hW4⟩
   · refine hIIbgood 𝒮b h𝒮b hP𝒮 hcondb ?_ ?_ Γ R (hbΓ.trans hΓ0) hR A Bl hAB U hU (htree ηb hTb) 𝔅g ?_ ?_
      D hD
     · intro X Y hXY hX hY
       rw [DPWeighted.interedges_blkG 𝒮b X Y hXY]
       have h1 := heBlkb X Y hXY (le_trans hθle1 hX) (le_trans hθle1 hY)
       have h2 : 0 ≤ pb * ((#X : ℝ) * #Y) := mul_nonneg hpb0.le (by positivity)
       nlinarith only [h1, h2]
     · intro U' W' hUW hU' hW'
       exact heBlkb U' W' hUW (le_trans hθle2 hU') (le_trans hθle2 hW')
     · intro B hB
       obtain ⟨i, a, rfl⟩ := h𝔅g B hB
       exact hb𝒮 i a
     · refine le_trans ?_ hcnt
       rw [hφdef]
       exact count_IIb hα0 hα1 hpb0.le hq0R (Nat.cast_nonneg _) (Nat.cast_nonneg _) hBqR hz1
   · refine hIIagood 𝒮a h𝒮a hconda h519a hblowa hmulta ?_ Γ R (haΓ.trans hΓ0) hR A Bl hAB U hU
      (htree ηa hTa) Z hZ W hW1 hW2 hW3 (fun i hi a => le_trans ?_ (hW4 i hi a))
     · linarith
     · exact mul_le_mul_of_nonneg_right hγle (Nat.cast_nonneg N)
