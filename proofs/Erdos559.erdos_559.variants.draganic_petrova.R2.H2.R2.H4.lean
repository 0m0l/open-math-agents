import OMAReductions.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R2
import Mathlib

-- Step Erdos559.erdos_559.variants.draganic_petrova.R2.H2.R2.H4: Case I, the tree host and the assembly at N = q^d (Draganic-Petrova), from any host engine and any Case II host.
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
def nn (x : V) (w : β) : Finset V := (I w).filter fun y => ¬ H.Adj x y
def bad (v : β) : Finset V :=
 (I v).filter fun x => ∃ w, F.Adj v w ∧ t ≤ 2 * b * #(nn H I x w)
omit [Fintype β] [DecidableEq β] [DecidableEq V] in
lemma card_miss_eq_sum (v w : β) :
  #((I v ×ˢ I w).filter fun e => ¬ H.Adj e.1 e.2) = ∑ x ∈ I v, #(nn H I x w) := by
 rw [card_filter, sum_product]
 refine sum_congr rfl fun x _ => ?_
 rw [nn, card_filter]
omit [DecidableEq β] in
lemma two_mul_card_bad_le {Δ : ℕ} (ht : 0 < t) (hΔ : 0 < Δ)
  (hdeg : ∀ v, #(univ.filter (F.Adj v)) ≤ Δ)
  (hmiss : ∀ v w, F.Adj v w →
   4 * b * Δ * #((I v ×ˢ I w).filter fun e => ¬ H.Adj e.1 e.2) ≤ t * t) (v : β) :
  2 * #(bad F H I t b v) ≤ t := by
 set N := univ.filter (F.Adj v)
 let A : β → Finset V := fun w => (I v).filter fun x => t ≤ 2 * b * #(nn H I x w)
 have hsub : bad F H I t b v ⊆ N.biUnion A := by
  intro x hx
  obtain ⟨hxI, w, hvw, hw⟩ := mem_filter.mp hx
  exact mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hvw⟩, mem_filter.mpr ⟨hxI, hw⟩⟩
 have hA (w : β) (hw : w ∈ N) : 2 * Δ * (t * #(A w)) ≤ t * t := by
  have h1 : t * #(A w) ≤ 2 * b * ∑ x ∈ I v, #(nn H I x w) := by
   calc t * #(A w) = ∑ _x ∈ A w, t := by rw [sum_const, smul_eq_mul, mul_comm]
     _ ≤ ∑ x ∈ A w, 2 * b * #(nn H I x w) := sum_le_sum fun x hx => (mem_filter.mp hx).2
     _ ≤ ∑ x ∈ I v, 2 * b * #(nn H I x w) :=
         sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
     _ = 2 * b * ∑ x ∈ I v, #(nn H I x w) := by rw [mul_sum]
  have h2 := hmiss v w (mem_filter.mp hw).2
  rw [card_miss_eq_sum] at h2
  calc 2 * Δ * (t * #(A w)) ≤ 2 * Δ * (2 * b * ∑ x ∈ I v, #(nn H I x w)) :=
        Nat.mul_le_mul_left _ h1
    _ = 4 * b * Δ * ∑ x ∈ I v, #(nn H I x w) := by ring
    _ ≤ t * t := h2
 have hsum : 2 * Δ * (t * #(bad F H I t b v)) ≤ Δ * (t * t) := by
  calc 2 * Δ * (t * #(bad F H I t b v)) ≤ 2 * Δ * (t * ∑ w ∈ N, #(A w)) := by
        gcongr; exact (card_le_card hsub).trans card_biUnion_le
    _ = ∑ w ∈ N, 2 * Δ * (t * #(A w)) := by rw [mul_sum, mul_sum]
    _ ≤ ∑ _w ∈ N, t * t := sum_le_sum hA
    _ = #N * (t * t) := by rw [sum_const, smul_eq_mul]
    _ ≤ Δ * (t * t) := Nat.mul_le_mul_right _ (hdeg v)
 have h3 : t * (2 * #(bad F H I t b v)) ≤ t * t := by
  have : Δ * (t * (2 * #(bad F H I t b v))) ≤ Δ * (t * t) := by
   calc Δ * (t * (2 * #(bad F H I t b v))) = 2 * Δ * (t * #(bad F H I t b v)) := by ring
     _ ≤ Δ * (t * t) := hsum
  exact Nat.le_of_mul_le_mul_left this hΔ
 exact Nat.le_of_mul_le_mul_left h3 ht
theorem greedy_blowup {Δ : ℕ} (ht : 0 < t) (hΔ : 0 < Δ)
  (hI : ∀ v, #(I v) = t) (hdisj : ∀ v w, v ≠ w → Disjoint (I v) (I w))
  (hdeg : ∀ v, #(univ.filter (F.Adj v)) ≤ Δ)
  (hdegen : ∀ S : Finset β, S.Nonempty → ∃ v ∈ S, #(S.filter (F.Adj v)) ≤ b)
  (hmiss : ∀ v w, F.Adj v w →
   4 * b * Δ * #((I v ×ˢ I w).filter fun e => ¬ H.Adj e.1 e.2) ≤ t * t) :
  ∃ f : β → V, Function.Injective f ∧ (∀ v, f v ∈ I v) ∧
   ∀ v w, F.Adj v w → H.Adj (f v) (f w) := by
 have hbad := two_mul_card_bad_le F H I t b ht hΔ hdeg hmiss
 have hgood (v : β) : ∃ x ∈ I v, x ∉ bad F H I t b v := by
  have : #(bad F H I t b v) < #(I v) := by rw [hI]; have := hbad v; omega
  obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card this
  exact ⟨x, hx, hx'⟩
 choose g hgI hgB using hgood
 have key : ∀ S : Finset β, ∃ f : β → V, (∀ v, f v ∈ I v ∧ f v ∉ bad F H I t b v) ∧
   ∀ v ∈ S, ∀ w ∈ S, F.Adj v w → H.Adj (f v) (f w) := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
   rcases S.eq_empty_or_nonempty with hS | hS
   · exact ⟨g, fun v => ⟨hgI v, hgB v⟩, by simp [hS]⟩
   obtain ⟨v, hvS, hvb⟩ := hdegen S hS
   obtain ⟨f, hf, hfS⟩ := ih (S.erase v) (erase_ssubset hvS)
   set P := (S.erase v).filter (F.Adj v)
   set E := P.biUnion fun w => nn H I (f w) v
   have hP : #P ≤ b := by
    refine le_trans (card_le_card ?_) hvb
    exact filter_subset_filter _ (erase_subset _ _)
   have hE : 2 * b * #E < b * t ∨ P = ∅ := by
    rcases P.eq_empty_or_nonempty with h0 | hne
    · exact Or.inr h0
    left
    have hw (w : β) (hw : w ∈ P) : 2 * b * #(nn H I (f w) v) < t := by
     have hwv : F.Adj w v := (mem_filter.mp hw).2.symm
     have := (hf w).2
     simp only [bad, mem_filter, not_and, not_exists] at this
     exact Nat.lt_of_not_le (this (hf w).1 v hwv)
    calc 2 * b * #E ≤ 2 * b * ∑ w ∈ P, #(nn H I (f w) v) :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ w ∈ P, 2 * b * #(nn H I (f w) v) := by rw [mul_sum]
      _ < ∑ _w ∈ P, t := sum_lt_sum_of_nonempty hne hw
      _ = #P * t := by rw [sum_const, smul_eq_mul]
      _ ≤ b * t := Nat.mul_le_mul_right _ hP
   have hcard : #(bad F H I t b v ∪ E) < #(I v) := by
    rw [hI]
    refine lt_of_le_of_lt (card_union_le _ _) ?_
    have h1 := hbad v
    rcases hE with hE | hE
    · have : 2 * #E < t := by
       by_contra hc
       rw [not_lt] at hc
       have : b * t ≤ 2 * b * #E := by
        calc b * t ≤ b * (2 * #E) := Nat.mul_le_mul_left b hc
          _ = 2 * b * #E := by ring
       omega
      omega
    · have : E = ∅ := by simp [E, hE]
      rw [this, card_empty]; omega
   obtain ⟨x, hxI, hxn⟩ := exists_mem_notMem_of_card_lt_card hcard
   rw [mem_union, not_or] at hxn
   obtain ⟨hxB, hxE⟩ := hxn
   have hadj (w : β) (hw : w ∈ S.erase v) (hvw : F.Adj v w) : H.Adj (f w) x := by
    by_contra hc
    apply hxE
    exact mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨hw, hvw⟩, mem_filter.mpr ⟨hxI, hc⟩⟩
   refine ⟨Function.update f v x, fun u => ?_, fun u huS w hwS huw => ?_⟩
   · by_cases hu : u = v
     · rw [hu, Function.update_self]; exact ⟨hxI, hxB⟩
     · rw [Function.update_of_ne hu]; exact hf u
   · by_cases hu : u = v
     · rw [hu] at huw ⊢
       have hwv : w ≠ v := by rintro rfl; exact huw.ne rfl
       rw [Function.update_self, Function.update_of_ne hwv]
       exact (hadj w (mem_erase.mpr ⟨hwv, hwS⟩) huw).symm
     · by_cases hw' : w = v
       · rw [hw'] at huw ⊢
         rw [Function.update_self, Function.update_of_ne hu]
         exact hadj u (mem_erase.mpr ⟨hu, huS⟩) huw.symm
       · rw [Function.update_of_ne hu, Function.update_of_ne hw']
         exact hfS u (mem_erase.mpr ⟨hu, huS⟩) w (mem_erase.mpr ⟨hw', hwS⟩) huw
 obtain ⟨f, hf, hfS⟩ := key univ
 refine ⟨f, fun a c hac => ?_, fun v => (hf v).1, fun v w h => hfS v (mem_univ _) w (mem_univ _) h⟩
 by_contra hne
 exact Finset.disjoint_left.mp (hdisj a c hne) (hf a).1 (by rw [hac]; exact (hf c).1)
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
namespace DPMatching
open Finset
variable {α : Type*} [DecidableEq α] {H : SimpleGraph α} {β : ℕ}
theorem matching_step
  (hJ : ∀ X Y : Finset α, Disjoint X Y → β ≤ #X → β ≤ #Y → ∃ x ∈ X, ∃ y ∈ Y, H.Adj x y)
  (S V : Finset α) (hSV : Disjoint S V) (hcard : #S ≤ #V) :
  ∃ S' ⊆ S, #S < #S' + β ∧ ∃ μ : α → α, Set.InjOn μ S' ∧ ∀ x ∈ S', μ x ∈ V ∧ H.Adj x (μ x) := by
 classical
 let P : Finset α → Prop := fun T =>
  ∃ μ : α → α, Set.InjOn μ T ∧ ∀ x ∈ T, μ x ∈ V ∧ H.Adj x (μ x)
 obtain ⟨T, hT, hmax⟩ := exists_max_image (S.powerset.filter P) (fun T => #T)
  ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, id, by simp, by simp⟩⟩
 obtain ⟨hTS, μ, hinj, hμ⟩ := mem_filter.mp hT
 rw [mem_powerset] at hTS
 refine ⟨T, hTS, ?_, μ, hinj, hμ⟩
 by_contra hc
 rw [not_lt] at hc
 set X := S \ T
 set Y := V \ T.image μ
 have hTim : T.image μ ⊆ V := fun z hz => by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz; exact (hμ x hx).1
 have hX : β ≤ #X := by rw [card_sdiff_of_subset hTS]; omega
 have hY : β ≤ #Y := by
  rw [card_sdiff_of_subset hTim, card_image_of_injOn hinj]; omega
 have hXY : Disjoint X Y :=
  disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset hSV)
 obtain ⟨x, hxX, y, hyY, hxy⟩ := hJ X Y hXY hX hY
 obtain ⟨hxS, hxT⟩ := mem_sdiff.mp hxX
 obtain ⟨hyV, hyT⟩ := mem_sdiff.mp hyY
 have hnew : insert x T ∈ S.powerset.filter P := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hxS hTS),
   Function.update μ x y, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · rw [Function.update_self, Function.update_of_ne (show b ≠ a by rintro rfl; exact hxT hb)]
        at hab
      exact absurd (mem_image.mpr ⟨b, hb, hab.symm⟩) hyT
    · rw [Function.update_self, Function.update_of_ne (show a ≠ b by rintro rfl; exact hxT ha)]
        at hab
      exact absurd (mem_image.mpr ⟨a, ha, hab⟩) hyT
    · rw [Function.update_of_ne (show a ≠ x by rintro rfl; exact hxT ha),
        Function.update_of_ne (show b ≠ x by rintro rfl; exact hxT hb)] at hab
      exact hinj ha hb hab
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha'
    · rw [Function.update_self]; exact ⟨hyV, hxy⟩
    · rw [Function.update_of_ne (show a ≠ x by rintro rfl; exact hxT ha')]; exact hμ a ha'
 have := hmax _ hnew
 rw [card_insert_of_notMem hxT] at this
 omega
theorem matchings
  (hJ : ∀ X Y : Finset α, Disjoint X Y → β ≤ #X → β ≤ #Y → ∃ x ∈ X, ∃ y ∈ Y, H.Adj x y)
  (V₀ : Finset α) :
  ∀ (q : ℕ) (V : Fin q → Finset α), (∀ i, Disjoint V₀ (V i)) → (∀ i, #V₀ ≤ #(V i)) →
   ∃ S ⊆ V₀, #V₀ ≤ #S + q * β ∧
    ∀ i, ∃ μ : α → α, Set.InjOn μ S ∧ ∀ x ∈ S, μ x ∈ V i ∧ H.Adj x (μ x) := by
 intro q
 induction q with
 | zero => exact fun V _ _ => ⟨V₀, subset_rfl, by omega, fun i => i.elim0⟩
 | succ q ih =>
  intro V hd hc
  obtain ⟨S₁, hS₁, hS₁c, hμ₁⟩ := ih (fun j => V j.succ) (fun j => hd _) (fun j => hc _)
  obtain ⟨S', hS', hS'c, μ₀, hinj₀, hμ₀⟩ := matching_step hJ S₁ (V 0)
   (disjoint_of_subset_left hS₁ (hd 0)) ((card_le_card hS₁).trans (hc 0))
  refine ⟨S', hS'.trans hS₁, ?_, fun i => ?_⟩
  · have e : (q + 1) * β = q * β + β := by ring
    rw [e]; omega
  · induction i using Fin.cases with
    | zero => exact ⟨μ₀, hinj₀, hμ₀⟩
    | succ j =>
     obtain ⟨μ, hinj, hμ⟩ := hμ₁ j
     exact ⟨μ, hinj.mono (by exact_mod_cast hS'), fun x hx => hμ x (hS' hx)⟩
end DPMatching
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
namespace DPAssembly
open Finset DPTruncation
variable {α V β : Type*} [Fintype α] [DecidableEq α] [DecidableEq V] [Fintype β] [DecidableEq β]
def boxK (T : SimpleGraph β) (k : ℕ) : SimpleGraph (β × Fin k) :=
 SimpleGraph.fromRel fun a b => a.1 = b.1 ∨ T.Adj a.1 b.1
lemma boxK_adj {T : SimpleGraph β} {k : ℕ} {a b : β × Fin k} :
  (boxK T k).Adj a b ↔ a ≠ b ∧ (a.1 = b.1 ∨ T.Adj a.1 b.1) := by
 simp only [boxK, SimpleGraph.fromRel_adj]
 constructor
 · rintro ⟨h, h' | h'⟩
   · exact ⟨h, h'⟩
   · exact ⟨h, h'.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)⟩
 · rintro ⟨h, h'⟩; exact ⟨h, Or.inl h'⟩
theorem red_side (H : SimpleGraph α) (Rd Bl : SimpleGraph V) (B : α → Finset V)
  (t s k d m β₀ : ℕ) (T₁ : SimpleGraph β) [DecidableRel T₁.Adj] (hT₁ : T₁.IsTree) (r₁ : β)
  (hdeg₁ : T₁.maxDegree ≤ d) (hk : 0 < k) (ht : 0 < t)
  (hB : ∀ v, #(B v) = t) (hBd : ∀ u v, u ≠ v → Disjoint (B u) (B v))
  (hcol : ∀ u v x y, u ≠ v → (x = y ∨ H.Adj x y) → H.Adj x u → H.Adj y v →
   ∀ a ∈ B u, ∀ b ∈ B v, Rd.Adj a b ∨ Bl.Adj a b)
  (V₀ : Finset α) (P : Fin (2 * k) → Finset α)
  (hP0 : ∀ i, Disjoint V₀ (P i)) (hPd : ∀ i j, i ≠ j → Disjoint (P i) (P j))
  (hPc : ∀ i, #V₀ ≤ #(P i))
  (hred : ∀ i j, i ≠ j → ∀ u ∈ P i, ∀ v ∈ P j, ∀ X ⊆ B u, ∀ Y ⊆ B v, #X = s → #Y = s →
   ¬ ∀ a ∈ X, ∀ b ∈ Y, Bl.Adj a b)
  (hJ : ∀ X Y : Finset α, Disjoint X Y → β₀ ≤ #X → β₀ ≤ #Y → ∃ x ∈ X, ∃ y ∈ Y, H.Adj x y)
  (hFP : ∀ S ⊆ V₀, #V₀ ≤ #S + 2 * k * β₀ → ∃ φ : β → α, Function.Injective φ ∧
   (∀ x, φ x ∈ S) ∧ ∀ x y, T₁.Adj x y → H.Adj (φ x) (φ y))
  (hm : 0 < m.choose s)
  (hnum : 4 * (2 * k) * ((d + 1) * k) * ((s - 1) * t.choose s * t + t * m * m.choose s) ≤
   t * t * m.choose s) :
  ∃ f : β × Fin k → V, Function.Injective f ∧
   ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T₁.Adj x.1 y.1) → Rd.Adj (f x) (f y) := by
 classical
 obtain ⟨S, hSV, hSc, hμ⟩ := DPMatching.matchings hJ V₀ (2 * k) P hP0 hPc
 choose μ hμinj hμP using hμ
 obtain ⟨φ, hφi, hφS, hφa⟩ := hFP S hSV hSc
 set dep := rdep hT₁ r₁
 have hpar (x y : β) (hxy : T₁.Adj x y) : ¬ (Even (dep x) ↔ Even (dep y)) := by
  rcases (adj_iff_rpar hT₁ r₁ x y).mp hxy with ⟨hx, h⟩ | ⟨hy, h⟩
  · have := rdep_eq hT₁ r₁ hx; rw [h] at this
    simp only [dep, this, Nat.even_add_one]; tauto
  · have := rdep_eq hT₁ r₁ hy; rw [h] at this
    simp only [dep, this, Nat.even_add_one]; tauto
 let σ : β × Fin k → Fin (2 * k) := fun a =>
  if Even (dep a.1) then ⟨a.2.val, by omega⟩ else ⟨k + a.2.val, by omega⟩
 have hσ (a b : β × Fin k) (h : σ a = σ b) : (Even (dep a.1) ↔ Even (dep b.1)) ∧ a.2 = b.2 := by
  simp only [σ] at h
  split_ifs at h with ha hb hb <;> simp only [Fin.mk.injEq] at h
  · exact ⟨by tauto, Fin.ext h⟩
  · omega
  · omega
  · exact ⟨by tauto, Fin.ext (by omega)⟩
 let hub : β × Fin k → α := fun a => μ (σ a) (φ a.1)
 have hhubP (a : β × Fin k) : hub a ∈ P (σ a) := (hμP (σ a) _ (hφS a.1)).1
 have hhubA (a : β × Fin k) : H.Adj (φ a.1) (hub a) := (hμP (σ a) _ (hφS a.1)).2
 have hhub_ne (a b : β × Fin k) (hab : a ≠ b) : hub a ≠ hub b := by
  intro he
  by_cases hs : σ a = σ b
  · have h2 := (hσ a b hs).2
    have h1 : a.1 ≠ b.1 := fun h => hab (Prod.ext h h2)
    apply h1; apply hφi
    have : μ (σ a) (φ a.1) = μ (σ a) (φ b.1) := by
     change hub a = μ (σ a) (φ b.1); rw [he]; simp only [hub, hs]
    exact hμinj (σ a) (hφS a.1) (hφS b.1) this
  · exact Finset.disjoint_left.mp (hPd _ _ hs) (hhubP a) (he ▸ hhubP b)
 have hσ_ne (a b : β × Fin k) (hab : (boxK T₁ k).Adj a b) : σ a ≠ σ b := by
  obtain ⟨hne, h⟩ := boxK_adj.mp hab
  intro hs
  obtain ⟨hp, h2⟩ := hσ a b hs
  rcases h with h | h
  · exact hne (Prod.ext h h2)
  · exact hpar _ _ h hp
 let I : β × Fin k → Finset V := fun a => B (hub a)
 obtain ⟨f, hfi, hfI, hfa⟩ := DPBlowup.greedy_blowup (boxK T₁ k) Rd I t (2 * k)
  (Δ := (d + 1) * k) ht (Nat.mul_pos (Nat.succ_pos _) hk)
  (fun a => hB _) (fun a b hab => hBd _ _ (hhub_ne a b hab))
  (by
   intro a
   refine (card_le_card (t := ({a.1} ∪ T₁.neighborFinset a.1) ×ˢ (univ : Finset (Fin k)))
    fun b hb => ?_).trans ?_
   · obtain ⟨-, h⟩ := boxK_adj.mp (mem_filter.mp hb).2
     refine mem_product.mpr ⟨?_, mem_univ _⟩
     rcases h with h | h
     · exact mem_union_left _ (mem_singleton.mpr h.symm)
     · exact mem_union_right _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr h)
   · rw [card_product, card_univ, Fintype.card_fin]
     refine Nat.mul_le_mul_right _ ((card_union_le _ _).trans ?_)
     rw [card_singleton, SimpleGraph.card_neighborFinset_eq_degree]
     have := (T₁.degree_le_maxDegree a.1).trans hdeg₁
     omega)
  (by
   intro S' hS'
   obtain ⟨a, ha, hmax⟩ := S'.exists_max_image (fun a => dep a.1) hS'
   refine ⟨a, ha, (card_le_card (t := ({a.1} ∪ {rpar hT₁ r₁ a.1}) ×ˢ
    (univ : Finset (Fin k))) fun b hb => ?_).trans ?_⟩
   · obtain ⟨hbS, hab⟩ := mem_filter.mp hb
     obtain ⟨-, h⟩ := boxK_adj.mp hab
     refine mem_product.mpr ⟨?_, mem_univ _⟩
     rcases h with h | h
     · exact mem_union_left _ (mem_singleton.mpr h.symm)
     · rcases (adj_iff_rpar hT₁ r₁ a.1 b.1).mp h with ⟨-, hp⟩ | ⟨hb1, hp⟩
       · exact mem_union_right _ (mem_singleton.mpr hp.symm)
       · exfalso
         have e := rdep_eq hT₁ r₁ hb1
         rw [hp] at e
         have := hmax b hbS
         simp only [dep] at this
         omega
   · rw [card_product, card_univ, Fintype.card_fin]
     calc #({a.1} ∪ {rpar hT₁ r₁ a.1}) * k ≤ 2 * k :=
           Nat.mul_le_mul_right _ ((card_union_le _ _).trans (by simp))
       _ = 2 * k := rfl)
  (by
   intro a b hab
   have hs := hσ_ne a b hab
   have hno : ∀ X ⊆ I a, ∀ Y ⊆ I b, #X = s → #Y = s → ¬ ∀ x ∈ X, ∀ y ∈ Y, Bl.Adj x y :=
    hred _ _ hs _ (hhubP a) _ (hhubP b)
   have hk' := DPKST.kst_bound (fun x y => Bl.Adj x y) (I a) (I b) s m hno
   simp only [I, hB] at hk'
   have hsub : ((I a ×ˢ I b).filter fun e => ¬ Rd.Adj e.1 e.2) ⊆
     (I a ×ˢ I b).filter fun e => Bl.Adj e.1 e.2 := by
    intro e he
    obtain ⟨hmem, hnr⟩ := mem_filter.mp he
    obtain ⟨h1, h2⟩ := mem_product.mp hmem
    refine mem_filter.mpr ⟨hmem, ?_⟩
    have hxy : φ a.1 = φ b.1 ∨ H.Adj (φ a.1) (φ b.1) := by
     rcases (boxK_adj.mp hab).2 with h | h
     · exact Or.inl (by rw [h])
     · exact Or.inr (hφa _ _ h)
    exact (hcol _ _ _ _ (hhub_ne a b (boxK_adj.mp hab).1) hxy (hhubA a) (hhubA b)
     _ h1 _ h2).resolve_left hnr
   have hle := card_le_card hsub
   have hmain : 4 * (2 * k) * ((d + 1) * k) *
     #((I a ×ˢ I b).filter fun e => Bl.Adj e.1 e.2) * m.choose s ≤ t * t * m.choose s := by
    calc 4 * (2 * k) * ((d + 1) * k) * #((I a ×ˢ I b).filter fun e => Bl.Adj e.1 e.2) *
          m.choose s
        = 4 * (2 * k) * ((d + 1) * k) *
          (#((I a ×ˢ I b).filter fun e => Bl.Adj e.1 e.2) * m.choose s) := by ring
      _ ≤ 4 * (2 * k) * ((d + 1) * k) *
          ((s - 1) * t.choose s * t + t * m * m.choose s) := Nat.mul_le_mul_left _ hk'
      _ ≤ t * t * m.choose s := hnum
   have := Nat.le_of_mul_le_mul_right hmain hm
   calc 4 * (2 * k) * ((d + 1) * k) * #((I a ×ˢ I b).filter fun e => ¬ Rd.Adj e.1 e.2)
       ≤ 4 * (2 * k) * ((d + 1) * k) * #((I a ×ˢ I b).filter fun e => Bl.Adj e.1 e.2) :=
         Nat.mul_le_mul_left _ hle
     _ ≤ t * t := this)
 refine ⟨f, hfi, fun x y hxy => hfa x y (boxK_adj.mpr ?_)⟩
 rcases hxy with ⟨h1, h2⟩ | h
 · exact ⟨fun e => h2 (by rw [e]), Or.inl h1⟩
 · exact ⟨fun e => h.ne (by rw [e]), Or.inr h⟩
end DPAssembly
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
namespace DPCore
open Finset
theorem klwy_core {α V β₁ β₂ : Type*} [Fintype α] [DecidableEq α] [DecidableEq V]
  [Fintype β₁] [DecidableEq β₁] [Fintype β₂] [DecidableEq β₂]
  (H : SimpleGraph α) (Rd Bl : SimpleGraph V) (B : α → Finset V) (W : Finset α)
  (t s k d m M n β₀ : ℕ)
  (T₁ : SimpleGraph β₁) [DecidableRel T₁.Adj] (hT₁ : T₁.IsTree) (r₁ : β₁)
  (hdeg₁ : T₁.maxDegree ≤ d)
  (T₂ : SimpleGraph β₂) [DecidableRel T₂.Adj] (hT₂ : T₂.IsTree) (r₂ : β₂)
  (hdeg₂ : T₂.maxDegree ≤ d)
  (hk : 0 < k) (ht : 0 < t) (hn : 1 ≤ n) (hT₂n : Fintype.card β₂ ≤ n)
  (hs : (1 + d + d * d) * k ≤ s) (hst : s ≤ t)
  (hB : ∀ v, #(B v) = t) (hBd : ∀ u v, u ≠ v → Disjoint (B u) (B v))
  (hBc : ∀ v ∈ W, ∀ a ∈ B v, ∀ b ∈ B v, a ≠ b → Bl.Adj a b)
  (hcol : ∀ u v x y, u ≠ v → (x = y ∨ H.Adj x y) → H.Adj x u → H.Adj y v →
   ∀ a ∈ B u, ∀ b ∈ B v, Rd.Adj a b ∨ Bl.Adj a b)
  (hJ : ∀ X Y : Finset α, Disjoint X Y → β₀ ≤ #X → β₀ ≤ #Y → ∃ x ∈ X, ∃ y ∈ Y, H.Adj x y)
  (hFP : ∀ S ⊆ W, M ≤ #S + 2 * k * β₀ → ∃ φ : β₁ → α, Function.Injective φ ∧
   (∀ x, φ x ∈ S) ∧ ∀ x y, T₁.Adj x y → H.Adj (φ x) (φ y))
  (hW : M + (2 * k + 1) * ((d * d + d + 1 + 3) * (M + 2 * n)) < #W)
  (hm : 0 < m.choose s)
  (hnum : 4 * (2 * k) * ((d + 1) * k) * ((s - 1) * t.choose s * t + t * m * m.choose s) ≤
   t * t * m.choose s) :
  (∃ f : β₁ × Fin k → V, Function.Injective f ∧
   ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T₁.Adj x.1 y.1) → Rd.Adj (f x) (f y)) ∨
  (∃ f : β₂ × Fin k → V, Function.Injective f ∧
   ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T₂.Adj x.1 y.1) → Bl.Adj (f x) (f y)) := by
 classical
 let Link : α → α → Prop := fun u v => ∃ L₁ ⊆ B u, ∃ L₂ ⊆ B v,
  s ≤ #L₁ ∧ s ≤ #L₂ ∧ ∀ a ∈ L₁, ∀ b ∈ L₂, Bl.Adj a b
 let A : SimpleGraph α := SimpleGraph.fromRel Link
 have hA (u v : α) (h : A.Adj u v) : Link u v := by
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with h | ⟨L₁, h1, L₂, h2, h3, h4, h5⟩
  · exact h
  · exact ⟨L₂, h2, L₁, h1, h4, h3, fun a ha b hb => (h5 b hb a ha).symm⟩
 rcases DPDichotomy.multipartite_dichotomy (B := A) (d * d + d + 1) n M hn (2 * k + 1) W hW
  with ⟨W', hW'W, hne, hexp⟩ | ⟨U, hUW, hUM, hUd, hUa⟩
 · right
   exact DPBridge.expander_to_blue hT₂ r₂ k d s n hdeg₂ Bl B A hs hBd W'
    (fun v hv => hBc v (hW'W hv)) (fun v => by rw [hB]; exact hst)
    (fun u _ v _ h => hA u v h) hne hn hT₂n (DPBridge.isExpOn_oma hexp)
 · left
   obtain ⟨V₀, hV₀U, hV₀c⟩ := exists_subset_card_eq (hUM 0)
   let P : Fin (2 * k) → Finset α := fun i => U i.succ
   refine DPAssembly.red_side H Rd Bl B t s k d m β₀ T₁ hT₁ r₁ hdeg₁ hk ht hB hBd hcol V₀ P
    (fun i => disjoint_of_subset_left hV₀U (hUd 0 i.succ (Fin.succ_ne_zero i).symm))
    (fun i j hij => hUd _ _ (fun h => hij (Fin.succ_injective _ h)))
    (fun i => by rw [hV₀c]; exact hUM _) ?_ hJ ?_ hm hnum
   · intro i j hij u hu v hv X hX Y hY hXc hYc hall
     have hij' : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
     apply hUa _ _ hij' u hu v hv
     have huv : u ≠ v := fun e =>
      Finset.disjoint_left.mp (hUd _ _ hij') hu (e ▸ hv)
     exact (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨huv, Or.inl ⟨X, hX, Y, hY, hXc.ge, hYc.ge, hall⟩⟩
   · intro S hS hc
     exact hFP S (hS.trans (hV₀U.trans (hUW 0))) (by rw [hV₀c] at hc; exact hc)
end DPCore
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
theorem ramsey_diag (R₁ R₂ : SimpleGraph V) [DecidableRel R₁.Adj] (t : ℕ) (ht : 1 ≤ t)
  (X : Finset V) (hX : (2 * t - 2).choose (t - 1) ≤ #X)
  (hcov : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → R₁.Adj x y ∨ R₂.Adj x y) :
  ∃ Y ⊆ X, #Y = t ∧ (IsCl R₁ Y ∨ IsCl R₂ Y) := by
 have e : (t - 1) + (t - 1) = 2 * t - 2 := by omega
 rcases ramsey R₁ R₂ _ (t - 1) (t - 1) rfl X (by rw [e]; exact hX) hcov with
   ⟨Y, hY, hc, hcl⟩ | ⟨Y, hY, hc, hcl⟩
 · exact ⟨Y, hY, by omega, Or.inl hcl⟩
 · exact ⟨Y, hY, by omega, Or.inr hcl⟩
end DPRamsey
namespace DPBlobs
open Finset DPRamsey
theorem klwy_blobs {α V β₁ β₂ : Type*} [Fintype α] [DecidableEq α] [DecidableEq V]
  [Fintype β₁] [DecidableEq β₁] [Fintype β₂] [DecidableEq β₂]
  (H : SimpleGraph α) (Rd Bl : SimpleGraph V) (A : α → Finset V)
  (t s k d m M n β₀ : ℕ)
  (T₁ : SimpleGraph β₁) [DecidableRel T₁.Adj] (hT₁ : T₁.IsTree) (r₁ : β₁)
  (hdeg₁ : T₁.maxDegree ≤ d)
  (T₂ : SimpleGraph β₂) [DecidableRel T₂.Adj] (hT₂ : T₂.IsTree) (r₂ : β₂)
  (hdeg₂ : T₂.maxDegree ≤ d)
  (hk : 0 < k) (ht : 1 ≤ t) (hn : 1 ≤ n)
  (hT₁n : Fintype.card β₁ ≤ n) (hT₂n : Fintype.card β₂ ≤ n)
  (hs : (1 + d + d * d) * k ≤ s) (hst : s ≤ t)
  (hA : ∀ v, (2 * t - 2).choose (t - 1) ≤ #(A v))
  (hAd : ∀ u v, u ≠ v → Disjoint (A u) (A v))
  (hin : ∀ v, ∀ a ∈ A v, ∀ b ∈ A v, a ≠ b → Rd.Adj a b ∨ Bl.Adj a b)
  (hcol : ∀ u v x y, u ≠ v → (x = y ∨ H.Adj x y) → H.Adj x u → H.Adj y v →
   ∀ a ∈ A u, ∀ b ∈ A v, Rd.Adj a b ∨ Bl.Adj a b)
  (hJ : ∀ X Y : Finset α, Disjoint X Y → β₀ ≤ #X → β₀ ≤ #Y → ∃ x ∈ X, ∃ y ∈ Y, H.Adj x y)
  (hFP₁ : ∀ S : Finset α, M ≤ #S + 2 * k * β₀ → ∃ φ : β₁ → α, Function.Injective φ ∧
   (∀ x, φ x ∈ S) ∧ ∀ x y, T₁.Adj x y → H.Adj (φ x) (φ y))
  (hFP₂ : ∀ S : Finset α, M ≤ #S + 2 * k * β₀ → ∃ φ : β₂ → α, Function.Injective φ ∧
   (∀ x, φ x ∈ S) ∧ ∀ x y, T₂.Adj x y → H.Adj (φ x) (φ y))
  (hsize : 2 * (M + (2 * k + 1) * ((d * d + d + 1 + 3) * (M + 2 * n))) < Fintype.card α)
  (hm : 0 < m.choose s)
  (hnum : 4 * (2 * k) * ((d + 1) * k) * ((s - 1) * t.choose s * t + t * m * m.choose s) ≤
   t * t * m.choose s) :
  (∃ f : β₁ × Fin k → V, Function.Injective f ∧
   ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T₁.Adj x.1 y.1) → Rd.Adj (f x) (f y)) ∨
  (∃ f : β₂ × Fin k → V, Function.Injective f ∧
   ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T₂.Adj x.1 y.1) → Bl.Adj (f x) (f y)) := by
 classical
 have hpick (v : α) : ∃ Y ⊆ A v, #Y = t ∧ (IsCl Bl Y ∨ IsCl Rd Y) :=
  ramsey_diag Bl Rd t ht (A v) (hA v)
   (fun x hx y hy hxy => (hin v x hx y hy hxy).symm)
 choose B hBA hBt hBcl using hpick
 have hBd (u v : α) (h : u ≠ v) : Disjoint (B u) (B v) :=
  disjoint_of_subset_left (hBA u) (disjoint_of_subset_right (hBA v) (hAd u v h))
 have hcolB (u v x y : α) (h : u ≠ v) (hxy : x = y ∨ H.Adj x y) (hu : H.Adj x u)
   (hv : H.Adj y v) (a : V) (ha : a ∈ B u) (b : V) (hb : b ∈ B v) :
   Rd.Adj a b ∨ Bl.Adj a b :=
  hcol u v x y h hxy hu hv a (hBA u ha) b (hBA v hb)
 set Wb := univ.filter fun v => IsCl Bl (B v)
 set Wr := univ.filter fun v => ¬ IsCl Bl (B v)
 have hsum : #Wb + #Wr = Fintype.card α := by
  rw [card_filter_add_card_filter_not, card_univ]
 set X := M + (2 * k + 1) * ((d * d + d + 1 + 3) * (M + 2 * n))
 by_cases hb : X < #Wb
 ·
  exact DPCore.klwy_core H Rd Bl B Wb t s k d m M n β₀ T₁ hT₁ r₁ hdeg₁ T₂ hT₂ r₂ hdeg₂
   hk (by omega) hn hT₂n hs hst hBt hBd
   (fun v hv => (mem_filter.mp hv).2) hcolB hJ
   (fun S _ hS => hFP₁ S hS) hb hm hnum
 ·
  have hr : X < #Wr := by omega
  have := DPCore.klwy_core H Bl Rd B Wr t s k d m M n β₀ T₂ hT₂ r₂ hdeg₂ T₁ hT₁ r₁ hdeg₁
   hk (by omega) hn hT₁n hs hst hBt hBd
   (fun v hv => ((hBcl v).resolve_left (mem_filter.mp hv).2))
   (fun u v x y h hxy hu hv a ha b hb => (hcolB u v x y h hxy hu hv a ha b hb).symm) hJ
   (fun S _ hS => hFP₂ S hS) hr hm hnum
  exact this.symm
end DPBlobs
namespace DPBase
open Finset
theorem fp_of_joint {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (H : SimpleGraph α) [DecidableRel H.Adj] (β₀ d n : ℕ) (hn : 1 ≤ n)
  (hJ : ∀ X Y : Finset α, Disjoint X Y → β₀ ≤ #X → β₀ ≤ #Y → ∃ x ∈ X, ∃ y ∈ Y, H.Adj x y)
  (T : SimpleGraph β) [DecidableRel T.Adj] (hT : T.IsTree) (hdeg : T.maxDegree ≤ d)
  (hTn : Fintype.card β ≤ n) (S : Finset α) (hS : (d + 3) * (β₀ + 2 * n) + β₀ ≤ #S) :
  ∃ φ : β → α, Function.Injective φ ∧ (∀ x, φ x ∈ S) ∧
   ∀ x y, T.Adj x y → H.Adj (φ x) (φ y) := by
 classical
 have hpos : β₀ + 2 * n ≤ (d + 3) * (β₀ + 2 * n) := Nat.le_mul_of_pos_left _ (by omega)
 have hM : β₀ < #S := by omega
 rcases DPDichotomy.dichotomy_in (B := H) S d n β₀ hn hM with
  ⟨W', hW'S, hne, hexp⟩ | ⟨U, hUS, hUM, hUc, hUe⟩
 · have hE := OMA.expander_induce (DPBridge.isExpOn_oma hexp)
   obtain ⟨c⟩ := OMA.isContained_of_expander hE hn ⟨⟨_, hne.choose_spec⟩⟩ hT
    (fun v => by
     have h : #(univ.filter fun b => T.Adj v b) ≤ d :=
      (card_le_card fun b hb => (T.mem_neighborFinset _ _).mpr (mem_filter.mp hb).2).trans
       (by rw [SimpleGraph.card_neighborFinset_eq_degree]
           exact (T.degree_le_maxDegree v).trans hdeg)
     convert h) hTn
   exact ⟨fun x => (c x).1, fun x y h => c.injective (Subtype.ext h),
    fun x => hW'S (c x).2, fun x y h => (SimpleGraph.induce_adj).mp (c.toHom.map_adj h)⟩
 · exfalso
   set E := DPDichotomy.extIn H S U
   set R := S \ (U ∪ E)
   have hsub : U ∪ E ⊆ S := union_subset hUS (DPDichotomy.extIn_subset S U)
   have hR : β₀ ≤ #R := by
    have h1 : #R + #(U ∪ E) = #S := by
     rw [card_sdiff_of_subset hsub]; have := card_le_card hsub; omega
    have h2 : #(U ∪ E) ≤ (d + 3) * #U := by
     calc #(U ∪ E) ≤ #U + #E := card_union_le _ _
       _ ≤ #U + (d + 2) * #U := by omega
       _ = (d + 3) * #U := by ring
    have h3 : (d + 3) * #U ≤ (d + 3) * (β₀ + 2 * n) := Nat.mul_le_mul_left _ (by omega)
    omega
   have hdisj : Disjoint U R :=
    Finset.disjoint_left.mpr fun x hx hxR => (mem_sdiff.mp hxR).2 (mem_union_left _ hx)
   obtain ⟨x, hx, y, hy, hxy⟩ := hJ U R hdisj hUM hR
   obtain ⟨hyS, hyn⟩ := mem_sdiff.mp hy
   apply hyn
   apply mem_union_right
   simp only [E, DPDichotomy.extIn, DPDichotomy.nbr, mem_inter, mem_sdiff, mem_filter, mem_univ,
    true_and]
   exact ⟨⟨⟨x, hx, hxy⟩, fun hyU => hyn (mem_union_left _ hyU)⟩, hyS⟩
end DPBase
namespace DPConst
lemma choose_mul_le (L m : ℕ) (hL : 1 ≤ L) : ∀ s, 2 * s ≤ m →
  (L * m).choose s ≤ (2 * L) ^ s * m.choose s := by
 intro s
 induction s with
 | zero => intro _; simp
 | succ s ih =>
  intro hm
  have IH := ih (by omega)
  have e1 := Nat.choose_succ_right_eq (L * m) s
  have e2 := Nat.choose_succ_right_eq m s
  have hlin : L * m - s ≤ 2 * L * (m - s) := by
   calc L * m - s ≤ L * m := Nat.sub_le _ _
     _ ≤ L * (2 * (m - s)) := Nat.mul_le_mul_left L (by omega)
     _ = 2 * L * (m - s) := by ring
  have key : (L * m).choose (s + 1) * (s + 1) ≤ (2 * L) ^ (s + 1) * m.choose (s + 1) * (s + 1) := by
   rw [e1, mul_assoc, e2]
   calc (L * m).choose s * (L * m - s) ≤ (2 * L) ^ s * m.choose s * (L * m - s) :=
         Nat.mul_le_mul_right _ IH
     _ ≤ (2 * L) ^ s * m.choose s * (2 * L * (m - s)) := Nat.mul_le_mul_left _ hlin
     _ = (2 * L) ^ (s + 1) * (m.choose s * (m - s)) := by ring
  exact Nat.le_of_mul_le_mul_right key (Nat.succ_pos s)
theorem hnum_sat (k d s : ℕ) (hk : 1 ≤ k) :
  ∃ t m : ℕ, 1 ≤ t ∧ s ≤ t ∧ 0 < m.choose s ∧
   4 * (2 * k) * ((d + 1) * k) * ((s - 1) * t.choose s * t + t * m * m.choose s) ≤
    t * t * m.choose s := by
 set K₀ := 4 * (2 * k) * ((d + 1) * k)
 set L := 2 * K₀
 have hK₀ : 1 ≤ K₀ := by
  have : 1 ≤ (d + 1) * k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  simp only [K₀]; nlinarith
 have hL : 1 ≤ L := by omega
 set m := 2 * s + (s - 1) * (2 * L) ^ s + 1
 set t := L * m
 have hm2 : 2 * s ≤ m := by omega
 have hmsm : (s - 1) * (2 * L) ^ s ≤ m := by omega
 have hsm : s ≤ m := by omega
 have hmt : m ≤ t := Nat.le_mul_of_pos_left m (by omega)
 refine ⟨t, m, by omega, by omega, Nat.choose_pos hsm, ?_⟩
 set C := m.choose s
 have h1 : (s - 1) * t.choose s ≤ m * C := by
  calc (s - 1) * t.choose s ≤ (s - 1) * ((2 * L) ^ s * C) :=
        Nat.mul_le_mul_left _ (choose_mul_le L m hL s hm2)
    _ = ((s - 1) * (2 * L) ^ s) * C := by ring
    _ ≤ m * C := Nat.mul_le_mul_right _ hmsm
 calc K₀ * ((s - 1) * t.choose s * t + t * m * C)
     ≤ K₀ * (m * C * t + t * m * C) :=
       Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right t h1) _)
   _ = t * t * C := by simp only [t, L]; ring
end DPConst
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
lemma Qpairs_subset {U W : Finset (Fin N)} (h : Disjoint U W) : Qpairs U W ⊆ Epairs N := by
 intro e he
 obtain ⟨⟨u, w⟩, hp, rfl⟩ := mem_image.mp he
 obtain ⟨hu, hw⟩ := mem_product.mp hp
 refine mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨mem_univ _, mem_univ _⟩, ?_⟩
 rw [Sym2.mk_isDiag_iff]
 intro e
 exact Finset.disjoint_left.mp h hu (by rw [e]; exact hw)
end DPUpper
namespace DPUpper
open Finset
variable {N : ℕ}
lemma card_Qpairs {X Y : Finset (Fin N)} (h : Disjoint X Y) : #(Qpairs X Y) = #X * #Y := by
 rw [Qpairs, card_image_of_injOn, card_product]
 intro p hp p' hp' e
 obtain ⟨h1, h2⟩ := mem_product.mp (mem_coe.mp hp)
 obtain ⟨h1', h2'⟩ := mem_product.mp (mem_coe.mp hp')
 rcases Sym2.eq_iff.mp e with ⟨e1, e2⟩ | ⟨e1, e2⟩
 · exact Prod.ext e1 e2
 · exact absurd (e1 ▸ h1) (Finset.disjoint_left.mp h · h2')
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
theorem srl_iterate {q m₀ ε θ p : ℝ} (hb : Bounded G q m₀) (hq : 0 ≤ q) (hp : 0 ≤ p)
  (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ : 0 ≤ θ) (hθε : θ ≤ ε / 2) (hθ4 : θ / ε ≤ 1 / 4)
  (hdevθ : 4 * (θ / ε) * q + 4 * θ * q ≤ ε * p / 2) (n : ℝ) (hn : (Fintype.card α : ℝ) ≤ n)
  (g : ℝ) (hg : g = ε ^ 5 * p ^ 2 * n ^ 2 / 1024 - 4 * θ * q ^ 2 * n ^ 2) :
  ∀ r : ℕ, ∀ (F : Finset (Finset α)) (m : ℕ), ((F : Set (Finset α)).PairwiseDisjoint id) →
   (∀ x ∈ F, #x = m) → Adm m₀ ε θ r #F m → n / 2 + r * θ * n ≤ #F * m →
   q ^ 2 * n ^ 2 - (r + 1) * g < en G F.offDiag →
   ∃ (F' : Finset (Finset α)) (m' : ℕ), ((F' : Set (Finset α)).PairwiseDisjoint id) ∧
    (∀ x ∈ F', #x = m') ∧ m₀ ≤ ε * m' ∧ n / 2 ≤ #F' * m' ∧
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
    have hcov' : n / 2 ≤ #F * m := by simpa using hcov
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
namespace DPEnergy
open Finset
set_option maxHeartbeats 4000000 in
theorem sparse_regularity (ε b : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 ≤ b) (t₀ : ℕ)
  (ht₀ : 8 ≤ t₀) : ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ (α : Type) [Fintype α] [DecidableEq α]
   (G : SimpleGraph α) [DecidableRel G.Adj] (p : ℝ), 0 < p → n₀ ≤ Fintype.card α →
   Bounded G (b * p) (η * Fintype.card α) →
   ∃ (F : Finset (Finset α)) (m : ℕ), ((F : Set (Finset α)).PairwiseDisjoint id) ∧
    (∀ x ∈ F, #x = m) ∧ η * Fintype.card α ≤ ε * m ∧ (Fintype.card α : ℝ) / 2 ≤ #F * m ∧
    (#(irr G ε p F) : ℝ) < ε * #F ^ 2 ∧ (m : ℝ) ≤ Fintype.card α / t₀ := by
 set θ : ℝ := ε ^ 5 / (8192 * (b + 1) ^ 2)
 have hb1 : (0 : ℝ) < b + 1 := by linarith
 have hb1' : (1 : ℝ) ≤ (b + 1) ^ 2 := by nlinarith
 have hθ : 0 < θ := by positivity
 have hε5 : ε ^ 5 ≤ ε := by
  calc ε ^ 5 = ε * ε ^ 4 := by ring
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hε.le hε1) hε.le
    _ = ε := mul_one ε
 have hθle : θ ≤ ε ^ 5 / 8192 := div_le_div_of_nonneg_left (by positivity) (by norm_num)
   (by nlinarith)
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
   have : 4 * θ * b ^ 2 = ε ^ 5 * b ^ 2 / (2048 * (b + 1) ^ 2) := by simp only [θ]; field_simp; ring
   calc 4 * θ * (b * p) ^ 2 * n ^ 2 = (4 * θ * b ^ 2) * (p ^ 2 * n ^ 2) := by ring
     _ = ε ^ 5 * b ^ 2 / (2048 * (b + 1) ^ 2) * (p ^ 2 * n ^ 2) := by rw [this]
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
 have hcovR : n / 2 + R * θ * n ≤ #F₀ * m₁ := by
  have hR : (R : ℝ) ≤ 2048 * (b + 1) ^ 2 / ε ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h1 : (R : ℝ) * θ ≤ 1 / 4 + θ := by
   calc (R : ℝ) * θ ≤ (2048 * (b + 1) ^ 2 / ε ^ 5 + 1) * θ := mul_le_mul_of_nonneg_right hR hθ.le
     _ = 1 / 4 + θ := by simp only [θ]; field_simp; ring
  have h2 : θ ≤ 1 / 8 := le_trans hθle (by nlinarith)
  have h3 : (m₁ : ℝ) ≤ n / 8 := le_trans hm₁le (div_le_div_of_nonneg_left hnpos.le (by norm_num) ht₀R)
  nlinarith
 have hθε : θ ≤ ε / 2 := le_trans hθle (by nlinarith)
 have hθ4 : θ / ε ≤ 1 / 4 := by
  rw [div_le_iff₀ hε]; nlinarith
 have hdevθ : 4 * (θ / ε) * (b * p) + 4 * θ * (b * p) ≤ ε * p / 2 := by
  have hbb : b ≤ (b + 1) ^ 2 := by nlinarith
  have e1 : 4 * (θ / ε) * b = ε ^ 4 * b / (2048 * (b + 1) ^ 2) := by simp only [θ]; field_simp; ring
  have e2 : 4 * θ * b = ε ^ 5 * b / (2048 * (b + 1) ^ 2) := by simp only [θ]; field_simp; ring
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
  calc 4 * (θ / ε) * (b * p) + 4 * θ * (b * p) = (4 * (θ / ε) * b) * p + (4 * θ * b) * p := by ring
    _ = (ε ^ 4 * b / (2048 * (b + 1) ^ 2)) * p + (ε ^ 5 * b / (2048 * (b + 1) ^ 2)) * p := by
        rw [e1, e2]
    _ ≤ (ε / 4) * p + (ε / 4) * p := by gcongr
    _ = ε * p / 2 := by ring
 have hbp : 0 ≤ b * p := by positivity
 obtain ⟨F, m, hFd, hFm, hεm, hcov, hreg, hmle⟩ := srl_iterate hbd hbp hp.le hε hε1 hθ.le hθε hθ4 hdevθ
  n le_rfl g rfl R F₀ m₁ hF₀d hF₀m hadm hcovR hRg
 refine ⟨F, m, hFd, hFm, hεm, hcov, hreg, ?_⟩
 have : (m : ℝ) ≤ m₁ := by exact_mod_cast hmle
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
theorem markov_lower (E Q : Finset β) (hQ : Q ⊆ E) {p l : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
  (hl0 : 0 < l) (hl1 : l ≤ 1) (k : ℕ) :
  ∑ S ∈ E.powerset.filter (fun S => #(S ∩ Q) ≤ k), wt E p S ≤ (1 - p + p * l) ^ #Q / l ^ k := by
 have hlk : 0 < l ^ k := pow_pos hl0 k
 rw [le_div_iff₀ hlk, sum_mul]
 calc ∑ S ∈ E.powerset.filter (fun S => #(S ∩ Q) ≤ k), wt E p S * l ^ k
     ≤ ∑ S ∈ E.powerset.filter (fun S => #(S ∩ Q) ≤ k), wt E p S * l ^ #(S ∩ Q) :=
       sum_le_sum fun S hS => mul_le_mul_of_nonneg_left
         (pow_le_pow_of_le_one hl0.le hl1 (mem_filter.mp hS).2) (wt_nonneg hp0 hp1 S)
   _ ≤ ∑ S ∈ E.powerset, wt E p S * l ^ #(S ∩ Q) :=
       sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
         mul_nonneg (wt_nonneg hp0 hp1 S) (pow_nonneg hl0.le _)
   _ = (1 - p + p * l) ^ #Q := mgf E Q hQ p l
end DPChernoff
namespace DPChernoff
theorem tail_upper (p γ : ℝ) (q k : ℕ) (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
  (hk : (1 + γ) * p * q ≤ k) :
  (1 - p + p * (1 + γ / 2)) ^ q / (1 + γ / 2) ^ k ≤ Real.exp (-(γ ^ 2 * p * q / 6)) := by
 have hl : (0 : ℝ) < 1 + γ / 2 := by linarith
 have h1 : (1 - p + p * (1 + γ / 2)) ^ q ≤ Real.exp (p * γ / 2 * q) := by
  have : 1 - p + p * (1 + γ / 2) = p * γ / 2 + 1 := by ring
  rw [this]
  calc (p * γ / 2 + 1) ^ q ≤ (Real.exp (p * γ / 2)) ^ q :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) q
    _ = Real.exp (p * γ / 2 * q) := by rw [← Real.exp_nat_mul]; ring_nf
 have hlog : γ / (2 + γ) ≤ Real.log (1 + γ / 2) := by
  have := Real.one_sub_inv_le_log_of_pos hl
  have e : 1 - (1 + γ / 2)⁻¹ = γ / (2 + γ) := by field_simp; ring
  linarith
 have h2 : Real.exp (γ / (2 + γ) * k) ≤ (1 + γ / 2) ^ k := by
  calc Real.exp (γ / (2 + γ) * k) ≤ Real.exp (Real.log (1 + γ / 2) * k) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg _))
    _ = (1 + γ / 2) ^ k := by rw [mul_comm, Real.exp_nat_mul, Real.exp_log hl]
 have hpos : (0 : ℝ) < (1 + γ / 2) ^ k := pow_pos hl k
 calc (1 - p + p * (1 + γ / 2)) ^ q / (1 + γ / 2) ^ k
     ≤ Real.exp (p * γ / 2 * q) / Real.exp (γ / (2 + γ) * k) :=
       div_le_div₀ (by positivity) h1 (Real.exp_pos _) h2
   _ = Real.exp (p * γ / 2 * q - γ / (2 + γ) * k) := by rw [← Real.exp_sub]
   _ ≤ Real.exp (-(γ ^ 2 * p * q / 6)) := by
       apply Real.exp_le_exp.mpr
       have h3 : γ / (2 + γ) * ((1 + γ) * p * q) ≤ γ / (2 + γ) * k :=
         mul_le_mul_of_nonneg_left hk (by positivity)
       have h2g : (2 + γ) ≠ 0 := by linarith
       have h4 : p * γ / 2 * q - γ / (2 + γ) * ((1 + γ) * p * q) = -(γ ^ 2 * p * q / (2 * (2 + γ))) := by
         field_simp; ring
       have h5 : γ ^ 2 * p * q / 6 ≤ γ ^ 2 * p * q / (2 * (2 + γ)) :=
         div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
       linarith
theorem tail_lower (p γ : ℝ) (q k : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
  (hk : (k : ℝ) ≤ (1 - γ) * p * q) :
  (1 - p + p * (1 - γ / 2)) ^ q / (1 - γ / 2) ^ k ≤ Real.exp (-(γ ^ 2 * p * q / 4)) := by
 have hl : (0 : ℝ) < 1 - γ / 2 := by linarith
 have h1 : (1 - p + p * (1 - γ / 2)) ^ q ≤ Real.exp (-(p * γ / 2) * q) := by
  have : 1 - p + p * (1 - γ / 2) = -(p * γ / 2) + 1 := by ring
  rw [this]
  have hb : 0 ≤ -(p * γ / 2) + 1 := by nlinarith [mul_le_mul hp1 hγ1 hγ0 zero_le_one]
  calc (-(p * γ / 2) + 1) ^ q ≤ (Real.exp (-(p * γ / 2))) ^ q :=
        pow_le_pow_left₀ hb (Real.add_one_le_exp _) q
    _ = Real.exp (-(p * γ / 2) * q) := by rw [← Real.exp_nat_mul]; ring_nf
 have hlog : -(γ / (2 - γ)) ≤ Real.log (1 - γ / 2) := by
  have := Real.one_sub_inv_le_log_of_pos hl
  have h2g : (2 - γ) ≠ 0 := by linarith
  have e : 1 - (1 - γ / 2)⁻¹ = -(γ / (2 - γ)) := by
   have : (1 - γ / 2) = (2 - γ) / 2 := by ring
   rw [this, inv_div]
   field_simp
   ring
  linarith
 have h2 : Real.exp (-(γ / (2 - γ)) * k) ≤ (1 - γ / 2) ^ k := by
  calc Real.exp (-(γ / (2 - γ)) * k) ≤ Real.exp (Real.log (1 - γ / 2) * k) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg _))
    _ = (1 - γ / 2) ^ k := by rw [mul_comm, Real.exp_nat_mul, Real.exp_log hl]
 have hpos : (0 : ℝ) < (1 - γ / 2) ^ k := pow_pos hl k
 calc (1 - p + p * (1 - γ / 2)) ^ q / (1 - γ / 2) ^ k
     ≤ Real.exp (-(p * γ / 2) * q) / Real.exp (-(γ / (2 - γ)) * k) :=
       div_le_div₀ (Real.exp_pos _).le h1 (Real.exp_pos _) h2
   _ = Real.exp (-(p * γ / 2) * q - -(γ / (2 - γ)) * k) := by rw [← Real.exp_sub]
   _ ≤ Real.exp (-(γ ^ 2 * p * q / 4)) := by
       apply Real.exp_le_exp.mpr
       have h3 : γ / (2 - γ) * k ≤ γ / (2 - γ) * ((1 - γ) * p * q) :=
         mul_le_mul_of_nonneg_left hk (div_nonneg hγ0 (by linarith))
       have h2g : (2 - γ) ≠ 0 := by linarith
       have h4 : -(p * γ / 2) * q + γ / (2 - γ) * ((1 - γ) * p * q) =
           -(γ ^ 2 * p * q / (2 * (2 - γ))) := by
         field_simp; ring
       have h5 : γ ^ 2 * p * q / 4 ≤ γ ^ 2 * p * q / (2 * (2 - γ)) :=
         div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
       linarith
end DPChernoff
namespace DPReduced2
open Finset DPRamsey
theorem mono_parts {V : Type*} [Fintype V] [DecidableEq V] (Gd Rd Bl : SimpleGraph V) [DecidableRel Gd.Adj]
  [DecidableRel Rd.Adj] (s r : ℕ) (hs : 1 ≤ s) (hr : 0 < r)
  (hR : (2 * s - 2).choose (s - 1) ≤ r + 1)
  (hcov : ∀ x y, Gd.Adj x y → Rd.Adj x y ∨ Bl.Adj x y)
  (hmany : (r - 1) * Fintype.card V ^ 2 + r ^ 3 < 2 * r * #Gd.edgeFinset) :
  ∃ Y : Finset V, #Y = s ∧ Gd.IsClique (Y : Set V) ∧ (IsCl Rd Y ∨ IsCl Bl Y) := by
 obtain ⟨X, hX⟩ := clique_of_many_edges Gd r hr hmany
 obtain ⟨Y, hYX, hYc, hYm⟩ := ramsey_diag Rd Bl s hs X (by rw [hX.card_eq]; exact hR)
   (fun x hx y hy hxy => hcov x y (hX.isClique hx hy hxy))
 exact ⟨Y, hYc, hX.isClique.subset (by exact_mod_cast hYX), hYm⟩
end DPReduced2
namespace DPCaseOne
open Finset DPEnergy DPRamsey
variable {α : Type*} [Fintype α] [DecidableEq α]
lemma density_sdiff (H R : SimpleGraph α) [DecidableRel H.Adj] [DecidableRel R.Adj] (hRH : R ≤ H)
  (U W : Finset α) :
  ((H \ R).edgeDensity U W : ℝ) = (H.edgeDensity U W : ℝ) - R.edgeDensity U W := by
 have hsub : R.interedges U W ⊆ H.interedges U W := fun e he => by
  rw [SimpleGraph.interedges_def, mem_filter] at he ⊢
  exact ⟨he.1, hRH he.2⟩
 have hset : (H \ R).interedges U W = H.interedges U W \ R.interedges U W := by
  ext e
  simp only [SimpleGraph.interedges_def, mem_filter, mem_sdiff, SimpleGraph.sdiff_adj]
  tauto
 simp only [SimpleGraph.edgeDensity_def]
 rw [hset, card_sdiff_of_subset hsub]
 push_cast [Nat.cast_sub (card_le_card hsub)]
 ring
theorem reg_sdiff (H R : SimpleGraph α) [DecidableRel H.Adj] [DecidableRel R.Adj] (hRH : R ≤ H)
  (ε p : ℝ) (hε : 0 ≤ ε) (x y : Finset α) (hH : Reg H ε p x y) (hR : Reg R ε p x y) :
  Reg (H \ R) (2 * ε) p x y := by
 rintro ⟨U, hU, W, hW, h1, h2, hdev⟩
 have h1' : ε * #x ≤ #U := le_trans (by nlinarith [(Nat.cast_nonneg #x : (0 : ℝ) ≤ #x)]) h1
 have h2' : ε * #y ≤ #W := le_trans (by nlinarith [(Nat.cast_nonneg #y : (0 : ℝ) ≤ #y)]) h2
 have aH : |(H.edgeDensity U W : ℝ) - H.edgeDensity x y| < ε * p := by
  by_contra hc; exact hH ⟨U, hU, W, hW, h1', h2', not_lt.mp hc⟩
 have aR : |(R.edgeDensity U W : ℝ) - R.edgeDensity x y| < ε * p := by
  by_contra hc; exact hR ⟨U, hU, W, hW, h1', h2', not_lt.mp hc⟩
 rw [density_sdiff H R hRH, density_sdiff H R hRH] at hdev
 have : |((H.edgeDensity U W : ℝ) - R.edgeDensity U W) - (H.edgeDensity x y - R.edgeDensity x y)| ≤
   |(H.edgeDensity U W : ℝ) - H.edgeDensity x y| + |(R.edgeDensity U W : ℝ) - R.edgeDensity x y| := by
  have e : ((H.edgeDensity U W : ℝ) - R.edgeDensity U W) - (H.edgeDensity x y - R.edgeDensity x y) =
    ((H.edgeDensity U W : ℝ) - H.edgeDensity x y) - ((R.edgeDensity U W : ℝ) - R.edgeDensity x y) := by
   ring
  rw [e]; exact abs_sub _ _
 linarith
set_option maxHeartbeats 4000000 in
theorem case_one (H R : SimpleGraph α) [DecidableRel H.Adj] [DecidableRel R.Adj] (hRH : R ≤ H)
  (p ε γ : ℝ) (hp : 0 ≤ p) (hε : 0 ≤ ε) (hγ : γ ≤ 1 / 3)
  (F : Finset (Finset α)) (s r : ℕ) (hs : 1 ≤ s) (hr : 0 < r)
  (hR : (2 * s - 2).choose (s - 1) ≤ r + 1) (hεr : 4 * r * ε ≤ 1) (ht : 4 * r ^ 2 ≤ #F)
  (hirr : (#(irr R ε p F) : ℝ) < ε * #F ^ 2)
  (hHreg : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Reg H ε p x y)
  (hHden : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → (1 - γ) * p ≤ (H.edgeDensity x y : ℝ)) :
  ∃ Y ⊆ F, #Y = s ∧
   ((∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → Reg R ε p x y ∧ p / 3 ≤ (R.edgeDensity x y : ℝ)) ∨
    (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → Reg (H \ R) (2 * ε) p x y ∧
     p / 3 ≤ ((H \ R).edgeDensity x y : ℝ))) := by
 classical
 let V := {x // x ∈ F}
 let good : V → V → Prop := fun x y => x ≠ y ∧ Reg R ε p x.1 y.1 ∧ Reg R ε p y.1 x.1
 let Gd : SimpleGraph V := SimpleGraph.fromRel good
 have hGd (x y : V) : Gd.Adj x y ↔ good x y := by
  simp only [Gd, SimpleGraph.fromRel_adj, good]
  constructor
  · rintro ⟨h, (⟨-, a, b⟩ | ⟨-, a, b⟩)⟩
    · exact ⟨h, a, b⟩
    · exact ⟨h, b, a⟩
  · rintro ⟨h, a, b⟩; exact ⟨h, Or.inl ⟨h, a, b⟩⟩
 let Rd : SimpleGraph V := SimpleGraph.fromRel fun x y => good x y ∧ p / 3 ≤ (R.edgeDensity x.1 y.1 : ℝ)
 let Bl : SimpleGraph V := SimpleGraph.fromRel fun x y => good x y ∧ (R.edgeDensity x.1 y.1 : ℝ) < p / 3
 have hcomm (x y : V) : (R.edgeDensity x.1 y.1 : ℝ) = R.edgeDensity y.1 x.1 := by
  rw [SimpleGraph.edgeDensity_comm]
 have hcov : ∀ x y, Gd.Adj x y → Rd.Adj x y ∨ Bl.Adj x y := by
  intro x y hxy
  have hg := (hGd x y).mp hxy
  by_cases h : p / 3 ≤ (R.edgeDensity x.1 y.1 : ℝ)
  · left; exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hg.1, Or.inl ⟨hg, h⟩⟩
  · right; exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hg.1, Or.inl ⟨hg, not_le.mp h⟩⟩
 have hcardV : Fintype.card V = #F := Fintype.card_coe F
 have hedges : (#F : ℝ) ^ 2 - #F - 2 * #(irr R ε p F) ≤ 2 * #Gd.edgeFinset := by
  have hdeg := Gd.sum_degrees_eq_twice_card_edges
  have hbad : #((univ : Finset (V × V)).filter fun xy => xy.1 ≠ xy.2 ∧ ¬ Gd.Adj xy.1 xy.2) ≤
    2 * #(irr R ε p F) := by
   have hsub : ((univ : Finset (V × V)).filter fun xy => xy.1 ≠ xy.2 ∧ ¬ Gd.Adj xy.1 xy.2) ⊆
     ((univ : Finset (V × V)).filter fun xy => xy.1 ≠ xy.2 ∧ ¬ Reg R ε p xy.1.1 xy.2.1) ∪
     ((univ : Finset (V × V)).filter fun xy => xy.1 ≠ xy.2 ∧ ¬ Reg R ε p xy.2.1 xy.1.1) := by
    intro xy hxy
    obtain ⟨-, hne, hna⟩ := mem_filter.mp hxy
    rw [hGd] at hna
    simp only [good, not_and_or, not_not] at hna
    rcases hna with h | h | h
    · exact absurd h hne
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hne, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hne, h⟩)
   have hinj1 : #((univ : Finset (V × V)).filter fun xy => xy.1 ≠ xy.2 ∧ ¬ Reg R ε p xy.1.1 xy.2.1)
     ≤ #(irr R ε p F) := by
    refine card_le_card_of_injOn (fun xy => (xy.1.1, xy.2.1)) (fun xy hxy => ?_) ?_
    · obtain ⟨-, hne, hn⟩ := mem_filter.mp (mem_coe.mp hxy)
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_offDiag.mpr ⟨xy.1.2, xy.2.2, fun h => hne (Subtype.ext h)⟩, hn⟩)
    · intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
   have hinj2 : #((univ : Finset (V × V)).filter fun xy => xy.1 ≠ xy.2 ∧ ¬ Reg R ε p xy.2.1 xy.1.1)
     ≤ #(irr R ε p F) := by
    refine card_le_card_of_injOn (fun xy => (xy.2.1, xy.1.1)) (fun xy hxy => ?_) ?_
    · obtain ⟨-, hne, hn⟩ := mem_filter.mp (mem_coe.mp hxy)
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_offDiag.mpr ⟨xy.2.2, xy.1.2, fun h => hne (Subtype.ext h.symm)⟩, hn⟩)
    · intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.2) (Subtype.ext h.1)
   exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  have hsplit : #((univ : Finset (V × V)).filter fun xy => xy.1 ≠ xy.2) =
    #((univ : Finset (V × V)).filter fun xy => Gd.Adj xy.1 xy.2) +
    #((univ : Finset (V × V)).filter fun xy => xy.1 ≠ xy.2 ∧ ¬ Gd.Adj xy.1 xy.2) := by
   rw [← card_union_of_disjoint]
   · congr 1; ext xy
     simp only [mem_filter, mem_univ, true_and, mem_union]
     constructor
     · intro h; by_cases ha : Gd.Adj xy.1 xy.2
       · exact Or.inl ha
       · exact Or.inr ⟨h, ha⟩
     · rintro (h | ⟨h, -⟩)
       · exact h.ne
       · exact h
   · exact disjoint_filter.mpr fun xy _ h1 h2 => h2.2 h1
  have hdist : #((univ : Finset (V × V)).filter fun xy => xy.1 ≠ xy.2) = #F * #F - #F := by
   have : ((univ : Finset (V × V)).filter fun xy => xy.1 ≠ xy.2) = (univ : Finset V).offDiag := by
    ext xy; simp [mem_offDiag]
   rw [this, offDiag_card, card_univ, hcardV]
  have hadj : #((univ : Finset (V × V)).filter fun xy => Gd.Adj xy.1 xy.2) = ∑ v, Gd.degree v := by
   rw [card_filter, ← univ_product_univ, sum_product]
   refine sum_congr rfl fun v _ => ?_
   rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_filter]
   congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  have hF2 : #F ≤ #F * #F := Nat.le_mul_self _
  have : #F * #F - #F ≤ 2 * #Gd.edgeFinset + 2 * #(irr R ε p F) := by
   rw [← hdeg, ← hadj, ← hdist, hsplit]; omega
  have : ((#F * #F - #F : ℕ) : ℝ) ≤ 2 * #Gd.edgeFinset + 2 * #(irr R ε p F) := by exact_mod_cast this
  push_cast [Nat.cast_sub hF2] at this
  have hsq : ((#F : ℝ)) ^ 2 = #F * #F := sq _
  linarith
 have hmany : (r - 1) * Fintype.card V ^ 2 + r ^ 3 < 2 * r * #Gd.edgeFinset := by
  rw [hcardV]
  have htR : (4 * r ^ 2 : ℝ) ≤ #F := by exact_mod_cast ht
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hεR : 4 * (r : ℝ) * ε ≤ 1 := hεr
  have key : ((r - 1 : ℕ) : ℝ) * (#F : ℝ) ^ 2 + (r : ℝ) ^ 3 < 2 * r * (#Gd.edgeFinset : ℝ) := by
   push_cast [Nat.cast_sub (show 1 ≤ r from hr)]
   have h1 : (r : ℝ) * ((#F : ℝ) ^ 2 - #F - 2 * ε * #F ^ 2) ≤ 2 * r * #Gd.edgeFinset := by
    have hle : (#F : ℝ) ^ 2 - #F - 2 * ε * #F ^ 2 ≤ 2 * #Gd.edgeFinset := by
     have := hirr.le; linarith [hedges]
    have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ r)
    linarith
   have hF0 : (0 : ℝ) < #F := by nlinarith
   have h2 : ((r : ℝ) - 1) * (#F : ℝ) ^ 2 + (r : ℝ) ^ 3 < (r : ℝ) * ((#F : ℝ) ^ 2 - #F - 2 * ε * #F ^ 2) := by
    have : 2 * (r : ℝ) * ε ≤ 1 / 2 := by linarith
    have h3 : (r : ℝ) * #F + (r : ℝ) ^ 3 < (#F : ℝ) ^ 2 / 2 := by nlinarith
    nlinarith
   linarith
  exact_mod_cast key
 obtain ⟨Y, hYs, hYcl, hYmono⟩ := DPReduced2.mono_parts Gd Rd Bl s r hs hr hR hcov hmany
 refine ⟨Y.map (Function.Embedding.subtype _), fun z hz => ?_, by rw [card_map]; exact hYs, ?_⟩
 · obtain ⟨y, -, rfl⟩ := mem_map.mp hz; exact y.2
 rcases hYmono with hred | hblue
 · left
   intro a ha b hb hab
   obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
   obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
   have hxy : x ≠ y := fun h => hab (by rw [h])
   show Reg R ε p x.1 y.1 ∧ p / 3 ≤ (R.edgeDensity x.1 y.1 : ℝ)
   have h := (SimpleGraph.fromRel_adj _ _ _).mp (hred x hx y hy hxy)
   rcases h.2 with ⟨hg, hd⟩ | ⟨hg, hd⟩
   · exact ⟨hg.2.1, hd⟩
   · exact ⟨hg.2.2, by rw [hcomm]; exact hd⟩
 · right
   intro a ha b hb hab
   obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
   obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
   have hxy : x ≠ y := fun h => hab (by rw [h])
   have hxyv : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
   show Reg (H \ R) (2 * ε) p x.1 y.1 ∧ p / 3 ≤ ((H \ R).edgeDensity x.1 y.1 : ℝ)
   have h := (SimpleGraph.fromRel_adj _ _ _).mp (hblue x hx y hy hxy)
   have hregR : Reg R ε p x.1 y.1 ∧ (R.edgeDensity x.1 y.1 : ℝ) < p / 3 := by
    rcases h.2 with ⟨hg, hd⟩ | ⟨hg, hd⟩
    · exact ⟨hg.2.1, hd⟩
    · exact ⟨hg.2.2, by rw [hcomm]; exact hd⟩
   refine ⟨reg_sdiff H R hRH ε p hε x.1 y.1 (hHreg _ x.2 _ y.2 hxyv) hregR.1, ?_⟩
   rw [density_sdiff H R hRH]
   have := hHden _ x.2 _ y.2 hxyv
   have hγp : γ * p ≤ p / 3 := by nlinarith
   linarith [hregR.2]
end DPCaseOne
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
end DPKLR
namespace DPKLR
noncomputable def CsSeq (C q x : ℝ) : ℕ → ℕ
 | 0 => ⌈C / q⌉₊
 | 1 => ⌈C / q⌉₊
 | j + 2 => max 1 ⌈4 * (CsSeq C q x (j + 1) : ℝ) / (q * x)⌉₊
end DPKLR
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
lemma pair_count_eq (A B : Finset (Fin N)) (hAB : Disjoint A B) (S : Finset (Sym2 (Fin N))) :
  #((A ×ˢ B).filter fun ab => s(ab.1, ab.2) ∈ S) = #(S ∩ Qpairs A B) := by
 refine card_bij (fun ab _ => s(ab.1, ab.2)) ?_ ?_ ?_
 · intro ab hab
   obtain ⟨h1, h2⟩ := mem_filter.mp hab
   exact mem_inter.mpr ⟨h2, mem_image.mpr ⟨ab, h1, rfl⟩⟩
 · intro ab hab ab' hab' e
   obtain ⟨h1, -⟩ := mem_filter.mp hab
   obtain ⟨h1', -⟩ := mem_filter.mp hab'
   obtain ⟨ha, hb⟩ := mem_product.mp h1
   obtain ⟨ha', hb'⟩ := mem_product.mp h1'
   rcases Sym2.eq_iff.mp e with ⟨e1, e2⟩ | ⟨e1, e2⟩
   · exact Prod.ext e1 e2
   · exact absurd (e1 ▸ ha) (Finset.disjoint_left.mp hAB · hb')
 · intro e he
   obtain ⟨heS, heQ⟩ := mem_inter.mp he
   obtain ⟨ab, hab, rfl⟩ := mem_image.mp heQ
   exact ⟨ab, mem_filter.mpr ⟨hab, heS⟩, rfl⟩
theorem pair_edges_wt (A B : Finset (Fin N)) (hAB : Disjoint A B) {p γ : ℝ} (hp0 : 0 ≤ p)
  (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (M : ℕ)
  (hM : (1 + γ) * p * ((#A : ℝ) * #B) ≤ M + 1) :
  ∑ S ∈ (Epairs N).powerset.filter (fun S => M < #((A ×ˢ B).filter fun ab => s(ab.1, ab.2) ∈ S)),
   wt (Epairs N) p S ≤ Real.exp (-(γ ^ 2 * p * ((#A : ℝ) * #B) / 6)) := by
 have hQ : Qpairs A B ⊆ Epairs N := Qpairs_subset hAB
 have hsub : (Epairs N).powerset.filter (fun S => M < #((A ×ˢ B).filter fun ab => s(ab.1, ab.2) ∈ S)) ⊆
   (Epairs N).powerset.filter (fun S => M + 1 ≤ #(S ∩ Qpairs A B)) := by
  intro S hS
  obtain ⟨h1, h2⟩ := mem_filter.mp hS
  rw [pair_count_eq A B hAB S] at h2
  exact mem_filter.mpr ⟨h1, h2⟩
 refine (sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => wt_nonneg hp0 hp1 S).trans ?_
 refine (markov_upper (Epairs N) (Qpairs A B) hQ hp0 hp1 (l := 1 + γ / 2) (by linarith) (M + 1)).trans ?_
 have hc : ((#(Qpairs A B) : ℕ) : ℝ) = (#A : ℝ) * #B := by rw [card_Qpairs hAB]; push_cast; ring
 have h := tail_upper p γ (#(Qpairs A B)) (M + 1) hp0 hγ0 hγ1 (by rw [hc]; push_cast; linarith)
 rw [hc] at h
 exact h
end DPKLR
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
theorem wt_avoid {β : Type*} [DecidableEq β] (U Q : Finset β) (hQ : Q ⊆ U) (p : ℝ) :
  ∑ S ∈ U.powerset.filter (fun S => Disjoint S Q), wt U p S = (1 - p) ^ #Q := by
 rw [sum_filter]
 have h := wt_split U Q hQ p (fun T => if T = ∅ then (1 : ℝ) else 0) (fun _ => 1)
 have e1 : ∀ S ∈ U.powerset, (if Disjoint S Q then wt U p S else 0) =
   wt U p S * ((if S ∩ Q = ∅ then (1 : ℝ) else 0) * 1) := by
  intro S _
  rw [mul_one]
  by_cases hd : Disjoint S Q
  · rw [if_pos hd, if_pos (disjoint_iff_inter_eq_empty.mp hd), mul_one]
  · rw [if_neg hd, if_neg (fun h => hd (disjoint_iff_inter_eq_empty.mpr h)), mul_zero]
 rw [sum_congr rfl e1, h]
 have e2 : ∑ T ∈ Q.powerset, wt Q p T * (if T = ∅ then (1 : ℝ) else 0) = (1 - p) ^ #Q := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' Q.powerset ∅ (fun T => wt Q p T), if_pos (empty_mem_powerset Q)]
  simp [wt]
 rw [e2]
 simp only [mul_one]
 rw [total_wt, mul_one]
end DPKLR
namespace DPKLR
open Finset DPChernoff DPUpper
variable {N : ℕ}
theorem pair_edges_lower (A B : Finset (Fin N)) (hAB : Disjoint A B) {p γ : ℝ} (hp0 : 0 ≤ p)
  (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (M : ℕ) (hM : (M : ℝ) ≤ (1 - γ) * p * ((#A : ℝ) * #B)) :
  ∑ S ∈ (Epairs N).powerset.filter (fun S => #((A ×ˢ B).filter fun ab => s(ab.1, ab.2) ∈ S) ≤ M),
   wt (Epairs N) p S ≤ Real.exp (-(γ ^ 2 * p * ((#A : ℝ) * #B) / 4)) := by
 have hQ : Qpairs A B ⊆ Epairs N := Qpairs_subset hAB
 have hsub : (Epairs N).powerset.filter (fun S => #((A ×ˢ B).filter fun ab => s(ab.1, ab.2) ∈ S) ≤ M) ⊆
   (Epairs N).powerset.filter (fun S => #(S ∩ Qpairs A B) ≤ M) := by
  intro S hS
  obtain ⟨h1, h2⟩ := mem_filter.mp hS
  rw [pair_count_eq A B hAB S] at h2
  exact mem_filter.mpr ⟨h1, h2⟩
 refine (sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => wt_nonneg hp0 hp1 S).trans ?_
 refine (markov_lower (Epairs N) (Qpairs A B) hQ hp0 hp1 (l := 1 - γ / 2) (by linarith) (by linarith)
   M).trans ?_
 have hc : ((#(Qpairs A B) : ℕ) : ℝ) = (#A : ℝ) * #B := by rw [card_Qpairs hAB]; push_cast; ring
 have h := tail_lower p γ (#(Qpairs A B)) M hp0 hp1 hγ0 hγ1 (by rw [hc]; linarith)
 rw [hc] at h
 exact h
def cnt (S : Finset (Sym2 (Fin N))) (A B : Finset (Fin N)) : ℕ :=
 #((A ×ˢ B).filter fun ab => s(ab.1, ab.2) ∈ S)
def Unif (S : Finset (Sym2 (Fin N))) (m₀ : ℕ) (θ p : ℝ) : Prop :=
 ∀ A B : Finset (Fin N), Disjoint A B → m₀ ≤ #A → m₀ ≤ #B →
  (1 - θ) * p * ((#A : ℝ) * #B) ≤ cnt S A B ∧ (cnt S A B : ℝ) ≤ (1 + θ) * p * ((#A : ℝ) * #B)
open Classical in
noncomputable def PrsGe (N m₀ : ℕ) : Finset (Finset (Fin N) × Finset (Fin N)) :=
 ((univ : Finset (Fin N)).powerset ×ˢ (univ : Finset (Fin N)).powerset).filter
  fun AB => Disjoint AB.1 AB.2 ∧ m₀ ≤ #AB.1 ∧ m₀ ≤ #AB.2
open Classical in
noncomputable def unifBad (m₀ : ℕ) (θ p : ℝ) (AB : Finset (Fin N) × Finset (Fin N)) :
  Finset (Finset (Sym2 (Fin N))) :=
 (Epairs N).powerset.filter fun S =>
  cnt S AB.1 AB.2 ≤ ⌊(1 - θ) * p * ((#AB.1 : ℝ) * #AB.2)⌋₊ ∨
   ⌊(1 + θ) * p * ((#AB.1 : ℝ) * #AB.2)⌋₊ < cnt S AB.1 AB.2
set_option maxHeartbeats 1000000 in
theorem unif_union (m₀ : ℕ) {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
  ∑ AB ∈ PrsGe N m₀, ∑ S ∈ unifBad m₀ θ p AB, wt (Epairs N) p S ≤
   (#(PrsGe N m₀) : ℝ) * (2 * Real.exp (-(θ ^ 2 * p * ((m₀ : ℝ) * m₀) / 6))) := by
 classical
 rw [← nsmul_eq_mul]
 refine sum_le_card_nsmul _ _ _ fun AB hAB => ?_
 obtain ⟨-, hd, hA, hB⟩ := by unfold PrsGe at hAB; exact (mem_filter.mp hAB)
 set a : ℝ := (#AB.1 : ℝ) * #AB.2
 have ha : (m₀ : ℝ) * m₀ ≤ a := by
  have h1 : (m₀ : ℝ) ≤ #AB.1 := by exact_mod_cast hA
  have h2 : (m₀ : ℝ) ≤ #AB.2 := by exact_mod_cast hB
  exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 have hsplit : unifBad m₀ θ p AB ⊆
   (Epairs N).powerset.filter (fun S => cnt S AB.1 AB.2 ≤ ⌊(1 - θ) * p * a⌋₊) ∪
   (Epairs N).powerset.filter (fun S => ⌊(1 + θ) * p * a⌋₊ < cnt S AB.1 AB.2) := by
  intro S hS
  unfold unifBad at hS
  obtain ⟨h1, h2⟩ := mem_filter.mp hS
  rcases h2 with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨h1, h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨h1, h⟩)
 have hwt : ∀ S, 0 ≤ wt (Epairs N) p S := wt_nonneg hp0 hp1
 refine (sum_le_sum_of_subset_of_nonneg hsplit fun S _ _ => hwt S).trans ?_
 set L1 := (Epairs N).powerset.filter (fun S => cnt S AB.1 AB.2 ≤ ⌊(1 - θ) * p * a⌋₊)
 set L2 := (Epairs N).powerset.filter (fun S => ⌊(1 + θ) * p * a⌋₊ < cnt S AB.1 AB.2)
 have hui := sum_union_inter (s₁ := L1) (s₂ := L2) (f := fun S => wt (Epairs N) p S)
 have hin0 : 0 ≤ ∑ S ∈ L1 ∩ L2, wt (Epairs N) p S := sum_nonneg fun S _ => hwt S
 have hlow : ∑ S ∈ L1, wt (Epairs N) p S ≤ Real.exp (-(θ ^ 2 * p * a / 4)) :=
  pair_edges_lower AB.1 AB.2 hd hp0 hp1 hθ0 hθ1 ⌊(1 - θ) * p * a⌋₊ (by
   have h1 : 0 ≤ 1 - θ := by linarith
   have h2 : 0 ≤ a := by positivity
   exact Nat.floor_le (by positivity))
 have hup : ∑ S ∈ L2, wt (Epairs N) p S ≤ Real.exp (-(θ ^ 2 * p * a / 6)) :=
  pair_edges_wt AB.1 AB.2 hd hp0 hp1 hθ0 hθ1 ⌊(1 + θ) * p * a⌋₊ (Nat.lt_floor_add_one _).le
 have e1 : Real.exp (-(θ ^ 2 * p * a / 4)) ≤ Real.exp (-(θ ^ 2 * p * ((m₀ : ℝ) * m₀) / 6)) := by
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  have h0 : 0 ≤ θ ^ 2 * p := mul_nonneg (sq_nonneg _) hp0
  have h1 : 0 ≤ (m₀ : ℝ) * m₀ := by positivity
  have := mul_le_mul_of_nonneg_left ha h0
  nlinarith
 have e2 : Real.exp (-(θ ^ 2 * p * a / 6)) ≤ Real.exp (-(θ ^ 2 * p * ((m₀ : ℝ) * m₀) / 6)) := by
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  have h0 : 0 ≤ θ ^ 2 * p := mul_nonneg (sq_nonneg _) hp0
  have := mul_le_mul_of_nonneg_left ha h0
  linarith
 linarith
theorem unif_of_avoid (S : Finset (Sym2 (Fin N))) (m₀ : ℕ) (θ p : ℝ) (hp0 : 0 ≤ p) (hθ0 : 0 ≤ θ)
  (hS : ∀ AB ∈ PrsGe N m₀, S ∉ unifBad m₀ θ p AB) (hSE : S ⊆ Epairs N) : Unif S m₀ θ p := by
 classical
 intro A B hAB hA hB
 have hmem : (A, B) ∈ PrsGe N m₀ := by
  unfold PrsGe
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr (subset_univ _),
   mem_powerset.mpr (subset_univ _)⟩, hAB, hA, hB⟩
 have h := hS _ hmem
 unfold unifBad at h
 simp only [mem_filter, mem_powerset, not_and, not_or, not_le, not_lt] at h
 obtain ⟨h1, h2⟩ := h hSE
 refine ⟨?_, ?_⟩
 · have h3 := Nat.lt_floor_add_one ((1 - θ) * p * ((#A : ℝ) * #B))
   have h4 : ((⌊(1 - θ) * p * ((#A : ℝ) * #B)⌋₊ : ℕ) : ℝ) + 1 ≤ cnt S A B := by exact_mod_cast h1
   linarith
 · have h3 : (cnt S A B : ℝ) ≤ ⌊(1 + θ) * p * ((#A : ℝ) * #B)⌋₊ := by exact_mod_cast h2
   have h4 : ((⌊(1 + θ) * p * ((#A : ℝ) * #B)⌋₊ : ℕ) : ℝ) ≤ (1 + θ) * p * ((#A : ℝ) * #B) := by
     apply Nat.floor_le
     have : (0 : ℝ) ≤ (#A : ℝ) * #B := by positivity
     have : 0 ≤ 1 + θ := by linarith
     positivity
   linarith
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
open Classical in
lemma dens_bounds (S : Finset (Sym2 (Fin N))) (m₀ : ℕ) (hm₀ : 1 ≤ m₀) {θ p : ℝ}
  (hU : Unif S m₀ θ p) (A B : Finset (Fin N)) (hAB : Disjoint A B) (hA : m₀ ≤ #A) (hB : m₀ ≤ #B) :
  (1 - θ) * p ≤ ((gS S).edgeDensity A B : ℝ) ∧ ((gS S).edgeDensity A B : ℝ) ≤ (1 + θ) * p := by
 obtain ⟨h1, h2⟩ := hU A B hAB hA hB
 have hpos : (0 : ℝ) < (#A : ℝ) * #B := by
  have : (0 : ℝ) < #A := by exact_mod_cast (by omega : 0 < #A)
  have : (0 : ℝ) < #B := by exact_mod_cast (by omega : 0 < #B)
  positivity
 rw [dens_gS S A B hAB]
 exact ⟨(le_div_iff₀ hpos).mpr h1, (div_le_iff₀ hpos).mpr h2⟩
open Classical in
theorem reg_of_unif (S : Finset (Sym2 (Fin N))) (m₀ : ℕ) (hm₀ : 1 ≤ m₀) {θ p ε : ℝ}
  (hp : 0 < p) (hθ : 2 * θ < ε) (hε1 : ε ≤ 1) (hU : Unif S m₀ θ p) (x y : Finset (Fin N))
  (hxy : Disjoint x y) (hx : (m₀ : ℝ) ≤ ε * #x) (hy : (m₀ : ℝ) ≤ ε * #y) :
  DPEnergy.Reg (gS S) ε p x y ∧ (1 - θ) * p ≤ ((gS S).edgeDensity x y : ℝ) := by
 have hε0 : 0 < ε := by
  have : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  by_contra h; push_neg at h
  have : ε * #x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)
  linarith
 have hxm : m₀ ≤ #x := by
  have : (m₀ : ℝ) ≤ #x := hx.trans (by nlinarith [(Nat.cast_nonneg #x : (0 : ℝ) ≤ #x)])
  exact_mod_cast this
 have hym : m₀ ≤ #y := by
  have : (m₀ : ℝ) ≤ #y := hy.trans (by nlinarith [(Nat.cast_nonneg #y : (0 : ℝ) ≤ #y)])
  exact_mod_cast this
 obtain ⟨hxy1, hxy2⟩ := dens_bounds S m₀ hm₀ hU x y hxy hxm hym
 refine ⟨?_, hxy1⟩
 rintro ⟨U, hUx, W, hWy, hU1, hW1, hbad⟩
 have hUm : m₀ ≤ #U := by exact_mod_cast hx.trans hU1
 have hWm : m₀ ≤ #W := by exact_mod_cast hy.trans hW1
 have hUW : Disjoint U W := disjoint_of_subset_left hUx (disjoint_of_subset_right hWy hxy)
 obtain ⟨h1, h2⟩ := dens_bounds S m₀ hm₀ hU U W hUW hUm hWm
 have hp' : 0 < ε * p - 2 * θ * p := by nlinarith
 rcases le_abs'.mp hbad with h | h
 all_goals nlinarith
open Classical in
theorem bounded_of_unif (S : Finset (Sym2 (Fin N))) (m₀ : ℕ) {θ p : ℝ} (hU : Unif S m₀ θ p) :
  DPEnergy.Bounded (gS S) ((1 + θ) * p) m₀ := by
 intro X Y hXY hX hY
 have hX' : m₀ ≤ #X := by exact_mod_cast hX
 have hY' : m₀ ≤ #Y := by exact_mod_cast hY
 rw [interedges_gS S X Y hXY]
 have := (hU X Y hXY hX' hY').2
 linarith
end DPKLR
namespace DPKLR
open Finset DPChernoff DPUpper DPEnergy
variable {N : ℕ}
lemma bounded_mono {α : Type*} [DecidableEq α] {G H : SimpleGraph α} [DecidableRel G.Adj]
  [DecidableRel H.Adj] (hGH : G ≤ H) {q q' m₀ m₀' : ℝ} (hq : q ≤ q') (hm : m₀' ≤ m₀)
  (hb : Bounded H q m₀') : Bounded G q' m₀ := by
 intro X Y hXY hX hY
 have h1 : #(G.interedges X Y) ≤ #(H.interedges X Y) := by
  refine card_le_card fun e he => ?_
  rw [SimpleGraph.interedges, Rel.mem_interedges_iff] at he ⊢
  exact ⟨he.1, he.2.1, hGH he.2.2⟩
 have h2 := hb X Y hXY (hm.trans hX) (hm.trans hY)
 have h3 : (0 : ℝ) ≤ #X * #Y := by positivity
 calc (#(G.interedges X Y) : ℝ) ≤ #(H.interedges X Y) := by exact_mod_cast h1
   _ ≤ q * #X * #Y := h2
   _ ≤ q' * #X * #Y := by nlinarith
set_option maxHeartbeats 2000000 in
open Classical in
theorem caseI_parts (s : ℕ) (hs : 1 ≤ s) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
  (hεr : 4 * (2 * s - 2).choose (s - 1) * ε ≤ 1) :
  ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ N : ℕ, n₀ ≤ N → 1 ≤ η * N →
   ∀ (S : Finset (Sym2 (Fin N))) (p θ : ℝ), 0 < p → 0 ≤ θ → 2 * θ < ε → θ ≤ 1 / 3 →
   Unif S ⌊η * N⌋₊ θ p → ∀ R : SimpleGraph (Fin N), R ≤ gS S →
   ∃ (Y : Finset (Finset (Fin N))) (m : ℕ), ((Y : Set (Finset (Fin N))).PairwiseDisjoint id) ∧
    (∀ x ∈ Y, #x = m) ∧ #Y = s ∧ η * N ≤ ε * m ∧
    ((∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → Reg R ε p x y ∧ p / 3 ≤ (R.edgeDensity x y : ℝ)) ∨
     (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → Reg (gS S \ R) (2 * ε) p x y ∧
      p / 3 ≤ ((gS S \ R).edgeDensity x y : ℝ))) := by
 set r : ℕ := (2 * s - 2).choose (s - 1)
 have hr : 0 < r := Nat.choose_pos (by omega)
 set t₀ : ℕ := 8 * r ^ 2 + 8
 obtain ⟨η, hη, n₀, hsrl⟩ := sparse_regularity ε 2 hε hε1 (by norm_num) t₀ (by omega)
 refine ⟨η, hη, n₀ + 1, fun N hN hηN S p θ hp hθ0 hθε hθ3 hU R hR => ?_⟩
 have hm₀1 : 1 ≤ ⌊η * N⌋₊ := Nat.le_floor (by exact_mod_cast hηN)
 have hfl : (⌊η * N⌋₊ : ℝ) ≤ η * N := Nat.floor_le (by positivity)
 have hbS := bounded_of_unif S ⌊η * N⌋₊ hU
 have hbR : Bounded R (2 * p) (η * Fintype.card (Fin N)) := by
  rw [Fintype.card_fin]
  exact bounded_mono hR (by nlinarith) hfl hbS
 obtain ⟨F, m, hFd, hFm, hεm, hcov, hirr, hmle⟩ :=
  hsrl (Fin N) R p hp (by rw [Fintype.card_fin]; omega) hbR
 rw [Fintype.card_fin] at hεm hcov hmle
 have hmpos : 0 < m := by
  by_contra h
  have : m = 0 := by omega
  rw [this] at hεm
  simp at hεm
  nlinarith
 have hFbig : 4 * r ^ 2 ≤ #F := by
  have hNpos : (0 : ℝ) < N := by
   have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
   linarith
  have ht : (0 : ℝ) < t₀ := by positivity
  have h1 : (N : ℝ) / 2 ≤ #F * (N / t₀) :=
   hcov.trans (mul_le_mul_of_nonneg_left hmle (Nat.cast_nonneg _))
  have h2 : (t₀ : ℝ) / 2 ≤ #F := by
   rw [mul_div_assoc', le_div_iff₀ ht] at h1
   nlinarith
  have h3 : ((4 * r ^ 2 : ℕ) : ℝ) ≤ #F := by
   have : ((4 * r ^ 2 : ℕ) : ℝ) + 4 = (t₀ : ℝ) / 2 := by simp only [t₀]; push_cast; ring
   linarith
  exact_mod_cast h3
 have hreg : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Reg (gS S) ε p x y ∧
   (1 - θ) * p ≤ ((gS S).edgeDensity x y : ℝ) := by
  intro x hx y hy hxy
  refine reg_of_unif S ⌊η * N⌋₊ hm₀1 hp hθε hε1 hU x y (hFd hx hy hxy) ?_ ?_
  · rw [hFm x hx]; linarith
  · rw [hFm y hy]; linarith
 obtain ⟨Y, hYF, hYs, hY⟩ := DPCaseOne.case_one (gS S) R hR p ε θ hp.le hε.le hθ3 F s r hs hr
  (by omega) (by simp only [r]; push_cast; linarith) hFbig hirr
  (fun x hx y hy hxy => (hreg x hx y hy hxy).1) (fun x hx y hy hxy => (hreg x hx y hy hxy).2)
 exact ⟨Y, m, hFd.subset hYF, fun x hx => hFm x (hYF hx), hYs, hεm, hY⟩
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
namespace DPKLR
open Finset DPChernoff DPUpper DPEnergy
variable {N : ℕ}
lemma reg_mono {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
  {ε ε' p : ℝ} {x y : Finset α} (h : Reg G ε p x y) (hεε : ε ≤ ε') (hε : 0 ≤ ε) (hp : 0 ≤ p) :
  Reg G ε' p x y := by
 rintro ⟨U, hU, W, hW, h1, h2, h3⟩
 refine h ⟨U, hU, W, hW, le_trans ?_ h1, le_trans ?_ h2, le_trans ?_ h3⟩
 · exact mul_le_mul_of_nonneg_right hεε (Nat.cast_nonneg _)
 · exact mul_le_mul_of_nonneg_right hεε (Nat.cast_nonneg _)
 · exact mul_le_mul_of_nonneg_right hεε hp
set_option maxHeartbeats 2000000 in
open Classical in
theorem caseI_select (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
  (hεr : 4 * (2 * 21 - 2).choose (21 - 1) * ε ≤ 1) :
  ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ N : ℕ, n₀ ≤ N → 1 ≤ η * N →
   ∀ (S : Finset (Sym2 (Fin N))) (p θ : ℝ), 0 < p → 0 ≤ θ → 2 * θ < ε → θ ≤ 1 / 3 →
   Unif S ⌊η * N⌋₊ θ p → ∀ Γ R : SimpleGraph (Fin N), gS S ≤ Γ → R ≤ Γ →
   ∃ C F : SimpleGraph (Fin N), (C = R ∨ C = Γ \ R) ∧ F ≤ gS S ∧ F ≤ C ∧
    ∃ (P : Fin 21 → Finset (Fin N)) (m : ℕ), (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
     (∀ i, #(P i) = m) ∧ η * N ≤ ε * m ∧
     ∀ i j, i ≠ j → Reg F (2 * ε) p (P i) (P j) ∧ p / 3 ≤ (F.edgeDensity (P i) (P j) : ℝ) := by
 obtain ⟨η, hη, n₀, h⟩ := caseI_parts 21 (by norm_num) ε hε hε1 hεr
 refine ⟨η, hη, n₀, fun N hN hηN S p θ hp hθ0 hθε hθ3 hU Γ R hΓ hR => ?_⟩
 obtain ⟨Y, m, hYd, hYm, hYc, hεm, hcol⟩ :=
  h N hN hηN S p θ hp hθ0 hθε hθ3 hU (R ⊓ gS S) inf_le_right
 set e := Y.equivFin
 set P : Fin 21 → Finset (Fin N) := fun i => (e.symm (Fin.cast hYc.symm i)).1 with hP
 have hPmem : ∀ i, P i ∈ Y := fun i => (e.symm (Fin.cast hYc.symm i)).2
 have hPinj : ∀ i j, i ≠ j → P i ≠ P j := by
  intro i j hij hPij
  apply hij
  have h1 : e.symm (Fin.cast hYc.symm i) = e.symm (Fin.cast hYc.symm j) := Subtype.ext hPij
  have h2 := e.symm.injective h1
  exact Fin.cast_injective _ h2
 have hPd : ∀ i j, i ≠ j → Disjoint (P i) (P j) :=
  fun i j hij => hYd (hPmem i) (hPmem j) (hPinj i j hij)
 have hp0 : 0 ≤ p := hp.le
 rcases hcol with hred | hblue
 · refine ⟨R, R ⊓ gS S, Or.inl rfl, inf_le_right, inf_le_left, P, m, hPd,
    fun i => hYm _ (hPmem i), hεm, fun i j hij => ?_⟩
   have hh := hred (P i) (hPmem i) (P j) (hPmem j) (hPinj i j hij)
   have h1' : Reg (R ⊓ gS S) ε p (P i) (P j) := by convert hh.1
   have h3 := reg_mono h1' (show ε ≤ 2 * ε by linarith) hε.le hp0
   have h4 := hh.2
   exact ⟨by convert h3, by convert h4 using 3⟩
 · refine ⟨Γ \ R, gS S \ (R ⊓ gS S), Or.inr rfl, sdiff_le, ?_, P, m, hPd,
    fun i => hYm _ (hPmem i), hεm, fun i j hij => ?_⟩
   swap
   · have hh := hblue (P i) (hPmem i) (P j) (hPmem j) (hPinj i j hij)
     exact ⟨by convert hh.1, by convert hh.2 using 3⟩
   intro u v huv
   rw [SimpleGraph.sdiff_adj] at huv ⊢
   refine ⟨hΓ huv.1, fun hR' => huv.2 ?_⟩
   exact ⟨hR', huv.1⟩
end DPKLR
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
end DPCouple
namespace DPNibble
lemma pow_le_exp {π : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1) (m : ℕ) : (1 - π) ^ m ≤ Real.exp (-(π * m)) := by
 have h : 1 - π ≤ Real.exp (-π) := by linarith [Real.add_one_le_exp (-π)]
 calc (1 - π) ^ m ≤ Real.exp (-π) ^ m := pow_le_pow_left₀ (by linarith) h m
   _ = Real.exp (-(π * m)) := by rw [← Real.exp_nat_mul]; ring_nf
end DPNibble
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
namespace DPBlow
open Finset DPChernoff
variable {V : Type*} [DecidableEq V] {n : ℕ}
def Pr (n : ℕ) : Finset (Fin n × Fin n) := univ.filter fun e => e.1 < e.2
end DPBlow
namespace DPBlow
open Finset DPChernoff
variable {n : ℕ}
def Gi (S : Finset (Fin n × Fin n)) : SimpleGraph (Fin n) :=
 SimpleGraph.fromRel fun a c => (a, c) ∈ S
def Qxy (X Y : Finset (Fin n)) : Finset (Fin n × Fin n) :=
 (Pr n).filter fun e => (e.1 ∈ X ∧ e.2 ∈ Y) ∨ (e.1 ∈ Y ∧ e.2 ∈ X)
lemma card_Qxy {X Y : Finset (Fin n)} (h : Disjoint X Y) : #X * #Y ≤ #(Qxy X Y) := by
 rw [← card_product]
 refine card_le_card_of_injOn (fun e => if e.1 < e.2 then e else (e.2, e.1)) ?_ ?_
 · rintro ⟨a, c⟩ he
   obtain ⟨ha, hc⟩ := mem_product.mp (mem_coe.mp he)
   have hne : a ≠ c := fun h' => Finset.disjoint_left.mp h ha (h' ▸ hc)
   refine mem_coe.mpr ?_
   simp only
   split_ifs with hl
   · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hl⟩, Or.inl ⟨ha, hc⟩⟩
   · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne (not_lt.mp hl) hne.symm⟩,
      Or.inr ⟨hc, ha⟩⟩
 · rintro ⟨a, c⟩ he ⟨a', c'⟩ he' heq
   obtain ⟨ha, hc⟩ := mem_product.mp (mem_coe.mp he)
   obtain ⟨ha', hc'⟩ := mem_product.mp (mem_coe.mp he')
   simp only at heq ha hc ha' hc'
   split_ifs at heq with h1 h2 h2
   · exact heq
   · obtain ⟨e1, e2⟩ := Prod.ext_iff.mp heq
     exact absurd hc' (Finset.disjoint_left.mp h (by simp only at e1; exact e1 ▸ ha))
   · obtain ⟨e1, e2⟩ := Prod.ext_iff.mp heq
     exact absurd hc (Finset.disjoint_left.mp h (by simp only at e1; exact e1 ▸ ha'))
   · obtain ⟨e1, e2⟩ := Prod.ext_iff.mp heq
     exact Prod.ext e2 e1
open Classical in
theorem gi_joint {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : ℕ) :
  ∑ S ∈ (Pr n).powerset.filter (fun S => ∃ X Y : Finset (Fin n), Disjoint X Y ∧ a ≤ #X ∧ a ≤ #Y ∧
   ∀ x ∈ X, ∀ y ∈ Y, ¬ (Gi S).Adj x y), wt (Pr n) p S ≤
   4 ^ n * Real.exp (-(p * (a : ℝ) ^ 2)) := by
 have hw : ∀ S, 0 ≤ wt (Pr n) p S := wt_nonneg hp0 hp1
 set 𝒰 := (univ : Finset (Finset (Fin n) × Finset (Fin n))).filter fun q =>
  Disjoint q.1 q.2 ∧ a ≤ #q.1 ∧ a ≤ #q.2
 have hsub : (Pr n).powerset.filter (fun S => ∃ X Y : Finset (Fin n), Disjoint X Y ∧ a ≤ #X ∧
   a ≤ #Y ∧ ∀ x ∈ X, ∀ y ∈ Y, ¬ (Gi S).Adj x y) ⊆
   𝒰.biUnion fun q => (Pr n).powerset.filter (fun S => Disjoint S (Qxy q.1 q.2)) := by
  intro S hS
  obtain ⟨h1, X, Y, hd, hX, hY, hno⟩ := mem_filter.mp hS
  refine mem_biUnion.mpr ⟨(X, Y), mem_filter.mpr ⟨mem_univ _, hd, hX, hY⟩, mem_filter.mpr ⟨h1, ?_⟩⟩
  rw [Finset.disjoint_left]
  rintro ⟨u, v⟩ hS' hQ
  obtain ⟨hP, hQ'⟩ := mem_filter.mp hQ
  have hl : u < v := by simpa [Pr] using hP
  rcases hQ' with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact hno u hu v hv ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hl.ne, Or.inl hS'⟩)
  · exact hno v hv u hu ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hl.ne', Or.inr hS'⟩)
 refine (sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => hw S).trans ?_
 refine (sum_biUnion_le' 𝒰 _ (wt (Pr n) p) hw).trans ?_
 have hterm : ∀ q ∈ 𝒰, ∑ S ∈ (Pr n).powerset.filter (fun S => Disjoint S (Qxy q.1 q.2)), wt (Pr n) p S ≤
   Real.exp (-(p * (a : ℝ) ^ 2)) := by
  intro q hq
  obtain ⟨-, hd, h1, h2⟩ := mem_filter.mp hq
  rw [DPKLR.wt_avoid (Pr n) (Qxy q.1 q.2) (filter_subset _ _) p]
  refine (DPNibble.pow_le_exp hp0 hp1 _).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  refine mul_le_mul_of_nonneg_left ?_ hp0
  have : a ^ 2 ≤ #(Qxy q.1 q.2) := by
   rw [sq]; exact (Nat.mul_le_mul h1 h2).trans (card_Qxy hd)
  exact_mod_cast this
 refine (sum_le_sum hterm).trans ?_
 rw [sum_const, nsmul_eq_mul]
 refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
 have h1 : #𝒰 ≤ #(univ : Finset (Finset (Fin n) × Finset (Fin n))) := card_le_card (filter_subset _ _)
 rw [card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, ← mul_pow] at h1
 norm_num at h1
 exact_mod_cast h1
def Qa (a : Fin n) : Finset (Fin n × Fin n) := (Pr n).filter fun e => e.1 = a ∨ e.2 = a
lemma card_Qa (a : Fin n) : #(Qa a) ≤ n := by
 have : #(Qa a) ≤ #(univ : Finset (Fin n)) := by
  refine card_le_card_of_injOn (fun e => if e.1 = a then e.2 else e.1)
   (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
  rintro ⟨u, v⟩ he ⟨u', v'⟩ he' heq
  obtain ⟨h1, h2⟩ := mem_filter.mp (mem_coe.mp he)
  obtain ⟨h1', h2'⟩ := mem_filter.mp (mem_coe.mp he')
  have hl : u < v := by simpa [Pr] using h1
  have hl' : u' < v' := by simpa [Pr] using h1'
  simp only at heq h2 h2'
  split_ifs at heq with k1 k2 k2
  · rw [k1, k2, heq]
  · have e2 : v' = a := h2'.resolve_left k2
    rw [k1] at hl; rw [e2, ← heq] at hl'; exact absurd hl (not_lt.mpr hl'.le)
  · have e2 : v = a := h2.resolve_left k1
    rw [k2] at hl'; rw [e2, heq] at hl; exact absurd hl (not_lt.mpr hl'.le)
  · rw [heq, h2.resolve_left k1, h2'.resolve_left k2]
 rwa [card_univ, Fintype.card_fin] at this
open Classical in
theorem gi_deg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
  ∑ S ∈ (Pr n).powerset.filter (fun S => ∃ a, k ≤ #(S ∩ Qa a)), wt (Pr n) p S ≤
   n * Real.exp (2 * p * n - k) := by
 have hw : ∀ S, 0 ≤ wt (Pr n) p S := wt_nonneg hp0 hp1
 have hsub : (Pr n).powerset.filter (fun S => ∃ a, k ≤ #(S ∩ Qa a)) ⊆
   (univ : Finset (Fin n)).biUnion fun a => (Pr n).powerset.filter (fun S => k ≤ #(S ∩ Qa a)) := by
  intro S hS
  obtain ⟨h1, a, h2⟩ := mem_filter.mp hS
  exact mem_biUnion.mpr ⟨a, mem_univ _, mem_filter.mpr ⟨h1, h2⟩⟩
 refine (sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => hw S).trans ?_
 refine (sum_biUnion_le' univ _ (wt (Pr n) p) hw).trans ?_
 have hterm : ∀ a ∈ (univ : Finset (Fin n)), ∑ S ∈ (Pr n).powerset.filter
   (fun S => k ≤ #(S ∩ Qa a)), wt (Pr n) p S ≤ Real.exp (2 * p * n - k) := by
  intro a _
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have he3 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
  refine (markov_upper (Pr n) (Qa a) (filter_subset _ _) hp0 hp1 he1 k).trans ?_
  rw [div_le_iff₀ (by positivity), ← Real.exp_nat_mul, mul_one, ← Real.exp_add]
  have hb0 : 0 ≤ 1 - p + p * Real.exp 1 := by nlinarith
  have hb : 1 - p + p * Real.exp 1 ≤ Real.exp (2 * p) := by
   have := Real.add_one_le_exp (2 * p); nlinarith
  calc (1 - p + p * Real.exp 1) ^ #(Qa a) ≤ Real.exp (2 * p) ^ #(Qa a) := pow_le_pow_left₀ hb0 hb _
    _ = Real.exp (2 * p * #(Qa a)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (2 * p * n - k + k) := by
        refine Real.exp_le_exp.mpr ?_
        have : (#(Qa a) : ℝ) ≤ n := by exact_mod_cast card_Qa a
        nlinarith
 refine (sum_le_sum hterm).trans (le_of_eq ?_)
 rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
end DPBlow
namespace DPBlow
open Finset
variable {n : ℕ} {V : Type*} [DecidableEq V]
open Classical in
noncomputable def nb (S : Finset (Fin n × Fin n)) (a : Fin n) : Finset (Fin n) :=
 univ.filter fun c => (Gi S).Adj a c
lemma mem_nb {S : Finset (Fin n × Fin n)} {a c : Fin n} : c ∈ nb S a ↔ (Gi S).Adj a c := by
 classical
 unfold nb; simp
lemma card_nb (S : Finset (Fin n × Fin n)) (hS : S ⊆ Pr n) (a : Fin n) : #(nb S a) ≤ #(S ∩ Qa a) := by
 classical
 refine card_le_card_of_injOn (fun c => if a < c then (a, c) else (c, a)) ?_ ?_
 · intro c hc
   have h := (SimpleGraph.fromRel_adj _ _ _).mp (mem_nb.mp (mem_coe.mp hc))
   refine mem_coe.mpr ?_
   have hlt : ∀ u v, (u, v) ∈ S → u < v := fun u v h => by simpa [Pr] using hS h
   simp only
   split_ifs with hl
   · have : (a, c) ∈ S := by
      rcases h.2 with h' | h'
      · exact h'
      · exact absurd (hlt _ _ h') (not_lt.mpr hl.le)
     exact mem_inter.mpr ⟨this, mem_filter.mpr ⟨hS this, Or.inl rfl⟩⟩
   · have : (c, a) ∈ S := by
      rcases h.2 with h' | h'
      · exact absurd (hlt _ _ h') hl
      · exact h'
     exact mem_inter.mpr ⟨this, mem_filter.mpr ⟨hS this, Or.inr rfl⟩⟩
 · intro c _ c' _ heq
   simp only at heq
   split_ifs at heq with h1 h2 h2
   · exact (Prod.ext_iff.mp heq).2
   · obtain ⟨e1, e2⟩ := Prod.ext_iff.mp heq
     simp only at e1 e2
     rw [e2] at h1; exact absurd h1 (lt_irrefl _)
   · obtain ⟨e1, e2⟩ := Prod.ext_iff.mp heq
     simp only at e1 e2
     rw [← e2] at h2; exact absurd h2 (lt_irrefl _)
   · exact (Prod.ext_iff.mp heq).1
noncomputable def near (S : Finset (Fin n × Fin n)) (a : Fin n) : Finset (Fin n) :=
 (nb S a).biUnion fun x => (insert x (nb S x)).biUnion fun y => nb S y
lemma mem_near {S : Finset (Fin n × Fin n)} {a c x y : Fin n} (hxy : x = y ∨ (Gi S).Adj x y)
  (hx : (Gi S).Adj x a) (hy : (Gi S).Adj y c) : c ∈ near S a := by
 refine mem_biUnion.mpr ⟨x, mem_nb.mpr hx.symm, mem_biUnion.mpr ⟨y, ?_, mem_nb.mpr hy⟩⟩
 rcases hxy with rfl | h
 · exact mem_insert_self _ _
 · exact mem_insert_of_mem (mem_nb.mpr h)
lemma card_near (S : Finset (Fin n × Fin n)) (Δ : ℕ) (hΔ : ∀ a, #(nb S a) ≤ Δ) (a : Fin n) :
  #(near S a) ≤ Δ * ((Δ + 1) * Δ) := by
 unfold near
 refine (card_biUnion_le_card_mul _ _ ((Δ + 1) * Δ) fun x _ => ?_).trans
  (Nat.mul_le_mul_right _ (hΔ a))
 refine (card_biUnion_le_card_mul _ _ Δ fun y _ => hΔ y).trans (Nat.mul_le_mul_right _ ?_)
 exact (card_insert_le _ _).trans (Nat.succ_le_succ (hΔ x))
noncomputable def Acube (b : Fin n → Finset V) (S : Finset (Fin n × Fin n)) : Finset (Sym2 V) :=
 (univ : Finset (Fin n)).biUnion fun a => ((near S a).erase a).biUnion fun c =>
  (b a ×ˢ b c).image fun uv => s(uv.1, uv.2)
lemma mem_Acube {b : Fin n → Finset V} {S : Finset (Fin n × Fin n)} {a c : Fin n} (hac : a ≠ c)
  (h : c ∈ near S a) {u v : V} (hu : u ∈ b a) (hv : v ∈ b c) : s(u, v) ∈ Acube b S :=
 mem_biUnion.mpr ⟨a, mem_univ _, mem_biUnion.mpr ⟨c, mem_erase.mpr ⟨hac.symm, h⟩,
  mem_image.mpr ⟨(u, v), mem_product.mpr ⟨hu, hv⟩, rfl⟩⟩⟩
theorem card_Acube (b : Fin n → Finset V) (C Δ : ℕ) (hC : ∀ a, #(b a) ≤ C)
  (S : Finset (Fin n × Fin n)) (hΔ : ∀ a, #(nb S a) ≤ Δ) :
  #(Acube b S) ≤ n * (Δ * ((Δ + 1) * Δ) * (C * C)) := by
 unfold Acube
 have := card_biUnion_le_card_mul (univ : Finset (Fin n)) (fun a => ((near S a).erase a).biUnion
  fun c => (b a ×ˢ b c).image fun uv => s(uv.1, uv.2)) (Δ * ((Δ + 1) * Δ) * (C * C)) (fun a _ => by
   refine (card_biUnion_le_card_mul _ _ (C * C) fun c _ => ?_).trans (Nat.mul_le_mul_right _
    ((card_le_card (erase_subset _ _)).trans (card_near S Δ hΔ a)))
   refine card_image_le.trans ?_
   rw [card_product]; exact Nat.mul_le_mul (hC a) (hC c))
 rwa [card_univ, Fintype.card_fin] at this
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
set_option maxHeartbeats 4000000 in
theorem lemma64 (k d : ℕ) (hk : 2 ≤ k) : ∃ R₀ : ℕ, ∀ (n₀ β₀ : ℕ), 1 ≤ n₀ →
  ∀ {V : Type*} [DecidableEq V] {n : ℕ} (Rd Bl : SimpleGraph V) (b : Fin n → Finset V)
   (H : SimpleGraph (Fin n)) (W : Finset (Fin n)) (S : Finset V),
   (∀ a ∈ W, R₀ ≤ #(b a ∩ S)) → (∀ a c, a ≠ c → Disjoint (b a) (b c)) →
   (∀ a ∈ W, ∀ u ∈ b a, ∀ v ∈ b a, u ≠ v → Rd.Adj u v ∨ Bl.Adj u v) →
   (∀ a c x y, a ≠ c → (x = y ∨ H.Adj x y) → H.Adj x a → H.Adj y c →
    ∀ u ∈ b a, ∀ v ∈ b c, Rd.Adj u v ∨ Bl.Adj u v) →
   (∀ X Y : Finset (Fin n), Disjoint X Y → β₀ ≤ #X → β₀ ≤ #Y → ∃ x ∈ X, ∃ y ∈ Y, H.Adj x y) →
   2 * (2 * k * β₀ + ((d + 3) * (β₀ + 2 * n₀) + β₀) + (2 * k + 1) * ((d * d + d + 1 + 3) *
    (2 * k * β₀ + ((d + 3) * (β₀ + 2 * n₀) + β₀) + 2 * n₀))) < #W →
   ∀ (β₁ β₂ : Type) [Fintype β₁] [DecidableEq β₁] [Fintype β₂] [DecidableEq β₂]
    (T₁ : SimpleGraph β₁) (T₂ : SimpleGraph β₂) [DecidableRel T₁.Adj] [DecidableRel T₂.Adj],
    T₁.IsTree → T₂.IsTree → T₁.maxDegree ≤ d → T₂.maxDegree ≤ d →
    Fintype.card β₁ ≤ n₀ → Fintype.card β₂ ≤ n₀ →
    (∃ ψ : β₁ × Fin k ↪ S, ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T₁.Adj x.1 y.1) →
     Rd.Adj (ψ x).1 (ψ y).1) ∨
    (∃ ψ : β₂ × Fin k ↪ S, ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T₂.Adj x.1 y.1) →
     Bl.Adj (ψ x).1 (ψ y).1) := by
 classical
 set s := (1 + d + d * d) * k
 obtain ⟨t, m, ht, hst, hm, hnum⟩ := DPConst.hnum_sat k d s (by omega)
 refine ⟨(2 * t - 2).choose (t - 1), ?_⟩
 intro n₀ β₀ hn V _ n Rd Bl b H₀ W S hR hbd hin hcol hJ hW β₁ β₂ _ _ _ _ T₁ T₂ _ _ hT₁ hT₂ hdeg₁ hdeg₂
  hT₁n hT₂n
 let α := {a // a ∈ W}
 let H : SimpleGraph α := SimpleGraph.comap Subtype.val H₀
 let A : α → Finset V := fun v => b v.1 ∩ S
 have hJ' : ∀ X Y : Finset α, Disjoint X Y → β₀ ≤ #X → β₀ ≤ #Y → ∃ x ∈ X, ∃ y ∈ Y, H.Adj x y := by
  intro X Y hXY hX hY
  obtain ⟨x, hx, y, hy, hxy⟩ := hJ (X.map (Function.Embedding.subtype _))
   (Y.map (Function.Embedding.subtype _)) ((disjoint_map _).mpr hXY) (by rw [card_map]; exact hX)
   (by rw [card_map]; exact hY)
  obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
  obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
  exact ⟨x', hx', y', hy', hxy⟩
 have hup : ∀ u ∈ S, ∀ v ∈ S, (Rd.Adj u v ∨ Bl.Adj u v) →
   (onS S Rd).Adj u v ∨ (onS S Bl).Adj u v := fun u hu v hv h =>
  h.imp (fun h => onS_adj.mpr ⟨hu, hv, h⟩) (fun h => onS_adj.mpr ⟨hu, hv, h⟩)
 obtain ⟨r₁⟩ := hT₁.connected.nonempty
 obtain ⟨r₂⟩ := hT₂.connected.nonempty
 set M := 2 * k * β₀ + ((d + 3) * (β₀ + 2 * n₀) + β₀)
 have key := DPBlobs.klwy_blobs H (onS S Rd) (onS S Bl) A t s k d m M n₀ β₀ T₁ hT₁ r₁ hdeg₁ T₂ hT₂ r₂
  hdeg₂ (by omega) ht hn hT₁n hT₂n le_rfl hst (fun v => hR v.1 v.2)
  (fun u v huv => disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right
   inter_subset_left (hbd u.1 v.1 (fun h => huv (Subtype.ext h)))))
  (fun v a ha c hc hac => hup a (mem_inter.mp ha).2 c (mem_inter.mp hc).2
   (hin v.1 v.2 a (mem_inter.mp ha).1 c (mem_inter.mp hc).1 hac))
  (fun u v x y huv hxy hu hv a ha c hc => hup a (mem_inter.mp ha).2 c (mem_inter.mp hc).2
   (hcol u.1 v.1 x.1 y.1 (fun h => huv (Subtype.ext h)) (hxy.imp (fun h => congrArg Subtype.val h) id)
    hu hv a (mem_inter.mp ha).1 c (mem_inter.mp hc).1)) hJ'
  (fun S' hS' => DPBase.fp_of_joint H β₀ d n₀ hn hJ' T₁ hT₁ hdeg₁ hT₁n S' (by omega))
  (fun S' hS' => DPBase.fp_of_joint H β₀ d n₀ hn hJ' T₂ hT₂ hdeg₂ hT₂n S' (by omega))
  (by rw [Fintype.card_coe]; exact hW) hm hnum
 rcases key with ⟨f, hf, h⟩ | ⟨f, hf, h⟩
 · exact Or.inl (into_S hk S Rd T₁ f hf h)
 · exact Or.inr (into_S hk S Bl T₂ f hf h)
end DP64
namespace DPCaseI
open Finset
open Classical in
theorem tree_of_fail {N : ℕ} (ℓ n₀ : ℕ) (cN : ℝ) (hn₀ : ⌊cN⌋₊ ≤ n₀) (Rd Bl : SimpleGraph (Fin N))
  (U S : Finset (Fin N)) (hSU : S ⊆ U) (hfail : ¬ TreeProp ℓ cN Bl U)
  (hkey : ∀ (β₁ β₂ : Type) [Fintype β₁] [DecidableEq β₁] [Fintype β₂] [DecidableEq β₂]
    (T₁ : SimpleGraph β₁) (T₂ : SimpleGraph β₂) [DecidableRel T₁.Adj] [DecidableRel T₂.Adj],
    T₁.IsTree → T₂.IsTree → T₁.maxDegree ≤ 400 * ℓ → T₂.maxDegree ≤ 400 * ℓ →
    Fintype.card β₁ ≤ n₀ → Fintype.card β₂ ≤ n₀ →
    (∃ ψ : β₁ × Fin (400 * ℓ) ↪ S, ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T₁.Adj x.1 y.1) →
     Rd.Adj (ψ x).1 (ψ y).1) ∨
    (∃ ψ : β₂ × Fin (400 * ℓ) ↪ S, ∀ x y, ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ T₂.Adj x.1 y.1) →
     Bl.Adj (ψ x).1 (ψ y).1)) :
  TreeProp ℓ cN Rd S := by
 unfold TreeProp at hfail
 push_neg at hfail
 obtain ⟨m₂, T₂, hm₂, hm₂c, hT₂, hd₂, hno⟩ := hfail
 intro m T hm hmc hT hd
 have hc1 : Fintype.card (Fin m) ≤ n₀ := by
  rw [Fintype.card_fin]; exact (Nat.le_floor hmc).trans hn₀
 have hc2 : Fintype.card (Fin m₂) ≤ n₀ := by
  rw [Fintype.card_fin]; exact (Nat.le_floor hm₂c).trans hn₀
 rcases hkey (Fin m) (Fin m₂) T T₂ hT hT₂ (by convert hd) (by convert hd₂) hc1 hc2 with h | ⟨ψ, hψ⟩
 · exact h
 · exfalso
   obtain ⟨x, y, hxy, hbad⟩ := hno (ψ.trans ⟨fun s => ⟨s.1, hSU s.2⟩, fun a b h =>
    Subtype.ext (by have h' := congrArg Subtype.val h; exact h')⟩)
   exact hbad (hψ x y hxy)
end DPCaseI
namespace DPHost
open Finset DPChernoff DPUpper
theorem unif_host (N m₀ : ℕ) {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
  (h : 18 * (N : ℝ) ≤ θ ^ 2 * p * ((m₀ : ℝ) * m₀)) :
  ∑ AB ∈ DPKLR.PrsGe N m₀, ∑ S ∈ DPKLR.unifBad m₀ θ p AB, wt (Epairs N) p S ≤
   2 * Real.exp (-(N : ℝ)) := by
 refine (DPKLR.unif_union m₀ hp0 hp1 hθ0 hθ1).trans ?_
 have hc : (#(DPKLR.PrsGe N m₀) : ℝ) ≤ Real.exp (2 * N) := by
  have h1 : #(DPKLR.PrsGe N m₀) ≤ #((univ : Finset (Fin N)).powerset ×ˢ (univ : Finset (Fin N)).powerset) := by
   unfold DPKLR.PrsGe; exact card_filter_le _ _
  rw [card_product, card_powerset, card_univ, Fintype.card_fin, ← mul_pow] at h1
  have h2 : (#(DPKLR.PrsGe N m₀) : ℝ) ≤ 4 ^ N := by
   have : #(DPKLR.PrsGe N m₀) ≤ 4 ^ N := by simpa using h1
   exact_mod_cast this
  refine h2.trans ?_
  have : (4 : ℝ) ≤ Real.exp 2 := by
   have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
   have h2 := Real.exp_one_gt_d9
   rw [h1]; nlinarith
  calc (4 : ℝ) ^ N ≤ Real.exp 2 ^ N := pow_le_pow_left₀ (by norm_num) this N
    _ = Real.exp (2 * N) := by rw [← Real.exp_nat_mul]; ring_nf
 calc (#(DPKLR.PrsGe N m₀) : ℝ) * (2 * Real.exp (-(θ ^ 2 * p * ((m₀ : ℝ) * m₀) / 6)))
     ≤ Real.exp (2 * N) * (2 * Real.exp (-(3 * N))) := by
       refine mul_le_mul hc (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
         (by positivity) (Real.exp_pos _).le
       linarith
   _ = 2 * Real.exp (-(N : ℝ)) := by
       rw [mul_left_comm, ← Real.exp_add]; ring_nf
end DPHost
namespace DPHost
open Finset DPChernoff DPUpper DPKLR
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
set_option maxHeartbeats 8000000 in
theorem caseI_final {Q : (N : ℕ) → ℕ → ℝ → SimpleGraph (Fin N) → SimpleGraph (Fin N) → Prop} (hA : AQ Q) (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (δ₁ : ℝ) (hδ₁ : 0 < δ₁) (hδℓ : 1 < δ₁ * (4 * ℓ - 6)) :
  ∃ ηI : ℝ, 0 < ηI ∧ ηI ≤ 1 ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c : ℝ, 0 < c → c ≤ c₁ → ∃ N₀ : ℕ,
   ∀ (N : ℕ) (p : ℝ), N₀ ≤ N → (N : ℝ) ^ (-(1 / 2 : ℝ) + δ₁) ≤ p → p ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) →
   ∃ Bad : Finset (Finset (Sym2 (Fin N))), ∑ S ∈ Bad, wt (Epairs N) p S ≤ 1 / 50 ∧
    ∀ S ∈ (Epairs N).powerset, S ∉ Bad → ∀ Γ R : SimpleGraph (Fin N), gS S ≤ Γ → R ≤ Γ →
     (∀ U : Finset (Fin N), ηI * N / 2 ≤ #U →
      DPCaseI.TreeProp ℓ (c * N) R U ∧ DPCaseI.TreeProp ℓ (c * N) (Γ \ R) U) →
     Q N ℓ c Γ R := by
 unfold AQ at hA
 obtain ⟨εm, hεm, hg⟩ := hA ℓ hℓ δ₁ (1 / 3) hδ₁ hδℓ (by norm_num) (by norm_num)
 set K : ℝ := (((2 * 21 - 2).choose (21 - 1) : ℕ) : ℝ) with hK
 have hK1 : (1 : ℝ) ≤ K := by
  rw [hK]; exact_mod_cast Nat.choose_pos (by norm_num)
 set ε : ℝ := min (εm / 2) (1 / (4 * K)) with hε
 have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
 have hε1 : ε ≤ 1 := by
  refine (min_le_right _ _).trans ?_
  rw [div_le_one (by positivity)]; linarith
 have hεr : 4 * (2 * 21 - 2).choose (21 - 1) * ε ≤ 1 := by
  have h := min_le_right (εm / 2) (1 / (4 * K))
  rw [← hε, le_div_iff₀ (by positivity)] at h
  rw [hK] at h
  linarith
 obtain ⟨η, hη, n₀, hsel⟩ := caseI_select ε hε0 hε1 hεr
 set η' : ℝ := min η 1 with hη'
 have hη'0 : 0 < η' := lt_min hη one_pos
 have hη'1 : η' ≤ 1 := min_le_right _ _
 obtain ⟨c₁, hc₁, hgc⟩ := hg η' hη'0 hη'1
 refine ⟨η', hη'0, hη'1, c₁, hc₁, fun c hc hcc => ?_⟩
 obtain ⟨N₂, hN₂⟩ := hgc c hc hcc
 set θ : ℝ := ε / 4 with hθ
 have hθ0 : 0 < θ := by positivity
 have hθ3 : θ ≤ 1 / 3 := by rw [hθ]; linarith
 obtain ⟨n₅, hn₅⟩ := ev_pow (1 / 2) (4 / η + 1000 / (θ ^ 2 * η ^ 2) + n₀) (by norm_num)
 refine ⟨max N₂ (max n₅ (max n₀ 1000)), fun N p hN hp1 hp2 => ?_⟩
 have hNN₂ : N₂ ≤ N := (le_max_left _ _).trans hN
 have hNn₅ : n₅ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
 have hNn₀ : n₀ ≤ N := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
 have hN1000 : 1000 ≤ N := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
 have hNR : (1000 : ℝ) ≤ N := by exact_mod_cast hN1000
 have hN0 : (0 : ℝ) < N := by linarith
 have hN1 : (1 : ℝ) ≤ N := by linarith
 have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp1
 have hp1' : p ≤ 1 := by
  refine hp2.trans ?_
  exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
 have hpN : (N : ℝ) ^ (1 / 2 : ℝ) ≤ p * N := by
  have h1 : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ p :=
   (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans hp1
  have h2 := mul_le_mul_of_nonneg_right h1 hN0.le
  have h3 : (N : ℝ) ^ (-(1 / 2 : ℝ)) * N = (N : ℝ) ^ (1 / 2 : ℝ) := by
   nth_rewrite 2 [← Real.rpow_one (N : ℝ)]
   rw [← Real.rpow_add hN0]; norm_num
  linarith
 have hKp : 4 / η + 1000 / (θ ^ 2 * η ^ 2) + n₀ ≤ p * N := ((hn₅ N hNn₅).1).trans hpN
 have hNK : 4 / η + 1000 / (θ ^ 2 * η ^ 2) + n₀ ≤ N := hKp.trans (by nlinarith)
 have t1 : 0 < 4 / η := by positivity
 have t2 : 0 < 1000 / (θ ^ 2 * η ^ 2) := by positivity
 have t3 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
 have hηN : 4 ≤ η * N := by
  have h1 : 4 / η ≤ (N : ℝ) := by linarith
  rw [div_le_iff₀ hη] at h1; linarith
 set m₁ : ℕ := ⌊η * N⌋₊ with hm₁
 have hm₁ge : η * N / 2 ≤ m₁ := by
  have := Nat.lt_floor_add_one (η * N)
  rw [← hm₁] at this; linarith
 obtain ⟨Bg, hBg, hBgP⟩ := hN₂ N p hNN₂ hp1 hp2
 have hw : ∀ S, 0 ≤ wt (Epairs N) p S := wt_nonneg hp0.le hp1'
 set BU := (PrsGe N m₁).biUnion fun AB => unifBad m₁ θ p AB with hBU
 refine ⟨Bg ∪ BU, ?_, ?_⟩
 · have hun : ∑ S ∈ Bg ∪ BU, wt (Epairs N) p S ≤
     ∑ S ∈ Bg, wt (Epairs N) p S + ∑ S ∈ BU, wt (Epairs N) p S := by
    rw [← sum_union_inter]
    have : 0 ≤ ∑ S ∈ Bg ∩ BU, wt (Epairs N) p S := sum_nonneg fun S _ => hw S
    linarith
   have b2 : ∑ S ∈ BU, wt (Epairs N) p S ≤ 2 * Real.exp (-(N : ℝ)) := by
    refine (sum_biUnion_le' _ _ _ hw).trans (unif_host N m₁ hp0.le hp1' hθ0.le (by linarith) ?_)
    have h1 : η * N / 2 * (η * N / 2) ≤ (m₁ : ℝ) * m₁ :=
     mul_le_mul hm₁ge hm₁ge (by positivity) (by positivity)
    have h2 : 1000 / (θ ^ 2 * η ^ 2) ≤ p * N := by linarith
    rw [div_le_iff₀ (by positivity)] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ θ ^ 2 * p)
    have h4 := mul_le_mul_of_nonneg_right h2 hN0.le
    nlinarith
   have hexp : Real.exp (-(N : ℝ)) ≤ 1 / 1000 := by
    rw [Real.exp_neg, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have := Real.add_one_le_exp (N : ℝ)
    linarith
   linarith
 · intro S hS hbad Γ R hΓ hR hcase
   simp only [mem_union, not_or] at hbad
   obtain ⟨nG, nU⟩ := hbad
   have hSE := mem_powerset.mp hS
   have hU : Unif S m₁ θ p := unif_of_avoid S m₁ θ p hp0.le hθ0.le
    (fun AB hAB h => nU (mem_biUnion.mpr ⟨AB, hAB, h⟩)) hSE
   obtain ⟨C, F, hC, hFS, hFC, P, m, hPd, hPm, hεm', hreg⟩ :=
    hsel N hNn₀ (by linarith) S p θ hp0 hθ0.le (by rw [hθ]; linarith) hθ3 hU Γ R hΓ hR
   have hmη : η' * N ≤ m := by
    have h1 : η' * N ≤ η * N := mul_le_mul_of_nonneg_right (min_le_left _ _) hN0.le
    have h2 : (m : ℝ) * ε ≤ m * 1 := mul_le_mul_of_nonneg_left hε1 (Nat.cast_nonneg _)
    linarith
   exact hBgP S hS nG Γ R C F hC hFS hFC P m hPd hPm hmη (2 * ε) (by positivity)
     (by have := min_le_left (εm / 2) (1 / (4 * K)); rw [← hε] at this; linarith)
     (fun i j hij => ⟨(hreg i j hij).1, by have := (hreg i j hij).2; linarith⟩)
     (fun U _ hU => by
       rcases hC with h | h
       · rw [h]; exact (hcase U hU).1
       · rw [h]; exact (hcase U hU).2)
end DPHost
namespace DPTree
open Finset DPCaseI
lemma adj_split {N : ℕ} {Γ R Rd Bl : SimpleGraph (Fin N)} (hR : R ≤ Γ)
  (hRB : (Rd = R ∧ Bl = Γ \ R) ∨ (Rd = Γ \ R ∧ Bl = R)) {u v : Fin N} (h : Γ.Adj u v) :
  Rd.Adj u v ∨ Bl.Adj u v := by
 by_cases hr : R.Adj u v
 · rcases hRB with ⟨h1, h2⟩ | ⟨h1, h2⟩
   · left; rw [h1]; exact hr
   · right; rw [h2]; exact hr
 · have hs : (Γ \ R).Adj u v := (SimpleGraph.sdiff_adj _ _ _ _).mpr ⟨h, hr⟩
   rcases hRB with ⟨h1, h2⟩ | ⟨h1, h2⟩
   · right; rw [h2]; exact hs
   · left; rw [h1]; exact hs
lemma bound64 (k d β₀ n₀ : ℕ) :
  2 * (2 * k * β₀ + ((d + 3) * (β₀ + 2 * n₀) + β₀) + (2 * k + 1) * ((d * d + d + 1 + 3) *
    (2 * k * β₀ + ((d + 3) * (β₀ + 2 * n₀) + β₀) + 2 * n₀))) ≤
   4 * (k + 1) * (d * d + d + 4) * (2 * k + d + 5) * (β₀ + 2 * n₀) := by
 generalize hB : β₀ + 2 * n₀ = B
 have hβB : β₀ ≤ B := by omega
 have hnB : 2 * n₀ ≤ B := by omega
 have h1 : 2 * k * β₀ ≤ 2 * k * B := Nat.mul_le_mul_left _ hβB
 have hA : 2 * k * β₀ + ((d + 3) * B + β₀) ≤ (2 * k + d + 4) * B := by nlinarith
 have hA2 : 2 * k * β₀ + ((d + 3) * B + β₀) + 2 * n₀ ≤ (2 * k + d + 5) * B := by nlinarith
 have hI : (d * d + d + 1 + 3) * (2 * k * β₀ + ((d + 3) * B + β₀) + 2 * n₀) ≤
   (d * d + d + 4) * ((2 * k + d + 5) * B) := Nat.mul_le_mul (by omega) hA2
 have hA3 : (2 * k + d + 4) * B ≤ (d * d + d + 4) * ((2 * k + d + 5) * B) := by
  have : (2 * k + d + 4) * B ≤ (2 * k + d + 5) * B := Nat.mul_le_mul_right _ (by omega)
  exact this.trans (Nat.le_mul_of_pos_left _ (by positivity))
 have hJ : (2 * k + 1) * ((d * d + d + 1 + 3) * (2 * k * β₀ + ((d + 3) * B + β₀) + 2 * n₀))
   ≤ (2 * k + 1) * ((d * d + d + 4) * ((2 * k + d + 5) * B)) := Nat.mul_le_mul_left _ hI
 nlinarith
theorem tree_dich (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : ∃ R₀ K : ℕ, ∀ {N n : ℕ} (b : Fin n → Finset (Fin N))
  (H : SimpleGraph (Fin n)) (Γ : SimpleGraph (Fin N)) (C β₀ n₀ : ℕ) (cN η : ℝ),
  (∀ a c, a ≠ c → Disjoint (b a) (b c)) → (∀ a, #(b a) ≤ C) →
  (∀ a, ∀ u ∈ b a, ∀ v ∈ b a, u ≠ v → Γ.Adj u v) →
  (∀ a c x y, a ≠ c → (x = y ∨ H.Adj x y) → H.Adj x a → H.Adj y c →
   ∀ u ∈ b a, ∀ v ∈ b c, Γ.Adj u v) →
  (∀ X Y : Finset (Fin n), Disjoint X Y → β₀ ≤ #X → β₀ ≤ #Y → ∃ x ∈ X, ∃ y ∈ Y, H.Adj x y) →
  ⌊cN⌋₊ ≤ n₀ → 1 ≤ n₀ →
  (N : ℝ) - #(univ.biUnion b) ≤ η * N / 8 → (R₀ : ℝ) * n ≤ η * N / 8 →
  (K : ℝ) * (β₀ + 2 * n₀) * C < η * N / 4 →
  ∀ R : SimpleGraph (Fin N), R ≤ Γ → ∀ Rd Bl : SimpleGraph (Fin N),
   (Rd = R ∧ Bl = Γ \ R) ∨ (Rd = Γ \ R ∧ Bl = R) →
  ∀ U : Finset (Fin N), ¬ TreeProp ℓ cN Bl U → ∀ S ⊆ U, η * N / 2 ≤ #S → TreeProp ℓ cN Rd S := by
 classical
 obtain ⟨R₀, h64⟩ := DP64.lemma64 (400 * ℓ) (400 * ℓ) (by omega)
 refine ⟨R₀, 4 * (400 * ℓ + 1) * (400 * ℓ * (400 * ℓ) + 400 * ℓ + 4) * (2 * (400 * ℓ) + 400 * ℓ + 5),
  ?_⟩
 intro N n b H Γ C β₀ n₀ cN η hbd hbC hin hcol hJ hn₀ hn₁ hcov hR₀ hK R hR Rd Bl hRB U hfail S hSU hS
 set W : Finset (Fin n) := univ.filter fun a => R₀ ≤ #(b a ∩ S) with hW
 have hsplit : #S ≤ #(S \ univ.biUnion b) + ∑ a, #(b a ∩ S) := by
  have h1 : S ⊆ (S \ univ.biUnion b) ∪ univ.biUnion (fun a => b a ∩ S) := by
   intro x hx
   by_cases h : x ∈ univ.biUnion b
   · obtain ⟨a, _, ha⟩ := mem_biUnion.mp h
     exact mem_union_right _ (mem_biUnion.mpr ⟨a, mem_univ _, mem_inter.mpr ⟨ha, hx⟩⟩)
   · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩)
  exact (card_le_card h1).trans ((card_union_le _ _).trans
   (Nat.add_le_add_left (card_biUnion_le) _))
 have hout : (#(S \ univ.biUnion b) : ℝ) ≤ η * N / 8 := by
  have h1 : #(S \ univ.biUnion b) + #(univ.biUnion b) ≤ N := by
   have := card_le_card (show (S \ univ.biUnion b) ∪ univ.biUnion b ⊆ univ from subset_univ _)
   rw [card_univ, Fintype.card_fin, card_union_of_disjoint sdiff_disjoint] at this
   exact this
  have h2 : ((#(S \ univ.biUnion b) + #(univ.biUnion b) : ℕ) : ℝ) ≤ N := by exact_mod_cast h1
  push_cast at h2
  linarith
 have hsum : ∑ a, #(b a ∩ S) ≤ C * #W + R₀ * n := by
  rw [← sum_filter_add_sum_filter_not univ (fun a => R₀ ≤ #(b a ∩ S))]
  refine Nat.add_le_add ?_ ?_
  · refine (sum_le_sum fun a _ => (card_le_card inter_subset_left).trans (hbC a)).trans ?_
    rw [sum_const, smul_eq_mul, mul_comm]
  · refine (sum_le_sum fun a ha => (Nat.lt_of_not_le (mem_filter.mp ha).2).le).trans ?_
    rw [sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ ((card_filter_le _ _).trans (by simp))
 have hsumR : ((∑ a, #(b a ∩ S) : ℕ) : ℝ) ≤ C * #W + R₀ * n := by exact_mod_cast hsum
 have hsplitR : (#S : ℝ) ≤ #(S \ univ.biUnion b) + ((∑ a, #(b a ∩ S) : ℕ) : ℝ) := by
  exact_mod_cast hsplit
 have hCW : η * N / 4 ≤ (C : ℝ) * #W := by linarith
 have hWbig : 2 * (2 * (400 * ℓ) * β₀ + ((400 * ℓ + 3) * (β₀ + 2 * n₀) + β₀) + (2 * (400 * ℓ) + 1) *
   ((400 * ℓ * (400 * ℓ) + 400 * ℓ + 1 + 3) *
    (2 * (400 * ℓ) * β₀ + ((400 * ℓ + 3) * (β₀ + 2 * n₀) + β₀) + 2 * n₀))) < #W := by
  refine lt_of_le_of_lt (bound64 (400 * ℓ) (400 * ℓ) β₀ n₀) ?_
  have hlt : ((4 * (400 * ℓ + 1) * (400 * ℓ * (400 * ℓ) + 400 * ℓ + 4) * (2 * (400 * ℓ) + 400 * ℓ + 5) *
    (β₀ + 2 * n₀) : ℕ) : ℝ) * C < #W * C := by
   push_cast at hK ⊢
   linarith
  have hC0 : (0 : ℝ) < C := by
   rcases Nat.eq_zero_or_pos C with h0 | h0
   · exfalso
     rw [h0, Nat.cast_zero, mul_zero] at hK
     rw [h0, Nat.cast_zero, zero_mul] at hCW
     linarith
   · exact_mod_cast h0
  exact_mod_cast lt_of_mul_lt_mul_right hlt hC0.le
 refine tree_of_fail ℓ n₀ cN hn₀ Rd Bl U S hSU hfail ?_
 intro β₁ β₂ _ _ _ _ T₁ T₂ _ _ hT₁ hT₂ hd₁ hd₂ hc₁ hc₂
 exact h64 n₀ β₀ hn₁ Rd Bl b H W S (fun a ha => (mem_filter.mp ha).2) hbd
  (fun a _ u hu v hv huv => adj_split hR hRB (hin a u hu v hv huv))
  (fun a c x y hac hxy hxa hyc u hu v hv => adj_split hR hRB (hcol a c x y hac hxy hxa hyc u hu v hv))
  hJ hWbig β₁ β₂ T₁ T₂ hT₁ hT₂ hd₁ hd₂ hc₁ hc₂
end DPTree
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
def blk (N C : ℕ) (a : Fin (N / C)) : Finset (Fin N) := univ.filter fun v => v.val / C = a.val
lemma blk_disj (N C : ℕ) (a c : Fin (N / C)) (h : a ≠ c) : Disjoint (blk N C a) (blk N C c) := by
 refine disjoint_filter.mpr fun v _ h1 h2 => h (Fin.ext (h1.symm.trans h2))
lemma card_blk_le (N C : ℕ) (hC : 0 < C) (a : Fin (N / C)) : #(blk N C a) ≤ C := by
 have := card_le_card_of_injOn (s := blk N C a) (t := range C) (fun v => v.val % C)
  (fun v _ => mem_range.mpr (Nat.mod_lt _ hC)) (by
   intro v hv w hw h
   have h1 := (mem_filter.mp (mem_coe.mp hv)).2
   have h2 := (mem_filter.mp (mem_coe.mp hw)).2
   have h' : v.val % C = w.val % C := h
   apply Fin.ext
   rw [← Nat.div_add_mod v.val C, ← Nat.div_add_mod w.val C, h1, h2, h'])
 simpa using this
lemma blk_cover (N C : ℕ) (hC : 0 < C) : (N : ℝ) - #(univ.biUnion (blk N C)) ≤ C := by
 set T := (univ : Finset (Fin N)).filter fun v => N / C ≤ v.val / C with hT
 have hTc : #T ≤ C := by
  have := card_le_card_of_injOn (s := T) (t := range C) (fun v => v.val % C)
   (fun v _ => mem_range.mpr (Nat.mod_lt _ hC)) (by
    intro v hv w hw h
    have h1 := (mem_filter.mp (mem_coe.mp hv)).2
    have h2 := (mem_filter.mp (mem_coe.mp hw)).2
    have h1' : v.val / C ≤ N / C := Nat.div_le_div_right v.isLt.le
    have h2' : w.val / C ≤ N / C := Nat.div_le_div_right w.isLt.le
    have h' : v.val % C = w.val % C := h
    apply Fin.ext
    rw [← Nat.div_add_mod v.val C, ← Nat.div_add_mod w.val C, h', le_antisymm h1' h1,
     le_antisymm h2' h2])
  simpa using this
 have hsub : (univ : Finset (Fin N)) ⊆ univ.biUnion (blk N C) ∪ T := by
  intro v _
  by_cases hv : v.val / C < N / C
  · exact mem_union_left _ (mem_biUnion.mpr ⟨⟨v.val / C, hv⟩, mem_univ _,
     mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, not_lt.mp hv⟩)
 have h1 := (card_le_card hsub).trans (card_union_le _ _)
 rw [card_univ, Fintype.card_fin] at h1
 have h2 : (N : ℝ) ≤ #(univ.biUnion (blk N C)) + #T := by exact_mod_cast h1
 have h3 : (#T : ℝ) ≤ C := by exact_mod_cast hTc
 linarith
lemma cube_le (k : ℕ) : 1 + k * ((k + 1) * k) ≤ (k + 1) ^ 3 := by nlinarith
set_option maxHeartbeats 4000000 in
theorem tree_host (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c : ℝ, 0 < c → c ≤ c₁ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
  ∃ ET : Finset (Sym2 (Fin N)), (#ET : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) ∧
   ∀ Γ : SimpleGraph (Fin N), (∀ u v, u ≠ v → s(u, v) ∈ ET → Γ.Adj u v) →
   ∀ R : SimpleGraph (Fin N), R ≤ Γ → ∀ Rd Bl : SimpleGraph (Fin N),
    (Rd = R ∧ Bl = Γ \ R) ∨ (Rd = Γ \ R ∧ Bl = R) →
   ∀ U : Finset (Fin N), ¬ TreeProp ℓ (c * N) Bl U →
    ∀ S ⊆ U, η * N / 2 ≤ #S → TreeProp ℓ (c * N) Rd S := by
 classical
 obtain ⟨R₀, K, hTD⟩ := tree_dich ℓ hℓ
 set C : ℕ := ⌈8 * (R₀ : ℝ) / η⌉₊ + 1 with hCdef
 have hC1 : 1 ≤ C := by omega
 have hC0 : 0 < C := hC1
 have hCR : 8 * (R₀ : ℝ) / η ≤ C := by
  rw [hCdef]; push_cast; linarith [Nat.le_ceil (8 * (R₀ : ℝ) / η)]
 have hCR' : (R₀ : ℝ) ≤ η * C / 8 := by
  rw [div_le_iff₀ hη] at hCR; linarith
 have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC1
 set K' : ℝ := (K : ℝ) + 1 with hK'
 have hK'1 : 1 ≤ K' := by rw [hK']; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
 have hKK' : (K : ℝ) ≤ K' := by rw [hK']; linarith
 have hηne : η ≠ 0 := hη.ne'
 have hK'ne : K' ≠ 0 := by positivity
 have hCne : (C : ℝ) ≠ 0 := by positivity
 refine ⟨η / (64 * K' * C), by positivity, fun c hc hc₁ => ?_⟩
 set D : ℝ := 4096 * K' ^ 2 / η ^ 2 with hD
 have hD1 : 1 ≤ D := by
  rw [hD, le_div_iff₀ (by positivity)]
  have : η ^ 2 ≤ 1 := by nlinarith
  nlinarith
 set K₁ : ℝ := 2 * (2 * D + 4) + C * C + 2 with hK₁
 obtain ⟨n8, hn8⟩ := DPHost.ev_pow (1 / 8) K₁ (by norm_num)
 refine ⟨max n8 (⌈64 * K' * C / η * (D + 2)⌉₊ + 1), fun N hN => ?_⟩
 have hNn8 : n8 ≤ N := (le_max_left _ _).trans hN
 have hNb : 64 * K' * C / η * (D + 2) ≤ N := by
  have h := (le_max_right _ _).trans hN
  have : ((⌈64 * K' * C / η * (D + 2)⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast h
  push_cast at this
  linarith [Nat.le_ceil (64 * K' * C / η * (D + 2))]
 have hNpos : (0 : ℝ) < N := by
  have : (0 : ℝ) < 64 * K' * C / η * (D + 2) := by positivity
  linarith
 have hNb' : 64 * K' * C * (D + 2) ≤ η * N := by
  have := hNb
  rw [div_mul_eq_mul_div, div_le_iff₀ hη] at this
  linarith
 set n : ℕ := N / C with hn
 have hnN : (n : ℝ) ≤ N / C := Nat.cast_div_le
 have hnN' : (N : ℝ) / C - 1 ≤ n := by
  have h1 : N < (N / C + 1) * C := by
   nlinarith [Nat.div_add_mod N C, Nat.mod_lt N hC0]
  have h2 : (N : ℝ) < (n + 1) * C := by exact_mod_cast h1
  rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
  linarith
 have hηN : η * N ≤ N := mul_le_of_le_one_left hNpos.le hη1
 have hNCD : (D + 2) * C ≤ N := by
  have h0 : (0 : ℝ) ≤ C * (D + 2) := by positivity
  have h64 : (C : ℝ) * (D + 2) ≤ 64 * K' * C * (D + 2) := by nlinarith
  nlinarith
 have hnD : D + 1 ≤ n := by
  have : D + 2 ≤ (N : ℝ) / C := by rw [le_div_iff₀ (by positivity)]; linarith
  linarith
 have hn1 : (1 : ℝ) ≤ n := by linarith
 have hnpos : (0 : ℝ) < n := by linarith
 set p : ℝ := D / n with hp
 have hp0 : 0 ≤ p := by positivity
 have hp1 : p ≤ 1 := by rw [hp, div_le_one hnpos]; linarith
 have hpn : p * n = D := by rw [hp]; field_simp
 set β₀ : ℕ := ⌊η * N / (16 * K' * C)⌋₊ with hβ₀
 have hβlo : η * N / (32 * K' * C) ≤ β₀ := by
  have h1 : η * N / (16 * K' * C) - 1 < β₀ := Nat.sub_one_lt_floor _
  have h2 : 1 ≤ η * N / (32 * K' * C) := by
   have h0 : (0 : ℝ) ≤ K' * C := by positivity
   rw [le_div_iff₀ (by positivity)]; nlinarith
  have h3 : η * N / (16 * K' * C) = 2 * (η * N / (32 * K' * C)) := by field_simp <;> ring
  linarith
 have hβhi : (β₀ : ℝ) ≤ η * N / (16 * K' * C) := Nat.floor_le (by positivity)
 set k : ℕ := ⌈2 * D + Real.log (4 * n)⌉₊ with hk
 have hklo : 2 * D + Real.log (4 * n) ≤ k := Nat.le_ceil _
 have hJw : ∑ S ∈ (DPBlow.Pr n).powerset.filter (fun S => ∃ X Y : Finset (Fin n), Disjoint X Y ∧
   β₀ ≤ #X ∧ β₀ ≤ #Y ∧ ∀ x ∈ X, ∀ y ∈ Y, ¬ (DPBlow.Gi S).Adj x y), wt (DPBlow.Pr n) p S ≤ 1 / 4 := by
  have hgj : ∑ S ∈ (DPBlow.Pr n).powerset.filter (fun S => ∃ X Y : Finset (Fin n), Disjoint X Y ∧
    β₀ ≤ #X ∧ β₀ ≤ #Y ∧ ∀ x ∈ X, ∀ y ∈ Y, ¬ (DPBlow.Gi S).Adj x y), wt (DPBlow.Pr n) p S ≤
    4 ^ n * Real.exp (-(p * (β₀ : ℝ) ^ 2)) := by
   convert DPBlow.gi_joint (n := n) hp0 hp1 β₀
  refine hgj.trans ?_
  have hpβ : 4 * (n : ℝ) ≤ p * (β₀ : ℝ) ^ 2 := by
   have hb2 : (η * N / (32 * K' * C)) ^ 2 ≤ (β₀ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hβlo 2
   have hDb : D * (η * N / (32 * K' * C)) ^ 2 = 4 * ((N : ℝ) / C) ^ 2 := by
    rw [hD]; field_simp <;> ring
   have hnn : (n : ℝ) ^ 2 ≤ ((N : ℝ) / C) ^ 2 := pow_le_pow_left₀ (by positivity) hnN 2
   calc 4 * (n : ℝ) = 4 * (n : ℝ) ^ 2 / n := by rw [eq_div_iff hnpos.ne']; ring
     _ ≤ 4 * ((N : ℝ) / C) ^ 2 / n := by gcongr
     _ = D * (η * N / (32 * K' * C)) ^ 2 / n := by rw [hDb]
     _ ≤ D * (β₀ : ℝ) ^ 2 / n := by gcongr
     _ = p * (β₀ : ℝ) ^ 2 := by rw [hp]; ring
  have h4 := DPCaseII.four_pow_le n
  calc (4 : ℝ) ^ n * Real.exp (-(p * (β₀ : ℝ) ^ 2)) ≤ Real.exp (2 * n) * Real.exp (-(4 * n)) :=
        mul_le_mul h4 (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
    _ = Real.exp (-(2 * n)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 1 / 4 := by
        have h41 := DPCaseII.four_pow_le 1
        rw [Real.exp_neg]
        rw [pow_one, Nat.cast_one, mul_one] at h41
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
 have hDw : ∑ S ∈ (DPBlow.Pr n).powerset.filter (fun S => ∃ a, k ≤ #(S ∩ DPBlow.Qa a)),
   wt (DPBlow.Pr n) p S ≤ 1 / 4 := by
  have hgd : ∑ S ∈ (DPBlow.Pr n).powerset.filter (fun S => ∃ a, k ≤ #(S ∩ DPBlow.Qa a)),
    wt (DPBlow.Pr n) p S ≤ n * Real.exp (2 * p * n - k) := by
   convert DPBlow.gi_deg (n := n) hp0 hp1 k
  refine hgd.trans ?_
  have h1 : 2 * p * n - k ≤ -Real.log (4 * n) := by
   have : 2 * p * n = 2 * (p * n) := by ring
   rw [this, hpn]; linarith
  have h2 : Real.exp (2 * p * n - k) ≤ 1 / (4 * n) := by
   refine (Real.exp_le_exp.mpr h1).trans ?_
   rw [Real.exp_neg, Real.exp_log (by positivity), inv_eq_one_div]
  calc (n : ℝ) * Real.exp (2 * p * n - k) ≤ n * (1 / (4 * n)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 1 / 4 := by field_simp
 obtain ⟨S, hSp, hSno⟩ := exists_avoid (DPBlow.Pr n) hp0 hp1
  ((DPBlow.Pr n).powerset.filter (fun S => ∃ X Y : Finset (Fin n), Disjoint X Y ∧
   β₀ ≤ #X ∧ β₀ ≤ #Y ∧ ∀ x ∈ X, ∀ y ∈ Y, ¬ (DPBlow.Gi S).Adj x y) ∪
   (DPBlow.Pr n).powerset.filter (fun S => ∃ a, k ≤ #(S ∩ DPBlow.Qa a)))
  (by
   refine (sum_union_le_of_nonneg _ _ _ fun S => wt_nonneg hp0 hp1 S).trans_lt ?_
   linarith)
 have hS : S ⊆ DPBlow.Pr n := mem_powerset.mp hSp
 have hJ : ∀ X Y : Finset (Fin n), Disjoint X Y → β₀ ≤ #X → β₀ ≤ #Y →
   ∃ x ∈ X, ∃ y ∈ Y, (DPBlow.Gi S).Adj x y := by
  intro X Y hXY hX hY
  by_contra hno
  push_neg at hno
  exact hSno (mem_union_left _ (mem_filter.mpr ⟨hSp, X, Y, hXY, hX, hY, hno⟩))
 have hdeg : ∀ a, #(DPBlow.nb S a) ≤ k := by
  intro a
  refine (DPBlow.card_nb S hS a).trans ?_
  by_contra hlt
  exact hSno (mem_union_right _ (mem_filter.mpr ⟨hSp, a, (not_le.mp hlt).le⟩))
 set b : Fin n → Finset (Fin N) := blk N C with hb
 have hbC : ∀ a, #(b a) ≤ C := card_blk_le N C hC0
 set ET : Finset (Sym2 (Fin N)) := (univ.biUnion fun a => (b a ×ˢ b a).image
  (fun uv => s(uv.1, uv.2))) ∪ DPBlow.Acube b S with hET
 refine ⟨ET, ?_, ?_⟩
 · have hcl : #(univ.biUnion fun a => (b a ×ˢ b a).image (fun uv => s(uv.1, uv.2))) ≤ n * (C * C) := by
    have := card_biUnion_le_card_mul (univ : Finset (Fin n))
     (fun a => (b a ×ˢ b a).image (fun uv => s(uv.1, uv.2))) (C * C) (fun a _ =>
      card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul (hbC a) (hbC a)))
    simpa using this
   have hac := DPBlow.card_Acube b C k hbC S hdeg
   have htot : #ET ≤ n * (C * C) * (k + 1) ^ 3 := by
    refine (card_union_le _ _).trans ?_
    have := cube_le k
    calc _ ≤ n * (C * C) + n * (k * ((k + 1) * k) * (C * C)) := Nat.add_le_add hcl hac
      _ = n * (C * C) * (1 + k * ((k + 1) * k)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
   have htotR : (#ET : ℝ) ≤ n * (C * C) * ((k : ℝ) + 1) ^ 3 := by exact_mod_cast htot
   obtain ⟨hK1N, hKlog⟩ := hn8 N hNn8
   have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by
    have : (1 : ℝ) ≤ n := hn1
    have h2 : (n : ℝ) ≤ N := hnN.trans (div_le_self hNpos.le hCr)
    linarith)
   have hlog4 : Real.log (4 * n) ≤ 2 + Real.log N := by
    have h1 : Real.log (4 * n) ≤ Real.log (4 * N) :=
     Real.log_le_log (by positivity) (by
       have h2 : (n : ℝ) ≤ N := hnN.trans (div_le_self hNpos.le hCr)
       linarith)
    rw [Real.log_mul (by norm_num) hNpos.ne'] at h1
    have h4 : Real.log 4 < 2 := by
     have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
     rw [this]; linarith [Real.log_two_lt_d9]
    linarith
   have hkhi : (k : ℝ) < 2 * D + Real.log (4 * n) + 1 := Nat.ceil_lt_add_one (by
    have : 0 ≤ Real.log (4 * n) := Real.log_nonneg (by linarith)
    linarith)
   have hk8 : (k : ℝ) + 1 ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
    have : 2 * Real.log N ≤ K₁ * Real.log N := by
     have : (2 : ℝ) ≤ K₁ := by rw [hK₁]; nlinarith
     nlinarith
    have : 2 * (2 * D + 4) ≤ K₁ := by rw [hK₁]; nlinarith
    linarith
   have hC8 : (C : ℝ) * C ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
    have : (C : ℝ) * C ≤ K₁ := by rw [hK₁]; nlinarith
    linarith
   have hk3 : ((k : ℝ) + 1) ^ 3 ≤ (N : ℝ) ^ (3 / 8 : ℝ) := by
    have e : ((N : ℝ) ^ (1 / 8 : ℝ)) ^ (3 : ℕ) = (N : ℝ) ^ (3 / 8 : ℝ) := by
     rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    calc ((k : ℝ) + 1) ^ 3 ≤ ((N : ℝ) ^ (1 / 8 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hk8 3
      _ = _ := e
   have hN32 : (N : ℝ) ^ (3 / 2 : ℝ) = N * ((N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ)) := by
    rw [← Real.rpow_add hNpos, show (3 / 2 : ℝ) = 1 + (1 / 8 + 3 / 8) by norm_num,
      Real.rpow_add hNpos, Real.rpow_one]
   have hnN2 : (n : ℝ) ≤ N := hnN.trans (div_le_self hNpos.le hCr)
   rw [hN32]
   refine htotR.trans ?_
   have h0 : (0 : ℝ) ≤ (C : ℝ) * C := by positivity
   calc (n : ℝ) * (C * C) * ((k : ℝ) + 1) ^ 3 ≤ N * (C * C) * ((k : ℝ) + 1) ^ 3 := by gcongr
     _ ≤ N * ((N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ)) := by
         rw [mul_assoc]
         gcongr
 · intro Γ hΓ R hR Rd Bl hRB U hfail S' hS'U hS'
   have hin : ∀ a, ∀ u ∈ b a, ∀ v ∈ b a, u ≠ v → Γ.Adj u v := fun a u hu v hv huv =>
    hΓ u v huv (mem_union_left _ (mem_biUnion.mpr ⟨a, mem_univ _,
     mem_image.mpr ⟨(u, v), mem_product.mpr ⟨hu, hv⟩, rfl⟩⟩))
   have hcol : ∀ a c x y, a ≠ c → (x = y ∨ (DPBlow.Gi S).Adj x y) → (DPBlow.Gi S).Adj x a →
     (DPBlow.Gi S).Adj y c → ∀ u ∈ b a, ∀ v ∈ b c, Γ.Adj u v := by
    intro a c x y hac hxy hxa hyc u hu v hv
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp (blk_disj N C a c hac) hu (h ▸ hv)
    exact hΓ u v huv (mem_union_right _ (DPBlow.mem_Acube hac (DPBlow.mem_near hxy hxa hyc) hu hv))
   have hcov : (N : ℝ) - #(univ.biUnion b) ≤ η * N / 8 := by
    refine (blk_cover N C hC0).trans ?_
    have h0 : (0 : ℝ) ≤ K' * C := by positivity
    have : 8 * (C : ℝ) ≤ 64 * K' * C * (D + 2) := by nlinarith
    linarith
   have hR₀n : (R₀ : ℝ) * n ≤ η * N / 8 := by
    calc (R₀ : ℝ) * n ≤ η * C / 8 * (N / C) := by gcongr
      _ = η * N / 8 := by field_simp <;> ring
   set n₀ : ℕ := max 1 ⌊c * N⌋₊ with hn₀
   have hn₀R : (n₀ : ℝ) ≤ 1 + c * N := by
    rw [hn₀, Nat.cast_max, Nat.cast_one]
    have hcN : 0 ≤ c * N := by positivity
    exact max_le (by linarith) (by linarith [Nat.floor_le hcN])
   have hKb : (K : ℝ) * (β₀ + 2 * n₀) * C < η * N / 4 := by
    have h1 : (K : ℝ) * β₀ * C ≤ η * N / 16 := by
     calc (K : ℝ) * β₀ * C ≤ K' * (η * N / (16 * K' * C)) * C := by gcongr
       _ = η * N / 16 := by field_simp <;> ring
    have h2 : (K : ℝ) * (2 * n₀) * C ≤ 2 * K' * C + η * N / 32 := by
     have hcK : 2 * K' * C * c ≤ η / 32 := by
      have := mul_le_mul_of_nonneg_left hc₁ (show (0 : ℝ) ≤ 2 * K' * C by positivity)
      calc 2 * K' * C * c ≤ 2 * K' * C * (η / (64 * K' * C)) := this
        _ = η / 32 := by field_simp <;> ring
     calc (K : ℝ) * (2 * n₀) * C ≤ K' * (2 * (1 + c * N)) * C := by gcongr
       _ = 2 * K' * C + (2 * K' * C * c) * N := by ring
       _ ≤ 2 * K' * C + η / 32 * N := by gcongr
       _ = 2 * K' * C + η * N / 32 := by ring
    have h3 : 2 * K' * C ≤ η * N / 32 := by
     have h0 : (0 : ℝ) ≤ K' * C := by positivity
     nlinarith
    have h4 : 0 < η * N := by positivity
    nlinarith
   exact hTD b (DPBlow.Gi S) Γ C β₀ n₀ (c * N) η (blk_disj N C) hbC hin hcol hJ (le_max_right _ _)
    (le_max_left _ _) hcov hR₀n hKb R hR Rd Bl hRB U hfail S' hS'U hS'
end DPTree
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
open Finset DPChernoff DPBlow
theorem pick_I {β : Type*} [DecidableEq β] (E : Finset β) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
  (hE : 0 < #E) (Bad : Finset (Finset β)) (hBad : ∑ S ∈ Bad, wt E p S ≤ 1 / 50) :
  ∃ S ∈ E.powerset, S ∉ Bad ∧ (#S : ℝ) ≤ 4 * (p * #E) := by
 have hw : ∀ S, 0 ≤ wt E p S := wt_nonneg hp0.le hp1
 set A := E.powerset.filter (fun S => 4 * (p * #E) ≤ (#S : ℝ)) with hA
 have h₁ : ∑ S ∈ A, wt E p S ≤ 1 / 4 := size_markov E hp0 hp1 hE
 obtain ⟨S, hS, hno⟩ := DPTree.exists_avoid E hp0.le hp1 (Bad ∪ A) (by
  have := DPTree.sum_union_le_of_nonneg Bad A _ hw
  linarith)
 refine ⟨S, hS, fun h => hno (mem_union_left _ h), ?_⟩
 by_contra h
 exact hno (mem_union_right _ (mem_filter.mpr ⟨hS, (not_le.mp h).le⟩))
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
open Finset
open Classical in
set_option maxHeartbeats 16000000 in
theorem OMA.solution : OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R2.H4 := by
 delta OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R2_H2_R2.H4
 intro Q Tr hA0 hP ℓ hℓ δ hδ hδ1 hδℓ
 have hA : DPHost.AQ Q := by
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
 obtain ⟨ηI, hηI, hηI1, c₁I, hc₁I, hIfin⟩ := DPHost.caseI_final hA ℓ hℓ3 δ hδ hδℓ
 obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = ηI / 2 := ⟨_, rfl⟩
 have hα0 : 0 < α := by rw [hαdef]; positivity
 have hα1 : α ≤ 1 / 2 := by rw [hαdef]; linarith
 obtain ⟨η, hη0, hη1, c₁, hc₁, hPc⟩ := hP ℓ hℓ δ hδ hδ1 hδℓ α hα0 hα1
 obtain ⟨c₁T, hc₁T, hTfin⟩ := DPTree.tree_host ℓ hℓ1 η hη0 hη1
 obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min (min c₁I c₁) c₁T := ⟨_, rfl⟩
 have hc0 : 0 < c := by rw [hcdef]; exact lt_min (lt_min hc₁I hc₁) hc₁T
 have hcI : c ≤ c₁I := by rw [hcdef]; exact (min_le_left _ _).trans (min_le_left _ _)
 have hcP : c ≤ c₁ := by rw [hcdef]; exact (min_le_left _ _).trans (min_le_right _ _)
 have hcT : c ≤ c₁T := by rw [hcdef]; exact min_le_right _ _
 obtain ⟨q, hq2, NP, hPN⟩ := hPc c hc0 hcP
 obtain ⟨NI, hNI⟩ := hIfin c hc0 hcI
 obtain ⟨NT, hNT⟩ := hTfin c hc0 hcT
 obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (DPFinal.evG 10 δ hδ)
 refine ⟨c, hc0, q, hq2, max NP (max NI (max NT (max M 2))), fun d hd => ?_⟩
 have hdP : NP ≤ q ^ d := (le_max_left _ _).trans hd
 have hdI : NI ≤ q ^ d := ((le_max_left _ _).trans (le_max_right _ _)).trans hd
 have hdT : NT ≤ q ^ d := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hd
 have hdM : M ≤ q ^ d := ((le_max_left _ _).trans ((le_max_right _ _).trans
  ((le_max_right _ _).trans (le_max_right _ _)))).trans hd
 have hd2 : 2 ≤ q ^ d := ((le_max_right _ _).trans ((le_max_right _ _).trans
  ((le_max_right _ _).trans (le_max_right _ _)))).trans hd
 dsimp only
 set N : ℕ := q ^ d with hNdef
 obtain ⟨X, hXc, hXgood⟩ := hPN d hdP
 have hXc' : (#X : ℝ) ≤ (N : ℝ) ^ (3 / 2 + 2 * δ) / 2 := hXc
 have hN1 : 1 ≤ N := by omega
 have h10 : (10 : ℝ) ≤ (N : ℝ) ^ δ := hM N hdM
 set pt : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ) + δ) with hptdef
 have hpt0 : 0 < pt := DPFinal.rp_pos hN1 _
 have hpt14 : pt ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := DPFinal.rp_mono hN1 (by linarith)
 have hpt1 : pt ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1) (by linarith)
 obtain ⟨Bad, hBad, hIgood⟩ := hNI N pt hdI le_rfl hpt14
 obtain ⟨S, hS, hSBad, hScard⟩ :=
  DPFinal.pick_I (DPUpper.Epairs N) hpt0 hpt1 (DPFinal.Epairs_pos hd2) Bad hBad
 obtain ⟨ET, hETc, hETgood⟩ := hNT N hdT
 set Γ : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (↑(S ∪ X ∪ ET) : Set (Sym2 (Fin N))) with hΓ
 have hadj : ∀ u v : Fin N, u ≠ v → (s(u, v) ∈ S ∨ s(u, v) ∈ X ∨ s(u, v) ∈ ET) → Γ.Adj u v := by
  intro u v huv h
  rw [hΓ, SimpleGraph.fromEdgeSet_adj]
  refine ⟨?_, huv⟩
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
  tauto
 have hSΓ : DPKLR.gS S ≤ Γ := by
  intro u v huv
  simp only [DPKLR.gS, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at huv
  exact hadj u v huv.2 (Or.inl huv.1)
 have hXΓ : ∀ u v, u ≠ v → s(u, v) ∈ X → Γ.Adj u v := fun u v huv h => hadj u v huv (Or.inr (Or.inl h))
 have hETΓ : ∀ u v, u ≠ v → s(u, v) ∈ ET → Γ.Adj u v := fun u v huv h => hadj u v huv (Or.inr (Or.inr h))
 refine ⟨Γ, ?_, ?_⟩
 · have h1 : (Γ.edgeSet.ncard : ℝ) ≤ #(S ∪ X ∪ ET) := by
    have : Γ.edgeSet.ncard ≤ #(S ∪ X ∪ ET) := by
     rw [hΓ, SimpleGraph.edgeSet_fromEdgeSet, ← Set.ncard_coe_finset (S ∪ X ∪ ET)]
     exact Set.ncard_le_ncard Set.sdiff_subset (Finset.finite_toSet _)
    exact_mod_cast this
   have h2 : (#(S ∪ X ∪ ET) : ℝ) ≤ #S + #X + #ET := by
    have := (Finset.card_union_le (S ∪ X) ET).trans (Nat.add_le_add_right (Finset.card_union_le S X) _)
    exact_mod_cast this
   have hEpR : (#(DPUpper.Epairs N) : ℝ) ≤ N * N := by exact_mod_cast DPFinal.card_Epairs_le N
   have hA1 : pt * #(DPUpper.Epairs N) ≤ (N : ℝ) ^ (3 / 2 + δ) := by
    calc pt * #(DPUpper.Epairs N) ≤ pt * (N * N) := mul_le_mul_of_nonneg_left hEpR hpt0.le
      _ = (N : ℝ) ^ (3 / 2 + δ) := by rw [hptdef, DPFinal.rp_NN hN1]; congr 1; ring
   have hA2 : (N : ℝ) ^ (3 / 2 : ℝ) ≤ (N : ℝ) ^ (3 / 2 + δ) := DPFinal.rp_mono hN1 (by linarith)
   have hA3 : (N : ℝ) ^ δ * (N : ℝ) ^ (3 / 2 + δ) = (N : ℝ) ^ (3 / 2 + 2 * δ) := by
    rw [DPFinal.rp_add hN1]; congr 1; ring
   have hA0 := DPFinal.rp_pos hN1 (3 / 2 + δ)
   rw [← hA3] at hXc' ⊢
   nlinarith [mul_le_mul_of_nonneg_right h10 hA0.le]
 · intro R hR
   by_cases hcase : ∀ U : Finset (Fin N), ηI * N / 2 ≤ #U →
     DPCaseI.TreeProp ℓ (c * N) R U ∧ DPCaseI.TreeProp ℓ (c * N) (Γ \ R) U
   · exact hIgood S hS hSBad Γ R hSΓ hR hcase
   push_neg at hcase
   obtain ⟨U, hU, hfail⟩ := hcase
   have hUα : α * N ≤ #U := by rw [hαdef]; linarith
   obtain ⟨Rd, Bl, hRB, hBl⟩ : ∃ Rd Bl : SimpleGraph (Fin N),
     ((Rd = R ∧ Bl = Γ \ R) ∨ (Rd = Γ \ R ∧ Bl = R)) ∧ ¬ DPCaseI.TreeProp ℓ (c * N) Bl U := by
    by_cases h : DPCaseI.TreeProp ℓ (c * N) R U
    · exact ⟨R, Γ \ R, Or.inl ⟨rfl, rfl⟩, hfail h⟩
    · exact ⟨Γ \ R, R, Or.inr ⟨rfl, rfl⟩, h⟩
   have htree := hETgood Γ hETΓ R hR Rd Bl hRB U hBl
   exact hXgood Γ hXΓ R hR Rd Bl hRB U hUα
    (fun h => hBl (by unfold DPCaseI.TreeProp; convert h using 0))
    (fun S' hS' hc => by have := htree S' hS' hc; unfold DPCaseI.TreeProp at this; convert this using 0)
