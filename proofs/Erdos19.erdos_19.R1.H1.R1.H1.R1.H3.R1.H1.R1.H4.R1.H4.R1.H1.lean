import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @saphitv
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.lean (via LTS Wiki)
-- Uses the imported sum_excess_add_card and deg_eq_sum_vdeg_sub_one.

open Finset E19H1Analytic
namespace SixPencil
abbrev V := Fin 13
abbrev B := Finset V

lemma incidence (S : Finset B) (f : V → ℕ) :
    ∑ a ∈ S, ∑ x ∈ a, f x = ∑ x, (S.filter fun a => x ∈ a).card * f x := by
  rw [sum_comm' (t' := univ) (s' := fun x => S.filter fun a => x ∈ a)
    (by intros; simp)]
  simp

-- The six intersecting lines give 30 ordered incidences of distinct lines.
-- The pair budget leaves at most eight incidences beyond full support.
lemma center (S : Finset B) (hs : S.card = 6)
    (hl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1)
    (hi : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty)
    (hc : ∀ x : V, ∃ a ∈ S, x ∈ a)
    (hb : ∑ a ∈ S, a.card ≤ 21) :
    ∃ z : V, (∀ a ∈ S, z ∈ a) ∧ ∑ a ∈ S, a.card ≤ 18 := by
  let F := fun x : V => S.filter fun a => x ∈ a
  let d := fun x => (F x).card
  have ht : ∑ a ∈ S, a.card = ∑ x, d x := by simpa [d,F] using incidence S (fun _ => 1)
  have hd : ∀ x, 1 ≤ d x := by
    intro x
    obtain ⟨a,ha,hx⟩ := hc x
    exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hx⟩⟩
  have he : ∑ x, (d x - 1) ≤ 8 := by
    rw [sum_tsub_distrib _ (fun x _ => hd x), ← ht]
    simp [V]; omega
  have h30 : ∑ x, d x * (d x - 1) = 30 := by
    change (∑ x, (S.filter fun a => x ∈ a).card * (d x - 1)) = _
    rw [← incidence S (fun x => d x - 1)]
    calc
      _ = ∑ _a ∈ S, 5 := by
        refine sum_congr rfl fun a ha => ?_
        dsimp [d,F]
        rw [← deg_eq_sum_vdeg_sub_one S hl ha, filter_true_of_mem, card_erase_of_mem ha, hs]
        · intro b h
          exact hi a ha b (mem_erase.mp h).2 (mem_erase.mp h).1.symm
      _ = _ := by simp [hs]
  obtain ⟨z,hz⟩ : ∃ z, 4 ≤ d z := by
    by_contra! h
    have h' := sum_le_sum (s := (univ : Finset V)) (fun x _ =>
      Nat.mul_le_mul_right (d x - 1) (show d x ≤ 3 by have := h x; omega))
    rw [← mul_sum] at h'
    omega
  have hz6 : d z ≤ 6 := (card_le_card (filter_subset _ S)).trans hs.le
  have hrest : ∀ x ∈ univ.erase z, d x ≤ 7 - d z := by
    intro x hx
    have h1 : (F x ∩ F z).card ≤ 1 := by
      simp only [card_le_one, F, mem_inter, mem_filter]
      rintro a ⟨⟨ha,hax⟩,_,haz⟩ b ⟨⟨hb,hbx⟩,_,hbz⟩
      by_contra hab
      exact (mem_erase.mp hx).1 (card_le_one.mp (hl a ha b hb hab) x
        (mem_inter.mpr ⟨hax,hbx⟩) z (mem_inter.mpr ⟨haz,hbz⟩))
    have h2 := card_le_card (union_subset (show F x ⊆ S from filter_subset _ _)
      (show F z ⊆ S from filter_subset _ _))
    have h3 := card_union_add_card_inter (F x) (F z)
    dsimp [d]; omega
  have hh := sum_le_sum (fun x hx => Nat.mul_le_mul_right (d x - 1) (hrest x hx))
  rw [← mul_sum] at hh
  rw [← add_sum_erase _ _ (mem_univ z)] at he h30
  have eq : d z = 6 := by
    interval_cases m : d z <;> simp [m] at * <;> omega
  refine ⟨z, ?_, ?_⟩
  · have e := eq_of_subset_of_card_le (show F z ⊆ S from filter_subset _ _) (hs.trans eq.symm).le
    intro a ha
    exact (mem_filter.mp (show a ∈ F z by rw [e]; exact ha)).2
  · rw [ht, ← add_sum_erase _ _ (mem_univ z)]
    have h := sum_le_sum hrest
    rw [eq]; exact Nat.add_le_add_left (show ∑ x ∈ univ.erase z, d x ≤ 12 by simpa [eq,V] using h) 6

-- Label the two leaves of line i by 2i and 2i+1. Their sums are distinct
-- modulo 13. Away from the center, cancellation distinguishes meeting edges.
lemma color (L S : Finset B) (hs : S.card = 6) (z : V)
    (hl : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (sub : S ⊆ L) (hz : ∀ a ∈ S, z ∈ a)
    (h2 : ∀ a ∈ L, (a.erase z).card = 2)
    (hz' : ∀ a ∈ L, z ∈ a → a ∈ S)
    (hc : ∀ x : V, ∃ a ∈ S, x ∈ a) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let e := Fintype.equivFinOfCardEq (α := ↥S) (n := 6) (by simpa using hs)
  have hu (a b : ↥S) (x : V) (hx : x ≠ z) (ha : x ∈ a.val) (hb : x ∈ b.val) : a = b := by
    apply Subtype.ext
    by_contra h
    exact hx (card_le_one.mp (hl _ (sub a.property) _ (sub b.property) h) x
      (mem_inter.mpr ⟨ha,hb⟩) z (mem_inter.mpr ⟨hz _ a.property,hz _ b.property⟩))
  choose g hg using (show ∀ x : V, ∃ a : ↥S, x ∈ a.val from fun x => by
    obtain ⟨a,h,m⟩ := hc x
    exact ⟨⟨a,h⟩,m⟩)
  choose u v huv hp using (fun a : ↥S => card_eq_two.mp (h2 a.val (sub a.property)))
  let f := fun x : V => (⟨2 * (e (g x)).val + (if x = u (g x) then 0 else 1), by
    have := (e (g x)).isLt; split <;> omega⟩ : Fin 13)
  have inj (x y : V) (hx : x ≠ z) (hy : y ≠ z) (h : f x = f y) : x = y := by
    have h' := congrArg Fin.val h
    dsimp [f] at h'
    have eg : g x = g y := e.injective (Fin.ext (by split_ifs at h' <;> omega))
    rw [eg] at h'
    have mx : x ∈ (g y).val.erase z := mem_erase.mpr ⟨hx,eg ▸ hg x⟩
    have my : y ∈ (g y).val.erase z := mem_erase.mpr ⟨hy,hg y⟩
    rw [hp] at mx my
    simp only [mem_insert,mem_singleton] at mx my
    split_ifs at h' <;> first | omega | grind
  have pair (a : ↥S) : ∑ x ∈ a.val.erase z, f x =
      (⟨2 * (e a).val,by omega⟩ : Fin 13) + ⟨2 * (e a).val + 1,by omega⟩ := by
    have eq (x : V) (h : x ∈ a.val.erase z) : g x = a :=
      hu _ _ x (mem_erase.mp h).1 (hg x) (mem_erase.mp h).2
    have h1 := eq (u a) (by rw [hp]; simp)
    have h2' := eq (v a) (by rw [hp]; simp)
    rw [hp, sum_pair (huv a)]
    simp [f,h1,h2',(huv a).symm]
  refine ⟨fun a => ∑ x ∈ a.val.erase z, f x, ?_⟩
  rintro a b hab ⟨x,hx⟩ he
  obtain ⟨ha,hb⟩ := mem_inter.mp hx
  by_cases hxz : x = z
  · subst x
    let A : ↥S := ⟨a.val,hz' _ a.property ha⟩
    let D : ↥S := ⟨b.val,hz' _ b.property hb⟩
    change ∑ x ∈ A.val.erase z, f x = ∑ x ∈ D.val.erase z, f x at he
    rw [pair,pair] at he
    have key : Function.Injective (fun i : Fin 6 =>
        (⟨2 * i.val,by omega⟩ : Fin 13) + ⟨2 * i.val + 1,by omega⟩) := by
      intro i j h; have hh := congrArg Fin.val h; simp only [Fin.val_add] at hh; omega
    exact hab (Subtype.ext (congrArg (fun t : ↥S => t.val) (e.injective (key he))))
  have other (a : ↥L) (h : x ∈ a.val) :
      ∃ y, y ≠ x ∧ y ≠ z ∧ y ∈ a.val ∧ ∑ t ∈ a.val.erase z, f t = f x + f y := by
    have m : x ∈ a.val.erase z := mem_erase.mpr ⟨hxz,h⟩
    obtain ⟨y,hy⟩ := card_eq_one.mp (show ((a.val.erase z).erase x).card = 1 by
      rw [card_erase_of_mem m,h2 _ a.property])
    have hm := mem_erase.mp (show y ∈ (a.val.erase z).erase x by rw [hy]; simp)
    exact ⟨y,hm.1,(mem_erase.mp hm.2).1,(mem_erase.mp hm.2).2,by
      rw [← add_sum_erase _ _ m,hy,sum_singleton]⟩
  obtain ⟨y,hy,hyz,hay,ey⟩ := other a ha
  obtain ⟨w,_,hwz,hbw,ew⟩ := other b hb
  dsimp only at he
  rw [ey,ew] at he
  obtain rfl := inj y w hyz hwz (add_left_cancel he)
  exact hy (card_le_one.mp (hl _ a.property _ b.property (fun h => hab (Subtype.ext h)))
    y (mem_inter.mpr ⟨hay,hbw⟩) x hx)
end SixPencil

open SixPencil

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
  classical
  intro L hsize hl hcov h55 hs h5 hn hall
  let S := L.filter fun b => 3 ≤ b.card
  have sub : S ⊆ L := filter_subset _ _
  have hc : ∀ x : V, ∃ a ∈ S, x ∈ a := by
    have h : S.biUnion id = univ := eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_univ,Fintype.card_fin]; exact hall.ge)
    intro x
    exact mem_biUnion.mp (show x ∈ S.biUnion id by rw [h]; simp)
  have hi : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty := by
    intro a ha b hb hab
    by_contra h
    let T := S.erase a
    let e := Fintype.equivFinOfCardEq (α := ↥T) (n := 5) (by
      rw [Fintype.card_coe, show T = S.erase a from rfl,card_erase_of_mem ha,hs])
    let g : ↥S → ↥T := fun t => if hh : t.val = a then ⟨b,mem_erase.mpr ⟨hab.symm,hb⟩⟩
      else ⟨t.val,mem_erase.mpr ⟨hh,t.property⟩⟩
    apply hn
    refine ⟨fun t => e (g t), ?_⟩
    intro x y hxy hmeet he
    have heq := congrArg (fun t : ↥T => t.val) (e.injective he)
    dsimp [g] at heq
    split_ifs at heq <;> simp only at heq <;> grind [Finset.inter_comm,Subtype.ext]
  have hb : ∑ a ∈ S, a.card ≤ 21 := by
    have he := sum_excess_add_card L hsize hl hcov
    rw [show (13:ℕ).choose 2 = 78 by rfl] at he
    have he' := sum_le_sum_of_subset_of_nonneg (f := fun a : B => a.card.choose 2 - 1)
      sub (by intros; omega)
    have h := sum_le_sum (s := S) (f := fun a => 3 * a.card)
      (g := fun a => a.card.choose 2 - 1 + 7) (by
        intro a ha
        have h3 := (mem_filter.mp ha).2
        have hle := h5 a (sub ha)
        interval_cases a.card <;> decide)
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,hs] at h
    dsimp only [B,V,S] at he he' h ⊢
    omega
  obtain ⟨z,hz,ht⟩ := center S hs (fun a ha b hb => hl a (sub ha) b (sub hb)) hi hc hb
  have hlarge (a : B) (ha : a ∈ S) : a.card = 3 := by
    have h := sum_le_sum (s := S.erase a) (f := fun _ => 3) (g := fun b => b.card)
      (fun b h => (mem_filter.mp (mem_erase.mp h).2).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem ha,hs] at h
    rw [← add_sum_erase _ _ ha] at ht
    dsimp only [B,V,S] at h ht
    have := (mem_filter.mp ha).2
    omega
  have hz' (a : B) (ha : a ∈ L) (h : z ∈ a) : a ∈ S := by
    have hpos := hsize a ha
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (a.erase z).card by rw [card_erase_of_mem h]; omega)
    obtain ⟨b,hb,hbx⟩ := hc x
    by_contra hm
    exact (mem_erase.mp hx).1 (card_le_one.mp (hl _ ha _ (sub hb) (by rintro rfl; contradiction))
      x (mem_inter.mpr ⟨(mem_erase.mp hx).2,hbx⟩) z (mem_inter.mpr ⟨h,hz b hb⟩))
  apply color L S hs z hl sub hz _ hz' hc
  intro a ha
  by_cases hm : z ∈ a
  · rw [card_erase_of_mem hm,hlarge a (hz' a ha hm)]
  · rw [erase_eq_of_notMem hm]
    have := hsize a ha
    have h : ¬ 3 ≤ a.card := fun h => hm (hz a (mem_filter.mpr ⟨ha,h⟩))
    omega
