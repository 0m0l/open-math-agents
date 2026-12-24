import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H2_R1_H1
open Finset

variable {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]

/-- Number of neighbours of `u` in `S`. -/
def D (S : Finset (Fin n)) (u : Fin n) : ℕ := (S.filter fun x => F.Adj u x).card

theorem D_mono {S S' : Finset (Fin n)} (h : S ⊆ S') (u : Fin n) : D F S u ≤ D F S' u :=
  card_le_card (filter_subset_filter _ h)

theorem D_insert {S : Finset (Fin n)} {w : Fin n} (hw : w ∉ S) (u : Fin n) :
    D F (insert w S) u = D F S u + if F.Adj u w then 1 else 0 := by
  unfold D
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hw])]
  · rfl

theorem D_erase {S : Finset (Fin n)} {v : Fin n} (hv : v ∈ S) (u : Fin n) :
    D F S u = D F (S.erase v) u + if F.Adj u v then 1 else 0 := by
  have h := D_insert F (notMem_erase v S) u
  rwa [insert_erase hv] at h

theorem D_compl (B : Finset (Fin n)) (u : Fin n) : D F B u + D F Bᶜ u = D F univ u := by
  unfold D
  rw [← card_union_of_disjoint, ← filter_union, union_compl]
  exact disjoint_filter_filter disjoint_compl_right

theorem D_comm (S T : Finset (Fin n)) : ∑ u ∈ S, D F T u = ∑ v ∈ T, D F S v := by
  simp only [D, card_filter]
  rw [sum_comm]
  simp only [F.adj_comm]

theorem D_zero {S : Finset (Fin n)} {u x : Fin n} (h : D F S u = 0) (hx : x ∈ S) : ¬ F.Adj u x := by
  intro ha
  have : x ∈ S.filter fun x => F.Adj u x := mem_filter.2 ⟨hx, ha⟩
  rw [card_eq_zero.1 h] at this
  simp at this

theorem D_one {S : Finset (Fin n)} {u x y : Fin n} (h : D F S u ≤ 1) (hx : x ∈ S) (hy : y ∈ S)
    (ax : F.Adj u x) (ay : F.Adj u y) : x = y :=
  card_le_one.1 h x (mem_filter.2 ⟨hx, ax⟩) y (mem_filter.2 ⟨hy, ay⟩)

theorem D_pos {S : Finset (Fin n)} {u x : Fin n} (hx : x ∈ S) (ha : F.Adj u x) : 1 ≤ D F S u :=
  card_pos.2 ⟨x, mem_filter.2 ⟨hx, ha⟩⟩

def E (B : Finset (Fin n)) : ℕ := ∑ u ∈ B, D F B u

theorem E_insert {S : Finset (Fin n)} {w : Fin n} (hw : w ∉ S) :
    E F (insert w S) = E F S + 2 * D F S w := by
  unfold E
  rw [sum_insert hw, D_insert F hw, if_neg (F.irrefl)]
  have h1 : ∑ u ∈ S, D F (insert w S) u = ∑ u ∈ S, D F S u + D F S w := by
    rw [sum_congr rfl fun u _ => D_insert F hw u, sum_add_distrib]
    congr 1
    unfold D
    rw [card_filter]
    simp only [F.adj_comm]
  omega

theorem E_swap {B : Finset (Fin n)} {v w : Fin n} (hv : v ∈ B) (hw : w ∉ B) :
    E F (insert w (B.erase v)) + 2 * D F B v + 2 * (if F.Adj w v then 1 else 0)
      = E F B + 2 * D F B w := by
  have h1 := E_insert F (S := B.erase v) (w := w) (fun h => hw (mem_of_mem_erase h))
  have h2 := E_insert F (notMem_erase v B)
  rw [insert_erase hv] at h2
  have h3 := D_erase F hv w
  have h4 := D_erase F hv v
  rw [if_neg (F.irrefl)] at h4
  omega

def Bal (S : Finset (Fin n)) : Prop :=
  ∃ X Y : Finset (Fin n), Disjoint X Y ∧ X ∪ Y = S ∧ (∀ u ∈ X, ∀ v ∈ X, ¬ F.Adj u v) ∧
    (∀ u ∈ Y, ∀ v ∈ Y, ¬ F.Adj u v) ∧ X.card ≤ Y.card + 1 ∧ Y.card ≤ X.card + 1

theorem two_col (S : Finset (Fin n)) (h : ∀ S' ⊆ S, S'.Nonempty → ∃ u ∈ S', D F S' u ≤ 1) :
    ∃ χ : Fin n → Bool, ∀ u ∈ S, ∀ v ∈ S, F.Adj u v → χ u ≠ χ v := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => true, by simp⟩
    obtain ⟨u, hu, hd⟩ := h S subset_rfl hne
    obtain ⟨χ, hχ⟩ := ih (S.erase u) (erase_ssubset hu) fun S' hS' => h S' (hS'.trans (erase_subset _ _))
    by_cases hp : ∃ p ∈ S, F.Adj u p
    · obtain ⟨p, hpS, hup⟩ := hp
      have key : ∀ q ∈ S, F.Adj u q → q = p := fun q hq hq' => D_one F hd hq hpS hq' hup
      refine ⟨Function.update χ u (!χ p), ?_⟩
      intro a ha b hb hab
      by_cases hau : a = u
      · subst hau
        have := key b hb hab
        subst this
        simp [Function.update_of_ne hab.ne.symm]
      · by_cases hbu : b = u
        · subst hbu
          have := key a ha hab.symm
          subst this
          simp [Function.update_of_ne hau]
        · rw [Function.update_of_ne hau, Function.update_of_ne hbu]
          exact hχ a (mem_erase.2 ⟨hau, ha⟩) b (mem_erase.2 ⟨hbu, hb⟩) hab
    · push Not at hp
      refine ⟨χ, ?_⟩
      intro a ha b hb hab
      have hau : a ≠ u := by rintro rfl; exact hp b hb hab
      have hbu : b ≠ u := by rintro rfl; exact hp a ha hab.symm
      exact hχ a (mem_erase.2 ⟨hau, ha⟩) b (mem_erase.2 ⟨hbu, hb⟩) hab

theorem disc (S : Finset (Fin n)) (s : Fin n → ℤ)
    (h : ∀ u ∈ S, ∀ v ∈ S, F.Adj u v → s u = - s v) : ∑ u ∈ S, (D F S u : ℤ) * s u = 0 := by
  have h1 : ∑ u ∈ S, (D F S u : ℤ) * s u = ∑ u ∈ S, ∑ x ∈ S, if F.Adj u x then s u else 0 := by
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  have h2 : ∑ u ∈ S, ∑ x ∈ S, (if F.Adj u x then s u else 0)
      = - ∑ u ∈ S, ∑ x ∈ S, (if F.Adj u x then s u else 0) := by
    conv_rhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun u hu => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x hx => ?_
    by_cases ha : F.Adj u x
    · rw [if_pos ha, if_pos ha.symm, h u hu x hx ha]
    · rw [if_neg ha, if_neg (fun h => ha h.symm), neg_zero]
  rw [h1]
  linarith

theorem bal_of (S : Finset (Fin n)) (h : ∀ S' ⊆ S, S'.Nonempty → ∃ u ∈ S', D F S' u ≤ 1)
    (h2 : ∀ u ∈ S, D F S u ≤ 2)
    (h3 : (S.filter fun u => D F S u = 2).card ≤ (S.filter fun u => D F S u = 0).card + 1) :
    Bal F S := by
  obtain ⟨χ, hχ⟩ := two_col F S h
  have hd := disc F S (fun u => if χ u = true then 1 else -1) (by
    intro u hu v hv huv
    have := hχ u hu v hv huv
    cases h1 : χ u <;> cases h2 : χ v <;> simp_all)
  set I := S.filter fun u => D F S u = 0 with hI
  set T := S.filter fun u => D F S u = 2 with hT
  set X₁ := S.filter fun u => D F S u ≠ 0 ∧ χ u = true with hX₁
  set Y₁ := S.filter fun u => D F S u ≠ 0 ∧ χ u ≠ true with hY₁
  have hsum : X₁.card + Y₁.card + I.card = S.card := by
    rw [hX₁, hY₁, hI]
    simp only [card_filter]
    rw [← sum_add_distrib, ← sum_add_distrib, card_eq_sum_ones]
    refine sum_congr rfl fun u _ => ?_
    by_cases a : D F S u = 0 <;> by_cases b : χ u = true <;> simp [a, b]
  have b1 : (X₁.card : ℤ) ≤ Y₁.card + T.card := by
    have : (X₁.card : ℤ) - Y₁.card - T.card ≤ ∑ u ∈ S, (D F S u : ℤ) * (if χ u = true then 1 else -1) := by
      rw [hX₁, hY₁, hT]
      simp only [card_filter]
      push_cast
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_le_sum fun u hu => ?_
      have := h2 u hu
      interval_cases D F S u <;> by_cases b : χ u = true <;> simp [b]
    linarith
  have b2 : (Y₁.card : ℤ) ≤ X₁.card + T.card := by
    have : ∑ u ∈ S, (D F S u : ℤ) * (if χ u = true then 1 else -1) ≤ (X₁.card : ℤ) - Y₁.card + T.card := by
      rw [hX₁, hY₁, hT]
      simp only [card_filter]
      push_cast
      rw [← sum_sub_distrib, ← sum_add_distrib]
      refine sum_le_sum fun u hu => ?_
      have := h2 u hu
      interval_cases D F S u <;> by_cases b : χ u = true <;> simp [b]
    linarith
  obtain ⟨K, hK, hKc⟩ := exists_subset_card_eq (s := I) (n := S.card / 2 - X₁.card) (by omega)
  have hdis : Disjoint X₁ K := by
    rw [disjoint_left]
    intro u hu hu2
    exact (mem_filter.1 hu).2.1 (mem_filter.1 (hK hu2)).2
  have hsub : X₁ ∪ K ⊆ S := union_subset (filter_subset _ _) (hK.trans (filter_subset _ _))
  have c1 : (X₁ ∪ K).card = X₁.card + (S.card / 2 - X₁.card) := by
    rw [card_union_of_disjoint hdis, hKc]
  have c2 : (S \ (X₁ ∪ K)).card + (X₁ ∪ K).card = S.card := card_sdiff_add_card_eq_card hsub
  refine ⟨X₁ ∪ K, S \ (X₁ ∪ K), disjoint_sdiff, union_sdiff_of_subset hsub, ?_, ?_, by omega, by omega⟩
  · have key : ∀ a ∈ X₁ ∪ K, ∀ b ∈ X₁ ∪ K, F.Adj a b → χ a = true := by
      intro a ha b hb hab
      rcases mem_union.1 ha with h | h
      · exact (mem_filter.1 h).2.2
      · exact absurd hab (D_zero F (mem_filter.1 (hK h)).2 (hsub hb))
    intro a ha b hb hab
    exact hχ a (hsub ha) b (hsub hb) hab
      ((key a ha b hb hab).trans (key b hb a ha hab.symm).symm)
  · have key : ∀ a ∈ S \ (X₁ ∪ K), ∀ b ∈ S \ (X₁ ∪ K), F.Adj a b → χ a = false := by
      intro a ha b hb hab
      obtain ⟨ha1, ha2⟩ := mem_sdiff.1 ha
      by_contra hc
      apply ha2
      refine mem_union_left _ (mem_filter.2 ⟨ha1, ?_, by simpa using hc⟩)
      have := D_pos F (mem_sdiff.1 hb).1 hab
      omega
    intro a ha b hb hab
    exact hχ a (mem_sdiff.1 ha).1 b (mem_sdiff.1 hb).1 hab
      ((key a ha b hb hab).trans (key b hb a ha hab.symm).symm)

variable {F}

theorem Bal.symm' {S : Finset (Fin n)} {X Y : Finset (Fin n)} (h : X ∪ Y = S) : Y ∪ X = S := by
  rw [union_comm]; exact h

/-- Replace `w ∈ X` by `v`. -/
theorem bal1 {X Y : Finset (Fin n)} (hd : Disjoint X Y) (hX : ∀ u ∈ X, ∀ v ∈ X, ¬ F.Adj u v)
    (hY : ∀ u ∈ Y, ∀ v ∈ Y, ¬ F.Adj u v) (h1 : X.card ≤ Y.card + 1) (h2 : Y.card ≤ X.card + 1)
    {v w : Fin n} (hv : v ∉ X ∪ Y) (hvX : ∀ x ∈ X, ¬ F.Adj v x) (hw : w ∈ X) :
    Bal F (insert v ((X ∪ Y).erase w)) := by
  have hvX' : v ∉ X := fun h => hv (mem_union_left _ h)
  have hvY' : v ∉ Y := fun h => hv (mem_union_right _ h)
  have hwY : w ∉ Y := disjoint_left.1 hd hw
  have hc : (insert v (X.erase w)).card = X.card := by
    rw [card_insert_of_notMem (fun h => hvX' (mem_of_mem_erase h)), card_erase_add_one hw]
  refine ⟨insert v (X.erase w), Y, ?_, ?_, ?_, hY, by omega, by omega⟩
  · rw [disjoint_insert_left]
    exact ⟨hvY', hd.mono_left (erase_subset _ _)⟩
  · rw [insert_union, erase_union_distrib, erase_eq_of_notMem hwY]
  · intro a ha b hb hab
    rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
    · exact F.irrefl hab
    · exact hvX b (mem_of_mem_erase hb') hab
    · exact hvX a (mem_of_mem_erase ha') hab.symm
    · exact hX a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab

/-- Remove `x ∈ Y`, move `w` from `X` to `Y`, add `v` to `X`. -/
theorem bal2 {X Y : Finset (Fin n)} (hd : Disjoint X Y) (hX : ∀ u ∈ X, ∀ v ∈ X, ¬ F.Adj u v)
    (hY : ∀ u ∈ Y, ∀ v ∈ Y, ¬ F.Adj u v) (h1 : X.card ≤ Y.card + 1) (h2 : Y.card ≤ X.card + 1)
    {v w x : Fin n} (hv : v ∉ X ∪ Y) (hvX : ∀ x ∈ X, ¬ F.Adj v x) (hw : w ∈ X) (hx : x ∈ Y)
    (hwx : ∀ y ∈ Y, F.Adj w y → y = x) :
    Bal F (insert v ((X ∪ Y).erase x)) := by
  have hvX' : v ∉ X := fun h => hv (mem_union_left _ h)
  have hvY' : v ∉ Y := fun h => hv (mem_union_right _ h)
  have hwY : w ∉ Y := disjoint_left.1 hd hw
  have hxX : x ∉ X := disjoint_right.1 hd hx
  have hc : (insert v (X.erase w)).card = X.card := by
    rw [card_insert_of_notMem (fun h => hvX' (mem_of_mem_erase h)), card_erase_add_one hw]
  have hc' : (insert w (Y.erase x)).card = Y.card := by
    rw [card_insert_of_notMem (fun h => hwY (mem_of_mem_erase h)), card_erase_add_one hx]
  refine ⟨insert v (X.erase w), insert w (Y.erase x), ?_, ?_, ?_, ?_, by omega, by omega⟩
  · rw [disjoint_left]
    intro a ha hb
    rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
    · exact hvX' hw
    · exact hvY' (mem_of_mem_erase hb')
    · exact notMem_erase _ _ ha'
    · exact disjoint_left.1 hd (mem_of_mem_erase ha') (mem_of_mem_erase hb')
  · ext a
    simp only [mem_union, mem_insert, mem_erase]
    by_cases e1 : a = w
    · subst e1
      have : a ≠ x := fun h => hxX (h ▸ hw)
      tauto
    · by_cases e2 : a = x
      · subst e2; tauto
      · tauto
  · intro a ha b hb hab
    rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
    · exact F.irrefl hab
    · exact hvX b (mem_of_mem_erase hb') hab
    · exact hvX a (mem_of_mem_erase ha') hab.symm
    · exact hX a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab
  · intro a ha b hb hab
    rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
    · exact F.irrefl hab
    · exact ne_of_mem_erase hb' (hwx b (mem_of_mem_erase hb') hab)
    · exact ne_of_mem_erase ha' (hwx a (mem_of_mem_erase ha') hab.symm)
    · exact hY a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab

theorem bal3 {X Y : Finset (Fin n)} (hd : Disjoint X Y) (hX : ∀ u ∈ X, ∀ v ∈ X, ¬ F.Adj u v)
    (hY : ∀ u ∈ Y, ∀ v ∈ Y, ¬ F.Adj u v) (h1 : Y.card = X.card + 1)
    {v x : Fin n} (hv : v ∉ X ∪ Y) (hvX : ∀ x ∈ X, ¬ F.Adj v x) (hx : x ∈ Y) :
    Bal F (insert v ((X ∪ Y).erase x)) := by
  have hvX' : v ∉ X := fun h => hv (mem_union_left _ h)
  have hvY' : v ∉ Y := fun h => hv (mem_union_right _ h)
  have hxX : x ∉ X := disjoint_right.1 hd hx
  have hc : (insert v X).card = X.card + 1 := card_insert_of_notMem hvX'
  have hc' : (Y.erase x).card + 1 = Y.card := card_erase_add_one hx
  refine ⟨insert v X, Y.erase x, ?_, ?_, ?_, ?_, by omega, by omega⟩
  · rw [disjoint_insert_left]
    exact ⟨fun h => hvY' (mem_of_mem_erase h), hd.mono_right (erase_subset _ _)⟩
  · rw [insert_union, erase_union_distrib, erase_eq_of_notMem hxX]
  · intro a ha b hb hab
    rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
    · exact F.irrefl hab
    · exact hvX b hb' hab
    · exact hvX a ha' hab.symm
    · exact hX a ha' b hb' hab
  · intro a ha b hb
    exact hY a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)

theorem swap_compl {B : Finset (Fin n)} {v w : Fin n} (hv : v ∈ B) (hw : w ∉ B) :
    (insert w (B.erase v))ᶜ = insert v (Bᶜ.erase w) := by
  ext a
  simp only [mem_compl, mem_insert, mem_erase]
  by_cases e1 : a = v
  · subst e1
    have : a ≠ w := fun h => hw (h ▸ hv)
    tauto
  · tauto

theorem swap_card {B : Finset (Fin n)} {v w : Fin n} (hv : v ∈ B) (hw : w ∉ B) :
    (insert w (B.erase v)).card = B.card := by
  rw [card_insert_of_notMem (fun h => hw (mem_of_mem_erase h)), card_erase_add_one hv]

/-- If `B` has minimum inner edge count, a vertex of `B` with two inner neighbours forces every
outside vertex to have two neighbours in `B`. -/
theorem stepA (hF : ∀ u, D F univ u ≤ 3) {B X Y : Finset (Fin n)}
    (hmin : ∀ B' : Finset (Fin n), B'.card = B.card → Bal F B'ᶜ → E F B ≤ E F B')
    (hd : Disjoint X Y) (hXY : X ∪ Y = Bᶜ) (hX : ∀ u ∈ X, ∀ v ∈ X, ¬ F.Adj u v)
    (hY : ∀ u ∈ Y, ∀ v ∈ Y, ¬ F.Adj u v) (h1 : X.card ≤ Y.card + 1) (h2 : Y.card ≤ X.card + 1)
    {v : Fin n} (hv : v ∈ B) (hv2 : 2 ≤ D F B v) (hvX : ∀ x ∈ X, ¬ F.Adj v x) :
    ∀ x ∈ Bᶜ, 2 ≤ D F B x := by
  have hvc : v ∉ X ∪ Y := by rw [hXY]; simpa using hv
  have imp : ∀ w ∈ Bᶜ, Bal F (insert v ((X ∪ Y).erase w)) → 2 ≤ D F B w := by
    intro w hw hb
    have hw' : w ∉ B := by simpa using hw
    have e := E_swap F hv hw'
    have m := hmin _ (swap_card hv hw') (by rw [swap_compl hv hw', ← hXY]; exact hb)
    omega
  have hXB : ∀ x ∈ X, x ∈ Bᶜ := fun x hx => hXY ▸ mem_union_left _ hx
  have hYB : ∀ x ∈ Y, x ∈ Bᶜ := fun x hx => hXY ▸ mem_union_right _ hx
  have hX2 : ∀ w ∈ X, 2 ≤ D F B w := fun w hw => imp w (hXB w hw) (bal1 hd hX hY h1 h2 hvc hvX hw)
  have c1 : ∀ x ∈ Y, D F B x ≤ 1 → ∀ w ∈ X, ∃ y ∈ Y, F.Adj w y ∧ y ≠ x := by
    intro x hx hx1 w hw
    by_contra hcon
    push Not at hcon
    have := imp x (hYB x hx) (bal2 hd hX hY h1 h2 hvc hvX hw hx hcon)
    omega
  intro x hx
  rw [← hXY] at hx
  rcases mem_union.1 hx with hx | hx
  · exact hX2 x hx
  by_contra hx1
  have hx1 : D F B x ≤ 1 := by omega
  have c2 := c1 x hx hx1
  choose! f hf1 hf2 hf3 using c2
  have uniq : ∀ w ∈ X, ∀ y ∈ Y, F.Adj w y → y = f w := by
    intro w hw y hy hwy
    have a1 := D_compl F B w
    have a2 := hF w
    have a3 := hX2 w hw
    exact D_one F (S := Bᶜ) (u := w) (by omega) (hYB y hy) (hYB _ (hf1 w hw)) hwy (hf2 w hw)
  have big : ∀ w ∈ X, 2 ≤ D F B (f w) := by
    intro w hw
    by_contra hcon
    obtain ⟨y, hy, hwy, hne⟩ := c1 (f w) (hf1 w hw) (by omega) w hw
    exact hne (uniq w hw y hy hwy)
  have hle : X.card ≤ (Y.erase x).card := by
    refine card_le_card_of_injOn f (fun w hw => mem_erase.2 ⟨hf3 w hw, hf1 w hw⟩) ?_
    intro a ha b hb hab
    have a1 := D_compl F B (f a)
    have a2 := hF (f a)
    have a3 := big a ha
    exact D_one F (S := Bᶜ) (u := f a) (by omega) (hXB a ha) (hXB b hb) (hf2 a ha).symm
      (by rw [hab]; exact (hf2 b hb).symm)
  have hle2 := card_erase_add_one hx
  have := imp x (hYB x hx) (bal3 hd hX hY (by omega) hvc hvX hx)
  omega

/-- No vertex of a minimum `B` has three inner neighbours. -/
theorem step1 (hF : ∀ u, D F univ u ≤ 3) {B : Finset (Fin n)} (hB : B.card ≤ Bᶜ.card)
    (hmin : ∀ B' : Finset (Fin n), B'.card = B.card → Bal F B'ᶜ → E F B ≤ E F B')
    (hbal : Bal F Bᶜ) {v : Fin n} (hv : v ∈ B) : D F B v ≤ 2 := by
  by_contra hcon
  have a1 := D_compl F B v
  have a2 := hF v
  have hz : D F Bᶜ v = 0 := by omega
  have hex : ∃ w ∈ Bᶜ, D F B w ≤ 2 := by
    by_contra hall
    push Not at hall
    have s1 : ∑ w ∈ Bᶜ, 3 ≤ ∑ w ∈ Bᶜ, D F B w := sum_le_sum fun w hw => hall w hw
    have s2 : ∑ y ∈ B, D F Bᶜ y < ∑ y ∈ B, 3 := by
      refine sum_lt_sum (fun y _ => ?_) ⟨v, hv, by omega⟩
      have := D_compl F B y
      have := hF y
      omega
    rw [D_comm F Bᶜ B] at s1
    simp only [sum_const, smul_eq_mul] at s1 s2
    omega
  obtain ⟨w, hw, hw2⟩ := hex
  have hw' : w ∉ B := by simpa using hw
  obtain ⟨X, Y, hd, hXY, hX, hY, h1, h2⟩ := hbal
  have hvc : v ∉ X ∪ Y := by rw [hXY]; simpa using hv
  have hno : ∀ x ∈ Bᶜ, ¬ F.Adj v x := fun x hx => D_zero F hz hx
  have hb : Bal F (insert v (Bᶜ.erase w)) := by
    rw [← hXY] at hw hno ⊢
    rcases mem_union.1 hw with h | h
    · exact bal1 hd hX hY h1 h2 hvc (fun x hx => hno x (mem_union_left _ hx)) h
    · rw [union_comm X Y] at hvc hno ⊢
      exact bal1 hd.symm hY hX h2 h1 hvc (fun x hx => hno x (mem_union_left _ hx)) h
  have e := E_swap F hv hw'
  have m := hmin _ (swap_card hv hw') (by rw [swap_compl hv hw']; exact hb)
  omega

theorem part (hF : ∀ u, D F univ u ≤ 3) (B₀ : Finset (Fin n)) (hc₀ : B₀.card = n / 2)
    (hb₀ : Bal F B₀ᶜ) :
    ∃ C : Finset (Fin n), C.card = n / 2 ∧ Bal F Cᶜ ∧ ∀ u ∈ C, D F C u ≤ 1 := by
  classical
  let b2 : Finset (Fin n) → ℕ := fun B => (B.filter fun u => 2 ≤ D F B u).card
  have hb2 : ∀ B, b2 B ≤ n := fun B => (card_le_univ _).trans (by simp)
  obtain ⟨B, hBm, hBmin⟩ := exists_min_image
    ((univ : Finset (Finset (Fin n))).filter fun B => B.card = n / 2 ∧ Bal F Bᶜ)
    (fun B => E F B * (n + 1) + b2 B) ⟨B₀, by simp [hc₀, hb₀]⟩
  obtain ⟨hBc, hbal⟩ : B.card = n / 2 ∧ Bal F Bᶜ := by simpa using hBm
  have hmin0 : ∀ B' : Finset (Fin n), B'.card = B.card → Bal F B'ᶜ →
      E F B * (n + 1) + b2 B ≤ E F B' * (n + 1) + b2 B' := by
    intro B' h h'
    exact hBmin B' (by simp [h, h', hBc])
  have hminE : ∀ B' : Finset (Fin n), B'.card = B.card → Bal F B'ᶜ → E F B ≤ E F B' := by
    intro B' h h'
    have := hmin0 B' h h'
    have := hb2 B'
    by_contra hcon
    have h3 : (E F B' + 1) * (n + 1) ≤ E F B * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at h3
    omega
  have hcomp : Bᶜ.card = n - n / 2 := by rw [card_compl, Fintype.card_fin, hBc]
  have hD2 : ∀ v ∈ B, D F B v ≤ 2 := fun v hv => step1 hF (by omega) hminE hbal hv
  by_cases hT : ∃ v ∈ B, 2 ≤ D F B v
  swap
  · push Not at hT
    exact ⟨B, hBc, hbal, fun u hu => by have := hT u hu; omega⟩
  obtain ⟨v₀, hv₀, hv₀2⟩ := hT
  have hA2 : ∀ x ∈ Bᶜ, 2 ≤ D F B x := by
    obtain ⟨X, Y, hd, hXY, hX, hY, h1, h2⟩ := hbal
    by_cases h : ∃ x ∈ X, F.Adj v₀ x
    · obtain ⟨x, hx, hvx⟩ := h
      refine stepA hF hminE hd.symm (Bal.symm' hXY) hY hX h2 h1 hv₀ hv₀2 ?_
      intro y hy hvy
      have a1 := D_compl F B v₀
      have a2 := hF v₀
      have := D_one F (S := Bᶜ) (u := v₀) (by omega) (hXY ▸ mem_union_left _ hx)
        (hXY ▸ mem_union_right _ hy) hvx hvy
      subst this
      exact disjoint_left.1 hd hx hy
    · push Not at h
      exact stepA hF hminE hd hXY hX hY h1 h2 hv₀ hv₀2 h
  have hA1 : ∀ x ∈ Bᶜ, D F Bᶜ x ≤ 1 := by
    intro x hx
    have := D_compl F B x
    have := hF x
    have := hA2 x hx
    omega
  have hTA : ∀ v ∈ B, D F B v = 2 → D F Bᶜ v ≤ 1 := by
    intro v _ h
    have := D_compl F B v
    have := hF v
    omega
  have exch : ∀ v ∈ B, D F B v = 2 → ∀ w ∈ Bᶜ, Bal F (insert w (B.erase v))ᶜ := by
    intro v hv hv2 w hw
    have hw' : w ∉ B := by simpa using hw
    have hvA : v ∉ Bᶜ.erase w := fun h => by simpa [hv] using mem_of_mem_erase h
    rw [swap_compl hv hw']
    have e1 : ∀ u ∈ Bᶜ, D F (Bᶜ.erase w) u ≤ 1 := fun u hu =>
      (D_mono F (erase_subset _ _) u).trans (hA1 u hu)
    have e2 : D F (insert v (Bᶜ.erase w)) v ≤ 1 := by
      rw [D_insert F hvA, if_neg F.irrefl]
      exact (D_mono F (erase_subset _ _) v).trans (hTA v hv hv2)
    refine bal_of F _ ?_ ?_ ?_
    · intro S' hS' hne
      by_cases hvS : v ∈ S'
      · exact ⟨v, hvS, (D_mono F hS' v).trans e2⟩
      · obtain ⟨u, hu⟩ := hne
        have hsub : S' ⊆ Bᶜ := fun a ha => by
          rcases mem_insert.1 (hS' ha) with rfl | h
          · exact absurd ha hvS
          · exact mem_of_mem_erase h
        exact ⟨u, hu, (D_mono F hsub u).trans (hA1 u (hsub hu))⟩
    · intro u hu
      rcases mem_insert.1 hu with rfl | h
      · omega
      · rw [D_insert F hvA]
        have := e1 u (mem_of_mem_erase h)
        split_ifs <;> omega
    · have : ((insert v (Bᶜ.erase w)).filter fun u => D F (insert v (Bᶜ.erase w)) u = 2).card ≤ 1 := by
        refine le_trans (card_le_card ?_) (hTA v hv hv2)
        intro u hu
        obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
        rcases mem_insert.1 hu1 with rfl | h
        · omega
        · rw [D_insert F hvA] at hu2
          have := e1 u (mem_of_mem_erase h)
          split_ifs at hu2 with ha
          · exact mem_filter.2 ⟨mem_of_mem_erase h, ha.symm⟩
          · omega
      omega
  have nonadj : ∀ v ∈ B, D F B v = 2 → ∀ w ∈ Bᶜ, D F B w = 2 → ¬ F.Adj w v := by
    intro v hv hv2 w hw hw2 ha
    have hw' : w ∉ B := by simpa using hw
    have e := E_swap F hv hw'
    rw [if_pos ha] at e
    have m := hminE _ (swap_card hv hw') (exch v hv hv2 w hw)
    omega
  have hQ : ∃ w ∈ Bᶜ, D F B w = 2 ∧ ∃ y ∈ B, D F B y = 0 ∧ F.Adj w y := by
    by_contra hcon
    push Not at hcon
    have s1 : ∑ w ∈ Bᶜ, (D F (B.filter fun y => D F B y = 0) w + 6) ≤ ∑ w ∈ Bᶜ, 3 * D F B w := by
      refine sum_le_sum fun w hw => ?_
      have h2 := hA2 w hw
      have h3 := D_mono F (filter_subset (fun y => D F B y = 0) B) w
      have h4 := D_compl F B w
      have h5 := hF w
      by_cases h : D F B w = 2
      · have : D F (B.filter fun y => D F B y = 0) w = 0 := by
          refine card_eq_zero.2 (filter_eq_empty_iff.2 ?_)
          intro y hy
          exact hcon w hw h y (mem_filter.1 hy).1 (mem_filter.1 hy).2
        omega
      · omega
    have s2 : ∑ y ∈ B, 3 * D F Bᶜ y < ∑ y ∈ B, ((if D F B y = 0 then D F Bᶜ y else 0) + 6) := by
      refine sum_lt_sum (fun y hy => ?_) ⟨v₀, hv₀, ?_⟩
      · have h4 := D_compl F B y
        have h5 := hF y
        split_ifs <;> omega
      · have h4 := D_compl F B v₀
        have h5 := hF v₀
        split_ifs <;> omega
    rw [sum_add_distrib, D_comm F Bᶜ, sum_filter, ← mul_sum, D_comm F Bᶜ B] at s1
    rw [sum_add_distrib, ← mul_sum] at s2
    simp only [sum_const, smul_eq_mul] at s1 s2
    omega
  obtain ⟨w, hw, hw2, y₀, hy₀, hy₀0, hwy₀⟩ := hQ
  have hw' : w ∉ B := by simpa using hw
  set N := B.filter fun x => F.Adj w x with hN
  have hNc : N.card = 2 := hw2
  have hy₀N : y₀ ∈ N := mem_filter.2 ⟨hy₀, hwy₀⟩
  have noTT : ∀ v ∈ B, D F B v = 2 → ∃ u ∈ B, F.Adj v u ∧ D F B u ≤ 1 := by
    intro v hv hv2
    by_contra hcon
    push Not at hcon
    have hbal' := exch v hv hv2 w hw
    have m := hmin0 _ (swap_card hv hw') hbal'
    have e := E_swap F hv hw'
    rw [if_neg (nonadj v hv hv2 w hw hw2)] at e
    have e' : E F (insert w (B.erase v)) = E F B := by omega
    rw [e'] at m
    set M := B.filter fun x => F.Adj v x with hM
    have hMc : M.card = 2 := hv2
    have hvM : v ∉ M := fun h => F.irrefl (mem_filter.1 h).2
    have hMT : insert v M ⊆ B.filter fun u => 2 ≤ D F B u := by
      intro u hu
      rcases mem_insert.1 hu with rfl | h
      · exact mem_filter.2 ⟨hv, by omega⟩
      · obtain ⟨h1, h2⟩ := mem_filter.1 h
        exact mem_filter.2 ⟨h1, hcon u h1 h2⟩
    have hsub : ((insert w (B.erase v)).filter fun u => 2 ≤ D F (insert w (B.erase v)) u) ⊆
        insert w (((B.filter fun u => 2 ≤ D F B u) \ insert v M) ∪ N.erase y₀) := by
      intro u hu
      obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
      rcases mem_insert.1 hu1 with rfl | h
      · exact mem_insert_self _ _
      refine mem_insert_of_mem ?_
      obtain ⟨huv, huB⟩ := mem_erase.1 h
      rw [D_insert F (fun h => hw' (mem_of_mem_erase h))] at hu2
      have h3 := D_erase F hv u
      have h4 := hD2 u huB
      by_cases ha : F.Adj u w
      · refine mem_union_right _ (mem_erase.2 ⟨?_, mem_filter.2 ⟨huB, ha.symm⟩⟩)
        rintro rfl
        rw [if_pos ha] at hu2
        omega
      · rw [if_neg ha] at hu2
        refine mem_union_left _ (mem_sdiff.2 ⟨mem_filter.2 ⟨huB, by omega⟩, ?_⟩)
        intro h5
        rcases mem_insert.1 h5 with h6 | h6
        · exact huv h6
        · rw [if_pos (mem_filter.1 h6).2.symm] at h3
          omega
    have c1 := card_le_card hsub
    have c2 := card_insert_le w (((B.filter fun u => 2 ≤ D F B u) \ insert v M) ∪ N.erase y₀)
    have c3 := card_union_le ((B.filter fun u => 2 ≤ D F B u) \ insert v M) (N.erase y₀)
    have c4 := card_sdiff_add_card_eq_card hMT
    have c5 := card_insert_of_notMem hvM
    have c6 := card_erase_add_one hy₀N
    simp only [b2] at m
    omega
  have dgB : ∀ S' ⊆ B, S'.Nonempty → ∃ u ∈ S', D F S' u ≤ 1 := by
    intro S' hS' ⟨u, hu⟩
    by_contra hcon
    push Not at hcon
    have h1 := hcon u hu
    have h2 := D_mono F hS' u
    have h3 := hD2 u (hS' hu)
    obtain ⟨x, hx, hux, hx1⟩ := noTT u (hS' hu) (by omega)
    have h4 : (S'.filter fun x => F.Adj u x) = B.filter fun x => F.Adj u x :=
      eq_of_subset_of_card_le (filter_subset_filter _ hS') (by unfold D at h1 h2 h3; omega)
    have h5 : x ∈ S'.filter fun x => F.Adj u x := by rw [h4]; exact mem_filter.2 ⟨hx, hux⟩
    have h6 := hcon x (mem_filter.1 h5).1
    have h7 := D_mono F hS' x
    omega
  have hK : 2 * Bᶜ.card + (B.filter fun u => D F B u = 2).card ≤
      2 * B.card + (B.filter fun u => D F B u = 0).card := by
    have s1 : ∑ x ∈ Bᶜ, 2 ≤ ∑ x ∈ Bᶜ, D F B x := sum_le_sum hA2
    have s2 : ∑ y ∈ B, (D F Bᶜ y + if D F B y = 2 then 1 else 0) ≤
        ∑ y ∈ B, (2 + if D F B y = 0 then 1 else 0) := by
      refine sum_le_sum fun y hy => ?_
      have h4 := D_compl F B y
      have h5 := hF y
      have h6 := hD2 y hy
      split_ifs <;> omega
    rw [D_comm F Bᶜ B] at s1
    rw [sum_add_distrib, sum_add_distrib, ← card_filter, ← card_filter] at s2
    simp only [sum_const, smul_eq_mul] at s1 s2
    omega
  rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
  · refine ⟨Bᶜ, by omega, ?_, hA1⟩
    rw [compl_compl]
    exact bal_of F B dgB hD2 (by omega)
  · have hcc : (Bᶜ.erase w)ᶜ = insert w B := by
      ext a
      simp only [mem_compl, mem_erase, mem_insert]
      tauto
    refine ⟨Bᶜ.erase w, by rw [card_erase_of_mem hw]; omega, ?_, fun u hu =>
      (D_mono F (erase_subset _ _) u).trans (hA1 u (mem_of_mem_erase hu))⟩
    rw [hcc]
    have dS : ∀ u, D F (insert w B) u = D F B u + if F.Adj u w then 1 else 0 := D_insert F hw'
    have dw : D F (insert w B) w = 2 := by rw [dS, if_neg F.irrefl, hw2]
    refine bal_of F _ ?_ ?_ ?_
    · intro S' hS' hne
      by_cases hwS : w ∈ S'
      · by_cases hyS : y₀ ∈ S'
        · refine ⟨y₀, hyS, (D_mono F hS' y₀).trans ?_⟩
          rw [dS, hy₀0]
          split_ifs <;> omega
        · refine ⟨w, hwS, ?_⟩
          have : S'.filter (fun x => F.Adj w x) ⊆ N.erase y₀ := by
            intro x hx
            obtain ⟨h1, h2⟩ := mem_filter.1 hx
            refine mem_erase.2 ⟨fun h => hyS (h ▸ h1), mem_filter.2 ⟨?_, h2⟩⟩
            rcases mem_insert.1 (hS' h1) with rfl | h
            · exact absurd h2 F.irrefl
            · exact h
          have c := card_le_card this
          have c6 := card_erase_add_one hy₀N
          unfold D
          omega
      · refine dgB S' (fun a ha => ?_) hne
        rcases mem_insert.1 (hS' ha) with rfl | h
        · exact absurd ha hwS
        · exact h
    · intro u hu
      rcases mem_insert.1 hu with rfl | h
      · omega
      · have h1 := hD2 u h
        rw [dS]
        split_ifs with ha
        · by_contra h2
          exact nonadj u h (by omega) w hw hw2 ha.symm
        · omega
    · have t1 : ((insert w B).filter fun u => D F (insert w B) u = 2) ⊆
          insert w ((B.filter fun u => D F B u = 2) ∪ N.filter fun u => D F B u = 1) := by
        intro u hu
        obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
        rcases mem_insert.1 hu1 with rfl | h
        · exact mem_insert_self _ _
        refine mem_insert_of_mem (mem_union.2 ?_)
        rw [dS] at hu2
        split_ifs at hu2 with ha
        · exact Or.inr (mem_filter.2 ⟨mem_filter.2 ⟨h, ha.symm⟩, by omega⟩)
        · exact Or.inl (mem_filter.2 ⟨h, by omega⟩)
      have t2 : ((B.filter fun u => D F B u = 0) \ N.filter fun u => ¬ D F B u = 1) ⊆
          (insert w B).filter fun u => D F (insert w B) u = 0 := by
        intro u hu
        obtain ⟨hu1, hu2⟩ := mem_sdiff.1 hu
        obtain ⟨h1, h2⟩ := mem_filter.1 hu1
        refine mem_filter.2 ⟨mem_insert_of_mem h1, ?_⟩
        rw [dS, if_neg, h2]
        intro ha
        exact hu2 (mem_filter.2 ⟨mem_filter.2 ⟨h1, ha.symm⟩, by omega⟩)
      have c1 := card_le_card t1
      have c2 := card_insert_le w ((B.filter fun u => D F B u = 2) ∪ N.filter fun u => D F B u = 1)
      have c3 := card_union_le (B.filter fun u => D F B u = 2) (N.filter fun u => D F B u = 1)
      have c4 := card_le_card t2
      have c5 := le_card_sdiff (N.filter fun u => ¬ D F B u = 1) (B.filter fun u => D F B u = 0)
      have c6 := card_filter_add_card_filter_not (s := N) (fun u => D F B u = 1)
      omega

theorem start (c : Fin n → Fin 4) (hc : ∀ u v, F.Adj u v → c u ≠ c v) (i j k l : Fin 4)
    (hcov : ∀ x, x = i ∨ x = j ∨ x = k ∨ x = l) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hs : (univ.filter fun v => c v = i).card + (univ.filter fun v => c v = j).card = n / 2)
    (h1 : (univ.filter fun v => c v = k).card ≤ (univ.filter fun v => c v = l).card + 1)
    (h2 : (univ.filter fun v => c v = l).card ≤ (univ.filter fun v => c v = k).card + 1) :
    ∃ B : Finset (Fin n), B.card = n / 2 ∧ Bal F Bᶜ := by
  have dj : ∀ a b : Fin 4, a ≠ b →
      Disjoint (univ.filter fun v => c v = a) (univ.filter fun v => c v = b) := by
    intro a b hab
    rw [disjoint_left]
    intro x hx hy
    exact hab ((mem_filter.1 hx).2.symm.trans (mem_filter.1 hy).2)
  have ind : ∀ a : Fin 4, ∀ u ∈ univ.filter (fun v => c v = a), ∀ v ∈ univ.filter (fun v => c v = a),
      ¬ F.Adj u v := by
    intro a u hu v hv huv
    exact hc u v huv ((mem_filter.1 hu).2.trans (mem_filter.1 hv).2.symm)
  refine ⟨(univ.filter fun v => c v = i) ∪ (univ.filter fun v => c v = j), ?_,
    univ.filter (fun v => c v = k), univ.filter (fun v => c v = l), dj k l hkl, ?_, ind k, ind l, h1, h2⟩
  · rw [card_union_of_disjoint (dj i j hij), hs]
  · ext x
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_compl]
    constructor
    · rintro (h | h) (h' | h')
      · exact hik (h'.symm.trans h)
      · exact hjk (h'.symm.trans h)
      · exact hil (h'.symm.trans h)
      · exact hjl (h'.symm.trans h)
    · intro h
      rcases hcov (c x) with h' | h' | h' | h'
      · exact absurd (Or.inl h') h
      · exact absurd (Or.inr h') h
      · exact Or.inl h'
      · exact Or.inr h'

theorem partition (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (c : Fin n → Fin 4)
    (hF : F.maxDegree ≤ 3) (hc : ∀ u v : Fin n, F.Adj u v → c u ≠ c v)
    (he : ∀ i j : Fin 4, (Finset.univ.filter fun v => c v = i).card ≤
      (Finset.univ.filter fun v => c v = j).card + 1) :
    ∃ d : Fin n → Fin 3,
      (∀ u v : Fin n, F.Adj u v → d u = d v → d u = 2) ∧
      (∀ u v w : Fin n, d u = 2 → d v = 2 → d w = 2 → F.Adj u v → F.Adj u w → v = w) ∧
      (Finset.univ.filter fun v => d v = 2).card = n / 2 ∧
      (Finset.univ.filter fun v => d v = 0).card ≤ (Finset.univ.filter fun v => d v = 1).card + 1 ∧
      (Finset.univ.filter fun v => d v = 1).card ≤ (Finset.univ.filter fun v => d v = 0).card + 1 := by
  classical
  have hF' : ∀ u, D F univ u ≤ 3 := by
    intro u
    have h := (F.degree_le_maxDegree u).trans hF
    rw [← F.card_neighborFinset_eq_degree] at h
    refine le_trans (le_of_eq ?_) h
    unfold D
    congr 1
    ext x
    simp
  have hsum : (univ.filter fun v => c v = 0).card + (univ.filter fun v => c v = 1).card +
      (univ.filter fun v => c v = 2).card + (univ.filter fun v => c v = 3).card = n := by
    have := card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ) (fun _ _ => mem_univ _)
    rw [card_univ, Fintype.card_fin, Fin.sum_univ_four] at this
    omega
  have hst : ∃ B : Finset (Fin n), B.card = n / 2 ∧ Bal F Bᶜ := by
    have e01 := he 0 1; have e02 := he 0 2; have e03 := he 0 3
    have e10 := he 1 0; have e12 := he 1 2; have e13 := he 1 3
    have e20 := he 2 0; have e21 := he 2 1; have e23 := he 2 3
    have e30 := he 3 0; have e31 := he 3 1; have e32 := he 3 2
    by_cases p1 : (univ.filter fun v => c v = 0).card + (univ.filter fun v => c v = 1).card = n / 2
    · exact start c hc 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p1 e23 e32
    by_cases p2 : (univ.filter fun v => c v = 0).card + (univ.filter fun v => c v = 2).card = n / 2
    · exact start c hc 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p2 e13 e31
    by_cases p3 : (univ.filter fun v => c v = 0).card + (univ.filter fun v => c v = 3).card = n / 2
    · exact start c hc 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p3 e12 e21
    by_cases p4 : (univ.filter fun v => c v = 1).card + (univ.filter fun v => c v = 2).card = n / 2
    · exact start c hc 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p4 e03 e30
    by_cases p5 : (univ.filter fun v => c v = 1).card + (univ.filter fun v => c v = 3).card = n / 2
    · exact start c hc 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p5 e02 e20
    by_cases p6 : (univ.filter fun v => c v = 2).card + (univ.filter fun v => c v = 3).card = n / 2
    · exact start c hc 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) p6 e01 e10
    exfalso
    omega
  obtain ⟨B₀, hB₀, hb₀⟩ := hst
  obtain ⟨C, hC, ⟨X, Y, hd, hXY, hX, hY, h1, h2⟩, hC1⟩ := part hF' B₀ hB₀ hb₀
  have hXC : ∀ x ∈ X, x ∉ C := fun x hx => by
    have : x ∈ Cᶜ := hXY ▸ mem_union_left _ hx
    simpa using this
  have hYC : ∀ x ∈ Y, x ∉ C := fun x hx => by
    have : x ∈ Cᶜ := hXY ▸ mem_union_right _ hx
    simpa using this
  have hall : ∀ x, x ∉ C → x ∉ X → x ∈ Y := by
    intro x hx hx'
    have : x ∈ X ∪ Y := by rw [hXY]; simpa using hx
    exact (mem_union.1 this).resolve_left hx'
  let d : Fin n → Fin 3 := fun u => if u ∈ C then 2 else if u ∈ X then 0 else 1
  have d2 : ∀ u, d u = 2 ↔ u ∈ C := by
    intro u; simp only [d]; split_ifs with a b <;> simp [a]
  have d0 : ∀ u, d u = 0 ↔ u ∈ X := by
    intro u; simp only [d]; split_ifs with a b
    · simpa using fun h => hXC u h a
    · simp [b]
    · simp [b]
  have d1 : ∀ u, d u = 1 ↔ u ∈ Y := by
    intro u; simp only [d]; split_ifs with a b
    · simpa using fun h => hYC u h a
    · simp [disjoint_left.1 hd b]
    · simp [hall u a b]
  refine ⟨d, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv h
    have hu : d u = 0 ∨ d u = 1 ∨ d u = 2 := by
      generalize d u = z; revert z; decide
    rcases hu with hu | hu | hu
    · exact absurd huv (hX u ((d0 u).1 hu) v ((d0 v).1 (h ▸ hu)))
    · exact absurd huv (hY u ((d1 u).1 hu) v ((d1 v).1 (h ▸ hu)))
    · exact hu
  · intro u v w hu hv hw huv huw
    exact D_one F (hC1 u ((d2 u).1 hu)) ((d2 v).1 hv) ((d2 w).1 hw) huv huw
  · rw [← hC]; congr 1; ext x; simp [d2]
  · have a : (univ.filter fun v => d v = 0) = X := by ext x; simp [d0]
    have b : (univ.filter fun v => d v = 1) = Y := by ext x; simp [d1]
    rw [a, b]; exact h1
  · have a : (univ.filter fun v => d v = 0) = X := by ext x; simp [d0]
    have b : (univ.filter fun v => d v = 1) = Y := by ext x; simp [d1]
    rw [a, b]; exact h2

end OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H2_R1.H1 :=
  fun n F _ c hF hc he => OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H2_R1_H1.partition n F c hF hc he
