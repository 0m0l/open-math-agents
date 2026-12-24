import OMAStatements.S_mo_273536
import Mathlib

open OMA.S_mo_273536

namespace OMA.P_mo_273536
open Finset

def rs {n : ℕ} (s : Finset (Fin n)) (x : Col n) : Col n := fun i => if i ∈ s then x i else 0

lemma bf_rs {n : ℕ} (G : Gram n) (s t : Finset (Fin n)) (x y : Col n) :
    blockForm G s t x y = blockForm G univ univ (rs s x) (rs t y) := by
  unfold blockForm
  symm
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [rs, hi])]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_subset (Finset.subset_univ t) (fun j _ hj => by simp [rs, hj])]
  apply Finset.sum_congr rfl
  intro j hj
  simp [rs, hi, hj]

lemma bf_zero_left {n : ℕ} (G : Gram n) (s t : Finset (Fin n)) (y : Col n) :
    blockForm G s t 0 y = 0 := by simp [blockForm]

lemma bf_zero_right {n : ℕ} (G : Gram n) (s t : Finset (Fin n)) (x : Col n) :
    blockForm G s t x 0 = 0 := by simp [blockForm]

lemma bf_scale {n : ℕ} (G : Gram n) (s t : Finset (Fin n)) (x y x' y' : Col n) (α β : ℝ)
    (hx : ∀ i ∈ s, x' i = α * x i) (hy : ∀ j ∈ t, y' j = β * y j) :
    blockForm G s t x' y' = α * β * blockForm G s t x y := by
  unfold blockForm; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj
  rw [hx i hi, hy j hj]; ring

lemma part1 {n : ℕ} (G : Gram n) (r : ℝ) : (∃ s, reaches G s r) ↔
      ∃ x y : Col n, (∀ i, x i*y i=0) ∧
        0<blockForm G univ univ x x ∧ 0<blockForm G univ univ y y ∧
        r*(blockForm G univ univ x x * blockForm G univ univ y y) ≤ (blockForm G univ univ x y)^2 := by
  constructor
  · rintro ⟨s, x, y, hA, hB, hr⟩
    refine ⟨rs s x, rs sᶜ y, ?_, ?_, ?_, ?_⟩
    · intro i; by_cases h : i ∈ s <;> simp [rs, h]
    · rwa [← bf_rs]
    · rwa [← bf_rs]
    · rwa [← bf_rs, ← bf_rs, ← bf_rs]
  · rintro ⟨x, y, hxy, hA, hB, hr⟩
    let s : Finset (Fin n) := univ.filter (fun i => x i ≠ 0)
    have hx : rs s x = x := by
      funext i; by_cases h : x i = 0 <;> simp [rs, s, h]
    have hy : rs sᶜ y = y := by
      funext i
      by_cases h : x i = 0
      · simp [rs, s, h]
      · have := hxy i
        have hy0 : y i = 0 := by
          rcases mul_eq_zero.mp this with h' | h'
          · exact absurd h' h
          · exact h'
        simp [rs, s, h, hy0]
    refine ⟨s, x, y, ?_, ?_, ?_⟩
    · rw [bf_rs, hx]; exact hA
    · rw [bf_rs, hy]; exact hB
    · rw [bf_rs, bf_rs G sᶜ, bf_rs G s sᶜ, hx, hy]; exact hr

lemma part2 {n : ℕ} (G : Gram n) (hpd : ∀ z : Col n, z≠0 → 0<blockForm G univ univ z z)
    (s : Finset (Fin n)) (t : ℝ) (ht : 0<t) :
    (reaches G s (t^2) ↔ ∃ z : Col n, z≠0 ∧ pencil G s t z≤0) := by
  constructor
  · rintro ⟨x, y, hA, hB, hr⟩
    set A := blockForm G s s x x
    set B := blockForm G sᶜ sᶜ y y
    set C := blockForm G s sᶜ x y
    have hAB : 0 < A * B := mul_pos hA hB
    have hC : C ≠ 0 := by
      intro h; rw [h] at hr; nlinarith [mul_pos (pow_pos ht 2) hAB]
    let z : Col n := fun i => if i ∈ s then C * x i else -(t*A) * y i
    have h1 : blockForm G s s z z = C * C * A :=
      bf_scale G s s x x z z C C (fun i hi => by simp [z, hi]) (fun i hi => by simp [z, hi])
    have h2 : blockForm G sᶜ sᶜ z z = (-(t*A)) * (-(t*A)) * B :=
      bf_scale G sᶜ sᶜ y y z z _ _ (fun i hi => by simp [z, Finset.mem_compl.mp hi])
        (fun i hi => by simp [z, Finset.mem_compl.mp hi])
    have h3 : blockForm G s sᶜ z z = C * (-(t*A)) * C :=
      bf_scale G s sᶜ x y z z _ _ (fun i hi => by simp [z, hi])
        (fun i hi => by simp [z, Finset.mem_compl.mp hi])
    refine ⟨z, ?_, ?_⟩
    · intro hz
      have : blockForm G s s z z = 0 := by rw [hz]; exact bf_zero_left _ _ _ _
      rw [h1] at this
      have : C * C * A > 0 := mul_pos (mul_self_pos.mpr hC) hA
      linarith
    · unfold pencil
      rw [h1, h2, h3]
      have : t * A * (t^2 * (A * B) - C^2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      nlinarith [this]
  · rintro ⟨z, hz, hp⟩
    have hsplit : ∀ i, z i = rs s z i + rs sᶜ z i := by
      intro i; by_cases h : i ∈ s <;> simp [rs, h]
    have hA : ∀ u : Finset (Fin n), rs u z ≠ 0 → 0 < blockForm G u u z z := by
      intro u hu; rw [bf_rs]; exact hpd _ hu
    have hC : ∀ u v : Finset (Fin n), rs u z = 0 → blockForm G u v z z = 0 := by
      intro u v hu; rw [bf_rs, hu]; exact bf_zero_left _ _ _ _
    have hC' : ∀ u v : Finset (Fin n), rs v z = 0 → blockForm G u v z z = 0 := by
      intro u v hv; rw [bf_rs, hv]; exact bf_zero_right _ _ _ _
    unfold pencil at hp
    by_cases h1 : rs s z = 0
    · exfalso
      have h2 : rs sᶜ z ≠ 0 := by
        intro h2; apply hz; funext i; rw [hsplit i, h1, h2]; simp
      have := hA sᶜ h2
      rw [hC s s h1, hC s sᶜ h1] at hp
      nlinarith
    by_cases h2 : rs sᶜ z = 0
    · exfalso
      have := hA s h1
      rw [hC sᶜ sᶜ h2, hC' s sᶜ h2] at hp
      nlinarith
    refine ⟨z, z, hA s h1, hA sᶜ h2, ?_⟩
    have a := hA s h1
    have b := hA sᶜ h2
    set A := blockForm G s s z z
    set B := blockForm G sᶜ sᶜ z z
    set C := blockForm G s sᶜ z z
    have hneg : 0 ≤ -2*C - t*(A+B) := by linarith
    have hsq : (t*(A+B))^2 ≤ (2*C)^2 := by
      have h0 : 0 ≤ t*(A+B) := by positivity
      nlinarith
    nlinarith [sq_nonneg (A - B), sq_nonneg t]

/-! squareDigit -/

lemma sd_zero (L w : ℕ) (r : Fin 3) :
    squareDigit (L+1) w 0 r = if r.val < w%4 then 1 else 0 := rfl

lemma sd_succ (L w : ℕ) (j : Fin L) (r : Fin 3) :
    squareDigit (L+1) w j.succ r = 2 * squareDigit L (w/4) j r := rfl

lemma sd_sum (L : ℕ) : ∀ w : ℕ, w < 4^L →
    ∑ k : Fin L, ∑ r : Fin 3, squareDigit L w k r * squareDigit L w k r = w := by
  induction L with
  | zero => intro w hw; simp at hw; simp [hw]
  | succ L ih =>
    intro w hw
    rw [Fin.sum_univ_succ]
    simp only [sd_zero, sd_succ]
    have hw' : w / 4 < 4^L := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at hw; exact hw
    have e2 : ∑ k : Fin L, ∑ r : Fin 3, 2 * squareDigit L (w/4) k r * (2 * squareDigit L (w/4) k r)
        = 4 * (w/4) := by
      have h := ih (w/4) hw'
      calc _ = 4 * ∑ k : Fin L, ∑ r : Fin 3, squareDigit L (w/4) k r * squareDigit L (w/4) k r := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro k _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro r _
            ring
        _ = 4 * (w/4) := by rw [h]
    rw [e2]
    have e1 : ∑ r : Fin 3, (if r.val < w%4 then 1 else 0) * (if r.val < w%4 then 1 else 0) = w % 4 := by
      rw [Fin.sum_univ_three]
      have : w % 4 < 4 := Nat.mod_lt _ (by norm_num)
      rcases (by omega : w%4 = 0 ∨ w%4 = 1 ∨ w%4 = 2 ∨ w%4 = 3) with h | h | h | h <;> simp [h]
    rw [e1]; omega

lemma gram_int {n L : ℕ} (w : Fin n → ℕ) (hw : ∀ i, w i < 4^L) (i j : Fin n) :
    ∑ k : Row n L, integerEntry w L k i * integerEntry w L k j
      = 2 * ((if i = j then (w i : ℤ) else 0) + (w i : ℤ) * (w j : ℤ)) := by
  have hpair : ∀ k : Row n L, integerEntry w L k i * integerEntry w L k j
      = unsignedEntry w L k.2 i * unsignedEntry w L k.2 j := by
    rintro ⟨b, t⟩; cases b <;> simp [integerEntry]
  simp_rw [hpair]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  rw [Fintype.sum_option]
  simp only [unsignedEntry, Fintype.sum_prod_type]
  push_cast
  congr 1
  rw [add_comm]
  congr 1
  by_cases hij : i = j
  · subst hij
    simp only [if_true]
    rw [Finset.sum_eq_single i]
    · simp only [if_true]
      exact_mod_cast sd_sum L (w i) (hw i)
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [if_neg hij]
    apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro k _
    apply Finset.sum_eq_zero; intro r _
    by_cases ha : a = i
    · subst ha; simp [hij]
    · simp [ha]

lemma gram_real {n L : ℕ} (w : Fin n → ℕ) (hw : ∀ i, w i < 4^L) (i j : Fin n) :
    inputGram (design w L) i j = 2 * ((if i = j then (w i : ℝ) else 0) + (w i : ℝ) * (w j : ℝ)) := by
  unfold inputGram design
  have := gram_int w hw i j
  have h2 : ((∑ k : Row n L, integerEntry w L k i * integerEntry w L k j : ℤ) : ℝ)
      = ((2 * ((if i = j then (w i : ℤ) else 0) + (w i : ℤ) * (w j : ℤ)) : ℤ) : ℝ) := by rw [this]
  push_cast at h2
  rw [h2]

lemma bf_formula {n : ℕ} (G : Gram n) (W : Fin n → ℝ)
    (hG : ∀ i j, G i j = 2 * ((if i = j then W i else 0) + W i * W j))
    (s t : Finset (Fin n)) (x y : Col n) :
    blockForm G s t x y = 2 * (∑ i ∈ s, (if i ∈ t then W i * x i * y i else 0)
      + (∑ i ∈ s, W i * x i) * (∑ j ∈ t, W j * y j)) := by
  have key : ∀ i, ∑ j ∈ t, x i * G i j * y j
      = 2 * ((if i ∈ t then W i * x i * y i else 0) + ∑ j ∈ t, (W i * x i) * (W j * y j)) := by
    intro i
    have e : ∀ j, x i * G i j * y j
        = 2 * ((if i = j then W i * x i * y i else 0) + (W i * x i) * (W j * y j)) := by
      intro j; rw [hG]
      split_ifs with h
      · subst h; ring
      · ring
    simp_rw [e]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq]
  unfold blockForm
  simp_rw [key]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul_sum]


lemma totals_iff_list {n : ℕ} (w : Fin n → ℕ) (l : List (Fin n)) (hl : l.Nodup) (a : ℕ) :
    a ∈ sumTable w l ↔ ∃ s : Finset (Fin n), s ⊆ l.toFinset ∧ mass w s = a := by
  induction l generalizing a with
  | nil =>
    simp only [sumTable, Finset.mem_singleton, List.toFinset_nil, Finset.subset_empty]
    constructor
    · intro h; exact ⟨∅, rfl, by simp [mass, h]⟩
    · rintro ⟨s, rfl, h⟩; simp [mass] at h; omega
  | cons i is ih =>
    have hi : i ∉ is := (List.nodup_cons.mp hl).1
    have his : is.Nodup := (List.nodup_cons.mp hl).2
    simp only [sumTable, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨b, hb, rfl⟩)
      · obtain ⟨s, hs, hm⟩ := (ih his a).mp h
        refine ⟨s, fun x hx => ?_, hm⟩
        have := hs hx; simp at this ⊢; exact Or.inr this
      · obtain ⟨s, hs, hm⟩ := (ih his b).mp hb
        have his' : i ∉ s := fun h => hi (by simpa using hs h)
        refine ⟨insert i s, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · simp
          · have := hs hx; simp at this ⊢; exact Or.inr this
        · simp [mass, Finset.sum_insert his'] at hm ⊢; omega
    · rintro ⟨s, hs, hm⟩
      by_cases h : i ∈ s
      · right
        refine ⟨mass w (s.erase i), (ih his _).mpr ⟨s.erase i, ?_, rfl⟩, ?_⟩
        · intro x hx
          have hx1 := Finset.ne_of_mem_erase hx
          have := hs (Finset.mem_of_mem_erase hx)
          simp at this; rcases this with h' | h'
          · exact absurd h' hx1
          · simpa using h'
        · rw [← hm]; unfold mass; exact Finset.add_sum_erase s w h
      · left
        refine (ih his a).mpr ⟨s, ?_, hm⟩
        intro x hx
        have := hs hx; simp at this
        rcases this with h' | h'
        · subst h'; exact absurd hx h
        · simpa using h'

lemma part4 {n : ℕ} (w : Fin n → ℕ) (a : ℕ) : a ∈ totals w ↔ ∃ s : Finset (Fin n), mass w s = a := by
  unfold totals
  rw [totals_iff_list w _ (List.nodup_finRange n)]
  simp

lemma mass_cast {n : ℕ} (w : Fin n → ℕ) (s : Finset (Fin n)) :
    (mass w s : ℝ) = ∑ i ∈ s, (w i : ℝ) := by simp [mass]

lemma split_iff {n : ℕ} (G : Gram n) (W : Fin n → ℝ) (hW : ∀ i, 0 < W i)
    (hG : ∀ i j, G i j = 2 * ((if i = j then W i else 0) + W i * W j))
    (s : Finset (Fin n)) (hs : s.Nonempty) (hs' : sᶜ.Nonempty) (r : ℝ) :
    reaches G s r ↔ r ≤ splitScore (∑ i ∈ s, W i) (∑ i ∈ sᶜ, W i) := by
  set a := ∑ i ∈ s, W i with ha_def
  set b := ∑ i ∈ sᶜ, W i with hb_def
  have ha : 0 < a := Finset.sum_pos (fun i _ => hW i) hs
  have hb : 0 < b := Finset.sum_pos (fun i _ => hW i) hs'
  have fss : ∀ (u : Finset (Fin n)) (x : Col n), blockForm G u u x x
      = 2 * (∑ i ∈ u, W i * x i * x i + (∑ i ∈ u, W i * x i)^2) := by
    intro u x
    rw [bf_formula G W hG, sq]
    congr 2
    apply Finset.sum_congr rfl; intro i hi; simp [hi]
  have fst : ∀ (x y : Col n), blockForm G s sᶜ x y
      = 2 * ((∑ i ∈ s, W i * x i) * (∑ j ∈ sᶜ, W j * y j)) := by
    intro x y
    rw [bf_formula G W hG]
    congr 1
    rw [Finset.sum_eq_zero (fun i hi => by simp [hi])]; ring
  have cs : ∀ (u : Finset (Fin n)) (x : Col n),
      (∑ i ∈ u, W i * x i)^2 ≤ (∑ i ∈ u, W i) * (∑ i ∈ u, W i * x i * x i) := by
    intro u x
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro i _; exact (hW i).le
    · intro i _; rw [mul_assoc]; exact mul_nonneg (hW i).le (mul_self_nonneg _)
    · intro i _; apply le_of_eq; ring
  have hpos : 0 < (1+a)*(1+b) := by positivity
  unfold splitScore
  rw [le_div_iff₀ hpos]
  constructor
  · rintro ⟨x, y, hA, hB, hr⟩
    simp only [fss, fst] at hA hB hr
    set P := ∑ i ∈ s, W i * x i
    set Q := ∑ i ∈ s, W i * x i * x i
    set P2 := ∑ j ∈ sᶜ, W j * y j
    set Q2 := ∑ i ∈ sᶜ, W i * y i * y i
    have c1 : P^2 ≤ a * Q := cs s x
    have c2 : P2^2 ≤ b * Q2 := cs sᶜ y
    have d1 : P^2 * (1+a) ≤ a * (Q + P^2) := by nlinarith
    have d2 : P2^2 * (1+b) ≤ b * (Q2 + P2^2) := by nlinarith
    have hA' : 0 < Q + P^2 := by linarith
    have hB' : 0 < Q2 + P2^2 := by linarith
    have hAB : 0 < (Q + P^2) * (Q2 + P2^2) := mul_pos hA' hB'
    have d3 : (P^2 * (1+a)) * (P2^2 * (1+b)) ≤ (a * (Q + P^2)) * (b * (Q2 + P2^2)) :=
      mul_le_mul d1 d2 (by positivity) (by positivity)
    have hr' : r * ((Q + P^2) * (Q2 + P2^2)) ≤ P^2 * P2^2 := by nlinarith
    have : (r * ((1+a)*(1+b))) * ((Q + P^2) * (Q2 + P2^2)) ≤ (a*b) * ((Q + P^2) * (Q2 + P2^2)) := by
      have := mul_le_mul_of_nonneg_right hr' hpos.le
      nlinarith
    exact le_of_mul_le_mul_right this hAB
  · intro hr
    refine ⟨fun _ => 1, fun _ => 1, ?_, ?_, ?_⟩
    · rw [fss]; simp only [mul_one]; rw [← ha_def]; positivity
    · rw [fss]; simp only [mul_one]; rw [← hb_def]; positivity
    · rw [fss, fss, fst]; simp only [mul_one]; rw [← ha_def, ← hb_def]
      have := mul_le_mul_of_nonneg_left hr (by positivity : (0:ℝ) ≤ 16 * a * b)
      nlinarith

end OMA.P_mo_273536

open OMA.P_mo_273536
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_273536.main := by
  refine ⟨fun G r => part1 G r, fun G hpd s t ht => part2 G hpd s t ht, ?_, fun w a => part4 w a⟩
  intro n L w hw0 hw4
  have hG := gram_real (L := L) w hw4
  have hW : ∀ i, 0 < (w i : ℝ) := fun i => by exact_mod_cast hw0 i
  have hsplit : ∀ s : Finset (Fin n), s.Nonempty → sᶜ.Nonempty → ∀ r : ℝ,
      reaches (inputGram (design w L)) s r ↔ r ≤ splitScore (mass w s) (mass w sᶜ) := by
    intro s hs hs' r
    rw [mass_cast, mass_cast]
    exact split_iff _ _ hW hG s hs hs' r
  have hempty : ∀ (s : Finset (Fin n)) r, reaches (inputGram (design w L)) s r → s.Nonempty ∧ sᶜ.Nonempty := by
    intro s r ⟨x, y, hA, hB, _⟩
    constructor
    · by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h; simp [blockForm] at hA
    · by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h] at hB; simp [blockForm] at hB
  have htot : ∀ s : Finset (Fin n), mass w s + mass w sᶜ = mass w univ := by
    intro s; unfold mass; exact Finset.sum_add_sum_compl s w
  have hthr : ∀ s : Finset (Fin n), reaches (inputGram (design w L)) s (partitionThreshold w) ↔
      s.Nonempty ∧ sᶜ.Nonempty ∧ mass w s = mass w sᶜ := by
    intro s
    constructor
    · intro h
      obtain ⟨hs, hs'⟩ := hempty s _ h
      refine ⟨hs, hs', ?_⟩
      have h2 := (hsplit s hs hs' _).mp h
      unfold partitionThreshold splitScore at h2
      have e := htot s
      have e' : (mass w univ : ℝ) = (mass w s : ℝ) + (mass w sᶜ : ℝ) := by exact_mod_cast e.symm
      rw [e'] at h2
      set a : ℝ := (mass w s : ℝ)
      set b : ℝ := (mass w sᶜ : ℝ)
      have ha : 0 ≤ a := by positivity
      have hb : 0 ≤ b := by positivity
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at h2
      have h3 : (a - b)^2 * (1 + a + b) ≤ 0 := by nlinarith
      have h4 : (a - b)^2 ≤ 0 := by
        by_contra hc; push_neg at hc
        have : 0 < (a-b)^2 * (1+a+b) := mul_pos hc (by linarith)
        linarith
      have h5 : a = b := by nlinarith [sq_nonneg (a-b)]
      have h6 : (mass w s : ℝ) = (mass w sᶜ : ℝ) := h5
      exact_mod_cast h6
    · rintro ⟨hs, hs', hm⟩
      rw [hsplit s hs hs']
      unfold partitionThreshold splitScore
      have e := htot s
      have e' : (mass w univ : ℝ) = (mass w s : ℝ) + (mass w s : ℝ) := by
        rw [← hm] at e; exact_mod_cast e.symm
      rw [e', ← hm]
      have ha : 0 ≤ (mass w s : ℝ) := by positivity
      apply le_of_eq
      field_simp
      ring
  refine ⟨?_, ?_, ?_, hsplit, hthr, ?_⟩
  · intro i
    simp [design, integerEntry, Fintype.sum_prod_type]
  · intro x hx
    rw [bf_formula _ (fun i => (w i : ℝ)) hG]
    simp only [Finset.mem_univ, if_true]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h; push_neg at h; exact hx (funext h)
    have h1 : 0 < ∑ i, (w i : ℝ) * x i * x i := by
      apply Finset.sum_pos' (fun j _ => by have := (hW j).le; nlinarith [mul_self_nonneg (x j)])
      exact ⟨i, Finset.mem_univ i, by have := hW i; have := mul_self_pos.mpr hi; nlinarith⟩
    nlinarith [sq_nonneg (∑ i, (w i : ℝ) * x i)]
  · simp [Fintype.card_prod, Fintype.card_option]; ring
  · intro hM
    rw [← (by simp : (∃ s, reaches (inputGram (design w L)) s (partitionThreshold w)) =
      ∃ s, reaches (inputGram (design w L)) s (partitionThreshold w))]
    simp only [hthr, part4]
    constructor
    · rintro ⟨s, _, _, hm⟩
      have := htot s
      refine ⟨by omega, s, by omega⟩
    · rintro ⟨hev, s, hs⟩
      have := htot s
      have hc : mass w sᶜ = mass w univ / 2 := by omega
      refine ⟨s, ?_, ?_, by omega⟩
      · rw [Finset.nonempty_iff_ne_empty]; intro h; rw [h] at hs
        have : mass w ∅ = 0 := by simp [mass]
        omega
      · rw [Finset.nonempty_iff_ne_empty]; intro h; rw [h] at hc
        have : mass w ∅ = 0 := by simp [mass]
        omega
