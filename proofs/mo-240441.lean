import OMAStatements.S_mo_240441

open Filter
open scoped BigOperators Topology

namespace OMA.P240441
open OMA.S_mo_240441 Finset

section Basic
variable {n : ℕ}

lemma edge_comm (v w : Fin n) : edge v w = edge w v := by
  unfold edge; rw [min_comm, max_comm]

lemma mem_available {e : Fin n × Fin n} : e ∈ available n ↔ e.1 < e.2 := by
  simp [available]

lemma edge_mem_available {v w : Fin n} (h : v ≠ w) : edge v w ∈ available n := by
  rw [mem_available]; unfold edge
  rcases lt_or_gt_of_ne h with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]; exact h
  · rw [min_eq_right h.le, max_eq_left h.le]; exact h

lemma ne_of_edge_mem {G : Edges n} (hG : G ⊆ available n) {v w : Fin n}
    (h : edge v w ∈ G) : v ≠ w := by
  rintro rfl
  have := mem_available.1 (hG h)
  simp [edge] at this

lemma edge_cases (v w : Fin n) :
    ((edge v w).1 = v ∧ (edge v w).2 = w) ∨ ((edge v w).1 = w ∧ (edge v w).2 = v) := by
  unfold edge
  rcases le_total v w with h | h
  · left; exact ⟨min_eq_left h, max_eq_right h⟩
  · right; exact ⟨min_eq_right h, max_eq_left h⟩

lemma edge_of_mem_available {e : Fin n × Fin n} (he : e ∈ available n) : edge e.1 e.2 = e := by
  have := mem_available.1 he
  unfold edge; rw [min_eq_left this.le, max_eq_right this.le]

lemma edge_eq_edge_iff {a b c d : Fin n} :
    edge a b = edge c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    rcases edge_cases a b with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    rcases edge_cases c d with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
    rw [e1, e3] at h1 <;> rw [e2, e4] at h2 <;>
    first | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩ | exact Or.inr ⟨h2, h1⟩ | exact Or.inl ⟨h2, h1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact edge_comm _ _

/-! Reachability -/

lemma reach_refl (G : Edges n) (v : Fin n) : Reachable G v v := Relation.ReflTransGen.refl

lemma reach_symm {G : Edges n} {v w : Fin n} (h : Reachable G v w) : Reachable G w v := by
  unfold Reachable at *
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (by rw [edge_comm]; exact hbc) ih

lemma reach_trans {G : Edges n} {u v w : Fin n} (h1 : Reachable G u v) (h2 : Reachable G v w) :
    Reachable G u w :=
  Relation.ReflTransGen.trans h1 h2

lemma reach_of_edge {G : Edges n} {v w : Fin n} (h : edge v w ∈ G) : Reachable G v w :=
  Relation.ReflTransGen.single h

lemma reach_mono {G H : Edges n} (hGH : G ⊆ H) {v w : Fin n} (h : Reachable G v w) :
    Reachable H v w := by
  unfold Reachable at *
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (hGH hbc)

noncomputable def comp (G : Edges n) (v : Fin n) : Finset (Fin n) := by
  classical exact univ.filter (Reachable G v)

lemma mem_comp {G : Edges n} {v w : Fin n} : w ∈ comp G v ↔ Reachable G v w := by
  unfold comp; simp

lemma componentSize_eq (G : Edges n) (v : Fin n) : componentSize G v = (comp G v).card := rfl

lemma self_mem_comp (G : Edges n) (v : Fin n) : v ∈ comp G v := mem_comp.2 (reach_refl G v)

lemma comp_eq_of_reach {G : Edges n} {v w : Fin n} (h : Reachable G v w) : comp G v = comp G w := by
  ext x; rw [mem_comp, mem_comp]
  exact ⟨fun hx => reach_trans (reach_symm h) hx, fun hx => reach_trans h hx⟩

lemma comp_eq_of_mem {G : Edges n} {v w : Fin n} (h : w ∈ comp G v) : comp G w = comp G v :=
  (comp_eq_of_reach (mem_comp.1 h)).symm

lemma comp_pos (G : Edges n) (v : Fin n) : 0 < (comp G v).card :=
  card_pos.2 ⟨v, self_mem_comp G v⟩

lemma comp_disjoint_or_eq (G : Edges n) (v w : Fin n) :
    comp G v = comp G w ∨ Disjoint (comp G v) (comp G w) := by
  by_cases h : ∃ x, x ∈ comp G v ∧ x ∈ comp G w
  · obtain ⟨x, hv, hw⟩ := h
    left; rw [← comp_eq_of_mem hv, ← comp_eq_of_mem hw]
  · right; rw [disjoint_left]; intro x hv hw; exact h ⟨x, hv, hw⟩

/-! Pair sets -/

def pairsIn (S : Finset (Fin n)) : Edges n := (available n).filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)

def touch (S : Finset (Fin n)) : Edges n := (available n).filter (fun e => e.1 ∈ S ∨ e.2 ∈ S)

lemma pairsIn_subset (S : Finset (Fin n)) : pairsIn S ⊆ available n := filter_subset _ _
lemma touch_subset (S : Finset (Fin n)) : touch S ⊆ available n := filter_subset _ _

lemma pairsIn_subset_touch (S : Finset (Fin n)) : pairsIn S ⊆ touch S := by
  intro e he; simp only [pairsIn, touch, mem_filter] at he ⊢; exact ⟨he.1, Or.inl he.2.1⟩

lemma pairsIn_mono {S T : Finset (Fin n)} (h : S ⊆ T) : pairsIn S ⊆ pairsIn T := by
  intro e he; simp only [pairsIn, mem_filter] at he ⊢; exact ⟨he.1, h he.2.1, h he.2.2⟩

lemma edge_mem_pairsIn {S : Finset (Fin n)} {v w : Fin n} (hvw : v ≠ w) (hv : v ∈ S) (hw : w ∈ S) :
    edge v w ∈ pairsIn S := by
  simp only [pairsIn, mem_filter]
  refine ⟨edge_mem_available hvw, ?_⟩
  rcases edge_cases v w with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> tauto

lemma mem_of_edge_mem_pairsIn {S : Finset (Fin n)} {v w : Fin n} (h : edge v w ∈ pairsIn S) :
    v ∈ S ∧ w ∈ S := by
  simp only [pairsIn, mem_filter] at h
  rcases edge_cases v w with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at h <;> tauto

lemma edge_mem_touch_of_left {S : Finset (Fin n)} {v w : Fin n} (hvw : v ≠ w) (hv : v ∈ S) :
    edge v w ∈ touch S := by
  simp only [touch, mem_filter]
  refine ⟨edge_mem_available hvw, ?_⟩
  rcases edge_cases v w with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> tauto

lemma card_pairsIn (S : Finset (Fin n)) : (pairsIn S).card = S.card.choose 2 := by
  rw [← card_powersetCard]
  refine card_bij (fun e _ => ({e.1, e.2} : Finset (Fin n))) ?_ ?_ ?_
  · intro e he
    simp only [pairsIn, mem_filter, mem_available] at he
    rw [mem_powersetCard]
    refine ⟨?_, card_pair (ne_of_lt he.1)⟩
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact he.2.1
    · exact he.2.2
  · intro e1 he1 e2 he2 h
    simp only [pairsIn, mem_filter, mem_available] at he1 he2
    have h1 : e1.1 ∈ ({e2.1, e2.2} : Finset (Fin n)) := h ▸ mem_insert_self _ _
    have h2 : e1.2 ∈ ({e2.1, e2.2} : Finset (Fin n)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at h1 h2
    have := he1.1; have := he2.1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1 ▸ h2 ▸ he1.1) (lt_irrefl _)
    · exact Prod.ext h1 h2
    · exact absurd (lt_trans he1.1 (h1 ▸ h2 ▸ he2.1)) (lt_irrefl _)
    · exact absurd (h1 ▸ h2 ▸ he1.1) (lt_irrefl _)
  · intro t ht
    rw [mem_powersetCard] at ht
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp ht.2
    have ha : a ∈ S := ht.1 (mem_insert_self _ _)
    have hb : b ∈ S := ht.1 (mem_insert_of_mem (mem_singleton_self _))
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨(a, b), by simp [pairsIn, mem_available, h, ha, hb], rfl⟩
    · exact ⟨(b, a), by simp [pairsIn, mem_available, h, ha, hb], pair_comm _ _⟩

lemma pairsIn_univ : pairsIn (univ : Finset (Fin n)) = available n := by
  ext e; simp [pairsIn]

lemma card_available (n : ℕ) : (available n).card = n.choose 2 := by
  rw [← pairsIn_univ, card_pairsIn, card_univ, Fintype.card_fin]

lemma touch_eq_sdiff (S : Finset (Fin n)) : touch S = available n \ pairsIn Sᶜ := by
  ext e
  rw [Finset.mem_sdiff]
  simp only [touch, pairsIn, mem_filter, mem_compl]
  tauto

lemma card_touch (S : Finset (Fin n)) :
    (touch S).card = n.choose 2 - (n - S.card).choose 2 := by
  rw [touch_eq_sdiff, card_sdiff_of_subset (pairsIn_subset _), card_available, card_pairsIn,
    card_compl, Fintype.card_fin]

/-- Pairs with both ends in `S ∪ S'` touching: card for disjoint union -/
lemma touch_union (S T : Finset (Fin n)) : touch (S ∪ T) = touch S ∪ touch T := by
  ext e; simp only [touch, mem_filter, mem_union]; tauto

end Basic

/-! ## Sample space and counting -/

section Count
variable {n : ℕ}

def Ω (n m : ℕ) : Finset (Edges n) := (available n).powersetCard m

lemma card_Ω (n m : ℕ) : (Ω n m).card = (n.choose 2).choose m := by
  rw [Ω, card_powersetCard, card_available]

lemma subset_of_mem_Ω {m : ℕ} {G : Edges n} (hG : G ∈ Ω n m) : G ⊆ available n :=
  (mem_powersetCard.1 hG).1

lemma card_of_mem_Ω {m : ℕ} {G : Edges n} (hG : G ∈ Ω n m) : G.card = m :=
  (mem_powersetCard.1 hG).2

lemma card_filter_inter_eq (m : ℕ) {X E : Edges n} (hX : X ⊆ available n) (hE : E ⊆ X)
    (hm : E.card ≤ m) :
    ((Ω n m).filter (fun G => G ∩ X = E)).card
      = ((available n).card - X.card).choose (m - E.card) := by
  rw [← card_sdiff_of_subset hX, ← card_powersetCard]
  refine card_bij' (fun G _ => G \ X) (fun H _ => H ∪ E) ?_ ?_ ?_ ?_
  · intro G hG
    rw [mem_filter, Ω, mem_powersetCard] at hG
    obtain ⟨⟨hGa, hGc⟩, hGX⟩ := hG
    rw [mem_powersetCard]
    refine ⟨sdiff_subset_sdiff hGa le_rfl, ?_⟩
    have := card_sdiff_add_card_inter G X
    rw [hGX, hGc] at this; omega
  · intro H hH
    rw [mem_powersetCard] at hH
    obtain ⟨hHa, hHc⟩ := hH
    have hHX : Disjoint H X := by
      rw [disjoint_left]; intro e he heX; exact (Finset.mem_sdiff.1 (hHa he)).2 heX
    have hHE : Disjoint H E := disjoint_of_subset_right hE hHX
    rw [mem_filter, Ω, mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact union_subset (fun e he => (Finset.mem_sdiff.1 (hHa he)).1) (hE.trans hX)
    · rw [card_union_of_disjoint hHE, hHc]; omega
    · rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hHX, empty_union,
        inter_eq_left.2 hE]
  · intro G hG
    rw [mem_filter] at hG
    ext e
    simp only [mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨h, _⟩ | h)
      · exact h
      · rw [← hG.2] at h; exact (mem_inter.1 h).1
    · intro h
      by_cases hx : e ∈ X
      · right; rw [← hG.2]; exact mem_inter.2 ⟨h, hx⟩
      · left; exact ⟨h, hx⟩
  · intro H hH
    rw [mem_powersetCard] at hH
    ext e
    simp only [mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact h
      · exact absurd (hE h) hx
    · intro h; exact ⟨Or.inl h, (Finset.mem_sdiff.1 (hH.1 h)).2⟩

lemma filter_inter_eq_empty_of_gt (m : ℕ) {X E : Edges n} (hm : m < E.card) :
    ((Ω n m).filter (fun G => G ∩ X = E)).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro G hG h
  have h1 : E.card ≤ G.card := h ▸ card_le_card inter_subset_left
  rw [card_of_mem_Ω hG] at h1; omega

end Count

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset

/-! ## Probability infrastructure -/

section Prob
variable {n : ℕ}

lemma probability_eq (n m : ℕ) (P : Edges n → Prop) [DecidablePred P] :
    probability n m P = (((Ω n m).filter P).card : ℝ) / ((Ω n m).card : ℝ) := by
  unfold probability Ω; dsimp only; congr

lemma card_Ω_pos {m : ℕ} (hm : m ≤ n.choose 2) : (0 : ℝ) < (Ω n m).card := by
  rw [card_Ω]; exact_mod_cast Nat.choose_pos hm

lemma probability_nonneg (n m : ℕ) (P : Edges n → Prop) : 0 ≤ probability n m P := by
  classical
  rw [probability_eq]; positivity

lemma probability_le_one (n m : ℕ) (P : Edges n → Prop) : probability n m P ≤ 1 := by
  classical
  rw [probability_eq]
  rcases Nat.eq_zero_or_pos (Ω n m).card with h | h
  · rw [h]; simp
  · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast card_filter_le _ _

lemma probability_mono {m : ℕ} {P Q : Edges n → Prop} (h : ∀ G ∈ Ω n m, P G → Q G) :
    probability n m P ≤ probability n m Q := by
  classical
  rw [probability_eq, probability_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (fun G hG => by
    rw [mem_filter] at hG ⊢; exact ⟨hG.1, h G hG.1 hG.2⟩)

lemma probability_or_le (m : ℕ) (P Q : Edges n → Prop) :
    probability n m (fun G => P G ∨ Q G) ≤ probability n m P + probability n m Q := by
  classical
  rw [probability_eq, probability_eq, probability_eq, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [filter_or]; exact_mod_cast card_union_le _ _

lemma probability_exists_le {α : Type*} (m : ℕ) (s : Finset α) (P : α → Edges n → Prop) :
    probability n m (fun G => ∃ i ∈ s, P i G) ≤ ∑ i ∈ s, probability n m (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [probability_eq]
  | insert a s ha ih =>
    rw [sum_insert ha]
    calc probability n m (fun G => ∃ i ∈ insert a s, P i G)
        ≤ probability n m (fun G => P a G ∨ ∃ i ∈ s, P i G) :=
          probability_mono (fun G _ h => by
            obtain ⟨i, hi, h⟩ := h
            rcases mem_insert.1 hi with rfl | hi
            · exact Or.inl h
            · exact Or.inr ⟨i, hi, h⟩)
      _ ≤ _ := (probability_or_le m _ _).trans (by linarith)

/-- expectation -/
noncomputable def ex (n m : ℕ) (f : Edges n → ℝ) : ℝ :=
  (∑ G ∈ Ω n m, f G) / ((Ω n m).card : ℝ)

lemma ex_add (m : ℕ) (f g : Edges n → ℝ) : ex n m (fun G => f G + g G) = ex n m f + ex n m g := by
  unfold ex; rw [sum_add_distrib, add_div]

lemma ex_const_mul (m : ℕ) (c : ℝ) (f : Edges n → ℝ) : ex n m (fun G => c * f G) = c * ex n m f := by
  unfold ex; rw [← mul_sum, mul_div_assoc]

lemma ex_const {m : ℕ} (hm : m ≤ n.choose 2) (c : ℝ) : ex n m (fun _ => c) = c := by
  unfold ex; rw [sum_const, nsmul_eq_mul]; field_simp [(card_Ω_pos hm).ne']

lemma ex_mono {m : ℕ} {f g : Edges n → ℝ} (h : ∀ G ∈ Ω n m, f G ≤ g G) : ex n m f ≤ ex n m g := by
  unfold ex; apply div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

lemma ex_nonneg {m : ℕ} {f : Edges n → ℝ} (h : ∀ G ∈ Ω n m, 0 ≤ f G) : 0 ≤ ex n m f := by
  unfold ex; exact div_nonneg (sum_nonneg h) (by positivity)

lemma ex_indicator (m : ℕ) (P : Edges n → Prop) [DecidablePred P] :
    ex n m (fun G => if P G then 1 else 0) = probability n m P := by
  unfold ex; rw [probability_eq, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]

lemma ex_card_filter {α : Type*} (m : ℕ) (s : Finset α) (Q : Edges n → α → Prop)
    [∀ G, DecidablePred (Q G)] :
    ex n m (fun G => ((s.filter (Q G)).card : ℝ)) = ∑ i ∈ s, probability n m (fun G => Q G i) := by
  classical
  have : ∀ G, ((s.filter (Q G)).card : ℝ) = ∑ i ∈ s, if Q G i then 1 else 0 := by
    intro G; rw [card_filter]; push_cast; rfl
  simp_rw [this]
  unfold ex
  rw [sum_comm, sum_div]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← ex_indicator m (fun G => Q G i)]; rfl

/-- Markov -/
lemma markov {m : ℕ} {f : Edges n → ℝ} (hf : ∀ G ∈ Ω n m, 0 ≤ f G) {t : ℝ} (ht : 0 < t) :
    probability n m (fun G => t ≤ f G) ≤ ex n m f / t := by
  classical
  rw [le_div_iff₀ ht, ← ex_indicator]
  rw [mul_comm, ← ex_const_mul]
  apply ex_mono
  intro G hG
  split_ifs with h
  · linarith
  · rw [mul_zero]; exact hf G hG

lemma markov_lt {m : ℕ} {f : Edges n → ℝ} (hf : ∀ G ∈ Ω n m, 0 ≤ f G) {t : ℝ} (ht : 0 < t) :
    probability n m (fun G => t < f G) ≤ ex n m f / t :=
  (probability_mono (fun _ _ h => le_of_lt h)).trans (markov hf ht)

/-- Chebyshev, with an arbitrary centre -/
lemma chebyshev {m : ℕ} (f : Edges n → ℝ) (μ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    probability n m (fun G => ε ≤ |f G - μ|) ≤ ex n m (fun G => (f G - μ) ^ 2) / ε ^ 2 := by
  calc probability n m (fun G => ε ≤ |f G - μ|)
      ≤ probability n m (fun G => ε ^ 2 ≤ (f G - μ) ^ 2) := probability_mono (fun G _ h => by
        rw [← sq_abs (f G - μ)]; exact pow_le_pow_left₀ hε.le h 2)
    _ ≤ _ := markov (fun G _ => sq_nonneg _) (by positivity)

lemma ex_sq_sub {m : ℕ} (hm : m ≤ n.choose 2) (f : Edges n → ℝ) (μ : ℝ) :
    ex n m (fun G => (f G - μ) ^ 2) = ex n m (fun G => f G ^ 2) - 2 * μ * ex n m f + μ ^ 2 := by
  have : (fun G => (f G - μ) ^ 2) = fun G => (f G ^ 2 + (-2 * μ) * f G) + μ ^ 2 := by
    ext G; ring
  rw [this, ex_add, ex_add, ex_const_mul, ex_const hm]; ring

end Prob

/-! ## The edge-pattern probability -/

section Ratio

lemma choose_ratio1 (N m : ℕ) : ∀ j, j ≤ m → m ≤ N →
    ((N - j).choose (m - j) : ℝ) / (N.choose m : ℝ) = ∏ i ∈ range j, (((m:ℝ) - i) / ((N:ℝ) - i))
  | 0, _, hmN => by
      simp only [Nat.sub_zero, prod_range_zero]
      exact div_self (by exact_mod_cast (Nat.choose_pos hmN).ne')
  | j + 1, hj, hmN => by
      rw [prod_range_succ, ← choose_ratio1 N m j (by omega) hmN]
      have key : ((N - j - 1 + 1) : ℕ) * (N - j - 1).choose (m - j - 1)
          = (N - j - 1 + 1).choose (m - j - 1 + 1) * (m - j - 1 + 1) := Nat.add_one_mul_choose_eq _ _
      have e1 : N - j - 1 + 1 = N - j := by omega
      have e2 : m - j - 1 + 1 = m - j := by omega
      rw [e1, e2] at key
      have e3 : N - (j+1) = N - j - 1 := by omega
      have e4 : m - (j+1) = m - j - 1 := by omega
      rw [e3, e4]
      have hjN : j < N := by omega
      have hpos : (0:ℝ) < (N:ℝ) - j := by
        have : (j:ℝ) < N := by exact_mod_cast hjN
        linarith
      have keyR : ((N - j : ℕ) : ℝ) * ((N - j - 1).choose (m - j - 1) : ℝ)
          = ((N - j).choose (m - j) : ℝ) * ((m - j : ℕ) : ℝ) := by exact_mod_cast key
      rw [Nat.cast_sub hjN.le, Nat.cast_sub (by omega : j ≤ m)] at keyR
      have hC : (0:ℝ) < (N.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmN
      field_simp
      nlinarith [keyR]

lemma choose_ratio2 (M l : ℕ) : ∀ b, b + l ≤ M →
    ((M - b).choose l : ℝ) / (M.choose l : ℝ) = ∏ i ∈ range b, (((M:ℝ) - l - i) / ((M:ℝ) - i))
  | 0, hb => by
      simp only [Nat.sub_zero, prod_range_zero]
      exact div_self (by exact_mod_cast (Nat.choose_pos (by omega : l ≤ M)).ne')
  | b + 1, hb => by
      rw [prod_range_succ, ← choose_ratio2 M l b (by omega)]
      have key : (M - b - 1).choose l * (M - b - 1 + 1) = (M - b - 1 + 1).choose l * (M - b - 1 + 1 - l) :=
        Nat.choose_mul_succ_eq _ _
      have e1 : M - b - 1 + 1 = M - b := by omega
      rw [e1] at key
      have e3 : M - (b+1) = M - b - 1 := by omega
      rw [e3]
      have hpos : (0:ℝ) < (M:ℝ) - b := by
        have : (b:ℝ) < M := by exact_mod_cast (by omega : b < M)
        linarith
      have keyR : ((M - b - 1).choose l : ℝ) * ((M - b : ℕ) : ℝ)
          = ((M - b).choose l : ℝ) * ((M - b - l : ℕ) : ℝ) := by exact_mod_cast key
      rw [Nat.cast_sub (by omega : b ≤ M), Nat.cast_sub (by omega : l ≤ M - b),
        Nat.cast_sub (by omega : b ≤ M)] at keyR
      have hC : (0:ℝ) < (M.choose l : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : l ≤ M)
      field_simp
      nlinarith [keyR]

/-- first product factor -/
noncomputable def q1 (N m j : ℕ) : ℝ := ∏ i ∈ range j, (((m:ℝ) - i) / ((N:ℝ) - i))
/-- second product factor -/
noncomputable def q2 (N m a j : ℕ) : ℝ := ∏ i ∈ range (a - j), (1 - ((m:ℝ) - j) / ((N:ℝ) - j - i))

lemma choose_ratio_eq (N m a j : ℕ) (hjm : j ≤ m) (hja : j ≤ a) (hmN : m ≤ N) (ham : a + m ≤ N + j) :
    ((N - a).choose (m - j) : ℝ) / (N.choose m : ℝ) = q1 N m j * q2 N m a j := by
  have h1 := choose_ratio1 N m j hjm hmN
  have h2 := choose_ratio2 (N - j) (m - j) (a - j) (by omega)
  have e : N - j - (a - j) = N - a := by omega
  rw [e] at h2
  have hC : (0:ℝ) < ((N - j).choose (m - j) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have : ((N - a).choose (m - j) : ℝ) / (N.choose m : ℝ)
      = ((N - j).choose (m - j) : ℝ) / (N.choose m : ℝ) *
        (((N - a).choose (m - j) : ℝ) / ((N - j).choose (m - j) : ℝ)) := by
    field_simp
  rw [this, h1, h2]
  unfold q1 q2
  congr 1
  refine prod_congr rfl (fun i hi => ?_)
  rw [Nat.cast_sub (by omega : j ≤ N), Nat.cast_sub (by omega : j ≤ m)]
  have : (0:ℝ) < (N:ℝ) - j - i := by
    have := mem_range.1 hi
    have : ((j + i : ℕ) : ℝ) < N := by exact_mod_cast (by omega : j + i < N)
    push_cast at this; linarith
  field_simp
  ring

end Ratio

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset

/-! ## Trees -/

section Trees
variable {n : ℕ}

def IsTreeOn (S : Finset (Fin n)) (T : Edges n) : Prop :=
  T ⊆ pairsIn S ∧ T.card + 1 = S.card ∧ ∀ x ∈ S, ∀ y ∈ S, Reachable T x y

noncomputable def treesOn (S : Finset (Fin n)) : Finset (Edges n) := by
  classical exact (pairsIn S).powerset.filter (IsTreeOn S)

lemma mem_treesOn {S : Finset (Fin n)} {T : Edges n} : T ∈ treesOn S ↔ IsTreeOn S T := by
  unfold treesOn
  simp only [mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

lemma reach_image {n' : ℕ} (f : Fin n → Fin n') {T : Edges n} {x y : Fin n}
    (h : Reachable T x y) :
    Reachable (T.image (fun e => edge (f e.1) (f e.2))) (f x) (f y) := by
  unfold Reachable at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    refine Relation.ReflTransGen.tail ih (mem_image.2 ⟨edge b c, hbc, ?_⟩)
    show edge (f (edge b c).1) (f (edge b c).2) = edge (f b) (f c)
    rcases edge_cases b c with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, edge_comm]

/-- transport of trees along a map injective on `S` -/
lemma card_treesOn_le {n' : ℕ} (S : Finset (Fin n)) (f : Fin n → Fin n') (hf : Set.InjOn f S) :
    (treesOn S).card ≤ (treesOn (S.image f)).card := by
  classical
  let φ : Fin n × Fin n → Fin n' × Fin n' := fun e => edge (f e.1) (f e.2)
  have hφinj : Set.InjOn φ (pairsIn S : Set (Fin n × Fin n)) := by
    intro e he e' he' h
    simp only [coe_filter, pairsIn, Set.mem_setOf_eq, mem_available] at he he'
    simp only [φ] at h
    rcases edge_eq_edge_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (hf he.2.1 he'.2.1 h1) (hf he.2.2 he'.2.2 h2)
    · have a1 := hf he.2.1 he'.2.2 h1
      have a2 := hf he.2.2 he'.2.1 h2
      exact absurd (lt_trans he.1 (a2 ▸ a1 ▸ he'.1)) (lt_irrefl _)
  refine card_le_card_of_injOn (fun T => T.image φ) ?_ ?_
  · intro T hT
    rw [mem_coe, mem_treesOn] at hT ⊢
    obtain ⟨hTS, hTc, hTr⟩ := hT
    refine ⟨?_, ?_, ?_⟩
    · intro e' he'
      obtain ⟨e, he, rfl⟩ := mem_image.1 he'
      have he2 := hTS he
      simp only [pairsIn, mem_filter, mem_available] at he2
      exact edge_mem_pairsIn (fun h => (ne_of_lt he2.1) (hf he2.2.1 he2.2.2 h))
        (mem_image_of_mem f he2.2.1) (mem_image_of_mem f he2.2.2)
    · rw [card_image_of_injOn (hφinj.mono (by exact_mod_cast hTS)), hTc,
        card_image_of_injOn hf]
    · intro x' hx' y' hy'
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hy'
      exact reach_image f (hTr x hx y hy)
  · intro T hT T' hT' h
    rw [mem_coe, mem_treesOn] at hT hT'
    have hT1 := hT.1; have hT1' := hT'.1
    simp only at h
    ext e
    constructor
    · intro he
      have : φ e ∈ T'.image φ := h ▸ mem_image_of_mem φ he
      obtain ⟨e', he', hee⟩ := mem_image.1 this
      rw [hφinj (by exact_mod_cast hT1' he') (by exact_mod_cast hT1 he) hee] at he'
      exact he'
    · intro he
      have : φ e ∈ T.image φ := h.symm ▸ mem_image_of_mem φ he
      obtain ⟨e', he', hee⟩ := mem_image.1 this
      rw [hφinj (by exact_mod_cast hT1 he') (by exact_mod_cast hT1' he) hee] at he'
      exact he'

/-- number of trees on `Fin k` -/
noncomputable def tcount (k : ℕ) : ℕ := (treesOn (univ : Finset (Fin k))).card

lemma treesOn_empty : treesOn (∅ : Finset (Fin n)) = ∅ := by
  ext T; rw [mem_treesOn]; simp [IsTreeOn]

lemma card_treesOn (S : Finset (Fin n)) : (treesOn S).card = tcount S.card := by
  classical
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [card_eq_zero.1 h0, treesOn_empty, card_empty, card_empty, tcount]
    have : (univ : Finset (Fin 0)) = ∅ := by ext x; exact x.elim0
    rw [this, treesOn_empty, card_empty]
  set k := S.card with hk
  let e := S.orderIsoOfFin hk.symm
  let g : Fin k → Fin n := fun i => (e i : Fin n)
  have hg : Function.Injective g := fun i j h => e.injective (Subtype.ext h)
  have hgim : (univ : Finset (Fin k)).image g = S := by
    ext x; simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp [g]⟩
  let f : Fin n → Fin k := fun x => if hx : x ∈ S then e.symm ⟨x, hx⟩ else ⟨0, hpos⟩
  have hf : Set.InjOn f S := by
    intro x hx y hy h
    simp only [f, mem_coe] at hx hy
    simp only [f, dif_pos hx, dif_pos hy] at h
    exact congrArg Subtype.val (e.symm.injective h)
  have hfim : S.image f = univ := by
    ext i; simp only [mem_image, mem_univ, iff_true]
    refine ⟨(e i : Fin n), (e i).2, ?_⟩
    simp [f]
  apply le_antisymm
  · have := card_treesOn_le S f hf; rwa [hfim] at this
  · have := card_treesOn_le (univ : Finset (Fin k)) g (hg.injOn); rwa [hgim] at this

/-- spanning tree inside a connected edge set -/
lemma exists_tree_sub {S : Finset (Fin n)} {E : Edges n} (hE : E ⊆ pairsIn S) {v : Fin n}
    (hv : v ∈ S) (hconn : ∀ w ∈ S, Reachable E v w) : ∃ T ⊆ E, IsTreeOn S T := by
  classical
  have claim : ∀ k, k + 1 ≤ S.card → ∃ U : Finset (Fin n), ∃ T : Edges n, U ⊆ S ∧ v ∈ U ∧
      U.card = k + 1 ∧ T ⊆ E ∧ T ⊆ pairsIn U ∧ T.card = k ∧ ∀ w ∈ U, Reachable T v w := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨{v}, ∅, by simpa using hv, mem_singleton_self _, card_singleton _, empty_subset _,
        empty_subset _, card_empty, ?_⟩
      intro w hw; rw [mem_singleton.1 hw]; exact reach_refl _ _
    | succ k ih =>
      intro hk
      obtain ⟨U, T, hUS, hvU, hUc, hTE, hTU, hTc, hTr⟩ := ih (by omega)
      have hex : ∃ x ∈ U, ∃ y ∈ S, y ∉ U ∧ edge x y ∈ E := by
        by_contra hno
        push Not at hno
        have hall : ∀ w, Reachable E v w → w ∈ U := by
          intro w hw
          unfold Reachable at hw
          induction hw with
          | refl => exact hvU
          | tail _ hbc ih2 =>
            have hb := (mem_of_edge_mem_pairsIn (hE hbc)).2
            by_contra hnot
            exact hno _ ih2 _ hb hnot hbc
        have : S ⊆ U := fun w hw => hall w (hconn w hw)
        have := card_le_card this
        omega
      obtain ⟨x, hxU, y, hyS, hyU, hxy⟩ := hex
      have hxyne : x ≠ y := fun h => hyU (h ▸ hxU)
      have hnotT : edge x y ∉ T := by
        intro h
        exact hyU (mem_of_edge_mem_pairsIn (hTU h)).2
      refine ⟨insert y U, insert (edge x y) T, insert_subset hyS hUS, mem_insert_of_mem hvU,
        by rw [card_insert_of_notMem hyU, hUc], insert_subset hxy hTE, ?_,
        by rw [card_insert_of_notMem hnotT, hTc], ?_⟩
      · refine insert_subset (edge_mem_pairsIn hxyne (mem_insert_of_mem hxU) (mem_insert_self _ _))
          (hTU.trans (pairsIn_mono (subset_insert _ _)))
      · intro w hw
        rcases mem_insert.1 hw with rfl | hw
        · exact reach_trans (reach_mono (subset_insert _ _) (hTr x hxU))
            (reach_of_edge (mem_insert_self _ _))
        · exact reach_mono (subset_insert _ _) (hTr w hw)
  have hSpos : 1 ≤ S.card := card_pos.2 ⟨v, hv⟩
  obtain ⟨U, T, hUS, _, hUc, hTE, hTU, hTc, hTr⟩ := claim (S.card - 1) (by omega)
  have hUeq : U = S := eq_of_subset_of_card_le hUS (by omega)
  subst hUeq
  refine ⟨T, hTE, hTU, by omega, ?_⟩
  intro x hx y hy
  exact reach_trans (reach_symm (hTr x hx)) (hTr y hy)

/-! ## Components as edge patterns -/

/-- `S` is a tree component of `G` -/
def treeComp (G : Edges n) (S : Finset (Fin n)) : Prop := IsTreeOn S (G ∩ touch S)

/-- If all edges of `G` touching `S` stay inside `S`, reachability from `S` stays in `S`. -/
lemma reach_stays {G : Edges n} (hG : G ⊆ available n) {S : Finset (Fin n)}
    (hcl : G ∩ touch S ⊆ pairsIn S) {v w : Fin n} (hv : v ∈ S) (h : Reachable G v w) :
    w ∈ S ∧ Reachable (G ∩ touch S) v w := by
  unfold Reachable at h
  induction h with
  | refl => exact ⟨hv, reach_refl _ _⟩
  | tail _ hbc ih =>
    obtain ⟨hb, hr⟩ := ih
    have hne := ne_of_edge_mem hG hbc
    have ht : edge _ _ ∈ G ∩ touch S := mem_inter.2 ⟨hbc, edge_mem_touch_of_left hne hb⟩
    exact ⟨(mem_of_edge_mem_pairsIn (hcl ht)).2, reach_trans hr (reach_of_edge ht)⟩

lemma comp_eq_of_closed {G : Edges n} (hG : G ⊆ available n) {S : Finset (Fin n)}
    (hcl : G ∩ touch S ⊆ pairsIn S) {v : Fin n} (hv : v ∈ S)
    (hconn : ∀ w ∈ S, Reachable (G ∩ touch S) v w) : comp G v = S := by
  ext w; rw [mem_comp]
  exact ⟨fun h => (reach_stays hG hcl hv h).1, fun h => reach_mono inter_subset_left (hconn w h)⟩

lemma comp_closed {G : Edges n} (hG : G ⊆ available n) (v : Fin n) :
    G ∩ touch (comp G v) ⊆ pairsIn (comp G v) := by
  intro e he
  obtain ⟨heG, het⟩ := mem_inter.1 he
  have hea := hG heG
  have hee := edge_of_mem_available hea
  simp only [touch, mem_filter] at het
  have hne : e.1 ≠ e.2 := ne_of_lt (mem_available.1 hea)
  rw [← hee]
  rcases het.2 with h | h
  · refine edge_mem_pairsIn hne h ?_
    rw [mem_comp] at h ⊢; exact reach_trans h (reach_of_edge (hee.symm ▸ heG))
  · refine edge_mem_pairsIn hne ?_ h
    rw [mem_comp] at h ⊢
    exact reach_trans h (reach_of_edge (by rw [edge_comm, hee]; exact heG))

lemma comp_conn {G : Edges n} (hG : G ⊆ available n) (v : Fin n) :
    ∀ w ∈ comp G v, Reachable (G ∩ touch (comp G v)) v w := by
  intro w hw
  exact (reach_stays hG (comp_closed hG v) (self_mem_comp G v) (mem_comp.1 hw)).2

lemma comp_eq_of_treeComp {G : Edges n} (hG : G ⊆ available n) {S : Finset (Fin n)}
    (h : treeComp G S) {v : Fin n} (hv : v ∈ S) : comp G v = S :=
  comp_eq_of_closed hG (h.1.trans subset_rfl) hv (fun w hw => h.2.2 v hv w hw)

lemma treeComp_comp_iff {G : Edges n} (hG : G ⊆ available n) (v : Fin n) :
    treeComp G (comp G v) ↔ (G ∩ touch (comp G v)).card + 1 = (comp G v).card := by
  constructor
  · intro h; exact h.2.1
  · intro h
    refine ⟨comp_closed hG v, h, ?_⟩
    intro x hx y hy
    exact reach_trans (reach_symm (comp_conn hG v x hx)) (comp_conn hG v y hy)

/-- non-tree components carry at least as many edges as vertices -/
lemma card_le_of_not_treeComp {G : Edges n} (hG : G ⊆ available n) (v : Fin n)
    (h : ¬ treeComp G (comp G v)) : (comp G v).card ≤ (G ∩ touch (comp G v)).card := by
  obtain ⟨T, hTE, hT⟩ := exists_tree_sub (comp_closed hG v) (self_mem_comp G v) (comp_conn hG v)
  rw [treeComp_comp_iff hG] at h
  have h1 := card_le_card hTE
  have h2 := hT.2.1
  by_contra hlt
  push Not at hlt
  exact h (by omega)

lemma treeComp_disjoint {G : Edges n} (hG : G ⊆ available n) {S S' : Finset (Fin n)}
    (h : treeComp G S) (h' : treeComp G S') (hne : S ≠ S') : Disjoint S S' := by
  rw [disjoint_left]
  intro v hv hv'
  exact hne ((comp_eq_of_treeComp hG h hv).symm.trans (comp_eq_of_treeComp hG h' hv'))

end Trees

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset

/-! ## Pattern probabilities and first/second moments of tree-component counts -/

section Moments
variable {n : ℕ}

/-- probability that `G ∩ X` equals a fixed pattern with `j` edges, `|X| = a` -/
noncomputable def ρ (N m a j : ℕ) : ℝ :=
  if j ≤ m then ((N - a).choose (m - j) : ℝ) / (N.choose m : ℝ) else 0

lemma ρ_nonneg (N m a j : ℕ) : 0 ≤ ρ N m a j := by
  unfold ρ; split_ifs <;> positivity

lemma prob_pattern {m : ℕ} {X E : Edges n} (hX : X ⊆ available n) (hE : E ⊆ X) :
    probability n m (fun G => G ∩ X = E) = ρ (n.choose 2) m X.card E.card := by
  classical
  rw [probability_eq, card_Ω, ρ]
  split_ifs with h
  · rw [card_filter_inter_eq m hX hE h, card_available]
  · push Not at h
    rw [filter_inter_eq_empty_of_gt m h]; simp

lemma prob_pattern_mem {m : ℕ} {X : Edges n} (hX : X ⊆ available n) (𝒯 : Finset (Edges n))
    (h𝒯 : ∀ T ∈ 𝒯, T ⊆ X) :
    probability n m (fun G => G ∩ X ∈ 𝒯) = ∑ T ∈ 𝒯, ρ (n.choose 2) m X.card T.card := by
  classical
  rw [← sum_congr rfl (fun T hT => prob_pattern (m := m) hX (h𝒯 T hT))]
  simp only [probability_eq]
  rw [← sum_div]
  congr 1
  have hnat : ((Ω n m).filter (fun G => G ∩ X ∈ 𝒯)).card
      = ∑ T ∈ 𝒯, ((Ω n m).filter (fun G => G ∩ X = T)).card := by
    rw [card_eq_sum_card_fiberwise (f := fun G => G ∩ X) (t := 𝒯)
      (by intro G hG; simp only [coe_filter, Set.mem_setOf_eq, mem_coe] at hG ⊢; exact hG.2)]
    refine sum_congr rfl (fun T hT => ?_)
    congr 1
    ext G; simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hT⟩, h2⟩
  rw [hnat]; push_cast; rfl

lemma treeComp_iff_mem (G : Edges n) (S : Finset (Fin n)) :
    treeComp G S ↔ G ∩ touch S ∈ treesOn S := by
  rw [mem_treesOn]; rfl

lemma card_of_mem_treesOn {S : Finset (Fin n)} {T : Edges n} (h : T ∈ treesOn S) :
    T.card = S.card - 1 := by
  have := (mem_treesOn.1 h).2.1; omega

lemma prob_treeComp (m : ℕ) (S : Finset (Fin n)) :
    probability n m (fun G => treeComp G S)
      = (tcount S.card : ℝ) * ρ (n.choose 2) m (touch S).card (S.card - 1) := by
  classical
  have : (fun G => treeComp G S) = fun G => G ∩ touch S ∈ treesOn S := by
    ext G; exact treeComp_iff_mem G S
  rw [this, prob_pattern_mem (touch_subset S) _
    (fun T hT => (mem_treesOn.1 hT).1.trans (pairsIn_subset_touch S))]
  rw [sum_congr rfl (fun T hT => by rw [card_of_mem_treesOn hT]), sum_const, nsmul_eq_mul,
    card_treesOn]

lemma pairsIn_disjoint_touch {S S' : Finset (Fin n)} (h : Disjoint S S') :
    Disjoint (pairsIn S') (touch S) := by
  rw [disjoint_left]
  intro e he1 he2
  simp only [pairsIn, touch, mem_filter] at he1 he2
  rcases he2.2 with h2 | h2
  · exact disjoint_left.1 h h2 he1.2.1
  · exact disjoint_left.1 h h2 he1.2.2

lemma prob_treeComp_pair (m : ℕ) {S S' : Finset (Fin n)} (h : Disjoint S S') :
    probability n m (fun G => treeComp G S ∧ treeComp G S')
      = (tcount S.card : ℝ) * (tcount S'.card : ℝ) *
        ρ (n.choose 2) m (touch (S ∪ S')).card (S.card - 1 + (S'.card - 1)) := by
  classical
  let PP : Finset (Edges n) := (treesOn S ×ˢ treesOn S').image (fun p => p.1 ∪ p.2)
  have hsub : ∀ {T T'}, T ∈ treesOn S → T' ∈ treesOn S' → T ⊆ pairsIn S ∧ T' ⊆ pairsIn S' :=
    fun hT hT' => ⟨(mem_treesOn.1 hT).1, (mem_treesOn.1 hT').1⟩
  have hdis1 : Disjoint (pairsIn S') (touch S) := pairsIn_disjoint_touch h
  have hdis2 : Disjoint (pairsIn S) (touch S') := pairsIn_disjoint_touch h.symm
  have hinj : Set.InjOn (fun p : Edges n × Edges n => p.1 ∪ p.2) (treesOn S ×ˢ treesOn S' : Finset _) := by
    rintro ⟨T, T'⟩ hp ⟨U, U'⟩ hq heq
    simp only [coe_product, Set.mem_prod, mem_coe] at hp hq
    simp only at heq
    obtain ⟨hT, hT'⟩ := hsub hp.1 hp.2
    obtain ⟨hU, hU'⟩ := hsub hq.1 hq.2
    have k1 : ∀ {A B : Edges n}, A ⊆ pairsIn S → B ⊆ pairsIn S' → (A ∪ B) ∩ touch S = A := by
      intro A B hA hB
      rw [union_inter_distrib_right, inter_eq_left.2 (hA.trans (pairsIn_subset_touch S)),
        disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hB hdis1), union_empty]
    have k2 : ∀ {A B : Edges n}, A ⊆ pairsIn S → B ⊆ pairsIn S' → (A ∪ B) ∩ touch S' = B := by
      intro A B hA hB
      rw [union_inter_distrib_right, inter_eq_left.2 (hB.trans (pairsIn_subset_touch S')),
        disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hA hdis2), empty_union]
    have e1 := k1 hT hT'; have e2 := k1 hU hU'
    have e3 := k2 hT hT'; have e4 := k2 hU hU'
    rw [heq] at e1 e3
    exact Prod.ext (e1.symm.trans e2) (e3.symm.trans e4)
  have hev : (fun G => treeComp G S ∧ treeComp G S') = fun G => G ∩ touch (S ∪ S') ∈ PP := by
    ext G
    rw [treeComp_iff_mem, treeComp_iff_mem, touch_union]
    constructor
    · rintro ⟨h1, h2⟩
      refine mem_image.2 ⟨(G ∩ touch S, G ∩ touch S'), mem_product.2 ⟨h1, h2⟩, ?_⟩
      simp only; rw [inter_union_distrib_left]
    · intro hG
      obtain ⟨⟨T, T'⟩, hp, hGe⟩ := mem_image.1 hG
      simp only at hGe
      obtain ⟨hT, hT'⟩ := hsub (mem_product.1 hp).1 (mem_product.1 hp).2
      have a1 : G ∩ touch S = T := by
        have : G ∩ touch S = (G ∩ (touch S ∪ touch S')) ∩ touch S := by
          rw [inter_assoc, union_inter_cancel_left]
        rw [this, ← hGe, union_inter_distrib_right,
          inter_eq_left.2 (hT.trans (pairsIn_subset_touch S)),
          disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hT' hdis1), union_empty]
      have a2 : G ∩ touch S' = T' := by
        have : G ∩ touch S' = (G ∩ (touch S ∪ touch S')) ∩ touch S' := by
          rw [inter_assoc, union_inter_cancel_right]
        rw [this, ← hGe, union_inter_distrib_right,
          inter_eq_left.2 (hT'.trans (pairsIn_subset_touch S')),
          disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hT hdis2), empty_union]
      exact ⟨a1 ▸ (mem_product.1 hp).1, a2 ▸ (mem_product.1 hp).2⟩
  rw [hev, prob_pattern_mem (touch_subset _) PP]
  · rw [sum_image hinj]
    have hval : ∀ p ∈ treesOn S ×ˢ treesOn S',
        ρ (n.choose 2) m (touch (S ∪ S')).card (p.1 ∪ p.2).card
          = ρ (n.choose 2) m (touch (S ∪ S')).card (S.card - 1 + (S'.card - 1)) := by
      intro p hp
      rw [mem_product] at hp
      obtain ⟨hT, hT'⟩ := hsub hp.1 hp.2
      rw [card_union_of_disjoint (disjoint_of_subset_left hT (disjoint_of_subset_right
        (hT'.trans (pairsIn_subset_touch S')) hdis2)), card_of_mem_treesOn hp.1,
        card_of_mem_treesOn hp.2]
    rw [sum_congr rfl hval, sum_const, nsmul_eq_mul, card_product, card_treesOn, card_treesOn]
    push_cast
    all_goals ring
  · intro U hU
    obtain ⟨⟨T, T'⟩, hp, rfl⟩ := mem_image.1 hU
    obtain ⟨hT, hT'⟩ := hsub (mem_product.1 hp).1 (mem_product.1 hp).2
    rw [touch_union]
    exact union_subset_union (hT.trans (pairsIn_subset_touch S)) (hT'.trans (pairsIn_subset_touch S'))

/-- number of tree components of size `s` -/
noncomputable def Ycount (s : ℕ) (G : Edges n) : ℕ := by
  classical exact ((powersetCard s (univ : Finset (Fin n))).filter (treeComp G)).card

/-- number of vertices in components of size `s` -/
noncomputable def Ncount (s : ℕ) (G : Edges n) : ℕ := by
  classical exact (univ.filter (fun v : Fin n => (comp G v).card = s)).card

/-- number of vertices in non-tree components of size `s` -/
noncomputable def NTcount (s : ℕ) (G : Edges n) : ℕ := by
  classical exact (univ.filter (fun v : Fin n => (comp G v).card = s ∧ ¬ treeComp G (comp G v))).card

lemma Ncount_eq {G : Edges n} (hG : G ⊆ available n) (s : ℕ) :
    Ncount s G = s * Ycount s G + NTcount s G := by
  classical
  unfold Ncount Ycount NTcount
  rw [← card_filter_add_card_filter_not (s := univ.filter (fun v : Fin n => (comp G v).card = s))
    (fun v => treeComp G (comp G v))]
  congr 1
  · rw [filter_filter]
    have : (univ.filter (fun v : Fin n => (comp G v).card = s ∧ treeComp G (comp G v)))
        = ((powersetCard s univ).filter (treeComp G)).biUnion id := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard, subset_univ,
        id]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨comp G v, ⟨h1, h2⟩, self_mem_comp G v⟩
      · rintro ⟨S, ⟨h1, h2⟩, hv⟩
        rw [comp_eq_of_treeComp hG h2 hv]; exact ⟨h1, h2⟩
    rw [this, card_biUnion]
    · rw [sum_congr rfl (fun S hS => by
        simp only [mem_filter, mem_powersetCard] at hS; exact hS.1.2), sum_const, smul_eq_mul,
        mul_comm]
    · intro S hS S' hS' hne
      simp only [coe_filter, Set.mem_setOf_eq, mem_powersetCard] at hS hS'
      exact treeComp_disjoint hG hS.2 hS'.2 hne
  · rw [filter_filter]

lemma ex_Ycount (m s : ℕ) :
    ex n m (fun G => (Ycount s G : ℝ)) = (n.choose s : ℝ) * (tcount s : ℝ) *
      ρ (n.choose 2) m (n.choose 2 - (n - s).choose 2) (s - 1) := by
  classical
  unfold Ycount
  rw [ex_card_filter m _ (fun G S => treeComp G S)]
  rw [sum_congr rfl (fun S hS => by
    rw [prob_treeComp, card_touch, (mem_powersetCard.1 hS).2])]
  rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  all_goals ring

lemma probability_congr {m : ℕ} {P Q : Edges n → Prop} (h : ∀ G ∈ Ω n m, P G ↔ Q G) :
    probability n m P = probability n m Q :=
  le_antisymm (probability_mono (fun G hG hp => (h G hG).1 hp))
    (probability_mono (fun G hG hq => (h G hG).2 hq))

lemma card_disjoint_pairs (s s' : ℕ) :
    ((powersetCard s (univ : Finset (Fin n)) ×ˢ powersetCard s' univ).filter
      (fun p : Finset (Fin n) × Finset (Fin n) => Disjoint p.1 p.2)).card
      = n.choose s * (n - s).choose s' := by
  classical
  have key : ∀ S ∈ powersetCard s (univ : Finset (Fin n)),
      ((powersetCard s' univ).filter (fun S' => Disjoint S S')).card = (n - s).choose s' := by
    intro S hS
    have : (powersetCard s' univ).filter (fun S' => Disjoint S S') = powersetCard s' Sᶜ := by
      ext S'
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      rw [subset_compl_iff_disjoint_left, disjoint_comm]; tauto
    rw [this, card_powersetCard, card_compl, Fintype.card_fin, (mem_powersetCard.1 hS).2]
  have key' : ∀ S ∈ powersetCard s (univ : Finset (Fin n)),
      (∑ b ∈ powersetCard s' (univ : Finset (Fin n)),
        if Disjoint (S, b).1 (S, b).2 then 1 else 0) = (n - s).choose s' := by
    intro S hS
    have h := key S hS
    rw [card_filter] at h
    exact h
  rw [card_filter, sum_product, sum_congr rfl key', sum_const, card_powersetCard, card_univ,
    Fintype.card_fin, smul_eq_mul]

open Classical in
/-- expected number of ordered pairs of distinct tree components of sizes `s`, `s'` -/
lemma ex_Ycount_pair (m s s' : ℕ) (hs : 1 ≤ s) :
    ex n m (fun G => (((powersetCard s (univ : Finset (Fin n)) ×ˢ powersetCard s' univ).filter
        (fun p => p.1 ≠ p.2 ∧ treeComp G p.1 ∧ treeComp G p.2)).card : ℝ))
      = (n.choose s : ℝ) * ((n - s).choose s' : ℝ) * (tcount s : ℝ) * (tcount s' : ℝ) *
        ρ (n.choose 2) m (n.choose 2 - (n - (s + s')).choose 2) (s - 1 + (s' - 1)) := by
  classical
  rw [ex_card_filter m (powersetCard s (univ : Finset (Fin n)) ×ˢ powersetCard s' univ)
    (fun G (p : Finset (Fin n) × Finset (Fin n)) => p.1 ≠ p.2 ∧ treeComp G p.1 ∧ treeComp G p.2)]
  have hterm : ∀ p ∈ powersetCard s (univ : Finset (Fin n)) ×ˢ powersetCard s' univ,
      probability n m (fun G => p.1 ≠ p.2 ∧ treeComp G p.1 ∧ treeComp G p.2)
        = if Disjoint p.1 p.2 then (tcount s : ℝ) * (tcount s' : ℝ) *
            ρ (n.choose 2) m (n.choose 2 - (n - (s + s')).choose 2) (s - 1 + (s' - 1)) else 0 := by
    intro p hp
    rw [mem_product, mem_powersetCard, mem_powersetCard] at hp
    split_ifs with hd
    · have hne : p.1 ≠ p.2 := by
        intro heq
        obtain ⟨x, hx⟩ : p.1.Nonempty := card_pos.1 (by omega)
        exact disjoint_left.1 hd hx (heq ▸ hx)
      rw [probability_congr (Q := fun G => treeComp G p.1 ∧ treeComp G p.2)
        (fun G _ => by simp [hne])]
      rw [prob_treeComp_pair m hd, card_touch, card_union_of_disjoint hd, hp.1.2, hp.2.2]
    · rw [probability_congr (Q := fun _ => False) (fun G hG => by
        simp only [iff_false, not_and]
        intro hne h1 h2
        exact hd (treeComp_disjoint (subset_of_mem_Ω hG) h1 h2 hne))]
      simp [probability_eq]
  rw [sum_congr rfl hterm, ← sum_filter, sum_const, nsmul_eq_mul, card_disjoint_pairs]
  push_cast; ring

end Moments

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

/-! ## Real-analysis helpers -/

section Analysis

lemma log_one_sub_ge {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1/2) : -x - 2 * x^2 ≤ Real.log (1 - x) := by
  have h1 : 0 < 1 - x := by linarith
  have := Real.one_sub_inv_le_log_of_pos h1
  have h2 : -x - 2 * x^2 ≤ 1 - (1 - x)⁻¹ := by
    rw [show 1 - (1 - x)⁻¹ = -x / (1 - x) by field_simp; ring]
    rw [le_div_iff₀ h1]
    nlinarith [sq_nonneg x]
  linarith

lemma exp_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1/2) : Real.exp (-x - 2*x^2) ≤ 1 - x := by
  rw [← Real.exp_log (by linarith : (0:ℝ) < 1 - x)]
  exact Real.exp_le_exp.2 (log_one_sub_ge hx0 hx)

lemma one_sub_pow_tendsto {x : ℕ → ℝ} {k : ℕ → ℕ} {L : ℝ}
    (hx0 : ∀ᶠ n in atTop, 0 ≤ x n) (hx : Tendsto x atTop (𝓝 0))
    (hkx : Tendsto (fun n => (k n : ℝ) * x n) atTop (𝓝 L)) :
    Tendsto (fun n => (1 - x n) ^ k n) atTop (𝓝 (Real.exp (-L))) := by
  have hsmall : ∀ᶠ n in atTop, x n ≤ 1/2 := hx.eventually (ge_mem_nhds (by norm_num))
  have hlo : Tendsto (fun n => Real.exp (-((k n : ℝ) * x n) - 2 * ((k n : ℝ) * x n) * x n))
      atTop (𝓝 (Real.exp (-L))) := by
    have : Tendsto (fun n => -((k n : ℝ) * x n) - 2 * ((k n : ℝ) * x n) * x n) atTop
        (𝓝 (-L - 2 * L * 0)) := hkx.neg.sub ((hkx.const_mul 2).mul hx)
    rw [mul_zero, sub_zero] at this
    exact (Real.continuous_exp.tendsto _).comp this
  have hhi : Tendsto (fun n => Real.exp (-((k n : ℝ) * x n))) atTop (𝓝 (Real.exp (-L))) :=
    (Real.continuous_exp.tendsto _).comp hkx.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hx0, hsmall] with n h0 h1
    calc Real.exp (-((k n : ℝ) * x n) - 2 * ((k n : ℝ) * x n) * x n)
        = Real.exp (-x n - 2 * x n ^ 2) ^ k n := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - x n) ^ k n := pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_one_sub h0 h1) _
  · filter_upwards [hx0, hsmall] with n h0 h1
    calc (1 - x n) ^ k n ≤ Real.exp (-x n) ^ k n :=
          pow_le_pow_left₀ (by linarith) (by have := Real.add_one_le_exp (-x n); linarith) _
      _ = Real.exp (-((k n : ℝ) * x n)) := by rw [← Real.exp_nat_mul]; congr 1; ring

lemma tendsto_n_mul_ratio {m : ℕ → ℕ} {c : ℝ}
    (hm : Tendsto (fun n => 2 * (m n : ℝ) / n) atTop (𝓝 c))
    (i : ℝ) {b : ℕ → ℝ} {β : ℝ} (hb : Tendsto (fun n => b n / n) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => (n:ℝ) * ((m n : ℝ) - i) / ((n.choose 2 : ℝ) - b n)) atTop (𝓝 c) := by
  have h1 : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hnum : Tendsto (fun n : ℕ => 2 * (m n : ℝ) / n - 2 * i * (1 / n)) atTop
      (𝓝 (c - 2 * i * 0)) := hm.sub (h1.const_mul _)
  have hden : Tendsto (fun n : ℕ => 1 - 1 / (n:ℝ) - 2 * (b n / n) * (1 / n)) atTop
      (𝓝 (1 - 0 - 2 * β * 0)) := (tendsto_const_nhds.sub h1).sub ((hb.const_mul 2).mul h1)
  rw [mul_zero, sub_zero] at hnum
  rw [mul_zero, sub_zero, sub_zero] at hden
  have := hnum.div hden one_ne_zero
  rw [div_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hden.eventually (eventually_gt_nhds zero_lt_one)]
    with n hn hpos
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hD : (n.choose 2 : ℝ) - b n = (n:ℝ)^2 / 2 * (1 - 1 / (n:ℝ) - 2 * (b n / n) * (1 / n)) := by
    rw [Nat.cast_choose_two]; field_simp
    all_goals ring
  simp only [Pi.div_apply]
  rw [hD]
  field_simp
  all_goals ring

lemma prod_one_sub_tendsto (d s : ℕ) :
    Tendsto (fun n : ℕ => ∏ i ∈ range s, (1 - ((d:ℝ) + i) * (1 / (n:ℝ)))) atTop (𝓝 1) := by
  have h : ∀ i ∈ range s, Tendsto (fun n : ℕ => (1 - ((d:ℝ) + i) * (1 / (n:ℝ)))) atTop (𝓝 1) := by
    intro i _
    have := (tendsto_one_div_atTop_nhds_zero_nat).const_mul ((d:ℝ) + i)
    rw [mul_zero] at this
    have h2 := (tendsto_const_nhds (x := (1:ℝ))).sub this
    rw [sub_zero] at h2
    exact h2
  have := tendsto_finset_prod (range s) h
  rw [prod_const_one] at this
  exact this

/-- `n^s / s!` asymptotics of binomials -/
lemma choose_div_pow_tendsto (d s : ℕ) :
    Tendsto (fun n : ℕ => ((n - d).choose s : ℝ) / (n:ℝ)^s) atTop (𝓝 (1 / (s.factorial : ℝ))) := by
  have hprod := (prod_one_sub_tendsto d s).const_mul (1 / (s.factorial : ℝ))
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (d + s + 1)] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdesc : (((n - d).descFactorial s : ℕ) : ℝ) = ∏ i ∈ range s, ((n:ℝ) - d - i) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine prod_congr rfl (fun i hi => ?_)
    have := mem_range.1 hi
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have e1 : ∏ i ∈ range s, (1 - ((d:ℝ) + i) * (1 / (n:ℝ)))
      = (∏ i ∈ range s, ((n:ℝ) - d - i)) / (n:ℝ)^s := by
    rw [show (n:ℝ)^s = ∏ _i ∈ range s, (n:ℝ) by rw [prod_const, card_range], ← prod_div_distrib]
    refine prod_congr rfl (fun i _ => ?_)
    field_simp
    all_goals ring
  have e2 : ((n - d).choose s : ℝ) * s.factorial = ∏ i ∈ range s, ((n:ℝ) - d - i) := by
    rw [← hdesc, Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
  rw [e1, ← e2]
  field_simp

end Analysis

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

section HG

lemma q1_le {N m j : ℕ} (hmN : m ≤ N) (hjm : j ≤ m) : q1 N m j ≤ ((m:ℝ) / N) ^ j := by
  unfold q1
  rw [show ((m:ℝ) / N) ^ j = ∏ _i ∈ range j, ((m:ℝ) / N) by rw [prod_const, card_range]]
  refine prod_le_prod (fun i hi => ?_) (fun i hi => ?_)
  · have := mem_range.1 hi
    have h1 : (i:ℝ) ≤ m := by exact_mod_cast (by omega : i ≤ m)
    have h2 : (i:ℝ) < N := by exact_mod_cast (by omega : i < N)
    exact div_nonneg (by linarith) (by linarith)
  · have := mem_range.1 hi
    have h1 : (i:ℝ) ≤ m := by exact_mod_cast (by omega : i ≤ m)
    have h2 : (i:ℝ) < N := by exact_mod_cast (by omega : i < N)
    have h3 : (m:ℝ) ≤ N := by exact_mod_cast hmN
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

lemma ρ_le (N m a j : ℕ) (hja : j ≤ a) (hmN : m ≤ N) : ρ N m a j ≤ ((m:ℝ) / N) ^ j := by
  unfold ρ
  split_ifs with h
  · calc ((N - a).choose (m - j) : ℝ) / (N.choose m : ℝ)
        ≤ ((N - j).choose (m - j) : ℝ) / (N.choose m : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose _ (by omega))
            (by positivity)
      _ = q1 N m j := choose_ratio1 N m j h hmN
      _ ≤ _ := q1_le hmN h
  · positivity

lemma ρ_eq_q (N m a j : ℕ) (hjm : j ≤ m) (hja : j ≤ a) (hmN : m ≤ N) (ham : a + m ≤ N + j) :
    ρ N m a j = q1 N m j * q2 N m a j := by
  unfold ρ; rw [if_pos hjm]; exact choose_ratio_eq N m a j hjm hja hmN ham

lemma q2_bounds {N m a j : ℕ} (hjm : j ≤ m) (hja : j ≤ a) (haN : a < N) (ham : a + m ≤ N + j) :
    (1 - ((m:ℝ) - j) / ((N:ℝ) - a)) ^ (a - j) ≤ q2 N m a j ∧
      q2 N m a j ≤ (1 - ((m:ℝ) - j) / ((N:ℝ) - j)) ^ (a - j) := by
  unfold q2
  have hmj : (0:ℝ) ≤ (m:ℝ) - j := by
    have : (j:ℝ) ≤ m := by exact_mod_cast hjm
    linarith
  have hNa : (0:ℝ) < (N:ℝ) - a := by
    have : (a:ℝ) < N := by exact_mod_cast haN
    linarith
  have hle : (m:ℝ) - j ≤ (N:ℝ) - a := by
    have : ((a + m : ℕ) : ℝ) ≤ ((N + j : ℕ) : ℝ) := by exact_mod_cast ham
    push_cast at this; linarith
  constructor
  · rw [show (1 - ((m:ℝ) - j) / ((N:ℝ) - a)) ^ (a - j)
        = ∏ _i ∈ range (a - j), (1 - ((m:ℝ) - j) / ((N:ℝ) - a)) by rw [prod_const, card_range]]
    refine prod_le_prod (fun i _ => ?_) (fun i hi => ?_)
    · rw [sub_nonneg, div_le_one hNa]; exact hle
    · have := mem_range.1 hi
      have hi' : ((j + i : ℕ) : ℝ) < a := by exact_mod_cast (by omega : j + i < a)
      push_cast at hi'
      have : (N:ℝ) - a ≤ (N:ℝ) - j - i := by linarith
      have : ((m:ℝ) - j) / ((N:ℝ) - j - i) ≤ ((m:ℝ) - j) / ((N:ℝ) - a) :=
        div_le_div_of_nonneg_left hmj hNa this
      linarith
  · rw [show (1 - ((m:ℝ) - j) / ((N:ℝ) - j)) ^ (a - j)
        = ∏ _i ∈ range (a - j), (1 - ((m:ℝ) - j) / ((N:ℝ) - j)) by rw [prod_const, card_range]]
    refine prod_le_prod (fun i hi => ?_) (fun i hi => ?_)
    · have := mem_range.1 hi
      have hi' : ((j + i : ℕ) : ℝ) < a := by exact_mod_cast (by omega : j + i < a)
      push_cast at hi'
      have hpos : (0:ℝ) < (N:ℝ) - j - i := by linarith
      rw [sub_nonneg, div_le_one hpos]; linarith
    · have := mem_range.1 hi
      have hi' : ((j + i : ℕ) : ℝ) < a := by exact_mod_cast (by omega : j + i < a)
      push_cast at hi'
      have hpos : (0:ℝ) < (N:ℝ) - j - i := by linarith
      have hi0 : (0:ℝ) ≤ i := by positivity
      have : ((m:ℝ) - j) / ((N:ℝ) - j) ≤ ((m:ℝ) - j) / ((N:ℝ) - j - i) :=
        div_le_div_of_nonneg_left hmj hpos (by linarith)
      linarith

lemma eventually_size {m a : ℕ → ℕ} {c α : ℝ}
    (hm : Tendsto (fun n => 2 * (m n : ℝ) / n) atTop (𝓝 c))
    (ha : Tendsto (fun n => (a n : ℝ) / n) atTop (𝓝 α)) (j : ℕ) :
    ∀ᶠ n in atTop, a n + m n + j + 1 ≤ n.choose 2 := by
  have hm' := hm.eventually (eventually_lt_nhds (lt_add_one c))
  have ha' := ha.eventually (eventually_lt_nhds (lt_add_one α))
  have hbig : ∀ᶠ n : ℕ in atTop, (2 * |α| + |c| + 2 * j + 8 : ℝ) ≤ n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hm', ha', hbig, eventually_gt_atTop 0] with n h1 h2 h3 h4
  have hn : (0:ℝ) < n := by exact_mod_cast h4
  rw [div_lt_iff₀ hn] at h1 h2
  have : ((a n + m n + j + 1 : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]; push_cast
    have hc1 : c * n ≤ |c| * n := mul_le_mul_of_nonneg_right (le_abs_self c) hn.le
    have hα1 : α * n ≤ |α| * n := mul_le_mul_of_nonneg_right (le_abs_self α) hn.le
    have h5 : (n:ℝ) * (2 * |α| + |c| + 2 * j + 8) ≤ n * n := mul_le_mul_of_nonneg_left h3 hn.le
    have hj0 : (0:ℝ) ≤ j := by positivity
    have hjn : (j:ℝ) * 1 ≤ j * n := mul_le_mul_of_nonneg_left (by exact_mod_cast h4) hj0
    nlinarith [abs_nonneg α, abs_nonneg c]
  exact_mod_cast this

lemma hg_limit {m a : ℕ → ℕ} {c α : ℝ} (j : ℕ) (hc : 0 ≤ c) (hα : 0 < α)
    (hm : Tendsto (fun n => 2 * (m n : ℝ) / n) atTop (𝓝 c))
    (ha : Tendsto (fun n => (a n : ℝ) / n) atTop (𝓝 α))
    (hmN : ∀ n, m n ≤ n.choose 2) :
    Tendsto (fun n : ℕ => (n:ℝ)^j * ρ (n.choose 2) (m n) (a n) j) atTop
      (𝓝 (c^j * Real.exp (-(c*α)))) := by
  have hsz := eventually_size hm ha j
  have hja : ∀ᶠ n in atTop, j ≤ a n := by
    have := ha.eventually (eventually_gt_nhds (half_lt_self hα))
    have hbig : ∀ᶠ n : ℕ in atTop, (2 * j / α : ℝ) < n :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
    filter_upwards [this, hbig, eventually_gt_atTop 0] with n h1 h2 h3
    have hn : (0:ℝ) < n := by exact_mod_cast h3
    rw [lt_div_iff₀ hn] at h1
    rw [div_lt_iff₀ hα] at h2
    have : (j:ℝ) ≤ a n := by nlinarith
    exact_mod_cast this
  by_cases hcase : j = 0 ∨ 0 < c
  · -- main case: eventually j ≤ m n
    have hjm : ∀ᶠ n in atTop, j ≤ m n := by
      rcases hcase with h0 | hcpos
      · exact Eventually.of_forall (fun n => by omega)
      · have := hm.eventually (eventually_gt_nhds (half_lt_self hcpos))
        have hbig : ∀ᶠ n : ℕ in atTop, (4 * j / c : ℝ) < n :=
          tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
        filter_upwards [this, hbig, eventually_gt_atTop 0] with n h1 h2 h3
        have hn : (0:ℝ) < n := by exact_mod_cast h3
        rw [lt_div_iff₀ hn] at h1
        rw [div_lt_iff₀ hcpos] at h2
        have : (j:ℝ) ≤ m n := by nlinarith
        exact_mod_cast this
    -- the q1 part
    have hq1 : Tendsto (fun n : ℕ => (n:ℝ)^j * q1 (n.choose 2) (m n) j) atTop (𝓝 (c^j)) := by
      have : Tendsto (fun n : ℕ => ∏ i ∈ range j,
          ((n:ℝ) * ((m n : ℝ) - i) / ((n.choose 2 : ℝ) - (fun _ => (i:ℝ)) n))) atTop
          (𝓝 (∏ _i ∈ range j, c)) :=
        tendsto_finset_prod _ (fun i _ => tendsto_n_mul_ratio hm (i:ℝ)
          (b := fun _ => (i:ℝ)) (β := 0) (by
            simpa using (tendsto_const_nhds (x := (i:ℝ))).div_atTop tendsto_natCast_atTop_atTop))
      rw [prod_const, card_range] at this
      refine this.congr' (Eventually.of_forall (fun n => ?_))
      dsimp only
      unfold q1
      rw [show (n:ℝ)^j = ∏ _i ∈ range j, (n:ℝ) by rw [prod_const, card_range], ← prod_mul_distrib]
      refine prod_congr rfl (fun i _ => ?_)
      ring
    -- the q2 part
    have hab : Tendsto (fun n => ((a n : ℝ) - j) / n) atTop (𝓝 α) := by
      have : Tendsto (fun n : ℕ => (a n : ℝ) / n - j * (1 / (n:ℝ))) atTop (𝓝 (α - j * 0)) :=
        ha.sub (tendsto_one_div_atTop_nhds_zero_nat.const_mul _)
      rw [mul_zero, sub_zero] at this
      refine this.congr' (Eventually.of_forall (fun n => ?_))
      ring
    have hjb : Tendsto (fun n : ℕ => (fun _ => (j:ℝ)) n / n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (j:ℝ))).div_atTop tendsto_natCast_atTop_atTop
    have hrlo := tendsto_n_mul_ratio hm (j:ℝ) hjb
    have hrhi := tendsto_n_mul_ratio hm (j:ℝ) (b := fun n => (a n : ℝ)) ha
    have hxlo : Tendsto (fun n : ℕ => ((m n : ℝ) - j) / ((n.choose 2 : ℝ) - j)) atTop (𝓝 0) := by
      have := hrlo.mul tendsto_one_div_atTop_nhds_zero_nat
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    have hxhi : Tendsto (fun n : ℕ => ((m n : ℝ) - j) / ((n.choose 2 : ℝ) - a n)) atTop (𝓝 0) := by
      have := hrhi.mul tendsto_one_div_atTop_nhds_zero_nat
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    have hklo : Tendsto (fun n : ℕ => ((a n - j : ℕ) : ℝ) * (((m n : ℝ) - j) / ((n.choose 2 : ℝ) - j)))
        atTop (𝓝 (c * α)) := by
      have := hab.mul hrlo
      rw [mul_comm α c] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0, hja] with n hn hj
      have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [Nat.cast_sub hj]
      field_simp
    have hkhi : Tendsto (fun n : ℕ => ((a n - j : ℕ) : ℝ) * (((m n : ℝ) - j) / ((n.choose 2 : ℝ) - a n)))
        atTop (𝓝 (c * α)) := by
      have := hab.mul hrhi
      rw [mul_comm α c] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0, hja] with n hn hj
      have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [Nat.cast_sub hj]
      field_simp
    have hx0lo : ∀ᶠ n in atTop, 0 ≤ ((m n : ℝ) - j) / ((n.choose 2 : ℝ) - j) := by
      filter_upwards [hjm, hsz] with n h1 h2
      have : (j:ℝ) ≤ m n := by exact_mod_cast h1
      have : (j:ℝ) < n.choose 2 := by exact_mod_cast (by omega : j < n.choose 2)
      exact div_nonneg (by linarith) (by linarith)
    have hx0hi : ∀ᶠ n in atTop, 0 ≤ ((m n : ℝ) - j) / ((n.choose 2 : ℝ) - a n) := by
      filter_upwards [hjm, hsz] with n h1 h2
      have : (j:ℝ) ≤ m n := by exact_mod_cast h1
      have : (a n:ℝ) < n.choose 2 := by exact_mod_cast (by omega : a n < n.choose 2)
      exact div_nonneg (by linarith) (by linarith)
    have hlo := one_sub_pow_tendsto hx0hi hxhi hkhi
    have hhi := one_sub_pow_tendsto hx0lo hxlo hklo
    have hq2 : Tendsto (fun n : ℕ => q2 (n.choose 2) (m n) (a n) j) atTop
        (𝓝 (Real.exp (-(c * α)))) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [hjm, hja, hsz] with n h1 h2 h3
        exact (q2_bounds h1 h2 (by omega) (by omega)).1
      · filter_upwards [hjm, hja, hsz] with n h1 h2 h3
        exact (q2_bounds h1 h2 (by omega) (by omega)).2
    refine (hq1.mul hq2).congr' ?_
    filter_upwards [hjm, hja, hsz] with n h1 h2 h3
    rw [ρ_eq_q _ _ _ _ h1 h2 (hmN n) (by omega)]; ring
  · -- degenerate case c = 0, j ≥ 1
    push Not at hcase
    have hc0 : c = 0 := le_antisymm hcase.2 hc
    have hj : 1 ≤ j := Nat.one_le_iff_ne_zero.2 hcase.1
    subst hc0
    rw [zero_pow (by omega), zero_mul]
    have hr := tendsto_n_mul_ratio hm 0 (b := fun _ => (0:ℝ)) (β := 0) (by simp)
    simp only [sub_zero] at hr
    have hp := hr.pow j
    rw [zero_pow (by omega)] at hp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp ?_ ?_
    · filter_upwards with n
      exact mul_nonneg (by positivity) (ρ_nonneg _ _ _ _)
    · filter_upwards [hja] with n h1
      calc (n:ℝ)^j * ρ (n.choose 2) (m n) (a n) j ≤ (n:ℝ)^j * ((m n : ℝ) / (n.choose 2 : ℝ))^j :=
            mul_le_mul_of_nonneg_left (ρ_le _ _ _ _ h1 (hmN n)) (by positivity)
        _ = ((n:ℝ) * (m n : ℝ) / (n.choose 2 : ℝ))^j := by rw [← mul_pow, mul_div_assoc]

end HG

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

section CIPsec
variable {n : ℕ}

lemma ex_congr {m : ℕ} {f g : Edges n → ℝ} (h : ∀ G ∈ Ω n m, f G = g G) : ex n m f = ex n m g := by
  unfold ex; rw [sum_congr rfl h]

lemma tendsto_zero_of_le {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hfg : ∀ᶠ n in atTop, f n ≤ g n)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg (Eventually.of_forall hf) hfg

/-- convergence in probability -/
def CIP (m : ℕ → ℕ) (X : ∀ n : ℕ, Edges n → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun n => probability n (m n) (fun G => ε ≤ |X n G - a|)) atTop (𝓝 0)

lemma CIP_congr {m : ℕ → ℕ} {X Y : ∀ n : ℕ, Edges n → ℝ} {a b : ℝ}
    (h : ∀ n, ∀ G ∈ Ω n (m n), X n G = Y n G) (hab : a = b) (hY : CIP m Y b) : CIP m X a := by
  intro ε hε
  refine (hY ε hε).congr (fun k => ?_)
  refine probability_congr (fun G hG => ?_)
  rw [h k G hG, hab]

lemma CIP_add {m : ℕ → ℕ} {X Y : ∀ n : ℕ, Edges n → ℝ} {a b : ℝ}
    (hX : CIP m X a) (hY : CIP m Y b) : CIP m (fun n G => X n G + Y n G) (a + b) := by
  intro ε hε
  have h1 := hX (ε/2) (by linarith)
  have h2 := hY (ε/2) (by linarith)
  have h12 := h1.add h2
  rw [add_zero] at h12
  refine tendsto_zero_of_le (fun k => probability_nonneg _ _ _)
    (Eventually.of_forall (fun k => ?_)) h12
  calc probability k (m k) (fun G => ε ≤ |X k G + Y k G - (a + b)|)
      ≤ probability k (m k) (fun G => ε/2 ≤ |X k G - a| ∨ ε/2 ≤ |Y k G - b|) :=
        probability_mono (fun G _ h => by
          by_contra hc
          push Not at hc
          have := abs_add_le (X k G - a) (Y k G - b)
          have e : X k G + Y k G - (a + b) = (X k G - a) + (Y k G - b) := by ring
          rw [e] at h; linarith [hc.1, hc.2])
    _ ≤ _ := probability_or_le _ _ _

lemma CIP_smul {m : ℕ → ℕ} {X : ∀ n : ℕ, Edges n → ℝ} {a : ℝ} (k : ℝ)
    (hX : CIP m X a) : CIP m (fun n G => k * X n G) (k * a) := by
  intro ε hε
  have hk : 0 < |k| + 1 := by positivity
  have h1 := hX (ε / (|k| + 1)) (div_pos hε hk)
  refine tendsto_zero_of_le (fun j => probability_nonneg _ _ _)
    (Eventually.of_forall (fun j => ?_)) h1
  refine probability_mono (fun G _ h => ?_)
  rw [← mul_sub, abs_mul] at h
  rw [div_le_iff₀ hk]
  by_contra hc
  push Not at hc
  have : |k| * |X j G - a| ≤ (|k| + 1) * |X j G - a| := by nlinarith [abs_nonneg (X j G - a)]
  linarith

lemma CIP_sum {m : ℕ → ℕ} {ι : Type*} (s : Finset ι) {X : ι → ∀ n : ℕ, Edges n → ℝ} {a : ι → ℝ}
    (hX : ∀ i ∈ s, CIP m (X i) (a i)) :
    CIP m (fun n G => ∑ i ∈ s, X i n G) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    simp only [sum_empty, sub_zero, abs_zero]
    refine tendsto_const_nhds.congr (fun k => ?_)
    rw [probability_eq]
    rw [show (Ω k (m k)).filter (fun _ => ε ≤ 0) = ∅ from by
      ext G; simp only [mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
      intro _; exact hε]
    simp
  | insert b s hb ih =>
    have h1 := hX b (mem_insert_self _ _)
    have h2 := ih (fun i hi => hX i (mem_insert_of_mem hi))
    refine CIP_congr (fun k G _ => by rw [sum_insert hb]) (by rw [sum_insert hb]) (CIP_add h1 h2)

lemma CIP_zero_of_ex {m : ℕ → ℕ} {X : ∀ n : ℕ, Edges n → ℝ} (hX0 : ∀ n G, 0 ≤ X n G)
    (hex : Tendsto (fun n => ex n (m n) (X n)) atTop (𝓝 0)) : CIP m X 0 := by
  intro ε hε
  have := hex.div_const ε
  rw [zero_div] at this
  refine tendsto_zero_of_le (fun j => probability_nonneg _ _ _)
    (Eventually.of_forall (fun j => ?_)) this
  calc probability j (m j) (fun G => ε ≤ |X j G - 0|)
      = probability j (m j) (fun G => ε ≤ X j G) := by
        congr 1; ext G; rw [sub_zero, abs_of_nonneg (hX0 j G)]
    _ ≤ _ := markov (fun G _ => hX0 j G) hε

lemma CIP_of_tendsto_const {m : ℕ → ℕ} {a : ℕ → ℝ} {L : ℝ} (h : Tendsto a atTop (𝓝 L)) :
    CIP m (fun n _ => a n) L := by
  intro ε hε
  have hev : ∀ᶠ k in atTop, |a k - L| < ε := by
    have := (Metric.tendsto_nhds.1 h) ε hε
    filter_upwards [this] with k hk; rwa [Real.dist_eq] at hk
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with k hk
  rw [probability_eq]
  rw [show (Ω k (m k)).filter (fun _ => ε ≤ |a k - L|) = ∅ from by
    ext G; simp only [mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
    intro _; exact hk]
  simp

end CIPsec

/-! ## F1: components of a fixed size -/

section F1
variable {n : ℕ}

noncomputable def μc (c : ℝ) (s : ℕ) : ℝ :=
  (tcount s : ℝ) * c ^ (s - 1) * Real.exp (-(c * s)) / (s.factorial : ℝ)

lemma a_lim (s : ℕ) :
    Tendsto (fun n : ℕ => ((n.choose 2 - (n - s).choose 2 : ℕ) : ℝ) / n) atTop (𝓝 (s:ℝ)) := by
  have h : Tendsto (fun n : ℕ => (s:ℝ) - ((s:ℝ) * (s + 1) / 2) * (1 / (n:ℝ))) atTop
      (𝓝 ((s:ℝ) - ((s:ℝ) * (s + 1) / 2) * 0)) :=
    tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat.const_mul _)
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (s + 1)] with k hk
  have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [Nat.cast_sub (Nat.choose_le_choose 2 (Nat.sub_le k s)), Nat.cast_choose_two,
    Nat.cast_choose_two, Nat.cast_sub (by omega : s ≤ k)]
  field_simp
  ring

lemma tend_EY {m : ℕ → ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hm : Tendsto (fun n => 2 * (m n : ℝ) / n) atTop (𝓝 c)) (hmN : ∀ n, m n ≤ n.choose 2)
    (s : ℕ) (hs : 1 ≤ s) :
    Tendsto (fun n => ex n (m n) (fun G => (Ycount s G : ℝ)) / n) atTop (𝓝 (μc c s)) := by
  have h1 := choose_div_pow_tendsto 0 s
  simp only [Nat.sub_zero] at h1
  have h2 := hg_limit (s - 1) hc (by exact_mod_cast hs) hm (a_lim s) hmN
  have := (h1.mul_const (tcount s : ℝ)).mul h2
  have e : 1 / (s.factorial : ℝ) * (tcount s : ℝ) * (c ^ (s - 1) * Real.exp (-(c * s))) = μc c s := by
    unfold μc; field_simp
  rw [e] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [ex_Ycount]
  have hpow : (k:ℝ) ^ s = k * k ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hpow]
  field_simp

open Classical in
noncomputable def pairsY (s : ℕ) (G : Edges n) : ℕ :=
  ((powersetCard s (univ : Finset (Fin n)) ×ˢ powersetCard s univ).filter
        (fun p => p.1 ≠ p.2 ∧ treeComp G p.1 ∧ treeComp G p.2)).card

lemma alg1 (A B T R x : ℝ) (e s : ℕ) (hx : x ≠ 0) (h : e + 2 = s + s) :
    A * B * T * T * R / x ^ 2 = A / x ^ s * (B / x ^ s) * (T * T) * (x ^ e * R) := by
  have hs : x ^ s ≠ 0 := pow_ne_zero s hx
  have he : x ^ e ≠ 0 := pow_ne_zero e hx
  have hx2 : x ^ s * x ^ s = x ^ e * x ^ 2 := by rw [← pow_add, ← pow_add, h]
  calc A * B * T * T * R / x ^ 2 = A * B * T * T * R * (x ^ e / (x ^ e * x ^ 2)) := by
        field_simp
    _ = A * B * T * T * R * (x ^ e / (x ^ s * x ^ s)) := by rw [hx2]
    _ = _ := by ring

lemma tend_EYY {m : ℕ → ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hm : Tendsto (fun n => 2 * (m n : ℝ) / n) atTop (𝓝 c)) (hmN : ∀ n, m n ≤ n.choose 2)
    (s : ℕ) (hs : 1 ≤ s) :
    Tendsto (fun n => ex n (m n) (fun G => (pairsY s G : ℝ)) / (n:ℝ)^2) atTop
      (𝓝 (μc c s ^ 2)) := by
  have h1 := choose_div_pow_tendsto 0 s
  simp only [Nat.sub_zero] at h1
  have h1' := choose_div_pow_tendsto s s
  have h2 := hg_limit (s - 1 + (s - 1)) hc (by exact_mod_cast (by omega : 0 < s + s)) hm
    (a_lim (s + s)) hmN
  have := (((h1.mul h1').mul_const ((tcount s : ℝ) * tcount s))).mul h2
  have e : 1 / (s.factorial : ℝ) * (1 / (s.factorial : ℝ)) * ((tcount s : ℝ) * tcount s) *
      (c ^ (s - 1 + (s - 1)) * Real.exp (-(c * ((s + s : ℕ) : ℝ)))) = μc c s ^ 2 := by
    unfold μc
    rw [pow_add, show (-(c * ((s + s : ℕ) : ℝ))) = -(c * s) + -(c * s) by push_cast; ring,
      Real.exp_add]
    field_simp
  rw [e] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold pairsY
  rw [ex_Ycount_pair (m k) s s hs]
  exact (alg1 _ _ _ _ _ _ _ hk' (by omega)).symm

lemma Ysq (s : ℕ) (G : Edges n) : (Ycount s G : ℝ) ^ 2 = (pairsY s G : ℝ) + (Ycount s G : ℝ) := by
  classical
  unfold Ycount pairsY
  set A := (powersetCard s (univ : Finset (Fin n))).filter (treeComp G)
  have : ((powersetCard s (univ : Finset (Fin n)) ×ˢ powersetCard s univ).filter
        (fun p => p.1 ≠ p.2 ∧ treeComp G p.1 ∧ treeComp G p.2)) = A.offDiag := by
    ext p
    simp only [A, mem_filter, mem_product, mem_offDiag]
    tauto
  rw [this, offDiag_card]
  have h : A.card ≤ A.card * A.card := Nat.le_mul_self _
  rw [Nat.cast_sub h]; push_cast; ring

lemma Y_CIP {m : ℕ → ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hm : Tendsto (fun n => 2 * (m n : ℝ) / n) atTop (𝓝 c)) (hmN : ∀ n, m n ≤ n.choose 2)
    (s : ℕ) (hs : 1 ≤ s) :
    CIP m (fun n G => (Ycount s G : ℝ) / n) (μc c s) := by
  intro ε hε
  set μ := μc c s
  have hEY := tend_EY hc hm hmN s hs
  have hEYY := tend_EYY hc hm hmN s hs
  have hEY2 : Tendsto (fun n : ℕ => ex n (m n) (fun G => (Ycount s G : ℝ)) / n * (1 / (n:ℝ)))
      atTop (𝓝 (μ * 0)) := hEY.mul tendsto_one_div_atTop_nhds_zero_nat
  rw [mul_zero] at hEY2
  have hV : Tendsto (fun n : ℕ => (ex n (m n) (fun G => (pairsY s G : ℝ)) / (n:ℝ)^2 +
      ex n (m n) (fun G => (Ycount s G : ℝ)) / n * (1 / (n:ℝ))) - 2 * μ *
      (ex n (m n) (fun G => (Ycount s G : ℝ)) / n) + μ ^ 2) atTop
      (𝓝 ((μ ^ 2 + 0) - 2 * μ * μ + μ ^ 2)) :=
    ((hEYY.add hEY2).sub (hEY.const_mul (2 * μ))).add tendsto_const_nhds
  have e0 : (μ ^ 2 + 0) - 2 * μ * μ + μ ^ 2 = 0 := by ring
  rw [e0] at hV
  have hV' := hV.div_const (ε ^ 2)
  rw [zero_div] at hV'
  refine tendsto_zero_of_le (fun j => probability_nonneg _ _ _) ?_ hV'
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  refine (chebyshev (m := m k) (fun G => (Ycount s G : ℝ) / k) μ hε).trans (le_of_eq ?_)
  congr 1
  rw [ex_sq_sub (hmN k)]
  have e1 : ex k (m k) (fun G => ((Ycount s G : ℝ) / k) ^ 2)
      = ex k (m k) (fun G => (pairsY s G : ℝ)) / (k:ℝ)^2 +
        ex k (m k) (fun G => (Ycount s G : ℝ)) / k * (1 / (k:ℝ)) := by
    rw [ex_congr (g := fun G => (1 / (k:ℝ)^2) * ((pairsY s G : ℝ) + (Ycount s G : ℝ)))
      (fun G _ => by rw [div_pow, Ysq]; ring)]
    rw [ex_const_mul, ex_add]; field_simp
  have e2 : ex k (m k) (fun G => (Ycount s G : ℝ) / k)
      = ex k (m k) (fun G => (Ycount s G : ℝ)) / k := by
    rw [ex_congr (g := fun G => (1 / (k:ℝ)) * (Ycount s G : ℝ)) (fun G _ => by ring),
      ex_const_mul]; field_simp
  rw [e1, e2]

/-- non-tree components of size `s` -/
lemma NT_le {G : Edges n} (hG : G ⊆ available n) (s : ℕ) :
    (NTcount s G : ℝ) ≤ s * (((powersetCard s (univ : Finset (Fin n))).filter
      (fun S => G ∩ touch S ⊆ pairsIn S ∧ s ≤ (G ∩ touch S).card)).card : ℝ) := by
  classical
  unfold NTcount
  have hsub : univ.filter (fun v : Fin n => (comp G v).card = s ∧ ¬ treeComp G (comp G v)) ⊆
      ((powersetCard s (univ : Finset (Fin n))).filter
        (fun S => G ∩ touch S ⊆ pairsIn S ∧ s ≤ (G ∩ touch S).card)).biUnion id := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    simp only [mem_biUnion, mem_filter, mem_powersetCard, subset_univ, true_and, id]
    refine ⟨comp G v, ⟨hv.1, comp_closed hG v, ?_⟩, self_mem_comp G v⟩
    have := card_le_of_not_treeComp hG v hv.2
    rw [hv.1] at this; exact this
  have h1 := (card_le_card hsub).trans card_biUnion_le
  rw [sum_congr rfl (fun S hS => by
    simp only [mem_filter, mem_powersetCard] at hS; exact hS.1.2), sum_const, smul_eq_mul] at h1
  rw [mul_comm]
  exact_mod_cast h1

lemma ex_NT_le (m s : ℕ) (hmN : m ≤ n.choose 2) :
    ex n m (fun G => (NTcount s G : ℝ)) ≤
      s * ((n.choose s : ℝ) * 2 ^ (s.choose 2) * ((m:ℝ) / (n.choose 2 : ℝ)) ^ s) := by
  classical
  have hq : (m:ℝ) / (n.choose 2 : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hmN) (by positivity)
  have hq0 : 0 ≤ (m:ℝ) / (n.choose 2 : ℝ) := by positivity
  calc ex n m (fun G => (NTcount s G : ℝ))
      ≤ ex n m (fun G => s * (((powersetCard s (univ : Finset (Fin n))).filter
          (fun S => G ∩ touch S ⊆ pairsIn S ∧ s ≤ (G ∩ touch S).card)).card : ℝ)) :=
        ex_mono (fun G hG => NT_le (subset_of_mem_Ω hG) s)
    _ = s * ∑ S ∈ powersetCard s (univ : Finset (Fin n)),
          probability n m (fun G => G ∩ touch S ⊆ pairsIn S ∧ s ≤ (G ∩ touch S).card) := by
        rw [ex_const_mul, ex_card_filter]
    _ ≤ s * ∑ S ∈ powersetCard s (univ : Finset (Fin n)),
          (2 ^ (s.choose 2) * ((m:ℝ) / (n.choose 2 : ℝ)) ^ s : ℝ) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum (fun S hS => ?_)) (by positivity)
        have hScard := (mem_powersetCard.1 hS).2
        let U := (pairsIn S).powerset.filter (fun E => s ≤ E.card)
        have hev : (fun G => G ∩ touch S ⊆ pairsIn S ∧ s ≤ (G ∩ touch S).card)
            = fun G => G ∩ touch S ∈ U := by
          ext G; simp only [U, mem_filter, mem_powerset]
        rw [hev, prob_pattern_mem (touch_subset S) U (fun E hE =>
          (mem_powerset.1 (mem_filter.1 hE).1).trans (pairsIn_subset_touch S))]
        calc ∑ E ∈ U, ρ (n.choose 2) m (touch S).card E.card
            ≤ ∑ _E ∈ U, ((m:ℝ) / (n.choose 2 : ℝ)) ^ s := by
              refine sum_le_sum (fun E hE => ?_)
              have hE := mem_filter.1 hE
              have hEsub := mem_powerset.1 hE.1
              refine (ρ_le _ _ _ _ (card_le_card (hEsub.trans (pairsIn_subset_touch S))) hmN).trans ?_
              exact pow_le_pow_of_le_one hq0 hq hE.2
          _ = U.card * ((m:ℝ) / (n.choose 2 : ℝ)) ^ s := by rw [sum_const, nsmul_eq_mul]
          _ ≤ 2 ^ (s.choose 2) * ((m:ℝ) / (n.choose 2 : ℝ)) ^ s := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have : U.card ≤ 2 ^ (s.choose 2) := by
                rw [← hScard, ← card_pairsIn, ← card_powerset]; exact card_filter_le _ _
              exact_mod_cast this
    _ = _ := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma NT_ex_tendsto {m : ℕ → ℕ} {c : ℝ}
    (hm : Tendsto (fun n => 2 * (m n : ℝ) / n) atTop (𝓝 c)) (hmN : ∀ n, m n ≤ n.choose 2)
    (s : ℕ) :
    Tendsto (fun n => ex n (m n) (fun G => (NTcount s G : ℝ)) / n) atTop (𝓝 0) := by
  have h1 := choose_div_pow_tendsto 0 s
  simp only [Nat.sub_zero] at h1
  have hr := tendsto_n_mul_ratio hm 0 (b := fun _ => (0:ℝ)) (β := 0) (by simp)
  simp only [sub_zero] at hr
  have hb : Tendsto (fun k : ℕ => (s:ℝ) * ((k.choose s : ℝ) / (k:ℝ)^s * 2 ^ (s.choose 2) *
      ((k:ℝ) * (m k : ℝ) / (k.choose 2 : ℝ)) ^ s * (1 / (k:ℝ)))) atTop
      (𝓝 ((s:ℝ) * (1 / (s.factorial : ℝ) * 2 ^ (s.choose 2) * c ^ s * 0))) :=
    (((h1.mul_const _).mul (hr.pow s)).mul tendsto_one_div_atTop_nhds_zero_nat).const_mul _
  rw [mul_zero, mul_zero] at hb
  refine tendsto_zero_of_le (fun k => div_nonneg (ex_nonneg (fun G _ => by positivity))
    (by positivity)) ?_ hb
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [div_le_iff₀ hk']
  refine (ex_NT_le (m k) s (hmN k)).trans (le_of_eq ?_)
  simp only [div_pow, mul_pow]
  field_simp

lemma N_eq {G : Edges n} (hG : G ⊆ available n) (s : ℕ) :
    (Ncount s G : ℝ) = s * (Ycount s G : ℝ) + (NTcount s G : ℝ) := by
  rw [Ncount_eq hG s]; push_cast; ring

theorem F1 {m : ℕ → ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hm : Tendsto (fun n => 2 * (m n : ℝ) / n) atTop (𝓝 c)) (hmN : ∀ n, m n ≤ n.choose 2)
    (s : ℕ) (hs : 1 ≤ s) :
    CIP m (fun n G => (Ncount s G : ℝ) / n) (s * μc c s) := by
  have hY := CIP_smul (s:ℝ) (Y_CIP hc hm hmN s hs)
  have hNTex : Tendsto (fun k => ex k (m k) (fun G => (NTcount s G : ℝ) / k)) atTop (𝓝 0) := by
    refine (NT_ex_tendsto hm hmN s).congr (fun k => ?_)
    have : ex k (m k) (fun G => (NTcount s G : ℝ) / k)
        = (1 / (k:ℝ)) * ex k (m k) (fun G => (NTcount s G : ℝ)) := by
      rw [← ex_const_mul]; exact ex_congr (fun G _ => by ring)
    rw [this]; ring
  have hNT := CIP_zero_of_ex (X := fun n G => (NTcount s G : ℝ) / n)
    (fun k G => by positivity) hNTex
  refine CIP_congr (fun k G hG => ?_) (by ring) (CIP_add hY hNT)
  rw [N_eq (subset_of_mem_Ω hG) s]; ring

theorem F1_ex {m : ℕ → ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hm : Tendsto (fun n => 2 * (m n : ℝ) / n) atTop (𝓝 c)) (hmN : ∀ n, m n ≤ n.choose 2)
    (s : ℕ) (hs : 1 ≤ s) :
    Tendsto (fun n => ex n (m n) (fun G => (Ncount s G : ℝ)) / n) atTop (𝓝 (s * μc c s)) := by
  have := ((tend_EY hc hm hmN s hs).const_mul (s:ℝ)).add (NT_ex_tendsto hm hmN s)
  rw [add_zero] at this
  refine this.congr (fun k => ?_)
  rw [ex_congr (g := fun G => (s:ℝ) * (Ycount s G : ℝ) + (NTcount s G : ℝ))
    (fun G hG => N_eq (subset_of_mem_Ω hG) s), ex_add, ex_const_mul]
  ring

end F1

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

/-! ## Path counting: expected component size in the subcritical regime -/

section Paths
variable {n : ℕ}

/-- the simple graph of an edge set -/
def SG (G : Edges n) : SimpleGraph (Fin n) := SimpleGraph.fromRel (fun x y => edge x y ∈ G)

lemma SG_adj {G : Edges n} {x y : Fin n} : (SG G).Adj x y ↔ x ≠ y ∧ edge x y ∈ G := by
  unfold SG; rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h1, by rw [edge_comm]; exact h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inl h2⟩

lemma SG_reach {G : Edges n} (hG : G ⊆ available n) {v w : Fin n} (h : Reachable G v w) :
    (SG G).Reachable v w := by
  unfold Reachable at h
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hbc ih => exact ih.trans (SimpleGraph.Adj.reachable (SG_adj.2 ⟨ne_of_edge_mem hG hbc, hbc⟩))

open Classical in
/-- self-avoiding paths of length `k` from `v` -/
noncomputable def paths (G : Edges n) (v : Fin n) (k : ℕ) : Finset (Fin (k+1) → Fin n) :=
  univ.filter (fun x => Function.Injective x ∧ x 0 = v ∧
    ∀ i : Fin k, edge (x i.castSucc) (x i.succ) ∈ G)

lemma exists_path {G : Edges n} (hG : G ⊆ available n) {v w : Fin n} (h : Reachable G v w) :
    ∃ k < n, ∃ x ∈ paths G v k, x (Fin.last k) = w := by
  classical
  obtain ⟨p⟩ := SG_reach hG h
  let q := p.bypass
  have hq : q.IsPath := p.bypass_isPath
  have hk : q.length < n := by
    have := hq.length_lt; rwa [Fintype.card_fin] at this
  refine ⟨q.length, hk, fun i => q.getVert i.val, ?_, ?_⟩
  · unfold paths
    rw [mem_filter]
    refine ⟨mem_univ _, ?_, ?_, ?_⟩
    · intro i j hij
      exact Fin.ext (hq.getVert_injOn (Nat.lt_succ_iff.1 i.2) (Nat.lt_succ_iff.1 j.2) hij)
    · simp [SimpleGraph.Walk.getVert_zero]
    · intro i
      have := q.adj_getVert_succ i.2
      exact (SG_adj.1 this).2
  · simp [SimpleGraph.Walk.getVert_length]

lemma comp_card_le_paths {G : Edges n} (hG : G ⊆ available n) (v : Fin n) :
    ((comp G v).card : ℝ) ≤ ∑ k ∈ range n, ((paths G v k).card : ℝ) := by
  classical
  have hsub : comp G v ⊆ (range n).biUnion (fun k => (paths G v k).image (fun x => x (Fin.last k))) := by
    intro w hw
    obtain ⟨k, hk, x, hx, hxw⟩ := exists_path hG (mem_comp.1 hw)
    exact mem_biUnion.2 ⟨k, mem_range.2 hk, mem_image.2 ⟨x, hx, hxw⟩⟩
  have := (card_le_card hsub).trans card_biUnion_le
  have h2 : ∑ k ∈ range n, ((paths G v k).image (fun x => x (Fin.last k))).card ≤
      ∑ k ∈ range n, (paths G v k).card := sum_le_sum (fun k _ => card_image_le)
  exact_mod_cast this.trans h2

open Classical in
/-- injective sequences from `v` -/
noncomputable def seqs (n : ℕ) (v : Fin n) (k : ℕ) : Finset (Fin (k+1) → Fin n) :=
  univ.filter (fun x => Function.Injective x ∧ x 0 = v)

lemma card_seqs_le (v : Fin n) (k : ℕ) : ((seqs n v k).card : ℝ) ≤ ((n:ℝ) - 1) ^ k := by
  classical
  have h1 : (seqs n v k).card ≤ (Fintype.piFinset (fun _ : Fin k => univ.erase v)).card := by
    refine card_le_card_of_injOn (fun x => fun i => x i.succ) ?_ ?_
    · intro x hx
      simp only [seqs, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx
      simp only [mem_coe, Fintype.mem_piFinset, mem_erase, mem_univ, and_true]
      intro i h
      rw [← hx.2] at h
      exact Fin.succ_ne_zero i (hx.1 h)
    · intro x hx y hy hxy
      simp only [seqs, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx hy
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [hx.2, hy.2]
      · exact congrFun hxy j
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, card_erase_of_mem (mem_univ v),
    card_univ, Fintype.card_fin] at h1
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; exact v.elim0
  · have : ((n - 1 : ℕ) : ℝ) = (n:ℝ) - 1 := by rw [Nat.cast_sub hpos]; simp
    rw [← this]; exact_mod_cast h1

lemma pathEdges_card {x : Fin (k+1) → Fin n} (hx : Function.Injective x) :
    (univ.image (fun i : Fin k => edge (x i.castSucc) (x i.succ))).card = k := by
  rw [card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j hij
  simp only at hij
  rcases edge_eq_edge_iff.1 hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.castSucc_injective _ (hx h1)
  · have a := hx h1; have b := hx h2
    have a' := congrArg Fin.val a; have b' := congrArg Fin.val b
    simp only [Fin.coe_castSucc, Fin.val_succ] at a' b'
    omega

lemma ex_paths_le (m : ℕ) (hmN : m ≤ n.choose 2) (v : Fin n) (k : ℕ) :
    ex n m (fun G => ((paths G v k).card : ℝ)) ≤ (((n:ℝ) - 1) * ((m:ℝ) / (n.choose 2 : ℝ))) ^ k := by
  classical
  have hq0 : 0 ≤ (m:ℝ) / (n.choose 2 : ℝ) := by positivity
  have hpaths : ∀ G, (paths G v k) = (seqs n v k).filter
      (fun x => univ.image (fun i : Fin k => edge (x i.castSucc) (x i.succ)) ⊆ G) := by
    intro G; ext x
    simp only [paths, seqs, mem_filter, mem_univ, true_and, Finset.image_subset_iff]
    tauto
  rw [ex_congr (g := fun G => (((seqs n v k).filter
      (fun x => univ.image (fun i : Fin k => edge (x i.castSucc) (x i.succ)) ⊆ G)).card : ℝ))
    (fun G _ => by rw [hpaths G])]
  rw [ex_card_filter m (seqs n v k)
    (fun G x => univ.image (fun i : Fin k => edge (x i.castSucc) (x i.succ)) ⊆ G)]
  calc ∑ x ∈ seqs n v k, probability n m
        (fun G => univ.image (fun i : Fin k => edge (x i.castSucc) (x i.succ)) ⊆ G)
      ≤ ∑ _x ∈ seqs n v k, ((m:ℝ) / (n.choose 2 : ℝ)) ^ k := by
        refine sum_le_sum (fun x hx => ?_)
        have hxi : Function.Injective x := (mem_filter.1 hx).2.1
        set E := univ.image (fun i : Fin k => edge (x i.castSucc) (x i.succ))
        have hEa : E ⊆ available n := by
          intro e he
          obtain ⟨i, _, rfl⟩ := mem_image.1 he
          exact edge_mem_available (fun h => by
            have := congrArg Fin.val (hxi h); simp at this)
        rw [probability_congr (Q := fun G => G ∩ E = E) (fun G _ => by rw [inter_eq_right]),
          prob_pattern hEa subset_rfl, pathEdges_card hxi]
        have := ρ_le (n.choose 2) m k k le_rfl hmN
        exact this
    _ = (seqs n v k).card * ((m:ℝ) / (n.choose 2 : ℝ)) ^ k := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((n:ℝ) - 1) ^ k * ((m:ℝ) / (n.choose 2 : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_right (card_seqs_le v k) (by positivity)
    _ = _ := by rw [mul_pow]

/-- the expected size of the component of `v` -/
lemma ex_comp_le (m : ℕ) (hmN : m ≤ n.choose 2) (v : Fin n) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hmq : 2 * (m:ℝ) / n ≤ q) :
    ex n m (fun G => ((comp G v).card : ℝ)) ≤ 1 / (1 - q) := by
  classical
  have hn : 2 ≤ n ∨ n ≤ 1 := by omega
  have hbase : ((n:ℝ) - 1) * ((m:ℝ) / (n.choose 2 : ℝ)) ≤ q := by
    rcases hn with hn | hn
    · have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
      rw [Nat.cast_choose_two]
      have h1 : (n:ℝ) - 1 ≠ 0 := by linarith
      have h2 : (n:ℝ) ≠ 0 := by linarith
      have : ((n:ℝ) - 1) * ((m:ℝ) / ((n:ℝ) * ((n:ℝ) - 1) / 2)) = 2 * (m:ℝ) / n := by
        field_simp
      rw [this]; exact hmq
    · have : (n.choose 2 : ℝ) = 0 := by
        have : n.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
        exact_mod_cast this
      rw [this, div_zero, mul_zero]; exact hq0
  calc ex n m (fun G => ((comp G v).card : ℝ))
      ≤ ex n m (fun G => ∑ k ∈ range n, ((paths G v k).card : ℝ)) :=
        ex_mono (fun G hG => comp_card_le_paths (subset_of_mem_Ω hG) v)
    _ = ∑ k ∈ range n, ex n m (fun G => ((paths G v k).card : ℝ)) := by
        unfold ex; rw [sum_comm, sum_div]
    _ ≤ ∑ k ∈ range n, q ^ k := by
        refine sum_le_sum (fun k _ => (ex_paths_le m hmN v k).trans ?_)
        have hb0 : 0 ≤ ((n:ℝ) - 1) * ((m:ℝ) / (n.choose 2 : ℝ)) := by
          rcases Nat.eq_zero_or_pos n with h0 | h0
          · subst h0; simp
          · have : (1:ℝ) ≤ n := by exact_mod_cast h0
            exact mul_nonneg (by linarith) (by positivity)
        exact pow_le_pow_left₀ hb0 hbase k
    _ ≤ ∑' k, q ^ k :=
        (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ (fun i _ => pow_nonneg hq0 i)
    _ = 1 / (1 - q) := by rw [tsum_geometric_of_lt_one hq0 hq1, one_div]

end Paths

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

/-! ## The subcritical identity `∑ s μ_s = 1` -/

section Identity
variable {n : ℕ}

open Classical in
/-- vertices in components of size at least `K` -/
noncomputable def Bcount (K : ℕ) (G : Edges n) : ℕ :=
  (univ.filter (fun v : Fin n => K ≤ (comp G v).card)).card

lemma Ncount_zero (G : Edges n) : Ncount 0 G = 0 := by
  classical
  unfold Ncount
  rw [card_eq_zero, filter_eq_empty_iff]
  intro v _ h
  have := comp_pos G v; omega

lemma partition (G : Edges n) (K : ℕ) :
    (∑ s ∈ range K, (Ncount s G : ℝ)) + (Bcount K G : ℝ) = n := by
  classical
  have h := card_eq_sum_card_fiberwise (f := fun v : Fin n => min (comp G v).card K)
    (s := univ) (t := range (K + 1)) (fun v _ => by simp only [mem_coe, mem_range]; omega)
  rw [sum_range_succ, card_univ, Fintype.card_fin] at h
  have e1 : ∀ s ∈ range K, (univ.filter (fun v : Fin n => min (comp G v).card K = s)).card
      = Ncount s G := by
    intro s hs
    have := mem_range.1 hs
    unfold Ncount
    congr 1; ext v; simp only [mem_filter, mem_univ, true_and]; omega
  have e2 : (univ.filter (fun v : Fin n => min (comp G v).card K = K)).card = Bcount K G := by
    unfold Bcount
    congr 1; ext v; simp only [mem_filter, mem_univ, true_and]; omega
  rw [sum_congr rfl e1, e2] at h
  exact_mod_cast h.symm

lemma Bcount_le (G : Edges n) {K : ℕ} (hK : 0 < K) :
    (Bcount K G : ℝ) ≤ (∑ v, ((comp G v).card : ℝ)) / K := by
  classical
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  rw [le_div_iff₀ hK']
  unfold Bcount
  calc ((univ.filter (fun v : Fin n => K ≤ (comp G v).card)).card : ℝ) * K
      = ∑ v ∈ univ.filter (fun v : Fin n => K ≤ (comp G v).card), (K : ℝ) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ univ.filter (fun v : Fin n => K ≤ (comp G v).card), ((comp G v).card : ℝ) :=
        sum_le_sum (fun v hv => by exact_mod_cast (mem_filter.1 hv).2)
    _ ≤ ∑ v, ((comp G v).card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

lemma ex_Bcount_le (m : ℕ) (hmN : m ≤ n.choose 2) {K : ℕ} (hK : 0 < K) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hmq : 2 * (m:ℝ) / n ≤ q) :
    ex n m (fun G => (Bcount K G : ℝ)) ≤ n / ((1 - q) * K) := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  calc ex n m (fun G => (Bcount K G : ℝ))
      ≤ ex n m (fun G => (1 / (K:ℝ)) * ∑ v, ((comp G v).card : ℝ)) :=
        ex_mono (fun G _ => by rw [one_div_mul_eq_div]; exact Bcount_le G hK)
    _ = (1 / (K:ℝ)) * ∑ v, ex n m (fun G => ((comp G v).card : ℝ)) := by
        rw [ex_const_mul]; congr 1; unfold ex; rw [sum_comm, sum_div]
    _ ≤ (1 / (K:ℝ)) * ∑ _v : Fin n, 1 / (1 - q) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum (fun v _ => ex_comp_le m hmN v hq0 hq1 hmq))
          (by positivity)
    _ = n / ((1 - q) * K) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have : (1:ℝ) - q ≠ 0 := by linarith
        field_simp

/-- floor sequence -/
noncomputable def mseq (c : ℝ) (n : ℕ) : ℕ := ⌊c * n / 2⌋₊

lemma mseq_le {c : ℝ} (hc0 : 0 ≤ c) (n : ℕ) : (mseq c n : ℝ) ≤ c * n / 2 :=
  Nat.floor_le (by positivity)

lemma mseq_ratio_le {c : ℝ} (hc0 : 0 ≤ c) (n : ℕ) : 2 * (mseq c n : ℝ) / n ≤ c := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp [hc0]
  · have hn : (0:ℝ) < n := by exact_mod_cast hpos
    rw [div_le_iff₀ hn]; linarith [mseq_le hc0 n]

lemma mseq_tendsto {c : ℝ} (hc0 : 0 ≤ c) :
    Tendsto (fun n => 2 * (mseq c n : ℝ) / n) atTop (𝓝 c) := by
  have hlo : Tendsto (fun n : ℕ => c - 2 * (1 / (n:ℝ))) atTop (𝓝 (c - 2 * 0)) :=
    tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat.const_mul 2)
  rw [mul_zero, sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_
    (Eventually.of_forall (mseq_ratio_le hc0))
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have := Nat.sub_one_lt_floor (c * k / 2)
  unfold mseq
  rw [le_div_iff₀ hk']
  have e : (c - 2 * (1 / (k:ℝ))) * k = c * k - 2 := by field_simp
  rw [e]; linarith

lemma mseq_le_choose {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (n : ℕ) : mseq c n ≤ n.choose 2 := by
  rcases le_or_gt 2 n with h2 | h2
  · have hn : (2:ℝ) ≤ n := by exact_mod_cast h2
    have : (mseq c n : ℝ) ≤ (n.choose 2 : ℝ) := by
      rw [Nat.cast_choose_two]
      have := mseq_le hc0 n
      have : c * n ≤ ((n:ℝ) - 1) * n := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    exact_mod_cast this
  · have : mseq c n = 0 := by
      unfold mseq
      rw [Nat.floor_eq_zero]
      have : (n:ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
      nlinarith
    rw [this]; exact Nat.zero_le _

lemma ex_Ncount_zero (m : ℕ) : ex n m (fun G => (Ncount 0 G : ℝ)) = 0 := by
  unfold ex; simp [Ncount_zero]

theorem sum_u_eq_one {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    HasSum (fun s : ℕ => (s:ℝ) * μc c s) 1 := by
  set m := mseq c
  have hm := mseq_tendsto hc0.le
  have hmN := mseq_le_choose hc0.le hc1.le
  have hmq := mseq_ratio_le hc0.le
  have hnn : ∀ s : ℕ, 0 ≤ (s:ℝ) * μc c s := by
    intro s; unfold μc; positivity
  -- finite sums
  have hP : ∀ K, 0 < K →
      1 - 1 / ((1 - c) * K) ≤ ∑ s ∈ range K, (s:ℝ) * μc c s ∧ ∑ s ∈ range K, (s:ℝ) * μc c s ≤ 1 := by
    intro K hK
    have hK' : (0:ℝ) < K := by exact_mod_cast hK
    have hlim : Tendsto (fun k : ℕ => ∑ s ∈ range K, ex k (m k) (fun G => (Ncount s G : ℝ)) / k)
        atTop (𝓝 (∑ s ∈ range K, (s:ℝ) * μc c s)) := by
      refine tendsto_finset_sum _ (fun s _ => ?_)
      rcases Nat.eq_zero_or_pos s with h0 | hs
      · subst h0; simp [ex_Ncount_zero]
      · exact F1_ex hc0.le hm hmN s hs
    have hid : ∀ k : ℕ, 0 < k → ∑ s ∈ range K, ex k (m k) (fun G => (Ncount s G : ℝ)) / k
        = 1 - ex k (m k) (fun G => (Bcount K G : ℝ)) / k := by
      intro k hk
      have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      rw [← sum_div]
      have : ∑ s ∈ range K, ex k (m k) (fun G => (Ncount s G : ℝ))
          + ex k (m k) (fun G => (Bcount K G : ℝ)) = k := by
        have e : ∑ s ∈ range K, ex k (m k) (fun G => (Ncount s G : ℝ))
            = ex k (m k) (fun G => ∑ s ∈ range K, (Ncount s G : ℝ)) := by
          unfold ex; rw [sum_comm, sum_div]
        rw [e, ← ex_add, ex_congr (g := fun _ => (k:ℝ)) (fun G _ => partition G K),
          ex_const (hmN k)]
      field_simp
      linarith
    constructor
    · refine ge_of_tendsto hlim ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk' : (0:ℝ) < k := by exact_mod_cast hk
      rw [hid k hk]
      have hB := ex_Bcount_le (m k) (hmN k) hK hc0.le hc1 (hmq k)
      have : ex k (m k) (fun G => (Bcount K G : ℝ)) / k ≤ 1 / ((1 - c) * K) := by
        rw [div_le_iff₀ hk']
        calc ex k (m k) (fun G => (Bcount K G : ℝ)) ≤ k / ((1 - c) * K) := hB
          _ = 1 / ((1 - c) * K) * k := by ring
      linarith
    · refine le_of_tendsto hlim ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      rw [hid k hk]
      have : 0 ≤ ex k (m k) (fun G => (Bcount K G : ℝ)) / k :=
        div_nonneg (ex_nonneg (fun G _ => by positivity)) (by positivity)
      linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hlo : Tendsto (fun K : ℕ => 1 - 1 / ((1 - c) * K)) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have : Tendsto (fun K : ℕ => ((1 - c) * (K:ℝ))) atTop atTop :=
      Tendsto.const_mul_atTop (by linarith) tendsto_natCast_atTop_atTop
    refine (this.inv_tendsto_atTop).congr (fun K => ?_)
    simp only [Pi.inv_apply, one_div]
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with K hK using (hP K hK).1
  · filter_upwards [eventually_gt_atTop 0] with K hK using (hP K hK).2

end Identity

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

/-! ## Identification of the tree counts (Cayley) by power-series coefficients -/

section Cayley

noncomputable def τ' (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ) * tcount (k + 1) / ((k + 1).factorial : ℝ)
noncomputable def w' (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ) ^ k / ((k + 1).factorial : ℝ)

noncomputable def Acoef (σ : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal N, σ p.1 * (-((p.1 : ℝ) + 1)) ^ p.2 / (p.2.factorial : ℝ)

lemma τ'_nonneg (k : ℕ) : 0 ≤ τ' k := by unfold τ'; positivity

lemma hasSum_of_eq {f g : ℕ → ℝ} {a : ℝ} (hf : HasSum f a) (h : ∀ x, g x = f x) : HasSum g a := by
  rw [show g = f from funext h]; exact hf

lemma hasSum_τ' {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    HasSum (fun k => τ' k * c ^ k * Real.exp (-(c * ((k : ℝ) + 1)))) 1 := by
  have h := sum_u_eq_one hc0 hc1
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero] at h
  refine hasSum_of_eq h (fun k => ?_)
  unfold τ' μc
  push_cast
  ring

lemma τ'_bound (k : ℕ) : τ' k ≤ 2 ^ k * Real.exp (((k : ℝ) + 1) / 2) := by
  have h := hasSum_τ' (c := 1/2) (by norm_num) (by norm_num)
  have hle := le_hasSum h k (fun j _ => by
    have := τ'_nonneg j; positivity)
  have hpos : 0 < (1/2 : ℝ) ^ k * Real.exp (-(1/2 * ((k : ℝ) + 1))) := by positivity
  have e : 2 ^ k * Real.exp (((k : ℝ) + 1) / 2) * ((1/2 : ℝ) ^ k * Real.exp (-(1/2 * ((k : ℝ) + 1))))
      = 1 := by
    rw [show (2:ℝ) ^ k * Real.exp (((k : ℝ) + 1) / 2) * ((1/2 : ℝ) ^ k *
        Real.exp (-(1/2 * ((k : ℝ) + 1))))
      = ((2:ℝ) * (1/2)) ^ k * (Real.exp (((k : ℝ) + 1) / 2) * Real.exp (-(1/2 * ((k : ℝ) + 1))))
      by rw [mul_pow]; ring]
    rw [← Real.exp_add]; norm_num
    ring
  calc τ' k = τ' k * ((1/2 : ℝ) ^ k * Real.exp (-(1/2 * ((k : ℝ) + 1)))) *
        (2 ^ k * Real.exp (((k : ℝ) + 1) / 2)) := by
        rw [mul_assoc, mul_comm ((1/2 : ℝ) ^ k * _), e, mul_one]
    _ ≤ 1 * (2 ^ k * Real.exp (((k : ℝ) + 1) / 2)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← mul_assoc]; exact hle
    _ = _ := one_mul _

lemma real_exp_hasSum (x : ℝ) : HasSum (fun j : ℕ => x ^ j / (j.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

/-- rearrangement of `∑ σ_k c^k e^{-c(k+1)}` into a power series in `c` -/
lemma rearrange (σ : ℕ → ℝ) (hσ0 : ∀ k, 0 ≤ σ k)
    (hσ : ∀ k, σ k ≤ 2 ^ k * Real.exp (((k : ℝ) + 1) / 2)) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1/16) :
    HasSum (fun N => Acoef σ N * c ^ N) (∑' k, σ k * c ^ k * Real.exp (-(c * ((k : ℝ) + 1)))) ∧
      Summable (fun N => |Acoef σ N| * c ^ N) := by
  let f : ℕ × ℕ → ℝ := fun p => σ p.1 * c ^ p.1 * (-(c * ((p.1 : ℝ) + 1))) ^ p.2 / (p.2.factorial : ℝ)
  let g : ℕ × ℕ → ℝ := fun p => σ p.1 * c ^ p.1 * (c * ((p.1 : ℝ) + 1)) ^ p.2 / (p.2.factorial : ℝ)
  have hg0 : 0 ≤ g := fun p => by
    have := hσ0 p.1; simp only [g, Pi.zero_apply]; positivity
  have hfg : ∀ p, ‖f p‖ = g p := by
    intro p
    have h1 : (0:ℝ) ≤ (p.1 : ℝ) + 1 := by positivity
    simp only [f, g, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_of_nonneg (hσ0 _),
      abs_of_nonneg hc0, Nat.abs_cast, abs_of_nonneg h1]
  have hgk : ∀ k, HasSum (fun j => g (k, j)) (σ k * c ^ k * Real.exp (c * ((k : ℝ) + 1))) := by
    intro k
    have := (real_exp_hasSum (c * ((k : ℝ) + 1))).mul_left (σ k * c ^ k)
    exact hasSum_of_eq this (fun j => by simp only [g]; ring)
  have hfk : ∀ k, HasSum (fun j => f (k, j)) (σ k * c ^ k * Real.exp (-(c * ((k : ℝ) + 1)))) := by
    intro k
    have := (real_exp_hasSum (-(c * ((k : ℝ) + 1)))).mul_left (σ k * c ^ k)
    exact hasSum_of_eq this (fun j => by simp only [f]; ring)
  have hr : 2 * c * Real.exp (1/2 + c) < 1 := by
    have h1 : Real.exp (1/2 + c) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    have h2 := Real.exp_one_lt_d9
    have h3 : 2 * c ≤ 1/8 := by linarith
    nlinarith [Real.exp_pos (1/2 + c)]
  have hsumk : Summable (fun k => σ k * c ^ k * Real.exp (c * ((k : ℝ) + 1))) := by
    refine Summable.of_nonneg_of_le (fun k => by have := hσ0 k; positivity) (fun k => ?_)
      ((summable_geometric_of_lt_one (by positivity) hr).mul_left (Real.exp (1/2 + c)))
    calc σ k * c ^ k * Real.exp (c * ((k : ℝ) + 1))
        ≤ 2 ^ k * Real.exp (((k : ℝ) + 1) / 2) * c ^ k * Real.exp (c * ((k : ℝ) + 1)) := by
          gcongr; exact hσ k
      _ = Real.exp (1/2 + c) * (2 * c * Real.exp (1/2 + c)) ^ k := by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
          rw [show Real.exp (1/2 + c) * (2 ^ k * c ^ k * Real.exp (↑k * (1/2 + c)))
              = 2 ^ k * c ^ k * (Real.exp (1/2 + c) * Real.exp (↑k * (1/2 + c))) by ring,
            ← Real.exp_add]
          rw [show 2 ^ k * Real.exp (((k : ℝ) + 1) / 2) * c ^ k * Real.exp (c * ((k : ℝ) + 1))
              = 2 ^ k * c ^ k * (Real.exp (((k : ℝ) + 1) / 2) * Real.exp (c * ((k : ℝ) + 1))) by ring,
            ← Real.exp_add]
          congr 2; ring
  have hgs : Summable g := by
    rw [summable_prod_of_nonneg hg0]
    exact ⟨fun k => (hgk k).summable, by
      refine hsumk.congr (fun k => ?_)
      exact ((hgk k).tsum_eq).symm⟩
  have hfs : Summable f := Summable.of_norm (by simpa [hfg] using hgs)
  -- fiberwise over the first coordinate
  have hfib := hfs.hasSum.prod_fiberwise hfk
  -- antidiagonal decomposition
  have hanti : ∀ (h : ℕ × ℕ → ℝ) (S : ℝ), HasSum h S →
      HasSum (fun N => ∑ p ∈ antidiagonal N, h p) S := by
    intro h S hS
    have h1 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 hS
    exact h1.sigma (fun N => Finset.hasSum (antidiagonal N) h)
  have hcoef : ∀ N, ∑ p ∈ antidiagonal N, f p = Acoef σ N * c ^ N := by
    intro N
    unfold Acoef
    rw [sum_mul]
    refine sum_congr rfl (fun p hp => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [f]
    rw [← hp, pow_add, neg_mul_eq_mul_neg, mul_pow]
    ring
  constructor
  · have h2 := hanti f _ hfs.hasSum
    rw [← hfib.tsum_eq] at h2
    exact hasSum_of_eq h2 (fun N => (hcoef N).symm)
  · refine Summable.of_nonneg_of_le (fun N => by positivity) (fun N => ?_)
      (hanti g _ hgs.hasSum).summable
    rw [← abs_of_nonneg (pow_nonneg hc0 N), ← abs_mul, ← hcoef N]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl (fun p _ => ?_)))
    rw [← Real.norm_eq_abs, hfg]

end Cayley

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

section Cayley2

lemma first_coeff_zero (e : ℕ → ℝ) {c0 : ℝ} (hc0 : 0 < c0) (hs : Summable (fun M => |e M| * c0 ^ M))
    (h : ∀ c, 0 < c → c ≤ c0 → HasSum (fun M => e M * c ^ M) 0) : e 0 = 0 := by
  have hsT : Summable (fun M => |e (M + 1)| * c0 ^ (M + 1)) := (summable_nat_add_iff 1).2 hs
  set K := ∑' M, |e (M + 1)| * c0 ^ (M + 1) with hK
  have hK0 : 0 ≤ K := tsum_nonneg (fun M => by positivity)
  have key : ∀ c, 0 < c → c ≤ c0 → |e 0| ≤ (c / c0) * K := by
    intro c hc hcc
    have hsum := h c hc hcc
    rw [← hasSum_nat_add_iff' 1] at hsum
    simp only [range_one, sum_singleton, pow_zero, mul_one, zero_sub] at hsum
    have hq : c / c0 ≤ 1 := (div_le_one hc0).2 hcc
    have hq0 : 0 ≤ c / c0 := by positivity
    have hle : ∀ M, |e (M + 1) * c ^ (M + 1)| ≤ (c / c0) * (|e (M + 1)| * c0 ^ (M + 1)) := by
      intro M
      rw [abs_mul, abs_of_nonneg (pow_nonneg hc.le _)]
      have h1 : c ^ (M + 1) ≤ (c / c0) * c0 ^ (M + 1) := by
        calc c ^ (M + 1) = (c / c0) ^ (M + 1) * c0 ^ (M + 1) := by
              rw [← mul_pow, div_mul_cancel₀ _ hc0.ne']
          _ ≤ (c / c0) ^ 1 * c0 ^ (M + 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact pow_le_pow_of_le_one hq0 hq (by omega)
          _ = (c / c0) * c0 ^ (M + 1) := by rw [pow_one]
      calc |e (M + 1)| * c ^ (M + 1) ≤ |e (M + 1)| * ((c / c0) * c0 ^ (M + 1)) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = _ := by ring
    have hS2 : Summable (fun M => (c / c0) * (|e (M + 1)| * c0 ^ (M + 1))) := hsT.mul_left _
    have hS1 : Summable (fun M => ‖e (M + 1) * c ^ (M + 1)‖) :=
      Summable.of_nonneg_of_le (fun M => norm_nonneg _) (fun M => by
        rw [Real.norm_eq_abs]; exact hle M) hS2
    have hval : |-e 0| ≤ (c / c0) * K := by
      rw [← hsum.tsum_eq, hK, ← tsum_mul_left]
      refine (norm_tsum_le_tsum_norm hS1).trans ?_
      exact Summable.tsum_le_tsum (fun M => by rw [Real.norm_eq_abs]; exact hle M) hS1 hS2
    rwa [abs_neg] at hval
  by_contra hne
  have hd : 0 < |e 0| := abs_pos.2 hne
  set c := min c0 (c0 * |e 0| / (2 * (K + 1))) with hcdef
  have hc : 0 < c := lt_min hc0 (by positivity)
  have hcc : c ≤ c0 := min_le_left _ _
  have h1 := key c hc hcc
  have h2 : c ≤ c0 * |e 0| / (2 * (K + 1)) := min_le_right _ _
  have h3 : (c / c0) * K ≤ |e 0| * K / (2 * (K + 1)) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hc0 (by positivity)]
    have := mul_le_mul_of_nonneg_right h2 hK0
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
    nlinarith
  have h4 : |e 0| * K / (2 * (K + 1)) < |e 0| := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  linarith

/-- coefficients of a power series vanishing on an interval `(0, c0]` vanish -/
lemma coeff_zero (d : ℕ → ℝ) {c0 : ℝ} (hc0 : 0 < c0) (hs : Summable (fun N => |d N| * c0 ^ N))
    (h : ∀ c, 0 < c → c ≤ c0 → HasSum (fun N => d N * c ^ N) 0) : ∀ N, d N = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    have he := first_coeff_zero (fun M => d (M + N)) hc0 (by
      have := ((summable_nat_add_iff N).2 hs).mul_left ((c0 ^ N)⁻¹)
      refine this.congr (fun M => ?_)
      rw [pow_add]; field_simp) (by
      intro c hc hcc
      have hsum := h c hc hcc
      rw [← hasSum_nat_add_iff' N] at hsum
      have hz : ∑ i ∈ range N, d i * c ^ i = 0 :=
        sum_eq_zero (fun i hi => by rw [ih i (mem_range.1 hi), zero_mul])
      rw [hz, sub_zero] at hsum
      have := hsum.mul_left ((c ^ N)⁻¹)
      rw [mul_zero] at this
      have hcN : c ^ N ≠ 0 := pow_ne_zero N hc.ne'
      exact hasSum_of_eq this (fun M => by rw [pow_add]; field_simp))
    simpa using he

lemma Acoef_succ_split (σ : ℕ → ℝ) (k : ℕ) :
    Acoef σ k = (∑ i ∈ range k, σ i * (-((i : ℝ) + 1)) ^ (k - i) / ((k - i).factorial : ℝ)) + σ k := by
  unfold Acoef
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
  simp

lemma Acoef_inj (σ σ' : ℕ → ℝ) (h : ∀ N, Acoef σ N = Acoef σ' N) : ∀ k, σ k = σ' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have := h k
    rw [Acoef_succ_split, Acoef_succ_split] at this
    have hs : (∑ i ∈ range k, σ i * (-((i : ℝ) + 1)) ^ (k - i) / ((k - i).factorial : ℝ))
        = ∑ i ∈ range k, σ' i * (-((i : ℝ) + 1)) ^ (k - i) / ((k - i).factorial : ℝ) :=
      sum_congr rfl (fun i hi => by rw [ih i (mem_range.1 hi)])
    linarith

lemma Acoef_w' (N : ℕ) : Acoef w' N = if N = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; unfold Acoef w'; simp
  · rw [if_neg hN.ne']
    -- finite differences
    have hfd := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) (Nat.lt_succ_self N)) 0
    rw [fwdDiff_iter_eq_sum_shift, sum_range_succ'] at hfd
    simp only [Pi.zero_apply, zero_add, zsmul_eq_mul, nsmul_eq_mul, mul_one, Nat.cast_zero,
      zero_pow hN.ne', mul_zero, add_zero] at hfd
    unfold Acoef
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hterm : ∀ k ∈ range (N + 1), w' k * (-((k : ℝ) + 1)) ^ (N - k) / ((N - k).factorial : ℝ)
        = (((-1 : ℤ) ^ (N + 1 - (k + 1)) * ((N + 1).choose (k + 1) : ℤ) : ℤ) : ℝ) *
            ((k + 1 : ℕ) : ℝ) ^ N / ((N + 1).factorial : ℝ) := by
      intro k hk
      have hk' := mem_range.1 hk
      have hfac : ((N + 1).choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) * ((N - k).factorial : ℝ)
          = ((N + 1).factorial : ℝ) := by
        have := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ N + 1)
        rw [show N + 1 - (k + 1) = N - k by omega] at this
        exact_mod_cast this
      have e1 : N + 1 - (k + 1) = N - k := by omega
      have hC : ((N + 1).choose (k + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
      unfold w'
      rw [e1]
      push_cast
      rw [neg_pow, show ((k:ℝ) + 1) ^ N = ((k:ℝ) + 1) ^ k * ((k:ℝ) + 1) ^ (N - k) by
        rw [← pow_add]; congr 1; omega]
      rw [← hfac]
      field_simp
    rw [sum_congr rfl hterm, ← sum_div]
    have : ∑ k ∈ range (N + 1), (((-1 : ℤ) ^ (N + 1 - (k + 1)) * ((N + 1).choose (k + 1) : ℤ) : ℤ) : ℝ) *
        ((k + 1 : ℕ) : ℝ) ^ N = 0 := by
      rw [← hfd]
      all_goals (refine sum_congr rfl (fun k _ => ?_); push_cast; ring)
    rw [this, zero_div]

theorem τ'_eq_w' : ∀ k, τ' k = w' k := by
  have hw0 : ∀ k, 0 ≤ w' k := fun k => by unfold w'; positivity
  let d : ℕ → ℝ := fun N => Acoef τ' N - Acoef w' N
  have hAw : ∀ c : ℝ, HasSum (fun N => Acoef w' N * c ^ N) 1 := by
    intro c
    refine hasSum_of_eq (hasSum_ite_eq 0 (1:ℝ)) (fun N => ?_)
    rw [Acoef_w']; split_ifs with h
    · subst h; simp
    · simp
  have hd : ∀ N, d N = 0 := by
    refine coeff_zero d (c0 := 1/16) (by norm_num) ?_ ?_
    · obtain ⟨_, hsum⟩ := rearrange τ' τ'_nonneg τ'_bound (c := 1/16) (by norm_num) le_rfl
      have hw : Summable (fun N => |Acoef w' N| * (1/16 : ℝ) ^ N) := by
        refine (hasSum_ite_eq 0 (1:ℝ)).summable.congr (fun N => ?_)
        rw [Acoef_w']; split_ifs with h
        · subst h; simp
        · simp
      refine Summable.of_nonneg_of_le (fun N => by positivity) (fun N => ?_) (hsum.add hw)
      simp only [d]
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
    · intro c hc hcc
      obtain ⟨hsum, _⟩ := rearrange τ' τ'_nonneg τ'_bound (c := c) hc.le hcc
      rw [(hasSum_τ' hc (by linarith)).tsum_eq] at hsum
      have := hsum.sub (hAw c)
      rw [sub_self] at this
      exact hasSum_of_eq this (fun N => by simp only [d]; ring)
  exact Acoef_inj τ' w' (fun N => by have := hd N; simp only [d] at this; linarith)

/-- the Borel weights -/
noncomputable def bw (c : ℝ) (s : ℕ) : ℝ := Real.exp (-(c * s)) * (c * s) ^ (s - 1) / (s.factorial : ℝ)

theorem u_eq_bw (c : ℝ) (s : ℕ) (hs : 1 ≤ s) : (s:ℝ) * μc c s = bw c s := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have h := τ'_eq_w' k
  unfold τ' w' at h
  unfold μc bw
  rw [show k + 1 - 1 = k by omega, mul_pow]
  have hf : (0:ℝ) < ((k + 1).factorial : ℝ) := by positivity
  have h2 : ((k + 1 : ℕ) : ℝ) * (tcount (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) ^ k := by
    field_simp at h; exact h
  calc ((k + 1 : ℕ) : ℝ) * ((tcount (k + 1) : ℝ) * c ^ k * Real.exp (-(c * ((k + 1 : ℕ) : ℝ))) /
        ((k + 1).factorial : ℝ))
      = (((k + 1 : ℕ) : ℝ) * (tcount (k + 1) : ℝ)) * c ^ k * Real.exp (-(c * ((k + 1 : ℕ) : ℝ))) /
        ((k + 1).factorial : ℝ) := by ring
    _ = _ := by rw [h2]; ring

end Cayley2

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

/-! ## Borel weights: total mass and tails -/

section Borel

lemma bw_nonneg {c : ℝ} (hc : 0 ≤ c) (s : ℕ) : 0 ≤ bw c s := by unfold bw; positivity

lemma bw_succ (c : ℝ) (j : ℕ) :
    bw c (j + 1) = Real.exp (-(c * (j + 1))) * (c * (j + 1)) ^ j / ((j + 1).factorial : ℝ) := by
  unfold bw; push_cast; rfl

/-- mass for `0 < c < 1` -/
lemma bw_hasSum_lt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : HasSum (fun j => bw c (j + 1)) 1 := by
  have h := sum_u_eq_one hc0 hc1
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero] at h
  exact hasSum_of_eq h (fun j => (u_eq_bw c (j + 1) (by omega)).symm)

lemma bw_hasSum_zero : HasSum (fun j => bw 0 (j + 1)) 1 := by
  refine hasSum_of_eq (hasSum_ite_eq 0 (1:ℝ)) (fun j => ?_)
  rw [bw_succ]
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h; simp
  · rw [if_neg h.ne']; simp [zero_pow h.ne']

/-- domination for `c ≥ 1/2` -/
lemma bw_le {c : ℝ} (hc : 1/2 ≤ c) (j : ℕ) :
    bw c (j + 1) ≤ 2 * ((((j + 1 : ℕ) : ℝ) ^ ((3:ℝ)/2))⁻¹) := by
  set s : ℕ := j + 1 with hs
  have hs1 : (1:ℝ) ≤ s := by rw [hs]; push_cast; linarith [(j.cast_nonneg : (0:ℝ) ≤ j)]
  have hs0 : (0:ℝ) < s := by linarith
  have hc0 : 0 < c := by linarith
  have hst := Stirling.le_factorial_stirling s
  -- c e^{-c} ≤ e^{-1}
  have hce : c * Real.exp (-c) ≤ Real.exp (-1) := by
    have := Real.add_one_le_exp (c - 1)
    have h2 : c ≤ Real.exp (c - 1) := by linarith
    calc c * Real.exp (-c) ≤ Real.exp (c - 1) * Real.exp (-c) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
  have hbw : bw c s = (1 / c) * (c * Real.exp (-c)) ^ s * (s:ℝ) ^ (s - 1) / (s.factorial : ℝ) := by
    unfold bw
    rw [show (c * Real.exp (-c)) ^ s = c ^ s * Real.exp (-(c * s)) by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2 <;> ring]
    rw [mul_pow]
    have hc' : c ^ s = c * c ^ (s - 1) := by rw [← pow_succ']; congr 1 <;> omega
    rw [hc']
    field_simp
  rw [hbw]
  have hfac : (0:ℝ) < (s.factorial : ℝ) := by positivity
  calc (1 / c) * (c * Real.exp (-c)) ^ s * (s:ℝ) ^ (s - 1) / (s.factorial : ℝ)
      ≤ 2 * Real.exp (-1) ^ s * (s:ℝ) ^ (s - 1) / (Real.sqrt (2 * Real.pi * s) * ((s:ℝ) / Real.exp 1) ^ s) := by
        have h1 : 1 / c ≤ 2 := by rw [div_le_iff₀ hc0]; linarith
        have h2 : (c * Real.exp (-c)) ^ s ≤ Real.exp (-1) ^ s :=
          pow_le_pow_left₀ (by positivity) hce s
        have hden : 0 < Real.sqrt (2 * Real.pi * s) * ((s:ℝ) / Real.exp 1) ^ s := by positivity
        calc (1 / c) * (c * Real.exp (-c)) ^ s * (s:ℝ) ^ (s - 1) / (s.factorial : ℝ)
            ≤ 2 * Real.exp (-1) ^ s * (s:ℝ) ^ (s - 1) / (s.factorial : ℝ) := by
              gcongr
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hden hst
    _ = 2 * (1 / (s * Real.sqrt (2 * Real.pi * s))) := by
        have hps : (s:ℝ) ^ s = s * s ^ (s - 1) := by rw [← pow_succ']; congr 1 <;> omega
        rw [Real.exp_neg, inv_pow, div_pow, hps]
        have : Real.exp 1 ^ s ≠ 0 := by positivity
        have : (s:ℝ) ^ (s - 1) ≠ 0 := by positivity
        have : Real.sqrt (2 * Real.pi * s) ≠ 0 := by positivity
        field_simp
    _ ≤ 2 * ((((j + 1 : ℕ) : ℝ) ^ ((3:ℝ)/2))⁻¹) := by
        rw [← hs]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [one_div]
        refine inv_anti₀ (by positivity) ?_
        have h3 : (s:ℝ) ^ ((3:ℝ)/2) = s * Real.sqrt s := by
          rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hs0, Real.rpow_one,
            Real.sqrt_eq_rpow]
        rw [h3]
        refine mul_le_mul_of_nonneg_left ?_ hs0.le
        apply Real.sqrt_le_sqrt
        nlinarith [Real.pi_gt_three]

lemma summable_dom : Summable (fun j : ℕ => 2 * ((((j + 1 : ℕ) : ℝ) ^ ((3:ℝ)/2))⁻¹)) := by
  refine Summable.mul_left 2 ?_
  have := (Real.summable_nat_rpow_inv (p := (3:ℝ)/2)).2 (by norm_num)
  exact (summable_nat_add_iff 1).2 this

/-- the total mass function -/
noncomputable def Tm (c : ℝ) : ℝ := ∑' j, bw c (j + 1)

lemma Tm_eq_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : HasSum (fun j => bw c (j + 1)) 1 := by
  rcases eq_or_lt_of_le hc0 with h0 | hpos
  · subst h0; exact bw_hasSum_zero
  rcases eq_or_lt_of_le hc1 with h1 | hlt
  · -- c = 1 by continuity
    subst h1
    have hcont : ContinuousOn Tm (Set.Icc (1/2) 1) := by
      refine continuousOn_tsum (fun j => ?_) summable_dom (fun j c hc => ?_)
      · unfold bw; fun_prop
      · rw [Real.norm_eq_abs, abs_of_nonneg (bw_nonneg (by linarith [hc.1]) _)]
        exact bw_le hc.1 j
    have hT1 : Tm 1 = 1 := by
      have hw := (hcont 1 ⟨by norm_num, le_rfl⟩).mono
        (Set.Ico_subset_Icc_self : Set.Ico (1/2 : ℝ) 1 ⊆ Set.Icc (1/2) 1)
      have h1 : Tendsto Tm (𝓝[Set.Ico (1/2) 1] 1) (𝓝 (Tm 1)) := hw.tendsto
      have h2 : Tendsto Tm (𝓝[Set.Ico (1/2) 1] 1) (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with c hc
        exact ((bw_hasSum_lt (by linarith [hc.1]) hc.2).tsum_eq).symm
      haveI : (𝓝[Set.Ico (1/2 : ℝ) 1] 1).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT (by norm_num)]; infer_instance
      exact tendsto_nhds_unique h1 h2
    have hs : Summable (fun j => bw 1 (j + 1)) :=
      Summable.of_nonneg_of_le (fun j => bw_nonneg (by norm_num) _) (fun j => bw_le (by norm_num) j)
        summable_dom
    have := hs.hasSum
    unfold Tm at hT1
    rwa [hT1] at this
  · exact bw_hasSum_lt hpos hlt

/-- supercritical: mass strictly below one -/
lemma Tm_lt_one {c : ℝ} (hc : 1 < c) : ∃ T : ℝ, T < 1 ∧ HasSum (fun j => bw c (j + 1)) T := by
  have hc0 : 0 < c := by linarith
  set y := c * Real.exp (-c) with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y < Real.exp (-1) := by
    have := Real.add_one_lt_exp (by linarith : c - 1 ≠ 0)
    calc y = c * Real.exp (-c) := rfl
      _ < Real.exp (c - 1) * Real.exp (-c) := mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
  have hcontf : ContinuousOn (fun x : ℝ => x * Real.exp (-x)) (Set.Icc 0 1) := by fun_prop
  obtain ⟨c', ⟨hc'0, hc'1⟩, hc'y⟩ := intermediate_value_Icc (zero_le_one) hcontf
    ⟨by simp; exact hy0.le, by simp; exact hy1.le⟩
  have hc'pos : 0 < c' := by
    rcases eq_or_lt_of_le hc'0 with h | h
    · subst h; simp at hc'y; linarith
    · exact h
  have hc'lt : c' < 1 := by
    rcases eq_or_lt_of_le hc'1 with h | h
    · subst h; simp at hc'y; linarith
    · exact h
  refine ⟨c' / c, (div_lt_one hc0).2 (by linarith), ?_⟩
  have hb := (bw_hasSum_lt hc'pos hc'lt).mul_left (c' / c)
  rw [mul_one] at hb
  refine hasSum_of_eq hb (fun j => ?_)
  -- bw c s = (1/c) (c e^{-c})^s s^{s-1}/s!
  have key : ∀ x : ℝ, 0 < x → bw x (j + 1) =
      (1 / x) * (x * Real.exp (-x)) ^ (j + 1) * ((j + 1 : ℕ) : ℝ) ^ j / ((j + 1).factorial : ℝ) := by
    intro x hx
    unfold bw
    rw [show (x * Real.exp (-x)) ^ (j + 1) = x ^ (j + 1) * Real.exp (-(x * ((j + 1 : ℕ) : ℝ))) by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring]
    rw [show j + 1 - 1 = j by omega, mul_pow, pow_succ x]
    field_simp
  rw [key c hc0, key c' hc'pos, ← hy]
  simp only at hc'y
  rw [hc'y]
  field_simp

/-- the tail as in the statement -/
lemma ftt_eq {c T : ℝ} (h : HasSum (fun j => bw c (j + 1)) T) (k : ℕ) (hk : 1 ≤ k) :
    finiteTreeTail c k = T - ∑ s ∈ range k, (s:ℝ) * μc c s := by
  classical
  have hfin : HasSum (fun j => if j + 1 < k then bw c (j + 1) else 0)
      (∑ j ∈ range (k - 1), bw c (j + 1)) := by
    have : HasSum (fun j => if j + 1 < k then bw c (j + 1) else 0)
        (∑ j ∈ range (k - 1), (if j + 1 < k then bw c (j + 1) else 0)) :=
      hasSum_sum_of_ne_finset_zero (fun j hj => by rw [mem_range] at hj; rw [if_neg (by omega)])
    rw [show ∑ j ∈ range (k - 1), bw c (j + 1)
        = ∑ j ∈ range (k - 1), (if j + 1 < k then bw c (j + 1) else 0) from
      sum_congr rfl (fun j hj => by rw [mem_range] at hj; rw [if_pos (by omega)])]
    exact this
  have hdiff := h.sub hfin
  have htail : HasSum (fun j => if k ≤ j + 1 then bw c (j + 1) else 0)
      (T - ∑ j ∈ range (k - 1), bw c (j + 1)) := by
    refine hasSum_of_eq hdiff (fun j => ?_)
    split_ifs with h1 h2 h2
    · exfalso; omega
    · ring
    · ring
    · exfalso; omega
  have hpart : ∑ s ∈ range k, (s:ℝ) * μc c s = ∑ j ∈ range (k - 1), bw c (j + 1) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [sum_range_succ', Nat.cast_zero, zero_mul, add_zero, show k' + 1 - 1 = k' by omega]
    refine sum_congr rfl (fun j _ => ?_)
    rw [u_eq_bw c (j + 1) (by omega)]
  rw [hpart, ← htail.tsum_eq]
  unfold finiteTreeTail
  congr 1; ext j
  split_ifs
  · rw [bw_succ]
  · rfl

lemma ftt_tendsto_zero {c T : ℝ} (h : HasSum (fun j => bw c (j + 1)) T) :
    Tendsto (fun k => finiteTreeTail c k) atTop (𝓝 0) := by
  have hu : HasSum (fun s : ℕ => (s:ℝ) * μc c s) T := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    exact hasSum_of_eq h (fun j => u_eq_bw c (j + 1) (by omega))
  have hlim := hu.tendsto_sum_nat
  have : Tendsto (fun k => T - ∑ s ∈ range k, (s:ℝ) * μc c s) atTop (𝓝 (T - T)) :=
    tendsto_const_nhds.sub hlim
  rw [sub_self] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (ftt_eq h k hk).symm

lemma ftt_nonneg {c : ℝ} (hc : 0 ≤ c) (k : ℕ) : 0 ≤ finiteTreeTail c k := by
  unfold finiteTreeTail
  refine tsum_nonneg (fun j => ?_)
  split_ifs
  · positivity
  · exact le_rfl

end Borel

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

section Assembly1
variable {n : ℕ}

noncomputable def Lmax (G : Edges n) : ℕ := univ.sup (fun v => (comp G v).card)

lemma comp_card_le_Lmax (G : Edges n) (v : Fin n) : (comp G v).card ≤ Lmax G :=
  le_sup (f := fun v => (comp G v).card) (mem_univ v)

lemma exists_Lmax (G : Edges n) (hn : 0 < n) : ∃ v, (comp G v).card = Lmax G := by
  obtain ⟨v, _, hv⟩ := exists_mem_eq_sup (univ : Finset (Fin n)) ⟨⟨0, hn⟩, mem_univ _⟩
    (fun v => (comp G v).card)
  exact ⟨v, hv.symm⟩

lemma Lmax_le_Bcount (G : Edges n) {K : ℕ} (hK : K ≤ Lmax G) : Lmax G ≤ Bcount K G := by
  classical
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; unfold Lmax; simp
  obtain ⟨v, hv⟩ := exists_Lmax G hn
  unfold Bcount
  rw [← hv]
  refine card_le_card (fun w hw => ?_)
  rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  rw [comp_eq_of_mem hw, hv]; exact hK

lemma Bcount_eq_zero (G : Edges n) {K : ℕ} (hK : Lmax G < K) : Bcount K G = 0 := by
  classical
  unfold Bcount
  rw [card_eq_zero, filter_eq_empty_iff]
  intro v _ h
  have := comp_card_le_Lmax G v; omega

lemma Bcount_anti (G : Edges n) {k k' : ℕ} (h : k ≤ k') : Bcount k' G ≤ Bcount k G := by
  classical
  unfold Bcount
  refine card_le_card (fun v hv => ?_)
  simp only [mem_filter, mem_univ, true_and] at hv ⊢; omega

lemma oc_eq (G : Edges n) (k : ℕ) :
    (outsideCount G k : ℝ) = (Bcount k G : ℝ) - (if k ≤ Lmax G then (Lmax G : ℝ) else 0) := by
  classical
  have h1 : ∀ inst : DecidablePred (fun v => k ≤ componentSize G v),
      (@Finset.filter _ (fun v => k ≤ componentSize G v) inst univ).card = Bcount k G := by
    intro inst; unfold Bcount; congr 1; ext v
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [mem_univ, true_and, componentSize_eq]
  unfold outsideCount
  dsimp only
  rw [h1]
  have hL : univ.sup (componentSize G) = Lmax G := rfl
  rw [hL]
  split_ifs with hk
  · rw [Nat.cast_sub (Lmax_le_Bcount G hk)]
  · simp

lemma oc_anti (G : Edges n) {k k' : ℕ} (h : k ≤ k') :
    (outsideCount G k' : ℝ) ≤ (outsideCount G k : ℝ) := by
  rw [oc_eq, oc_eq]
  by_cases h' : k' ≤ Lmax G
  · rw [if_pos h', if_pos (le_trans h h')]
    have := Bcount_anti G h
    have : (Bcount k' G : ℝ) ≤ Bcount k G := by exact_mod_cast this
    linarith
  · rw [if_neg h', Bcount_eq_zero G (by omega)]
    have := oc_eq G k
    have h0 : (0:ℝ) ≤ outsideCount G k := by positivity
    rw [this] at h0
    simpa using h0

lemma CIP_congr_ev {m : ℕ → ℕ} {X Y : ∀ n : ℕ, Edges n → ℝ} {a b : ℝ}
    (h : ∀ᶠ n in atTop, ∀ G ∈ Ω n (m n), X n G = Y n G) (hab : a = b) (hY : CIP m Y b) :
    CIP m X a := by
  intro ε hε
  refine (hY ε hε).congr' ?_
  filter_upwards [h] with k hk
  refine probability_congr (fun G hG => ?_)
  rw [hk G hG, hab]

lemma CIP_of_bound {m : ℕ → ℕ} {X Y Z : ∀ n : ℕ, Edges n → ℝ} {a b : ℝ}
    (h : ∀ n, ∀ G ∈ Ω n (m n), |X n G - a| ≤ |Y n G - b| + Z n G)
    (hY : CIP m Y b) (hZ : CIP m Z 0) : CIP m X a := by
  intro ε hε
  have h1 := hY (ε/2) (by linarith)
  have h2 := hZ (ε/2) (by linarith)
  have h12 := h1.add h2
  rw [add_zero] at h12
  refine tendsto_zero_of_le (fun k => probability_nonneg _ _ _)
    (Eventually.of_forall (fun k => ?_)) h12
  calc probability k (m k) (fun G => ε ≤ |X k G - a|)
      ≤ probability k (m k) (fun G => ε/2 ≤ |Y k G - b| ∨ ε/2 ≤ |Z k G - 0|) :=
        probability_mono (fun G hG hx => by
          by_contra hc
          push Not at hc
          have := h k G hG
          have hz : Z k G ≤ |Z k G - 0| := by rw [sub_zero]; exact le_abs_self _
          linarith [hc.1, hc.2])
    _ ≤ _ := probability_or_le _ _ _

/-- vertices in components of size at least `K`, normalised -/
lemma Bcount_CIP {m : ℕ → ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hm : Tendsto (fun n => 2 * (m n : ℝ) / n) atTop (𝓝 c)) (hmN : ∀ n, m n ≤ n.choose 2)
    (K : ℕ) (hK : 1 ≤ K) :
    CIP m (fun n G => (Bcount K G : ℝ) / n) (finiteTreeTail c K) := by
  have hsum : CIP m (fun n G => ∑ s ∈ range K, (Ncount s G : ℝ) / n)
      (∑ s ∈ range K, (s:ℝ) * μc c s) := by
    refine CIP_sum _ (fun s _ => ?_)
    rcases Nat.eq_zero_or_pos s with h0 | hs
    · subst h0
      refine CIP_congr (fun k G _ => by rw [Ncount_zero]; simp) (by simp)
        (CIP_of_tendsto_const (a := fun _ => (0:ℝ)) tendsto_const_nhds)
    · exact F1 hc0 hm hmN s hs
  have h1 := CIP_add (CIP_of_tendsto_const (m := m) (a := fun _ => (1:ℝ)) tendsto_const_nhds)
    (CIP_smul (-1) hsum)
  refine CIP_congr_ev ?_ ?_ h1
  · filter_upwards [eventually_gt_atTop 0] with k hk G _
    have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have := partition G K
    rw [← sum_div]
    field_simp
    linarith
  · rw [ftt_eq (Tm_eq_one hc0 hc1) K hK]; ring

lemma L_CIP {m : ℕ → ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hm : Tendsto (fun n => 2 * (m n : ℝ) / n) atTop (𝓝 c)) (hmN : ∀ n, m n ≤ n.choose 2) :
    CIP m (fun n G => (Lmax G : ℝ) / n) 0 := by
  intro ε hε
  have hftt := ftt_tendsto_zero (Tm_eq_one hc0 hc1)
  obtain ⟨K, hK1, hKs⟩ : ∃ K, 1 ≤ K ∧ finiteTreeTail c K < ε / 2 := by
    have := (hftt.eventually (eventually_lt_nhds (half_pos hε))).and (eventually_ge_atTop 1)
    obtain ⟨K, hK⟩ := this.exists
    exact ⟨K, hK.2, hK.1⟩
  have hB := Bcount_CIP hc0 hc1 hm hmN K hK1 (ε / 2) (half_pos hε)
  refine tendsto_zero_of_le (fun k => probability_nonneg _ _ _) ?_ hB
  have hbig : ∀ᶠ k : ℕ in atTop, (K : ℝ) / ε < k :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hbig, eventually_gt_atTop 0] with k hk hk0
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  refine probability_mono (fun G _ h => ?_)
  rw [sub_zero, abs_of_nonneg (by positivity)] at h
  rw [le_div_iff₀ hk'] at h
  rw [div_lt_iff₀ hε] at hk
  have hKL : K ≤ Lmax G := by
    have : (K:ℝ) < Lmax G := by linarith
    exact_mod_cast this.le
  have hLB := Lmax_le_Bcount G hKL
  have hLB' : (Lmax G : ℝ) ≤ Bcount K G := by exact_mod_cast hLB
  have : ε ≤ (Bcount K G : ℝ) / k := by rw [le_div_iff₀ hk']; linarith
  have hf0 := ftt_nonneg hc0 K
  rw [abs_of_nonneg (by linarith)]
  linarith

theorem part_a_le1 {m : ℕ → ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hm : Tendsto (fun n => 2 * (m n : ℝ) / n) atTop (𝓝 c)) (hmN : ∀ n, m n ≤ n.choose 2)
    (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => probability n (m n) fun G =>
      ε < |(outsideCount G k : ℝ) / (n : ℝ) - finiteTreeTail c k|) atTop (𝓝 0) := by
  have hX : CIP m (fun n G => (outsideCount G k : ℝ) / n) (finiteTreeTail c k) := by
    refine CIP_of_bound (Y := fun n G => (Bcount k G : ℝ) / n) (Z := fun n G => (Lmax G : ℝ) / n)
      (b := finiteTreeTail c k) (fun n G _ => ?_) (Bcount_CIP hc0 hc1 hm hmN k hk)
      (L_CIP hc0 hc1 hm hmN)
    rw [oc_eq]
    have h0 : (0:ℝ) ≤ (if k ≤ Lmax G then (Lmax G : ℝ) else 0) := by split_ifs <;> positivity
    have h1 : (if k ≤ Lmax G then (Lmax G : ℝ) else 0) ≤ Lmax G := by split_ifs <;> simp
    have e : ((Bcount k G : ℝ) - (if k ≤ Lmax G then (Lmax G : ℝ) else 0)) / n - finiteTreeTail c k
        = ((Bcount k G : ℝ) / n - finiteTreeTail c k) - (if k ≤ Lmax G then (Lmax G : ℝ) else 0) / n := by
      ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (div_nonneg h0 (by positivity))]
    gcongr
  refine tendsto_zero_of_le (fun j => probability_nonneg _ _ _)
    (Eventually.of_forall (fun j => probability_mono (fun G _ h => le_of_lt h))) (hX ε hε)

theorem part_b_of_a {m : ℕ → ℕ} {c T : ℝ} (hT : HasSum (fun j => bw c (j + 1)) T)
    (ha : ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => probability n (m n) fun G =>
        ε < |(outsideCount G k : ℝ) / (n : ℝ) - finiteTreeTail c k|) atTop (𝓝 0))
    (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => probability n (m n) fun G => ε < (outsideCount G (f n) : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
  have hftt := ftt_tendsto_zero hT
  obtain ⟨K, hK1, hKs⟩ : ∃ K, 1 ≤ K ∧ finiteTreeTail c K < ε / 2 := by
    have := (hftt.eventually (eventually_lt_nhds (half_pos hε))).and (eventually_ge_atTop 1)
    obtain ⟨K, hK⟩ := this.exists
    exact ⟨K, hK.2, hK.1⟩
  have h := ha K hK1 (ε / 2) (half_pos hε)
  refine tendsto_zero_of_le (fun j => probability_nonneg _ _ _) ?_ h
  filter_upwards [hf.eventually (eventually_ge_atTop K)] with k hk
  refine probability_mono (fun G _ hG => ?_)
  have hmono : (outsideCount G (f k) : ℝ) / k ≤ (outsideCount G K : ℝ) / k :=
    div_le_div_of_nonneg_right (oc_anti G hk) (by positivity)
  rw [lt_abs]; left; linarith

end Assembly1

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

/-! ## Supercritical regime: no middle components -/

section Super
variable {n : ℕ}

def cutS (S : Finset (Fin n)) : Edges n := touch S \ pairsIn S

lemma choose_two_add (a b : ℕ) : (a + b).choose 2 = a.choose 2 + a * b + b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by ring, Nat.choose_succ_succ', ih, Nat.choose_one_right,
      Nat.choose_succ_succ', Nat.choose_one_right]
    ring

lemma card_cutS (S : Finset (Fin n)) : (cutS S).card = S.card * (n - S.card) := by
  unfold cutS
  rw [card_sdiff_of_subset (pairsIn_subset_touch S), card_touch, card_pairsIn]
  have hs : S.card ≤ n := by simpa using card_le_univ S
  have h := choose_two_add S.card (n - S.card)
  rw [Nat.add_sub_cancel' hs] at h
  omega

lemma tcount_eq (s : ℕ) (hs : 1 ≤ s) : (s:ℝ) * (tcount s : ℝ) = (s:ℝ) ^ (s - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have h := τ'_eq_w' k
  unfold τ' w' at h
  rw [show k + 1 - 1 = k by omega]
  have hf : (0:ℝ) < ((k + 1).factorial : ℝ) := by positivity
  field_simp at h; exact h

def compS (G : Edges n) (S : Finset (Fin n)) : Prop := ∃ v ∈ S, comp G v = S

lemma prob_compS_le (m : ℕ) (S : Finset (Fin n)) :
    probability n m (fun G => compS G S) ≤
      (tcount S.card : ℝ) * ρ (n.choose 2) m (S.card * (n - S.card) + (S.card - 1)) (S.card - 1) := by
  classical
  calc probability n m (fun G => compS G S)
      ≤ probability n m (fun G => ∃ T ∈ treesOn S, G ∩ (cutS S ∪ T) = T) := by
        refine probability_mono (fun G hG h => ?_)
        obtain ⟨v, hv, hcv⟩ := h
        have hGa := subset_of_mem_Ω hG
        have hcl := comp_closed hGa v
        have hconn := comp_conn hGa v
        rw [hcv] at hcl hconn
        obtain ⟨T, hTE, hT⟩ := exists_tree_sub hcl hv hconn
        refine ⟨T, mem_treesOn.2 hT, ?_⟩
        rw [inter_union_distrib_left, inter_eq_right.2 (hTE.trans inter_subset_left)]
        have : G ∩ cutS S = ∅ := by
          ext e
          simp only [mem_inter, cutS, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
          intro heG het hnp
          exact hnp (hcl (mem_inter.2 ⟨heG, het⟩))
        rw [this, empty_union]
    _ ≤ ∑ T ∈ treesOn S, probability n m (fun G => G ∩ (cutS S ∪ T) = T) :=
        probability_exists_le m _ _
    _ = ∑ T ∈ treesOn S, ρ (n.choose 2) m (S.card * (n - S.card) + (S.card - 1)) (S.card - 1) := by
        refine sum_congr rfl (fun T hT => ?_)
        have hTS := (mem_treesOn.1 hT).1
        have hdis : Disjoint (cutS S) T := by
          rw [disjoint_left]; intro e he1 he2
          exact (Finset.mem_sdiff.1 he1).2 (hTS he2)
        have hX : cutS S ∪ T ⊆ available n := union_subset
          (fun e he => touch_subset S (Finset.mem_sdiff.1 he).1) (hTS.trans (pairsIn_subset S))
        rw [prob_pattern hX subset_union_right,
          card_union_of_disjoint hdis, card_cutS, card_of_mem_treesOn hT]
    _ = _ := by rw [sum_const, card_treesOn, nsmul_eq_mul]

lemma ρ_cut_le (N m a j : ℕ) (hjm : j ≤ m) (hN : a + j < N) (ham : a + m ≤ N) (hmN : m ≤ N) :
    ρ N m (a + j) j ≤ ((m:ℝ) / N) ^ j * Real.exp (-((a:ℝ) * ((m:ℝ) - j) / N)) := by
  rw [ρ_eq_q N m (a + j) j hjm (by omega) hmN (by omega)]
  have hb := q2_bounds (N := N) (m := m) (a := a + j) (j := j) hjm (by omega) hN (by omega)
  rw [show a + j - j = a by omega] at hb
  push_cast at hb
  have hNj : (0:ℝ) < (N:ℝ) - j := by
    have : (j:ℝ) < N := by exact_mod_cast (by omega : j < N)
    linarith
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hmj : (0:ℝ) ≤ (m:ℝ) - j := by
    have : (j:ℝ) ≤ m := by exact_mod_cast hjm
    linarith
  have hq2 : q2 N m (a + j) j ≤ Real.exp (-((a:ℝ) * ((m:ℝ) - j) / N)) := by
    refine hb.2.trans ?_
    have hx : ((m:ℝ) - j) / N ≤ ((m:ℝ) - j) / ((N:ℝ) - j) :=
      div_le_div_of_nonneg_left hmj hNj (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
    calc (1 - ((m:ℝ) - j) / ((N:ℝ) - j)) ^ a ≤ (1 - ((m:ℝ) - j) / N) ^ a := by
          refine pow_le_pow_left₀ ?_ (by linarith) a
          have : ((m:ℝ) - j) / ((N:ℝ) - j) ≤ 1 := by
            rw [div_le_one hNj]
            have : (m:ℝ) ≤ N := by exact_mod_cast hmN
            linarith
          linarith
      _ ≤ Real.exp (-(((m:ℝ) - j) / N)) ^ a :=
          pow_le_pow_left₀ (by
            have : ((m:ℝ) - j) / N ≤ 1 := by
              rw [div_le_one hN0]
              have : (m:ℝ) ≤ N := by exact_mod_cast hmN
              linarith
            linarith) (by have := Real.add_one_le_exp (-(((m:ℝ) - j) / N)); linarith) a
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hq20 : 0 ≤ q2 N m (a + j) j := by
    refine le_trans ?_ hb.1
    refine pow_nonneg ?_ a
    have h1 : ((a + j : ℕ) : ℝ) < N := by exact_mod_cast hN
    have h2 : ((a + m : ℕ) : ℝ) ≤ N := by exact_mod_cast ham
    push_cast at h1 h2
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  calc q1 N m j * q2 N m (a + j) j ≤ ((m:ℝ) / N) ^ j * q2 N m (a + j) j :=
        mul_le_mul_of_nonneg_right (q1_le hmN hjm) hq20
    _ ≤ _ := mul_le_mul_of_nonneg_left hq2 (by positivity)

/-- the log-gap function -/
noncomputable def Lg (c : ℝ) : ℝ := Real.log c + 1 - c

lemma Lg_neg {c : ℝ} (hc : 1 < c) : Lg c < 0 := by
  unfold Lg
  have := Real.log_lt_sub_one_of_pos (by linarith : 0 < c) (by linarith : c ≠ 1)
  linarith

/-- the basic first-moment estimate in the supercritical regime -/
lemma key_bound {c : ℝ} (hc : 1 < c) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1/4 ∧ ∀ m : ℕ → ℕ, Tendsto (fun n => 2 * (m n : ℝ) / n) atTop (𝓝 c) →
      (∀ n, m n ≤ n.choose 2) → ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 1 ≤ s → (s:ℝ) ≤ β * n →
        (n.choose s : ℝ) * (tcount s : ℝ) *
          ρ (n.choose 2) (m n) (s * (n - s) + (s - 1)) (s - 1) ≤ n * Real.exp (Lg c / 4) ^ s := by
  have hL := Lg_neg hc
  set β := min (1/4 : ℝ) (-Lg c / (4 * (c + 4))) with hβ
  have hβ0 : 0 < β := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  refine ⟨β, hβ0, min_le_left _ _, fun m hm hmN => ?_⟩
  -- γ = 2m/(n-1)
  have hγ : Tendsto (fun n : ℕ => 2 * (m n : ℝ) / ((n:ℝ) - 1)) atTop (𝓝 c) := by
    have h1 : Tendsto (fun n : ℕ => (n:ℝ) / ((n:ℝ) - 1)) atTop (𝓝 1) := by
      have := tendsto_natCast_div_add_atTop (𝕜 := ℝ) (-1 : ℝ)
      refine this.congr (fun n => by ring_nf)
    have := hm.mul h1
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with k hk
    have hk1 : (1:ℝ) < k := by exact_mod_cast hk
    field_simp
  have hLc : ContinuousAt Lg c := by
    unfold Lg
    exact ((Real.continuousAt_log (by linarith)).add continuousAt_const).sub continuousAt_id
  have hLγ := (hLc.tendsto.comp hγ).eventually (eventually_lt_nhds (by linarith : Lg c < Lg c / 2))
  have hγ1 := hγ.eventually (eventually_gt_nhds hc)
  have hγ2 := hγ.eventually (eventually_lt_nhds (lt_add_one c))
  have hbig : ∀ᶠ n : ℕ in atTop, (4 * c + 16 : ℝ) ≤ n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hLγ, hγ1, hγ2, hbig, eventually_gt_atTop 3] with k hLk hk1 hk2 hk3 hk4
  intro s hs1 hsβ
  set γ := 2 * (m k : ℝ) / ((k:ℝ) - 1) with hγdef
  have hkR : (3:ℝ) < k := by exact_mod_cast hk4
  have hk1' : (0:ℝ) < (k:ℝ) - 1 := by linarith
  have hmk : (m k : ℝ) = γ * ((k:ℝ) - 1) / 2 := by rw [hγdef]; field_simp
  have hβ4 : β ≤ 1/4 := min_le_left _ _
  have hk0 : (0:ℝ) < k := by linarith
  have hβk : β * k ≤ k / 4 := by
    have := mul_le_mul_of_nonneg_right hβ4 hk0.le; linarith
  have hsk : (s:ℝ) ≤ k / 4 := le_trans hsβ hβk
  have hNk : ((k.choose 2 : ℕ) : ℝ) = k * ((k:ℝ) - 1) / 2 := Nat.cast_choose_two ℝ k
  have hγk : (k:ℝ) - 1 ≤ γ * ((k:ℝ) - 1) := by
    have := mul_le_mul_of_nonneg_right hk1.le hk1'.le; linarith
  have hγk2 : γ * ((k:ℝ) - 1) ≤ (c + 1) * k := by
    have h1 := mul_le_mul_of_nonneg_right hk2.le hk1'.le
    have h2 : (c + 1) * ((k:ℝ) - 1) ≤ (c + 1) * k := by nlinarith
    linarith
  -- side conditions
  have hsm : s - 1 ≤ m k := by
    have : (s:ℝ) ≤ m k := by rw [hmk]; linarith
    have : s ≤ m k := by exact_mod_cast this
    omega
  have hsn : s ≤ k := by
    have : (s:ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hcast1 : ((s * (k - s) : ℕ) : ℝ) = s * ((k:ℝ) - s) := by
    push_cast [Nat.cast_sub hsn]; ring
  have hs0 : (0:ℝ) ≤ s := by positivity
  have hsks : (s:ℝ) * ((k:ℝ) - s) ≤ k * k / 4 := by
    have h1 : (s:ℝ) * ((k:ℝ) - s) ≤ s * k := by nlinarith
    have h2 : (s:ℝ) * k ≤ k / 4 * k := mul_le_mul_of_nonneg_right hsk hk0.le
    linarith
  have hA : s * (k - s) + (s - 1) < k.choose 2 := by
    have : ((s * (k - s) + (s - 1) : ℕ) : ℝ) < ((k.choose 2 : ℕ) : ℝ) := by
      rw [hNk]; push_cast [Nat.cast_sub hsn, Nat.cast_sub hs1]
      have h3 : (3:ℝ) * k < k * k := by nlinarith
      linarith
    exact_mod_cast this
  have hAm : s * (k - s) + m k ≤ k.choose 2 := by
    have : ((s * (k - s) + m k : ℕ) : ℝ) ≤ ((k.choose 2 : ℕ) : ℝ) := by
      rw [hNk]; push_cast [Nat.cast_sub hsn]
      rw [hmk]
      have h4 : (k:ℝ) * (2 * c + 4) ≤ k * ((k:ℝ) - 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hk0.le
      linarith
    exact_mod_cast this
  have hρ := ρ_cut_le (k.choose 2) (m k) (s * (k - s)) (s - 1) hsm hA hAm (hmN k)
  -- tcount and binomial
  have ht : (tcount s : ℝ) ≤ (s:ℝ) ^ s := by
    have h := tcount_eq s hs1
    have hs0 : (0:ℝ) < s := by exact_mod_cast hs1
    have : (s:ℝ) * (tcount s : ℝ) ≤ s * (s:ℝ) ^ s := by
      rw [h]
      calc (s:ℝ) ^ (s - 1) ≤ (s:ℝ) ^ s := pow_le_pow_right₀ (by exact_mod_cast hs1) (by omega)
        _ ≤ s * (s:ℝ) ^ s := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hs1)
    exact le_of_mul_le_mul_left this hs0
  have hch : (k.choose s : ℝ) * (tcount s : ℝ) ≤ (k:ℝ) ^ s * Real.exp s := by
    have h1 := Nat.choose_le_pow_div (α := ℝ) s k
    have h2 := Real.pow_div_factorial_le_exp (x := (s:ℝ)) (by positivity) s
    calc (k.choose s : ℝ) * (tcount s : ℝ) ≤ ((k:ℝ) ^ s / s.factorial) * (s:ℝ) ^ s :=
          mul_le_mul h1 ht (by positivity) (by positivity)
      _ = (k:ℝ) ^ s * ((s:ℝ) ^ s / s.factorial) := by ring
      _ ≤ (k:ℝ) ^ s * Real.exp s := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hγ1' : 1 < γ := by linarith
  have hk0 : (0:ℝ) < k := by linarith
  have hmN' : (m k : ℝ) / (k.choose 2 : ℝ) = γ / k := by rw [hNk, hmk]; field_simp
  have e1 : (k:ℝ) ^ s * ((m k : ℝ) / (k.choose 2 : ℝ)) ^ (s - 1) = k * γ ^ (s - 1) := by
    rw [hmN', div_pow, show (k:ℝ) ^ s = k * k ^ (s - 1) by rw [← pow_succ']; congr 1; omega]
    have : (k:ℝ) ^ (s - 1) ≠ 0 := by positivity
    field_simp
  set θ := (1 - β) * (γ - 3 * β) with hθdef
  have hs1R : (1:ℝ) ≤ s := by exact_mod_cast hs1
  have hcs1 : ((s - 1 : ℕ) : ℝ) = (s:ℝ) - 1 := by rw [Nat.cast_sub hs1]; simp
  have hE : (s:ℝ) * θ ≤ ((s * (k - s) : ℕ) : ℝ) * ((m k : ℝ) - ((s - 1 : ℕ) : ℝ)) /
      (k.choose 2 : ℝ) := by
    rw [hcast1, hcs1, hNk, hmk]
    have h1 : (1 - β) * k ≤ k - s := by linarith
    have h2 : γ * (k - 1) / 2 - β * k ≤ γ * ((k:ℝ) - 1) / 2 - (s - 1) := by linarith
    have h3 : 0 ≤ γ * (k - 1) / 2 - β * k := by linarith
    have h4 : (1 - β) * k * (γ * (k - 1) / 2 - β * k) ≤ (k - s) * (γ * ((k:ℝ) - 1) / 2 - (s - 1)) :=
      mul_le_mul h1 h2 h3 (by linarith)
    have hN0 : (0:ℝ) < k * ((k:ℝ) - 1) / 2 := by positivity
    have h5 : θ ≤ (1 - β) * k * (γ * (k - 1) / 2 - β * k) / (k * ((k:ℝ) - 1) / 2) := by
      rw [le_div_iff₀ hN0, hθdef]
      have e : (1 - β) * k * (γ * (k - 1) / 2 - β * k) -
          (1 - β) * (γ - 3 * β) * (k * ((k:ℝ) - 1) / 2) = (1 - β) * k * β * (k - 3) / 2 := by ring
      have hnn : 0 ≤ (1 - β) * k * β * (k - 3) / 2 := by
        have : 0 ≤ 1 - β := by linarith
        have : (0:ℝ) ≤ k - 3 := by linarith
        positivity
      linarith
    have h6 : θ ≤ (k - s) * (γ * ((k:ℝ) - 1) / 2 - (s - 1)) / (k * ((k:ℝ) - 1) / 2) :=
      h5.trans (div_le_div_of_nonneg_right h4 hN0.le)
    have : (s:ℝ) * ((k - s) * (γ * ((k:ℝ) - 1) / 2 - (s - 1)) / (k * ((k:ℝ) - 1) / 2))
        = (s:ℝ) * ((k:ℝ) - s) * (γ * ((k:ℝ) - 1) / 2 - ((s:ℝ) - 1)) / (k * ((k:ℝ) - 1) / 2) := by
      ring
    rw [← this]
    exact mul_le_mul_of_nonneg_left h6 (by linarith)
  have hθ : Real.exp 1 * γ * Real.exp (-θ) ≤ Real.exp (Lg c / 4) := by
    have hγpos : 0 < γ := by linarith
    rw [show Real.exp 1 * γ * Real.exp (-θ) = Real.exp (1 + Real.log γ - θ) by
      rw [Real.exp_sub, Real.exp_add, Real.exp_log hγpos, Real.exp_neg]; field_simp]
    refine Real.exp_le_exp.2 ?_
    have hLk' : Lg γ < Lg c / 2 := hLk
    have hβ2 : β ≤ -Lg c / (4 * (c + 4)) := min_le_right _ _
    have hβ3 : β * (c + 4) ≤ -Lg c / 4 := by
      rw [le_div_iff₀ (by linarith : (0:ℝ) < 4 * (c + 4))] at hβ2
      linarith
    have : β * (γ + 3) ≤ β * (c + 4) := mul_le_mul_of_nonneg_left (by linarith) hβ0.le
    have e : 1 + Real.log γ - (1 - β) * (γ - 3 * β) = (Real.log γ + 1 - γ) + β * (γ + 3) - 3 * β ^ 2 := by
      ring
    rw [hθdef, e, show Real.log γ + 1 - γ = Lg γ from rfl]
    have : 0 ≤ 3 * β ^ 2 := by positivity
    linarith
  calc (k.choose s : ℝ) * (tcount s : ℝ) * ρ (k.choose 2) (m k) (s * (k - s) + (s - 1)) (s - 1)
      ≤ ((k:ℝ) ^ s * Real.exp s) * (((m k : ℝ) / (k.choose 2 : ℝ)) ^ (s - 1) *
          Real.exp (-(((s * (k - s) : ℕ) : ℝ) * ((m k : ℝ) - ((s - 1 : ℕ) : ℝ)) / (k.choose 2 : ℝ)))) :=
        mul_le_mul hch hρ (ρ_nonneg _ _ _ _) (by positivity)
    _ = k * γ ^ (s - 1) * Real.exp s *
          Real.exp (-(((s * (k - s) : ℕ) : ℝ) * ((m k : ℝ) - ((s - 1 : ℕ) : ℝ)) / (k.choose 2 : ℝ))) := by
        rw [← e1]; ring
    _ ≤ k * γ ^ s * Real.exp s * Real.exp (-((s:ℝ) * θ)) := by
        have h1 : γ ^ (s - 1) ≤ γ ^ s := pow_le_pow_right₀ hγ1'.le (by omega)
        have h2 : Real.exp (-(((s * (k - s) : ℕ) : ℝ) * ((m k : ℝ) - ((s - 1 : ℕ) : ℝ)) /
            (k.choose 2 : ℝ))) ≤ Real.exp (-((s:ℝ) * θ)) := Real.exp_le_exp.2 (by linarith [hE])
        have hk0' : (0:ℝ) ≤ k := hk0.le
        calc (k:ℝ) * γ ^ (s - 1) * Real.exp s *
              Real.exp (-(((s * (k - s) : ℕ) : ℝ) * ((m k : ℝ) - ((s - 1 : ℕ) : ℝ)) / (k.choose 2 : ℝ)))
            ≤ (k:ℝ) * γ ^ s * Real.exp s *
              Real.exp (-(((s * (k - s) : ℕ) : ℝ) * ((m k : ℝ) - ((s - 1 : ℕ) : ℝ)) / (k.choose 2 : ℝ))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1 hk0') (Real.exp_pos _).le) (Real.exp_pos _).le
          _ ≤ (k:ℝ) * γ ^ s * Real.exp s * Real.exp (-((s:ℝ) * θ)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = k * (Real.exp 1 * γ * Real.exp (-θ)) ^ s := by
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf
    _ ≤ k * Real.exp (Lg c / 4) ^ s :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hθ s) hk0.le

end Super

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

section Super2
variable {n : ℕ}

lemma sum_tail_le {f : ℕ → ℝ} (hf0 : ∀ s, 0 ≤ f s) (hf : Summable f) (F : Finset ℕ) (a : ℕ)
    (hF : ∀ s ∈ F, a ≤ s) : ∑ s ∈ F, f s ≤ ∑' t, f (t + a) := by
  classical
  have hg : Summable (fun s => if a ≤ s then f s else 0) :=
    Summable.of_nonneg_of_le (fun s => by split_ifs <;> simp [hf0 s]) (fun s => by
      split_ifs <;> simp [hf0 s]) hf
  calc ∑ s ∈ F, f s = ∑ s ∈ F, (if a ≤ s then f s else 0) :=
        sum_congr rfl (fun s hs => by rw [if_pos (hF s hs)])
    _ ≤ ∑' s, (if a ≤ s then f s else 0) :=
        hg.sum_le_tsum F (fun s _ => by split_ifs <;> simp [hf0 s])
    _ = ∑' t, f (t + a) := by
        rw [← hg.sum_add_tsum_nat_add a]
        rw [sum_eq_zero (fun i hi => by rw [if_neg (by have := mem_range.1 hi; omega)]), zero_add]
        congr 1; ext t; rw [if_pos (by omega)]

noncomputable def q0 (c : ℝ) : ℝ := Real.exp (Lg c / 4)

lemma q0_lt_one {c : ℝ} (hc : 1 < c) : q0 c < 1 := by
  unfold q0; rw [Real.exp_lt_one_iff]; linarith [Lg_neg hc]

lemma q0_pos (c : ℝ) : 0 < q0 c := Real.exp_pos _

noncomputable def Dc (c : ℝ) : ℝ := 8 / (-Lg c)

lemma Dc_pos {c : ℝ} (hc : 1 < c) : 0 < Dc c := div_pos (by norm_num) (by linarith [Lg_neg hc])

lemma q0_pow_le {c : ℝ} (hc : 1 < c) {n : ℕ} (hn : 1 ≤ n) :
    q0 c ^ ⌈Dc c * Real.log n⌉₊ ≤ 1 / (n:ℝ) ^ 2 := by
  have hL := Lg_neg hc
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  unfold q0
  rw [← Real.exp_nat_mul]
  have h1 : Dc c * Real.log n ≤ (⌈Dc c * Real.log n⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈Dc c * Real.log n⌉₊ : ℝ) * (Lg c / 4) ≤ Dc c * Real.log n * (Lg c / 4) :=
    mul_le_mul_of_nonpos_right h1 (by linarith)
  have h3 : Dc c * Real.log n * (Lg c / 4) = -2 * Real.log n := by
    unfold Dc
    have : Lg c ≠ 0 := hL.ne
    field_simp
    ring
  rw [h3] at h2
  calc Real.exp ((⌈Dc c * Real.log n⌉₊ : ℝ) * (Lg c / 4)) ≤ Real.exp (-2 * Real.log n) :=
        Real.exp_le_exp.2 h2
    _ = 1 / (n:ℝ) ^ 2 := by
        rw [show -2 * Real.log n = -(Real.log ((n:ℝ) ^ 2)) by rw [Real.log_pow]; push_cast; ring,
          Real.exp_neg, Real.exp_log (by positivity), one_div]

lemma comp_union {G : Edges n} {P : ℕ → Prop} [DecidablePred P] (h : ∃ v, P (comp G v).card) :
    ∃ s ∈ (range (n + 1)).filter P, ∃ S ∈ powersetCard s (univ : Finset (Fin n)), compS G S := by
  obtain ⟨v, hv⟩ := h
  refine ⟨(comp G v).card, mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (by
    simpa using card_le_univ (comp G v))), hv⟩, comp G v, mem_powersetCard.2 ⟨subset_univ _, rfl⟩,
    v, self_mem_comp G v, rfl⟩

/-- E1: no components of intermediate size -/
theorem E1 {c : ℝ} (hc : 1 < c) {β : ℝ} (m : ℕ → ℕ)
    (hkey : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 1 ≤ s → (s:ℝ) ≤ β * n →
        (n.choose s : ℝ) * (tcount s : ℝ) *
          ρ (n.choose 2) (m n) (s * (n - s) + (s - 1)) (s - 1) ≤ n * q0 c ^ s) :
    Tendsto (fun n => probability n (m n) (fun G => ∃ v, ⌈Dc c * Real.log n⌉₊ ≤ (comp G v).card ∧
        ((comp G v).card : ℝ) ≤ β * n)) atTop (𝓝 0) := by
  classical
  have hq1 := q0_lt_one hc
  have hq0 := q0_pos c
  have hlim : Tendsto (fun n : ℕ => (n:ℝ) * (1 / (n:ℝ) ^ 2) / (1 - q0 c)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => (1 / (n:ℝ)) / (1 - q0 c)) atTop (𝓝 (0 / (1 - q0 c))) :=
      tendsto_one_div_atTop_nhds_zero_nat.div_const _
    rw [zero_div] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  refine tendsto_zero_of_le (fun k => probability_nonneg _ _ _) ?_ hlim
  filter_upwards [hkey, eventually_ge_atTop 2] with k hk hk2
  set s1 := ⌈Dc c * Real.log k⌉₊
  have hs1 : 1 ≤ s1 := by
    have : 0 < Dc c * Real.log k := mul_pos (Dc_pos hc) (Real.log_pos (by exact_mod_cast hk2))
    exact Nat.one_le_iff_ne_zero.2 (by
      intro h0; have := Nat.ceil_eq_zero.1 h0; linarith)
  let P : ℕ → Prop := fun s => s1 ≤ s ∧ (s:ℝ) ≤ β * k
  calc probability k (m k) (fun G => ∃ v, s1 ≤ (comp G v).card ∧ ((comp G v).card : ℝ) ≤ β * k)
      ≤ probability k (m k) (fun G => ∃ s ∈ (range (k + 1)).filter P,
          ∃ S ∈ powersetCard s (univ : Finset (Fin k)), compS G S) :=
        probability_mono (fun G _ h => comp_union (P := P) h)
    _ ≤ ∑ s ∈ (range (k + 1)).filter P, probability k (m k) (fun G =>
          ∃ S ∈ powersetCard s (univ : Finset (Fin k)), compS G S) := probability_exists_le _ _ _
    _ ≤ ∑ s ∈ (range (k + 1)).filter P, (k:ℝ) * q0 c ^ s := by
        refine sum_le_sum (fun s hs => ?_)
        have hsP := (mem_filter.1 hs).2
        calc probability k (m k) (fun G => ∃ S ∈ powersetCard s (univ : Finset (Fin k)), compS G S)
            ≤ ∑ S ∈ powersetCard s (univ : Finset (Fin k)), probability k (m k) (fun G => compS G S) :=
              probability_exists_le _ _ _
          _ ≤ ∑ S ∈ powersetCard s (univ : Finset (Fin k)), (tcount s : ℝ) *
                ρ (k.choose 2) (m k) (s * (k - s) + (s - 1)) (s - 1) := by
              refine sum_le_sum (fun S hS => ?_)
              have := prob_compS_le (m k) S
              rwa [(mem_powersetCard.1 hS).2] at this
          _ = (k.choose s : ℝ) * (tcount s : ℝ) * ρ (k.choose 2) (m k) (s * (k - s) + (s - 1)) (s - 1) := by
              rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ _ := hk s (le_trans hs1 hsP.1) hsP.2
    _ = (k:ℝ) * ∑ s ∈ (range (k + 1)).filter P, q0 c ^ s := by rw [mul_sum]
    _ ≤ (k:ℝ) * (q0 c ^ s1 / (1 - q0 c)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (sum_tail_le (fun s => by positivity) (summable_geometric_of_lt_one hq0.le hq1) _ s1
          (fun s hs => (mem_filter.1 hs).2.1)).trans (le_of_eq ?_)
        simp_rw [pow_add]
        rw [tsum_mul_right, tsum_geometric_of_lt_one hq0.le hq1]
        have : (1:ℝ) - q0 c ≠ 0 := by linarith
        field_simp
    _ ≤ (k:ℝ) * (1 / (k:ℝ) ^ 2) / (1 - q0 c) := by
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact div_le_div_of_nonneg_right (q0_pow_le hc (by omega)) (by linarith)

open Classical in
/-- vertices in components of size between `K` and `β n` -/
noncomputable def Mcount (β : ℝ) (K : ℕ) (G : Edges n) : ℕ :=
  (univ.filter (fun v : Fin n => K ≤ (comp G v).card ∧ ((comp G v).card : ℝ) ≤ β * n)).card

open Classical in
lemma Ncount_le_compS (G : Edges n) (s : ℕ) :
    (Ncount s G : ℝ) ≤
      s * (((powersetCard s (univ : Finset (Fin n))).filter (fun S => compS G S)).card : ℝ) := by
  classical
  unfold Ncount
  have hsub : univ.filter (fun v : Fin n => (comp G v).card = s) ⊆
      ((powersetCard s (univ : Finset (Fin n))).filter (fun S => compS G S)).biUnion id := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    simp only [mem_biUnion, mem_filter, mem_powersetCard, subset_univ, true_and, id]
    exact ⟨comp G v, ⟨hv, v, self_mem_comp G v, rfl⟩, self_mem_comp G v⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  rw [sum_congr rfl (fun S hS => by
    simp only [mem_filter, mem_powersetCard] at hS; exact hS.1.2), sum_const, smul_eq_mul] at h1
  rw [mul_comm]
  exact_mod_cast h1

lemma Mcount_le (G : Edges n) (β : ℝ) (K : ℕ) :
    (Mcount β K G : ℝ) ≤ ∑ s ∈ (range (n + 1)).filter (fun s => K ≤ s ∧ (s:ℝ) ≤ β * n),
      (Ncount s G : ℝ) := by
  classical
  unfold Mcount Ncount
  have := card_eq_sum_card_fiberwise (f := fun v : Fin n => (comp G v).card)
    (s := univ.filter (fun v : Fin n => K ≤ (comp G v).card ∧ ((comp G v).card : ℝ) ≤ β * n))
    (t := (range (n + 1)).filter (fun s => K ≤ s ∧ (s:ℝ) ≤ β * n)) (by
      intro v hv
      simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and, mem_coe, mem_filter,
        mem_range] at hv ⊢
      exact ⟨Nat.lt_succ_of_le (by simpa using card_le_univ (comp G v)), hv⟩)
  rw [this]; push_cast
  refine sum_le_sum (fun s _ => ?_)
  exact_mod_cast card_le_card (fun v hv => by
    simp only [mem_filter, mem_univ, true_and] at hv ⊢; exact hv.2)

noncomputable def tq (c : ℝ) (K : ℕ) : ℝ := ∑' t, ((t + K : ℕ) : ℝ) * q0 c ^ (t + K)

lemma summable_sq0 {c : ℝ} (hc : 1 < c) : Summable (fun s : ℕ => (s:ℝ) * q0 c ^ s) := by
  have := summable_pow_mul_geometric_of_norm_lt_one 1 (r := q0 c) (by
    rw [Real.norm_eq_abs, abs_of_pos (q0_pos c)]; exact q0_lt_one hc)
  simpa using this

lemma tq_tendsto {c : ℝ} (hc : 1 < c) : Tendsto (tq c) atTop (𝓝 0) := by
  have := tendsto_sum_nat_add (fun s : ℕ => (s:ℝ) * q0 c ^ s)
  unfold tq
  simpa using this

lemma tq_nonneg (c : ℝ) (K : ℕ) : 0 ≤ tq c K := by
  unfold tq; exact tsum_nonneg (fun t => by have := q0_pos c; positivity)

lemma ex_Mcount_le {c : ℝ} (hc : 1 < c) {β : ℝ} (m : ℕ → ℕ)
    (hkey : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 1 ≤ s → (s:ℝ) ≤ β * n →
        (n.choose s : ℝ) * (tcount s : ℝ) *
          ρ (n.choose 2) (m n) (s * (n - s) + (s - 1)) (s - 1) ≤ n * q0 c ^ s) :
    ∀ᶠ n : ℕ in atTop, ∀ K : ℕ, 1 ≤ K →
      ex n (m n) (fun G => (Mcount β K G : ℝ)) ≤ n * tq c K := by
  classical
  filter_upwards [hkey] with k hk
  intro K hK
  set F := (range (k + 1)).filter (fun s => K ≤ s ∧ (s:ℝ) ≤ β * k)
  calc ex k (m k) (fun G => (Mcount β K G : ℝ))
      ≤ ex k (m k) (fun G => ∑ s ∈ F, (Ncount s G : ℝ)) := ex_mono (fun G _ => Mcount_le G β K)
    _ = ∑ s ∈ F, ex k (m k) (fun G => (Ncount s G : ℝ)) := by
        unfold ex; rw [sum_comm, sum_div]
    _ ≤ ∑ s ∈ F, (s:ℝ) * ((k:ℝ) * q0 c ^ s) := by
        refine sum_le_sum (fun s hs => ?_)
        have hsF := (mem_filter.1 hs).2
        calc ex k (m k) (fun G => (Ncount s G : ℝ))
            ≤ ex k (m k) (fun G => (s:ℝ) * (((powersetCard s (univ : Finset (Fin k))).filter
                (fun S => compS G S)).card : ℝ)) := ex_mono (fun G _ => Ncount_le_compS G s)
          _ = s * ∑ S ∈ powersetCard s (univ : Finset (Fin k)),
                probability k (m k) (fun G => compS G S) := by
              rw [ex_const_mul, ex_card_filter]
          _ ≤ s * ((k.choose s : ℝ) * (tcount s : ℝ) *
                ρ (k.choose 2) (m k) (s * (k - s) + (s - 1)) (s - 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc ∑ S ∈ powersetCard s (univ : Finset (Fin k)),
                    probability k (m k) (fun G => compS G S)
                  ≤ ∑ S ∈ powersetCard s (univ : Finset (Fin k)), (tcount s : ℝ) *
                      ρ (k.choose 2) (m k) (s * (k - s) + (s - 1)) (s - 1) := by
                    refine sum_le_sum (fun S hS => ?_)
                    have := prob_compS_le (m k) S
                    rwa [(mem_powersetCard.1 hS).2] at this
                _ = _ := by
                    rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ s * ((k:ℝ) * q0 c ^ s) :=
              mul_le_mul_of_nonneg_left (hk s (le_trans hK hsF.1) hsF.2) (by positivity)
    _ = (k:ℝ) * ∑ s ∈ F, (s:ℝ) * q0 c ^ s := by
        rw [mul_sum]; exact sum_congr rfl (fun s _ => by ring)
    _ ≤ (k:ℝ) * tq c K := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := sum_tail_le (f := fun s : ℕ => (s:ℝ) * q0 c ^ s) (fun s => by
          have := q0_pos c; positivity) (summable_sq0 hc) F K (fun s hs => (mem_filter.1 hs).2.1)
        unfold tq; simpa using this

end Super2

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

/-! ## Sprinkling: uniqueness of the large component -/

section Sprinkle
variable {n : ℕ}

/-- every vertex of the `G`-component of `v` is `H`-reachable from `v` or from an endpoint of a
new edge inside the component -/
lemma reach_split {G H : Edges n} (hG : G ⊆ available n) (hHG : H ⊆ G) {v w : Fin n}
    (h : Reachable G v w) :
    Reachable H v w ∨ ∃ e ∈ G \ H, e.1 ∈ comp G v ∧ (Reachable H e.1 w ∨ Reachable H e.2 w) := by
  unfold Reachable at h
  induction h with
  | refl => exact Or.inl (reach_refl _ _)
  | @tail x y hvx hxy ih =>
    by_cases hH : edge x y ∈ H
    · rcases ih with ih | ⟨e, he, he1, ih⟩
      · exact Or.inl (reach_trans ih (reach_of_edge hH))
      · refine Or.inr ⟨e, he, he1, ?_⟩
        rcases ih with ih | ih
        · exact Or.inl (reach_trans ih (reach_of_edge hH))
        · exact Or.inr (reach_trans ih (reach_of_edge hH))
    · have hxv : x ∈ comp G v := mem_comp.2 hvx
      have hyv : y ∈ comp G v := mem_comp.2 (reach_trans hvx (reach_of_edge hxy))
      refine Or.inr ⟨edge x y, Finset.mem_sdiff.2 ⟨hxy, hH⟩, ?_, ?_⟩
      · rcases edge_cases x y with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
        · exact hxv
        · exact hyv
      · rcases edge_cases x y with ⟨_, h2⟩ | ⟨h1, _⟩
        · rw [h2]; exact Or.inr (reach_refl _ _)
        · rw [h1]; exact Or.inl (reach_refl _ _)

lemma comp_H_sub {H : Edges n} {v w : Fin n} (h : Reachable H v w) : w ∈ comp H v := mem_comp.2 h

/-- deterministic sprinkling lemma -/
lemma sprinkle_det {G H : Edges n} (hG : G ⊆ available n) (hHG : H ⊆ G) {r s1 : ℕ} {B : ℝ}
    (hr : (G \ H).card ≤ r)
    (hH : ∀ v, ¬ (s1 ≤ (comp H v).card ∧ ((comp H v).card : ℝ) ≤ B))
    (hGs : ∀ v, ¬ (s1 ≤ (comp G v).card ∧ ((comp G v).card : ℝ) ≤ B))
    (hsize : (1 + 2 * (r:ℝ)) * ((s1:ℝ) - 1) ≤ B) (hs1 : 1 ≤ s1)
    (hbig : ∀ v w, B < (comp H v).card → B < (comp H w).card → Reachable G v w) :
    ∀ v w, s1 ≤ (comp G v).card → s1 ≤ (comp G w).card → Reachable G v w := by
  classical
  have key : ∀ v, s1 ≤ (comp G v).card → ∃ v' ∈ comp G v, B < (comp H v').card := by
    intro v hv
    have hvB : B < (comp G v).card := by
      by_contra h; push Not at h; exact hGs v ⟨hv, h⟩
    by_contra hno
    push Not at hno
    have hsmall : ∀ x ∈ comp G v, (comp H x).card ≤ s1 - 1 := by
      intro x hx
      have h1 := hno x hx
      have h2 := hH x
      by_contra h3
      exact h2 ⟨by omega, h1⟩
    set E := (G \ H).filter (fun e => e.1 ∈ comp G v)
    have hsub : comp G v ⊆ comp H v ∪ E.biUnion (fun e => comp H e.1 ∪ comp H e.2) := by
      intro w hw
      rcases reach_split hG hHG (mem_comp.1 hw) with h | ⟨e, he, he1, h⟩
      · exact mem_union_left _ (mem_comp.2 h)
      · refine mem_union_right _ (mem_biUnion.2 ⟨e, mem_filter.2 ⟨he, he1⟩, ?_⟩)
        rcases h with h | h
        · exact mem_union_left _ (mem_comp.2 h)
        · exact mem_union_right _ (mem_comp.2 h)
    have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans
      (add_le_add le_rfl card_biUnion_le))
    have hE2 : ∀ e ∈ E, e.2 ∈ comp G v := by
      intro e he
      obtain ⟨he1, he2⟩ := mem_filter.1 he
      have heG := (Finset.mem_sdiff.1 he1).1
      have hee := edge_of_mem_available (hG heG)
      exact mem_comp.2 (reach_trans (mem_comp.1 he2) (reach_of_edge (hee.symm ▸ heG)))
    have hsum : ∑ e ∈ E, (comp H e.1 ∪ comp H e.2).card ≤ E.card * (2 * (s1 - 1)) := by
      have := sum_le_card_nsmul E (fun e => (comp H e.1 ∪ comp H e.2).card) (2 * (s1 - 1))
        (fun e he => by
          refine (card_union_le _ _).trans ?_
          have := hsmall e.1 (mem_filter.1 he).2
          have := hsmall e.2 (hE2 e he)
          omega)
      rwa [smul_eq_mul] at this
    have hEr : E.card ≤ r := (card_filter_le _ _).trans hr
    have hvv := hsmall v (self_mem_comp G v)
    have htot : (comp G v).card ≤ (s1 - 1) + r * (2 * (s1 - 1)) := by
      have := Nat.mul_le_mul_right (2 * (s1 - 1)) hEr
      omega
    have : ((comp G v).card : ℝ) ≤ (1 + 2 * (r:ℝ)) * ((s1:ℝ) - 1) := by
      have h' : ((comp G v).card : ℝ) ≤ ((s1 - 1 + r * (2 * (s1 - 1)) : ℕ) : ℝ) := by
        exact_mod_cast htot
      push_cast [Nat.cast_sub hs1] at h'
      linarith
    linarith
  intro v w hv hw
  obtain ⟨v', hv', hv'B⟩ := key v hv
  obtain ⟨w', hw', hw'B⟩ := key w hw
  exact reach_trans (mem_comp.1 hv') (reach_trans (hbig v' w' hv'B hw'B)
    (reach_symm (mem_comp.1 hw')))

/-- pairs joining two vertex sets -/
def crossP (A B : Finset (Fin n)) : Edges n :=
  (available n).filter (fun e => (e.1 ∈ A ∧ e.2 ∈ B) ∨ (e.1 ∈ B ∧ e.2 ∈ A))

lemma card_crossP_ge {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    A.card * B.card ≤ (crossP A B).card := by
  classical
  rw [← card_product]
  refine card_le_card_of_injOn (fun p => edge p.1 p.2) ?_ ?_
  · intro p hp
    simp only [coe_product, Set.mem_prod, mem_coe] at hp
    have hne : p.1 ≠ p.2 := fun h => disjoint_left.1 hAB hp.1 (h ▸ hp.2)
    simp only [mem_coe, crossP, mem_filter]
    refine ⟨edge_mem_available hne, ?_⟩
    rcases edge_cases p.1 p.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact Or.inl hp
    · exact Or.inr ⟨hp.2, hp.1⟩
  · intro p hp q hq h
    simp only [coe_product, Set.mem_prod, mem_coe] at hp hq
    rcases edge_eq_edge_iff.1 h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact (disjoint_left.1 hAB (h1 ▸ hp.1) hq.2).elim

lemma crossP_sub {H : Edges n} (hH : H ⊆ available n) {v w : Fin n} (hvw : ¬ Reachable H v w) :
    crossP (comp H v) (comp H w) ⊆ available n \ H := by
  intro e he
  simp only [crossP, mem_filter] at he
  refine Finset.mem_sdiff.2 ⟨he.1, fun heH => hvw ?_⟩
  have hee := edge_of_mem_available he.1
  have hr : Reachable H e.1 e.2 := reach_of_edge (hee.symm ▸ heH)
  rcases he.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact reach_trans (mem_comp.1 h1) (reach_trans hr (reach_symm (mem_comp.1 h2)))
  · exact reach_trans (mem_comp.1 h2) (reach_trans (reach_symm hr) (reach_symm (mem_comp.1 h1)))

lemma comp_disjoint_of_not_reach {H : Edges n} {v w : Fin n} (h : ¬ Reachable H v w) :
    Disjoint (comp H v) (comp H w) := by
  rw [disjoint_left]
  intro x hx hx'
  exact h (reach_trans (mem_comp.1 hx) (reach_symm (mem_comp.1 hx')))

/-- the double-counting identity behind sprinkling -/
lemma sum_pairs (m1 r : ℕ) (φ : Edges n → Edges n → ℝ) :
    ∑ G ∈ Ω n (m1 + r), ∑ H ∈ powersetCard m1 G, φ G H =
      ∑ H ∈ Ω n m1, ∑ F ∈ powersetCard r (available n \ H), φ (H ∪ F) H := by
  classical
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2, p.1 \ p.2⟩) (fun q _ => ⟨q.1 ∪ q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨G, H⟩ hp
    simp only [mem_sigma, Ω, mem_powersetCard] at hp ⊢
    obtain ⟨⟨hGa, hGc⟩, hHG, hHc⟩ := hp
    refine ⟨⟨hHG.trans hGa, hHc⟩, Finset.sdiff_subset_sdiff hGa le_rfl, ?_⟩
    rw [card_sdiff_of_subset hHG]; omega
  · rintro ⟨H, F⟩ hq
    simp only [mem_sigma, Ω, mem_powersetCard] at hq ⊢
    obtain ⟨⟨hHa, hHc⟩, hFa, hFc⟩ := hq
    have hdis : Disjoint H F := by
      rw [disjoint_left]; intro e he heF; exact (Finset.mem_sdiff.1 (hFa heF)).2 he
    refine ⟨⟨union_subset hHa (fun e he => (Finset.mem_sdiff.1 (hFa he)).1), ?_⟩,
      subset_union_left, hHc⟩
    rw [card_union_of_disjoint hdis, hHc, hFc]
  · rintro ⟨G, H⟩ hp
    simp only [mem_sigma, Ω, mem_powersetCard] at hp
    simp only [union_sdiff_of_subset hp.2.1]
  · rintro ⟨H, F⟩ hq
    simp only [mem_sigma, Ω, mem_powersetCard] at hq
    have hdis : Disjoint H F := by
      rw [disjoint_left]; intro e he heF; exact (Finset.mem_sdiff.1 (hq.2.1 heF)).2 he
    simp only [union_sdiff_cancel_left hdis]
  · rintro ⟨G, H⟩ hp
    simp only [mem_sigma, Ω, mem_powersetCard] at hp
    simp only [union_sdiff_of_subset hp.2.1]

end Sprinkle

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

section Sprinkle2
variable {n : ℕ}

lemma choose_sub_le (M b r : ℕ) (hb : b ≤ M) :
    ((M - b).choose r : ℝ) ≤ (M.choose r : ℝ) * Real.exp (-((r:ℝ) * b / M)) := by
  by_cases h : b + r ≤ M
  · have hr : r ≤ M := by omega
    have hC : (0:ℝ) < M.choose r := by exact_mod_cast Nat.choose_pos hr
    have hratio := choose_ratio2 M r b h
    have hprod : ∏ i ∈ range b, (((M:ℝ) - r - i) / ((M:ℝ) - i)) ≤ Real.exp (-((r:ℝ) * b / M)) := by
      calc ∏ i ∈ range b, (((M:ℝ) - r - i) / ((M:ℝ) - i))
          ≤ ∏ _i ∈ range b, Real.exp (-((r:ℝ) / M)) := by
            refine prod_le_prod (fun i hi => ?_) (fun i hi => ?_)
            · have := mem_range.1 hi
              have h1 : ((r + i : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : r + i ≤ M)
              have h2 : (i : ℝ) < M := by exact_mod_cast (by omega : i < M)
              push_cast at h1
              exact div_nonneg (by linarith) (by linarith)
            · have := mem_range.1 hi
              have h2 : (i : ℝ) < M := by exact_mod_cast (by omega : i < M)
              have hpos : (0:ℝ) < (M:ℝ) - i := by linarith
              have hi0 : (0:ℝ) ≤ i := by positivity
              have hr0 : (0:ℝ) ≤ r := by positivity
              calc ((M:ℝ) - r - i) / ((M:ℝ) - i) = 1 - (r:ℝ) / ((M:ℝ) - i) := by
                    field_simp
                    ring
                _ ≤ 1 - (r:ℝ) / M := by
                    have : (r:ℝ) / M ≤ (r:ℝ) / ((M:ℝ) - i) :=
                      div_le_div_of_nonneg_left hr0 hpos (by linarith)
                    linarith
                _ ≤ Real.exp (-((r:ℝ) / M)) := by
                    have := Real.add_one_le_exp (-((r:ℝ) / M)); linarith
        _ = Real.exp (-((r:ℝ) * b / M)) := by
            rw [prod_const, card_range, ← Real.exp_nat_mul]; congr 1; ring
    have : ((M - b).choose r : ℝ) = (M.choose r : ℝ) * ∏ i ∈ range b, (((M:ℝ) - r - i) / ((M:ℝ) - i)) := by
      rw [← hratio]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hprod hC.le
  · push Not at h
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    push_cast
    positivity

end Sprinkle2

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

section Sprinkle3
variable {n : ℕ}

lemma card_avoid_le {Y X : Edges n} (hXY : X ⊆ Y) (r : ℕ) :
    (((powersetCard r Y).filter (fun F => F ∩ X = ∅)).card : ℝ) ≤
      (Y.card.choose r : ℝ) * Real.exp (-((r:ℝ) * X.card / Y.card)) := by
  classical
  have : (powersetCard r Y).filter (fun F => F ∩ X = ∅) = powersetCard r (Y \ X) := by
    ext F
    simp only [mem_filter, mem_powersetCard, Finset.subset_sdiff]
    rw [← disjoint_iff_inter_eq_empty]; tauto
  rw [this, card_powersetCard, card_sdiff_of_subset hXY]
  exact choose_sub_le _ _ _ (card_le_card hXY)

/-- events used in sprinkling -/
def EvA (s1 : ℕ) (G : Edges n) : Prop :=
  ∃ v w, s1 ≤ (comp G v).card ∧ s1 ≤ (comp G w).card ∧ ¬ Reachable G v w

def EvB (s1 : ℕ) (B : ℝ) (G : Edges n) : Prop :=
  ∃ v, s1 ≤ (comp G v).card ∧ ((comp G v).card : ℝ) ≤ B

def EvC (B : ℝ) (H F : Edges n) : Prop :=
  ∃ v w, B < (comp H v).card ∧ B < (comp H w).card ∧ ¬ Reachable H v w ∧
    F ∩ crossP (comp H v) (comp H w) = ∅

lemma EvA_split {H F : Edges n} (hH : H ⊆ available n) (hF : F ⊆ available n \ H) {r s1 : ℕ}
    (hFr : F.card = r) (hs1 : 1 ≤ s1) {B : ℝ} (hsize : (1 + 2 * (r:ℝ)) * ((s1:ℝ) - 1) ≤ B)
    (hA : EvA s1 (H ∪ F)) : EvB s1 B (H ∪ F) ∨ EvB s1 B H ∨ EvC B H F := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨h1, h2, h3⟩ := hno
  have hGa : H ∪ F ⊆ available n := union_subset hH (fun e he => (Finset.mem_sdiff.1 (hF he)).1)
  have hHG : H ⊆ H ∪ F := subset_union_left
  have hr : ((H ∪ F) \ H).card ≤ r := by
    rw [← hFr]; exact card_le_card (fun e he => by
      rw [Finset.mem_sdiff, mem_union] at he; tauto)
  have hbig : ∀ v w, B < (comp H v).card → B < (comp H w).card → Reachable (H ∪ F) v w := by
    intro v w hv hw
    by_cases hr' : Reachable H v w
    · exact reach_mono hHG hr'
    · have hne : F ∩ crossP (comp H v) (comp H w) ≠ ∅ := fun h => h3 ⟨v, w, hv, hw, hr', h⟩
      obtain ⟨e, he⟩ := nonempty_iff_ne_empty.2 hne
      obtain ⟨heF, hec⟩ := mem_inter.1 he
      simp only [crossP, mem_filter] at hec
      have hee := edge_of_mem_available hec.1
      have hreach : Reachable (H ∪ F) e.1 e.2 :=
        reach_of_edge (hee.symm ▸ mem_union_right _ heF)
      rcases hec.2 with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact reach_trans (reach_mono hHG (mem_comp.1 a1))
          (reach_trans hreach (reach_symm (reach_mono hHG (mem_comp.1 a2))))
      · exact reach_trans (reach_mono hHG (mem_comp.1 a2))
          (reach_trans (reach_symm hreach) (reach_symm (reach_mono hHG (mem_comp.1 a1))))
  obtain ⟨v, w, hv, hw, hvw⟩ := hA
  exact hvw (sprinkle_det hGa hHG hr (fun x hx => h2 ⟨x, hx⟩) (fun x hx => h1 ⟨x, hx⟩) hsize hs1
    hbig v w hv hw)

open Classical in
lemma card_EvC_le {m1 : ℕ} {H : Edges n} (hH : H ∈ Ω n m1) (r : ℕ) {B : ℝ} (hB0 : 0 ≤ B) :
    (((powersetCard r (available n \ H)).filter (fun F => EvC B H F)).card : ℝ) ≤
      (n:ℝ) ^ 2 * (((n.choose 2) - m1).choose r : ℝ) *
        Real.exp (-((r:ℝ) * B ^ 2 / (n.choose 2 : ℝ))) := by
  classical
  have hHa := subset_of_mem_Ω hH
  have hY : (available n \ H).card = n.choose 2 - m1 := by
    rw [card_sdiff_of_subset hHa, card_available, card_of_mem_Ω hH]
  set Y := available n \ H
  set P := (univ ×ˢ univ : Finset (Fin n × Fin n)).filter (fun p => B < (comp H p.1).card ∧
    B < (comp H p.2).card ∧ ¬ Reachable H p.1 p.2)
  have hsub : (powersetCard r Y).filter (fun F => EvC B H F) ⊆
      P.biUnion (fun p => (powersetCard r Y).filter (fun F => F ∩ crossP (comp H p.1) (comp H p.2) = ∅)) := by
    intro F hF
    obtain ⟨hF1, v, w, hv, hw, hvw, hFc⟩ := mem_filter.1 hF
    exact mem_biUnion.2 ⟨(v, w), mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_univ _⟩, hv, hw, hvw⟩,
      mem_filter.2 ⟨hF1, hFc⟩⟩
  have hterm : ∀ p ∈ P, (((powersetCard r Y).filter
      (fun F => F ∩ crossP (comp H p.1) (comp H p.2) = ∅)).card : ℝ) ≤
      ((n.choose 2 - m1).choose r : ℝ) * Real.exp (-((r:ℝ) * B ^ 2 / (n.choose 2 : ℝ))) := by
    intro p hp
    obtain ⟨_, hv, hw, hvw⟩ := mem_filter.1 hp
    by_cases hYr : r ≤ n.choose 2 - m1
    · have hX := crossP_sub hHa hvw
      have h1 := card_avoid_le hX r
      rw [hY] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
      have hXc := card_crossP_ge (comp_disjoint_of_not_reach hvw)
      have hXB : B ^ 2 ≤ ((crossP (comp H p.1) (comp H p.2)).card : ℝ) := by
        have : B * B ≤ ((comp H p.1).card : ℝ) * ((comp H p.2).card : ℝ) :=
          mul_le_mul hv.le hw.le hB0 (by positivity)
        have h2 : ((comp H p.1).card : ℝ) * ((comp H p.2).card : ℝ) ≤
            ((crossP (comp H p.1) (comp H p.2)).card : ℝ) := by exact_mod_cast hXc
        nlinarith
      rcases Nat.eq_zero_or_pos (n.choose 2 - m1) with hY0 | hYpos
      · have hr0 : r = 0 := by omega
        subst hr0; simp
      · have hYp : (0:ℝ) < ((n.choose 2 - m1 : ℕ) : ℝ) := by exact_mod_cast hYpos
        have hYN : ((n.choose 2 - m1 : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) := by
          exact_mod_cast Nat.sub_le _ _
        have hN : (0:ℝ) < (n.choose 2 : ℝ) := lt_of_lt_of_le hYp hYN
        rw [neg_le_neg_iff]
        calc (r:ℝ) * B ^ 2 / (n.choose 2 : ℝ)
            ≤ (r:ℝ) * ((crossP (comp H p.1) (comp H p.2)).card : ℝ) / (n.choose 2 : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hXB (by positivity)) hN.le
          _ ≤ (r:ℝ) * ((crossP (comp H p.1) (comp H p.2)).card : ℝ) / ((n.choose 2 - m1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hYp hYN
    · have hempty : (powersetCard r Y).filter
          (fun F => F ∩ crossP (comp H p.1) (comp H p.2) = ∅) = ∅ := by
        rw [filter_eq_empty_iff]
        intro F hF
        have := card_le_card (mem_powersetCard.1 hF).1
        rw [(mem_powersetCard.1 hF).2, hY] at this
        omega
      rw [hempty, card_empty, Nat.cast_zero]
      positivity
  calc (((powersetCard r Y).filter (fun F => EvC B H F)).card : ℝ)
      ≤ ((P.biUnion (fun p => (powersetCard r Y).filter
          (fun F => F ∩ crossP (comp H p.1) (comp H p.2) = ∅))).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ p ∈ P, (((powersetCard r Y).filter
          (fun F => F ∩ crossP (comp H p.1) (comp H p.2) = ∅)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _p ∈ P, ((n.choose 2 - m1).choose r : ℝ) *
          Real.exp (-((r:ℝ) * B ^ 2 / (n.choose 2 : ℝ))) := sum_le_sum hterm
    _ = (P.card : ℝ) * (((n.choose 2 - m1).choose r : ℝ) *
          Real.exp (-((r:ℝ) * B ^ 2 / (n.choose 2 : ℝ)))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (n:ℝ) ^ 2 * (((n.choose 2 - m1).choose r : ℝ) *
          Real.exp (-((r:ℝ) * B ^ 2 / (n.choose 2 : ℝ)))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : P.card ≤ n ^ 2 := by
          have := card_filter_le (univ ×ˢ univ : Finset (Fin n × Fin n)) (fun p => B < (comp H p.1).card ∧
            B < (comp H p.2).card ∧ ¬ Reachable H p.1 p.2)
          rw [card_product, card_univ, Fintype.card_fin] at this
          rw [sq]; exact this
        exact_mod_cast this
    _ = (n:ℝ) ^ 2 * (((n.choose 2) - m1).choose r : ℝ) *
        Real.exp (-((r:ℝ) * B ^ 2 / (n.choose 2 : ℝ))) := by ring

/-- the sprinkling estimate -/
theorem E2_bound (m1 r : ℕ) (hm : m1 + r ≤ n.choose 2) {s1 : ℕ} (hs1 : 1 ≤ s1) {B : ℝ}
    (hB0 : 0 ≤ B) (hsize : (1 + 2 * (r:ℝ)) * ((s1:ℝ) - 1) ≤ B) :
    probability n (m1 + r) (EvA s1) ≤ probability n (m1 + r) (EvB s1 B) +
      probability n m1 (EvB s1 B) + (n:ℝ) ^ 2 * Real.exp (-((r:ℝ) * B ^ 2 / (n.choose 2 : ℝ))) := by
  classical
  set N := n.choose 2
  set T := ((Ω n m1).card : ℝ) * ((N - m1).choose r : ℝ) with hTdef
  have hT : ((Ω n (m1 + r)).card : ℝ) * ((m1 + r).choose m1 : ℝ) = T := by
    rw [hTdef, card_Ω, card_Ω]
    have := Nat.choose_mul (n := N) (k := m1 + r) (s := m1) (by omega)
    rw [show m1 + r - m1 = r by omega] at this
    exact_mod_cast this
  have hTpos : 0 < T := by
    have h1 := card_Ω_pos (n := n) (m := m1) (by omega)
    have h2 : (0:ℝ) < ((N - m1).choose r : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    positivity
  have hcardY : ∀ H ∈ Ω n m1, (available n \ H).card = N - m1 := by
    intro H hH; rw [card_sdiff_of_subset (subset_of_mem_Ω hH), card_available, card_of_mem_Ω hH]
  -- probability at level m1 + r as a double sum
  have key1 : ∀ (P : Edges n → Prop), probability n (m1 + r) P * T =
      ∑ H ∈ Ω n m1, ∑ F ∈ powersetCard r (available n \ H), (if P (H ∪ F) then (1:ℝ) else 0) := by
    intro P
    have hsp := sum_pairs m1 r (fun G _ => if P G then (1:ℝ) else 0)
    rw [← hT, ← hsp]
    rw [probability_eq]
    rw [sum_congr rfl (fun G hG => by
      rw [sum_const, card_powersetCard, card_of_mem_Ω hG, nsmul_eq_mul])]
    rw [← mul_sum, sum_boole]
    have : (0:ℝ) < ((Ω n (m1 + r)).card : ℝ) := card_Ω_pos hm
    field_simp
  have key2 : ∀ (P : Edges n → Prop), probability n m1 P * T =
      ∑ H ∈ Ω n m1, ∑ F ∈ powersetCard r (available n \ H), (if P H then (1:ℝ) else 0) := by
    intro P
    rw [sum_congr rfl (fun H hH => by
      rw [sum_const, card_powersetCard, hcardY H hH, nsmul_eq_mul])]
    rw [← mul_sum, sum_boole, probability_eq, hTdef]
    have : (0:ℝ) < ((Ω n m1).card : ℝ) := card_Ω_pos (by omega)
    field_simp
  have hpt : ∀ H ∈ Ω n m1, ∀ F ∈ powersetCard r (available n \ H),
      (if EvA s1 (H ∪ F) then (1:ℝ) else 0) ≤ (if EvB s1 B (H ∪ F) then (1:ℝ) else 0) +
        (if EvB s1 B H then (1:ℝ) else 0) + (if EvC B H F then (1:ℝ) else 0) := by
    intro H hH F hF
    obtain ⟨hFs, hFc⟩ := mem_powersetCard.1 hF
    by_cases hA : EvA s1 (H ∪ F)
    · rw [if_pos hA]
      rcases EvA_split (subset_of_mem_Ω hH) hFs hFc hs1 hsize hA with h | h | h
      · rw [if_pos h]; split_ifs <;> norm_num
      · rw [if_pos h]; split_ifs <;> norm_num
      · rw [if_pos h]; split_ifs <;> norm_num
    · rw [if_neg hA]; split_ifs <;> norm_num
  have hC : ∀ H ∈ Ω n m1, ∑ F ∈ powersetCard r (available n \ H), (if EvC B H F then (1:ℝ) else 0)
      ≤ (n:ℝ) ^ 2 * ((N - m1).choose r : ℝ) * Real.exp (-((r:ℝ) * B ^ 2 / (N : ℝ))) := by
    intro H hH
    rw [sum_boole]
    exact card_EvC_le hH r hB0
  have hmain : probability n (m1 + r) (EvA s1) * T ≤
      probability n (m1 + r) (EvB s1 B) * T + probability n m1 (EvB s1 B) * T +
        ((n:ℝ) ^ 2 * Real.exp (-((r:ℝ) * B ^ 2 / (N : ℝ)))) * T := by
    rw [key1, key1, key2]
    calc ∑ H ∈ Ω n m1, ∑ F ∈ powersetCard r (available n \ H), (if EvA s1 (H ∪ F) then (1:ℝ) else 0)
        ≤ ∑ H ∈ Ω n m1, ∑ F ∈ powersetCard r (available n \ H),
            ((if EvB s1 B (H ∪ F) then (1:ℝ) else 0) + (if EvB s1 B H then (1:ℝ) else 0) +
              (if EvC B H F then (1:ℝ) else 0)) :=
          sum_le_sum (fun H hH => sum_le_sum (fun F hF => hpt H hH F hF))
      _ = (∑ H ∈ Ω n m1, ∑ F ∈ powersetCard r (available n \ H), (if EvB s1 B (H ∪ F) then (1:ℝ) else 0)) +
          (∑ H ∈ Ω n m1, ∑ F ∈ powersetCard r (available n \ H), (if EvB s1 B H then (1:ℝ) else 0)) +
          (∑ H ∈ Ω n m1, ∑ F ∈ powersetCard r (available n \ H), (if EvC B H F then (1:ℝ) else 0)) := by
          rw [← sum_add_distrib, ← sum_add_distrib]
          refine sum_congr rfl (fun H _ => ?_)
          rw [← sum_add_distrib, ← sum_add_distrib]
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          calc ∑ H ∈ Ω n m1, ∑ F ∈ powersetCard r (available n \ H), (if EvC B H F then (1:ℝ) else 0)
              ≤ ∑ _H ∈ Ω n m1, (n:ℝ) ^ 2 * ((N - m1).choose r : ℝ) *
                  Real.exp (-((r:ℝ) * B ^ 2 / (N : ℝ))) := sum_le_sum hC
            _ = _ := by rw [sum_const, nsmul_eq_mul, hTdef]; ring
  have h2 : probability n (m1 + r) (EvA s1) * T ≤ (probability n (m1 + r) (EvB s1 B) +
      probability n m1 (EvB s1 B) + (n:ℝ) ^ 2 * Real.exp (-((r:ℝ) * B ^ 2 / (N : ℝ)))) * T := by
    linarith [hmain]
  exact le_of_mul_le_mul_right h2 hTpos

end Sprinkle3

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

section SuperAssembly
variable {n : ℕ}

lemma tendsto_zero_of_ev_le {f : ℕ → ℝ} (h0 : ∀ n, 0 ≤ f n)
    (h : ∀ δ > 0, ∀ᶠ n in atTop, f n ≤ δ) : Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h (ε / 2) (half_pos hε))
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 k)]
  linarith [hN k hk]

lemma log_pow_div_tendsto (j : ℕ) :
    Tendsto (fun n : ℕ => Real.log n ^ j / n) atTop (𝓝 0) := by
  have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 j one_ne_zero).comp tendsto_natCast_atTop_atTop
  refine this.congr (fun k => ?_)
  simp

noncomputable def rseq (n : ℕ) : ℕ := ⌈Real.log n ^ 2⌉₊

lemma rseq_le (n : ℕ) : (rseq n : ℝ) ≤ Real.log n ^ 2 + 1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

lemma rseq_ge (n : ℕ) : Real.log n ^ 2 ≤ (rseq n : ℝ) := Nat.le_ceil _

lemma rseq_div_tendsto : Tendsto (fun n : ℕ => (rseq n : ℝ) / n) atTop (𝓝 0) := by
  have h := (log_pow_div_tendsto 2).add tendsto_one_div_atTop_nhds_zero_nat
  rw [add_zero] at h
  refine tendsto_zero_of_le (fun k => by positivity) ?_ h
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [← add_div]
  exact div_le_div_of_nonneg_right (rseq_le k) hk'.le

/-- the third sprinkling term vanishes -/
lemma sprinkle_term_tendsto {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ => (n:ℝ) ^ 2 * Real.exp (-((rseq n : ℝ) * (β * n) ^ 2 / (n.choose 2 : ℝ))))
      atTop (𝓝 0) := by
  refine tendsto_zero_of_le (fun k => by positivity) ?_ tendsto_one_div_atTop_nhds_zero_nat
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop (3 / (2 * β ^ 2))), eventually_gt_atTop 1]
    with k hk hk1
  have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1' : (1:ℝ) < k := by exact_mod_cast hk1
  set L := Real.log k
  have hL0 : 0 < L := Real.log_pos hk1'
  have hN : (k.choose 2 : ℝ) = k * ((k:ℝ) - 1) / 2 := Nat.cast_choose_two ℝ k
  have hNpos : (0:ℝ) < k.choose 2 := by rw [hN]; nlinarith
  -- exponent bound
  have hexp : 2 * β ^ 2 * L ^ 2 ≤ (rseq k : ℝ) * (β * k) ^ 2 / (k.choose 2 : ℝ) := by
    rw [le_div_iff₀ hNpos, hN]
    have h1 := rseq_ge k
    have h2 : (k:ℝ) * ((k:ℝ) - 1) / 2 ≤ (k:ℝ) ^ 2 / 2 := by nlinarith
    have h3 : 0 ≤ 2 * β ^ 2 * L ^ 2 := by positivity
    calc 2 * β ^ 2 * L ^ 2 * ((k:ℝ) * ((k:ℝ) - 1) / 2) ≤ 2 * β ^ 2 * L ^ 2 * ((k:ℝ) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left h2 h3
      _ = L ^ 2 * (β * k) ^ 2 := by ring
      _ ≤ (rseq k : ℝ) * (β * k) ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hL3 : 3 * L ≤ 2 * β ^ 2 * L ^ 2 := by
    have : 3 / (2 * β ^ 2) ≤ L := hk
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  calc (k:ℝ) ^ 2 * Real.exp (-((rseq k : ℝ) * (β * k) ^ 2 / (k.choose 2 : ℝ)))
      ≤ (k:ℝ) ^ 2 * Real.exp (-(3 * L)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
    _ = 1 / k := by
        rw [show -(3 * L) = -(3 * L) from rfl, show (3 * L) = Real.log ((k:ℝ) ^ 3) by
          rw [Real.log_pow]; push_cast; ring, Real.exp_neg, Real.exp_log (by positivity)]
        field_simp

/-- E2 in the limit -/
theorem E2_tendsto {c : ℝ} (hc : 1 < c) {β : ℝ} (hβ : 0 < β)
    (hkeyall : ∀ m : ℕ → ℕ, Tendsto (fun n => 2 * (m n : ℝ) / n) atTop (𝓝 c) →
      (∀ n, m n ≤ n.choose 2) → ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 1 ≤ s → (s:ℝ) ≤ β * n →
        (n.choose s : ℝ) * (tcount s : ℝ) *
          ρ (n.choose 2) (m n) (s * (n - s) + (s - 1)) (s - 1) ≤ n * q0 c ^ s)
    (m : ℕ → ℕ) (hm : Tendsto (fun n => 2 * (m n : ℝ) / n) atTop (𝓝 c))
    (hmN : ∀ n, m n ≤ n.choose 2) :
    Tendsto (fun n => probability n (m n) (EvA ⌈Dc c * Real.log n⌉₊)) atTop (𝓝 0) := by
  set m1 : ℕ → ℕ := fun n => m n - rseq n
  have hcpos : 0 < c := by linarith
  -- eventually rseq ≤ m
  have hrm : ∀ᶠ n in atTop, rseq n ≤ m n := by
    have h1 := hm.eventually (eventually_gt_nhds (half_lt_self hcpos))
    have h2 := rseq_div_tendsto.eventually (eventually_lt_nhds (by linarith : (0:ℝ) < c / 4))
    filter_upwards [h1, h2, eventually_gt_atTop 0] with k hk1 hk2 hk0
    have hk' : (0:ℝ) < k := by exact_mod_cast hk0
    rw [lt_div_iff₀ hk'] at hk1
    rw [div_lt_iff₀ hk'] at hk2
    have : (rseq k : ℝ) ≤ m k := by nlinarith
    exact_mod_cast this
  have hm1 : Tendsto (fun n => 2 * (m1 n : ℝ) / n) atTop (𝓝 c) := by
    have := hm.sub (rseq_div_tendsto.const_mul 2)
    rw [mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [hrm] with k hk
    simp only [m1]
    rw [Nat.cast_sub hk]; ring
  have hm1N : ∀ n, m1 n ≤ n.choose 2 := fun n => (Nat.sub_le _ _).trans (hmN n)
  have hE1m := E1 hc m (hkeyall m hm hmN)
  have hE1m1 := E1 hc m1 (hkeyall m1 hm1 hm1N)
  have h3 := sprinkle_term_tendsto hβ
  have hsum := (hE1m.add hE1m1).add h3
  rw [add_zero, add_zero] at hsum
  refine tendsto_zero_of_le (fun k => probability_nonneg _ _ _) ?_ hsum
  -- size condition
  have hsize : ∀ᶠ n : ℕ in atTop, (1 + 2 * (rseq n : ℝ)) * ((⌈Dc c * Real.log n⌉₊ : ℝ) - 1) ≤ β * n := by
    have hD := Dc_pos hc
    have hlim : Tendsto (fun n : ℕ => (3 * Dc c) * (Real.log n ^ 1 / n) +
        (2 * Dc c) * (Real.log n ^ 3 / n)) atTop (𝓝 ((3 * Dc c) * 0 + (2 * Dc c) * 0)) :=
      ((log_pow_div_tendsto 1).const_mul _).add ((log_pow_div_tendsto 3).const_mul _)
    rw [mul_zero, mul_zero, add_zero] at hlim
    filter_upwards [hlim.eventually (eventually_lt_nhds hβ), eventually_gt_atTop 1] with k hk hk1
    have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hL : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk1.le)
    have hc1 : ((⌈Dc c * Real.log k⌉₊ : ℕ) : ℝ) - 1 ≤ Dc c * Real.log k := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ Dc c * Real.log k); linarith
    have hc0 : 0 ≤ ((⌈Dc c * Real.log k⌉₊ : ℕ) : ℝ) - 1 := by
      have : 0 < Dc c * Real.log k := mul_pos hD (Real.log_pos (by exact_mod_cast hk1))
      have h1 : (1:ℝ) ≤ ⌈Dc c * Real.log k⌉₊ := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 (by
          intro h0; have := Nat.ceil_eq_zero.1 h0; linarith)
      linarith
    have hr := rseq_le k
    calc (1 + 2 * (rseq k : ℝ)) * ((⌈Dc c * Real.log k⌉₊ : ℝ) - 1)
        ≤ (3 + 2 * Real.log k ^ 2) * (Dc c * Real.log k) :=
          mul_le_mul (by linarith) hc1 hc0 (by positivity)
      _ = ((3 * Dc c) * (Real.log k ^ 1 / k) + (2 * Dc c) * (Real.log k ^ 3 / k)) * k := by
          field_simp
      _ ≤ β * k := mul_le_mul_of_nonneg_right hk.le hk0.le
  filter_upwards [hrm, hsize, eventually_gt_atTop 1] with k hk hks hk1
  have hs1 : 1 ≤ ⌈Dc c * Real.log k⌉₊ := by
    have : 0 < Dc c * Real.log k := mul_pos (Dc_pos hc) (Real.log_pos (by exact_mod_cast hk1))
    exact Nat.one_le_iff_ne_zero.2 (by intro h0; have := Nat.ceil_eq_zero.1 h0; linarith)
  have hmk : m k = m1 k + rseq k := by simp only [m1]; omega
  have hb := E2_bound (n := k) (m1 k) (rseq k) (by rw [← hmk]; exact hmN k) hs1
    (B := β * k) (by positivity) hks
  rw [← hmk] at hb
  exact hb

end SuperAssembly

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

section SuperAssembly2
variable {n : ℕ}

lemma Xsum_CIP {m : ℕ → ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (hm : Tendsto (fun n => 2 * (m n : ℝ) / n) atTop (𝓝 c)) (hmN : ∀ n, m n ≤ n.choose 2)
    (j : ℕ) : CIP m (fun n G => ∑ s ∈ range j, (Ncount s G : ℝ) / n)
      (∑ s ∈ range j, (s:ℝ) * μc c s) := by
  refine CIP_sum _ (fun s _ => ?_)
  rcases Nat.eq_zero_or_pos s with h0 | hs
  · subst h0
    exact CIP_congr (fun k G _ => by rw [Ncount_zero]; simp) (by simp)
      (CIP_of_tendsto_const (a := fun _ => (0:ℝ)) tendsto_const_nhds)
  · exact F1 hc0 hm hmN s hs

lemma Bcount_diff (G : Edges n) {K s1 : ℕ} (hKs : K ≤ s1) {β : ℝ} (hs1 : (s1:ℝ) ≤ β * n) :
    0 ≤ (Bcount K G : ℝ) - Bcount s1 G ∧ (Bcount K G : ℝ) - Bcount s1 G ≤ Mcount β K G := by
  classical
  have hsub : univ.filter (fun v : Fin n => s1 ≤ (comp G v).card) ⊆
      univ.filter (fun v : Fin n => K ≤ (comp G v).card) := by
    intro v hv; simp only [mem_filter, mem_univ, true_and] at hv ⊢; omega
  have h1 : (Bcount s1 G : ℝ) ≤ Bcount K G := by
    unfold Bcount; exact_mod_cast card_le_card hsub
  refine ⟨by linarith, ?_⟩
  unfold Bcount Mcount
  rw [← Nat.cast_sub (card_le_card hsub), ← card_sdiff_of_subset hsub]
  exact_mod_cast card_le_card (fun v hv => by
    simp only [Finset.mem_sdiff, mem_filter, mem_univ, true_and, not_le] at hv ⊢
    refine ⟨hv.1, ?_⟩
    have : ((comp G v).card : ℝ) < s1 := by exact_mod_cast hv.2
    linarith)

lemma Bcount_eq_Lmax {G : Edges n} {s1 : ℕ} (hA : ¬ EvA s1 G) (hpos : 0 < Bcount s1 G) :
    Bcount s1 G = Lmax G ∧ s1 ≤ Lmax G := by
  classical
  obtain ⟨v0, hv0⟩ : ∃ v0, s1 ≤ (comp G v0).card := by
    unfold Bcount at hpos
    obtain ⟨v, hv⟩ := card_pos.1 hpos
    exact ⟨v, (mem_filter.1 hv).2⟩
  have hset : univ.filter (fun w : Fin n => s1 ≤ (comp G w).card) = comp G v0 := by
    ext w
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hw
      by_contra hnot
      exact hA ⟨v0, w, hv0, hw, fun h => hnot (mem_comp.2 h)⟩
    · intro hw; rw [comp_eq_of_mem hw]; exact hv0
  have hB : Bcount s1 G = (comp G v0).card := by unfold Bcount; rw [hset]
  have hn : 0 < n := Fin.pos v0
  have hL : Lmax G = (comp G v0).card := by
    apply le_antisymm _ (comp_card_le_Lmax G v0)
    obtain ⟨u, hu⟩ := exists_Lmax G hn
    rw [← hu]
    by_cases hus : s1 ≤ (comp G u).card
    · have : u ∈ comp G v0 := by
        have := hset ▸ (mem_filter.2 ⟨mem_univ u, hus⟩ : u ∈ univ.filter
          (fun w : Fin n => s1 ≤ (comp G w).card))
        exact this
      rw [comp_eq_of_mem this]
    · omega
  exact ⟨by rw [hB, hL], by rw [hL]; exact hv0⟩

theorem part_a_gt1 {m : ℕ → ℕ} {c : ℝ} (hc : 1 < c)
    (hm : Tendsto (fun n => 2 * (m n : ℝ) / n) atTop (𝓝 c)) (hmN : ∀ n, m n ≤ n.choose 2)
    (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => probability n (m n) fun G =>
      ε < |(outsideCount G k : ℝ) / (n : ℝ) - finiteTreeTail c k|) atTop (𝓝 0) := by
  classical
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨β, hβ, hβ4, hkey⟩ := key_bound hc
  obtain ⟨T, hT1, hT⟩ := Tm_lt_one hc
  have hu : HasSum (fun s : ℕ => (s:ℝ) * μc c s) T := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    exact hasSum_of_eq hT (fun j => u_eq_bw c (j + 1) (by omega))
  have hunn : ∀ s : ℕ, 0 ≤ (s:ℝ) * μc c s := fun s => by unfold μc; positivity
  have hftt := ftt_eq hT k hk
  have hE2 := E2_tendsto hc hβ hkey m hm hmN
  have hE1 := E1 hc m (hkey m hm hmN)
  have hMc := ex_Mcount_le hc m (hkey m hm hmN)
  refine tendsto_zero_of_ev_le (fun _ => probability_nonneg _ _ _) (fun δ hδ => ?_)
  set ρ' := min (ε / 4) ((1 - T) / 2) with hρ'def
  have hρ' : 0 < ρ' := lt_min (by linarith) (by linarith)
  -- choose K
  have htail : Tendsto (fun K => T - ∑ s ∈ range K, (s:ℝ) * μc c s) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := T)).sub hu.tendsto_sum_nat
    rwa [sub_self] at this
  obtain ⟨K, hK⟩ := ((htail.eventually (eventually_lt_nhds (by linarith : (0:ℝ) < ε / 4))).and
    (((tq_tendsto hc).eventually (eventually_lt_nhds (by positivity : (0:ℝ) < δ * ρ' / 8))).and
      ((eventually_ge_atTop k).and (eventually_ge_atTop 1)))).exists
  obtain ⟨hKtail, hKtq, hKk, hK1⟩ := hK
  have hXK := Xsum_CIP hc0 hm hmN K ρ' hρ'
  have hXk := Xsum_CIP hc0 hm hmN k (ε / 4) (by linarith)
  have hs1lim : Tendsto (fun n : ℕ => ⌈Dc c * Real.log n⌉₊) atTop atTop := by
    refine tendsto_nat_ceil_atTop.comp ?_
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (Dc_pos hc)
  have hs1β : ∀ᶠ n : ℕ in atTop, ((⌈Dc c * Real.log n⌉₊ : ℕ) : ℝ) ≤ β * n := by
    have hlim := ((log_pow_div_tendsto 1).const_mul (Dc c)).add tendsto_one_div_atTop_nhds_zero_nat
    rw [mul_zero, add_zero] at hlim
    filter_upwards [hlim.eventually (eventually_lt_nhds hβ), eventually_gt_atTop 1] with j hj hj1
    have hj0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hL : 0 ≤ Real.log j := Real.log_nonneg (by exact_mod_cast hj1.le)
    have := Nat.ceil_lt_add_one (by have := Dc_pos hc; positivity : 0 ≤ Dc c * Real.log j)
    have e : Dc c * (Real.log j ^ 1 / j) + 1 / j = (Dc c * Real.log j + 1) / j := by
      field_simp
    rw [e, div_lt_iff₀ hj0] at hj
    linarith
  filter_upwards [hE2.eventually (eventually_le_nhds (by positivity : (0:ℝ) < δ / 8)),
    hE1.eventually (eventually_le_nhds (by positivity : (0:ℝ) < δ / 8)),
    hXK.eventually (eventually_le_nhds (by positivity : (0:ℝ) < δ / 8)),
    hXk.eventually (eventually_le_nhds (by positivity : (0:ℝ) < δ / 8)),
    hMc, hs1lim.eventually (eventually_ge_atTop K), hs1β, eventually_gt_atTop 0]
    with j hj1 hj2 hj3 hj4 hj5 hj6 hj7 hj8
  set s1 := ⌈Dc c * Real.log j⌉₊
  have hj0 : (0:ℝ) < j := by exact_mod_cast hj8
  -- the Markov term
  have hMark : probability j (m j) (fun G => ρ' ≤ (Mcount β K G : ℝ) / j) ≤ δ / 8 := by
    have := markov (n := j) (m := m j) (f := fun G : Edges j => (Mcount β K G : ℝ) / j) (fun G _ => by positivity) hρ'
    refine this.trans ?_
    have hex : ex j (m j) (fun G => (Mcount β K G : ℝ) / j) ≤ tq c K := by
      rw [show (fun G : Edges j => (Mcount β K G : ℝ) / j) =
        fun G => (1 / (j:ℝ)) * (Mcount β K G : ℝ) from funext (fun G => by ring), ex_const_mul]
      have := hj5 K hK1
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hj0]; linarith
    rw [div_le_iff₀ hρ']
    calc ex j (m j) (fun G => (Mcount β K G : ℝ) / j) ≤ tq c K := hex
      _ ≤ δ * ρ' / 8 := hKtq.le
      _ = δ / 8 * ρ' := by ring
  -- pointwise inclusion
  have hpt : ∀ G ∈ Ω j (m j), ε < |(outsideCount G k : ℝ) / j - finiteTreeTail c k| →
      EvA s1 G ∨
        ρ' ≤ |(∑ s ∈ range K, (Ncount s G : ℝ) / j) - ∑ s ∈ range K, (s:ℝ) * μc c s| ∨
        ε / 4 ≤ |(∑ s ∈ range k, (Ncount s G : ℝ) / j) - ∑ s ∈ range k, (s:ℝ) * μc c s| ∨
        ρ' ≤ (Mcount β K G : ℝ) / j := by
    intro G _ hG
    by_contra hno
    push Not at hno
    obtain ⟨hA, hXKG, hXkG, hMG⟩ := hno
    have hpart := partition G K
    have hpartk := partition G k
    have hdiff := Bcount_diff G hj6 hj7
    have haK : ∑ s ∈ range K, (s:ℝ) * μc c s ≤ T := sum_le_hasSum _ (fun s _ => hunn s) hu
    -- Bcount s1 > 0
    have hpos : 0 < Bcount s1 G := by
      by_contra h0
      push Not at h0
      have h00 : Bcount s1 G = 0 := by omega
      rw [h00] at hdiff
      simp only [Nat.cast_zero, sub_zero] at hdiff
      have h1 : (Bcount K G : ℝ) / j ≤ (Mcount β K G : ℝ) / j :=
        div_le_div_of_nonneg_right hdiff.2 hj0.le
      have h2 : (∑ s ∈ range K, (Ncount s G : ℝ) / j) = 1 - (Bcount K G : ℝ) / j := by
        rw [← sum_div]; field_simp; linarith
      have := lt_of_abs_lt hXKG
      have hρ2 : ρ' ≤ (1 - T) / 2 := min_le_right _ _
      linarith
    obtain ⟨hBL, hs1L⟩ := Bcount_eq_Lmax hA hpos
    have hkL : k ≤ Lmax G := le_trans hKk (le_trans hj6 hs1L)
    have hoc : (outsideCount G k : ℝ) = (Bcount k G : ℝ) - Bcount s1 G := by
      rw [oc_eq, if_pos hkL, hBL]
    have hXk' : (∑ s ∈ range k, (Ncount s G : ℝ) / j) = 1 - (Bcount k G : ℝ) / j := by
      rw [← sum_div]; field_simp; linarith
    have hXK' : (∑ s ∈ range K, (Ncount s G : ℝ) / j) = 1 - (Bcount K G : ℝ) / j := by
      rw [← sum_div]; field_simp; linarith
    have key : (outsideCount G k : ℝ) / j - finiteTreeTail c k =
        ((∑ s ∈ range K, (Ncount s G : ℝ) / j) - ∑ s ∈ range K, (s:ℝ) * μc c s) -
        ((∑ s ∈ range k, (Ncount s G : ℝ) / j) - ∑ s ∈ range k, (s:ℝ) * μc c s) +
        ((Bcount K G : ℝ) - Bcount s1 G) / j - (T - ∑ s ∈ range K, (s:ℝ) * μc c s) := by
      rw [hoc, hftt, hXk', hXK']; field_simp; ring
    rw [key] at hG
    have hd1 : ((Bcount K G : ℝ) - Bcount s1 G) / j ≤ (Mcount β K G : ℝ) / j :=
      div_le_div_of_nonneg_right hdiff.2 hj0.le
    have hd0 : 0 ≤ ((Bcount K G : ℝ) - Bcount s1 G) / j := div_nonneg hdiff.1 hj0.le
    have htl : 0 ≤ T - ∑ s ∈ range K, (s:ℝ) * μc c s := by linarith
    have hρ1 : ρ' ≤ ε / 4 := min_le_left _ _
    have hA' := abs_lt.1 hXKG
    have hB' := abs_lt.1 hXkG
    rcases lt_abs.1 hG with h | h <;> linarith
  calc probability j (m j) (fun G => ε < |(outsideCount G k : ℝ) / j - finiteTreeTail c k|)
      ≤ probability j (m j) (fun G => EvA s1 G ∨
        (ρ' ≤ |(∑ s ∈ range K, (Ncount s G : ℝ) / j) - ∑ s ∈ range K, (s:ℝ) * μc c s| ∨
        (ε / 4 ≤ |(∑ s ∈ range k, (Ncount s G : ℝ) / j) - ∑ s ∈ range k, (s:ℝ) * μc c s| ∨
        ρ' ≤ (Mcount β K G : ℝ) / j))) := probability_mono hpt
    _ ≤ probability j (m j) (EvA s1) +
        (probability j (m j) (fun G => ρ' ≤ |(∑ s ∈ range K, (Ncount s G : ℝ) / j) -
            ∑ s ∈ range K, (s:ℝ) * μc c s|) +
        (probability j (m j) (fun G => ε / 4 ≤ |(∑ s ∈ range k, (Ncount s G : ℝ) / j) -
            ∑ s ∈ range k, (s:ℝ) * μc c s|) +
        probability j (m j) (fun G => ρ' ≤ (Mcount β K G : ℝ) / j))) := by
        refine (probability_or_le _ _ _).trans (add_le_add le_rfl ?_)
        refine (probability_or_le _ _ _).trans (add_le_add le_rfl ?_)
        exact probability_or_le _ _ _
    _ ≤ δ / 8 + (δ / 8 + (δ / 8 + δ / 8)) := by
        refine add_le_add hj1 (add_le_add hj3 (add_le_add hj4 hMark))
    _ ≤ δ := by linarith

end SuperAssembly2

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

/-! ## Critical window: tail asymptotics of the Borel(1) law -/

section Tails

noncomputable def ip (x : ℝ) : ℝ := (x ^ ((3:ℝ)/2))⁻¹

lemma ip_eq {x : ℝ} (hx : 0 < x) : ip x = 1 / (x * Real.sqrt x) := by
  unfold ip
  rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]
  exact (one_div _).symm

lemma ip_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ip x := by
  unfold ip; positivity

/-- telescoping lower bound -/
lemma tele_lo {x : ℝ} (hx : 1 ≤ x) :
    2 * (1 / Real.sqrt x - 1 / Real.sqrt (x + 1)) ≤ ip x := by
  have hx0 : 0 < x := by linarith
  have h1 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have h2 : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.2 (by linarith)
  have hle : Real.sqrt x ≤ Real.sqrt (x + 1) := Real.sqrt_le_sqrt (by linarith)
  have hsq1 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  have hsq2 : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  rw [ip_eq hx0]
  have hb : Real.sqrt (x + 1) - Real.sqrt x ≤ 1 / (2 * Real.sqrt x) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have e : 2 * (1 / Real.sqrt x - 1 / Real.sqrt (x + 1)) =
      2 * (Real.sqrt (x + 1) - Real.sqrt x) / (Real.sqrt x * Real.sqrt (x + 1)) := by
    field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  calc 2 * (Real.sqrt (x + 1) - Real.sqrt x) * (x * Real.sqrt x)
      ≤ 2 * (1 / (2 * Real.sqrt x)) * (x * Real.sqrt x) := by gcongr
    _ = x := by field_simp
    _ = 1 * (Real.sqrt x * Real.sqrt x) := by rw [one_mul, ← sq, hsq1]
    _ ≤ 1 * (Real.sqrt x * Real.sqrt (x + 1)) := by gcongr

/-- telescoping upper bound -/
lemma tele_hi {x : ℝ} (hx : 2 ≤ x) :
    ip x ≤ 2 * (1 / Real.sqrt (x - 1) - 1 / Real.sqrt x) := by
  have hx0 : 0 < x := by linarith
  have h1 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have h2 : 0 < Real.sqrt (x - 1) := Real.sqrt_pos.2 (by linarith)
  have hle : Real.sqrt (x - 1) ≤ Real.sqrt x := Real.sqrt_le_sqrt (by linarith)
  have hsq1 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  have hsq2 : Real.sqrt (x - 1) ^ 2 = x - 1 := Real.sq_sqrt (by linarith)
  rw [ip_eq hx0]
  have hb : 1 / (2 * Real.sqrt x) ≤ Real.sqrt x - Real.sqrt (x - 1) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have e : 2 * (1 / Real.sqrt (x - 1) - 1 / Real.sqrt x) =
      2 * (Real.sqrt x - Real.sqrt (x - 1)) / (Real.sqrt (x - 1) * Real.sqrt x) := by
    field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  calc 1 * (Real.sqrt (x - 1) * Real.sqrt x) ≤ 1 * (Real.sqrt x * Real.sqrt x) := by gcongr
    _ = x := by rw [one_mul, ← sq, hsq1]
    _ = 2 * (1 / (2 * Real.sqrt x)) * (x * Real.sqrt x) := by field_simp
    _ ≤ 2 * (Real.sqrt x - Real.sqrt (x - 1)) * (x * Real.sqrt x) := by gcongr

lemma summable_ip_shift (K : ℕ) : Summable (fun t : ℕ => ip ((t + K : ℕ) : ℝ)) := by
  have := (Real.summable_nat_rpow_inv (p := (3:ℝ)/2)).2 (by norm_num)
  exact (summable_nat_add_iff K).2 this

lemma tail_lo (K : ℕ) (hK : 1 ≤ K) : 2 / Real.sqrt K ≤ ∑' t, ip ((t + K : ℕ) : ℝ) := by
  have hs := summable_ip_shift K
  have hlim := hs.hasSum.tendsto_sum_nat
  set f : ℕ → ℝ := fun t => -(2 * (1 / Real.sqrt ((t:ℝ) + K)))
  have hφ : Tendsto (fun M : ℕ => f M - f 0) atTop (𝓝 (2 / Real.sqrt K)) := by
    have h1 : Tendsto (fun M : ℕ => Real.sqrt ((M:ℝ) + K)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun M : ℕ => 1 / Real.sqrt ((M:ℝ) + K)) atTop (𝓝 0) := by
      refine (h1.inv_tendsto_atTop).congr (fun M => ?_)
      simp only [Pi.inv_apply, one_div]
    have h3 : Tendsto (fun M : ℕ => -(2 * (1 / Real.sqrt ((M:ℝ) + K))) + 2 * (1 / Real.sqrt K))
        atTop (𝓝 (-(2 * 0) + 2 * (1 / Real.sqrt K))) := ((h2.const_mul 2).neg).add tendsto_const_nhds
    rw [mul_zero, neg_zero, zero_add] at h3
    rw [show (2 / Real.sqrt K) = 2 * (1 / Real.sqrt K) by ring]
    refine h3.congr (fun M => ?_)
    simp only [f, Nat.cast_zero, zero_add]; ring
  refine le_of_tendsto_of_tendsto' hφ hlim (fun M => ?_)
  rw [← Finset.sum_range_sub f M]
  refine sum_le_sum (fun t _ => ?_)
  have h1 : (1:ℝ) ≤ ((t + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t + K)
  have := tele_lo h1
  simp only [f]
  push_cast at this ⊢
  have e : (t:ℝ) + 1 + K = (t:ℝ) + K + 1 := by ring
  rw [e]; linarith

lemma tail_hi (K : ℕ) (hK : 2 ≤ K) : ∑' t, ip ((t + K : ℕ) : ℝ) ≤ 2 / Real.sqrt ((K:ℝ) - 1) := by
  have hs := summable_ip_shift K
  refine le_of_tendsto' hs.hasSum.tendsto_sum_nat (fun M => ?_)
  set f : ℕ → ℝ := fun t => -(2 * (1 / Real.sqrt ((t:ℝ) + K - 1)))
  have hterm : ∀ t : ℕ, ip ((t + K : ℕ) : ℝ) ≤ f (t + 1) - f t := by
    intro t
    have h2 : (2:ℝ) ≤ ((t + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ t + K)
    have := tele_hi h2
    simp only [f]
    push_cast at this ⊢
    have e : (t:ℝ) + 1 + K - 1 = (t:ℝ) + K := by ring
    rw [e]; linarith
  calc ∑ t ∈ range M, ip ((t + K : ℕ) : ℝ) ≤ ∑ t ∈ range M, (f (t + 1) - f t) :=
        sum_le_sum (fun t _ => hterm t)
    _ = f M - f 0 := Finset.sum_range_sub f M
    _ ≤ 2 / Real.sqrt ((K:ℝ) - 1) := by
        simp only [f, Nat.cast_zero, zero_add]
        have : 0 ≤ 2 * (1 / Real.sqrt ((M:ℝ) + K - 1)) := by positivity
        have e : 2 / Real.sqrt ((K:ℝ) - 1) = 2 * (1 / Real.sqrt ((K:ℝ) - 1)) := by ring
        linarith

/-- general tail asymptotics for `a_s ~ L s^{-3/2}` -/
lemma tail_asymp {a : ℕ → ℝ} (ha0 : ∀ s, 0 ≤ a s) {L : ℝ} (hL : 0 < L)
    (ha : Tendsto (fun s : ℕ => a s * (s:ℝ) ^ ((3:ℝ)/2)) atTop (𝓝 L)) :
    Tendsto (fun K : ℕ => Real.sqrt K * ∑' t, a (t + K)) atTop (𝓝 (2 * L)) := by
  -- termwise comparison with `ip`
  have hcmp : ∀ ε > 0, ∃ S0 : ℕ, 2 ≤ S0 ∧ ∀ s, S0 ≤ s →
      (L - ε) * ip s ≤ a s ∧ a s ≤ (L + ε) * ip s := by
    intro ε hε
    obtain ⟨S0, hS0⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 ha) ε hε)
    refine ⟨max S0 2, le_max_right _ _, fun s hs => ?_⟩
    have h := hS0 s (le_of_max_le_left hs)
    rw [Real.dist_eq, abs_lt] at h
    have hs1 : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    have hp : (0:ℝ) < (s:ℝ) ^ ((3:ℝ)/2) := Real.rpow_pos_of_pos hs1 _
    have hai : a s = (a s * (s:ℝ) ^ ((3:ℝ)/2)) * ip s := by
      unfold ip; field_simp
    have hip : 0 ≤ ip s := ip_nonneg (Nat.cast_nonneg s)
    rw [hai]
    constructor
    · exact mul_le_mul_of_nonneg_right (by linarith) hip
    · exact mul_le_mul_of_nonneg_right (by linarith) hip
  have hsumm : ∀ K, Summable (fun t => a (t + K)) := by
    intro K
    obtain ⟨S0, _, hS⟩ := hcmp 1 one_pos
    have h1 : Summable (fun t : ℕ => (L + 1) * ip ((t + (K + S0) : ℕ) : ℝ)) :=
      (summable_ip_shift (K + S0)).mul_left _
    have h2 : Summable (fun t : ℕ => a (t + (K + S0))) :=
      Summable.of_nonneg_of_le (fun t => ha0 _) (fun t => (hS _ (by omega)).2) h1
    exact (summable_nat_add_iff S0 (f := fun t => a (t + K))).1 (h2.congr (fun t => by
      show a (t + (K + S0)) = a (t + S0 + K); rw [show t + S0 + K = t + (K + S0) by ring]))
  rw [tendsto_order]
  constructor
  · intro b hb
    set ε := min (L / 2) ((2 * L - b) / 4) with hεdef
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    obtain ⟨S0, hS02, hS⟩ := hcmp ε hε
    filter_upwards [eventually_ge_atTop S0] with K hK
    have hK1 : 1 ≤ K := by omega
    have hKpos : (0:ℝ) < Real.sqrt K := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < K))
    have hlow : (L - ε) * ∑' t, ip ((t + K : ℕ) : ℝ) ≤ ∑' t, a (t + K) := by
      rw [← tsum_mul_left]
      exact Summable.tsum_le_tsum (fun t => (hS _ (by omega)).1)
        ((summable_ip_shift K).mul_left _) (hsumm K)
    have hLe : 0 ≤ L - ε := by have : ε ≤ L / 2 := min_le_left _ _; linarith
    have ht := tail_lo K hK1
    have h2 : (L - ε) * (2 / Real.sqrt K) ≤ ∑' t, a (t + K) :=
      le_trans (mul_le_mul_of_nonneg_left ht hLe) hlow
    have h3 : 2 * (L - ε) ≤ Real.sqrt K * ∑' t, a (t + K) := by
      have := mul_le_mul_of_nonneg_left h2 hKpos.le
      rw [show Real.sqrt K * ((L - ε) * (2 / Real.sqrt K)) = 2 * (L - ε) by field_simp] at this
      exact this
    have : ε ≤ (2 * L - b) / 4 := min_le_right _ _
    linarith
  · intro b hb
    set ε := (b - 2 * L) / 8 with hεdef
    have hε : 0 < ε := by linarith
    obtain ⟨S0, hS02, hS⟩ := hcmp ε hε
    have hratio : Tendsto (fun K : ℕ => 2 * (L + ε) * (Real.sqrt K / Real.sqrt ((K:ℝ) - 1))) atTop
        (𝓝 (2 * (L + ε) * 1)) := by
      refine tendsto_const_nhds.mul ?_
      have h1 : Tendsto (fun K : ℕ => (K:ℝ) / ((K:ℝ) - 1)) atTop (𝓝 1) := by
        have := tendsto_natCast_div_add_atTop (𝕜 := ℝ) (-1 : ℝ)
        refine this.congr (fun K => by ring_nf)
      have h2 := (Real.continuous_sqrt.tendsto 1).comp h1
      rw [Real.sqrt_one] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 1] with K hK
      have : (1:ℝ) < K := by exact_mod_cast hK
      simp only [Function.comp]
      rw [Real.sqrt_div (by positivity)]
    rw [mul_one] at hratio
    filter_upwards [eventually_ge_atTop S0, hratio.eventually (eventually_lt_nhds (by linarith :
      2 * (L + ε) < b))] with K hK hKr
    have hK2 : 2 ≤ K := le_trans hS02 hK
    have hKpos : (0:ℝ) ≤ Real.sqrt K := Real.sqrt_nonneg _
    have hup : ∑' t, a (t + K) ≤ (L + ε) * ∑' t, ip ((t + K : ℕ) : ℝ) := by
      rw [← tsum_mul_left]
      exact Summable.tsum_le_tsum (fun t => (hS _ (by omega)).2) (hsumm K)
        ((summable_ip_shift K).mul_left _)
    have ht := tail_hi K hK2
    have h2 : ∑' t, a (t + K) ≤ (L + ε) * (2 / Real.sqrt ((K:ℝ) - 1)) :=
      le_trans hup (mul_le_mul_of_nonneg_left ht (by linarith))
    have h3 : Real.sqrt K * ∑' t, a (t + K) ≤ 2 * (L + ε) * (Real.sqrt K / Real.sqrt ((K:ℝ) - 1)) := by
      have := mul_le_mul_of_nonneg_left h2 hKpos
      calc Real.sqrt K * ∑' t, a (t + K) ≤ Real.sqrt K * ((L + ε) * (2 / Real.sqrt ((K:ℝ) - 1))) := this
        _ = 2 * (L + ε) * (Real.sqrt K / Real.sqrt ((K:ℝ) - 1)) := by ring
    linarith

end Tails

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

/-! ## Critical window: moments of tree-component counts at `m = n/2` -/

section CritMoments
variable {n : ℕ}

lemma prod_one_sub_ge (x : ℕ → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (k : ℕ) :
    1 - ∑ i ∈ range k, x i ≤ ∏ i ∈ range k, (1 - x i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, prod_range_succ]
    have h1 : 0 ≤ 1 - x k := by linarith [hx1 k]
    have h2 : (1 - ∑ i ∈ range k, x i) * (1 - x k) ≤ (∏ i ∈ range k, (1 - x i)) * (1 - x k) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : 0 ≤ ∑ i ∈ range k, x i := sum_nonneg (fun i _ => hx0 i)
    nlinarith [hx0 k]

lemma exp_le_one_add_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ 1 + 2 * x := by
  have := Real.exp_bound' h0 h1 (n := 1) one_pos
  simp at this
  linarith

lemma q1_add_le (N m j j' : ℕ) (hjm : j + j' ≤ m) (hmN : m ≤ N) :
    q1 N m (j + j') ≤ q1 N m j * q1 N m j' := by
  unfold q1
  rw [prod_range_add]
  have hq0 : 0 ≤ ∏ i ∈ range j, (((m:ℝ) - i) / ((N:ℝ) - i)) := by
    refine prod_nonneg (fun i hi => ?_)
    have := mem_range.1 hi
    have h1 : (i:ℝ) ≤ m := by exact_mod_cast (by omega : i ≤ m)
    have h2 : (i:ℝ) < N := by exact_mod_cast (by omega : i < N)
    exact div_nonneg (by linarith) (by linarith)
  refine mul_le_mul_of_nonneg_left (prod_le_prod (fun i hi => ?_) (fun i hi => ?_)) hq0
  · have := mem_range.1 hi
    have h1 : ((j + i : ℕ) : ℝ) ≤ m := by exact_mod_cast (by omega : j + i ≤ m)
    have h2 : ((j + i : ℕ) : ℝ) < N := by exact_mod_cast (by omega : j + i < N)
    push_cast at h1 h2 ⊢
    exact div_nonneg (by linarith) (by linarith)
  · have := mem_range.1 hi
    have h1 : ((j + i : ℕ) : ℝ) ≤ m := by exact_mod_cast (by omega : j + i ≤ m)
    have h2 : ((j + i : ℕ) : ℝ) < N := by exact_mod_cast (by omega : j + i < N)
    have h3 : (m:ℝ) ≤ N := by exact_mod_cast hmN
    push_cast at h1 h2 ⊢
    have hj0 : (0:ℝ) ≤ j := by positivity
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- lower bound for `q2` -/
lemma q2_lower {N m a j : ℕ} (hjm : j ≤ m) (hja : j ≤ a) (haN : a < N) (ham : a + m ≤ N + j)
    (hx : ((m:ℝ) - j) / ((N:ℝ) - a) ≤ 1/2) :
    Real.exp (-(((a:ℝ) - j) * (((m:ℝ) - j) / ((N:ℝ) - a))) -
        2 * (((a:ℝ) - j) * (((m:ℝ) - j) / ((N:ℝ) - a)) ^ 2)) ≤ q2 N m a j := by
  have hb := (q2_bounds hjm hja haN ham).1
  have hx0 : 0 ≤ ((m:ℝ) - j) / ((N:ℝ) - a) := by
    have : (j:ℝ) ≤ m := by exact_mod_cast hjm
    have : (a:ℝ) < N := by exact_mod_cast haN
    exact div_nonneg (by linarith) (by linarith)
  refine le_trans ?_ hb
  have h1 := exp_le_one_sub hx0 hx
  calc Real.exp (-(((a:ℝ) - j) * (((m:ℝ) - j) / ((N:ℝ) - a))) -
        2 * (((a:ℝ) - j) * (((m:ℝ) - j) / ((N:ℝ) - a)) ^ 2))
      = Real.exp (-(((m:ℝ) - j) / ((N:ℝ) - a)) - 2 * (((m:ℝ) - j) / ((N:ℝ) - a)) ^ 2) ^ (a - j) := by
        rw [← Real.exp_nat_mul, Nat.cast_sub hja]; congr 1; ring
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1 _

/-- the key real inequality for a single tree component -/
lemma single_exp_bound (n s : ℝ) (hn : 64 ≤ n) (hs : 1 ≤ s) (hsn : 32 * s ^ 2 ≤ n) (m : ℝ)
    (hm1 : (n - 1) / 2 ≤ m) (hm2 : m ≤ n / 2) :
    (s * n - s * (s + 1) / 2 - (s - 1)) * ((m - (s - 1)) / (n * (n - 1) / 2 - (s * n - s * (s + 1) / 2))) +
      2 * ((s * n - s * (s + 1) / 2 - (s - 1)) *
        ((m - (s - 1)) / (n * (n - 1) / 2 - (s * n - s * (s + 1) / 2))) ^ 2)
      ≤ s + 29 * s ^ 2 / n := by
  have hn0 : 0 < n := by linarith
  have hs8 : 8 * s ≤ n := by nlinarith
  set D := n * (n - 1) / 2 - (s * n - s * (s + 1) / 2) with hD
  have hDe : D = (n - s) * (n - s - 1) / 2 := by rw [hD]; ring
  have hDpos : n ^ 2 / 4 ≤ D := by rw [hDe]; nlinarith
  have hD0 : 0 < D := by nlinarith
  set A := s * n - s * (s + 1) / 2 - (s - 1) with hA
  have hA1 : A ≤ s * n - s ^ 2 / 2 := by rw [hA]; nlinarith
  have hA0 : 0 ≤ A := by rw [hA]; nlinarith
  set x := (m - (s - 1)) / D with hxdef
  have hx0 : 0 ≤ x := by rw [hxdef]; exact div_nonneg (by linarith) hD0.le
  have hx2 : x ≤ 2 / n := by
    rw [hxdef, div_le_div_iff₀ hD0 hn0]; nlinarith
  have hAx : A * x ≤ s + 5 * s ^ 2 / n := by
    rw [hxdef, mul_div_assoc', div_le_iff₀ hD0]
    have hmx : m - (s - 1) ≤ n / 2 := by linarith
    have hkey : (3.5 * s ^ 2 - s) * n ≥ 9 * s ^ 3 + 4 * s ^ 2 := by nlinarith
    have : A * (m - (s - 1)) ≤ (s * n - s ^ 2 / 2) * (n / 2) :=
      mul_le_mul hA1 hmx (by linarith) (by nlinarith)
    rw [hDe]
    have e : (s + 5 * s ^ 2 / n) * ((n - s) * (n - s - 1) / 2) - (s * n - s ^ 2 / 2) * (n / 2) =
        ((3.5 * s ^ 2 - s) * n ^ 2 - (9 * s ^ 3 + 4 * s ^ 2) * n + 5 * s ^ 4 + 5 * s ^ 3) / (2 * n) := by
      field_simp; ring
    have hnum : 0 ≤ ((3.5 * s ^ 2 - s) * n ^ 2 - (9 * s ^ 3 + 4 * s ^ 2) * n + 5 * s ^ 4 + 5 * s ^ 3) := by
      have : (3.5 * s ^ 2 - s) * n ^ 2 - (9 * s ^ 3 + 4 * s ^ 2) * n =
          n * ((3.5 * s ^ 2 - s) * n - (9 * s ^ 3 + 4 * s ^ 2)) := by ring
      rw [this]
      have h1 : 0 ≤ n * ((3.5 * s ^ 2 - s) * n - (9 * s ^ 3 + 4 * s ^ 2)) :=
        mul_nonneg hn0.le (by linarith)
      have h2 : 0 ≤ 5 * s ^ 4 + 5 * s ^ 3 := by positivity
      linarith
    have : 0 ≤ (s + 5 * s ^ 2 / n) * ((n - s) * (n - s - 1) / 2) - (s * n - s ^ 2 / 2) * (n / 2) := by
      rw [e]; positivity
    linarith
  have hquad : 2 * (A * x ^ 2) ≤ 24 * s ^ 2 / n := by
    have h1 : 2 * (A * x ^ 2) = 2 * (A * x) * x := by ring
    rw [h1]
    calc 2 * (A * x) * x ≤ 2 * (s + 5 * s ^ 2 / n) * (2 / n) := by
          apply mul_le_mul (by linarith) hx2 hx0 (by positivity)
      _ = 4 * s / n + 20 * s ^ 2 / n ^ 2 := by field_simp; ring
      _ ≤ 4 * s ^ 2 / n + 20 * s ^ 2 / n := by
          gcongr
          · nlinarith
          · nlinarith
      _ = 24 * s ^ 2 / n := by ring
  have : A * x + 2 * (A * x ^ 2) ≤ s + 29 * s ^ 2 / n := by
    have : s + 5 * s ^ 2 / n + 24 * s ^ 2 / n = s + 29 * s ^ 2 / n := by ring
    linarith
  exact this

/-- the key real inequality for a pair -/
lemma pair_exp_bound (n σ : ℝ) (hn : 64 ≤ n) (hσ : 2 ≤ σ) (hσn : 32 * σ ^ 2 ≤ n) (m : ℝ)
    (hm1 : (n - 1) / 2 ≤ m) (hm2 : m ≤ n / 2) :
    σ - 5 * σ ^ 2 / n ≤ (σ * n - σ * (σ + 1) / 2 - (σ - 2)) * (m - (σ - 2)) / (n * (n - 1) / 2 - (σ - 2)) := by
  have hn0 : 0 < n := by linarith
  have hσ8 : 8 * σ ≤ n := by nlinarith
  have hN : 0 < n * (n - 1) / 2 - (σ - 2) := by nlinarith
  have hA : σ * n - σ ^ 2 ≤ σ * n - σ * (σ + 1) / 2 - (σ - 2) := by nlinarith
  have hM : (n - 1) / 2 - σ ≤ m - (σ - 2) := by linarith
  have hM0 : 0 ≤ (n - 1) / 2 - σ := by linarith
  have hA0 : 0 ≤ σ * n - σ ^ 2 := by nlinarith
  have hprod : (σ * n - σ ^ 2) * ((n - 1) / 2 - σ) ≤
      (σ * n - σ * (σ + 1) / 2 - (σ - 2)) * (m - (σ - 2)) := mul_le_mul hA hM hM0 (by linarith)
  have hNle : n * (n - 1) / 2 - (σ - 2) ≤ n * (n - 1) / 2 := by linarith
  have hN1 : 0 < n * (n - 1) / 2 := by nlinarith
  calc σ - 5 * σ ^ 2 / n ≤ (σ * n - σ ^ 2) * ((n - 1) / 2 - σ) / (n * (n - 1) / 2) := by
        rw [le_div_iff₀ hN1]
        have e : (σ * n - σ ^ 2) * ((n - 1) / 2 - σ) - (σ - 5 * σ ^ 2 / n) * (n * (n - 1) / 2) =
            σ ^ 2 * (n - 2 + σ) := by
          field_simp; ring
        have : 0 ≤ σ ^ 2 * (n - 2 + σ) := mul_nonneg (by positivity) (by linarith)
        linarith
    _ ≤ (σ * n - σ * (σ + 1) / 2 - (σ - 2)) * (m - (σ - 2)) / (n * (n - 1) / 2) :=
        div_le_div_of_nonneg_right hprod hN1.le
    _ ≤ _ := div_le_div_of_nonneg_left (le_trans (mul_nonneg hA0 hM0) hprod) hN hNle

end CritMoments

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

section CritMoments2
variable {n : ℕ}

lemma prod_one_sub_ge' (x : ℕ → ℝ) (k : ℕ) (hx0 : ∀ i ∈ range k, 0 ≤ x i)
    (hx1 : ∀ i ∈ range k, x i ≤ 1) : 1 - ∑ i ∈ range k, x i ≤ ∏ i ∈ range k, (1 - x i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, prod_range_succ]
    have hk0 := hx0 k (mem_range.2 (Nat.lt_succ_self k))
    have hk1 := hx1 k (mem_range.2 (Nat.lt_succ_self k))
    have ih' := ih (fun i hi => hx0 i (mem_range.2 (by have := mem_range.1 hi; omega)))
      (fun i hi => hx1 i (mem_range.2 (by have := mem_range.1 hi; omega)))
    have h1 : 0 ≤ 1 - x k := by linarith
    have h2 : (1 - ∑ i ∈ range k, x i) * (1 - x k) ≤ (∏ i ∈ range k, (1 - x i)) * (1 - x k) :=
      mul_le_mul_of_nonneg_right ih' h1
    have h3 : 0 ≤ ∑ i ∈ range k, x i :=
      sum_nonneg (fun i hi => hx0 i (mem_range.2 (by have := mem_range.1 hi; omega)))
    nlinarith

lemma a_cast (n s : ℕ) (hs : s ≤ n) :
    ((n.choose 2 - (n - s).choose 2 : ℕ) : ℝ) = (s:ℝ) * n - s * (s + 1) / 2 := by
  rw [Nat.cast_sub (Nat.choose_le_choose 2 (Nat.sub_le n s)), Nat.cast_choose_two,
    Nat.cast_choose_two, Nat.cast_sub hs]
  ring

lemma half_bounds (n : ℕ) : ((n:ℝ) - 1) / 2 ≤ ((n / 2 : ℕ) : ℝ) ∧ ((n / 2 : ℕ) : ℝ) ≤ n / 2 := by
  have h1 : (n / 2) * 2 ≤ n := Nat.div_mul_le_self n 2
  have h2 : n < (n / 2) * 2 + 2 := by omega
  have h1' : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast h1
  have h2' : (n:ℝ) < ((n / 2 : ℕ) : ℝ) * 2 + 2 := by exact_mod_cast h2
  have h3 : n ≤ (n / 2) * 2 + 1 := by omega
  have h3' : (n:ℝ) ≤ ((n / 2 : ℕ) : ℝ) * 2 + 1 := by exact_mod_cast h3
  constructor <;> linarith

lemma choose_lower (n s : ℕ) (hs : s ≤ n) (hn : 0 < n) :
    (n:ℝ) ^ s / s.factorial * (1 - (s:ℝ) ^ 2 / n) ≤ (n.choose s : ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hdesc : (n.choose s : ℝ) * s.factorial = ∏ i ∈ range s, ((n:ℝ) - i) := by
    have h1 : ((n.descFactorial s : ℕ) : ℝ) = ∏ i ∈ range s, ((n:ℝ) - i) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine prod_congr rfl (fun i hi => ?_)
      rw [Nat.cast_sub (by have := mem_range.1 hi; omega)]
    rw [← h1, Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
  have hprod : ∏ i ∈ range s, ((n:ℝ) - i) = (n:ℝ) ^ s * ∏ i ∈ range s, (1 - (i:ℝ) / n) := by
    rw [show (n:ℝ) ^ s = ∏ _i ∈ range s, (n:ℝ) by rw [prod_const, card_range], ← prod_mul_distrib]
    refine prod_congr rfl (fun i _ => ?_)
    field_simp
  have hge := prod_one_sub_ge' (fun i => (i:ℝ) / n) s (fun i _ => by positivity)
    (fun i hi => by
      have := mem_range.1 hi
      rw [div_le_one hn']; exact_mod_cast (by omega : i ≤ n))
  have hsum : ∑ i ∈ range s, (i:ℝ) / n ≤ (s:ℝ) ^ 2 / n := by
    calc ∑ i ∈ range s, (i:ℝ) / n ≤ ∑ _i ∈ range s, (s:ℝ) / n := by
          refine sum_le_sum (fun i hi => ?_)
          have := mem_range.1 hi
          exact div_le_div_of_nonneg_right (by exact_mod_cast this.le) hn'.le
      _ = (s:ℝ) ^ 2 / n := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  have hf : (0:ℝ) < s.factorial := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hf, hdesc, hprod]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

lemma q1_lower (n s : ℕ) (hn : 64 ≤ n) (hs : 1 ≤ s) (hsn : 32 * s ^ 2 ≤ n) :
    1 - 2 * (s:ℝ) ^ 2 / n ≤ (n:ℝ) ^ (s - 1) * q1 (n.choose 2) (n / 2) (s - 1) := by
  have hn' : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hsn' : 32 * (s:ℝ) ^ 2 ≤ n := by exact_mod_cast hsn
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hs8 : 8 * (s:ℝ) ≤ n := by nlinarith
  obtain ⟨hm1, hm2⟩ := half_bounds n
  have hN : ((n.choose 2 : ℕ) : ℝ) = n * ((n:ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
  unfold q1
  rw [show (n:ℝ) ^ (s - 1) = ∏ _i ∈ range (s - 1), (n:ℝ) by rw [prod_const, card_range],
    ← prod_mul_distrib]
  have hfac : ∀ i ∈ range (s - 1), 1 - 2 * (i:ℝ) / ((n:ℝ) - 1) ≤
      (n:ℝ) * (((n / 2 : ℕ) : ℝ) - i) / (((n.choose 2 : ℕ) : ℝ) - i) := by
    intro i hi
    have hi' := mem_range.1 hi
    have hiR : (i:ℝ) + 1 ≤ s := by exact_mod_cast (by omega : i + 1 ≤ s)
    rw [hN]
    have hNi : 0 < (n:ℝ) * ((n:ℝ) - 1) / 2 - i := by nlinarith
    rw [le_div_iff₀ hNi]
    have hn1 : (0:ℝ) < (n:ℝ) - 1 := by linarith
    rw [show (1 - 2 * (i:ℝ) / ((n:ℝ) - 1)) = ((n:ℝ) - 1 - 2 * i) / ((n:ℝ) - 1) by field_simp]
    rw [div_mul_eq_mul_div, div_le_iff₀ hn1]
    have hi0 : (0:ℝ) ≤ i := by positivity
    nlinarith
  calc 1 - 2 * (s:ℝ) ^ 2 / n ≤ 1 - ∑ i ∈ range (s - 1), 2 * (i:ℝ) / ((n:ℝ) - 1) := by
        have : ∑ i ∈ range (s - 1), 2 * (i:ℝ) / ((n:ℝ) - 1) ≤ 2 * (s:ℝ) ^ 2 / n := by
          calc ∑ i ∈ range (s - 1), 2 * (i:ℝ) / ((n:ℝ) - 1)
              ≤ ∑ _i ∈ range (s - 1), 2 * (s:ℝ) / ((n:ℝ) - 1) := by
                refine sum_le_sum (fun i hi => ?_)
                have := mem_range.1 hi
                have : (i:ℝ) ≤ s := by exact_mod_cast (by omega : i ≤ s)
                exact div_le_div_of_nonneg_right (by linarith) (by linarith)
            _ = ((s - 1 : ℕ) : ℝ) * (2 * (s:ℝ) / ((n:ℝ) - 1)) := by
                rw [sum_const, card_range, nsmul_eq_mul]
            _ ≤ 2 * (s:ℝ) ^ 2 / n := by
                rw [Nat.cast_sub hs]
                have hn1 : (0:ℝ) < (n:ℝ) - 1 := by linarith
                rw [mul_div_assoc', div_le_div_iff₀ hn1 (by linarith)]
                push_cast
                nlinarith
        linarith
    _ ≤ ∏ i ∈ range (s - 1), (1 - 2 * (i:ℝ) / ((n:ℝ) - 1)) := by
        refine prod_one_sub_ge' (fun i => 2 * (i:ℝ) / ((n:ℝ) - 1)) (s - 1) (fun i _ => ?_) (fun i hi => ?_)
        · have : (0:ℝ) < (n:ℝ) - 1 := by linarith
          positivity
        · have := mem_range.1 hi
          have : (i:ℝ) ≤ s := by exact_mod_cast (by omega : i ≤ s)
          rw [div_le_one (by linarith)]; linarith
    _ ≤ ∏ i ∈ range (s - 1), ((n:ℝ) * (((n / 2 : ℕ) : ℝ) - i) / (((n.choose 2 : ℕ) : ℝ) - i)) := by
        refine prod_le_prod (fun i hi => ?_) hfac
        have := mem_range.1 hi
        have : (i:ℝ) ≤ s := by exact_mod_cast (by omega : i ≤ s)
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
    _ = ∏ i ∈ range (s - 1), ((n:ℝ) * ((((n / 2 : ℕ) : ℝ) - i) / (((n.choose 2 : ℕ) : ℝ) - i))) := by
        refine prod_congr rfl (fun i _ => by ring)

end CritMoments2

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

section CritMoments3
variable {n : ℕ}

lemma crit_conds (n s : ℕ) (hn : 64 ≤ n) (hs : 1 ≤ s) (hsn : 32 * s ^ 2 ≤ n) :
    s - 1 ≤ n / 2 ∧ s - 1 ≤ n.choose 2 - (n - s).choose 2 ∧
      n.choose 2 - (n - s).choose 2 < n.choose 2 ∧
      (n.choose 2 - (n - s).choose 2) + n / 2 ≤ n.choose 2 + (s - 1) ∧ n / 2 ≤ n.choose 2 := by
  have hn' : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hsn' : 32 * (s:ℝ) ^ 2 ≤ n := by exact_mod_cast hsn
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hs8 : 8 * (s:ℝ) ≤ n := by nlinarith
  have hsn8 : 8 * s ≤ n := by exact_mod_cast hs8
  have ha := a_cast n s (by omega)
  have hN : ((n.choose 2 : ℕ) : ℝ) = n * ((n:ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
  obtain ⟨hm1, hm2⟩ := half_bounds n
  have hle : (n - s).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le n s)
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · have : ((s - 1 : ℕ) : ℝ) ≤ ((n.choose 2 - (n - s).choose 2 : ℕ) : ℝ) := by
      rw [ha, Nat.cast_sub hs]; push_cast; nlinarith
    exact_mod_cast this
  · have : 0 < (n - s).choose 2 := Nat.choose_pos (by omega)
    omega
  · have : (((n.choose 2 - (n - s).choose 2) + n / 2 : ℕ) : ℝ) ≤ ((n.choose 2 + (s - 1) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hle, Nat.cast_sub hs]
      rw [← Nat.cast_sub hle, ha, hN]
      nlinarith
    exact_mod_cast this
  · have : ((n / 2 : ℕ) : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ) := by rw [hN]; nlinarith
    exact_mod_cast this

lemma q2_single_lower (n s : ℕ) (hn : 64 ≤ n) (hs : 1 ≤ s) (hsn : 32 * s ^ 2 ≤ n) :
    Real.exp (-((s:ℝ) + 29 * (s:ℝ) ^ 2 / n)) ≤
      q2 (n.choose 2) (n / 2) (n.choose 2 - (n - s).choose 2) (s - 1) := by
  obtain ⟨h1, h2, h3, h4, _⟩ := crit_conds n s hn hs hsn
  have hn' : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hsn' : 32 * (s:ℝ) ^ 2 ≤ n := by exact_mod_cast hsn
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hs8 : 8 * (s:ℝ) ≤ n := by nlinarith
  have ha := a_cast n s (by omega)
  have hN : ((n.choose 2 : ℕ) : ℝ) = n * ((n:ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
  have hj : ((s - 1 : ℕ) : ℝ) = (s:ℝ) - 1 := by rw [Nat.cast_sub hs]; simp
  obtain ⟨hm1, hm2⟩ := half_bounds n
  have hx : (((n / 2 : ℕ) : ℝ) - ((s - 1 : ℕ) : ℝ)) /
      (((n.choose 2 : ℕ) : ℝ) - ((n.choose 2 - (n - s).choose 2 : ℕ) : ℝ)) ≤ 1 / 2 := by
    rw [ha, hN, hj]
    have hD : n ^ 2 / 4 ≤ (n:ℝ) * ((n:ℝ) - 1) / 2 - ((s:ℝ) * n - s * (s + 1) / 2) := by nlinarith
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  have hq := q2_lower h1 h2 h3 h4 hx
  have hb := single_exp_bound n s hn' hs' hsn' _ hm1 hm2
  rw [ha, hN, hj] at hq
  refine le_trans (Real.exp_le_exp.2 ?_) hq
  linarith

lemma EY_lower (n s : ℕ) (hn : 64 ≤ n) (hs : 1 ≤ s) (hsn : 32 * s ^ 2 ≤ n) :
    (n:ℝ) * bw 1 s * (1 - 32 * (s:ℝ) ^ 2 / n) ≤ s * ex n (n / 2) (fun G => (Ycount s G : ℝ)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := crit_conds n s hn hs hsn
  have hn' : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hsn' : 32 * (s:ℝ) ^ 2 ≤ n := by exact_mod_cast hsn
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  rw [ex_Ycount, ρ_eq_q _ _ _ _ h1 h2 h5 h4]
  have hts := tcount_eq s hs
  have hsn_le : s ≤ n := by
    have : (s:ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hC := choose_lower n s hsn_le (by omega)
  have hQ1 := q1_lower n s hn hs hsn
  have hQ2 := q2_single_lower n s hn hs hsn
  set C := (n.choose s : ℝ)
  set Q1 := q1 (n.choose 2) (n / 2) (s - 1)
  set Q2 := q2 (n.choose 2) (n / 2) (n.choose 2 - (n - s).choose 2) (s - 1)
  have hQ1' : (1 - 2 * (s:ℝ) ^ 2 / n) / (n:ℝ) ^ (s - 1) ≤ Q1 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hE : Real.exp (-(s:ℝ)) * (1 - 29 * (s:ℝ) ^ 2 / n) ≤ Q2 := by
    refine le_trans ?_ hQ2
    rw [show -((s:ℝ) + 29 * (s:ℝ) ^ 2 / n) = -(s:ℝ) + -(29 * (s:ℝ) ^ 2 / n) by ring, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have := Real.add_one_le_exp (-(29 * (s:ℝ) ^ 2 / n)); linarith
  have ha0 : 0 ≤ 1 - (s:ℝ) ^ 2 / n := by rw [sub_nonneg, div_le_one hn0]; nlinarith
  have hb0 : 0 ≤ 1 - 2 * (s:ℝ) ^ 2 / n := by rw [sub_nonneg, div_le_one hn0]; nlinarith
  have hc0 : 0 ≤ 1 - 29 * (s:ℝ) ^ 2 / n := by rw [sub_nonneg, div_le_one hn0]; nlinarith
  have hbw : bw 1 s = Real.exp (-(s:ℝ)) * (s:ℝ) ^ (s - 1) / s.factorial := by
    unfold bw; simp
  have hprod : (1 - 32 * (s:ℝ) ^ 2 / n) ≤
      (1 - (s:ℝ) ^ 2 / n) * (1 - 2 * (s:ℝ) ^ 2 / n) * (1 - 29 * (s:ℝ) ^ 2 / n) := by
    set a := (s:ℝ) ^ 2 / n with hadef
    have hx : 0 ≤ a := by positivity
    have ha32 : a ≤ 1 / 32 := by rw [hadef, div_le_iff₀ hn0]; linarith
    have e : (1 - a) * (1 - 2 * a) * (1 - 29 * a) = 1 - 32 * a + a ^ 2 * (89 - 58 * a) := by ring
    have e2 : 32 * (s:ℝ) ^ 2 / n = 32 * a := by rw [hadef]; ring
    have e3 : 2 * (s:ℝ) ^ 2 / n = 2 * a := by rw [hadef]; ring
    have e4 : 29 * (s:ℝ) ^ 2 / n = 29 * a := by rw [hadef]; ring
    rw [e2, e3, e4, e]
    have : 0 ≤ a ^ 2 * (89 - 58 * a) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hpow : (n:ℝ) ^ s / (n:ℝ) ^ (s - 1) = n := by
    have : (n:ℝ) ^ s = (n:ℝ) ^ (s - 1) * n := by rw [← pow_succ]; congr 1; omega
    rw [this]; field_simp
  calc (n:ℝ) * bw 1 s * (1 - 32 * (s:ℝ) ^ 2 / n)
      ≤ (n:ℝ) * bw 1 s * ((1 - (s:ℝ) ^ 2 / n) * (1 - 2 * (s:ℝ) ^ 2 / n) * (1 - 29 * (s:ℝ) ^ 2 / n)) := by
        refine mul_le_mul_of_nonneg_left hprod ?_
        rw [hbw]; positivity
    _ = ((n:ℝ) ^ s / (n:ℝ) ^ (s - 1)) * bw 1 s *
          ((1 - (s:ℝ) ^ 2 / n) * (1 - 2 * (s:ℝ) ^ 2 / n) * (1 - 29 * (s:ℝ) ^ 2 / n)) := by
        rw [hpow]
    _ = ((n:ℝ) ^ s / s.factorial * (1 - (s:ℝ) ^ 2 / n)) * (s:ℝ) ^ (s - 1) *
          ((1 - 2 * (s:ℝ) ^ 2 / n) / (n:ℝ) ^ (s - 1)) *
          (Real.exp (-(s:ℝ)) * (1 - 29 * (s:ℝ) ^ 2 / n)) := by
        rw [hbw]; field_simp
    _ ≤ C * (s:ℝ) ^ (s - 1) * Q1 * Q2 := by
        have hA3 : 0 ≤ (1 - 2 * (s:ℝ) ^ 2 / n) / (n:ℝ) ^ (s - 1) := div_nonneg hb0 (by positivity)
        have hA4 : 0 ≤ Real.exp (-(s:ℝ)) * (1 - 29 * (s:ℝ) ^ 2 / n) :=
          mul_nonneg (Real.exp_pos _).le hc0
        have hQ10 : 0 ≤ Q1 := le_trans hA3 hQ1'
        have hC0 : 0 ≤ C := by positivity
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hC (by positivity)) hQ1' hA3
          (by positivity)) hE hA4 (by positivity)
    _ = s * (C * (tcount s : ℝ) * (Q1 * Q2)) := by rw [← hts]; ring

end CritMoments3

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

section CritPairs
variable {n : ℕ}

lemma q2_pair_upper (n s s' : ℕ) (hn : 64 ≤ n) (hs : 1 ≤ s) (hs' : 1 ≤ s')
    (hσn : 64 * (s + s') ^ 2 ≤ n) :
    q2 (n.choose 2) (n / 2) (n.choose 2 - (n - (s + s')).choose 2) (s - 1 + (s' - 1)) ≤
      Real.exp (-(((s + s' : ℕ) : ℝ) - 5 * ((s + s' : ℕ) : ℝ) ^ 2 / n)) := by
  set σ := s + s' with hσ
  have hσ2 : 2 ≤ σ := by omega
  have hn' : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hσn' : 64 * (σ:ℝ) ^ 2 ≤ n := by exact_mod_cast hσn
  have hσ2' : (2:ℝ) ≤ σ := by exact_mod_cast hσ2
  have hσ8 : 8 * (σ:ℝ) ≤ n := by nlinarith
  have hσle : σ ≤ n := by
    have : (σ:ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hJ : s - 1 + (s' - 1) = σ - 2 := by omega
  rw [hJ]
  have ha := a_cast n σ hσle
  have hN : ((n.choose 2 : ℕ) : ℝ) = n * ((n:ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
  have hj : ((σ - 2 : ℕ) : ℝ) = (σ:ℝ) - 2 := by rw [Nat.cast_sub hσ2]; simp
  obtain ⟨hm1, hm2⟩ := half_bounds n
  have hle : (n - σ).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le n σ)
  -- side conditions
  have c1 : σ - 2 ≤ n / 2 := by
    have : ((σ - 2 : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by rw [hj]; linarith
    exact_mod_cast this
  have c2 : σ - 2 ≤ n.choose 2 - (n - σ).choose 2 := by
    have : ((σ - 2 : ℕ) : ℝ) ≤ ((n.choose 2 - (n - σ).choose 2 : ℕ) : ℝ) := by
      rw [hj, ha]; nlinarith
    exact_mod_cast this
  have c3 : n.choose 2 - (n - σ).choose 2 < n.choose 2 := by
    have : 0 < (n - σ).choose 2 := Nat.choose_pos (by omega)
    omega
  have c4 : (n.choose 2 - (n - σ).choose 2) + n / 2 ≤ n.choose 2 + (σ - 2) := by
    have : (((n.choose 2 - (n - σ).choose 2) + n / 2 : ℕ) : ℝ) ≤ ((n.choose 2 + (σ - 2) : ℕ) : ℝ) := by
      push_cast
      rw [ha, hN, hj]
      nlinarith
    exact_mod_cast this
  have hb := (q2_bounds c1 c2 c3 c4).2
  refine hb.trans ?_
  have hx0 : 0 ≤ (((n / 2 : ℕ) : ℝ) - ((σ - 2 : ℕ) : ℝ)) / (((n.choose 2 : ℕ) : ℝ) - ((σ - 2 : ℕ) : ℝ)) := by
    rw [hj, hN]
    exact div_nonneg (by linarith) (by nlinarith)
  have hx1 : (((n / 2 : ℕ) : ℝ) - ((σ - 2 : ℕ) : ℝ)) / (((n.choose 2 : ℕ) : ℝ) - ((σ - 2 : ℕ) : ℝ)) ≤ 1 := by
    rw [hj, hN, div_le_one (by nlinarith)]; nlinarith
  calc (1 - (((n / 2 : ℕ) : ℝ) - ((σ - 2 : ℕ) : ℝ)) / (((n.choose 2 : ℕ) : ℝ) - ((σ - 2 : ℕ) : ℝ))) ^
        (n.choose 2 - (n - σ).choose 2 - (σ - 2))
      ≤ Real.exp (-((((n / 2 : ℕ) : ℝ) - ((σ - 2 : ℕ) : ℝ)) /
          (((n.choose 2 : ℕ) : ℝ) - ((σ - 2 : ℕ) : ℝ)))) ^ (n.choose 2 - (n - σ).choose 2 - (σ - 2)) :=
        pow_le_pow_left₀ (by linarith) (by
          have := Real.add_one_le_exp (-((((n / 2 : ℕ) : ℝ) - ((σ - 2 : ℕ) : ℝ)) /
            (((n.choose 2 : ℕ) : ℝ) - ((σ - 2 : ℕ) : ℝ)))); linarith) _
    _ = Real.exp (-(((n.choose 2 - (n - σ).choose 2 - (σ - 2) : ℕ) : ℝ) *
          ((((n / 2 : ℕ) : ℝ) - ((σ - 2 : ℕ) : ℝ)) / (((n.choose 2 : ℕ) : ℝ) - ((σ - 2 : ℕ) : ℝ))))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-((σ:ℝ) - 5 * (σ:ℝ) ^ 2 / n)) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        have hpe := pair_exp_bound n σ hn' hσ2' (by nlinarith) _ hm1 hm2
        rw [Nat.cast_sub c2, ha, hj, hN]
        rw [hj, hN] at *
        have e : ((σ:ℝ) * n - σ * (σ + 1) / 2 - (σ - 2)) * ((((n / 2 : ℕ) : ℝ) - (σ - 2)) /
            (n * ((n:ℝ) - 1) / 2 - (σ - 2))) = ((σ:ℝ) * n - σ * (σ + 1) / 2 - (σ - 2)) *
            (((n / 2 : ℕ) : ℝ) - (σ - 2)) / (n * ((n:ℝ) - 1) / 2 - (σ - 2)) := by ring
        rw [e]; exact hpe

lemma pair_exp_arith (n s s' : ℝ) (hn0 : 0 < n) (hs0 : 0 ≤ s) (hs'0 : 0 ≤ s')
    (hσn : 64 * (s + s') ^ 2 ≤ n) :
    Real.exp (-((s + s') - 5 * (s + s') ^ 2 / n)) ≤
      (1 + 68 * (s + s') ^ 2 / n) * (Real.exp (-(s + 29 * s ^ 2 / n)) *
        Real.exp (-(s' + 29 * s' ^ 2 / n))) := by
  rw [← Real.exp_add]
  have hE : -((s + s') - 5 * (s + s') ^ 2 / n) =
      (-(s + 29 * s ^ 2 / n) + -(s' + 29 * s' ^ 2 / n)) +
        (5 * (s + s') ^ 2 / n + 29 * s ^ 2 / n + 29 * s' ^ 2 / n) := by ring
  rw [hE, Real.exp_add, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h0 : 0 ≤ s * s' := mul_nonneg hs0 hs'0
  have hsq : s ^ 2 + s' ^ 2 ≤ (s + s') ^ 2 := by
    have e : (s + s') ^ 2 = s ^ 2 + s' ^ 2 + 2 * (s * s') := by ring
    rw [e]; linarith
  have hX : 5 * (s + s') ^ 2 / n + 29 * s ^ 2 / n + 29 * s' ^ 2 / n ≤ 34 * (s + s') ^ 2 / n := by
    rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hn0]; linarith
  have hX1 : 34 * (s + s') ^ 2 / n ≤ 1 := by
    rw [div_le_one hn0]
    have := sq_nonneg (s + s')
    linarith
  calc Real.exp (5 * (s + s') ^ 2 / n + 29 * s ^ 2 / n + 29 * s' ^ 2 / n)
      ≤ Real.exp (34 * (s + s') ^ 2 / n) := Real.exp_le_exp.2 hX
    _ ≤ 1 + 2 * (34 * (s + s') ^ 2 / n) := exp_le_one_add_two (by positivity) hX1
    _ = 1 + 68 * (s + s') ^ 2 / n := by ring

/-- the pair ratio bound at criticality -/
lemma pair_ratio (n s s' : ℕ) (hn : 64 ≤ n) (hs : 1 ≤ s) (hs' : 1 ≤ s')
    (hσn : 64 * (s + s') ^ 2 ≤ n) :
    ρ (n.choose 2) (n / 2) (n.choose 2 - (n - (s + s')).choose 2) (s - 1 + (s' - 1)) ≤
      (1 + 68 * ((s + s' : ℕ) : ℝ) ^ 2 / n) *
        ρ (n.choose 2) (n / 2) (n.choose 2 - (n - s).choose 2) (s - 1) *
        ρ (n.choose 2) (n / 2) (n.choose 2 - (n - s').choose 2) (s' - 1) := by
  have hn' : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hσn' : 64 * ((s + s' : ℕ) : ℝ) ^ 2 ≤ n := by exact_mod_cast hσn
  have hsn : 32 * s ^ 2 ≤ n := by nlinarith
  have hsn' : 32 * s' ^ 2 ≤ n := by nlinarith
  obtain ⟨a1, a2, a3, a4, a5⟩ := crit_conds n s hn hs hsn
  obtain ⟨b1, b2, b3, b4, b5⟩ := crit_conds n s' hn hs' hsn'
  -- pair conditions
  have hσ2 : 2 ≤ (s + s') := by omega
  have hσle : (s + s') ≤ n := by
    have : ((s + s' : ℕ) : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hσc : ((s + s' : ℕ) : ℝ) = (s:ℝ) + s' := by push_cast; ring
  have haσ := a_cast n (s + s') hσle
  rw [hσc] at haσ
  have hσn2 : 64 * ((s:ℝ) + s') ^ 2 ≤ n := by rw [← hσc]; exact hσn'
  have hN : ((n.choose 2 : ℕ) : ℝ) = n * ((n:ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
  obtain ⟨hm1, hm2⟩ := half_bounds n
  have hJ : s - 1 + (s' - 1) = (s + s') - 2 := by omega
  have hj : (((s + s') - 2 : ℕ) : ℝ) = (s:ℝ) + s' - 2 := by rw [Nat.cast_sub hσ2]; push_cast; ring
  have hσR : (2:ℝ) ≤ (s:ℝ) + s' := by exact_mod_cast hσ2
  have hσ8 : 8 * ((s:ℝ) + s') ≤ n := by nlinarith
  have p1 : s - 1 + (s' - 1) ≤ n / 2 := by
    have : (((s + s') - 2 : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by rw [hj]; linarith
    rw [hJ]; exact_mod_cast this
  have p2 : s - 1 + (s' - 1) ≤ n.choose 2 - (n - (s + s')).choose 2 := by
    have : (((s + s') - 2 : ℕ) : ℝ) ≤ ((n.choose 2 - (n - (s + s')).choose 2 : ℕ) : ℝ) := by
      rw [hj, haσ]; nlinarith
    rw [hJ]; exact_mod_cast this
  have p4 : (n.choose 2 - (n - (s + s')).choose 2) + n / 2 ≤ n.choose 2 + (s - 1 + (s' - 1)) := by
    have h1 : ((n.choose 2 - (n - (s + s')).choose 2 : ℕ) : ℝ) + ((n / 2 : ℕ) : ℝ) ≤
        ((n.choose 2 : ℕ) : ℝ) + (((s + s') - 2 : ℕ) : ℝ) := by
      rw [haσ, hN, hj]
      nlinarith
    rw [hJ]; exact_mod_cast h1
  rw [ρ_eq_q _ _ _ _ p1 p2 a5 p4, ρ_eq_q _ _ _ _ a1 a2 a5 a4, ρ_eq_q _ _ _ _ b1 b2 b5 b4]
  have hq1 := q1_add_le (n.choose 2) (n / 2) (s - 1) (s' - 1) p1 a5
  have hqp := q2_pair_upper n s s' hn hs hs' hσn
  have hqs := q2_single_lower n s hn hs hsn
  have hqs' := q2_single_lower n s' hn hs' hsn'
  set Q1s := q1 (n.choose 2) (n / 2) (s - 1)
  set Q1s' := q1 (n.choose 2) (n / 2) (s' - 1)
  set Q2s := q2 (n.choose 2) (n / 2) (n.choose 2 - (n - s).choose 2) (s - 1)
  set Q2s' := q2 (n.choose 2) (n / 2) (n.choose 2 - (n - s').choose 2) (s' - 1)
  have hsnR : 32 * (s:ℝ) ^ 2 ≤ n := by exact_mod_cast hsn
  have hsn'R : 32 * (s':ℝ) ^ 2 ≤ n := by exact_mod_cast hsn'
  have hQ1s0 : 0 ≤ Q1s := by
    have := q1_lower n s hn hs hsn
    have h0 : 0 ≤ 1 - 2 * (s:ℝ) ^ 2 / n := by rw [sub_nonneg, div_le_one hn0]; linarith
    by_contra hneg; push Not at hneg
    have : (n:ℝ) ^ (s - 1) * Q1s < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    linarith
  have hQ1s'0 : 0 ≤ Q1s' := by
    have := q1_lower n s' hn hs' hsn'
    have h0 : 0 ≤ 1 - 2 * (s':ℝ) ^ 2 / n := by rw [sub_nonneg, div_le_one hn0]; linarith
    by_contra hneg; push Not at hneg
    have : (n:ℝ) ^ (s' - 1) * Q1s' < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    linarith
  have hQ2p0 : 0 ≤ q2 (n.choose 2) (n / 2) (n.choose 2 - (n - (s + s')).choose 2) (s - 1 + (s' - 1)) := by
    have hA3 : n.choose 2 - (n - (s + s')).choose 2 < n.choose 2 := by
      have : 0 < (n - (s + s')).choose 2 := Nat.choose_pos (by omega)
      omega
    have hb := (q2_bounds p1 p2 hA3 p4).1
    refine le_trans (pow_nonneg ?_ _) hb
    have hlt : ((n.choose 2 - (n - (s + s')).choose 2 : ℕ) : ℝ) < ((n.choose 2 : ℕ) : ℝ) := by
      exact_mod_cast hA3
    have h4 : ((n.choose 2 - (n - (s + s')).choose 2 : ℕ) : ℝ) + ((n / 2 : ℕ) : ℝ) ≤
        ((n.choose 2 : ℕ) : ℝ) + ((s - 1 + (s' - 1) : ℕ) : ℝ) := by exact_mod_cast p4
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  -- exponent arithmetic
  have hexp : Real.exp (-(((s + s' : ℕ) : ℝ) - 5 * ((s + s' : ℕ) : ℝ) ^ 2 / n)) ≤
      (1 + 68 * ((s + s' : ℕ) : ℝ) ^ 2 / n) * (Real.exp (-((s:ℝ) + 29 * (s:ℝ) ^ 2 / n)) *
        Real.exp (-((s':ℝ) + 29 * (s':ℝ) ^ 2 / n))) := by
    rw [hσc]
    exact pair_exp_arith n s s' hn0 (Nat.cast_nonneg s) (Nat.cast_nonneg s') (by rw [← hσc]; exact hσn')
  calc q1 (n.choose 2) (n / 2) (s - 1 + (s' - 1)) *
        q2 (n.choose 2) (n / 2) (n.choose 2 - (n - (s + s')).choose 2) (s - 1 + (s' - 1))
      ≤ (Q1s * Q1s') * Real.exp (-(((s + s' : ℕ) : ℝ) - 5 * ((s + s' : ℕ) : ℝ) ^ 2 / n)) :=
        mul_le_mul hq1 hqp hQ2p0 (mul_nonneg hQ1s0 hQ1s'0)
    _ ≤ (Q1s * Q1s') * ((1 + 68 * ((s + s' : ℕ) : ℝ) ^ 2 / n) *
          (Real.exp (-((s:ℝ) + 29 * (s:ℝ) ^ 2 / n)) * Real.exp (-((s':ℝ) + 29 * (s':ℝ) ^ 2 / n)))) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg hQ1s0 hQ1s'0)
    _ ≤ (Q1s * Q1s') * ((1 + 68 * ((s + s' : ℕ) : ℝ) ^ 2 / n) * (Q2s * Q2s')) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul hqs hqs' (Real.exp_pos _).le (le_trans (Real.exp_pos _).le hqs))
          (by positivity)) (mul_nonneg hQ1s0 hQ1s'0)
    _ = (1 + 68 * ((s + s' : ℕ) : ℝ) ^ 2 / n) * (Q1s * Q2s) * (Q1s' * Q2s') := by ring

end CritPairs

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

section CritAssembly
variable {n : ℕ}

/-! ### Stirling and the constant -/

lemma bw_stirling (s : ℕ) (hs : 1 ≤ s) :
    bw 1 s * (s:ℝ) ^ ((3:ℝ)/2) = 1 / (Real.sqrt 2 * Stirling.stirlingSeq s) := by
  have hs0 : (0:ℝ) < s := by exact_mod_cast hs
  have hsq : (s:ℝ) ^ ((3:ℝ)/2) = s * Real.sqrt s := by
    rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hs0, Real.rpow_one, Real.sqrt_eq_rpow]
  unfold bw Stirling.stirlingSeq
  have hexp1 : Real.exp 1 ^ s = Real.exp s := by rw [← Real.exp_nat_mul, mul_one]
  have hexp : Real.exp (-(1 * (s:ℝ))) = 1 / Real.exp 1 ^ s := by
    rw [one_mul, Real.exp_neg, hexp1, one_div]
  have hss : (s:ℝ) ^ s = s * s ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
  rw [hsq, hexp, one_mul, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), div_pow, hss]
  have he : Real.exp 1 ^ s ≠ 0 := by positivity
  have h1 : Real.sqrt s ≠ 0 := by positivity
  have h2 : (s.factorial : ℝ) ≠ 0 := by positivity
  have h3 : (s:ℝ) ^ (s - 1) ≠ 0 := by positivity
  have h4 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

lemma bw_asymp : Tendsto (fun s : ℕ => bw 1 s * (s:ℝ) ^ ((3:ℝ)/2)) atTop
    (𝓝 (1 / (Real.sqrt 2 * Real.sqrt Real.pi))) := by
  have h := (tendsto_const_nhds (x := Real.sqrt 2)).mul Stirling.tendsto_stirlingSeq_sqrt_pi
  have h2 := (tendsto_const_nhds (x := (1:ℝ))).div h (by positivity)
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  exact (bw_stirling s hs).symm

lemma const_eq : 2 * (1 / (Real.sqrt 2 * Real.sqrt Real.pi)) = Real.sqrt (2 / Real.pi) := by
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2)]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hs2 : 0 < Real.sqrt 2 := by positivity
  field_simp
  linarith

/-- the Borel(1) tail -/
noncomputable def tail1 (K : ℕ) : ℝ := ∑' t, bw 1 (t + K)

lemma tail1_asymp : Tendsto (fun K : ℕ => Real.sqrt K * tail1 K) atTop (𝓝 (Real.sqrt (2 / Real.pi))) := by
  rw [← const_eq]
  exact tail_asymp (fun s => bw_nonneg zero_le_one s) (by positivity) bw_asymp

lemma u1_hasSum : HasSum (fun s : ℕ => (s:ℝ) * μc 1 s) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  exact hasSum_of_eq (Tm_eq_one zero_le_one le_rfl) (fun j => u_eq_bw 1 (j + 1) (by omega))

lemma one_sub_partial (K : ℕ) (hK : 1 ≤ K) : 1 - ∑ s ∈ range K, (s:ℝ) * μc 1 s = tail1 K := by
  have h := u1_hasSum.summable.sum_add_tsum_nat_add K
  have h1 : ∑' i, ((i:ℕ) : ℝ) * μc 1 i = 1 := u1_hasSum.tsum_eq
  have : ∑' t, ((t + K : ℕ) : ℝ) * μc 1 (t + K) = ∑' t, bw 1 (t + K) :=
    tsum_congr (fun t => u_eq_bw 1 (t + K) (by omega))
  unfold tail1
  linarith

lemma tail1_le (B : ℕ) (hB : 1 ≤ B) : tail1 (B + 1) ≤ 4 / Real.sqrt B := by
  unfold tail1
  have hsum := summable_ip_shift (B + 1)
  calc ∑' t, bw 1 (t + (B + 1)) ≤ ∑' t, 2 * ip ((t + (B + 1) : ℕ) : ℝ) := by
        refine Summable.tsum_le_tsum (fun t => ?_) ?_ (hsum.mul_left 2)
        · have := bw_le (c := 1) (by norm_num) (t + B)
          rw [show t + (B + 1) = t + B + 1 by ring]
          unfold ip; push_cast at this ⊢; exact this
        · exact Summable.of_nonneg_of_le (fun t => bw_nonneg zero_le_one _) (fun t => by
            have := bw_le (c := 1) (by norm_num) (t + B)
            rw [show t + (B + 1) = t + B + 1 by ring]
            unfold ip; push_cast at this ⊢; exact this) (hsum.mul_left 2)
    _ = 2 * ∑' t, ip ((t + (B + 1) : ℕ) : ℝ) := tsum_mul_left
    _ ≤ 2 * (2 / Real.sqrt (((B + 1 : ℕ) : ℝ) - 1)) := by
        gcongr; exact tail_hi (B + 1) (by omega)
    _ = 4 / Real.sqrt B := by push_cast; ring_nf

end CritAssembly

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

section CritZ
variable {n : ℕ}

open Classical in
noncomputable def pairsYY (s s' : ℕ) (G : Edges n) : ℕ :=
  ((powersetCard s (univ : Finset (Fin n)) ×ˢ powersetCard s' univ).filter
    (fun p => p.1 ≠ p.2 ∧ treeComp G p.1 ∧ treeComp G p.2)).card

lemma YY_eq (s s' : ℕ) (G : Edges n) :
    (Ycount s G : ℝ) * Ycount s' G = pairsYY s s' G + (if s = s' then (Ycount s G : ℝ) else 0) := by
  classical
  unfold Ycount pairsYY
  set A := (powersetCard s (univ : Finset (Fin n))).filter (treeComp G)
  set A' := (powersetCard s' (univ : Finset (Fin n))).filter (treeComp G)
  have h1 : ((powersetCard s (univ : Finset (Fin n)) ×ˢ powersetCard s' univ).filter
      (fun p => p.1 ≠ p.2 ∧ treeComp G p.1 ∧ treeComp G p.2)) = (A ×ˢ A').filter (fun p => p.1 ≠ p.2) := by
    ext p; simp only [A, A', mem_filter, mem_product]; tauto
  have h2 := card_filter_add_card_filter_not (s := A ×ˢ A') (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ≠ p.2)
  rw [card_product] at h2
  rw [h1]
  have h3 : ((A ×ˢ A').filter (fun p => ¬ (p.1 ≠ p.2))).card = if s = s' then A.card else 0 := by
    split_ifs with hss
    · subst hss
      rw [show (A ×ˢ A').filter (fun p => ¬ (p.1 ≠ p.2)) = A.diag by
        ext ⟨p1, p2⟩
        simp only [mem_filter, mem_product, mem_diag, not_not]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; subst h3; exact ⟨⟨h1, h1⟩, rfl⟩]
      exact diag_card A
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro p hp hpp
      push Not at hpp
      simp only [A, A', mem_product, mem_filter, mem_powersetCard] at hp
      exact hss (hp.1.1.2.symm.trans (hpp ▸ hp.2.1.2))
  have : (A.card : ℝ) * A'.card = ((A ×ˢ A').filter (fun p => p.1 ≠ p.2)).card +
      ((A ×ˢ A').filter (fun p => ¬ (p.1 ≠ p.2))).card := by exact_mod_cast h2.symm
  rw [this, h3]; split_ifs <;> simp

lemma ex_YY_le (n s s' : ℕ) (hn : 64 ≤ n) (hs : 1 ≤ s) (hs' : 1 ≤ s')
    (hσn : 64 * (s + s') ^ 2 ≤ n) :
    ex n (n / 2) (fun G => (pairsYY s s' G : ℝ)) ≤ (1 + 68 * ((s + s' : ℕ) : ℝ) ^ 2 / n) *
      ex n (n / 2) (fun G => (Ycount s G : ℝ)) * ex n (n / 2) (fun G => (Ycount s' G : ℝ)) := by
  unfold pairsYY
  rw [ex_Ycount_pair (n / 2) s s' hs, ex_Ycount, ex_Ycount]
  have hr := pair_ratio n s s' hn hs hs' hσn
  have hc : ((n - s).choose s' : ℝ) ≤ (n.choose s' : ℝ) := by
    exact_mod_cast Nat.choose_le_choose s' (Nat.sub_le n s)
  have hρ0 := ρ_nonneg (n.choose 2) (n / 2) (n.choose 2 - (n - (s + s')).choose 2) (s - 1 + (s' - 1))
  calc (n.choose s : ℝ) * ((n - s).choose s' : ℝ) * (tcount s : ℝ) * (tcount s' : ℝ) *
        ρ (n.choose 2) (n / 2) (n.choose 2 - (n - (s + s')).choose 2) (s - 1 + (s' - 1))
      ≤ (n.choose s : ℝ) * (n.choose s' : ℝ) * (tcount s : ℝ) * (tcount s' : ℝ) *
        ((1 + 68 * ((s + s' : ℕ) : ℝ) ^ 2 / n) *
          ρ (n.choose 2) (n / 2) (n.choose 2 - (n - s).choose 2) (s - 1) *
          ρ (n.choose 2) (n / 2) (n.choose 2 - (n - s').choose 2) (s' - 1)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity)) (by positivity)) hr hρ0
          (by positivity)
    _ = _ := by ring

noncomputable def Zc (I : Finset ℕ) (G : Edges n) : ℝ := ∑ s ∈ I, (s:ℝ) * (Ycount s G : ℝ)

lemma ex_sum {ι : Type*} (m : ℕ) (I : Finset ι) (f : ι → Edges n → ℝ) :
    ex n m (fun G => ∑ i ∈ I, f i G) = ∑ i ∈ I, ex n m (f i) := by
  unfold ex; rw [sum_comm, sum_div]

lemma ex_Zc (m : ℕ) (I : Finset ℕ) :
    ex n m (Zc I) = ∑ s ∈ I, (s:ℝ) * ex n m (fun G => (Ycount s G : ℝ)) := by
  unfold Zc
  rw [ex_sum]
  exact sum_congr rfl (fun s _ => ex_const_mul _ _ _)

lemma Zc_nonneg (I : Finset ℕ) (G : Edges n) : 0 ≤ Zc I G := by
  unfold Zc; positivity

lemma Zc_le_n {G : Edges n} (hG : G ⊆ available n) (I : Finset ℕ) (L : ℕ) (hI : I ⊆ range L) :
    Zc I G ≤ n := by
  unfold Zc
  calc ∑ s ∈ I, (s:ℝ) * (Ycount s G : ℝ) ≤ ∑ s ∈ I, (Ncount s G : ℝ) :=
        sum_le_sum (fun s _ => by rw [N_eq hG s]; linarith [(Nat.cast_nonneg (NTcount s G) : (0:ℝ) ≤ _)])
    _ ≤ ∑ s ∈ range L, (Ncount s G : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => by positivity)
    _ ≤ n := by have := partition G L; have : (0:ℝ) ≤ Bcount L G := by positivity
                linarith

lemma ex_Zc_sq_le (n B : ℕ) (hn : 64 ≤ n) (hB : 256 * B ^ 2 ≤ n) (I : Finset ℕ)
    (hI : ∀ s ∈ I, 1 ≤ s ∧ s ≤ B) :
    ex n (n / 2) (fun G => Zc I G ^ 2) ≤ (1 + 272 * (B:ℝ) ^ 2 / n) * ex n (n / 2) (Zc I) ^ 2 +
      B * ex n (n / 2) (Zc I) := by
  classical
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmN : n / 2 ≤ n.choose 2 := (crit_conds n 1 hn le_rfl (by omega)).2.2.2.2
  set E := fun s => ex n (n / 2) (fun G => (Ycount s G : ℝ))
  have hE0 : ∀ s, 0 ≤ E s := fun s => ex_nonneg (fun G _ => by positivity)
  have hsq : ∀ G : Edges n, Zc I G ^ 2 = ∑ s ∈ I, ∑ s' ∈ I, (s:ℝ) * s' *
      ((pairsYY s s' G : ℝ) + (if s = s' then (Ycount s G : ℝ) else 0)) := by
    intro G
    unfold Zc
    rw [sq, sum_mul_sum]
    refine sum_congr rfl (fun s _ => sum_congr rfl (fun s' _ => ?_))
    rw [← YY_eq]; ring
  rw [ex_congr (fun G _ => hsq G), ex_sum]
  have hinner : ∀ s ∈ I, ex n (n / 2) (fun G => ∑ s' ∈ I, (s:ℝ) * s' *
      ((pairsYY s s' G : ℝ) + (if s = s' then (Ycount s G : ℝ) else 0))) ≤
      ∑ s' ∈ I, (s:ℝ) * s' * ((1 + 272 * (B:ℝ) ^ 2 / n) * E s * E s') + (s:ℝ) * s * E s := by
    intro s hs
    rw [ex_sum]
    have hsplit : ∑ s' ∈ I, ex n (n / 2) (fun G => (s:ℝ) * s' *
        ((pairsYY s s' G : ℝ) + (if s = s' then (Ycount s G : ℝ) else 0))) =
        ∑ s' ∈ I, (s:ℝ) * s' * ex n (n / 2) (fun G => (pairsYY s s' G : ℝ)) +
        ∑ s' ∈ I, (if s = s' then (s:ℝ) * s' * E s else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun s' _ => ?_)
      rw [ex_const_mul, ex_add]
      split_ifs with h
      · subst h; ring
      · simp [ex_const hmN 0]
    rw [hsplit, sum_ite_eq I s (fun s' => (s:ℝ) * s' * E s), if_pos hs]
    refine add_le_add (sum_le_sum (fun s' hs' => ?_)) le_rfl
    have hss := hI s hs
    have hss' := hI s' hs'
    have hσ : 64 * (s + s') ^ 2 ≤ n := by nlinarith
    have hY := ex_YY_le n s s' hn hss.1 hss'.1 hσ
    have hδ : 68 * ((s + s' : ℕ) : ℝ) ^ 2 / n ≤ 272 * (B:ℝ) ^ 2 / n := by
      rw [div_le_div_iff_of_pos_right hn0]
      have : ((s + s' : ℕ) : ℝ) ≤ 2 * B := by push_cast; exact_mod_cast (by omega : s + s' ≤ 2 * B)
      nlinarith [(Nat.cast_nonneg (s + s') : (0:ℝ) ≤ _)]
    have h1 : ex n (n / 2) (fun G => (pairsYY s s' G : ℝ)) ≤ (1 + 272 * (B:ℝ) ^ 2 / n) * E s * E s' :=
      hY.trans (by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (hE0 s)) (hE0 s'))
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  calc ∑ s ∈ I, ex n (n / 2) (fun G => ∑ s' ∈ I, (s:ℝ) * s' *
        ((pairsYY s s' G : ℝ) + (if s = s' then (Ycount s G : ℝ) else 0)))
      ≤ ∑ s ∈ I, (∑ s' ∈ I, (s:ℝ) * s' * ((1 + 272 * (B:ℝ) ^ 2 / n) * E s * E s') +
          (s:ℝ) * s * E s) := sum_le_sum hinner
    _ ≤ (1 + 272 * (B:ℝ) ^ 2 / n) * (∑ s ∈ I, (s:ℝ) * E s) ^ 2 + B * ∑ s ∈ I, (s:ℝ) * E s := by
        rw [sum_add_distrib]
        refine add_le_add (le_of_eq ?_) ?_
        · rw [sq (∑ s ∈ I, (s:ℝ) * E s), sum_mul_sum, mul_sum]
          refine sum_congr rfl (fun s _ => ?_)
          rw [mul_sum]; refine sum_congr rfl (fun s' _ => by ring)
        · rw [mul_sum]
          refine sum_le_sum (fun s hs => ?_)
          have := (hI s hs).2
          have hsB : (s:ℝ) ≤ B := by exact_mod_cast this
          have : (s:ℝ) * s * E s = (s:ℝ) * ((s:ℝ) * E s) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hsB (by have := hE0 s; positivity)
    _ = _ := by rw [ex_Zc]

/-- Chebyshev for `Zc` -/
lemma Zc_cheb (n B L : ℕ) (hn : 64 ≤ n) (hB : 256 * B ^ 2 ≤ n) (I : Finset ℕ)
    (hI : ∀ s ∈ I, 1 ≤ s ∧ s ≤ B) (hIL : I ⊆ range L) {t : ℝ} (ht : 0 < t) :
    probability n (n / 2) (fun G => Zc I G ≤ ex n (n / 2) (Zc I) - t) ≤
      (272 * (B:ℝ) ^ 2 * n + B * n) / t ^ 2 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmN : n / 2 ≤ n.choose 2 := by
    have := (crit_conds n 1 hn le_rfl (by omega)).2.2.2.2
    exact this
  set μ := ex n (n / 2) (Zc I)
  have hμ0 : 0 ≤ μ := ex_nonneg (fun G _ => Zc_nonneg I G)
  have hμn : μ ≤ n := by
    have := ex_mono (n := n) (m := n / 2) (f := Zc I) (g := fun _ => (n:ℝ))
      (fun G hG => Zc_le_n (subset_of_mem_Ω hG) I L hIL)
    rwa [ex_const hmN] at this
  calc probability n (n / 2) (fun G => Zc I G ≤ μ - t)
      ≤ probability n (n / 2) (fun G => t ≤ |Zc I G - μ|) := probability_mono (fun G _ h => by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
    _ ≤ ex n (n / 2) (fun G => (Zc I G - μ) ^ 2) / t ^ 2 := chebyshev _ _ ht
    _ ≤ (272 * (B:ℝ) ^ 2 * n + B * n) / t ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [ex_sq_sub hmN]
        have h1 := ex_Zc_sq_le n B hn hB I hI
        have h2 : (1 + 272 * (B:ℝ) ^ 2 / n) * μ ^ 2 + B * μ - 2 * μ * μ + μ ^ 2 =
            272 * (B:ℝ) ^ 2 / n * μ ^ 2 + B * μ := by ring
        have h3 : 272 * (B:ℝ) ^ 2 / n * μ ^ 2 ≤ 272 * (B:ℝ) ^ 2 * n := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hn0]
          have : μ ^ 2 ≤ (n:ℝ) ^ 2 := pow_le_pow_left₀ hμ0 hμn 2
          nlinarith [(by positivity : (0:ℝ) ≤ 272 * (B:ℝ) ^ 2)]
        have h4 : (B:ℝ) * μ ≤ B * n := mul_le_mul_of_nonneg_left hμn (by positivity)
        linarith

end CritZ

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

section CritFinal
variable {n : ℕ}

lemma sum_N_eq (G : Edges n) (I : Finset ℕ) (L : ℕ) (hI : I ⊆ range L) :
    ∑ s ∈ I, (Ncount s G : ℝ) = ((univ.filter (fun v : Fin n => (comp G v).card ∈ I)).card : ℝ) := by
  classical
  unfold Ncount
  have hnat : (univ.filter (fun v : Fin n => (comp G v).card ∈ I)).card =
      ∑ s ∈ I, (univ.filter (fun v : Fin n => (comp G v).card = s)).card := by
    rw [card_eq_sum_card_fiberwise (f := fun v : Fin n => (comp G v).card) (t := I) (by
      intro v hv; simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and, mem_coe] at hv ⊢
      exact hv)]
    refine sum_congr rfl (fun s hs => ?_)
    congr 1; ext v; simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨h ▸ hs, h⟩
  rw [hnat]; push_cast; rfl

lemma oc_upper {G : Edges n} (hG : G ⊆ available n) (K : ℕ) :
    (outsideCount G K : ℝ) ≤ n - Zc (Ico 1 K) G := by
  rw [oc_eq]
  have h0 : (0:ℝ) ≤ (if K ≤ Lmax G then (Lmax G : ℝ) else 0) := by split_ifs <;> positivity
  have hp := partition G K
  have h1 : Zc (Ico 1 K) G ≤ ∑ s ∈ range K, (Ncount s G : ℝ) := by
    unfold Zc
    calc ∑ s ∈ Ico 1 K, (s:ℝ) * (Ycount s G : ℝ) ≤ ∑ s ∈ Ico 1 K, (Ncount s G : ℝ) :=
          sum_le_sum (fun s _ => by rw [N_eq hG s]; linarith [(Nat.cast_nonneg (NTcount s G) : (0:ℝ) ≤ _)])
      _ ≤ ∑ s ∈ range K, (Ncount s G : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (fun s hs => by
            simp only [mem_Ico] at hs; exact mem_range.2 hs.2) (fun _ _ _ => by positivity)
  linarith

lemma oc_lower {G : Edges n} (hG : G ⊆ available n) (K B : ℕ) (hKB : K ≤ B) :
    Zc (Ico K (B + 1)) G - B ≤ (outsideCount G K : ℝ) := by
  classical
  set W := univ.filter (fun v : Fin n => (comp G v).card ∈ Ico K (B + 1))
  have hZW : Zc (Ico K (B + 1)) G ≤ W.card := by
    unfold Zc
    rw [← sum_N_eq G _ (B + 1) (fun s hs => mem_range.2 (mem_Ico.1 hs).2)]
    exact sum_le_sum (fun s _ => by rw [N_eq hG s]; linarith [(Nat.cast_nonneg (NTcount s G) : (0:ℝ) ≤ _)])
  have hWB : W ⊆ univ.filter (fun v : Fin n => K ≤ (comp G v).card) := by
    intro v hv; simp only [W, mem_filter, mem_univ, true_and, mem_Ico] at hv ⊢; exact hv.1
  rw [oc_eq]
  by_cases hKL : K ≤ Lmax G
  · rw [if_pos hKL]
    by_cases hLB : Lmax G ≤ B
    · have : (W.card : ℝ) ≤ Bcount K G := by unfold Bcount; exact_mod_cast card_le_card hWB
      have hL : (Lmax G : ℝ) ≤ B := by exact_mod_cast hLB
      linarith
    · push Not at hLB
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; unfold Lmax at hLB; simp at hLB
        · exact h
      obtain ⟨v0, hv0⟩ := exists_Lmax G hn
      have hdis : Disjoint W (comp G v0) := by
        rw [disjoint_left]; intro v hv hv'
        simp only [W, mem_filter, mem_univ, true_and, mem_Ico] at hv
        rw [comp_eq_of_mem hv', hv0] at hv; omega
      have hsub : W ∪ comp G v0 ⊆ univ.filter (fun v : Fin n => K ≤ (comp G v).card) := by
        refine union_subset hWB (fun v hv => ?_)
        simp only [mem_filter, mem_univ, true_and]
        rw [comp_eq_of_mem hv, hv0]; exact hKL
      have : (W.card : ℝ) + Lmax G ≤ Bcount K G := by
        unfold Bcount
        rw [← hv0]
        exact_mod_cast (card_union_of_disjoint hdis).symm.le.trans (card_le_card hsub)
      have : (0:ℝ) ≤ B := by positivity
      linarith
  · rw [if_neg hKL]
    push Not at hKL
    have hW0 : W.card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro v _ hv
      have := comp_card_le_Lmax G v
      rw [mem_Ico] at hv; omega
    rw [hW0] at hZW
    have : (0:ℝ) ≤ Bcount K G := by positivity
    have : (0:ℝ) ≤ B := by positivity
    push_cast at hZW
    linarith

lemma ex_Zc_lower (n B : ℕ) (hn : 64 ≤ n) (hB : 32 * B ^ 2 ≤ n) (I : Finset ℕ)
    (hI : ∀ s ∈ I, 1 ≤ s ∧ s ≤ B) :
    (n:ℝ) * ∑ s ∈ I, (s:ℝ) * μc 1 s - 32 * (B:ℝ) ^ 2 ≤ ex n (n / 2) (Zc I) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [ex_Zc]
  have hsum1 : ∑ s ∈ I, (s:ℝ) * μc 1 s ≤ 1 :=
    sum_le_hasSum I (fun s _ => by unfold μc; positivity) u1_hasSum
  have hnn : ∀ s ∈ I, 0 ≤ (s:ℝ) * μc 1 s := fun s _ => by unfold μc; positivity
  calc (n:ℝ) * ∑ s ∈ I, (s:ℝ) * μc 1 s - 32 * (B:ℝ) ^ 2
      ≤ (n:ℝ) * ∑ s ∈ I, (s:ℝ) * μc 1 s - 32 * (B:ℝ) ^ 2 * ∑ s ∈ I, (s:ℝ) * μc 1 s := by
        have : 32 * (B:ℝ) ^ 2 * ∑ s ∈ I, (s:ℝ) * μc 1 s ≤ 32 * (B:ℝ) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hsum1 (by positivity)
        linarith
    _ = ∑ s ∈ I, ((n:ℝ) * bw 1 s - 32 * (B:ℝ) ^ 2 * bw 1 s) := by
        rw [sum_sub_distrib, mul_sum, mul_sum]
        congr 1 <;> refine sum_congr rfl (fun s hs => ?_) <;> rw [u_eq_bw 1 s (hI s hs).1]
    _ ≤ ∑ s ∈ I, (n:ℝ) * bw 1 s * (1 - 32 * (s:ℝ) ^ 2 / n) := by
        refine sum_le_sum (fun s hs => ?_)
        have hsB : (s:ℝ) ≤ B := by exact_mod_cast (hI s hs).2
        have hs0 : (0:ℝ) ≤ s := by positivity
        have hbw0 := bw_nonneg zero_le_one s
        have : (n:ℝ) * bw 1 s * (1 - 32 * (s:ℝ) ^ 2 / n) = (n:ℝ) * bw 1 s - 32 * (s:ℝ) ^ 2 * bw 1 s := by
          field_simp
        rw [this]
        have : (s:ℝ) ^ 2 ≤ (B:ℝ) ^ 2 := pow_le_pow_left₀ hs0 hsB 2
        nlinarith
    _ ≤ ∑ s ∈ I, (s:ℝ) * ex n (n / 2) (fun G => (Ycount s G : ℝ)) := by
        refine sum_le_sum (fun s hs => ?_)
        have hss := hI s hs
        exact EY_lower n s hn hss.1 (by nlinarith [hss.2])

/-! ### asymptotics in `n` -/

noncomputable def Kn (n : ℕ) : ℕ := ⌈Real.log n⌉₊

lemma Kn_tendsto : Tendsto Kn atTop atTop :=
  tendsto_nat_ceil_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma Kn_pow_div (j : ℕ) : Tendsto (fun n : ℕ => (Kn n : ℝ) ^ j / n) atTop (𝓝 0) := by
  have h := (log_pow_div_tendsto j).const_mul ((2:ℝ) ^ j)
  rw [mul_zero] at h
  refine tendsto_zero_of_le (fun k => by positivity) ?_ h
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0] with k hk hk0
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  have hK : (Kn k : ℝ) ≤ 2 * Real.log k := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.log k)
    unfold Kn; linarith
  have hK0 : (0:ℝ) ≤ Kn k := by positivity
  calc (Kn k : ℝ) ^ j / k ≤ (2 * Real.log k) ^ j / k :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hK0 hK j) hk'.le
    _ = (2:ℝ) ^ j * (Real.log k ^ j / k) := by rw [mul_pow]; ring

lemma sqrt_log_div_Kn : Tendsto (fun n : ℕ => Real.sqrt (Real.log n) / Real.sqrt (Kn n)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ => Real.sqrt (1 - 1 / (Real.log n + 1))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 / (Real.log n + 1)) atTop (𝓝 0) := by
      have := (tendsto_atTop_add_const_right _ 1 hlog).inv_tendsto_atTop
      refine this.congr (fun k => ?_); simp [one_div]
    have := ((tendsto_const_nhds (x := (1:ℝ))).sub h1)
    rw [sub_zero] at this
    have h2 := (Real.continuous_sqrt.tendsto 1).comp this
    rwa [Real.sqrt_one] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [hlog.eventually (eventually_ge_atTop 1)] with k hk
    have hK1 : Real.log k ≤ Kn k := Nat.le_ceil _
    have hK2 : (Kn k : ℝ) < Real.log k + 1 := Nat.ceil_lt_add_one (by linarith)
    have hKpos : (0:ℝ) < Kn k := by linarith
    rw [← Real.sqrt_div (by linarith)]
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ hKpos]
    have : (1 - 1 / (Real.log k + 1)) * (Kn k : ℝ) ≤ (1 - 1 / (Real.log k + 1)) * (Real.log k + 1) :=
      mul_le_mul_of_nonneg_left hK2.le (by
        rw [sub_nonneg, div_le_one (by linarith)]; linarith)
    have e : (1 - 1 / (Real.log k + 1)) * (Real.log k + 1) = Real.log k := by
      field_simp; ring
    linarith
  · filter_upwards [hlog.eventually (eventually_ge_atTop 1)] with k hk
    have hK1 : Real.log k ≤ Kn k := Nat.le_ceil _
    rw [div_le_one (Real.sqrt_pos.2 (by linarith))]
    exact Real.sqrt_le_sqrt hK1

lemma crit_tail_A : Tendsto (fun n : ℕ => Real.sqrt (Real.log n) * tail1 (Kn n)) atTop
    (𝓝 (Real.sqrt (2 / Real.pi))) := by
  have h := sqrt_log_div_Kn.mul (tail1_asymp.comp Kn_tendsto)
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [Kn_tendsto.eventually (eventually_gt_atTop 0)] with k hk
  simp only [Function.comp]
  have : Real.sqrt (Kn k) ≠ 0 := by
    have : (0:ℝ) < Kn k := by exact_mod_cast hk
    positivity
  field_simp

lemma crit_tail_B : Tendsto (fun n : ℕ => Real.sqrt (Real.log n) * tail1 (Kn n ^ 3 + 1)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h4 : Tendsto (fun n : ℕ => 4 / Real.log n) atTop (𝓝 0) := by
    have := hlog.inv_tendsto_atTop.const_mul 4
    rw [mul_zero] at this
    exact this.congr (fun k => by simp [div_eq_mul_inv])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 ?_ ?_
  · filter_upwards with k
    refine mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg (fun t => bw_nonneg zero_le_one _))
  · filter_upwards [hlog.eventually (eventually_ge_atTop 1), Kn_tendsto.eventually (eventually_ge_atTop 1)]
      with k hk hK
    have hK1 : Real.log k ≤ Kn k := Nat.le_ceil _
    have hB1 : 1 ≤ Kn k ^ 3 := Nat.one_le_pow _ _ hK
    have ht := tail1_le (Kn k ^ 3) hB1
    have hL0 : 0 < Real.log k := by linarith
    have hB : Real.log k ^ 3 ≤ ((Kn k ^ 3 : ℕ) : ℝ) := by
      push_cast; exact pow_le_pow_left₀ hL0.le hK1 3
    calc Real.sqrt (Real.log k) * tail1 (Kn k ^ 3 + 1) ≤ Real.sqrt (Real.log k) * (4 / Real.sqrt ((Kn k ^ 3 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (Real.log k) * (4 / Real.sqrt (Real.log k ^ 3)) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num)
            (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt hB)) (Real.sqrt_nonneg _)
      _ = 4 / Real.log k := by
          rw [show Real.log k ^ 3 = Real.log k ^ 2 * Real.log k by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq hL0.le]
          have : Real.sqrt (Real.log k) ≠ 0 := by positivity
          field_simp

end CritFinal

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

section CritMain
variable {n : ℕ}

lemma sum_range_u (K : ℕ) (hK : 1 ≤ K) :
    ∑ s ∈ Ico 1 K, (s:ℝ) * μc 1 s = 1 - tail1 K := by
  have h := one_sub_partial K hK
  have hsplit : ∑ s ∈ range K, (s:ℝ) * μc 1 s = ∑ s ∈ Ico 1 K, (s:ℝ) * μc 1 s := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < K)]; simp
  linarith

lemma sum_Ico_u (K B : ℕ) (hK : 1 ≤ K) (hKB : K ≤ B + 1) :
    ∑ s ∈ Ico K (B + 1), (s:ℝ) * μc 1 s = tail1 K - tail1 (B + 1) := by
  rw [sum_Ico_eq_sub _ hKB]
  have h1 := one_sub_partial K hK
  have h2 := one_sub_partial (B + 1) (by omega)
  linarith

theorem part_B (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => probability n (n / 2) fun G =>
      ε < |(outsideCount G ⌈Real.log (n : ℝ)⌉₊ : ℝ) * Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) -
        Real.sqrt (2 / Real.pi)|) atTop (𝓝 0) := by
  classical
  set c := Real.sqrt (2 / Real.pi) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- the bound that tends to zero
  have hbound : Tendsto (fun n : ℕ => (8 / ε ^ 2) * ((272 * (Kn n : ℝ) ^ 7 + (Kn n : ℝ) ^ 4) / n))
      atTop (𝓝 0) := by
    have := ((Kn_pow_div 7).const_mul 272).add (Kn_pow_div 4)
    rw [mul_zero, add_zero] at this
    have h2 := this.const_mul (8 / ε ^ 2)
    rw [mul_zero] at h2
    refine h2.congr (fun k => ?_); ring
  refine tendsto_zero_of_le (fun k => probability_nonneg _ _ _) ?_ hbound
  have hA := crit_tail_A
  have hBt := crit_tail_B
  have h7 := Kn_pow_div 7
  have h6 := Kn_pow_div 6
  filter_upwards [eventually_ge_atTop 64, hlog.eventually (eventually_ge_atTop 1),
    Kn_tendsto.eventually (eventually_ge_atTop 1),
    h6.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1 / 256)),
    h7.eventually (eventually_le_nhds (by positivity : (0:ℝ) < ε / (8 * 33))),
    hA.eventually (eventually_le_nhds (by linarith : c < c + ε / 4)),
    hA.eventually (eventually_ge_nhds (by linarith : c - ε / 8 < c)),
    hBt.eventually (eventually_le_nhds (by positivity : (0:ℝ) < ε / 8))]
    with k hk64 hL1 hK1 hK6 hK7 hAu hAl hBu
  set K := Kn k
  set B := K ^ 3
  set L := Real.log k
  set S := Real.sqrt L
  have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hS0 : 0 < S := Real.sqrt_pos.2 (by linarith)
  have hSL : S ≤ L := by
    rw [show S = Real.sqrt L from rfl]
    calc Real.sqrt L ≤ Real.sqrt (L ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = L := Real.sqrt_sq (by linarith)
  have hLK : L ≤ K := Nat.le_ceil _
  have hKR : (1:ℝ) ≤ K := by exact_mod_cast hK1
  have hBR : ((B : ℕ) : ℝ) = (K:ℝ) ^ 3 := by simp [B]
  have hB256 : 256 * B ^ 2 ≤ k := by
    have h1 : 256 * (K:ℝ) ^ 6 ≤ k := by rw [div_le_iff₀ hk0] at hK6; linarith
    have h2 : ((256 * B ^ 2 : ℕ) : ℝ) = 256 * (K:ℝ) ^ 6 := by push_cast [B]; ring
    have : ((256 * B ^ 2 : ℕ) : ℝ) ≤ k := by rw [h2]; exact h1
    exact_mod_cast this
  have hB32 : 32 * B ^ 2 ≤ k := by omega
  have hKB : K ≤ B := by
    show K ≤ K ^ 3
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ 3 := Nat.pow_le_pow_right hK1 (by norm_num)
  -- bookkeeping quantities
  set q := (k:ℝ) / S with hq
  have hq0 : 0 < q := div_pos hk0 hS0
  set t := ε / 2 * q with ht
  have ht0 : 0 < t := by positivity
  set I1 := Ico 1 K
  set I2 := Ico K (B + 1)
  have hI1 : ∀ s ∈ I1, 1 ≤ s ∧ s ≤ B := by
    intro s hs; simp only [I1, mem_Ico] at hs; exact ⟨hs.1, by omega⟩
  have hI2 : ∀ s ∈ I2, 1 ≤ s ∧ s ≤ B := by
    intro s hs; simp only [I2, mem_Ico] at hs; exact ⟨by omega, by omega⟩
  have hE1 := ex_Zc_lower k B hk64 hB32 I1 hI1
  have hE2 := ex_Zc_lower k B hk64 hB32 I2 hI2
  rw [sum_range_u K hK1] at hE1
  rw [sum_Ico_u K B hK1 (by omega)] at hE2
  -- deterministic conditions
  have hKpow : (32 * (B:ℝ) ^ 2 + B) * S / k ≤ ε / 8 := by
    have h1 : (32 * (B:ℝ) ^ 2 + B) * S ≤ 33 * (K:ℝ) ^ 7 := by
      rw [hBR]
      have hK3 : (K:ℝ) ^ 3 ≤ (K:ℝ) ^ 6 := pow_le_pow_right₀ hKR (by norm_num)
      have hSK : S ≤ K := le_trans hSL hLK
      have e : ((K:ℝ) ^ 3) ^ 2 = (K:ℝ) ^ 6 := by ring
      calc (32 * ((K:ℝ) ^ 3) ^ 2 + (K:ℝ) ^ 3) * S ≤ (32 * (K:ℝ) ^ 6 + (K:ℝ) ^ 6) * K := by
            rw [e]
            exact mul_le_mul (by linarith) hSK hS0.le (by positivity)
        _ = 33 * (K:ℝ) ^ 7 := by ring
    calc (32 * (B:ℝ) ^ 2 + B) * S / k ≤ 33 * (K:ℝ) ^ 7 / k := div_le_div_of_nonneg_right h1 hk0.le
      _ = 33 * ((K:ℝ) ^ 7 / k) := by ring
      _ ≤ 33 * (ε / (8 * 33)) := by gcongr
      _ = ε / 8 := by ring
  have hkne : (k:ℝ) ≠ 0 := hk0.ne'
  have hSne : S ≠ 0 := hS0.ne'
  have h32 : 32 * (B:ℝ) ^ 2 * S / k ≤ ε / 8 := by
    refine le_trans ?_ hKpow
    exact div_le_div_of_nonneg_right (by nlinarith [(by positivity : (0:ℝ) ≤ B)]) hk0.le
  have hD1 : (k:ℝ) * tail1 K + 32 * (B:ℝ) ^ 2 ≤ (c + ε / 2) * q := by
    calc (k:ℝ) * tail1 K + 32 * (B:ℝ) ^ 2 = q * (S * tail1 K + 32 * (B:ℝ) ^ 2 * S / k) := by
          rw [hq]; field_simp
      _ ≤ q * (c + ε / 2) := mul_le_mul_of_nonneg_left (by linarith) hq0.le
      _ = (c + ε / 2) * q := by ring
  have hD2 : (c - ε / 2) * q + B + 32 * (B:ℝ) ^ 2 ≤ (k:ℝ) * (tail1 K - tail1 (B + 1)) := by
    have hBu' : S * tail1 (B + 1) ≤ ε / 8 := hBu
    calc (c - ε / 2) * q + B + 32 * (B:ℝ) ^ 2 = q * ((c - ε / 2) + (32 * (B:ℝ) ^ 2 + B) * S / k) := by
          rw [hq]; field_simp; ring
      _ ≤ q * (S * tail1 K - S * tail1 (B + 1)) := mul_le_mul_of_nonneg_left (by linarith) hq0.le
      _ = (k:ℝ) * (tail1 K - tail1 (B + 1)) := by rw [hq]; field_simp
  -- pointwise inclusion
  have hpt : ∀ G ∈ Ω k (k / 2),
      ε < |(outsideCount G K : ℝ) * S / k - c| →
        Zc I1 G ≤ ex k (k / 2) (Zc I1) - t ∨ Zc I2 G ≤ ex k (k / 2) (Zc I2) - t := by
    intro G hG h
    have hGa := subset_of_mem_Ω hG
    have hup := oc_upper hGa K
    have hlo := oc_lower hGa K B hKB
    have hX : (outsideCount G K : ℝ) * S / k = (outsideCount G K : ℝ) / q := by
      rw [hq]; field_simp
    rw [hX] at h
    rcases lt_abs.1 h with h1 | h1
    · left
      have h2 : c + ε < (outsideCount G K : ℝ) / q := by linarith
      rw [lt_div_iff₀ hq0] at h2
      rw [ht]; linarith
    · right
      have h2 : (outsideCount G K : ℝ) / q < c - ε := by linarith
      rw [div_lt_iff₀ hq0] at h2
      rw [ht]; linarith
  have hcheb1 := Zc_cheb k B K hk64 hB256 I1 hI1 (fun s hs => mem_range.2 (mem_Ico.1 hs).2) ht0
  have hcheb2 := Zc_cheb k B (B + 1) hk64 hB256 I2 hI2 (fun s hs => mem_range.2 (mem_Ico.1 hs).2) ht0
  calc probability k (k / 2) (fun G => ε < |(outsideCount G ⌈Real.log (k : ℝ)⌉₊ : ℝ) *
        Real.sqrt (Real.log (k : ℝ)) / (k : ℝ) - Real.sqrt (2 / Real.pi)|)
      ≤ probability k (k / 2) (fun G => Zc I1 G ≤ ex k (k / 2) (Zc I1) - t ∨
          Zc I2 G ≤ ex k (k / 2) (Zc I2) - t) := probability_mono hpt
    _ ≤ probability k (k / 2) (fun G => Zc I1 G ≤ ex k (k / 2) (Zc I1) - t) +
          probability k (k / 2) (fun G => Zc I2 G ≤ ex k (k / 2) (Zc I2) - t) :=
        probability_or_le _ _ _
    _ ≤ 2 * ((272 * (B:ℝ) ^ 2 * k + B * k) / t ^ 2) := by linarith
    _ = (8 / ε ^ 2) * (L * (272 * (B:ℝ) ^ 2 + B) / k) := by
        have hSsq : S ^ 2 = L := Real.sq_sqrt (by linarith)
        have ht2 : t ^ 2 = ε ^ 2 * (k:ℝ) ^ 2 / (4 * L) := by
          rw [ht, hq, mul_pow, div_pow, div_pow, hSsq]; ring
        have hkne : (k:ℝ) ≠ 0 := hk0.ne'
        have hεne : ε ≠ 0 := hε.ne'
        have hLne : L ≠ 0 := by linarith
        rw [ht2]; field_simp; ring
    _ ≤ (8 / ε ^ 2) * ((272 * (K:ℝ) ^ 7 + (K:ℝ) ^ 4) / k) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hk0.le) (by positivity)
        rw [hBR]
        calc L * (272 * ((K:ℝ) ^ 3) ^ 2 + (K:ℝ) ^ 3) ≤ (K:ℝ) * (272 * ((K:ℝ) ^ 3) ^ 2 + (K:ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_right hLK (by positivity)
          _ = 272 * (K:ℝ) ^ 7 + (K:ℝ) ^ 4 := by ring

end CritMain

end OMA.P240441
namespace OMA.P240441
open OMA.S_mo_240441 Finset Filter
open scoped Topology

section Glue
variable {n : ℕ}

lemma oc_pos_EvA {G : Edges n} {s1 : ℕ} (h : 0 < outsideCount G s1) : EvA s1 G := by
  classical
  have hR : (0:ℝ) < outsideCount G s1 := by exact_mod_cast h
  rw [oc_eq] at hR
  by_cases hsL : s1 ≤ Lmax G
  · rw [if_pos hsL] at hR
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        exfalso
        unfold Bcount at hR
        have := (Nat.cast_nonneg (Lmax G) : (0:ℝ) ≤ _)
        simp at hR
        linarith
      · exact h0
    obtain ⟨v0, hv0⟩ := exists_Lmax G hn
    have hlt : (comp G v0).card < Bcount s1 G := by
      have h1 : (Lmax G : ℝ) < Bcount s1 G := by linarith
      have h2 : Lmax G < Bcount s1 G := by exact_mod_cast h1
      rw [hv0]; exact h2
    have hex : ∃ w, s1 ≤ (comp G w).card ∧ w ∉ comp G v0 := by
      by_contra hno
      push Not at hno
      have : univ.filter (fun w : Fin n => s1 ≤ (comp G w).card) ⊆ comp G v0 := by
        intro w hw; exact hno w (mem_filter.1 hw).2
      have := card_le_card this
      unfold Bcount at hlt
      omega
    obtain ⟨w, hw, hwv⟩ := hex
    exact ⟨v0, w, by rw [hv0]; exact hsL, hw, fun hr => hwv (mem_comp.2 hr)⟩
  · rw [if_neg hsL, Bcount_eq_zero G (by omega)] at hR
    simp at hR

theorem main_proof : type_of% @OMA.S_mo_240441.main := by
  refine ⟨fun c m hc hmN hm => ?_, part_B⟩
  -- part (a)
  have ha : ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => probability n (m n) fun G =>
        ε < |(outsideCount G k : ℝ) / (n : ℝ) - finiteTreeTail c k|) atTop (𝓝 0) := by
    intro k hk ε hε
    by_cases hc1 : c ≤ 1
    · exact part_a_le1 hc hc1 hm hmN k hk ε hε
    · exact part_a_gt1 (by linarith) hm hmN k hk ε hε
  have hT : ∃ T, HasSum (fun j => bw c (j + 1)) T := by
    by_cases hc1 : c ≤ 1
    · exact ⟨1, Tm_eq_one hc hc1⟩
    · obtain ⟨T, _, hT⟩ := Tm_lt_one (by linarith : 1 < c)
      exact ⟨T, hT⟩
  obtain ⟨T, hTs⟩ := hT
  refine ⟨ha, fun f hf ε hε => part_b_of_a hTs ha f hf ε hε, fun hc1 => ?_⟩
  -- part (c)
  obtain ⟨β, hβ, _, hkey⟩ := key_bound hc1
  refine ⟨Dc c, Dc_pos hc1, ?_⟩
  have hE2 := E2_tendsto hc1 hβ hkey m hm hmN
  refine tendsto_zero_of_le (fun k => probability_nonneg _ _ _)
    (Eventually.of_forall (fun k => probability_mono (fun G _ h => oc_pos_EvA h))) hE2

end Glue

end OMA.P240441

open OMA.P240441 in
theorem OMA.solution : type_of% @OMA.S_mo_240441.main := by
  exact main_proof
