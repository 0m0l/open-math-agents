import OMAStatements.S_mo_378950
import Mathlib

-- Credit: @pankajarm
-- Proof follows the first-moment (upper) and fixed-partition (lower) arguments of
-- Bollobas, Catlin and Erdos (1980), Hadwiger conjecture is true for almost every graph.

open Filter
open scoped Topology


namespace X300W1

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def pr (P : (α → Bool) → Prop) : ℝ :=
  (Nat.card {x // P x} : ℝ) / (Fintype.card (α → Bool) : ℝ)

lemma cardB_pos : (0:ℝ) < (Fintype.card (α → Bool) : ℝ) := by
  exact_mod_cast Fintype.card_pos

lemma pr_congr {P Q : (α → Bool) → Prop} (h : ∀ x, P x ↔ Q x) : pr P = pr Q := by
  have : P = Q := funext fun x => propext (h x)
  rw [this]

lemma pr_nonneg (P : (α → Bool) → Prop) : 0 ≤ pr P := by
  unfold pr; exact div_nonneg (by positivity) cardB_pos.le

lemma pr_mono {P Q : (α → Bool) → Prop} (h : ∀ x, P x → Q x) : pr P ≤ pr Q := by
  unfold pr
  apply div_le_div_of_nonneg_right _ cardB_pos.le
  exact_mod_cast Nat.card_le_card_of_injective (fun x : {x // P x} => (⟨x.1, h _ x.2⟩ : {x // Q x}))
    (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))

lemma pr_true : pr (fun _ : α → Bool => True) = 1 := by
  unfold pr
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)), Nat.card_eq_fintype_card]
  exact div_self cardB_pos.ne'

lemma pr_empty {P : (α → Bool) → Prop} (h : ∀ x, ¬ P x) : pr P = 0 := by
  unfold pr
  have : IsEmpty {x // P x} := ⟨fun x => h x.1 x.2⟩
  rw [Nat.card_of_isEmpty]; simp

lemma pr_not (P : (α → Bool) → Prop) : pr (fun x => ¬ P x) = 1 - pr P := by
  classical
  unfold pr
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  have h1 : Fintype.card {x // P x} ≤ Fintype.card (α → Bool) := Fintype.card_subtype_le _
  rw [Nat.cast_sub h1, sub_div, div_self cardB_pos.ne']

lemma pr_le_one (P : (α → Bool) → Prop) : pr P ≤ 1 := by
  rw [← pr_true (α := α)]; exact pr_mono (fun _ _ => trivial)

lemma pr_or (P Q : (α → Bool) → Prop) : pr (fun x => P x ∨ Q x) ≤ pr P + pr Q := by
  classical
  unfold pr
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ cardB_pos.le
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype, Finset.filter_or]
  exact_mod_cast Finset.card_union_le _ _

lemma pr_exists_le {ι : Type*} (s : Finset ι) (P : ι → (α → Bool) → Prop) :
    pr (fun x => ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, pr (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [pr_empty (by simp)]; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    calc pr (fun x => ∃ i ∈ insert a s, P i x) = pr (fun x => P a x ∨ ∃ i ∈ s, P i x) :=
          pr_congr (fun x => by simp)
      _ ≤ pr (P a) + pr (fun x => ∃ i ∈ s, P i x) := pr_or _ _
      _ ≤ _ := by linarith

def merge (A : Finset α) (x y : α → Bool) : α → Bool := fun a => if a ∈ A then x a else y a

lemma merge_merge1 (A : Finset α) (x y : α → Bool) : merge A (merge A x y) (merge A y x) = x := by
  funext a; unfold merge; by_cases h : a ∈ A <;> simp [h]

lemma pr_and (A : Finset α) (P Q : (α → Bool) → Prop)
    (hP : ∀ x y, (∀ a ∈ A, x a = y a) → P x → P y)
    (hQ : ∀ x y, (∀ a ∉ A, x a = y a) → Q x → Q y) :
    pr (fun x => P x ∧ Q x) = pr P * pr Q := by
  unfold pr
  have hN : (0:ℝ) < (Fintype.card (α → Bool) : ℝ) := cardB_pos
  have key : Nat.card {x // P x ∧ Q x} * Fintype.card (α → Bool) =
      Nat.card {x // P x} * Nat.card {x // Q x} := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_prod, ← Nat.card_prod]
    have e1 : {x // P x ∧ Q x} × (α → Bool) ≃ {p : (α → Bool) × (α → Bool) // P p.1 ∧ Q p.1} :=
      { toFun := fun z => ⟨(z.1.1, z.2), z.1.2⟩
        invFun := fun z => (⟨z.1.1, z.2⟩, z.1.2)
        left_inv := fun z => rfl
        right_inv := fun z => rfl }
    have e3 : {p : (α → Bool) × (α → Bool) // P p.1 ∧ Q p.2} ≃ {x // P x} × {x // Q x} :=
      { toFun := fun z => (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
        invFun := fun z => ⟨(z.1.1, z.2.1), z.1.2, z.2.2⟩
        left_inv := fun z => rfl
        right_inv := fun z => rfl }
    have e2 : {p : (α → Bool) × (α → Bool) // P p.1 ∧ Q p.1} ≃
        {p : (α → Bool) × (α → Bool) // P p.1 ∧ Q p.2} :=
      { toFun := fun z => ⟨(merge A z.1.1 z.1.2, merge A z.1.2 z.1.1),
          hP _ _ (fun a ha => by simp [merge, ha]) z.2.1,
          hQ _ _ (fun a ha => by simp [merge, ha]) z.2.2⟩
        invFun := fun z => ⟨(merge A z.1.1 z.1.2, merge A z.1.2 z.1.1),
          hP _ _ (fun a ha => by simp [merge, ha]) z.2.1,
          hQ _ _ (fun a ha => by simp [merge, ha]) z.2.2⟩
        left_inv := fun z => by
          apply Subtype.ext; simp only [merge_merge1]
        right_inv := fun z => by
          apply Subtype.ext; simp only [merge_merge1] }
    exact Nat.card_congr (e1.trans (e2.trans e3))
  have key' : (Nat.card {x // P x ∧ Q x} : ℝ) * (Fintype.card (α → Bool) : ℝ) = (Nat.card {x // P x} : ℝ) * Nat.card {x // Q x} := by
    exact_mod_cast key
  field_simp
  linear_combination key'

lemma pr_forall_finset {ι : Type*} (s : Finset ι) (D : ι → Finset α) (P : ι → (α → Bool) → Prop)
    (hD : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (D i) (D j))
    (hP : ∀ i ∈ s, ∀ x y, (∀ a ∈ D i, x a = y a) → P i x → P i y) :
    pr (fun x => ∀ i ∈ s, P i x) = ∏ i ∈ s, pr (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.prod_empty]
             exact pr_true
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rw [← ih (fun i hi j hj hij => hD i (by simp [hi]) j (by simp [hj]) hij)
      (fun i hi => hP i (by simp [hi]))]
    rw [← pr_and (D a) (P a) (fun x => ∀ i ∈ s, P i x) (hP a (by simp))]
    · exact pr_congr (fun x => by simp)
    · intro x y hxy hx i hi
      apply hP i (by simp [hi]) x y _ (hx i hi)
      intro b hb
      apply hxy
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      exact Finset.disjoint_left.mp (hD i (by simp [hi]) a (by simp) hne) hb

lemma pr_coord_eq (a : α) : pr (fun x : α → Bool => x a = false) = 1 / 2 := by
  have hflip : pr (fun x : α → Bool => x a = false) = pr (fun x : α → Bool => x a = true) := by
    unfold pr
    congr 2
    apply Nat.card_congr
    exact
      { toFun := fun z => ⟨Function.update z.1 a true, by simp⟩
        invFun := fun z => ⟨Function.update z.1 a false, by simp⟩
        left_inv := fun z => by
          apply Subtype.ext; funext b
          by_cases h : b = a
          · subst h; simp [z.2]
          · simp [Function.update_of_ne h]
        right_inv := fun z => by
          apply Subtype.ext; funext b
          by_cases h : b = a
          · subst h; simp [z.2]
          · simp [Function.update_of_ne h] }
  have hn := pr_not (fun x : α → Bool => x a = false)
  have : pr (fun x : α → Bool => ¬ x a = false) = pr (fun x : α → Bool => x a = true) :=
    pr_congr (fun x => by simp)
  linarith

lemma pr_coord_true (a : α) : pr (fun x : α → Bool => x a = true) = 1 / 2 := by
  have hn := pr_not (fun x : α → Bool => x a = false)
  have : pr (fun x : α → Bool => ¬ x a = false) = pr (fun x : α → Bool => x a = true) :=
    pr_congr (fun x => by simp)
  rw [pr_coord_eq] at hn; linarith

lemma pr_all_false (D : Finset α) : pr (fun x : α → Bool => ∀ e ∈ D, x e = false) = (1/2) ^ D.card := by
  rw [pr_forall_finset D (fun e => {e}) (fun e x => x e = false)]
  · simp [pr_coord_eq]
  · intro i _ j _ hij; simpa using hij
  · intro i _ x y hxy hx; rw [← hxy i (by simp)]; exact hx

lemma pr_exists_true (D : Finset α) : pr (fun x : α → Bool => ∃ e ∈ D, x e = true) = 1 - (1/2) ^ D.card := by
  rw [← pr_all_false, ← pr_not]; exact pr_congr (fun x => by simp)

lemma pr_not_both (a b : α) (hab : a ≠ b) :
    pr (fun x : α → Bool => ¬ (x a = true ∧ x b = true)) = 3 / 4 := by
  rw [pr_not, pr_and {a} (fun x => x a = true) (fun x => x b = true)]
  · rw [pr_coord_true, pr_coord_true]; norm_num
  · intro x y h hx; rw [← h a (by simp)]; exact hx
  · intro x y h hx; rw [← h b (by simpa using hab.symm)]; exact hx

/-- sum of indicators -/
lemma sum_ind (P : (α → Bool) → Prop) [DecidablePred P] :
    (∑ x : α → Bool, (if P x then (1:ℝ) else 0)) = pr P * Fintype.card (α → Bool) := by
  unfold pr
  rw [div_mul_cancel₀ _ cardB_pos.ne', Finset.sum_boole, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

end X300W1
namespace X300W1
open OMA.S_mo_378950

abbrev Ed (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def rel {n : ℕ} (x : Ed n → Bool) (u v : Fin n) : Prop :=
  (∃ h : u < v, x ⟨(u, v), h⟩ = true) ∨ (∃ h : v < u, x ⟨(v, u), h⟩ = true)

lemma rel_symm {n : ℕ} (x : Ed n → Bool) (u v : Fin n) (h : rel x u v) : rel x v u := by
  unfold rel at *; exact h.symm

lemma rel_irr {n : ℕ} (x : Ed n → Bool) (u : Fin n) (h : rel x u u) : False := by
  unfold rel at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl _ h

def toG {n : ℕ} (x : Ed n → Bool) : SimpleGraph (Fin n) where
  Adj := rel x
  symm := ⟨fun u v h => rel_symm x u v h⟩
  loopless := ⟨fun u h => rel_irr x u h⟩

lemma toG_adj {n : ℕ} (x : Ed n → Bool) (u v : Fin n) : (toG x).Adj u v ↔ rel x u v := Iff.rfl

lemma adj_lt {n : ℕ} (x : Ed n → Bool) {u v : Fin n} (h : u < v) :
    (toG x).Adj u v ↔ x ⟨(u, v), h⟩ = true := by
  rw [toG_adj]; unfold rel
  constructor
  · rintro (⟨h', hh⟩ | ⟨h', _⟩)
    · exact hh
    · exact absurd h (lt_asymm h')
  · intro hx; exact Or.inl ⟨h, hx⟩

lemma adj_e {n : ℕ} (x : Ed n → Bool) (e : Ed n) : (toG x).Adj e.1.1 e.1.2 ↔ x e = true :=
  adj_lt x e.2

lemma toG_bij (n : ℕ) : Function.Bijective (toG (n := n)) := by
  classical
  constructor
  · intro x y hxy
    funext e
    have h1 := adj_e x e
    have h2 := adj_e y e
    rw [hxy] at h1
    rw [h1] at h2
    cases hx : x e <;> cases hy : y e <;> simp_all
  · intro G
    refine ⟨fun e => decide (G.Adj e.1.1 e.1.2), ?_⟩
    ext u v
    rw [toG_adj]; unfold rel
    simp only [decide_eq_true_eq]
    constructor
    · rintro (⟨h, hh⟩ | ⟨h, hh⟩)
      · exact hh
      · exact hh.symm
    · intro h
      rcases lt_trichotomy u v with huv | huv | huv
      · exact Or.inl ⟨huv, h⟩
      · subst huv; exact (G.ne_of_adj h rfl).elim
      · exact Or.inr ⟨huv, h.symm⟩

lemma expected_eq (n : ℕ) : expected n =
    (∑ x : Ed n → Bool, (hadwiger (toG x) : ℝ)) / (Fintype.card (Ed n → Bool) : ℝ) := by
  classical
  have h1 := Fintype.sum_bijective (toG (n := n)) (toG_bij n) (fun x => (hadwiger (toG x) : ℝ))
    (fun G => (hadwiger G : ℝ)) (fun x => rfl)
  have h2 := Fintype.card_of_bijective (toG_bij n)
  rw [h1, h2]
  unfold expected
  congr! 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext; simp
  · rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]

lemma minor_le {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ} (h : HasCompleteMinor G k) : k ≤ n := by
  obtain ⟨bags, hc, hd⟩ := h
  have hne : ∀ i, (bags i).Nonempty := fun i => by
    obtain ⟨⟨v, hv⟩⟩ := (hc i).nonempty
    exact ⟨v, hv⟩
  choose f hf using hne
  have : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact Finset.disjoint_left.mp (hd i j hne).1 (hf i) (hij ▸ hf j)
  simpa using Fintype.card_le_of_injective f this

lemma minor_zero {n : ℕ} (G : SimpleGraph (Fin n)) : HasCompleteMinor G 0 :=
  ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

lemma minor_mono {n : ℕ} {G : SimpleGraph (Fin n)} {k k' : ℕ} (hk : k' ≤ k)
    (h : HasCompleteMinor G k) : HasCompleteMinor G k' := by
  obtain ⟨bags, hc, hd⟩ := h
  refine ⟨fun i => bags (Fin.castLE hk i), fun i => hc _, fun i j hij => hd _ _ ?_⟩
  intro h'; exact hij (Fin.castLE_injective hk h')

lemma minor_bdd {n : ℕ} (G : SimpleGraph (Fin n)) : BddAbove {k | HasCompleteMinor G k} :=
  ⟨n, fun _ hk => minor_le hk⟩

lemma hadwiger_le {n : ℕ} (G : SimpleGraph (Fin n)) : hadwiger G ≤ n :=
  csSup_le ⟨0, minor_zero G⟩ (fun _ hk => minor_le hk)

lemma le_hadwiger {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ} (h : HasCompleteMinor G k) :
    k ≤ hadwiger G := le_csSup (minor_bdd G) h

lemma minor_of_le_hadwiger {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ} (h : k ≤ hadwiger G) :
    HasCompleteMinor G k :=
  minor_mono h (Nat.sSup_mem ⟨0, minor_zero G⟩ (minor_bdd G))

/-! Edge sets between vertex sets -/

def DS {n : ℕ} (S T : Finset (Fin n)) : Finset (Ed n) :=
  Finset.univ.filter (fun e => (e.1.1 ∈ S ∧ e.1.2 ∈ T) ∨ (e.1.1 ∈ T ∧ e.1.2 ∈ S))

lemma adj_DS {n : ℕ} (x : Ed n → Bool) (S T : Finset (Fin n)) :
    (∃ u ∈ S, ∃ v ∈ T, (toG x).Adj u v) ↔ ∃ e ∈ DS S T, x e = true := by
  simp only [toG_adj]
  constructor
  · rintro ⟨u, hu, v, hv, (⟨h, hx⟩ | ⟨h, hx⟩)⟩
    · exact ⟨⟨(u, v), h⟩, by simp [DS, hu, hv], hx⟩
    · exact ⟨⟨(v, u), h⟩, by simp [DS, hu, hv], hx⟩
  · rintro ⟨e, he, hx⟩
    simp only [DS, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, h1, _, h2, (adj_e x e).2 hx⟩
    · exact ⟨_, h2, _, h1, rel_symm x _ _ ((adj_e x e).2 hx)⟩

lemma card_DS_le {n : ℕ} (S T : Finset (Fin n)) (hST : Disjoint S T) :
    (DS S T).card ≤ S.card * T.card := by
  classical
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun e => if e.1.1 ∈ S then (e.1.1, e.1.2) else (e.1.2, e.1.1)) ?_ ?_
  · intro e he
    simp only [DS, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · have : e.1.1 ∉ S := Finset.disjoint_right.mp hST h1
      simp [this, h1, h2]
  · intro e he e' he' hee
    simp only [DS, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he he'
    have hlt := e.2
    have hlt' := e'.2
    simp only at hee
    apply Subtype.ext
    split_ifs at hee with h1 h2 h2
    · exact hee
    · simp only [Prod.mk.injEq] at hee
      exact absurd (hee.1 ▸ hee.2 ▸ hlt) (lt_asymm hlt')
    · simp only [Prod.mk.injEq] at hee
      exact absurd (hee.1 ▸ hee.2 ▸ hlt) (lt_asymm hlt')
    · simp only [Prod.mk.injEq] at hee
      exact Prod.ext hee.2 hee.1

lemma card_DS_ge {n : ℕ} (S T : Finset (Fin n)) (hST : Disjoint S T) :
    S.card * T.card ≤ (DS S T).card := by
  classical
  rw [← Finset.card_product, ← Finset.card_map (Function.Embedding.subtype _)]
  have hne : ∀ p ∈ S ×ˢ T, p.1 ≠ p.2 := by
    intro p hp h
    rw [Finset.mem_product] at hp
    exact Finset.disjoint_left.mp hST hp.1 (h ▸ hp.2)
  refine Finset.card_le_card_of_injOn (fun p => (min p.1 p.2, max p.1 p.2)) ?_ ?_
  · intro p hp
    have hp' := Finset.mem_product.mp hp
    have hn := hne p hp
    rw [Finset.mem_coe, Finset.mem_map]
    refine ⟨⟨(min p.1 p.2, max p.1 p.2), min_lt_max.2 hn⟩, ?_, rfl⟩
    simp only [DS, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_or_gt_of_ne hn with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact Or.inl hp'
    · rw [min_eq_right h.le, max_eq_left h.le]; exact Or.inr ⟨hp'.2, hp'.1⟩
  · intro p hp q hq hpq
    have hp' := Finset.mem_product.mp hp
    have hq' := Finset.mem_product.mp hq
    have hn := hne p hp
    have hn' := hne q hq
    simp only [Prod.mk.injEq] at hpq
    rcases lt_or_gt_of_ne hn with h | h <;> rcases lt_or_gt_of_ne hn' with h' | h'
    · rw [min_eq_left h.le, max_eq_right h.le, min_eq_left h'.le, max_eq_right h'.le] at hpq
      exact Prod.ext hpq.1 hpq.2
    · rw [min_eq_left h.le, max_eq_right h.le, min_eq_right h'.le, max_eq_left h'.le] at hpq
      exact absurd (hpq.1 ▸ hp'.1) (Finset.disjoint_right.mp hST (hq'.2))
    · rw [min_eq_right h.le, max_eq_left h.le, min_eq_left h'.le, max_eq_right h'.le] at hpq
      exact absurd (hpq.1 ▸ hq'.1) (Finset.disjoint_right.mp hST (hp'.2))
    · rw [min_eq_right h.le, max_eq_left h.le, min_eq_right h'.le, max_eq_left h'.le] at hpq
      exact Prod.ext hpq.2 hpq.1

/-! pairs -/

def prs (m : ℕ) : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1 < p.2)

lemma card_prs (m : ℕ) : (prs m).card * 2 + m = m * m := by
  classical
  have h1 : ((Finset.univ : Finset (Fin m)).offDiag).card = m * m - m := by
    rw [Finset.offDiag_card]; simp
  have h2 : (Finset.univ : Finset (Fin m)).offDiag.card =
      (prs m).card + (Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, prs, Finset.mem_union,
        Finset.mem_filter]
      constructor
      · intro h; exact lt_or_gt_of_ne h
      · rintro (h | h)
        · exact ne_of_lt h
        · exact ne_of_gt h
    · rw [Finset.disjoint_left]
      intro p hp hp'
      simp only [prs, Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
      exact lt_asymm hp hp'
  have h3 : (Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)).card = (prs m).card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp; simpa [prs] using hp
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro q hq
      refine ⟨(q.2, q.1), by simpa [prs] using hq, rfl⟩
  have hmm : m ≤ m * m := Nat.le_mul_self m
  omega

end X300W1

namespace X300W1
open OMA.S_mo_378950

def cls {n m : ℕ} (f : Fin n → Option (Fin m)) (i : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun v => f v = some i)

def Ev {n m : ℕ} (s : ℕ) (f : Fin n → Option (Fin m)) (x : Ed n → Bool) : Prop :=
  (∀ i, (cls f i).card ≤ s) ∧ ∀ p ∈ prs m, ∃ e ∈ DS (cls f p.1) (cls f p.2), x e = true

lemma cls_disj {n m : ℕ} (f : Fin n → Option (Fin m)) {i j : Fin m} (h : i ≠ j) :
    Disjoint (cls f i) (cls f j) := by
  rw [Finset.disjoint_left]; intro v hi hj
  simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  rw [hi] at hj; exact h (Option.some.inj hj)

lemma DS_cls_disj {n m : ℕ} (f : Fin n → Option (Fin m)) (p q : Fin m × Fin m)
    (hp : p ∈ prs m) (hq : q ∈ prs m) (hpq : p ≠ q) :
    Disjoint (DS (cls f p.1) (cls f p.2)) (DS (cls f q.1) (cls f q.2)) := by
  simp only [prs, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  rw [Finset.disjoint_left]
  intro e h1 h2
  simp only [DS, cls, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  apply hpq
  rw [Fin.lt_def] at hp hq
  rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
  · rw [a1, Option.some.injEq] at b1
    rw [a2, Option.some.injEq] at b2
    rw [Fin.ext_iff] at b1 b2
    refine Prod.ext ?_ ?_ <;> rw [Fin.ext_iff] <;> omega

lemma pr_Ev {n m : ℕ} (s : ℕ) (f : Fin n → Option (Fin m)) :
    pr (Ev s f) ≤ (1 - (1/2:ℝ)^(s*s))^(prs m).card := by
  have hq0 : (0:ℝ) ≤ 1 - (1/2:ℝ)^(s*s) := by
    have : (1/2:ℝ)^(s*s) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  by_cases hs : ∀ i, (cls f i).card ≤ s
  · calc pr (Ev s f) ≤ pr (fun x => ∀ p ∈ prs m, ∃ e ∈ DS (cls f p.1) (cls f p.2), x e = true) :=
          pr_mono (fun x hx => hx.2)
      _ = ∏ p ∈ prs m, pr (fun x : Ed n → Bool => ∃ e ∈ DS (cls f p.1) (cls f p.2), x e = true) := by
          apply pr_forall_finset (prs m) (fun p => DS (cls f p.1) (cls f p.2))
          · intro p hp q hq hpq; exact DS_cls_disj f p q hp hq hpq
          · intro p _ x y hxy hx
            obtain ⟨e, he, hx⟩ := hx
            exact ⟨e, he, by rw [← hxy e he]; exact hx⟩
      _ ≤ ∏ p ∈ prs m, (1 - (1/2:ℝ)^(s*s)) := by
          apply Finset.prod_le_prod
          · intro p _; exact pr_nonneg _
          · intro p hp
            rw [pr_exists_true]
            have hp' : p.1 ≠ p.2 := by
              simp only [prs, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact ne_of_lt hp
            have hc : (DS (cls f p.1) (cls f p.2)).card ≤ s * s :=
              (card_DS_le _ _ (cls_disj f hp')).trans (Nat.mul_le_mul (hs _) (hs _))
            have : (1/2:ℝ)^(s*s) ≤ (1/2:ℝ)^(DS (cls f p.1) (cls f p.2)).card :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
            linarith
      _ = _ := Finset.prod_const _
  · rw [pr_empty (fun x hx => hs hx.1)]; exact pow_nonneg hq0 _

lemma minor_to_Ev {n m s K : ℕ} (x : Ed n → Bool) (hK : m * (s+1) + n ≤ K * (s+1))
    (h : HasCompleteMinor (toG x) K) : ∃ f : Fin n → Option (Fin m), Ev s f x := by
  classical
  obtain ⟨bags, hc, hd⟩ := h
  set small := Finset.univ.filter (fun i : Fin K => (bags i).card ≤ s) with hsmall
  set large := Finset.univ.filter (fun i : Fin K => ¬ (bags i).card ≤ s) with hlarge
  have hsl : small.card + large.card = K := by
    rw [hsmall, hlarge, Finset.card_filter_add_card_filter_not]; simp
  have hlb : large.card * (s+1) ≤ ∑ i ∈ large, (bags i).card := by
    have := Finset.card_nsmul_le_sum large (fun i => (bags i).card) (s+1) (fun i hi => by
      simp only [hlarge, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega)
    simpa [smul_eq_mul] using this
  have hub : ∑ i ∈ large, (bags i).card ≤ n := by
    rw [← Finset.card_biUnion]
    · simpa using Finset.card_le_univ (large.biUnion bags)
    · intro i _ j _ hij; exact (hd i j hij).1
  have hm : m ≤ small.card := by
    have : m * (s+1) ≤ small.card * (s+1) := by nlinarith
    exact Nat.le_of_mul_le_mul_right this (Nat.succ_pos s)
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq hm
  let g := t.orderEmbOfFin htc
  have hg : ∀ i, g i ∈ small := fun i => hts (t.orderEmbOfFin_mem htc i)
  have ginj : Function.Injective g := g.injective
  let f : Fin n → Option (Fin m) := fun v =>
    if h : ∃ i, v ∈ bags (g i) then some h.choose else none
  have hcls : ∀ i, cls f i = bags (g i) := by
    intro i; ext v
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and, f]
    constructor
    · intro hv
      by_cases h : ∃ i, v ∈ bags (g i)
      · rw [dif_pos h, Option.some.injEq] at hv; rw [← hv]; exact h.choose_spec
      · rw [dif_neg h] at hv; simp at hv
    · intro hv
      have h : ∃ i, v ∈ bags (g i) := ⟨i, hv⟩
      rw [dif_pos h, Option.some.injEq]
      by_contra hne
      exact Finset.disjoint_left.mp (hd _ _ (fun e => hne (ginj e))).1 h.choose_spec hv
  refine ⟨f, fun i => ?_, fun p hp => ?_⟩
  · rw [hcls]; have := hg i
    simp only [hsmall, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
  · rw [hcls, hcls, ← adj_DS]
    have hp' : p.1 ≠ p.2 := by
      simp only [prs, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact ne_of_lt hp
    obtain ⟨_, u, hu, v, hv, huv⟩ := hd (g p.1) (g p.2) (fun e => hp' (ginj e))
    exact ⟨u, hu, v, hv, huv⟩

lemma pr_minor_le (n m s K : ℕ) (hK : m * (s+1) + n ≤ K * (s+1)) :
    pr (fun x : Ed n → Bool => HasCompleteMinor (toG x) K) ≤
      ((m:ℝ)+1)^n * (1 - (1/2:ℝ)^(s*s))^(prs m).card := by
  calc pr (fun x : Ed n → Bool => HasCompleteMinor (toG x) K)
      ≤ pr (fun x => ∃ f ∈ (Finset.univ : Finset (Fin n → Option (Fin m))), Ev s f x) :=
        pr_mono (fun x hx => by
          obtain ⟨f, hf⟩ := minor_to_Ev x hK hx; exact ⟨f, Finset.mem_univ _, hf⟩)
    _ ≤ ∑ f : Fin n → Option (Fin m), pr (Ev s f) := pr_exists_le _ _
    _ ≤ ∑ _f : Fin n → Option (Fin m), (1 - (1/2:ℝ)^(s*s))^(prs m).card :=
        Finset.sum_le_sum (fun f _ => pr_Ev s f)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_option,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; rw [Fintype.card_fin]

lemma expected_upper (n K : ℕ) :
    expected n ≤ K + n * pr (fun x : Ed n → Bool => HasCompleteMinor (toG x) K) := by
  classical
  rw [expected_eq]
  have hN := (cardB_pos : (0:ℝ) < Fintype.card (Ed n → Bool))
  rw [div_le_iff₀ hN]
  have hpt : ∀ x : Ed n → Bool, (hadwiger (toG x) : ℝ) ≤
      K + n * (if HasCompleteMinor (toG x) K then 1 else 0) := by
    intro x
    split_ifs with h
    · have h1 : (hadwiger (toG x):ℝ) ≤ n := by exact_mod_cast hadwiger_le (toG x)
      have : (0:ℝ) ≤ K := by positivity
      linarith
    · have : hadwiger (toG x) < K := by
        by_contra hc; exact h (minor_of_le_hadwiger (not_lt.mp hc))
      have : (hadwiger (toG x):ℝ) ≤ K := by exact_mod_cast this.le
      linarith
  calc _ ≤ ∑ x : Ed n → Bool, ((K:ℝ) + n * (if HasCompleteMinor (toG x) K then 1 else 0)) :=
        Finset.sum_le_sum (fun x _ => hpt x)
    _ = K * Fintype.card (Ed n → Bool) + n * (pr (fun x : Ed n → Bool =>
          HasCompleteMinor (toG x) K) * Fintype.card (Ed n → Bool)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_ind]
        simp [Finset.card_univ, mul_comm]
    _ = _ := by ring

end X300W1

namespace X300W1
open OMA.S_mo_378950

def ed {n : ℕ} (u v : Fin n) (h : u ≠ v) : Ed n :=
  if h' : u < v then ⟨(u, v), h'⟩ else ⟨(v, u), lt_of_le_of_ne (not_lt.mp h') h.symm⟩

lemma adj_ed {n : ℕ} (x : Ed n → Bool) (u v : Fin n) (h : u ≠ v) :
    (toG x).Adj u v ↔ x (ed u v h) = true := by
  unfold ed; split_ifs with h'
  · exact adj_lt x h'
  · rw [SimpleGraph.adj_comm]; exact adj_lt x _

lemma ed_val {n : ℕ} (u v : Fin n) (h : u ≠ v) :
    ((ed u v h).1.1 = u ∧ (ed u v h).1.2 = v) ∨ ((ed u v h).1.1 = v ∧ (ed u v h).1.2 = u) := by
  unfold ed; split_ifs <;> simp

lemma ed_eq {n : ℕ} {a b c d : Fin n} (h1 : a ≠ b) (h2 : c ≠ d) (he : ed a b h1 = ed c d h2) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have e1 := ed_val a b h1
  have e2 := ed_val c d h2
  rw [he] at e1
  rcases e1 with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases e2 with ⟨r, s⟩ | ⟨r, s⟩
  · left; exact ⟨p.symm.trans r, q.symm.trans s⟩
  · right; exact ⟨p.symm.trans r, q.symm.trans s⟩
  · right; exact ⟨q.symm.trans s, p.symm.trans r⟩
  · left; exact ⟨q.symm.trans s, p.symm.trans r⟩

def Conn2 {n : ℕ} (B : Finset (Fin n)) (x : Ed n → Bool) : Prop :=
  ∀ u ∈ B, ∀ v ∈ B, u < v → (toG x).Adj u v ∨ ∃ w ∈ B, (toG x).Adj u w ∧ (toG x).Adj w v

lemma conn_of_Conn2 {n : ℕ} (B : Finset (Fin n)) (x : Ed n → Bool) (hB : B.Nonempty)
    (h : Conn2 B x) : ((toG x).induce (B : Set (Fin n))).Connected := by
  have hreach : ∀ u v : (B : Set (Fin n)), u.1 < v.1 →
      ((toG x).induce (B : Set (Fin n))).Reachable u v := by
    intro u v huv
    rcases h u.1 u.2 v.1 v.2 huv with ha | ⟨w, hw, h1, h2⟩
    · exact SimpleGraph.Adj.reachable (by simpa using ha)
    · exact (SimpleGraph.Adj.reachable (u := u) (v := ⟨w, hw⟩) (by simpa using h1)).trans
        (SimpleGraph.Adj.reachable (by simpa using h2))
  obtain ⟨b, hb⟩ := hB
  haveI : Nonempty (B : Set (Fin n)) := ⟨⟨b, hb⟩⟩
  refine SimpleGraph.Connected.mk ?_
  intro u v
  rcases lt_trichotomy u.1 v.1 with h' | h' | h'
  · exact hreach u v h'
  · rw [Subtype.ext h']
  · exact (hreach v u h').symm

lemma pr_badUV {n : ℕ} (B : Finset (Fin n)) (u v : Fin n) (huv : u ≠ v) :
    pr (fun x : Ed n → Bool => ¬ (toG x).Adj u v ∧
      ∀ w ∈ (B.erase u).erase v, ¬ ((toG x).Adj u w ∧ (toG x).Adj w v)) =
      1/2 * (3/4:ℝ)^((B.erase u).erase v).card := by
  classical
  set W := (B.erase u).erase v with hWdef
  have hW : ∀ w ∈ W, u ≠ w ∧ w ≠ v := by
    intro w hw
    simp only [hWdef, Finset.mem_erase] at hw
    exact ⟨fun h => hw.2.1 h.symm, hw.1⟩
  let D : Fin n → Finset (Ed n) := fun w =>
    if h : u ≠ w ∧ w ≠ v then {ed u w h.1, ed w v h.2} else ∅
  have step1 : pr (fun x : Ed n → Bool => ∀ w ∈ W, ¬ ((toG x).Adj u w ∧ (toG x).Adj w v)) =
      (3/4:ℝ)^W.card := by
    rw [pr_forall_finset W D]
    · rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro w hw
      obtain ⟨h1, h2⟩ := hW w hw
      rw [← pr_not_both (ed u w h1) (ed w v h2) ?_]
      · exact pr_congr (fun x => by rw [adj_ed x u w h1, adj_ed x w v h2])
      · intro he
        rcases ed_eq h1 h2 he with ⟨a, _⟩ | ⟨a, _⟩
        · exact h1 a
        · exact huv a
    · intro w hw w' hw' hww
      obtain ⟨h1, h2⟩ := hW w hw
      obtain ⟨h1', h2'⟩ := hW w' hw'
      simp only [D, dif_pos (And.intro h1 h2), dif_pos (And.intro h1' h2')]
      rw [Finset.disjoint_left]
      intro e he he'
      simp only [Finset.mem_insert, Finset.mem_singleton] at he he'
      rcases he with rfl | rfl <;> rcases he' with he' | he' <;>
        rcases ed_eq _ _ he' with ⟨a, b⟩ | ⟨a, b⟩ <;> subst_vars <;> simp_all
    · intro w hw x y hxy hx
      obtain ⟨h1, h2⟩ := hW w hw
      have m1 : ed u w h1 ∈ D w := by simp [D, h1, h2]
      have m2 : ed w v h2 ∈ D w := by simp [D, h1, h2]
      rw [adj_ed y u w h1, adj_ed y w v h2, ← hxy _ m1, ← hxy _ m2]
      rwa [adj_ed x u w h1, adj_ed x w v h2] at hx
  rw [pr_and {ed u v huv} (fun x => ¬ (toG x).Adj u v)
    (fun x => ∀ w ∈ W, ¬ ((toG x).Adj u w ∧ (toG x).Adj w v))]
  · rw [step1]; congr 1
    rw [← pr_coord_eq (ed u v huv)]
    exact pr_congr (fun x => by rw [adj_ed x u v huv]; simp)
  · intro x y hxy hx
    rw [adj_ed _ _ _ huv] at hx ⊢
    rwa [← hxy _ (Finset.mem_singleton_self _)]
  · intro x y hxy hx w hw
    have := hx w hw
    obtain ⟨h1, h2⟩ := hW w hw
    rw [adj_ed x u w h1, adj_ed x w v h2] at this
    rw [adj_ed y u w h1, adj_ed y w v h2, ← hxy (ed u w h1) ?_, ← hxy (ed w v h2) ?_]
    · exact this
    · rw [Finset.mem_singleton]; intro he
      rcases ed_eq h2 huv he with ⟨a, b⟩ | ⟨a, b⟩
      · exact h1 a.symm
      · exact huv b.symm
    · rw [Finset.mem_singleton]; intro he
      rcases ed_eq h1 huv he with ⟨a, b⟩ | ⟨a, b⟩
      · exact h2 b
      · exact huv a

lemma pr_not_Conn2 {n t : ℕ} (B : Finset (Fin n)) (hB : B.card = t) :
    pr (fun x => ¬ Conn2 B x) ≤ t * t * (3/4:ℝ)^(t-2) := by
  classical
  calc pr (fun x => ¬ Conn2 B x) ≤ pr (fun x => ∃ p ∈ (B ×ˢ B).filter (fun p => p.1 < p.2),
        (¬ (toG x).Adj p.1 p.2 ∧ ∀ w ∈ (B.erase p.1).erase p.2,
          ¬ ((toG x).Adj p.1 w ∧ (toG x).Adj w p.2))) := by
        apply pr_mono; intro x hx
        unfold Conn2 at hx; push_neg at hx
        obtain ⟨u, hu, v, hv, huv, h1, h2⟩ := hx
        refine ⟨(u, v), by simp [hu, hv, huv], h1, fun w hw hw' => ?_⟩
        simp only [Finset.mem_erase] at hw
        exact h2 w hw.2.2 hw'.1 hw'.2
    _ ≤ ∑ p ∈ (B ×ˢ B).filter (fun p => p.1 < p.2), pr (fun x : Ed n → Bool =>
          ¬ (toG x).Adj p.1 p.2 ∧ ∀ w ∈ (B.erase p.1).erase p.2,
            ¬ ((toG x).Adj p.1 w ∧ (toG x).Adj w p.2)) := pr_exists_le _ _
    _ ≤ ∑ p ∈ (B ×ˢ B).filter (fun p => p.1 < p.2), (3/4:ℝ)^(t-2) := by
        apply Finset.sum_le_sum; intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        rw [pr_badUV B p.1 p.2 (ne_of_lt hp.2)]
        have hc : t - 2 ≤ ((B.erase p.1).erase p.2).card := by
          have hm : p.2 ∈ B.erase p.1 := Finset.mem_erase.2 ⟨ne_of_gt hp.2, hp.1.2⟩
          rw [Finset.card_erase_of_mem hm, Finset.card_erase_of_mem hp.1.1, hB]; omega
        have h0 : (0:ℝ) ≤ (3/4:ℝ)^((B.erase p.1).erase p.2).card := by positivity
        calc 1/2 * (3/4:ℝ)^((B.erase p.1).erase p.2).card
            ≤ (3/4:ℝ)^((B.erase p.1).erase p.2).card := by linarith
          _ ≤ (3/4:ℝ)^(t-2) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
    _ ≤ t * t * (3/4:ℝ)^(t-2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : ((B ×ˢ B).filter (fun p => p.1 < p.2)).card ≤ t * t :=
          (Finset.card_filter_le _ _).trans (by rw [Finset.card_product, hB])
        exact_mod_cast this

def bag {n : ℕ} (t i : ℕ) : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => v.val / t = i)

lemma bag_card {n t i : ℕ} (ht : 0 < t) (hi : (i+1)*t ≤ n) : (bag (n := n) t i).card = t := by
  rw [← Finset.card_map Fin.valEmbedding]
  have : (bag (n := n) t i).map Fin.valEmbedding = Finset.Ico (i*t) (i*t+t) := by
    ext a
    simp only [bag, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have h := Nat.div_add_mod v.val t
      have h2 := Nat.mod_lt v.val ht
      rw [hv, mul_comm t i] at h
      generalize i * t = c at *
      constructor <;> omega
    · rintro ⟨h1, h2⟩
      refine ⟨⟨a, by nlinarith⟩, ?_, rfl⟩
      exact Nat.div_eq_of_lt_le (by linarith) (by nlinarith)
  rw [this]; simp

lemma bag_disj {n t i j : ℕ} (h : i ≠ j) : Disjoint (bag (n := n) t i) (bag t j) := by
  rw [Finset.disjoint_left]; intro v h1 h2
  simp only [bag, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact h (h1 ▸ h2)

noncomputable def ind (P : Prop) : ℝ := by classical exact if P then 1 else 0

lemma ind_pos {P : Prop} (h : P) : ind P = 1 := by unfold ind; simp [h]
lemma ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := by unfold ind; simp [h]

lemma card_filter_ind {ι : Type*} (s : Finset ι) (Q : ι → Prop) {_ : DecidablePred Q} :
    ((s.filter Q).card : ℝ) = ∑ i ∈ s, ind (Q i) := by
  rw [Finset.card_filter]; push_cast
  apply Finset.sum_congr rfl; intro i _
  by_cases h : Q i
  · rw [ind_pos h]; simp [h]
  · rw [ind_neg h]; simp [h]

lemma sum_ind' {α : Type*} [Fintype α] [DecidableEq α] (P : (α → Bool) → Prop) :
    ∑ x : α → Bool, ind (P x) = pr P * Fintype.card (α → Bool) := by
  classical
  rw [← sum_ind P]
  apply Finset.sum_congr rfl; intro x _
  by_cases h : P x
  · rw [ind_pos h]; simp [h]
  · rw [ind_neg h]; simp [h]

lemma pointwise_lower {n t k : ℕ} (ht : 0 < t) (hkt : k * t ≤ n) (x : Ed n → Bool) :
    (k:ℝ) ≤ hadwiger (toG x) +
      ∑ i : Fin k, ind (¬ Conn2 (bag (n := n) t i.val) x) +
      ∑ p ∈ prs k, ind (¬ ∃ e ∈ DS (bag (n := n) t p.1.val) (bag t p.2.val), x e = true) := by
  classical
  set bad1 := Finset.univ.filter (fun i : Fin k => ¬ Conn2 (bag (n := n) t i.val) x) with hb1
  set bad2 := (prs k).filter (fun p =>
    ¬ ∃ e ∈ DS (bag (n := n) t p.1.val) (bag t p.2.val), x e = true) with hb2
  set good := Finset.univ \ (bad1 ∪ bad2.image Prod.fst) with hgd
  have hcard : k ≤ good.card + bad1.card + bad2.card := by
    have h1 : k ≤ good.card + (bad1 ∪ bad2.image Prod.fst).card := by
      calc k = (Finset.univ : Finset (Fin k)).card := by simp
        _ ≤ _ := Finset.card_le_card_sdiff_add_card
    have h2 := Finset.card_union_le bad1 (bad2.image Prod.fst)
    have h3 := Finset.card_image_le (s := bad2) (f := Prod.fst)
    omega
  have hbag : ∀ i : Fin k, (bag (n := n) t i.val).card = t := fun i =>
    bag_card ht ((Nat.mul_le_mul_right t (Nat.succ_le_of_lt i.2)).trans hkt)
  have hgood : ∀ i ∈ good, Conn2 (bag (n := n) t i.val) x ∧ ∀ j : Fin k, i < j →
      ∃ e ∈ DS (bag (n := n) t i.val) (bag t j.val), x e = true := by
    intro i hi
    simp only [hgd, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or,
      Finset.mem_image] at hi
    obtain ⟨h1, h2⟩ := hi
    refine ⟨by simpa [hb1] using h1, fun j hij => ?_⟩
    by_contra hne
    exact h2 ⟨(i, j), by simp only [hb2, Finset.mem_filter, prs, Finset.mem_univ, true_and]; exact ⟨hij, hne⟩, rfl⟩
  have hminor : HasCompleteMinor (toG x) good.card := by
    let g := good.orderEmbOfFin rfl
    have hg : ∀ j, g j ∈ good := fun j => good.orderEmbOfFin_mem rfl j
    refine ⟨fun j => bag t (g j).val, fun j => ?_, fun j j' hjj => ⟨?_, ?_⟩⟩
    · apply conn_of_Conn2 _ x _ (hgood _ (hg j)).1
      rw [← Finset.card_pos, hbag]; exact ht
    · apply bag_disj
      intro h; exact hjj (g.injective (Fin.ext h))
    · have hne : g j ≠ g j' := fun h => hjj (g.injective h)
      rcases lt_or_gt_of_ne hne with h | h
      · exact (adj_DS x _ _).2 ((hgood _ (hg j)).2 _ h)
      · obtain ⟨u, hu, v, hv, huv⟩ := (adj_DS x _ _).2 ((hgood _ (hg j')).2 _ h)
        exact ⟨v, hv, u, hu, huv.symm⟩
  have hh := le_hadwiger hminor
  have c1 : (bad1.card:ℝ) = ∑ i : Fin k, ind (¬ Conn2 (bag (n := n) t i.val) x) :=
    card_filter_ind _ _
  have c2 : (bad2.card:ℝ) = ∑ p ∈ prs k, ind (¬ ∃ e ∈ DS (bag (n := n) t p.1.val) (bag t p.2.val),
      x e = true) := card_filter_ind _ _
  rw [← c1, ← c2]
  have : (k:ℝ) ≤ good.card + bad1.card + bad2.card := by exact_mod_cast hcard
  have hh' : (good.card:ℝ) ≤ hadwiger (toG x) := by exact_mod_cast hh
  linarith

lemma expected_lower {n t k : ℕ} (ht : 0 < t) (hkt : k * t ≤ n) :
    (k:ℝ) - k * (t * t * (3/4:ℝ)^(t-2)) - k * k * (1/2:ℝ)^(t*t) ≤ expected n := by
  classical
  rw [expected_eq, le_div_iff₀ cardB_pos]
  set N := (Fintype.card (Ed n → Bool) : ℝ) with hN
  have hN0 : 0 < N := cardB_pos
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset (Ed n → Bool))) =>
    pointwise_lower ht hkt x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := prs k)] at hsum
  have e1 : ∀ i : Fin k, ∑ x : Ed n → Bool, ind (¬ Conn2 (bag (n := n) t i.val) x)
      = pr (fun x => ¬ Conn2 (bag (n := n) t i.val) x) * N := fun i => sum_ind' _
  have e2 : ∀ p ∈ prs k, ∑ x : Ed n → Bool, ind (¬ ∃ e ∈ DS (bag (n := n) t p.1.val) (bag t p.2.val),
      x e = true) = pr (fun x : Ed n → Bool =>
        ¬ ∃ e ∈ DS (bag (n := n) t p.1.val) (bag t p.2.val), x e = true) * N :=
    fun p _ => sum_ind' _
  rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_congr rfl e2, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  have hbag : ∀ i : Fin k, (bag (n := n) t i.val).card = t := fun i =>
    bag_card ht ((Nat.mul_le_mul_right t (Nat.succ_le_of_lt i.2)).trans hkt)
  have b1 : ∑ i : Fin k, pr (fun x => ¬ Conn2 (bag (n := n) t i.val) x) ≤
      k * (t * t * (3/4:ℝ)^(t-2)) := by
    calc _ ≤ ∑ _i : Fin k, (t * t * (3/4:ℝ)^(t-2)) :=
          Finset.sum_le_sum (fun i _ => pr_not_Conn2 _ (hbag i))
      _ = _ := by simp
  have b2 : ∑ p ∈ prs k, pr (fun x : Ed n → Bool =>
        ¬ ∃ e ∈ DS (bag (n := n) t p.1.val) (bag t p.2.val), x e = true) ≤
      k * k * (1/2:ℝ)^(t*t) := by
    calc _ ≤ ∑ _p ∈ prs k, (1/2:ℝ)^(t*t) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp' : p.1 ≠ p.2 := by
            simp only [prs, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact ne_of_lt hp
          have hv : p.1.val ≠ p.2.val := fun h => hp' (Fin.ext h)
          have hc := card_DS_ge (bag (n := n) t p.1.val) (bag t p.2.val) (bag_disj hv)
          rw [hbag, hbag] at hc
          calc _ = (1/2:ℝ)^(DS (bag (n := n) t p.1.val) (bag t p.2.val)).card := by
                rw [← pr_all_false]; exact pr_congr (fun x => by simp)
            _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
      _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (prs k).card ≤ k * k := (Finset.card_filter_le _ _).trans (by simp)
          exact_mod_cast this
  have hS1 := mul_le_mul_of_nonneg_right b1 hN0.le
  have hS2 := mul_le_mul_of_nonneg_right b2 hN0.le
  rw [Finset.sum_mul] at hS1 hS2
  nlinarith

end X300W1

namespace X300W1
open OMA.S_mo_378950 Filter Topology

noncomputable def rr (n : ℕ) : ℝ := Real.sqrt (Real.logb 2 n)
noncomputable def gg (n : ℕ) : ℝ := (n:ℝ) / Real.sqrt (Real.logb 2 n)

lemma rr_tendsto : Tendsto rr atTop atTop := by
  have h : Tendsto (fun n : ℕ => Real.logb 2 (n:ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  rw [tendsto_atTop]
  intro R
  filter_upwards [h.eventually (eventually_ge_atTop (R^2))] with n hn
  calc R ≤ |R| := le_abs_self R
    _ = Real.sqrt (R^2) := (Real.sqrt_sq_eq_abs R).symm
    _ ≤ rr n := Real.sqrt_le_sqrt hn

lemma logb_le_two_mul (x : ℝ) (hx : 0 < x) : Real.logb 2 x ≤ 2 * x := by
  rw [← Real.log_div_log]
  have h2 := Real.log_two_gt_d9
  have h1 := Real.log_le_sub_one_of_pos hx
  rw [div_le_iff₀ (by linarith)]
  by_cases hl : Real.log x ≤ 0
  · nlinarith
  · nlinarith

lemma gg_ge (n : ℕ) (hn : 2 ≤ n) : Real.sqrt (n:ℝ) / 2 ≤ gg n := by
  have hx : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 < Real.logb 2 (n:ℝ) := Real.logb_pos (by norm_num) (by linarith)
  have hr : 0 < Real.sqrt (Real.logb 2 (n:ℝ)) := Real.sqrt_pos.2 hL
  have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by linarith)
  have hss : Real.sqrt (n:ℝ) * Real.sqrt (n:ℝ) = n := Real.mul_self_sqrt (by linarith)
  have hle : Real.sqrt (Real.logb 2 (n:ℝ)) ≤ 2 * Real.sqrt (n:ℝ) := by
    calc Real.sqrt (Real.logb 2 (n:ℝ)) ≤ Real.sqrt (4 * n) :=
          Real.sqrt_le_sqrt (by linarith [logb_le_two_mul (n:ℝ) (by linarith)])
      _ = 2 * Real.sqrt (n:ℝ) := by
          rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2^2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  unfold gg
  rw [div_le_div_iff₀ (by norm_num) hr]
  nlinarith

lemma gg_tendsto : Tendsto gg atTop atTop := by
  rw [tendsto_atTop]
  intro G
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ⌈4 * G^2⌉₊] with n hn hG
  refine le_trans ?_ (gg_ge n hn)
  have : 4 * G^2 ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hG)
  have h2 : |2 * G| ≤ Real.sqrt (n:ℝ) := by
    rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; nlinarith
  have := le_abs_self (2 * G)
  linarith

lemma rpow_half_sq (x θ : ℝ) (hx : 0 ≤ x) : (x ^ (θ/2)) ^ 2 = x ^ θ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

lemma half_pow_ge (x L : ℝ) (k : ℕ) (b : ℝ) (hx : 0 < x) (hL : L = Real.logb 2 x)
    (hk : (k:ℝ) ≤ b * L) : x ^ (-b) ≤ (1/2:ℝ)^k := by
  have e1 : (1/2:ℝ)^k = (2:ℝ) ^ (-(k:ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]; simp [one_div, inv_pow]
  have e2 : x ^ (-b) = (2:ℝ) ^ (-(b * L)) := by
    rw [show -(b * L) = L * (-b) by ring, Real.rpow_mul (by norm_num), hL,
      Real.rpow_logb (by norm_num) (by norm_num) hx]
  rw [e1, e2]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

lemma half_pow_le (x L : ℝ) (k : ℕ) (b : ℝ) (hx : 0 < x) (hL : L = Real.logb 2 x)
    (hk : b * L ≤ (k:ℝ)) : (1/2:ℝ)^k ≤ x ^ (-b) := by
  have e1 : (1/2:ℝ)^k = (2:ℝ) ^ (-(k:ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]; simp [one_div, inv_pow]
  have e2 : x ^ (-b) = (2:ℝ) ^ (-(b * L)) := by
    rw [show -(b * L) = L * (-b) by ring, Real.rpow_mul (by norm_num), hL,
      Real.rpow_logb (by norm_num) (by norm_num) hx]
  rw [e1, e2]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

set_option maxHeartbeats 1000000 in
lemma upper_core (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, expected n ≤ (1+ε) * gg n + 2 := by
  set a : ℝ := 1 + ε/2 with ha
  set β : ℝ := 1/a with hβ
  have ha1 : 1 < a := by linarith
  have hβ0 : 0 < β := by positivity
  have haβ : a * β = 1 := by rw [hβ]; field_simp
  have hβ1 : β < 1 := by nlinarith
  set θ : ℝ := 1 - β^2 with hθ
  have hθ0 : 0 < θ := by nlinarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := ε * Real.sqrt (Real.log 2) / 10 with hc
  have hc0 : 0 < c := by positivity
  have hc2 : c^2 = ε^2 * Real.log 2 / 100 := by
    rw [hc, div_pow, mul_pow, Real.sq_sqrt hl2.le]; norm_num
  have hlog : ∀ᶠ n : ℕ in atTop, Real.log n ≤ c * (n:ℝ)^(θ/2) := by
    have h := (isLittleO_log_rpow_atTop (half_pos hθ0)).bound hc0
    have h2 := tendsto_natCast_atTop_atTop.eventually (h.and (eventually_ge_atTop (1:ℝ)))
    filter_upwards [h2] with n ⟨hn, hn1⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn1),
      abs_of_nonneg (by positivity)] at hn
    exact hn
  have hg : ∀ᶠ n : ℕ in atTop, 8/ε ≤ gg n := gg_tendsto.eventually (eventually_ge_atTop _)
  filter_upwards [hlog, hg, eventually_ge_atTop 3] with n hlogn hgn hn3
  have hx3 : (3:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn3
  have hL0 : 0 < Real.logb 2 (n:ℝ) := Real.logb_pos (by norm_num) (by linarith)
  have hL1 : 1 ≤ Real.logb 2 (n:ℝ) := by
    rw [← Real.log_div_log, le_div_iff₀ hl2, one_mul]
    exact Real.log_le_log (by norm_num) (by linarith)
  have hr0 : 0 < Real.sqrt (Real.logb 2 (n:ℝ)) := Real.sqrt_pos.2 hL0
  have hr1 : 1 ≤ Real.sqrt (Real.logb 2 (n:ℝ)) := by
    rw [Real.le_sqrt (by norm_num) hL0.le]; simpa using hL1
  have hrr : Real.sqrt (Real.logb 2 (n:ℝ)) * Real.sqrt (Real.logb 2 (n:ℝ)) = Real.logb 2 (n:ℝ) :=
    Real.mul_self_sqrt hL0.le
  have hgdef : gg n = (n:ℝ) / Real.sqrt (Real.logb 2 (n:ℝ)) := rfl
  rw [hgdef] at hgn ⊢
  generalize hLd : Real.logb 2 (n:ℝ) = L at *
  generalize hrd : Real.sqrt L = r at *
  have hxpos : (0:ℝ) < n := by linarith
  generalize hgd : (n:ℝ) / r = g at *
  have hg0 : 0 < g := by rw [← hgd]; positivity
  have hgr : g * r = n := by rw [← hgd]; field_simp
  have hgx : g ≤ n := by rw [← hgd, div_le_iff₀ hr0]; nlinarith
  set K := ⌈(1+ε) * g⌉₊ with hKd
  set s := ⌊β * r⌋₊ with hsd
  set m := ⌊ε/2 * g⌋₊ with hmd
  have hKr : (1+ε)*g ≤ K := Nat.le_ceil _
  have hKr' : (K:ℝ) < (1+ε)*g + 1 := Nat.ceil_lt_add_one (by positivity)
  have hs0 : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have hsr : (s:ℝ) ≤ β * r := Nat.floor_le (by positivity)
  have hsr' : β * r < s + 1 := Nat.lt_floor_add_one _
  have hmr : (m:ℝ) ≤ ε/2 * g := Nat.floor_le (by positivity)
  have hmr' : ε/2 * g < m + 1 := Nat.lt_floor_add_one _
  have hK : m * (s+1) + n ≤ K * (s+1) := by
    have : (m:ℝ) * (s+1) + n ≤ K * (s+1) := by
      have h1 : a * g ≤ (K:ℝ) - m := by rw [ha]; linarith
      have h2 : (n:ℝ) ≤ a * g * (s+1) := by
        have : (n:ℝ) = a * g * (β * r) := by
          calc (n:ℝ) = (a * β) * (g * r) := by rw [haβ, hgr, one_mul]
            _ = a * g * (β * r) := by ring
        rw [this]; apply mul_le_mul_of_nonneg_left hsr'.le (by positivity)
      nlinarith
    exact_mod_cast this
  have hE := expected_upper n K
  have hP := pr_minor_le n m s K hK
  have hg8 : 4 ≤ ε/2 * g := by
    have := hgn; rw [div_le_iff₀ hε] at this; linarith
  have hm1 : ε/4 * g ≤ m - 1 := by linarith
  have hPc : ((prs m).card : ℝ) * 2 + m = m * m := by exact_mod_cast card_prs m
  have hPlow : (ε/4*g)^2 / 2 ≤ ((prs m).card : ℝ) := by
    have h0 : 0 ≤ ε/4*g := by positivity
    nlinarith
  set q := (1/2:ℝ)^(s*s) with hqd
  have hq : (n:ℝ) ^ (-β^2) ≤ q := by
    apply half_pow_ge (n:ℝ) L (s*s) (β^2) hxpos hLd.symm
    have : (s:ℝ)*s ≤ (β * r) * (β * r) := mul_le_mul hsr hsr hs0 (by positivity)
    have hrL : r * r = L := hrr
    push_cast
    nlinarith
  have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hq0 : 0 ≤ q := by positivity
  have hlx : 0 < Real.log n := Real.log_pos (by linarith)
  have hlog1 : Real.log (m+1) ≤ 2 * Real.log n := by
    have : (m:ℝ) + 1 ≤ (n:ℝ)^2 := by nlinarith
    calc Real.log (m+1) ≤ Real.log ((n:ℝ)^2) := Real.log_le_log (by positivity) this
      _ = 2 * Real.log n := by rw [Real.log_pow]; norm_num
  -- key exponent inequality
  have hLlog : L = Real.log n / Real.log 2 := by rw [← hLd, Real.log_div_log]
  set y := (n:ℝ)^θ with hyd
  have hy0 : 0 < y := by positivity
  have hsq : (Real.log n)^2 ≤ c^2 * y := by
    have h1 : 0 ≤ Real.log n := hlx.le
    calc (Real.log n)^2 ≤ (c * (n:ℝ)^(θ/2))^2 := pow_le_pow_left₀ h1 hlogn 2
      _ = c^2 * y := by rw [mul_pow, rpow_half_sq _ _ hxpos.le]
  have hxy : (n:ℝ)^2 * (n:ℝ)^(-β^2) = n * y := by
    rw [hyd, hθ, sub_eq_add_neg, Real.rpow_add hxpos, Real.rpow_one]; ring
  have hg2 : g^2 = (n:ℝ)^2 / L := by
    rw [← hgr, mul_pow, ← hrr]
    field_simp
  have key : 3 * n * Real.log n ≤ ((prs m).card : ℝ) * q := by
    have h1 : (ε/4*g)^2/2 * (n:ℝ)^(-β^2) ≤ ((prs m).card : ℝ) * q :=
      mul_le_mul hPlow hq (by positivity) (by positivity)
    have h2 : (ε/4*g)^2/2 * (n:ℝ)^(-β^2) = ε^2/32 * Real.log 2 * (n * y) / Real.log n := by
      rw [mul_pow, hg2, hLlog, ← hxy]; field_simp; ring
    rw [h2] at h1
    refine le_trans ?_ h1
    rw [le_div_iff₀ hlx]
    have : 3 * (n:ℝ) * (Real.log n)^2 ≤ 3 * n * (c^2 * y) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    rw [hc2] at this
    have hP0 : 0 ≤ ε^2 * Real.log 2 * (n*y) := by positivity
    linarith
  -- n * pr ≤ 1
  have hnpr : (n:ℝ) * (((m:ℝ)+1)^n * (1 - q)^(prs m).card) ≤ 1 := by
    have e1 : (1 - q)^(prs m).card ≤ Real.exp (-(((prs m).card:ℝ) * q)) := by
      calc (1 - q)^(prs m).card ≤ (Real.exp (-q))^(prs m).card :=
            pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg q) _
        _ = Real.exp (-(((prs m).card:ℝ) * q)) := by
            rw [← Real.exp_nat_mul]; ring_nf
    have e2 : ((m:ℝ)+1)^n = Real.exp (n * Real.log (m+1)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    have e3 : (n:ℝ) = Real.exp (Real.log n) := (Real.exp_log hxpos).symm
    calc (n:ℝ) * (((m:ℝ)+1)^n * (1 - q)^(prs m).card)
        ≤ (n:ℝ) * (((m:ℝ)+1)^n * Real.exp (-(((prs m).card:ℝ) * q))) := by
          apply mul_le_mul_of_nonneg_left _ hxpos.le
          exact mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = Real.exp (Real.log n + n * Real.log (m+1) - ((prs m).card:ℝ) * q) := by
          rw [e2, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hxpos]; ring
      _ ≤ Real.exp 0 := by
          apply Real.exp_le_exp.2
          have h1 : 1 * Real.log n ≤ n * Real.log n :=
            mul_le_mul_of_nonneg_right (by linarith) hlx.le
          have h2 : (n:ℝ) * Real.log (m+1) ≤ n * (2 * Real.log n) :=
            mul_le_mul_of_nonneg_left hlog1 hxpos.le
          linarith
      _ = 1 := Real.exp_zero
  have hpr0 : 0 ≤ pr (fun x : Ed n → Bool => HasCompleteMinor (toG x) K) := pr_nonneg _
  have : (n:ℝ) * pr (fun x : Ed n → Bool => HasCompleteMinor (toG x) K) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hP hxpos.le) hnpr
  linarith

end X300W1

namespace X300W1
open OMA.S_mo_378950 Filter Topology

set_option maxHeartbeats 1000000 in
lemma lower_core (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, (1-ε) * gg n - 1 ≤ expected n := by
  set α : ℝ := 1 + ε/4 with hα
  set δ : ℝ := ε/8 with hδ
  have hδ0 : 0 < δ := by positivity
  have hα1 : 1 < α := by linarith
  have hT : ∀ᶠ t : ℕ in atTop, (t:ℝ)*t*(3/4:ℝ)^(t-2) ≤ δ := by
    have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := 3/4)
      (by rw [abs_of_pos (by norm_num)]; norm_num)
    have h2 := h.eventually (ge_mem_nhds (show (0:ℝ) < δ * (9/16) by positivity))
    filter_upwards [h2, eventually_ge_atTop 2] with t ht ht2
    have e : (3/4:ℝ)^(t-2) = (3/4)^t * (16/9) := by
      have : (3/4:ℝ)^t = (3/4)^(t-2) * (3/4)^2 := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    rw [e]
    have : (t:ℝ)^2 * (3/4:ℝ)^t ≤ δ * (9/16) := ht
    nlinarith
  obtain ⟨T, hT⟩ := eventually_atTop.1 hT
  have hr := rr_tendsto.eventually (eventually_ge_atTop (max (T:ℝ) (1/δ)))
  have hpow := ((tendsto_rpow_neg_atTop (show 0 < α^2 - 1 by nlinarith)).comp
    tendsto_natCast_atTop_atTop).eventually (ge_mem_nhds hδ0)
  filter_upwards [hr, hpow, eventually_ge_atTop 3] with n hrn hpn hn3
  simp only [Function.comp] at hpn
  have hx3 : (3:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn3
  have hxpos : (0:ℝ) < n := by linarith
  have hL0 : 0 < Real.logb 2 (n:ℝ) := Real.logb_pos (by norm_num) (by linarith)
  have hrr : rr n * rr n = Real.logb 2 (n:ℝ) := Real.mul_self_sqrt hL0.le
  have hr0 : 0 < rr n := Real.sqrt_pos.2 hL0
  have hgdef : gg n = (n:ℝ) / rr n := rfl
  rw [hgdef]
  generalize hLd : Real.logb 2 (n:ℝ) = L at *
  generalize hrd : rr n = r at *
  have hrT : (T:ℝ) ≤ r := le_trans (le_max_left _ _) hrn
  have hrδ : 1/δ ≤ r := le_trans (le_max_right _ _) hrn
  set t := ⌈α * r⌉₊ with htd
  have hat : α * r ≤ t := Nat.le_ceil _
  have hat' : (t:ℝ) < α * r + 1 := Nat.ceil_lt_add_one (by positivity)
  have ht0 : 0 < t := Nat.ceil_pos.2 (by positivity)
  set k := n / t with hkd
  have hkt : k * t ≤ n := Nat.div_mul_le_self n t
  have hE := expected_lower ht0 hkt
  have htT : T ≤ t := by
    have : (T:ℝ) ≤ t := by nlinarith
    exact_mod_cast this
  have hA := hT t htT
  have hkx : (k:ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n t
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hB : (k:ℝ) * (1/2:ℝ)^(t*t) ≤ δ := by
    have h2 : (1/2:ℝ)^(t*t) ≤ (n:ℝ) ^ (-α^2) := by
      apply half_pow_le (n:ℝ) L (t*t) (α^2) hxpos hLd.symm
      have : (α * r) * (α * r) ≤ (t:ℝ) * t := mul_le_mul hat hat (by positivity) (by positivity)
      push_cast
      nlinarith
    have h3 : (k:ℝ) * (n:ℝ) ^ (-α^2) ≤ (n:ℝ) ^ (-(α^2 - 1)) := by
      have : (n:ℝ) ^ (-(α^2 - 1)) = n * (n:ℝ) ^ (-α^2) := by
        rw [show -(α^2 - 1) = 1 + (-α^2) by ring, Real.rpow_add hxpos, Real.rpow_one]
      rw [this]
      exact mul_le_mul_of_nonneg_right hkx (by positivity)
    calc (k:ℝ) * (1/2:ℝ)^(t*t) ≤ k * (n:ℝ) ^ (-α^2) := mul_le_mul_of_nonneg_left h2 hk0
      _ ≤ _ := h3
      _ ≤ δ := hpn
  have hEk : (k:ℝ) * (1 - 2*δ) ≤ expected n := by
    have h1 : (k:ℝ) * (t*t*(3/4:ℝ)^(t-2)) ≤ k * δ := mul_le_mul_of_nonneg_left hA hk0
    have h2 : (k:ℝ) * k * (1/2:ℝ)^(t*t) ≤ k * δ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hB hk0
    linarith
  have hkl : (n:ℝ)/t - 1 ≤ k := by
    have h := Nat.lt_div_mul_add (a := n) ht0
    have : (n:ℝ) < k * t + t := by exact_mod_cast h
    rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]; linarith
  have htr : (t:ℝ) ≤ r * (α + δ) := by
    have : 1 ≤ δ * r := by rw [div_le_iff₀ hδ0] at hrδ; linarith
    nlinarith
  have hu : (n:ℝ)/r / (α + δ) ≤ (n:ℝ)/t := by
    rw [div_div]; exact div_le_div_of_nonneg_left hxpos.le (by positivity) htr
  generalize hgd : (n:ℝ)/r = g at *
  have hg0 : 0 ≤ g := by rw [← hgd]; positivity
  have hcoef : (1-ε) * (α + δ) ≤ 1 - 2*δ := by rw [hα, hδ]; nlinarith
  have hg1 : (1-ε) * g ≤ g/(α+δ) * (1-2*δ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have h12 : 0 < 1 - 2*δ := by rw [hδ]; linarith
  have h3 : ((n:ℝ)/t - 1) * (1 - 2*δ) ≤ k * (1-2*δ) := mul_le_mul_of_nonneg_right hkl h12.le
  have h4 : (g/(α+δ) - 1) * (1-2*δ) ≤ ((n:ℝ)/t - 1) * (1 - 2*δ) :=
    mul_le_mul_of_nonneg_right (by linarith) h12.le
  have h5 : 0 ≤ δ := hδ0.le
  nlinarith

end X300W1

namespace X300W1
open OMA.S_mo_378950 Filter Topology

lemma scale_eq (n : ℕ) (hn : 3 ≤ n) : scale n = max 1 ⌊gg n⌋₊ := by
  unfold scale gg
  rw [max_eq_right (show (3:ℝ) ≤ n by exact_mod_cast hn)]

lemma scale_ge_one (n : ℕ) : (1:ℝ) ≤ scale n := by
  unfold scale; exact_mod_cast le_max_left _ _

lemma scale_bounds : ∀ᶠ n : ℕ in atTop,
    gg n - 1 ≤ (scale n : ℝ) ∧ (scale n : ℝ) ≤ gg n ∧ 1 ≤ gg n := by
  filter_upwards [gg_tendsto.eventually (eventually_ge_atTop 1), eventually_ge_atTop 3] with n hg hn
  rw [scale_eq n hn]
  have h1 : 1 ≤ ⌊gg n⌋₊ := Nat.le_floor (by simpa using hg)
  rw [max_eq_right h1]
  exact ⟨(Nat.sub_one_lt_floor _).le, Nat.floor_le (by linarith), hg⟩

lemma expected_nonneg (n : ℕ) : 0 ≤ expected n := by
  rw [expected_eq]; positivity

lemma log3_gt : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9; linarith

lemma phi_step (x : ℝ) (hx : 3 ≤ x) :
    x / Real.sqrt (Real.logb 2 x) ≤ (x+1) / Real.sqrt (Real.logb 2 (x+1)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlx : 1 < Real.log x := lt_of_lt_of_le log3_gt (Real.log_le_log (by norm_num) hx)
  have ha : 0 < Real.logb 2 x := Real.logb_pos (by norm_num) (by linarith)
  have hb : 0 < Real.logb 2 (x+1) := Real.logb_pos (by norm_num) (by linarith)
  rw [div_le_div_iff₀ (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hb)]
  have e1 : x * Real.sqrt (Real.logb 2 (x+1)) = Real.sqrt (x^2 * Real.logb 2 (x+1)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have e2 : (x+1) * Real.sqrt (Real.logb 2 x) = Real.sqrt ((x+1)^2 * Real.logb 2 x) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  rw [e1, e2]
  apply Real.sqrt_le_sqrt
  rw [← Real.log_div_log, ← Real.log_div_log, mul_div_assoc', mul_div_assoc']
  apply div_le_div_of_nonneg_right _ hl2.le
  have hx0 : 0 < x := by linarith
  have hdiff : Real.log (x+1) - Real.log x ≤ 1/x := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have := Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
    have h' : (x+1)/x - 1 = 1/x := by field_simp; ring
    linarith
  have h1 : x^2 * (Real.log (x+1) - Real.log x) ≤ x := by
    calc x^2 * (Real.log (x+1) - Real.log x) ≤ x^2 * (1/x) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = x := by field_simp
  have h2 : (2*x+1) * 1 ≤ (2*x+1) * Real.log x := mul_le_mul_of_nonneg_left hlx.le (by linarith)
  nlinarith

lemma phi_mono : Monotone (fun n : ℕ => (n:ℝ) / Real.sqrt (Real.logb 2 (max 3 (n:ℝ)))) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [Nat.cast_succ]
  by_cases hn : 3 ≤ n
  · have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
    rw [max_eq_right h3, max_eq_right (by linarith)]
    exact phi_step n h3
  · have h3 : (n:ℝ) + 1 ≤ 3 := by
      have : n + 1 ≤ 3 := by omega
      exact_mod_cast this
    rw [max_eq_left (by linarith), max_eq_left h3]
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

lemma scale_mono : Monotone scale := by
  intro a b hab
  unfold scale
  exact max_le_max le_rfl (Nat.floor_le_floor (phi_mono hab))

theorem final_res : Tendsto (fun n : ℕ => expected n / (n : ℝ)) atTop (𝓝 0) ∧
    Monotone scale ∧ Tendsto (fun n : ℕ => expected n / (scale n : ℝ)) atTop (𝓝 1) := by
  refine ⟨?_, scale_mono, ?_⟩
  · have hup : Tendsto (fun n : ℕ => 2 / rr n + 2 / (n:ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 2 / rr n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop rr_tendsto
      have h2 : Tendsto (fun n : ℕ => 2 / (n:ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using h1.add h2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    · exact Eventually.of_forall (fun n => div_nonneg (expected_nonneg n) (Nat.cast_nonneg _))
    · filter_upwards [upper_core 1 one_pos le_rfl, eventually_ge_atTop 3] with n hn hn3
      have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn3
      have hx : (0:ℝ) < n := by linarith
      have hL0 : 0 < Real.logb 2 (n:ℝ) := Real.logb_pos (by norm_num) (by linarith)
      have hr0 : 0 < rr n := Real.sqrt_pos.2 hL0
      rw [div_le_iff₀ hx]
      have hgd : gg n = n / rr n := rfl
      have e : (2 / rr n + 2 / (n:ℝ)) * n = 2 * gg n + 2 := by
        rw [hgd]; field_simp
      rw [e]; linarith
  · rw [tendsto_order]
    constructor
    · intro a ha
      set ε := min ((1-a)/2) 1 with hεd
      have hε : 0 < ε := lt_min (by linarith) one_pos
      have hε1 : ε ≤ 1 := min_le_right _ _
      have hεa : ε ≤ (1-a)/2 := min_le_left _ _
      filter_upwards [lower_core ε hε hε1, scale_bounds,
        gg_tendsto.eventually (eventually_gt_atTop (2/(1-a)))] with n hlow hsb hgbig
      obtain ⟨_, hs2, hg1⟩ := hsb
      have hsp : (0:ℝ) < scale n := lt_of_lt_of_le one_pos (scale_ge_one n)
      have hg0 : 0 < gg n := by linarith
      have hE0 := expected_nonneg n
      have h1 : expected n / gg n ≤ expected n / scale n :=
        div_le_div_of_nonneg_left hE0 hsp hs2
      have h2 : 1 - ε - 1 / gg n ≤ expected n / gg n := by
        rw [le_div_iff₀ hg0]
        have : (1 - ε - 1 / gg n) * gg n = (1-ε) * gg n - 1 := by field_simp
        linarith
      have h3 : 1 / gg n < (1-a)/2 := by
        rw [div_lt_iff₀ hg0]
        have := hgbig
        rw [div_lt_iff₀ (by linarith)] at this
        linarith
      linarith
    · intro b hb
      set ε := min ((b-1)/3) 1 with hεd
      have hε : 0 < ε := lt_min (by linarith) one_pos
      have hε1 : ε ≤ 1 := min_le_right _ _
      have hεb : ε ≤ (b-1)/3 := min_le_left _ _
      filter_upwards [upper_core ε hε hε1, scale_bounds,
        gg_tendsto.eventually (eventually_gt_atTop (3*(b+2)/(2*(b-1)) + 2))] with n hup hsb hgbig
      obtain ⟨hs1, _, _⟩ := hsb
      have hsp : (0:ℝ) < scale n := lt_of_lt_of_le one_pos (scale_ge_one n)
      rw [div_lt_iff₀ hsp]
      have hG : 3*(b+2) < 2*(b-1) * gg n := by
        have h0 : 3*(b+2)/(2*(b-1)) < gg n := by linarith
        rw [div_lt_iff₀ (by linarith)] at h0
        linarith
      have hg0 : 0 < gg n := by
        have : 0 < 3*(b+2)/(2*(b-1)) := by apply div_pos <;> linarith
        linarith
      have hprod : 2*(b-1)/3 * gg n ≤ (b - 1 - ε) * gg n :=
        mul_le_mul_of_nonneg_right (by linarith) hg0.le
      have hbs : b * (gg n - 1) ≤ b * scale n := mul_le_mul_of_nonneg_left hs1 (by linarith)
      nlinarith

end X300W1

theorem OMA.solution : type_of% @OMA.S_mo_378950.main := X300W1.final_res
