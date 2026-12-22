import OMAReductions.R_wp_overfull_conjecture_R3_H1_R1_H2_R1
import Mathlib

/-!
The palette step split at the absorber: H1 is the absorber of a cell (for every small deleted
balanced subgraph `(E, K)` there is a reserve `(R, L)` such that `R + J` decomposes for every
balanced `J ⊆ E`), H2 is the palette theorem given the absorber of the same cell. The theorems
`P_*` before the hypotheses are Mathlib-only lemmas used by the proofs of the steps.
-/

namespace OMA.R_wp_overfull_conjecture_R3_H1_R1_H2_R1_H2_R1

open Classical Finset Real in
set_option maxHeartbeats 400000000 in
theorem P_link16 :
    let IsPM := fun {P Q : Type} [DecidableEq P] [DecidableEq Q] (E : Finset (P × Q)) (A : Finset P) (B : Finset Q) (G : Finset (P × Q)) => (G ⊆ E) ∧ (∀ a, #(G.filter fun e => e.1 = a) = if a ∈ A then 1 else 0) ∧ (∀ b, #(G.filter fun e => e.2 = b) = if b ∈ B then 1 else 0)
    let LinkOK16 := fun {S : Type} (LA LB : Finset S) (term : S → Prop) (E : Finset (S × S)) => (E ⊆ LA ×ˢ LB) ∧ (∀ s, (if term s then 1 else 0) + #(E.filter fun d => d.1 = s) ≤ 16) ∧ (∀ s, (if term s then 1 else 0) + #(E.filter fun d => d.2 = s) ≤ 16) ∧ (∀ Del : Finset S, (∀ s ∈ Del, term s) → #(LA ∩ Del) = #(LB ∩ Del) → ∃ G, IsPM E (LA \ Del) (LB \ Del) G)
    ∀ {S : Type} (LA LB : Finset S) (term : S → Prop) (M : ℕ) (hM : 12 ≤ M)
        (hA1 : #(LA.filter term) = M) (hA2 : #(LA.filter fun s => ¬ term s) = M)
        (hB1 : #(LB.filter term) = M) (hB2 : #(LB.filter fun s => ¬ term s) = M), ∃ E, LinkOK16 LA LB term E ∧ #E ≤ 24 * M := by
  intro IsPM LinkOK16
  classical
  let nbr := fun {P Q : Type} [DecidableEq P] [DecidableEq Q] (E : Finset (P × Q)) (S : Finset P) => ((E.filter fun e => e.1 ∈ S).image Prod.snd : Finset Q)
  have mem_nbr : ∀ {P Q : Type} [DecidableEq P] [DecidableEq Q] {E : Finset (P × Q)} {S : Finset P} {b : Q}, b ∈ nbr E S ↔ ∃ a ∈ S, (a, b) ∈ E := by
    clear * - nbr
    intro P Q _ _ E S b
    simp only [nbr, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨a, b'⟩, ⟨h1, h2⟩, rfl⟩; exact ⟨a, h2, h1⟩
    · rintro ⟨a, ha, h⟩; exact ⟨(a, b), ⟨h, ha⟩, rfl⟩
  have isPM_of_inj : ∀ {P Q : Type} [DecidableEq P] [DecidableEq Q] (E : Finset (P × Q)) (A : Finset P) (B : Finset Q) (hAB : #A = #B)
    (f : A → Q) (hinj : Function.Injective f) (hf : ∀ a : A, f a ∈ B ∧ ((a : P), f a) ∈ E), IsPM E A B (A.attach.image fun a : A => ((a : P), f a)) := by
    clear * - IsPM
    intro P Q _ _ E A B hAB f hinj hf
    have himg : A.attach.image f = B := by
      refine eq_of_subset_of_card_le (fun b hb => ?_) ?_
      · obtain ⟨a, _, rfl⟩ := mem_image.mp hb; exact (hf a).1
      · rw [card_image_of_injective _ hinj, card_attach, hAB]
    refine ⟨fun e he => ?_, fun a => ?_, fun b => ?_⟩
    · obtain ⟨a, _, rfl⟩ := mem_image.mp he; exact (hf a).2
    · by_cases ha : a ∈ A
      · rw [if_pos ha, card_eq_one]
        refine ⟨(a, f ⟨a, ha⟩), ?_⟩
        ext e
        simp only [mem_filter, mem_image, mem_attach, true_and, mem_singleton]
        constructor
        · rintro ⟨⟨a', rfl⟩, h⟩
          obtain ⟨a', ha'⟩ := a'
          simp only at h
          subst h; rfl
        · rintro rfl; exact ⟨⟨⟨a, ha⟩, rfl⟩, rfl⟩
      · rw [if_neg ha, card_eq_zero, filter_eq_empty_iff]
        intro e he h
        obtain ⟨a', _, rfl⟩ := mem_image.mp he
        exact ha (h ▸ a'.2)
    · by_cases hb : b ∈ B
      · rw [if_pos hb, card_eq_one]
        rw [← himg] at hb
        obtain ⟨a, _, rfl⟩ := mem_image.mp hb
        refine ⟨((a : P), f a), ?_⟩
        ext e
        simp only [mem_filter, mem_image, mem_attach, true_and, mem_singleton]
        constructor
        · rintro ⟨⟨a', rfl⟩, h⟩
          simp only at h
          rw [hinj h]
        · rintro rfl; exact ⟨⟨a, rfl⟩, rfl⟩
      · rw [if_neg hb, card_eq_zero, filter_eq_empty_iff]
        intro e he h
        obtain ⟨a', _, rfl⟩ := mem_image.mp he
        exact hb (h ▸ (hf a').1)
  have exists_pm : ∀ {P Q : Type} [DecidableEq P] [DecidableEq Q] (E : Finset (P × Q)) (A : Finset P) (B : Finset Q) (hAB : #A = #B)
    (hall : ∀ S ⊆ A, #S ≤ #(nbr E S ∩ B)), ∃ G, IsPM E A B G := by
    clear * - IsPM isPM_of_inj mem_nbr nbr
    intro P Q _ _ E A B hAB hall
    let t : A → Finset Q := fun a => nbr E {(a : P)} ∩ B
    have hH : ∀ s : Finset A, #s ≤ #(s.biUnion t) := by
      intro s
      have hsub : s.map (Function.Embedding.subtype _) ⊆ A := by
        intro x hx
        obtain ⟨a, _, rfl⟩ := mem_map.mp hx
        exact a.2
      have heq : s.biUnion t = nbr E (s.map (Function.Embedding.subtype _)) ∩ B := by
        ext b
        simp only [t, mem_biUnion, mem_inter, mem_nbr, mem_singleton, mem_map,
          Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨a, ha, ⟨a', rfl, h⟩, hb⟩; exact ⟨⟨a, ⟨a, ha, rfl⟩, h⟩, hb⟩
        · rintro ⟨⟨_, ⟨a, ha, rfl⟩, h⟩, hb⟩; exact ⟨a, ha, ⟨a, rfl, h⟩, hb⟩
      rw [heq]
      have := hall _ hsub
      rwa [card_map] at this
    obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hH
    refine ⟨_, isPM_of_inj E A B hAB f hinj fun a => ?_⟩
    have := hf a
    simp only [t, mem_inter, mem_nbr, mem_singleton] at this
    obtain ⟨⟨a', rfl, h⟩, hb⟩ := this
    exact ⟨hb, h⟩
  let nT := fun {M : ℕ} (E : Finset ((Fin M ⊕ Fin M) × (Fin M ⊕ Fin M))) (X : Finset (Fin M)) => (univ.filter fun p => ∃ x ∈ X, (p, Sum.inr x) ∈ E : Finset ((Fin M ⊕ Fin M)))
  let nF := fun {M : ℕ} (E : Finset ((Fin M ⊕ Fin M) × (Fin M ⊕ Fin M))) (X : Finset (Fin M)) => (univ.filter fun q => ∃ x ∈ X, (Sum.inr x, q) ∈ E : Finset ((Fin M ⊕ Fin M)))
  let Exp := fun {M : ℕ} (E : Finset ((Fin M ⊕ Fin M) × (Fin M ⊕ Fin M))) => (
      (∀ X : Finset (Fin M), 2 * #X ≤ #(nT E X).toLeft ∨ M + #X ≤ #(nT E X)) ∧
      (∀ X : Finset (Fin M), 2 * #X ≤ #(nF E X).toLeft ∨ M + #X ≤ #(nF E X)) : Prop)
  have card_slot_le : ∀ {M : ℕ} (U : Finset ((Fin M ⊕ Fin M))), #U ≤ 2 * M := by
    clear * -
    intro M U
    have := card_le_univ U
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  have card_add_le_of_disjoint : ∀ {M : ℕ} {U V : Finset ((Fin M ⊕ Fin M))} (h : Disjoint U V), #U + #V ≤ 2 * M := by
    clear * - card_slot_le
    intro M U V h
    rw [← card_union_of_disjoint h]; exact card_slot_le _
  have card_fin_add_le : ∀ {M : ℕ} {U V : Finset (Fin M)} (h : Disjoint U V), #U + #V ≤ M := by
    clear * -
    intro M U V h
    rw [← card_union_of_disjoint h]
    have := card_le_univ (U ∪ V)
    simpa using this
  have obstruct : ∀ {M : ℕ} (E : Finset ((Fin M ⊕ Fin M) × (Fin M ⊕ Fin M))) (hE : Exp E) (DT DF : Finset (Fin M))
    (hs : #DT = #DF) (S B0 : Finset ((Fin M ⊕ Fin M))) (hS : Disjoint S.toLeft DT)
    (hB : Disjoint B0.toLeft DF) (hno : ∀ a ∈ S, ∀ b ∈ B0, (a, b) ∉ E), #S + #B0 + #DT ≤ 2 * M := by
    clear * - Exp card_add_le_of_disjoint card_fin_add_le nF nT
    intro M E hE DT DF hs S B0 hS hB hno
    have cS := card_toLeft_add_card_toRight (u := S)
    have cB := card_toLeft_add_card_toRight (u := B0)
    have hSL := card_fin_add_le hS
    have hBL := card_fin_add_le hB
    have hSR : #S.toRight ≤ M := by simpa using card_le_univ S.toRight
    have hBR : #B0.toRight ≤ M := by simpa using card_le_univ B0.toRight
    rcases le_or_gt #S.toRight #B0.toRight with hle | hlt
    ·
      rcases hE.1 B0.toRight with h1 | h2
      · have hd : Disjoint S.toLeft (nT E B0.toRight).toLeft := by
          rw [disjoint_left]
          intro a ha hn
          rw [mem_toLeft] at ha hn
          simp only [nT, mem_filter, mem_univ, true_and, mem_toRight] at hn
          obtain ⟨x, hx, he⟩ := hn
          exact hno _ ha _ hx he
        have := card_fin_add_le hd
        omega
      · have hd : Disjoint S (nT E B0.toRight) := by
          rw [disjoint_left]
          intro a ha hn
          simp only [nT, mem_filter, mem_univ, true_and, mem_toRight] at hn
          obtain ⟨x, hx, he⟩ := hn
          exact hno _ ha _ hx he
        have := card_add_le_of_disjoint hd
        omega
    ·
      rcases hE.2 S.toRight with h1 | h2
      · have hd : Disjoint B0.toLeft (nF E S.toRight).toLeft := by
          rw [disjoint_left]
          intro b hb hn
          rw [mem_toLeft] at hb hn
          simp only [nF, mem_filter, mem_univ, true_and, mem_toRight] at hn
          obtain ⟨x, hx, he⟩ := hn
          exact hno _ hx _ hb he
        have := card_fin_add_le hd
        omega
      · have hd : Disjoint B0 (nF E S.toRight) := by
          rw [disjoint_left]
          intro b hb hn
          simp only [nF, mem_filter, mem_univ, true_and, mem_toRight] at hn
          obtain ⟨x, hx, he⟩ := hn
          exact hno _ hx _ hb he
        have := card_add_le_of_disjoint hd
        omega
  let rest := fun {M : ℕ} (D : Finset (Fin M)) => (univ \ D.map Function.Embedding.inl : Finset ((Fin M ⊕ Fin M)))
  have card_rest : ∀ {M : ℕ} (D : Finset (Fin M)), #(rest D) = 2 * M - #D := by
    clear * - rest
    intro M D
    dsimp only [rest]; rw [card_sdiff_of_subset (subset_univ _), card_univ, card_map]
    simp [two_mul]
  have toLeft_rest_disjoint : ∀ {M : ℕ} {S : Finset ((Fin M ⊕ Fin M))} {D : Finset (Fin M)} (h : S ⊆ rest D), Disjoint S.toLeft D := by
    clear * - rest
    intro M S D h
    rw [disjoint_left]
    intro a ha hd
    rw [mem_toLeft] at ha
    have := h ha
    simp only [rest, mem_sdiff, mem_univ, true_and, mem_map, Function.Embedding.inl_apply] at this
    exact this ⟨a, hd, rfl⟩
  have exists_pm_delete : ∀ {M : ℕ} (E : Finset ((Fin M ⊕ Fin M) × (Fin M ⊕ Fin M))) (hE : Exp E)
    (DT DF : Finset (Fin M)) (hs : #DT = #DF), ∃ G, IsPM E (rest DT) (rest DF) G := by
    clear * - Exp IsPM card_rest exists_pm mem_nbr nbr obstruct rest toLeft_rest_disjoint
    intro M E hE DT DF hs
    refine exists_pm E _ _ (by rw [card_rest, card_rest, hs]) fun S hS => ?_
    by_contra hlt
    push Not at hlt
    set B0 := rest DF \ nbr E S
    have hB0 : #B0 + #(nbr E S ∩ rest DF) = #(rest DF) := by
      rw [inter_comm]; exact card_sdiff_add_card_inter _ _
    have hob := obstruct E hE DT DF hs S B0 (toLeft_rest_disjoint hS)
      (toLeft_rest_disjoint sdiff_subset) (fun a ha b hb he => by
        simp only [B0, mem_sdiff] at hb
        exact hb.2 (mem_nbr.mpr ⟨a, ha, he⟩))
    have hDF : #DF ≤ M := by simpa using card_le_univ DF
    rw [card_rest] at hB0
    omega
  let fib := fun {V : Type} [Fintype V] [DecidableEq V] (S T : Finset V) => (univ.filter fun σ => S.map σ.toEmbedding = T : Finset (Equiv.Perm V))
  have mem_fib : ∀ {V : Type} [Fintype V] [DecidableEq V] {S T : Finset V} {σ : Equiv.Perm V}, σ ∈ fib S T ↔ S.map σ.toEmbedding = T := by
    clear * - fib
    intro V _ _ S T σ
    simp [fib]
  have exists_perm_map : ∀ {V : Type} [Fintype V] [DecidableEq V] (T T' : Finset V) (h : #T = #T'), ∃ τ : Equiv.Perm V, T.map τ.toEmbedding = T' := by
    clear * -
    intro V _ _ T T' h
    let e : {x // x ∈ T} ≃ {x // x ∈ T'} := Finset.equivOfCardEq h
    refine ⟨Equiv.extendSubtype e, ?_⟩
    ext y
    simp only [mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [Equiv.extendSubtype_apply_of_mem e a ha]
      exact (e ⟨a, ha⟩).2
    · intro hy
      refine ⟨(e.symm ⟨y, hy⟩ : V), (e.symm ⟨y, hy⟩).2, ?_⟩
      rw [Equiv.extendSubtype_apply_of_mem e _ (e.symm ⟨y, hy⟩).2]
      simp
  have map_mul : ∀ {V : Type} (S : Finset V) (τ σ : Equiv.Perm V), S.map (τ * σ).toEmbedding = (S.map σ.toEmbedding).map τ.toEmbedding := by
    clear * -
    intro V S τ σ
    rw [Finset.map_map]; rfl
  have card_fib_le : ∀ {V : Type} [Fintype V] [DecidableEq V] (S T T' : Finset V) (h : #T = #T'), #(fib S T) ≤ #(fib S T') := by
    clear * - exists_perm_map fib map_mul mem_fib
    intro V _ _ S T T' h
    obtain ⟨τ, hτ⟩ := exists_perm_map T T' h
    refine Finset.card_le_card_of_injOn (fun σ => τ * σ) ?_ ?_
    · intro σ hσ
      simp only [mem_coe, mem_fib] at hσ ⊢
      rw [map_mul, hσ, hτ]
    · intro a _ b _ hab
      exact mul_left_cancel hab
  have card_fib_eq : ∀ {V : Type} [Fintype V] [DecidableEq V] (S T T' : Finset V) (h : #T = #T'), #(fib S T) = #(fib S T') := by
    clear * - card_fib_le fib
    intro V _ _ S T T' h
    exact 
      le_antisymm (card_fib_le S T T' h) (card_fib_le S T' T h.symm)
  have card_fib_mul : ∀ {V : Type} [Fintype V] [DecidableEq V] (S T : Finset V) (h : #T = #S), #(fib S T) * (Fintype.card V).choose #S = (Fintype.card V).factorial := by
    clear * - card_fib_eq fib
    intro V _ _ S T h
    have hmaps : Set.MapsTo (fun σ : Equiv.Perm V => S.map σ.toEmbedding) ↑(univ : Finset (Equiv.Perm V))
        ↑(powersetCard #S (univ : Finset V)) := by
      intro σ _
      simp
    have := Finset.card_eq_sum_card_fiberwise hmaps
    rw [card_univ, Fintype.card_perm] at this
    rw [this]
    have hconst : ∀ T' ∈ powersetCard #S (univ : Finset V),
        #(univ.filter fun σ : Equiv.Perm V => S.map σ.toEmbedding = T') = #(fib S T) := by
      intro T' hT'
      rw [mem_powersetCard] at hT'
      exact card_fib_eq S T' T (hT'.2.trans h.symm)
    rw [Finset.sum_congr rfl hconst, sum_const, card_powersetCard, card_univ, smul_eq_mul,
      mul_comm]
  let mapsub := fun {V : Type} [Fintype V] [DecidableEq V] (S Y : Finset V) => (univ.filter fun σ => S.map σ.toEmbedding ⊆ Y : Finset (Equiv.Perm V))
  have card_mapsub_mul : ∀ {V : Type} [Fintype V] [DecidableEq V] (S Y : Finset V), #(mapsub S Y) * (Fintype.card V).choose #S = (#Y).choose #S * (Fintype.card V).factorial := by
    clear * - card_fib_eq card_fib_mul fib mapsub mem_fib
    intro V _ _ S Y
    have hsplit : mapsub S Y = (powersetCard #S Y).biUnion (fib S) := by
      ext σ
      simp only [mapsub, mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard, mem_fib]
      constructor
      · intro h; exact ⟨_, ⟨h, card_map _⟩, rfl⟩
      · rintro ⟨T, ⟨hT, _⟩, rfl⟩; exact hT
    have hdisj : (↑(powersetCard #S Y) : Set (Finset V)).PairwiseDisjoint (fib S) := by
      intro T _ T' _ hne
      rw [Function.onFun, disjoint_left]
      intro σ h1 h2
      rw [mem_fib] at h1 h2
      exact hne (h1.symm.trans h2)
    rw [hsplit, card_biUnion hdisj]
    have hc : ∀ T ∈ powersetCard #S Y, #(fib S T) = #(fib S S) := by
      intro T hT
      exact card_fib_eq S T S (mem_powersetCard.mp hT).2
    rw [sum_congr rfl hc, sum_const, card_powersetCard, smul_eq_mul, mul_assoc,
      card_fib_mul S S rfl]
  have card_mapsub_inv : ∀ {V : Type} [Fintype V] [DecidableEq V] (S Y : Finset V), #(univ.filter fun σ : Equiv.Perm V => S.map σ⁻¹.toEmbedding ⊆ Y) = #(mapsub S Y) := by
    clear * - mapsub
    intro V _ _ S Y
    refine card_bij (fun σ _ => σ⁻¹) (fun σ hσ => ?_) (fun a _ b _ h => inv_injective h)
      (fun τ hτ => ⟨τ⁻¹, ?_, inv_inv τ⟩)
    · simp only [mem_filter, mem_univ, true_and] at hσ
      simpa [mapsub] using hσ
    · simp only [mapsub, mem_filter, mem_univ, true_and] at hτ ⊢
      simpa using hτ
  have exists_not_of_card_lt : ∀ {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]
    (h : #(univ.filter P) < Fintype.card α), ∃ a, ¬ P a := by
    clear * -
    intro α _ P _ h
    by_contra hc
    push Not at hc
    have : univ.filter P = univ := Finset.filter_true_of_mem fun a _ => hc a
    rw [this, card_univ] at h
    exact lt_irrefl _ h
  have one_sub_le_exp_neg : ∀ (z : ℝ), 1 - z ≤ exp (-z) := by
    clear * -
    intro z
    have := add_one_le_exp (-z); linarith
  have one_sub_pow_le : ∀ (z : ℝ) (hz : z ≤ 1) (n : ℕ), (1 - z) ^ n ≤ exp (-(n * z)) := by
    clear * - one_sub_le_exp_neg
    intro z hz n
    rw [show -((n : ℝ) * z) = n * (-z) by ring, exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg z) n
  have descFactorial_le : ∀ (n k : ℕ) (hn : 1 ≤ n), (n.descFactorial k : ℝ) ≤ (n : ℝ) ^ k * exp (-((k : ℝ) * (k - 1) / (2 * n))) := by
    clear * - one_sub_le_exp_neg
    intro n k hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ]
      have hstep : ((n - k : ℕ) : ℝ) ≤ n * exp (-((k : ℝ) / n)) := by
        rcases le_or_gt n k with h | h
        · rw [Nat.sub_eq_zero_of_le h]; simp only [Nat.cast_zero]; positivity
        · rw [Nat.cast_sub h.le]
          have := one_sub_le_exp_neg ((k : ℝ) / n)
          have e : (n : ℝ) - k = n * (1 - k / n) := by field_simp
          rw [e]; exact mul_le_mul_of_nonneg_left this hnR.le
      push_cast
      calc ((n - k : ℕ) : ℝ) * (n.descFactorial k : ℝ)
          ≤ (n * exp (-((k : ℝ) / n))) * ((n : ℝ) ^ k * exp (-((k : ℝ) * (k - 1) / (2 * n)))) :=
            mul_le_mul hstep ih (by positivity) (by positivity)
        _ = (n : ℝ) ^ (k + 1) * exp (-(((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / (2 * n))) := by
            rw [show -(((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / (2 * n)) =
              -((k : ℝ) / n) + -((k : ℝ) * (k - 1) / (2 * n)) by field_simp; ring, exp_add, pow_succ]
            ring
  have pow_le_exp_mul_factorial : ∀ (k : ℕ), (k : ℝ) ^ k ≤ exp k * k.factorial := by
    clear * -
    intro k
    have h2 := pow_div_factorial_le_exp (k : ℝ) (by positivity) k
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    rwa [div_le_iff₀ hf] at h2
  have choose_mul_pow_le : ∀ (n k : ℕ) (hn : 1 ≤ n), (n.choose k : ℝ) * (k : ℝ) ^ k ≤ (n : ℝ) ^ k * exp (k - (k : ℝ) * (k - 1) / (2 * n)) := by
    clear * - descFactorial_le pow_le_exp_mul_factorial
    intro n k hn
    have hd := descFactorial_le n k hn
    have hfd : (n.descFactorial k : ℝ) = k.factorial * n.choose k := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n k
    have hk := pow_le_exp_mul_factorial k
    calc (n.choose k : ℝ) * (k : ℝ) ^ k ≤ (n.choose k : ℝ) * (exp k * k.factorial) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ = exp k * (n.descFactorial k : ℝ) := by rw [hfd]; ring
      _ ≤ exp k * ((n : ℝ) ^ k * exp (-((k : ℝ) * (k - 1) / (2 * n)))) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = (n : ℝ) ^ k * exp (k - (k : ℝ) * (k - 1) / (2 * n)) := by
          rw [show (k : ℝ) - (k : ℝ) * (k - 1) / (2 * n) = k + -((k : ℝ) * (k - 1) / (2 * n)) by ring,
            exp_add]; ring
  have descFactorial_ratio : ∀ (m M t : ℕ) (hm : 1 ≤ m) (hmM : m ≤ M), (m.descFactorial t : ℝ) * (M : ℝ) ^ t ≤
      (M.descFactorial t : ℝ) * (m : ℝ) ^ t * exp (-((1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1) / 2))) := by
    clear * - one_sub_le_exp_neg
    intro m M t hm hmM
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hMR : (0 : ℝ) < M := by exact_mod_cast (le_trans hm hmM)
    have hmM' : (m : ℝ) ≤ M := by exact_mod_cast hmM
    induction t with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
      have hstep : ((m - k : ℕ) : ℝ) * M ≤ ((M - k : ℕ) : ℝ) * m * exp (-((1 / (m : ℝ) - 1 / M) * k)) := by
        rcases le_or_gt m k with h | h
        · rw [Nat.sub_eq_zero_of_le h]; simp only [Nat.cast_zero, zero_mul]; positivity
        · have hkM : k < M := lt_of_lt_of_le h hmM
          rw [Nat.cast_sub h.le, Nat.cast_sub hkM.le]
          set a : ℝ := k / m
          set b : ℝ := k / M
          have hk0 : (0 : ℝ) ≤ k := by positivity
          have hba : b ≤ a := div_le_div_of_nonneg_left hk0 hmR hmM'
          have hb0 : 0 ≤ b := by positivity
          have hb1 : b ≤ 1 := by
            rw [div_le_one hMR]; exact_mod_cast hkM.le
          have hab : (1 / (m : ℝ) - 1 / M) * k = a - b := by simp only [a, b]; field_simp
          rw [hab]
          have h1 := one_sub_le_exp_neg (a - b)
          have h2 : 1 - a ≤ (1 - b) * (1 - (a - b)) := by nlinarith
          have h3 : 1 - a ≤ (1 - b) * exp (-(a - b)) :=
            h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
          have ea : (m : ℝ) - k = m * (1 - a) := by simp only [a]; field_simp
          have eb : (M : ℝ) - k = M * (1 - b) := by simp only [b]; field_simp
          rw [ea, eb]
          calc (m : ℝ) * (1 - a) * M = m * M * (1 - a) := by ring
            _ ≤ m * M * ((1 - b) * exp (-(a - b))) :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = M * (1 - b) * m * exp (-(a - b)) := by ring
      push_cast
      have hnn : (0 : ℝ) ≤ (m.descFactorial k : ℝ) * (M : ℝ) ^ k := by positivity
      calc ((m - k : ℕ) : ℝ) * (m.descFactorial k : ℝ) * (M : ℝ) ^ (k + 1)
          = (((m - k : ℕ) : ℝ) * M) * ((m.descFactorial k : ℝ) * (M : ℝ) ^ k) := by ring
        _ ≤ (((M - k : ℕ) : ℝ) * m * exp (-((1 / (m : ℝ) - 1 / M) * k))) *
              ((M.descFactorial k : ℝ) * (m : ℝ) ^ k *
                exp (-((1 / (m : ℝ) - 1 / M) * ((k : ℝ) * (k - 1) / 2)))) :=
            mul_le_mul hstep ih hnn (by positivity)
        _ = ((M - k : ℕ) : ℝ) * (M.descFactorial k : ℝ) * (m : ℝ) ^ (k + 1) *
              exp (-((1 / (m : ℝ) - 1 / M) * (((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / 2))) := by
            rw [show -((1 / (m : ℝ) - 1 / M) * (((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / 2)) =
              -((1 / (m : ℝ) - 1 / M) * k) + -((1 / (m : ℝ) - 1 / M) * ((k : ℝ) * (k - 1) / 2)) by ring,
              exp_add, pow_succ]
            ring
  have choose_mul_pow_ratio : ∀ (m M t : ℕ) (hm : 1 ≤ m) (hmM : m ≤ M), (m.choose t : ℝ) * (M : ℝ) ^ t ≤
      (M.choose t : ℝ) * (m : ℝ) ^ t * exp (-((1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1) / 2))) := by
    clear * - descFactorial_ratio
    intro m M t hm hmM
    have h := descFactorial_ratio m M t hm hmM
    have e1 : (m.descFactorial t : ℝ) = t.factorial * m.choose t := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m t
    have e2 : (M.descFactorial t : ℝ) = t.factorial * M.choose t := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose M t
    rw [e1, e2] at h
    have hf : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
    have h' : (t.factorial : ℝ) * ((m.choose t : ℝ) * (M : ℝ) ^ t) ≤ (t.factorial : ℝ) *
        ((M.choose t : ℝ) * (m : ℝ) ^ t * exp (-((1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1) / 2)))) := by
      calc _ = (t.factorial : ℝ) * (m.choose t : ℝ) * (M : ℝ) ^ t := by ring
        _ ≤ _ := h
        _ = _ := by ring
    exact le_of_mul_le_mul_left h' hf
  have choose_ratio_le : ∀ (m M t : ℕ) (hm : 1 ≤ m) (hmM : m ≤ M), (m.choose t : ℝ) / M.choose t ≤
      ((m : ℝ) / M) ^ t * exp (-((1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1) / 2))) := by
    clear * - choose_mul_pow_ratio
    intro m M t hm hmM
    rcases le_or_gt t M with htM | htM
    · have hC : (0 : ℝ) < M.choose t := by exact_mod_cast Nat.choose_pos htM
      have hMR : (0 : ℝ) < M := by exact_mod_cast (le_trans hm hmM)
      have h := choose_mul_pow_ratio m M t hm hmM
      rw [div_le_iff₀ hC, div_pow]
      have hMt : (0 : ℝ) < (M : ℝ) ^ t := by positivity
      rw [← mul_le_mul_iff_of_pos_right hMt]
      calc (m.choose t : ℝ) * (M : ℝ) ^ t ≤ _ := h
        _ = _ := by field_simp
    · rw [Nat.choose_eq_zero_of_lt htM]
      simp only [Nat.cast_zero, div_zero]
      positivity
  have isPM_image : ∀ {S : Type} {P Q : Type} [DecidableEq P] [DecidableEq Q] (eA : P → S) (eB : Q → S)
    (hA : Function.Injective eA) (hB : Function.Injective eB)
    {E : Finset (P × Q)} {A : Finset P} {B : Finset Q} {G : Finset (P × Q)} (h : IsPM E A B G), IsPM (E.image (Prod.map eA eB)) (A.image eA) (B.image eB) (G.image (Prod.map eA eB)) := by
    clear * - IsPM
    intro S P Q _ _ eA eB hA hB E A B G h
    have hinj : Function.Injective (Prod.map eA eB) := hA.prodMap hB
    refine ⟨image_subset_image h.1, fun s => ?_, fun s => ?_⟩
    · rw [filter_image, card_image_of_injective _ hinj]
      by_cases hs : ∃ a, eA a = s
      · obtain ⟨a, rfl⟩ := hs
        have : (G.filter fun d => (Prod.map eA eB d).1 = eA a) = G.filter fun d => d.1 = a :=
          filter_congr fun d _ => by simp [hA.eq_iff]
        rw [this, h.2.1 a]; simp only [hA.mem_finset_image]
      · have e1 : (G.filter fun d => (Prod.map eA eB d).1 = s) = ∅ :=
          filter_eq_empty_iff.mpr fun d _ hd => hs ⟨d.1, hd⟩
        have e2 : s ∉ A.image eA := fun hm => by
          obtain ⟨a, _, rfl⟩ := mem_image.mp hm; exact hs ⟨a, rfl⟩
        rw [e1, if_neg e2]; rfl
    · rw [filter_image, card_image_of_injective _ hinj]
      by_cases hs : ∃ b, eB b = s
      · obtain ⟨b, rfl⟩ := hs
        have : (G.filter fun d => (Prod.map eA eB d).2 = eB b) = G.filter fun d => d.2 = b :=
          filter_congr fun d _ => by simp [hB.eq_iff]
        rw [this, h.2.2 b]; simp only [hB.mem_finset_image]
      · have e1 : (G.filter fun d => (Prod.map eA eB d).2 = s) = ∅ :=
          filter_eq_empty_iff.mpr fun d _ hd => hs ⟨d.2, hd⟩
        have e2 : s ∉ B.image eB := fun hm => by
          obtain ⟨b, _, rfl⟩ := mem_image.mp hm; exact hs ⟨b, rfl⟩
        rw [e1, if_neg e2]; rfl
  let semb := fun {S : Type} (L : Finset S) (term : S → Prop) {M : ℕ} (h1 : #(L.filter term) = M) (h2 : #(L.filter fun s => ¬ term s) = M) => (Sum.elim (fun i => ((equivFinOfCardEq h1).symm i).1) (fun i => ((equivFinOfCardEq h2).symm i).1) : (Fin M ⊕ Fin M) → S)
  have semb_inl : ∀ {S : Type} {L : Finset S} {term : S → Prop} {M : ℕ} {h1 : #(L.filter term) = M} {h2 : #(L.filter fun s => ¬ term s) = M} (i : Fin M), semb L term h1 h2 (Sum.inl i) ∈ L ∧ term (semb L term h1 h2 (Sum.inl i)) := by
    clear * - semb
    intro S L term M h1 h2 i
    exact 
      mem_filter.mp ((equivFinOfCardEq h1).symm i).2
  have semb_inr : ∀ {S : Type} {L : Finset S} {term : S → Prop} {M : ℕ} {h1 : #(L.filter term) = M} {h2 : #(L.filter fun s => ¬ term s) = M} (i : Fin M), semb L term h1 h2 (Sum.inr i) ∈ L ∧ ¬ term (semb L term h1 h2 (Sum.inr i)) := by
    clear * - semb
    intro S L term M h1 h2 i
    exact 
      mem_filter.mp ((equivFinOfCardEq h2).symm i).2
  have semb_inj : ∀ {S : Type} {L : Finset S} {term : S → Prop} {M : ℕ} {h1 : #(L.filter term) = M} {h2 : #(L.filter fun s => ¬ term s) = M}, Function.Injective (semb L term h1 h2) := by
    clear * - semb semb_inl semb_inr
    intro S L term M h1 h2
    rintro (i | i) (j | j) h
    · exact congrArg _ ((equivFinOfCardEq h1).symm.injective (Subtype.ext h))
    · have h1 := (semb_inl (h1 := h1) (h2 := h2) i).2
      rw [h] at h1
      exact absurd h1 (semb_inr j).2
    · have h1 := (semb_inl (h1 := h1) (h2 := h2) j).2
      rw [← h] at h1
      exact absurd h1 (semb_inr i).2
    · exact congrArg _ ((equivFinOfCardEq h2).symm.injective (Subtype.ext h))
  have semb_surj_t : ∀ {S : Type} {L : Finset S} {term : S → Prop} {M : ℕ} {h1 : #(L.filter term) = M} {h2 : #(L.filter fun s => ¬ term s) = M} (s : S) (hs : s ∈ L) (ht : term s), ∃ i, semb L term h1 h2 (Sum.inl i) = s := by
    clear * - semb
    intro S L term M h1 h2 s hs ht
    exact 
      ⟨equivFinOfCardEq h1 ⟨s, mem_filter.mpr ⟨hs, ht⟩⟩, by simp [semb]⟩
  have semb_surj_f : ∀ {S : Type} {L : Finset S} {term : S → Prop} {M : ℕ} {h1 : #(L.filter term) = M} {h2 : #(L.filter fun s => ¬ term s) = M} (s : S) (hs : s ∈ L) (ht : ¬ term s), ∃ i, semb L term h1 h2 (Sum.inr i) = s := by
    clear * - semb
    intro S L term M h1 h2 s hs ht
    exact 
      ⟨equivFinOfCardEq h2 ⟨s, mem_filter.mpr ⟨hs, ht⟩⟩, by simp [semb]⟩
  let sdel := fun {S : Type} {L : Finset S} {term : S → Prop} {M : ℕ} {h1 : #(L.filter term) = M} {h2 : #(L.filter fun s => ¬ term s) = M} (Del : Finset S) => (univ.filter fun i => semb L term h1 h2 (Sum.inl i) ∈ Del : Finset (Fin M))
  have card_sdel : ∀ {S : Type} {L : Finset S} {term : S → Prop} {M : ℕ} {h1 : #(L.filter term) = M} {h2 : #(L.filter fun s => ¬ term s) = M} (Del : Finset S) (hD : ∀ s ∈ Del, term s), #(sdel (h1 := h1) (h2 := h2) Del) = #(L ∩ Del) := by
    clear * - sdel semb_inj semb_inl semb_surj_t
    intro S L term M h1 h2 Del hD
    rw [← card_image_of_injective _ ((semb_inj (h1 := h1) (h2 := h2)).comp Sum.inl_injective)]
    congr 1
    ext s
    simp only [sdel, mem_image, mem_filter, mem_univ, true_and, Function.comp, mem_inter]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨(semb_inl i).1, hi⟩
    · rintro ⟨hs, hd⟩
      obtain ⟨i, rfl⟩ := semb_surj_t (h1 := h1) (h2 := h2) s hs (hD s hd)
      exact ⟨i, hd, rfl⟩
  have image_rest : ∀ {S : Type} {L : Finset S} {term : S → Prop} {M : ℕ} {h1 : #(L.filter term) = M} {h2 : #(L.filter fun s => ¬ term s) = M} (Del : Finset S) (hD : ∀ s ∈ Del, term s), (rest (sdel (h1 := h1) (h2 := h2) Del)).image (semb L term h1 h2) = L \ Del := by
    clear * - rest sdel semb semb_inl semb_inr semb_surj_f semb_surj_t
    intro S L term M h1 h2 Del hD
    ext s
    simp only [mem_image, rest, mem_sdiff, mem_univ, true_and, mem_map, sdel, mem_filter,
      Function.Embedding.inl_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases x with i | i
      · refine ⟨(semb_inl i).1, fun hd => hx ⟨i, hd, rfl⟩⟩
      · exact ⟨(semb_inr i).1, fun hd => (semb_inr i).2 (hD _ hd)⟩
    · rintro ⟨hs, hd⟩
      by_cases ht : term s
      · obtain ⟨i, rfl⟩ := semb_surj_t (h1 := h1) (h2 := h2) s hs ht
        refine ⟨Sum.inl i, ?_, rfl⟩
        rintro ⟨j, hj, he⟩
        rw [Sum.inl.inj he] at hj
        exact hd hj
      · obtain ⟨i, rfl⟩ := semb_surj_f (h1 := h1) (h2 := h2) s hs ht
        exact ⟨Sum.inr i, by simp, rfl⟩
  let tinv := fun {M : ℕ} (α : (Fin 8 → Equiv.Perm (Fin M))) => (fun j => (α j)⁻¹ : (Fin 8 → Equiv.Perm (Fin M)))
  have tinv_tinv : ∀ {M : ℕ} (α : (Fin 8 → Equiv.Perm (Fin M))), tinv (tinv α) = α := by
    clear * - tinv
    intro M α
    funext j; simp [tinv]
  let img := fun {M : ℕ} (α : (Fin 8 → Equiv.Perm (Fin M))) (X : Finset (Fin M)) => (univ.biUnion fun j => X.map (α j).toEmbedding : Finset (Fin M))
  have map_sub_img : ∀ {M : ℕ} (α : (Fin 8 → Equiv.Perm (Fin M))) (X : Finset (Fin M)) (j : Fin 8), X.map (α j).toEmbedding ⊆ img α X := by
    clear * - img
    intro M α X j
    exact fun _ hy => mem_biUnion.mpr ⟨j, mem_univ _, hy⟩
  let GoodPair := fun {M : ℕ} (α β : (Fin 8 → Equiv.Perm (Fin M))) => (∀ X : Finset (Fin M), 2 * #X ≤ #(img α X) ∨ M + #X ≤ #(img α X) + #(img β X) : Prop)
  let invsub := fun {M : ℕ} (S Y : Finset (Fin M)) => (univ.filter fun σ => S.map σ⁻¹.toEmbedding ⊆ Y : Finset (Equiv.Perm (Fin M)))
  let E1set := fun {M : ℕ} (X Y : Finset (Fin M)) => ((Fintype.piFinset fun _ => mapsub X Y) ×ˢ univ : Finset ((Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M))))
  let E2set := fun {M : ℕ} (X Z1 Z2 : Finset (Fin M)) => ((Fintype.piFinset fun _ => invsub Z1 Xᶜ) ×ˢ (Fintype.piFinset fun _ => invsub Z2 Xᶜ) : Finset ((Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M))))
  let badW := fun {M : ℕ} (X : Finset (Fin M)) => (
      if 10 * #X ≤ 3 * M then (powersetCard (2 * #X - 1) univ).biUnion (E1set X)
      else (antidiagonal (M - #X + 1)).biUnion fun q =>
        (powersetCard q.1 univ).biUnion fun Z1 => (powersetCard q.2 univ).biUnion fun Z2 =>
          E2set X Z1 Z2 : Finset ((Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M))))
  have card_fin : ∀ {M : ℕ} (U : Finset (Fin M)), #U ≤ M := by
    clear * -
    intro M U
    simpa using card_le_univ U
  have bad_sub : ∀ {M : ℕ}, univ.filter (fun ab : (Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M)) => ¬ GoodPair ab.1 ab.2) ⊆
      (univ.filter fun X : Finset (Fin M) => 1 ≤ #X).biUnion badW := by
    clear * - E1set E2set GoodPair badW card_fin img invsub map_sub_img mapsub
    intro M
    intro ab hab
    rw [mem_filter] at hab
    have hab := hab.2
    unfold GoodPair at hab
    push Not at hab
    obtain ⟨X, h1, h2⟩ := hab
    have hX : 1 ≤ #X := by
      rcases Nat.eq_zero_or_pos #X with h | h
      · rw [h] at h1; omega
      · exact h
    refine mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨mem_univ _, hX⟩, ?_⟩
    unfold badW
    split_ifs with hsmall
    ·
      have hM : 2 * #X - 1 ≤ #(univ : Finset (Fin M)) := by rw [card_univ, Fintype.card_fin]; omega
      obtain ⟨Y, hY1, -, hY3⟩ := exists_subsuperset_card_eq (subset_univ (img ab.1 X))
        (by omega) hM
      refine mem_biUnion.mpr ⟨Y, mem_powersetCard.mpr ⟨subset_univ _, hY3⟩, ?_⟩
      simp only [E1set, mem_product, Fintype.mem_piFinset, mem_univ, and_true]
      intro j
      simp only [mapsub, mem_filter, mem_univ, true_and]
      exact (map_sub_img _ _ j).trans hY1
    ·
      set L := img ab.1 X
      set R := img ab.2 X
      have hL := card_compl L
      have hR := card_compl R
      simp only [Fintype.card_fin] at hL hR
      have hLM := card_fin L
      have hRM := card_fin R
      set q1 := min #Lᶜ (M - #X + 1)
      have hq1 : q1 ≤ #Lᶜ := min_le_left _ _
      have hXM := card_fin X
      have hsum : M - #X + 1 ≤ #Lᶜ + #Rᶜ := by omega
      have hq2 : M - #X + 1 - q1 ≤ #Rᶜ := by
        simp only [q1, min_def]; split_ifs <;> omega
      obtain ⟨Z1, -, hZ1, hZ1c⟩ := exists_subsuperset_card_eq (empty_subset Lᶜ) (by simp) hq1
      obtain ⟨Z2, -, hZ2, hZ2c⟩ := exists_subsuperset_card_eq (empty_subset Rᶜ) (by simp) hq2
      refine mem_biUnion.mpr ⟨(q1, M - #X + 1 - q1), ?_, ?_⟩
      · rw [HasAntidiagonal.mem_antidiagonal]; simp only [q1, min_def]; split_ifs <;> omega
      refine mem_biUnion.mpr ⟨Z1, mem_powersetCard.mpr ⟨subset_univ _, hZ1c⟩, ?_⟩
      refine mem_biUnion.mpr ⟨Z2, mem_powersetCard.mpr ⟨subset_univ _, hZ2c⟩, ?_⟩
      simp only [E2set, mem_product, Fintype.mem_piFinset]
      have key : ∀ (α : (Fin 8 → Equiv.Perm (Fin M))) (Z : Finset (Fin M)), Z ⊆ (img α X)ᶜ → ∀ j,
          Z.map (α j)⁻¹.toEmbedding ⊆ Xᶜ := by
        intro α Z hZ j y hy
        obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
        rw [mem_compl]
        intro hx
        have : z ∈ img α X := map_sub_img α X j (mem_map.mpr ⟨_, hx, by simp⟩)
        exact (mem_compl.mp (hZ hz)) this
      refine ⟨fun j => ?_, fun j => ?_⟩
      · simp only [invsub, mem_filter, mem_univ, true_and]; exact key _ _ hZ1 j
      · simp only [invsub, mem_filter, mem_univ, true_and]; exact key _ _ hZ2 j
  have card_tup : ∀ {M : ℕ}, Fintype.card ((Fin 8 → Equiv.Perm (Fin M))) = (M.factorial) ^ 8 := by
    clear * -
    intro M
    simp [Fintype.card_perm]
  have card_mapsub_eq : ∀ {M : ℕ} (S Y : Finset (Fin M)), (#(mapsub S Y) : ℝ) = M.factorial * (((#Y).choose #S : ℝ) / M.choose #S) := by
    clear * - card_fin card_mapsub_mul mapsub
    intro M S Y
    have h := card_mapsub_mul S Y
    simp only [Fintype.card_fin] at h
    have hC : (0 : ℝ) < M.choose #S := by exact_mod_cast Nat.choose_pos (card_fin S)
    have hR : (#(mapsub S Y) : ℝ) * M.choose #S = (#Y).choose #S * M.factorial := by exact_mod_cast h
    rw [mul_div_assoc', eq_div_iff hC.ne', hR, mul_comm]
  have card_E1 : ∀ {M : ℕ} (X Y : Finset (Fin M)), (#(E1set X Y) : ℝ) = (M.factorial : ℝ) ^ 16 * (((#Y).choose #X : ℝ) / M.choose #X) ^ 8 := by
    clear * - E1set card_fin card_mapsub_eq card_tup
    intro M X Y
    simp only [E1set, card_product, Fintype.card_piFinset, prod_const, card_univ, card_tup,
      Fintype.card_fin]
    push_cast
    rw [card_mapsub_eq]
    ring
  have card_E2 : ∀ {M : ℕ} (X Z1 Z2 : Finset (Fin M)), (#(E2set X Z1 Z2) : ℝ) = (M.factorial : ℝ) ^ 16 *
      (((#Xᶜ).choose #Z1 : ℝ) / M.choose #Z1) ^ 8 * (((#Xᶜ).choose #Z2 : ℝ) / M.choose #Z2) ^ 8 := by
    clear * - E2set card_fin card_mapsub_eq card_mapsub_inv invsub
    intro M X Z1 Z2
    simp only [E2set, card_product, Fintype.card_piFinset, prod_const, card_univ,
      Fintype.card_fin, invsub, card_mapsub_inv]
    push_cast
    rw [card_mapsub_eq, card_mapsub_eq]
    ring
  let gt := fun (M t : ℕ) => (
      if 10 * t ≤ 3 * M then
        (M.choose (2 * t - 1) : ℝ) * (((2 * t - 1).choose t : ℝ) / M.choose t) ^ 8
      else ∑ q ∈ antidiagonal (M - t + 1), (M.choose q.1 : ℝ) * M.choose q.2 *
        (((M - t).choose q.1 : ℝ) / M.choose q.1) ^ 8 * (((M - t).choose q.2 : ℝ) / M.choose q.2) ^ 8 : ℝ)
  have gt_nonneg : ∀ (M t : ℕ), 0 ≤ gt M t := by
    clear * - gt
    intro M t
    dsimp only [gt]; split_ifs <;> positivity
  have card_badW : ∀ {M : ℕ} (X : Finset (Fin M)), (#(badW X) : ℝ) ≤ (M.factorial : ℝ) ^ 16 * gt M #X := by
    clear * - E1set E2set badW card_E1 card_E2 card_fin gt
    intro M X
    unfold badW gt
    split_ifs with hsmall
    · refine (Nat.cast_le.mpr card_biUnion_le).trans (le_of_eq ?_)
      push_cast
      have : ∀ Y ∈ powersetCard (2 * #X - 1) (univ : Finset (Fin M)), (#(E1set X Y) : ℝ) =
          (M.factorial : ℝ) ^ 16 * (((2 * #X - 1).choose #X : ℝ) / M.choose #X) ^ 8 := by
        intro Y hY; rw [card_E1, (mem_powersetCard.mp hY).2]
      rw [sum_congr rfl this, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · have hXc : #Xᶜ = M - #X := by rw [card_compl, Fintype.card_fin]
      refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
      push_cast
      rw [mul_sum]
      refine sum_le_sum fun q _ => ?_
      refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
      push_cast
      calc ∑ Z1 ∈ powersetCard q.1 (univ : Finset (Fin M)),
            (#((powersetCard q.2 univ).biUnion fun Z2 => E2set X Z1 Z2) : ℝ)
          ≤ ∑ Z1 ∈ powersetCard q.1 (univ : Finset (Fin M)),
              ∑ Z2 ∈ powersetCard q.2 (univ : Finset (Fin M)),
                (M.factorial : ℝ) ^ 16 * (((M - #X).choose q.1 : ℝ) / M.choose q.1) ^ 8 *
                  (((M - #X).choose q.2 : ℝ) / M.choose q.2) ^ 8 := by
            refine sum_le_sum fun Z1 hZ1 => (Nat.cast_le.mpr card_biUnion_le).trans ?_
            push_cast
            refine sum_le_sum fun Z2 hZ2 => le_of_eq ?_
            rw [card_E2, (mem_powersetCard.mp hZ1).2, (mem_powersetCard.mp hZ2).2, hXc]
        _ = _ := by
            rw [sum_const, sum_const, card_powersetCard, card_powersetCard, card_univ,
              Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
            ring
  have exp_one_le : exp 1 ≤ 2.7182818286 := by
    clear * -
    exact exp_one_lt_d9.le
  have exp_one_ge : 2.7182818283 ≤ exp 1 := by
    clear * -
    exact exp_one_gt_d9.le
  have exp_920 : exp (9 / 20) ≤ 15687 / 10000 := by
    clear * -
    have h := exp_bound' (x := 9 / 20) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have exp_1720 : exp (17 / 20) ≤ 23398 / 10000 := by
    clear * -
    have h := exp_bound' (x := 17 / 20) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have exp_78 : exp (7 / 8) ≤ 23991 / 10000 := by
    clear * -
    have h := exp_bound' (x := 7 / 8) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have exp_52 : 10 ≤ exp (5 / 2) := by
    clear * - exp_one_ge
    have h1 := exp_one_ge
    have h2 := add_one_le_exp (1 / 2 : ℝ)
    rw [show (5 / 2 : ℝ) = 1 + 1 + 1 / 2 by norm_num, exp_add, exp_add]
    have h3 : (0 : ℝ) ≤ exp 1 := (exp_pos 1).le
    nlinarith [mul_le_mul h1 h1 (by norm_num) h3]
  have exp_3 : exp 3 ≤ 201 / 10 := by
    clear * - exp_one_le
    have h1 := exp_one_le
    have h0 : (0 : ℝ) ≤ exp 1 := (exp_pos 1).le
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, exp_add, exp_add]
    have h2 : exp 1 * exp 1 ≤ 2.7182818286 * 2.7182818286 := mul_le_mul h1 h1 h0 (by norm_num)
    have h3 : exp 1 * exp 1 * exp 1 ≤ 2.7182818286 * 2.7182818286 * 2.7182818286 :=
      mul_le_mul h2 h1 h0 (by norm_num)
    linarith
  have small_bound : ∀ (M t : ℕ) (hM : 12 ≤ M) (ht : 1 ≤ t) (hs : 10 * t ≤ 3 * M), (M.choose t : ℝ) * ((M.choose (2 * t - 1) : ℝ) *
      (((2 * t - 1).choose t : ℝ) / M.choose t) ^ 8) ≤ 6 / 100 * (7 / 10) ^ t := by
    clear * - choose_mul_pow_le choose_ratio_le exp_52 exp_920 exp_one_le one_sub_pow_le
    intro M t hM ht hs
    set m := 2 * t - 1 with hm
    have hm1 : 1 ≤ m := by omega
    have hmM : m ≤ M := by omega
    have h8 : 8 * t = m + (6 * t + 1) := by omega
    have hMR : (12 : ℝ) ≤ M := by exact_mod_cast hM
    have hM0 : (0 : ℝ) < M := by linarith
    have hT : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hmR : (m : ℝ) = 2 * t - 1 := by rw [hm, Nat.cast_sub (by omega)]; push_cast; ring
    have hm0 : (0 : ℝ) < m := by rw [hmR]; linarith
    set x : ℝ := (t : ℝ) / M with hx
    have hx0 : 0 < x := by positivity
    have hx3 : x ≤ 3 / 10 := by
      rw [hx, div_le_iff₀ hM0]
      have : (10 * t : ℝ) ≤ 3 * M := by exact_mod_cast hs
      linarith
    have c1 : (M.choose t : ℝ) ≤ (1 / x) ^ t * exp (t - (t : ℝ) * (t - 1) / (2 * M)) := by
      have h := choose_mul_pow_le M t (by omega)
      have hTt : (0 : ℝ) < (t : ℝ) ^ t := by positivity
      rw [show (1 / x) ^ t = (M : ℝ) ^ t / (t : ℝ) ^ t by rw [hx, one_div_div, div_pow],
        div_mul_eq_mul_div, le_div_iff₀ hTt]
      exact h
    have c2 : (M.choose m : ℝ) * ((m : ℝ) / M) ^ m ≤ exp (m - (m : ℝ) * (m - 1) / (2 * M)) := by
      have h := choose_mul_pow_le M m (by omega)
      have hMm : (0 : ℝ) < (M : ℝ) ^ m := by positivity
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ hMm]
      linarith [h]
    have c3 : ((m.choose t : ℝ) / M.choose t) ^ 8 ≤
        ((m : ℝ) / M) ^ (8 * t) * exp (-(4 * (1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1)))) := by
      have h := choose_ratio_le m M t hm1 hmM
      have h0 : (0 : ℝ) ≤ (m.choose t : ℝ) / M.choose t := by positivity
      calc ((m.choose t : ℝ) / M.choose t) ^ 8
          ≤ (((m : ℝ) / M) ^ t * exp (-((1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1) / 2)))) ^ 8 :=
            pow_le_pow_left₀ h0 h 8
        _ = _ := by
            rw [mul_pow, ← pow_mul, mul_comm t 8, ← exp_nat_mul]
            congr 2
            push_cast
            try ring
    have c4 : ((m : ℝ) / M) ^ (6 * t + 1) ≤
        (2 * x) ^ (6 * t + 1) * exp (-(((6 * t + 1 : ℕ) : ℝ) * (1 / (2 * t)))) := by
      have e : (m : ℝ) / M = 2 * x * (1 - 1 / (2 * t)) := by
        rw [hmR, hx]; field_simp
        try ring
      rw [e, mul_pow]
      refine mul_le_mul_of_nonneg_left (one_sub_pow_le _ ?_ _) (by positivity)
      rw [div_le_one (by positivity)]; linarith
    have key : (M.choose t : ℝ) * ((M.choose m : ℝ) * ((m.choose t : ℝ) / M.choose t) ^ 8) ≤
        (1 / x) ^ t * exp (t - (t : ℝ) * (t - 1) / (2 * M)) *
          (exp (m - (m : ℝ) * (m - 1) / (2 * M)) *
            ((2 * x) ^ (6 * t + 1) * exp (-(((6 * t + 1 : ℕ) : ℝ) * (1 / (2 * t))))) *
            exp (-(4 * (1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1))))) := by
      have hB : (M.choose m : ℝ) * ((m.choose t : ℝ) / M.choose t) ^ 8 ≤
          exp (m - (m : ℝ) * (m - 1) / (2 * M)) *
            ((2 * x) ^ (6 * t + 1) * exp (-(((6 * t + 1 : ℕ) : ℝ) * (1 / (2 * t))))) *
            exp (-(4 * (1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1)))) := by
        calc (M.choose m : ℝ) * ((m.choose t : ℝ) / M.choose t) ^ 8
            ≤ (M.choose m : ℝ) * (((m : ℝ) / M) ^ (8 * t) *
                exp (-(4 * (1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1))))) :=
              mul_le_mul_of_nonneg_left c3 (by positivity)
          _ = ((M.choose m : ℝ) * ((m : ℝ) / M) ^ m) * ((m : ℝ) / M) ^ (6 * t + 1) *
                exp (-(4 * (1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1)))) := by
              rw [h8, pow_add]; ring
          _ ≤ _ := by gcongr
      exact mul_le_mul c1 hB (by positivity) (by positivity)
    have hexp : (t - (t : ℝ) * (t - 1) / (2 * M)) + (m - (m : ℝ) * (m - 1) / (2 * M)) +
        (-(((6 * t + 1 : ℕ) : ℝ) * (1 / (2 * t)))) +
        (-(4 * (1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1)))) ≤ t * (1 + 3 / 2 * x) - 5 / 2 := by
      have e1 : 4 * (1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1)) =
          m - 1 / m - 4 * (t : ℝ) * (t - 1) / M := by
        rw [hmR]; field_simp; ring
      have e2 : ((6 * t + 1 : ℕ) : ℝ) * (1 / (2 * t)) = 3 + 1 / (2 * t) := by
        push_cast; field_simp; ring
      have e3 : (t : ℝ) * (1 + 3 / 2 * x) - ((t : ℝ) - (t : ℝ) * (t - 1) / (2 * M) -
          (m : ℝ) * (m - 1) / (2 * M) + 4 * (t : ℝ) * (t - 1) / M) = ((t : ℝ) + 2) / (2 * M) := by
        rw [hmR, hx]; field_simp; ring
      have e4 : 1 / (m : ℝ) - 1 / (2 * t) ≤ 1 / 2 := by
        rw [hmR, div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by nlinarith) (by norm_num)]
        nlinarith
      have e5 : 0 ≤ ((t : ℝ) + 2) / (2 * M) := by positivity
      rw [e1, e2]; linarith
    have hpow : (1 / x) ^ t * (2 * x) ^ (6 * t + 1) = 2 * x * (2 ^ 6 * x ^ 5) ^ t := by
      rw [pow_succ, pow_mul, ← mul_assoc, ← mul_pow,
        show 1 / x * (2 * x) ^ 6 = 2 ^ 6 * x ^ 5 by field_simp]
      ring
    have hb : 2 ^ 6 * x ^ 5 * exp (1 + 3 / 2 * x) ≤ 7 / 10 := by
      calc 2 ^ 6 * x ^ 5 * exp (1 + 3 / 2 * x) ≤ 2 ^ 6 * (3 / 10) ^ 5 * exp (1 + 3 / 2 * (3 / 10)) := by
            gcongr
        _ = 2 ^ 6 * (3 / 10) ^ 5 * (exp 1 * exp (9 / 20)) := by rw [← exp_add]; norm_num
        _ ≤ 2 ^ 6 * (3 / 10) ^ 5 * (2.7182818286 * (15687 / 10000)) := by
            gcongr
        _ ≤ 7 / 10 := by norm_num
    have ha : 2 * x * exp (-(5 / 2)) ≤ 6 / 100 := by
      have h1 : exp (-(5 / 2)) ≤ 1 / 10 := by
        rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]
        linarith [exp_52]
      have h2 : 0 ≤ exp (-(5 / 2) : ℝ) := (exp_pos _).le
      nlinarith
    calc _ ≤ _ := key
      _ = 2 * x * (2 ^ 6 * x ^ 5) ^ t * exp ((t - (t : ℝ) * (t - 1) / (2 * M)) +
            (m - (m : ℝ) * (m - 1) / (2 * M)) + (-(((6 * t + 1 : ℕ) : ℝ) * (1 / (2 * t)))) +
            (-(4 * (1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1))))) := by
          rw [exp_add, exp_add, exp_add, ← hpow]; ring
      _ ≤ 2 * x * (2 ^ 6 * x ^ 5) ^ t * exp (t * (1 + 3 / 2 * x) - 5 / 2) := by gcongr
      _ = (2 * x * exp (-(5 / 2))) * (2 ^ 6 * x ^ 5 * exp (1 + 3 / 2 * x)) ^ t := by
          rw [show (t : ℝ) * (1 + 3 / 2 * x) - 5 / 2 = t * (1 + 3 / 2 * x) + -(5 / 2) by ring,
            exp_add, mul_pow, exp_nat_mul]
          ring
      _ ≤ 6 / 100 * (7 / 10) ^ t :=
          mul_le_mul ha (pow_le_pow_left₀ (by positivity) hb t) (by positivity) (by norm_num)
  have large_bound : ∀ (M u : ℕ) (hM : 12 ≤ M) (hu1 : 1 ≤ u) (hu : 10 * u < 7 * M), (M.choose u : ℝ) * ∑ q ∈ antidiagonal (u + 1), (M.choose q.1 : ℝ) * M.choose q.2 *
      ((u.choose q.1 : ℝ) / M.choose q.1) ^ 8 * ((u.choose q.2 : ℝ) / M.choose q.2) ^ 8 ≤
    2 * ((u : ℝ) / M) ^ 7 * exp ((u : ℝ) / M / 4 + 2 / u) *
      (2 * ((u : ℝ) / M) ^ 6 * exp (5 / 4 * ((u : ℝ) / M))) ^ u := by
    clear * - choose_mul_pow_le choose_ratio_le one_sub_pow_le
    intro M u hM hu1 hu
    have huM : u ≤ M := by omega
    have hMR : (12 : ℝ) ≤ M := by exact_mod_cast hM
    have hM0 : (0 : ℝ) < M := by linarith
    have hU : (1 : ℝ) ≤ u := by exact_mod_cast hu1
    have hU0 : (0 : ℝ) < u := by linarith
    have hUM : (u : ℝ) ≤ M := by exact_mod_cast huM
    set y : ℝ := (u : ℝ) / M with hy
    have hy0 : 0 < y := by positivity
    have hd : 0 ≤ 1 / (u : ℝ) - 1 / M := by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le hU0 hUM
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = y ^ (8 * (u + 1)) * exp (-(2 * (1 / (u : ℝ) - 1 / M) * ((u : ℝ) ^ 2 - 1))) :=
      ⟨_, rfl⟩
    have hf : ∀ q ∈ antidiagonal (u + 1), ((u.choose q.1 : ℝ) / M.choose q.1) ^ 8 *
        ((u.choose q.2 : ℝ) / M.choose q.2) ^ 8 ≤ K := by
      intro q hq
      rw [HasAntidiagonal.mem_antidiagonal] at hq
      have h1 := choose_ratio_le u M q.1 hu1 huM
      have h2 := choose_ratio_le u M q.2 hu1 huM
      have hq' : (q.1 : ℝ) + q.2 = u + 1 := by exact_mod_cast hq
      have hS : (u : ℝ) ^ 2 - 1 ≤ 2 * ((q.1 : ℝ) * (q.1 - 1) + (q.2 : ℝ) * (q.2 - 1)) := by
        nlinarith [sq_nonneg ((q.1 : ℝ) - q.2)]
      calc ((u.choose q.1 : ℝ) / M.choose q.1) ^ 8 * ((u.choose q.2 : ℝ) / M.choose q.2) ^ 8
          ≤ (y ^ q.1 * exp (-((1 / (u : ℝ) - 1 / M) * ((q.1 : ℝ) * (q.1 - 1) / 2)))) ^ 8 *
            (y ^ q.2 * exp (-((1 / (u : ℝ) - 1 / M) * ((q.2 : ℝ) * (q.2 - 1) / 2)))) ^ 8 := by
            gcongr
        _ = y ^ (8 * (u + 1)) * exp (-(4 * (1 / (u : ℝ) - 1 / M) *
              ((q.1 : ℝ) * (q.1 - 1) + (q.2 : ℝ) * (q.2 - 1)))) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← exp_nat_mul, ← exp_nat_mul, ← hq,
              show 8 * (q.1 + q.2) = q.1 * 8 + q.2 * 8 by ring, pow_add,
              show -(4 * (1 / (u : ℝ) - 1 / M) * ((q.1 : ℝ) * (q.1 - 1) + (q.2 : ℝ) * (q.2 - 1))) =
                ((8 : ℕ) : ℝ) * -((1 / (u : ℝ) - 1 / M) * ((q.1 : ℝ) * (q.1 - 1) / 2)) +
                ((8 : ℕ) : ℝ) * -((1 / (u : ℝ) - 1 / M) * ((q.2 : ℝ) * (q.2 - 1) / 2)) by push_cast; ring,
              exp_add]
            ring
        _ ≤ K := by
            rw [hK]
            refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
            nlinarith [mul_le_mul_of_nonneg_left hS hd]
    have hsum : ∑ q ∈ antidiagonal (u + 1), (M.choose q.1 : ℝ) * M.choose q.2 *
        ((u.choose q.1 : ℝ) / M.choose q.1) ^ 8 * ((u.choose q.2 : ℝ) / M.choose q.2) ^ 8 ≤
        ((2 * M).choose (u + 1) : ℝ) * K := by
      calc _ ≤ ∑ q ∈ antidiagonal (u + 1), (M.choose q.1 : ℝ) * M.choose q.2 * K := by
            refine sum_le_sum fun q hq => ?_
            rw [mul_assoc _ (((u.choose q.1 : ℝ) / M.choose q.1) ^ 8)]
            exact mul_le_mul_of_nonneg_left (hf q hq) (by positivity)
        _ = ((2 * M).choose (u + 1) : ℝ) * K := by
            rw [← sum_mul, two_mul, Nat.add_choose_eq]; push_cast; ring
    have b1 : (M.choose u : ℝ) ≤ (1 / y) ^ u * exp (u - (u : ℝ) * (u - 1) / (2 * M)) := by
      have h := choose_mul_pow_le M u (by omega)
      have hUu : (0 : ℝ) < (u : ℝ) ^ u := by positivity
      rw [show (1 / y) ^ u = (M : ℝ) ^ u / (u : ℝ) ^ u by rw [hy, one_div_div, div_pow],
        div_mul_eq_mul_div, le_div_iff₀ hUu]
      exact h
    have b2 : ((2 * M).choose (u + 1) : ℝ) ≤
        2 ^ (u + 1) * (1 / y) ^ (u + 1) * exp (u - ((u : ℝ) + 1) * u / (4 * M)) := by
      have h := choose_mul_pow_le (2 * M) (u + 1) (by omega)
      push_cast at h
      have hU1 : (0 : ℝ) < ((u : ℝ) + 1) ^ (u + 1) := by positivity
      have hr : (u : ℝ) ^ (u + 1) ≤ exp (-1) * ((u : ℝ) + 1) ^ (u + 1) := by
        have h3 := one_sub_pow_le (1 / ((u : ℝ) + 1)) (by rw [div_le_one (by positivity)]; linarith) (u + 1)
        have e1 : 1 - 1 / ((u : ℝ) + 1) = u / (u + 1) := by field_simp; ring
        have e2 : -(((u + 1 : ℕ) : ℝ) * (1 / ((u : ℝ) + 1))) = -1 := by push_cast; field_simp
        rw [e1, e2, div_pow, div_le_iff₀ hU1] at h3
        linarith
      rw [← mul_le_mul_iff_of_pos_right hU1]
      calc ((2 * M).choose (u + 1) : ℝ) * ((u : ℝ) + 1) ^ (u + 1)
          ≤ (2 * (M : ℝ)) ^ (u + 1) * exp ((u : ℝ) + 1 - ((u : ℝ) + 1) * ((u : ℝ) + 1 - 1) / (2 * (2 * M))) := h
        _ = 2 ^ (u + 1) * (1 / y) ^ (u + 1) * (u : ℝ) ^ (u + 1) * (exp 1 *
              exp (u - ((u : ℝ) + 1) * u / (4 * M))) := by
            rw [← exp_add, show (1 : ℝ) + (u - ((u : ℝ) + 1) * u / (4 * M)) =
              (u : ℝ) + 1 - ((u : ℝ) + 1) * ((u : ℝ) + 1 - 1) / (2 * (2 * M)) by ring, hy,
              one_div_div, div_pow, mul_pow]
            field_simp
        _ ≤ 2 ^ (u + 1) * (1 / y) ^ (u + 1) * (exp (-1) * ((u : ℝ) + 1) ^ (u + 1)) * (exp 1 *
              exp (u - ((u : ℝ) + 1) * u / (4 * M))) := by gcongr
        _ = _ := by
            rw [show exp (-1) = (exp 1)⁻¹ from exp_neg 1]
            field_simp
    have hK0 : 0 ≤ K := by rw [hK]; positivity
    have hy' : y ≠ 0 := hy0.ne'
    have hpow : (1 / y) ^ u * (2 ^ (u + 1) * (1 / y) ^ (u + 1)) * y ^ (8 * (u + 1)) =
        2 * y ^ 7 * (2 * y ^ 6) ^ u := by
      rw [one_div_pow, one_div_pow]
      field_simp
      ring
    have hexp : ((u : ℝ) - (u : ℝ) * (u - 1) / (2 * M)) + ((u : ℝ) - ((u : ℝ) + 1) * u / (4 * M)) +
        (-(2 * (1 / (u : ℝ) - 1 / M) * ((u : ℝ) ^ 2 - 1))) ≤ y / 4 + 2 / u + u * (5 / 4 * y) := by
      have e : y / 4 + 2 / u + u * (5 / 4 * y) - (((u : ℝ) - (u : ℝ) * (u - 1) / (2 * M)) +
          ((u : ℝ) - ((u : ℝ) + 1) * u / (4 * M)) + (-(2 * (1 / (u : ℝ) - 1 / M) * ((u : ℝ) ^ 2 - 1)))) =
          2 / M := by
        rw [hy]; field_simp; ring
      have : 0 ≤ 2 / (M : ℝ) := by positivity
      linarith
    calc (M.choose u : ℝ) * ∑ q ∈ antidiagonal (u + 1), (M.choose q.1 : ℝ) * M.choose q.2 *
          ((u.choose q.1 : ℝ) / M.choose q.1) ^ 8 * ((u.choose q.2 : ℝ) / M.choose q.2) ^ 8
        ≤ ((1 / y) ^ u * exp (u - (u : ℝ) * (u - 1) / (2 * M))) *
            ((2 ^ (u + 1) * (1 / y) ^ (u + 1) * exp (u - ((u : ℝ) + 1) * u / (4 * M))) * K) :=
          mul_le_mul b1 (hsum.trans (mul_le_mul_of_nonneg_right b2 hK0))
            (sum_nonneg fun q _ => by positivity) (by positivity)
      _ = ((1 / y) ^ u * (2 ^ (u + 1) * (1 / y) ^ (u + 1)) * y ^ (8 * (u + 1))) *
            (exp ((u : ℝ) - (u : ℝ) * (u - 1) / (2 * M)) *
              exp ((u : ℝ) - ((u : ℝ) + 1) * u / (4 * M)) *
              exp (-(2 * (1 / (u : ℝ) - 1 / M) * ((u : ℝ) ^ 2 - 1)))) := by
          rw [hK]; ring
      _ = 2 * y ^ 7 * (2 * y ^ 6) ^ u * exp (((u : ℝ) - (u : ℝ) * (u - 1) / (2 * M)) +
            ((u : ℝ) - ((u : ℝ) + 1) * u / (4 * M)) +
            (-(2 * (1 / (u : ℝ) - 1 / M) * ((u : ℝ) ^ 2 - 1)))) := by
          rw [hpow, ← exp_add, ← exp_add]
      _ ≤ 2 * y ^ 7 * (2 * y ^ 6) ^ u * exp (y / 4 + 2 / u + u * (5 / 4 * y)) := by gcongr
      _ = _ := by
          rw [exp_add, mul_pow, mul_pow, ← exp_nat_mul]; ring
  let fA := fun (t : ℕ) => (6 / 100 * (7 / 10) ^ t : ℝ)
  let fB := fun (u : ℕ) => (if u ≤ 2 then 1 / 1000 else 39 / 100 * (57 / 100) ^ u : ℝ)
  have fA_nonneg : ∀ (t : ℕ), 0 ≤ fA t := by
    clear * - fA
    intro t
    dsimp only [fA]; positivity
  have fB_nonneg : ∀ (u : ℕ), 0 ≤ fB u := by
    clear * - fB
    intro u
    dsimp only [fB]; split_ifs <;> positivity
  have large_num : ∀ (M u : ℕ) (hM : 12 ≤ M) (hu1 : 1 ≤ u) (hu : 10 * u < 7 * M), 2 * ((u : ℝ) / M) ^ 7 * exp ((u : ℝ) / M / 4 + 2 / u) *
      (2 * ((u : ℝ) / M) ^ 6 * exp (5 / 4 * ((u : ℝ) / M))) ^ u ≤ fB u := by
    clear * - exp_1720 exp_3 exp_78 exp_one_le fB
    intro M u hM hu1 hu
    have hMR : (12 : ℝ) ≤ M := by exact_mod_cast hM
    have hM0 : (0 : ℝ) < M := by linarith
    have hU : (1 : ℝ) ≤ u := by exact_mod_cast hu1
    set y : ℝ := (u : ℝ) / M with hy
    have hy0 : 0 < y := by positivity
    have hy7 : y ≤ 7 / 10 := by
      rw [hy, div_le_iff₀ hM0]
      have : (10 * u : ℝ) < 7 * M := by exact_mod_cast hu
      linarith
    unfold fB
    split_ifs with h2
    · have hy6 : y ≤ 1 / 6 := by
        rw [hy, div_le_iff₀ hM0]
        have : (u : ℝ) ≤ 2 := by exact_mod_cast h2
        linarith
      have hbase : 2 * y ^ 6 * exp (5 / 4 * y) ≤ 1 := by
        calc 2 * y ^ 6 * exp (5 / 4 * y) ≤ 2 * (1 / 6) ^ 6 * exp 1 := by
              gcongr; linarith
          _ ≤ 2 * (1 / 6) ^ 6 * 2.7182818286 := by gcongr
          _ ≤ 1 := by norm_num
      have hpre : 2 * y ^ 7 * exp (y / 4 + 2 / u) ≤ 1 / 1000 := by
        have h2u : 2 / (u : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
        calc 2 * y ^ 7 * exp (y / 4 + 2 / u) ≤ 2 * (1 / 6) ^ 7 * exp 3 := by
              gcongr; linarith
          _ ≤ 2 * (1 / 6) ^ 7 * (201 / 10) := by gcongr
          _ ≤ 1 / 1000 := by norm_num
      calc 2 * y ^ 7 * exp (y / 4 + 2 / u) * (2 * y ^ 6 * exp (5 / 4 * y)) ^ u ≤ 1 / 1000 * 1 ^ u :=
            mul_le_mul hpre (pow_le_pow_left₀ (by positivity) hbase u) (by positivity) (by norm_num)
        _ = 1 / 1000 := by simp
    · have hu3 : (3 : ℝ) ≤ u := by
        have : 3 ≤ u := by omega
        exact_mod_cast this
      have hbase : 2 * y ^ 6 * exp (5 / 4 * y) ≤ 57 / 100 := by
        calc 2 * y ^ 6 * exp (5 / 4 * y) ≤ 2 * (7 / 10) ^ 6 * exp (7 / 8) := by
              gcongr; linarith
          _ ≤ 2 * (7 / 10) ^ 6 * (23991 / 10000) := by gcongr
          _ ≤ 57 / 100 := by norm_num
      have hpre : 2 * y ^ 7 * exp (y / 4 + 2 / u) ≤ 39 / 100 := by
        have h2u : 2 / (u : ℝ) ≤ 2 / 3 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        calc 2 * y ^ 7 * exp (y / 4 + 2 / u) ≤ 2 * (7 / 10) ^ 7 * exp (17 / 20) := by
              gcongr; linarith
          _ ≤ 2 * (7 / 10) ^ 7 * (23398 / 10000) := by gcongr
          _ ≤ 39 / 100 := by norm_num
      exact mul_le_mul hpre (pow_le_pow_left₀ (by positivity) hbase u) (by positivity) (by norm_num)
  have geom_le : ∀ (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) (n : ℕ), ∑ i ∈ range n, q ^ i ≤ 1 / (1 - q) := by
    clear * -
    intro q h0 h1 n
    rw [geom_sum_eq h1.ne n]
    have e : (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) := by
      rw [div_eq_div_iff (by linarith) (by linarith)]; ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg h0 n]) (by linarith)
  have sum_bound : ∀ (M : ℕ), ∑ t ∈ Icc 1 M, (fA t + fB (M - t)) ≤ 38 / 100 := by
    clear * - fA fB fB_nonneg geom_le
    intro M
    rw [sum_add_distrib]
    have hA : ∑ t ∈ Icc 1 M, fA t ≤ 6 / 100 * (10 / 3) := by
      dsimp only [fA]
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc ∑ t ∈ Icc 1 M, (7 / 10 : ℝ) ^ t ≤ ∑ t ∈ range (M + 1), (7 / 10 : ℝ) ^ t := by
            refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => by positivity
            simp only [mem_Icc] at hx; simp only [mem_range]; omega
        _ ≤ 1 / (1 - 7 / 10) := geom_le _ (by norm_num) (by norm_num) _
        _ = 10 / 3 := by norm_num
    have hB : ∑ t ∈ Icc 1 M, fB (M - t) ≤ 3 / 1000 + 39 / 100 * (57 / 100) ^ 3 * (100 / 43) := by
      have hinj : ∀ x ∈ Icc 1 M, ∀ y ∈ Icc 1 M, M - x = M - y → x = y := by
        intro x hx y hy h; simp only [mem_Icc] at hx hy; omega
      rw [← sum_image (f := fB) hinj]
      calc ∑ i ∈ (Icc 1 M).image (fun t => M - t), fB i ≤ ∑ i ∈ range (3 + M), fB i := by
            refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun i _ _ => fB_nonneg i
            obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
            simp only [mem_Icc] at ht; simp only [mem_range]; omega
        _ = ∑ i ∈ range 3, fB i + ∑ i ∈ range M, fB (3 + i) := sum_range_add _ _ _
        _ ≤ 3 / 1000 + 39 / 100 * (57 / 100) ^ 3 * (100 / 43) := by
            have h1 : ∑ i ∈ range 3, fB i = 3 / 1000 := by
              simp [Finset.sum_range_succ, fB]; norm_num
            have h2 : ∑ i ∈ range M, fB (3 + i) ≤ 39 / 100 * (57 / 100) ^ 3 * (100 / 43) := by
              have e : ∀ i ∈ range M, fB (3 + i) = 39 / 100 * (57 / 100) ^ 3 * (57 / 100 : ℝ) ^ i := by
                intro i _
                dsimp only [fB]
                rw [if_neg (by omega), pow_add]; ring
              rw [sum_congr rfl e, ← mul_sum]
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              calc ∑ i ∈ range M, (57 / 100 : ℝ) ^ i ≤ 1 / (1 - 57 / 100) :=
                    geom_le _ (by norm_num) (by norm_num) _
                _ = 100 / 43 := by norm_num
            rw [h1]; linarith
    calc ∑ t ∈ Icc 1 M, fA t + ∑ t ∈ Icc 1 M, fB (M - t)
        ≤ 6 / 100 * (10 / 3) + (3 / 1000 + 39 / 100 * (57 / 100) ^ 3 * (100 / 43)) := add_le_add hA hB
      _ ≤ 38 / 100 := by norm_num
  have term_bound : ∀ {M : ℕ} (hM : 12 ≤ M) (t : ℕ) (ht : t ∈ Icc 1 M), (M.choose t : ℝ) * gt M t ≤ fA t + fB (M - t) := by
    clear * - fA fA_nonneg fB fB_nonneg gt large_bound large_num small_bound
    intro M hM t ht
    simp only [mem_Icc] at ht
    have hA0 := fA_nonneg t
    have hB0 := fB_nonneg (M - t)
    unfold gt
    split_ifs with hs
    · have := small_bound M t hM ht.1 hs
      dsimp only [fA]; linarith
    · rcases Nat.eq_zero_or_pos (M - t) with hu0 | hu0
      ·
        rw [hu0]
        have : ∑ q ∈ antidiagonal (0 + 1), (M.choose q.1 : ℝ) * M.choose q.2 *
            (((0 : ℕ).choose q.1 : ℝ) / M.choose q.1) ^ 8 *
            (((0 : ℕ).choose q.2 : ℝ) / M.choose q.2) ^ 8 = 0 := by
          simp [Finset.Nat.antidiagonal_succ]
        have h0 := fB_nonneg 0
        rw [this, mul_zero]; linarith
      · have hl := large_bound M (M - t) hM hu0 (by omega)
        have hn := large_num M (M - t) hM hu0 (by omega)
        rw [Nat.choose_symm ht.2] at hl
        linarith
  have card_badPair : ∀ {M : ℕ} (hM : 12 ≤ M), 2 * #(univ.filter fun ab : (Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M)) => ¬ GoodPair ab.1 ab.2) < (M.factorial) ^ 16 := by
    clear * - GoodPair bad_sub card_badW card_fin gt gt_nonneg sum_bound term_bound
    intro M hM
    set Xs := univ.filter fun X : Finset (Fin M) => 1 ≤ #X
    set F : ℝ := (M.factorial : ℝ) ^ 16
    have hF : 0 < F := by positivity
    have h1 : (#(univ.filter fun ab : (Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M)) => ¬ GoodPair ab.1 ab.2) : ℝ) ≤
        ∑ X ∈ Xs, F * gt M #X := by
      have := (card_le_card (bad_sub (M := M))).trans card_biUnion_le
      refine (Nat.cast_le.mpr this).trans ?_
      push_cast
      exact sum_le_sum fun X _ => card_badW X
    have hmaps : Set.MapsTo (fun X : Finset (Fin M) => #X) ↑Xs ↑(Icc 1 M) := by
      intro X hX
      simp only [Xs, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hX
      simp only [coe_Icc, Set.mem_Icc]; exact ⟨hX, card_fin X⟩
    have h2 : ∑ X ∈ Xs, F * gt M #X ≤ ∑ t ∈ Icc 1 M, F * ((M.choose t : ℝ) * gt M t) := by
      rw [← sum_fiberwise_of_maps_to hmaps]
      refine sum_le_sum fun t ht => ?_
      have hfib : ∀ X ∈ Xs.filter (fun X => #X = t), F * gt M #X = F * gt M t := by
        intro X hX; rw [(mem_filter.mp hX).2]
      rw [sum_congr rfl hfib, sum_const, nsmul_eq_mul]
      have hc : #(Xs.filter fun X => #X = t) ≤ M.choose t := by
        calc #(Xs.filter fun X => #X = t) ≤ #(powersetCard t (univ : Finset (Fin M))) := by
              refine card_le_card fun X hX => ?_
              exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hX).2⟩
          _ = M.choose t := by rw [card_powersetCard, card_univ, Fintype.card_fin]
      have hcR : (#(Xs.filter fun X => #X = t) : ℝ) ≤ M.choose t := by exact_mod_cast hc
      have := gt_nonneg M t
      calc (#(Xs.filter fun X => #X = t) : ℝ) * (F * gt M t) ≤ (M.choose t : ℝ) * (F * gt M t) :=
            mul_le_mul_of_nonneg_right hcR (by positivity)
        _ = F * ((M.choose t : ℝ) * gt M t) := by ring
    have h3 : ∑ t ∈ Icc 1 M, F * ((M.choose t : ℝ) * gt M t) ≤ F * (38 / 100) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hF.le
      exact (sum_le_sum fun t ht => term_bound hM t ht).trans (sum_bound M)
    have h4 : (2 * #(univ.filter fun ab : (Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M)) => ¬ GoodPair ab.1 ab.2) : ℝ) <
        ((M.factorial ^ 16 : ℕ) : ℝ) := by
      push_cast
      have := h1.trans (h2.trans h3)
      change _ < F
      linarith
    exact_mod_cast h4
  let GoodTrip := fun {M : ℕ} (w : ((Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M)))) => (GoodPair w.1 (tinv w.2.2) ∧ GoodPair w.2.1 w.2.2 : Prop)
  have exists_goodTrip : ∀ {M : ℕ} (hM : 12 ≤ M), ∃ w : ((Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M))), GoodTrip w := by
    clear * - GoodPair GoodTrip card_badPair card_tup exists_not_of_card_lt tinv tinv_tinv
    intro M hM
    set bad := univ.filter fun ab : (Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M)) => ¬ GoodPair ab.1 ab.2
    have hb := card_badPair hM
    set A := univ.filter fun w : ((Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M))) => ¬ GoodPair w.1 (tinv w.2.2)
    set B := univ.filter fun w : ((Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M))) => ¬ GoodPair w.2.1 w.2.2
    have hB : B = (univ : Finset ((Fin 8 → Equiv.Perm (Fin M)))) ×ˢ bad := by
      ext w; simp [B, bad]
    have hA : A ⊆ (bad ×ˢ (univ : Finset ((Fin 8 → Equiv.Perm (Fin M))))).image
        (fun v : ((Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M))) × (Fin 8 → Equiv.Perm (Fin M)) => (v.1.1, v.2, tinv v.1.2)) := by
      intro w hw
      simp only [A, mem_filter, mem_univ, true_and] at hw
      refine mem_image.mpr ⟨((w.1, tinv w.2.2), w.2.1), ?_, ?_⟩
      · simp [bad, hw]
      · simp [tinv_tinv]
    have hcA : #A ≤ #bad * (M.factorial) ^ 8 := by
      refine (card_le_card hA).trans (card_image_le.trans (le_of_eq ?_))
      rw [card_product, card_univ, card_tup]
    have hcB : #B = (M.factorial) ^ 8 * #bad := by
      rw [hB, card_product, card_univ, card_tup]
    have hsub : univ.filter (fun w : ((Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M))) => ¬ GoodTrip w) ⊆ A ∪ B := by
      intro w hw
      simp only [mem_filter, mem_univ, true_and, GoodTrip, not_and_or] at hw
      rcases hw with h | h
      · exact mem_union_left _ (by simp [A, h])
      · exact mem_union_right _ (by simp [B, h])
    have hlt : #(univ.filter fun w : ((Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M))) => ¬ GoodTrip w) < Fintype.card (((Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M)))) := by
      have hcard : Fintype.card (((Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M)))) = (M.factorial) ^ 8 * ((M.factorial) ^ 8 *
          (M.factorial) ^ 8) := by
        simp only [Fintype.card_prod, card_tup]
      rw [hcard]
      calc #(univ.filter fun w : ((Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M)) × (Fin 8 → Equiv.Perm (Fin M))) => ¬ GoodTrip w) ≤ #(A ∪ B) := card_le_card hsub
        _ ≤ #A + #B := card_union_le _ _
        _ ≤ #bad * (M.factorial) ^ 8 + (M.factorial) ^ 8 * #bad := by rw [hcB]; omega
        _ = (2 * #bad) * (M.factorial) ^ 8 := by ring
        _ < (M.factorial) ^ 16 * (M.factorial) ^ 8 :=
            Nat.mul_lt_mul_of_pos_right hb (pow_pos (Nat.factorial_pos M) 8)
        _ = (M.factorial) ^ 8 * ((M.factorial) ^ 8 * (M.factorial) ^ 8) := by ring
    obtain ⟨w, hw⟩ := exists_not_of_card_lt _ hlt
    exact ⟨w, not_not.mp hw⟩
  let E8 := fun {M : ℕ} (ρ τ κ : (Fin 8 → Equiv.Perm (Fin M))) => (
      (univ.image fun p : Fin 8 × Fin M => ((Sum.inl (ρ p.1 p.2) : (Fin M ⊕ Fin M)), (Sum.inr p.2 : (Fin M ⊕ Fin M)))) ∪
      (univ.image fun p : Fin 8 × Fin M => ((Sum.inr p.2 : (Fin M ⊕ Fin M)), (Sum.inl (τ p.1 p.2) : (Fin M ⊕ Fin M)))) ∪
      (univ.image fun p : Fin 8 × Fin M => ((Sum.inr p.2 : (Fin M ⊕ Fin M)), (Sum.inr (κ p.1 p.2) : (Fin M ⊕ Fin M)))) : Finset ((Fin M ⊕ Fin M) × (Fin M ⊕ Fin M)))
  have card_slotset : ∀ {M : ℕ} (U : Finset ((Fin M ⊕ Fin M))), #U = #U.toLeft + #U.toRight := by
    clear * -
    intro M U
    exact 
      card_toLeft_add_card_toRight.symm
  have exp_E8 : ∀ {M : ℕ} (ρ τ κ : (Fin 8 → Equiv.Perm (Fin M))) (h1 : GoodPair ρ (tinv κ)) (h2 : GoodPair τ κ), Exp (E8 ρ τ κ) := by
    clear * - E8 Exp GoodPair card_slotset img nF nT tinv
    intro M ρ τ κ h1 h2
    constructor
    · intro X
      have hL : img ρ X ⊆ (nT (E8 ρ τ κ) X).toLeft := by
        intro a ha
        obtain ⟨j, -, hj⟩ := mem_biUnion.mp ha
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hj
        rw [mem_toLeft]
        simp only [nT, mem_filter, mem_univ, true_and]
        refine ⟨x, hx, ?_⟩
        simp only [E8, mem_union, mem_image, mem_univ, true_and]
        exact Or.inl (Or.inl ⟨(j, x), rfl⟩)
      have hR : img (tinv κ) X ⊆ (nT (E8 ρ τ κ) X).toRight := by
        intro a ha
        obtain ⟨j, -, hj⟩ := mem_biUnion.mp ha
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hj
        rw [mem_toRight]
        simp only [nT, mem_filter, mem_univ, true_and]
        refine ⟨x, hx, ?_⟩
        simp only [E8, mem_union, mem_image, mem_univ, true_and]
        exact Or.inr ⟨(j, (tinv κ j) x), by simp [tinv]⟩
      rcases h1 X with h | h
      · exact Or.inl (h.trans (card_le_card hL))
      · right
        rw [card_slotset]
        have := card_le_card hL
        have := card_le_card hR
        omega
    · intro X
      have hL : img τ X ⊆ (nF (E8 ρ τ κ) X).toLeft := by
        intro a ha
        obtain ⟨j, -, hj⟩ := mem_biUnion.mp ha
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hj
        rw [mem_toLeft]
        simp only [nF, mem_filter, mem_univ, true_and]
        refine ⟨x, hx, ?_⟩
        simp only [E8, mem_union, mem_image, mem_univ, true_and]
        exact Or.inl (Or.inr ⟨(j, x), rfl⟩)
      have hR : img κ X ⊆ (nF (E8 ρ τ κ) X).toRight := by
        intro a ha
        obtain ⟨j, -, hj⟩ := mem_biUnion.mp ha
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hj
        rw [mem_toRight]
        simp only [nF, mem_filter, mem_univ, true_and]
        refine ⟨x, hx, ?_⟩
        simp only [E8, mem_union, mem_image, mem_univ, true_and]
        exact Or.inr ⟨(j, x), rfl⟩
      rcases h2 X with h | h
      · exact Or.inl (h.trans (card_le_card hL))
      · right
        rw [card_slotset]
        have := card_le_card hL
        have := card_le_card hR
        omega
  have card_E8 : ∀ {M : ℕ} (ρ τ κ : (Fin 8 → Equiv.Perm (Fin M))), #(E8 ρ τ κ) ≤ 24 * M := by
    clear * - E8 card_fin
    intro M ρ τ κ
    dsimp only [E8]
    refine (card_union_le _ _).trans ?_
    have h1 := card_image_le (s := (univ : Finset (Fin 8 × Fin M)))
      (f := fun p => ((Sum.inl (ρ p.1 p.2) : (Fin M ⊕ Fin M)), (Sum.inr p.2 : (Fin M ⊕ Fin M))))
    have h2 := card_image_le (s := (univ : Finset (Fin 8 × Fin M)))
      (f := fun p => ((Sum.inr p.2 : (Fin M ⊕ Fin M)), (Sum.inl (τ p.1 p.2) : (Fin M ⊕ Fin M))))
    have h3 := card_image_le (s := (univ : Finset (Fin 8 × Fin M)))
      (f := fun p => ((Sum.inr p.2 : (Fin M ⊕ Fin M)), (Sum.inr (κ p.1 p.2) : (Fin M ⊕ Fin M))))
    have h12 := card_union_le
      (univ.image fun p : Fin 8 × Fin M => ((Sum.inl (ρ p.1 p.2) : (Fin M ⊕ Fin M)), (Sum.inr p.2 : (Fin M ⊕ Fin M))))
      (univ.image fun p : Fin 8 × Fin M => ((Sum.inr p.2 : (Fin M ⊕ Fin M)), (Sum.inl (τ p.1 p.2) : (Fin M ⊕ Fin M))))
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at h1 h2 h3
    omega
  have card_le_of_sub_image : ∀ {α : Type} [DecidableEq α] {S : Finset α} (k : ℕ) (f g : Fin k → α)
    (h : S ⊆ univ.image f ∪ univ.image g), #S ≤ 2 * k := by
    clear * - card_fin
    intro α _ S k f g h
    refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
    have := card_image_le (s := (univ : Finset (Fin k))) (f := f)
    have := card_image_le (s := (univ : Finset (Fin k))) (f := g)
    simp only [card_univ, Fintype.card_fin] at *
    omega
  have deg_E8 : ∀ {M : ℕ} (ρ τ κ : (Fin 8 → Equiv.Perm (Fin M))) (p : (Fin M ⊕ Fin M)), #((E8 ρ τ κ).filter fun e => e.1 = p) ≤ 16 ∧ #((E8 ρ τ κ).filter fun e => e.2 = p) ≤ 16 := by
    clear * - E8 card_le_of_sub_image
    intro M ρ τ κ p
    constructor
    · rcases p with a | a
      · refine (card_le_of_sub_image 8 (fun j => ((Sum.inl a : (Fin M ⊕ Fin M)), (Sum.inr ((ρ j)⁻¹ a) : (Fin M ⊕ Fin M))))
          (fun j => ((Sum.inl a : (Fin M ⊕ Fin M)), (Sum.inr ((ρ j)⁻¹ a) : (Fin M ⊕ Fin M)))) ?_)
        intro e he
        simp only [E8, mem_filter, mem_union, mem_image, mem_univ, true_and] at he
        obtain ⟨⟨⟨⟨j, x⟩, rfl⟩ | ⟨⟨j, x⟩, rfl⟩⟩ | ⟨⟨j, x⟩, rfl⟩, h⟩ := he
        · simp only [Sum.inl.injEq] at h
          refine mem_union_left _ (mem_image.mpr ⟨j, mem_univ _, ?_⟩)
          subst h; simp
        · simp at h
        · simp at h
      · refine card_le_of_sub_image 8 (fun j => ((Sum.inr a : (Fin M ⊕ Fin M)), (Sum.inl (τ j a) : (Fin M ⊕ Fin M))))
          (fun j => ((Sum.inr a : (Fin M ⊕ Fin M)), (Sum.inr (κ j a) : (Fin M ⊕ Fin M)))) ?_
        intro e he
        simp only [E8, mem_filter, mem_union, mem_image, mem_univ, true_and] at he
        obtain ⟨⟨⟨⟨j, x⟩, rfl⟩ | ⟨⟨j, x⟩, rfl⟩⟩ | ⟨⟨j, x⟩, rfl⟩, h⟩ := he
        · simp at h
        · simp only [Sum.inr.injEq] at h
          subst h
          exact mem_union_left _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
        · simp only [Sum.inr.injEq] at h
          subst h
          exact mem_union_right _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
    · rcases p with b | b
      · refine card_le_of_sub_image 8 (fun j => ((Sum.inr ((τ j)⁻¹ b) : (Fin M ⊕ Fin M)), (Sum.inl b : (Fin M ⊕ Fin M))))
          (fun j => ((Sum.inr ((τ j)⁻¹ b) : (Fin M ⊕ Fin M)), (Sum.inl b : (Fin M ⊕ Fin M)))) ?_
        intro e he
        simp only [E8, mem_filter, mem_union, mem_image, mem_univ, true_and] at he
        obtain ⟨⟨⟨⟨j, x⟩, rfl⟩ | ⟨⟨j, x⟩, rfl⟩⟩ | ⟨⟨j, x⟩, rfl⟩, h⟩ := he
        · simp at h
        · simp only [Sum.inl.injEq] at h
          refine mem_union_left _ (mem_image.mpr ⟨j, mem_univ _, ?_⟩)
          subst h; simp
        · simp at h
      · refine card_le_of_sub_image 8 (fun j => ((Sum.inl (ρ j b) : (Fin M ⊕ Fin M)), (Sum.inr b : (Fin M ⊕ Fin M))))
          (fun j => ((Sum.inr ((κ j)⁻¹ b) : (Fin M ⊕ Fin M)), (Sum.inr b : (Fin M ⊕ Fin M)))) ?_
        intro e he
        simp only [E8, mem_filter, mem_union, mem_image, mem_univ, true_and] at he
        obtain ⟨⟨⟨⟨j, x⟩, rfl⟩ | ⟨⟨j, x⟩, rfl⟩⟩ | ⟨⟨j, x⟩, rfl⟩, h⟩ := he
        · simp only [Sum.inr.injEq] at h
          subst h
          exact mem_union_left _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
        · simp at h
        · simp only [Sum.inr.injEq] at h
          refine mem_union_right _ (mem_image.mpr ⟨j, mem_univ _, ?_⟩)
          subst h; simp
  have deg_E8_term : ∀ {M : ℕ} (ρ τ κ : (Fin 8 → Equiv.Perm (Fin M))) (a : Fin M), #((E8 ρ τ κ).filter fun e => e.1 = Sum.inl a) ≤ 8 ∧
      #((E8 ρ τ κ).filter fun e => e.2 = Sum.inl a) ≤ 8 := by
    clear * - E8
    intro M ρ τ κ a
    constructor
    · refine (card_le_card ?_).trans (card_image_le (s := (univ : Finset (Fin 8)))
        (f := fun j => ((Sum.inl a : (Fin M ⊕ Fin M)), (Sum.inr ((ρ j)⁻¹ a) : (Fin M ⊕ Fin M))))) |>.trans (by simp)
      intro e he
      simp only [E8, mem_filter, mem_union, mem_image, mem_univ, true_and] at he
      obtain ⟨⟨⟨⟨j, x⟩, rfl⟩ | ⟨⟨j, x⟩, rfl⟩⟩ | ⟨⟨j, x⟩, rfl⟩, h⟩ := he
      · simp only [Sum.inl.injEq] at h
        refine mem_image.mpr ⟨j, mem_univ _, ?_⟩
        subst h; simp
      · simp at h
      · simp at h
    · refine (card_le_card ?_).trans (card_image_le (s := (univ : Finset (Fin 8)))
        (f := fun j => ((Sum.inr ((τ j)⁻¹ a) : (Fin M ⊕ Fin M)), (Sum.inl a : (Fin M ⊕ Fin M))))) |>.trans (by simp)
      intro e he
      simp only [E8, mem_filter, mem_union, mem_image, mem_univ, true_and] at he
      obtain ⟨⟨⟨⟨j, x⟩, rfl⟩ | ⟨⟨j, x⟩, rfl⟩⟩ | ⟨⟨j, x⟩, rfl⟩, h⟩ := he
      · simp at h
      · simp only [Sum.inl.injEq] at h
        refine mem_image.mpr ⟨j, mem_univ _, ?_⟩
        subst h; simp
      · simp at h
  have exists_hall8 : ∀ {M : ℕ} (hM : 12 ≤ M), ∃ E : Finset ((Fin M ⊕ Fin M) × (Fin M ⊕ Fin M)), #E ≤ 24 * M ∧
      (∀ p, #(E.filter fun e => e.1 = p) ≤ 16 ∧ #(E.filter fun e => e.2 = p) ≤ 16) ∧
      (∀ a, #(E.filter fun e => e.1 = Sum.inl a) ≤ 8 ∧ #(E.filter fun e => e.2 = Sum.inl a) ≤ 8) ∧
      ∀ DT DF : Finset (Fin M), #DT = #DF → ∃ G, IsPM E (rest DT) (rest DF) G := by
    clear * - E8 IsPM card_E8 deg_E8 deg_E8_term exists_goodTrip exists_pm_delete exp_E8 rest
    intro M hM
    obtain ⟨⟨ρ, τ, κ⟩, h1, h2⟩ := exists_goodTrip hM
    exact ⟨E8 ρ τ κ, card_E8 ρ τ κ, deg_E8 ρ τ κ, deg_E8_term ρ τ κ,
      fun DT DF hs => exists_pm_delete _ (exp_E8 ρ τ κ h1 h2) DT DF hs⟩
  have deg_semb16 : ∀ {S : Type} {L : Finset S} {term : S → Prop} {M : ℕ} {h1 : #(L.filter term) = M} {h2 : #(L.filter fun s => ¬ term s) = M} {Q : Type} (E0 : Finset ((Fin M ⊕ Fin M) × Q)) (f : Q → S) (s : S)
    (hd : ∀ p, #(E0.filter fun e => e.1 = p) ≤ 16)
    (ht : ∀ a, #(E0.filter fun e => e.1 = Sum.inl a) ≤ 8), (if term s then 1 else 0) + #((E0.image (Prod.map (semb L term h1 h2) f)).filter fun d => d.1 = s) ≤ 16 := by
    clear * - semb semb_inj semb_inl semb_inr
    intro S L term M h1 h2 Q E0 f s hd ht
    rw [filter_image]
    refine le_trans (Nat.add_le_add_left card_image_le _) ?_
    by_cases hs : ∃ x, semb L term h1 h2 x = s
    · obtain ⟨x, rfl⟩ := hs
      have e : (E0.filter fun d => (Prod.map (semb L term h1 h2) f d).1 = semb L term h1 h2 x) =
          E0.filter fun d => d.1 = x :=
        filter_congr fun d _ => by simp [(semb_inj (h1 := h1) (h2 := h2)).eq_iff]
      rw [e]
      rcases x with i | i
      · rw [if_pos (semb_inl i).2]; have := ht i; omega
      · rw [if_neg (semb_inr i).2]; have := hd (Sum.inr i); omega
    · have e : (E0.filter fun d => (Prod.map (semb L term h1 h2) f d).1 = s) = ∅ :=
        filter_eq_empty_iff.mpr fun d _ h => hs ⟨d.1, h⟩
      rw [e, card_empty]; split_ifs <;> omega
  have linkOK16_hall : ∀ {S : Type} (LA LB : Finset S) (term : S → Prop) (M : ℕ) (hM : 12 ≤ M)
    (hA1 : #(LA.filter term) = M) (hA2 : #(LA.filter fun s => ¬ term s) = M)
    (hB1 : #(LB.filter term) = M) (hB2 : #(LB.filter fun s => ¬ term s) = M), ∃ E, LinkOK16 LA LB term E ∧ #E ≤ 24 * M := by
    clear * - LinkOK16 card_sdel deg_semb16 exists_hall8 image_rest isPM_image sdel semb semb_inj semb_inl semb_inr
    intro S LA LB term M hM hA1 hA2 hB1 hB2
    obtain ⟨E0, hcard, hdeg, hterm, hpm⟩ := exists_hall8 hM
    set eA := semb LA term hA1 hA2
    set eB := semb LB term hB1 hB2
    have iA : Function.Injective eA := semb_inj
    have iB : Function.Injective eB := semb_inj
    refine ⟨E0.image (Prod.map eA eB), ⟨?_, fun s => ?_, fun s => ?_, fun Del hD hc => ?_⟩,
      card_image_le.trans hcard⟩
    · intro d hd
      obtain ⟨⟨x, y⟩, _, rfl⟩ := mem_image.mp hd
      have hx : eA x ∈ LA := by rcases x with i | i; exacts [(semb_inl i).1, (semb_inr i).1]
      have hy : eB y ∈ LB := by rcases y with i | i; exacts [(semb_inl i).1, (semb_inr i).1]
      exact mem_product.mpr ⟨hx, hy⟩
    · exact deg_semb16 E0 eB s (fun p => (hdeg p).1) (fun a => (hterm a).1)
    ·
      have e : ((E0.image (Prod.map eA eB)).filter fun d => d.2 = s) =
          (((E0.image Prod.swap).image (Prod.map eB eA)).filter fun d => d.1 = s).image Prod.swap := by
        ext d
        simp only [mem_filter, mem_image, Prod.exists, Prod.map, Prod.swap]
        constructor
        · rintro ⟨⟨a, b, hab, rfl⟩, rfl⟩
          exact ⟨eB b, eA a, ⟨⟨b, a, ⟨a, b, hab, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨u, v, ⟨⟨b, a, ⟨a', b', hab, he⟩, he2⟩, hu⟩, rfl⟩
          simp only [Prod.mk.injEq] at he he2
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨rfl, rfl⟩ := he2
          exact ⟨⟨a', b', hab, rfl⟩, hu⟩
      rw [e, card_image_of_injective _ Prod.swap_injective]
      refine deg_semb16 (E0.image Prod.swap) eA s (fun p => ?_) (fun a => ?_)
      · rw [filter_image, card_image_of_injective _ Prod.swap_injective]; exact (hdeg p).2
      · rw [filter_image, card_image_of_injective _ Prod.swap_injective]; exact (hterm a).2
    · have hs : #(sdel (h1 := hA1) (h2 := hA2) Del) = #(sdel (h1 := hB1) (h2 := hB2) Del) := by
        rw [card_sdel Del hD, card_sdel Del hD, hc]
      obtain ⟨G0, hG0⟩ := hpm _ _ hs
      refine ⟨G0.image (Prod.map eA eB), ?_⟩
      have := isPM_image eA eB iA iB hG0
      rwa [image_rest Del hD, image_rest Del hD] at this
  exact @linkOK16_hall

open Classical Finset in
set_option maxHeartbeats 400000000 in
theorem P_skel6 :
    let wout := fun {V α : Type} [DecidableEq V] (tl hd : α → V) (E : Finset α) (w : α → ℤ) (S : Finset V) => (∑ a ∈ E, if tl a ∈ S ∧ hd a ∉ S then w a else 0 : ℤ)
    let wnet := fun {V α : Type} [DecidableEq V] (tl hd : α → V) (E : Finset α) (w : α → ℤ) (z : V) => (∑ a ∈ E, ((if tl a = z then w a else 0) - (if hd a = z then w a else 0)) : ℤ)
    let cut := fun {V α : Type} [DecidableEq V] (tl hd : α → V) (E : Finset α) (S : Finset V) => (wout tl hd E (fun _ => 1) S : ℤ)
    let net := fun {V α : Type} [DecidableEq V] (tl hd : α → V) (F : Finset α) (z : V) => (wnet tl hd F (fun _ => 1) z : ℤ)
    ∀ {V : Type} [Fintype V] [DecidableEq V], ∃ π : Fin 6 → Equiv.Perm V,
          (∀ z, net (fun p : Fin 6 × V => p.2) (fun p => π p.1 p.2)
              (univ.filter fun p : Fin 6 × V => p.2 ≠ π p.1 p.2) z = 0) ∧
          ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
            (S.card : ℤ) ≤ cut (fun p : Fin 6 × V => p.2) (fun p => π p.1 p.2)
              (univ.filter fun p : Fin 6 × V => p.2 ≠ π p.1 p.2) S := by
  intro wout wnet cut net
  classical
  let fib := fun {V : Type} [Fintype V] [DecidableEq V] (S T : Finset V) => (univ.filter fun σ => S.map σ.toEmbedding = T : Finset (Equiv.Perm V))
  have mem_fib : ∀ {V : Type} [Fintype V] [DecidableEq V] {S T : Finset V} {σ : Equiv.Perm V}, σ ∈ fib S T ↔ S.map σ.toEmbedding = T := by
    clear * - fib
    intro V _ _ S T σ
    simp [fib]
  have exists_perm_map : ∀ {V : Type} [Fintype V] [DecidableEq V] (T T' : Finset V) (h : #T = #T'), ∃ τ : Equiv.Perm V, T.map τ.toEmbedding = T' := by
    clear * -
    intro V _ _ T T' h
    let e : {x // x ∈ T} ≃ {x // x ∈ T'} := Finset.equivOfCardEq h
    refine ⟨Equiv.extendSubtype e, ?_⟩
    ext y
    simp only [mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [Equiv.extendSubtype_apply_of_mem e a ha]
      exact (e ⟨a, ha⟩).2
    · intro hy
      refine ⟨(e.symm ⟨y, hy⟩ : V), (e.symm ⟨y, hy⟩).2, ?_⟩
      rw [Equiv.extendSubtype_apply_of_mem e _ (e.symm ⟨y, hy⟩).2]
      simp
  have map_mul : ∀ {V : Type} (S : Finset V) (τ σ : Equiv.Perm V), S.map (τ * σ).toEmbedding = (S.map σ.toEmbedding).map τ.toEmbedding := by
    clear * -
    intro V S τ σ
    rw [Finset.map_map]; rfl
  have card_fib_le : ∀ {V : Type} [Fintype V] [DecidableEq V] (S T T' : Finset V) (h : #T = #T'), #(fib S T) ≤ #(fib S T') := by
    clear * - exists_perm_map fib map_mul mem_fib
    intro V _ _ S T T' h
    obtain ⟨τ, hτ⟩ := exists_perm_map T T' h
    refine Finset.card_le_card_of_injOn (fun σ => τ * σ) ?_ ?_
    · intro σ hσ
      simp only [mem_coe, mem_fib] at hσ ⊢
      rw [map_mul, hσ, hτ]
    · intro a _ b _ hab
      exact mul_left_cancel hab
  have card_fib_eq : ∀ {V : Type} [Fintype V] [DecidableEq V] (S T T' : Finset V) (h : #T = #T'), #(fib S T) = #(fib S T') := by
    clear * - card_fib_le fib
    intro V _ _ S T T' h
    exact 
      le_antisymm (card_fib_le S T T' h) (card_fib_le S T' T h.symm)
  have card_fib_mul : ∀ {V : Type} [Fintype V] [DecidableEq V] (S T : Finset V) (h : #T = #S), #(fib S T) * (Fintype.card V).choose #S = (Fintype.card V).factorial := by
    clear * - card_fib_eq fib
    intro V _ _ S T h
    have hmaps : Set.MapsTo (fun σ : Equiv.Perm V => S.map σ.toEmbedding) ↑(univ : Finset (Equiv.Perm V))
        ↑(powersetCard #S (univ : Finset V)) := by
      intro σ _
      simp
    have := Finset.card_eq_sum_card_fiberwise hmaps
    rw [card_univ, Fintype.card_perm] at this
    rw [this]
    have hconst : ∀ T' ∈ powersetCard #S (univ : Finset V),
        #(univ.filter fun σ : Equiv.Perm V => S.map σ.toEmbedding = T') = #(fib S T) := by
      intro T' hT'
      rw [mem_powersetCard] at hT'
      exact card_fib_eq S T' T (hT'.2.trans h.symm)
    rw [Finset.sum_congr rfl hconst, sum_const, card_powersetCard, card_univ, smul_eq_mul,
      mul_comm]
  have choose_le_of_le_half : ∀ {n c k : ℕ} (hck : c ≤ k) (hk : 2 * k ≤ n), n.choose c ≤ n.choose k := by
    clear * -
    intro n c k hck hk
    induction k with
    | zero => rw [Nat.le_zero.mp hck]
    | succ k ih =>
      rcases Nat.lt_or_ge c (k + 1) with h | h
      · have h1 := ih (by omega) (by omega)
        have h2 : n.choose k ≤ n.choose (k + 1) :=
          Nat.choose_le_succ_of_lt_half_left (by omega)
        exact h1.trans h2
      · rw [le_antisymm hck h]
  let pairs := fun {β : Type} [DecidableEq β] (U W : Finset β) (s : ℕ) => ((range s).biUnion fun c => powersetCard c U ×ˢ powersetCard c W : Finset (Finset β × Finset β))
  have mem_pairs : ∀ {β : Type} [DecidableEq β] {U W : Finset β} {s : ℕ} {A B : Finset β} (hA : A ⊆ U) (hB : B ⊆ W)
    (hAB : #A = #B) (hs : #A < s), (A, B) ∈ pairs U W s := by
    clear * - pairs
    intro β _ U W s A B hA hB hAB hs
    simp only [pairs, mem_biUnion, mem_range, mem_product, mem_powersetCard]
    exact ⟨#A, hs, ⟨hA, rfl⟩, ⟨hB, hAB.symm⟩⟩
  have card_pairs_le : ∀ {β : Type} [DecidableEq β] (U W : Finset β) (s : ℕ), #(pairs U W s) ≤ ∑ c ∈ range s, (#U).choose c * (#W).choose c := by
    clear * - pairs
    intro β _ U W s
    refine card_biUnion_le.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [card_product, card_powersetCard, card_powersetCard]
  have sum_choose_mul_le : ∀ {a b s : ℕ} (hs : 1 ≤ s) (ha : 2 * (s - 1) ≤ a) (hb : 2 * (s - 1) ≤ b), ∑ c ∈ range s, a.choose c * b.choose c ≤ s * (a.choose (s - 1) * b.choose (s - 1)) := by
    clear * - choose_le_of_le_half
    intro a b s hs ha hb
    calc ∑ c ∈ range s, a.choose c * b.choose c
        ≤ ∑ _c ∈ range s, a.choose (s - 1) * b.choose (s - 1) := by
          refine Finset.sum_le_sum fun c hc => ?_
          rw [mem_range] at hc
          exact Nat.mul_le_mul (choose_le_of_le_half (by omega) ha)
            (choose_le_of_le_half (by omega) hb)
      _ = s * (a.choose (s - 1) * b.choose (s - 1)) := by rw [sum_const, card_range, smul_eq_mul]
  have exists_not_of_card_lt : ∀ {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]
    (h : #(univ.filter P) < Fintype.card α), ∃ a, ¬ P a := by
    clear * -
    intro α _ P _ h
    by_contra hc
    push Not at hc
    have : univ.filter P = univ := Finset.filter_true_of_mem fun a _ => hc a
    rw [this, card_univ] at h
    exact lt_irrefl _ h
  have cut_eq_card : ∀ {V α : Type} [DecidableEq V] (tl hd : α → V) (E : Finset α) (S : Finset V), cut tl hd E S = ((E.filter fun a => tl a ∈ S ∧ hd a ∉ S).card : ℤ) := by
    clear * - cut wout
    intro V α _ tl hd E S
    dsimp only [cut, wout]; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]; simp
  have net_filter_loop : ∀ {V α : Type} [DecidableEq V] (tl hd : α → V) (E : Finset α) (z : V), net tl hd (E.filter fun a => tl a ≠ hd a) z = net tl hd E z := by
    clear * - net wnet
    intro V α _ tl hd E z
    dsimp only [net, wnet]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h1 h2 h3 <;> simp_all
  have cut_filter_loop : ∀ {V α : Type} [DecidableEq V] (tl hd : α → V) (E : Finset α) (S : Finset V), cut tl hd (E.filter fun a => tl a ≠ hd a) S = cut tl hd E S := by
    clear * - cut wout
    intro V α _ tl hd E S
    dsimp only [cut, wout]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h1 h2 <;> simp_all
  have perm_net_zero : ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (π : Fin m → Equiv.Perm V) (z : V), net (fun p : Fin m × V => p.2) (fun p => π p.1 p.2) Finset.univ z = 0 := by
    clear * - net wnet
    intro V _ _ m π z
    dsimp only [net, wnet]
    rw [Finset.sum_sub_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h2 : (∑ y : V, if π i y = z then (1 : ℤ) else 0) = 1 := by
      rw [← Equiv.sum_comp (π i).symm]
      simp
    simp only at h2 ⊢
    rw [h2]; simp
  let outc := fun {V : Type} [DecidableEq V] {k : ℕ} (π : Fin k → Equiv.Perm V) (S : Finset V) => (∑ i, #(S.map (π i).toEmbedding \ S) : ℕ)
  let imgs := fun {V : Type} {k : ℕ} (S : Finset V) (π : Fin k → Equiv.Perm V) => (fun i => S.map (π i).toEmbedding : Fin k → Finset V)
  let codeA := fun {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (S : Finset V) (T : Fin k → Finset V) => ((univ ×ˢ Sᶜ).filter fun p => p.2 ∈ T p.1 : Finset (Fin k × V))
  let codeB := fun {V : Type} [DecidableEq V] {k : ℕ} (S : Finset V) (T : Fin k → Finset V) => ((univ ×ˢ S).filter fun p => p.2 ∉ T p.1 : Finset (Fin k × V))
  have card_codeA : ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (S : Finset V) (T : Fin k → Finset V), #(codeA S T) = ∑ i, #(T i \ S) := by
    clear * - codeA
    intro V _ _ k S T
    dsimp only [codeA]
    rw [card_filter, sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← card_filter]
    congr 1
    ext x; simp [and_comm]
  have card_codeB : ∀ {V : Type} [DecidableEq V] {k : ℕ} (S : Finset V) (T : Fin k → Finset V), #(codeB S T) = ∑ i, #(S \ T i) := by
    clear * - codeB
    intro V _ k S T
    dsimp only [codeB]
    rw [card_filter, sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← card_filter]
    congr 1
    ext x; simp
  have card_sdiff_symm : ∀ {V : Type} [DecidableEq V] {S T : Finset V} (h : #T = #S), #(T \ S) = #(S \ T) := by
    clear * -
    intro V _ S T h
    have h1 := card_sdiff_add_card_inter T S
    have h2 := card_sdiff_add_card_inter S T
    rw [inter_comm] at h2
    omega
  have code_inj : ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (S : Finset V) {T T' : Fin k → Finset V}
    (hA : codeA S T = codeA S T') (hB : codeB S T = codeB S T'), T = T' := by
    clear * - codeA codeB
    intro V _ _ k S T T' hA hB
    funext i
    ext x
    by_cases hx : x ∈ S
    · have := congrArg (fun F => (i, x) ∈ F) hB
      simp only [codeB, mem_filter, mem_product, mem_univ, true_and, eq_iff_iff] at this
      have := this
      tauto
    · have := congrArg (fun F => (i, x) ∈ F) hA
      simp only [codeA, mem_filter, mem_product, mem_univ, true_and, mem_compl,
        eq_iff_iff] at this
      tauto
  have card_bad_le : ∀ {V : Type} [Fintype V] [DecidableEq V] (k : ℕ) (S : Finset V), #(univ.filter fun π : Fin k → Equiv.Perm V => outc π S < #S) *
        ((Fintype.card V).choose #S) ^ k ≤
      ((Fintype.card V).factorial) ^ k *
        ∑ c ∈ range #S, (k * (Fintype.card V - #S)).choose c * (k * #S).choose c := by
    clear * - card_codeA card_codeB card_fib_eq card_fib_mul card_pairs_le card_sdiff_symm codeA codeB code_inj fib imgs mem_fib mem_pairs outc pairs
    intro V _ _ k S
    set Bd := univ.filter fun π : Fin k → Equiv.Perm V => outc π S < #S with hBd
    set f := #(fib S S) with hf
    have hfib : ∀ T : Finset V, #T = #S → #(fib S T) = f := fun T hT => card_fib_eq S T S hT
    have h1 : #Bd ≤ f ^ k * #(Bd.image (imgs S)) := by
      refine Finset.card_le_mul_card_image Bd _ fun T hT => ?_
      have hsub : Bd.filter (fun π => imgs S π = T) ⊆ Fintype.piFinset fun i => fib S (T i) := by
        intro π hπ
        simp only [mem_filter] at hπ
        rw [Fintype.mem_piFinset]
        intro i
        rw [mem_fib, ← hπ.2]
        try rfl
      refine (card_le_card hsub).trans (le_of_eq ?_)
      rw [Fintype.card_piFinset]
      have : ∀ i, #(fib S (T i)) = f := by
        intro i
        obtain ⟨π, _, rfl⟩ := mem_image.mp hT
        exact hfib _ (card_map _)
      simp [this]
    have h2 : #(Bd.image (imgs S)) ≤
        #(pairs (univ ×ˢ Sᶜ : Finset (Fin k × V)) (univ ×ˢ S) #S) := by
      refine Finset.card_le_card_of_injOn (fun T => (codeA S T, codeB S T)) ?_ ?_
      · intro T hT
        obtain ⟨π, hπ, rfl⟩ := mem_image.mp (mem_coe.mp hT)
        simp only [hBd, mem_filter, mem_univ, true_and] at hπ
        refine mem_pairs (filter_subset _ _) (filter_subset _ _) ?_ ?_
        · rw [card_codeA, card_codeB]
          refine Finset.sum_congr rfl fun i _ => card_sdiff_symm (card_map _)
        · rw [card_codeA]; exact hπ
      · intro T _ T' _ h
        simp only [Prod.mk.injEq] at h
        exact code_inj S h.1 h.2
    have h3 := card_pairs_le (univ ×ˢ Sᶜ : Finset (Fin k × V)) (univ ×ˢ S) #S
    rw [card_product, card_product, card_univ, Fintype.card_fin, card_compl] at h3
    have h4 : f * (Fintype.card V).choose #S = (Fintype.card V).factorial := card_fib_mul S S rfl
    calc #Bd * ((Fintype.card V).choose #S) ^ k
        ≤ f ^ k * #(Bd.image (imgs S)) * ((Fintype.card V).choose #S) ^ k :=
          Nat.mul_le_mul_right _ h1
      _ = (f * (Fintype.card V).choose #S) ^ k * #(Bd.image (imgs S)) := by ring
      _ ≤ ((Fintype.card V).factorial) ^ k *
            ∑ c ∈ range #S, (k * (Fintype.card V - #S)).choose c * (k * #S).choose c := by
          rw [h4]; exact Nat.mul_le_mul_left _ (h2.trans h3)
  let eb := fun (s H : ℕ) => ((s : ℝ) * ((6 * (H - s)).choose (s - 1) * (6 * s).choose (s - 1) : ℕ) / ((H.choose s : ℝ) ^ 5) : ℝ)
  have choose_step : ∀ (n j k : ℕ) (hk : k ≤ n), (n + j + 1).choose k * (n + 1 - k) ≤ (n + j).choose k * (n + 1) := by
    clear * -
    intro n j k hk
    have hid := Nat.choose_mul_succ_eq (n + j) k
    obtain ⟨a, ha⟩ : ∃ a, n + 1 - k = a := ⟨_, rfl⟩
    have hn1 : n + 1 = a + k := by omega
    have hnj : n + j + 1 - k = a + j := by omega
    rw [hnj] at hid
    rw [ha, hn1]
    have hpos : 0 < a + j := by omega
    refine Nat.le_of_mul_le_mul_right (c := a + j) ?_ hpos
    calc (n + j + 1).choose k * a * (a + j) = (n + j + 1).choose k * (a + j) * a := by ring
      _ = (n + j).choose k * (n + j + 1) * a := by rw [hid]
      _ ≤ (n + j).choose k * (a + k) * (a + j) := by
          rw [mul_assoc, mul_assoc]
          refine Nat.mul_le_mul_left _ ?_
          have : n + j + 1 = a + k + j := by omega
          rw [this]; nlinarith
  have choose_steps : ∀ (n k : ℕ) (hk : k ≤ n) (j : ℕ), (n + j).choose k * (n + 1 - k) ^ j ≤ n.choose k * (n + 1) ^ j := by
    clear * - choose_step
    intro n k hk j
    induction j with
    | zero => simp
    | succ j ih =>
      have := choose_step n j k hk
      calc (n + (j + 1)).choose k * (n + 1 - k) ^ (j + 1)
          = ((n + j + 1).choose k * (n + 1 - k)) * (n + 1 - k) ^ j := by
            rw [← add_assoc]; ring
        _ ≤ ((n + j).choose k * (n + 1)) * (n + 1 - k) ^ j := Nat.mul_le_mul_right _ this
        _ = ((n + j).choose k * (n + 1 - k) ^ j) * (n + 1) := by ring
        _ ≤ (n.choose k * (n + 1) ^ j) * (n + 1) := Nat.mul_le_mul_right _ ih
        _ = n.choose k * (n + 1) ^ (j + 1) := by ring
  have pow_six_le : ∀ (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1), (1 + y / 3) ^ 6 ≤ (1 + y) ^ 5 := by
    clear * -
    intro y h0 h1
    have h3 : (1 + y / 3) ^ 3 ≤ (1 + y) ^ 2 := by nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]
    have hA : 0 ≤ (1 + y / 3) ^ 3 := by positivity
    calc (1 + y / 3) ^ 6 = ((1 + y / 3) ^ 3) ^ 2 := by ring
      _ ≤ ((1 + y) ^ 2) ^ 2 := pow_le_pow_left₀ hA h3 2
      _ = (1 + y) ^ 4 * 1 := by ring
      _ ≤ (1 + y) ^ 4 * (1 + y) := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1 + y) ^ 5 := by ring
  have step_ineq : ∀ (m s : ℕ) (hs : 1 ≤ s) (hsm : s ≤ m), ((6 * m + 1 : ℕ) : ℝ) ^ 6 * ((m + 1 : ℕ) : ℝ) ^ 5 ≤
      ((6 * m + 1 - (s - 1) : ℕ) : ℝ) ^ 6 * ((m + s + 1 : ℕ) : ℝ) ^ 5 := by
    clear * - pow_six_le
    intro m s hs hsm
    have ha : ((6 * m + 1 - (s - 1) : ℕ) : ℝ) = 6 * m + 2 - s := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hs]; push_cast; ring_nf
    rw [ha]
    push_cast
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast (le_trans hs hsm)
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hsm' : (s : ℝ) ≤ m := by exact_mod_cast hsm
    set y : ℝ := s / (m + 1) with hy
    have hapos : (0 : ℝ) < 6 * m + 2 - s := by linarith
    have hm1 : (0 : ℝ) < m + 1 := by linarith
    have hy0 : 0 ≤ y := by positivity
    have hy1 : y ≤ 1 := by rw [hy, div_le_one hm1]; linarith
    have hu : (6 * m + 1 : ℝ) ≤ (6 * m + 2 - s) * (1 + y / 3) := by
      have e : (6 * m + 2 - s) * (1 + y / 3) = (6 * m + 2 - s) * (3 * (m + 1) + s) / (3 * (m + 1)) := by
        rw [hy]; field_simp; try ring
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ s) (by linarith : (0:ℝ) ≤ m - s)]
    have hv : (m + s + 1 : ℝ) = (m + 1) * (1 + y) := by
      rw [hy]; field_simp; ring
    rw [hv, mul_pow]
    have hP := pow_six_le y hy0 hy1
    calc (6 * (m : ℝ) + 1) ^ 6 * (m + 1) ^ 5
        ≤ ((6 * m + 2 - s) * (1 + y / 3)) ^ 6 * (m + 1) ^ 5 := by
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 6) (by positivity)
      _ = (6 * m + 2 - s) ^ 6 * (m + 1) ^ 5 * (1 + y / 3) ^ 6 := by ring
      _ ≤ (6 * m + 2 - s) ^ 6 * (m + 1) ^ 5 * (1 + y) ^ 5 :=
          mul_le_mul_of_nonneg_left hP (by positivity)
      _ = (6 * m + 2 - s) ^ 6 * ((m + 1) ^ 5 * (1 + y) ^ 5) := by ring
  have eb_succ_le : ∀ (s H : ℕ) (hs : 1 ≤ s) (hH : 2 * s ≤ H), eb s (H + 1) ≤ eb s H := by
    clear * - choose_steps eb step_ineq
    intro s H hs hH
    obtain ⟨m, rfl⟩ : ∃ m, H = m + s := ⟨H - s, by omega⟩
    have hsm : s ≤ m := by omega
    dsimp only [eb]
    have e1 : m + s + 1 - s = m + 1 := by omega
    have e2 : m + s - s = m := by omega
    rw [e1, e2]
    have hn : 6 * (m + 1) = 6 * m + 6 := by ring
    rw [hn]
    have hstep := choose_steps (6 * m) (s - 1) (by omega) 6
    have hH := Nat.choose_mul_succ_eq (m + s) s
    rw [show m + s + 1 - s = m + 1 by omega] at hH
    have hC0 : 0 < (m + s).choose s := Nat.choose_pos (by omega)
    have hC1 : 0 < (m + s + 1).choose s := Nat.choose_pos (by omega)
    have hn0 : 0 < 6 * m + 1 - (s - 1) := by omega
    have hstepR : ((6 * m + 6).choose (s - 1) : ℝ) * ((6 * m + 1 - (s - 1) : ℕ) : ℝ) ^ 6 ≤
        ((6 * m).choose (s - 1) : ℝ) * ((6 * m + 1 : ℕ) : ℝ) ^ 6 := by exact_mod_cast hstep
    have hHR : ((m + s).choose s : ℝ) * ((m + s + 1 : ℕ) : ℝ) =
        ((m + s + 1).choose s : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hH
    have hineq := step_ineq m s hs hsm
    set a : ℝ := ((6 * m + 1 - (s - 1) : ℕ) : ℝ)
    set b : ℝ := ((6 * m + 1 : ℕ) : ℝ)
    set u : ℝ := ((m + 1 : ℕ) : ℝ)
    set v : ℝ := ((m + s + 1 : ℕ) : ℝ)
    set C0 : ℝ := ((m + s).choose s : ℝ)
    set C1 : ℝ := ((m + s + 1).choose s : ℝ)
    set X : ℝ := ((6 * m + 6).choose (s - 1) : ℝ)
    set Y : ℝ := ((6 * m).choose (s - 1) : ℝ)
    set Z : ℝ := ((6 * s).choose (s - 1) : ℝ)
    have ha : 0 < a := by simp only [a]; exact_mod_cast hn0
    have hu : 0 < u := by simp only [u]; exact_mod_cast (Nat.succ_pos m)
    have hC0' : 0 < C0 := by simp only [C0]; exact_mod_cast hC0
    have hC1' : 0 < C1 := by simp only [C1]; exact_mod_cast hC1
    have hZ : 0 ≤ Z := by positivity
    have hX : 0 ≤ X := by positivity
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have key : X * C0 ^ 5 ≤ Y * C1 ^ 5 := by
      have hpos : 0 < a ^ 6 * u ^ 5 := by positivity
      refine le_of_mul_le_mul_right ?_ hpos
      have hC1u : C1 * u = C0 * v := by rw [← hHR]
      calc X * C0 ^ 5 * (a ^ 6 * u ^ 5) = (X * a ^ 6) * (C0 ^ 5 * u ^ 5) := by ring
        _ ≤ (Y * b ^ 6) * (C0 ^ 5 * u ^ 5) :=
            mul_le_mul_of_nonneg_right hstepR (by positivity)
        _ = Y * C0 ^ 5 * (b ^ 6 * u ^ 5) := by ring
        _ ≤ Y * C0 ^ 5 * (a ^ 6 * v ^ 5) :=
            mul_le_mul_of_nonneg_left hineq (by positivity)
        _ = Y * a ^ 6 * (C0 * v) ^ 5 := by ring
        _ = Y * C1 ^ 5 * (a ^ 6 * u ^ 5) := by rw [← hC1u]; ring
    calc (s : ℝ) * (X * Z) * C0 ^ 5 = (s : ℝ) * Z * (X * C0 ^ 5) := by ring
      _ ≤ (s : ℝ) * Z * (Y * C1 ^ 5) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = (s : ℝ) * (Y * Z) * C1 ^ 5 := by ring
  have eb_le_two_mul : ∀ (s H : ℕ) (hs : 1 ≤ s) (hH : 2 * s ≤ H), eb s H ≤ eb s (2 * s) := by
    clear * - eb eb_succ_le
    intro s H hs hH
    induction H, hH using Nat.le_induction with
    | base => exact le_rfl
    | succ H hH ih => exact (eb_succ_le s H hs hH).trans ih
  have choose_succ_le_six_fifths : ∀ (n k : ℕ) (hk : k ≤ n) (h : 5 * (n + 1) ≤ 6 * (n + 1 - k)), 5 * (n + 1).choose k ≤ 6 * n.choose k := by
    clear * -
    intro n k hk h
    have hid := Nat.choose_mul_succ_eq n k
    have hpos : 0 < n + 1 - k := by omega
    refine Nat.le_of_mul_le_mul_right (c := n + 1 - k) ?_ hpos
    calc 5 * (n + 1).choose k * (n + 1 - k) = 5 * (n.choose k * (n + 1)) := by rw [hid]; ring
      _ = n.choose k * (5 * (n + 1)) := by ring
      _ ≤ n.choose k * (6 * (n + 1 - k)) := Nat.mul_le_mul_left _ h
      _ = 6 * n.choose k * (n + 1 - k) := by ring
  have choose_diag_step : ∀ (t : ℕ), 15625 * (6 * t + 12).choose (t + 1) ≤ 279936 * (6 * t + 6).choose t := by
    clear * - choose_succ_le_six_fifths
    intro t
    have hk := Nat.choose_succ_right_eq (6 * t + 6) t
    rw [show 6 * t + 6 - t = 5 * t + 6 by omega] at hk
    have h0 : (6 * t + 6).choose (t + 1) ≤ 6 * (6 * t + 6).choose t := by
      refine Nat.le_of_mul_le_mul_right (c := t + 1) ?_ (Nat.succ_pos t)
      rw [hk]; nlinarith
    have s0 : 5 * (6 * t + 6 + 1).choose (t + 1) ≤ 6 * (6 * t + 6).choose (t + 1) :=
      choose_succ_le_six_fifths _ _ (by omega) (by omega)
    have s1 : 5 * (6 * t + 6 + 1 + 1).choose (t + 1) ≤ 6 * (6 * t + 6 + 1).choose (t + 1) :=
      choose_succ_le_six_fifths _ _ (by omega) (by omega)
    have s2 : 5 * (6 * t + 6 + 1 + 1 + 1).choose (t + 1) ≤
        6 * (6 * t + 6 + 1 + 1).choose (t + 1) :=
      choose_succ_le_six_fifths _ _ (by omega) (by omega)
    have s3 : 5 * (6 * t + 6 + 1 + 1 + 1 + 1).choose (t + 1) ≤
        6 * (6 * t + 6 + 1 + 1 + 1).choose (t + 1) :=
      choose_succ_le_six_fifths _ _ (by omega) (by omega)
    have s4 : 5 * (6 * t + 6 + 1 + 1 + 1 + 1 + 1).choose (t + 1) ≤
        6 * (6 * t + 6 + 1 + 1 + 1 + 1).choose (t + 1) :=
      choose_succ_le_six_fifths _ _ (by omega) (by omega)
    have s5 : 5 * (6 * t + 6 + 1 + 1 + 1 + 1 + 1 + 1).choose (t + 1) ≤
        6 * (6 * t + 6 + 1 + 1 + 1 + 1 + 1).choose (t + 1) :=
      choose_succ_le_six_fifths _ _ (by omega) (by omega)
    rw [show 6 * t + 12 = 6 * t + 6 + 1 + 1 + 1 + 1 + 1 + 1 by ring]
    omega
  have central_step : ∀ (s : ℕ) (hs : 3 ≤ s), 7 * (2 * s).choose s ≤ 2 * (2 * s + 2).choose (s + 1) := by
    clear * -
    intro s hs
    have h := Nat.succ_mul_centralBinom_succ s
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
      show 2 * (s + 1) = 2 * s + 2 by ring] at h
    refine Nat.le_of_mul_le_mul_right (c := s + 1) ?_ (Nat.succ_pos s)
    calc 7 * (2 * s).choose s * (s + 1) = (2 * s).choose s * (7 * (s + 1)) := by ring
      _ ≤ (2 * s).choose s * (2 * (2 * (2 * s + 1))) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * ((s + 1) * (2 * s + 2).choose (s + 1)) := by rw [h]; ring
      _ = 2 * (2 * s + 2).choose (s + 1) * (s + 1) := by ring
  have eb_two_mul_eq : ∀ (s : ℕ), eb s (2 * s) = (s : ℝ) * (((6 * s).choose (s - 1) : ℝ) * ((6 * s).choose (s - 1) : ℝ)) /
      (((2 * s).choose s : ℝ) ^ 5) := by
    clear * - eb
    intro s
    dsimp only [eb]
    rw [show 2 * s - s = s by omega]
    push_cast; ring
  have eb_two_mul_le : ∀ (s : ℕ) (hs : 1 ≤ s), eb s (2 * s) ≤ (1 / 8) * (4 / 5) ^ s := by
    clear * - central_step choose_diag_step eb eb_two_mul_eq
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => rw [eb_two_mul_eq]; norm_num [Nat.choose]
    | succ s hs ih =>
      rcases Nat.lt_or_ge s 4 with hlt | hge
      · interval_cases s <;> rw [eb_two_mul_eq] <;> norm_num [Nat.choose]
      · obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
        have hX := choose_diag_step t
        have hB := central_step (t + 1) (by omega)
        rw [eb_two_mul_eq] at ih ⊢
        simp only [show t + 1 - 1 = t by omega, show t + 1 + 1 - 1 = t + 1 by omega,
          show 6 * (t + 1 + 1) = 6 * t + 12 by ring, show 6 * (t + 1) = 6 * t + 6 by ring,
          show 2 * (t + 1 + 1) = 2 * (t + 1) + 2 by ring] at ih ⊢
        set X : ℝ := ((6 * t + 6).choose t : ℝ)
        set X' : ℝ := ((6 * t + 12).choose (t + 1) : ℝ)
        set B : ℝ := ((2 * (t + 1)).choose (t + 1) : ℝ)
        set B' : ℝ := ((2 * (t + 1) + 2).choose (t + 1 + 1) : ℝ)
        have hXR : 15625 * X' ≤ 279936 * X := by simp only [X, X']; exact_mod_cast hX
        have hBR : 7 * B ≤ 2 * B' := by simp only [B, B']; exact_mod_cast hB
        have hBpos : 0 < B := by simp only [B]; exact_mod_cast Nat.choose_pos (by omega)
        have hB'pos : 0 < B' := by linarith
        have hX'0 : 0 ≤ X' := by positivity
        have hX0 : 0 ≤ X := by positivity
        have ht : (3 : ℝ) ≤ t := by exact_mod_cast (show 3 ≤ t by omega)
        clear_value X X' B B'
        have hratio : ((t + 1 + 1 : ℕ) : ℝ) * (X' * X') / B' ^ 5 ≤
            (4 / 5) * (((t + 1 : ℕ) : ℝ) * (X * X) / B ^ 5) := by
          rw [div_le_iff₀ (by positivity),
            show 4 / 5 * (((t + 1 : ℕ) : ℝ) * (X * X) / B ^ 5) * B' ^ 5 =
              4 / 5 * (((t + 1 : ℕ) : ℝ) * (X * X)) * B' ^ 5 / B ^ 5 by ring,
            le_div_iff₀ (by positivity)]
          push_cast
          have h1 : X' * X' ≤ (279936 / 15625) ^ 2 * (X * X) := by
            have : X' ≤ 279936 / 15625 * X := by linarith
            nlinarith
          have h2 : B ^ 5 ≤ (2 / 7) ^ 5 * B' ^ 5 := by
            rw [← mul_pow]; exact pow_le_pow_left₀ hBpos.le (by linarith) 5
          have h3 : (t : ℝ) + 1 + 1 ≤ 5 / 4 * (t + 1) := by linarith
          calc ((t : ℝ) + 1 + 1) * (X' * X') * B ^ 5
              ≤ (5 / 4 * (t + 1)) * ((279936 / 15625) ^ 2 * (X * X)) * ((2 / 7) ^ 5 * B' ^ 5) := by
                have hT : (0 : ℝ) ≤ t + 1 + 1 := by linarith
                have hXX : 0 ≤ X' * X' := mul_nonneg hX'0 hX'0
                exact mul_le_mul (mul_le_mul h3 h1 hXX (by linarith)) h2 (by positivity)
                  (by positivity)
            _ = ((5 / 4) * (279936 / 15625) ^ 2 * (2 / 7) ^ 5) * ((t + 1) * (X * X) * B' ^ 5) := by
                ring
            _ ≤ (4 / 5) * ((t + 1) * (X * X) * B' ^ 5) := by
                refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = 4 / 5 * ((t + 1) * (X * X)) * B' ^ 5 := by ring
        calc ((t + 1 + 1 : ℕ) : ℝ) * (X' * X') / B' ^ 5
            ≤ (4 / 5) * (((t + 1 : ℕ) : ℝ) * (X * X) / B ^ 5) := hratio
          _ ≤ (4 / 5) * ((1 / 8) * (4 / 5) ^ (t + 1)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = 1 / 8 * (4 / 5) ^ (t + 1 + 1) := by ring
  have card_bad_le_real : ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) (hs : 1 ≤ #S) (hH : 2 * #S ≤ Fintype.card V), (#(univ.filter fun π : Fin 6 → Equiv.Perm V => outc π S < #S) : ℝ) ≤
      ((Fintype.card V).factorial : ℝ) ^ 6 * eb #S (Fintype.card V) /
        ((Fintype.card V).choose #S : ℝ) := by
    clear * - card_bad_le eb outc sum_choose_mul_le
    intro V _ _ S hs hH
    set H := Fintype.card V
    set s := #S
    have h := card_bad_le 6 S
    have h2 := sum_choose_mul_le (a := 6 * (H - s)) (b := 6 * s) hs (by omega) (by omega)
    have hC : 0 < H.choose s := Nat.choose_pos (by omega)
    have hCR : (0 : ℝ) < (H.choose s : ℝ) := by exact_mod_cast hC
    have h3 : #(univ.filter fun π : Fin 6 → Equiv.Perm V => outc π S < s) * (H.choose s) ^ 6 ≤
        H.factorial ^ 6 * (s * ((6 * (H - s)).choose (s - 1) * (6 * s).choose (s - 1))) :=
      h.trans (Nat.mul_le_mul_left _ h2)
    have h3R : (#(univ.filter fun π : Fin 6 → Equiv.Perm V => outc π S < s) : ℝ) *
        (H.choose s : ℝ) ^ 6 ≤ (H.factorial : ℝ) ^ 6 * ((s : ℝ) *
          (((6 * (H - s)).choose (s - 1) * (6 * s).choose (s - 1) : ℕ) : ℝ)) := by
      exact_mod_cast h3
    dsimp only [eb]
    rw [le_div_iff₀ hCR]
    calc (#(univ.filter fun π : Fin 6 → Equiv.Perm V => outc π S < s) : ℝ) * (H.choose s : ℝ)
        = (#(univ.filter fun π : Fin 6 → Equiv.Perm V => outc π S < s) : ℝ) *
            (H.choose s : ℝ) ^ 6 / (H.choose s : ℝ) ^ 5 := by
          field_simp
      _ ≤ (H.factorial : ℝ) ^ 6 * ((s : ℝ) *
            (((6 * (H - s)).choose (s - 1) * (6 * s).choose (s - 1) : ℕ) : ℝ)) /
            (H.choose s : ℝ) ^ 5 := by gcongr
      _ = (H.factorial : ℝ) ^ 6 * ((s : ℝ) *
            (((6 * (H - s)).choose (s - 1) * (6 * s).choose (s - 1) : ℕ) : ℝ) /
            (H.choose s : ℝ) ^ 5) := by ring
  have geom_le_five : ∀ (n : ℕ), ∑ s ∈ Icc 1 n, (1 / 8 : ℝ) * (4 / 5) ^ s ≤ 5 / 8 := by
    clear * -
    intro n
    have hsub : Icc 1 n ⊆ range (n + 1) := by
      intro x hx; simp only [mem_Icc] at hx; simp only [mem_range]; omega
    calc ∑ s ∈ Icc 1 n, (1 / 8 : ℝ) * (4 / 5) ^ s
        ≤ ∑ s ∈ range (n + 1), (1 / 8 : ℝ) * (4 / 5) ^ s :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (1 / 8) * ∑ s ∈ range (n + 1), (4 / 5 : ℝ) ^ s := by rw [mul_sum]
      _ ≤ (1 / 8) * 5 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [geom_sum_eq (by norm_num)]
          have : (0 : ℝ) ≤ (4 / 5) ^ (n + 1) := by positivity
          rw [div_le_iff_of_neg (by norm_num)]
          linarith
      _ = 5 / 8 := by norm_num
  have exists_perm6 : ∀ {V : Type} [Fintype V] [DecidableEq V], ∃ π : Fin 6 → Equiv.Perm V, ∀ S : Finset V, 2 * #S ≤ Fintype.card V → #S ≤ outc π S := by
    clear * - card_bad_le_real eb eb_le_two_mul eb_two_mul_le exists_not_of_card_lt geom_le_five outc
    intro V _ _
    set H := Fintype.card V
    let Sset : Finset (Finset V) := univ.filter fun S => 1 ≤ #S ∧ 2 * #S ≤ H
    let P : (Fin 6 → Equiv.Perm V) → Prop := fun π => ∃ S ∈ Sset, outc π S < #S
    have hsub : univ.filter P ⊆
        Sset.biUnion fun S => univ.filter fun π : Fin 6 → Equiv.Perm V => outc π S < #S := by
      intro π hπ
      simp only [mem_filter, mem_univ, true_and, P] at hπ
      obtain ⟨S, hS, h⟩ := hπ
      exact mem_biUnion.mpr ⟨S, hS, by simp [h]⟩
    have hcard : (#(univ.filter P) : ℝ) ≤
        ∑ S ∈ Sset, ((H.factorial : ℝ) ^ 6 * eb #S H / (H.choose #S : ℝ)) := by
      have := (card_le_card hsub).trans card_biUnion_le
      have hR : (#(univ.filter P) : ℝ) ≤
          ∑ S ∈ Sset, (#(univ.filter fun π : Fin 6 → Equiv.Perm V => outc π S < #S) : ℝ) := by
        exact_mod_cast this
      refine hR.trans (Finset.sum_le_sum fun S hS => ?_)
      simp only [Sset, mem_filter, mem_univ, true_and] at hS
      exact card_bad_le_real S hS.1 hS.2
    have hmaps : Set.MapsTo (fun S : Finset V => #S) ↑Sset ↑(Icc 1 (H / 2)) := by
      intro S hS
      simp only [Sset, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS
      simp only [coe_Icc, Set.mem_Icc]; omega
    have hgroup : ∑ S ∈ Sset, ((H.factorial : ℝ) ^ 6 * eb #S H / (H.choose #S : ℝ)) ≤
        ∑ s ∈ Icc 1 (H / 2), (H.factorial : ℝ) ^ 6 * ((1 / 8) * (4 / 5) ^ s) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum fun s hs => ?_
      simp only [mem_Icc] at hs
      have hfib : ∀ S ∈ Sset.filter (fun S => #S = s),
          (H.factorial : ℝ) ^ 6 * eb #S H / (H.choose #S : ℝ) =
            (H.factorial : ℝ) ^ 6 * eb s H / (H.choose s : ℝ) := by
        intro S hS; rw [(mem_filter.mp hS).2]
      rw [Finset.sum_congr rfl hfib, sum_const, nsmul_eq_mul]
      have hcardS : #(Sset.filter fun S => #S = s) ≤ H.choose s := by
        calc #(Sset.filter fun S => #S = s) ≤ #(powersetCard s (univ : Finset V)) := by
              refine card_le_card fun S hS => ?_
              simp only [mem_filter] at hS
              exact mem_powersetCard.mpr ⟨subset_univ _, hS.2⟩
          _ = H.choose s := by rw [card_powersetCard, card_univ]
      have hC : (0 : ℝ) < (H.choose s : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
      have heb : eb s H ≤ (1 / 8) * (4 / 5) ^ s :=
        (eb_le_two_mul s H hs.1 (by omega)).trans (eb_two_mul_le s hs.1)
      have heb0 : 0 ≤ eb s H := by dsimp only [eb]; positivity
      calc (#(Sset.filter fun S => #S = s) : ℝ) * ((H.factorial : ℝ) ^ 6 * eb s H /
            (H.choose s : ℝ))
          ≤ (H.choose s : ℝ) * ((H.factorial : ℝ) ^ 6 * eb s H / (H.choose s : ℝ)) := by
            gcongr
        _ = (H.factorial : ℝ) ^ 6 * eb s H := by field_simp; try ring
        _ ≤ (H.factorial : ℝ) ^ 6 * ((1 / 8) * (4 / 5) ^ s) := by gcongr
    have htot : (#(univ.filter P) : ℝ) < (Fintype.card (Fin 6 → Equiv.Perm V) : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
      have hF : (1 : ℝ) ≤ (H.factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero H)
      have hsum := geom_le_five (H / 2)
      calc (#(univ.filter P) : ℝ)
          ≤ ∑ s ∈ Icc 1 (H / 2), (H.factorial : ℝ) ^ 6 * ((1 / 8) * (4 / 5) ^ s) :=
            hcard.trans hgroup
        _ = (H.factorial : ℝ) ^ 6 * ∑ s ∈ Icc 1 (H / 2), (1 / 8 : ℝ) * (4 / 5) ^ s := by
            rw [mul_sum]
        _ ≤ (H.factorial : ℝ) ^ 6 * (5 / 8) := by gcongr
        _ < (H.factorial : ℝ) ^ 6 := by
            have : (0 : ℝ) < (H.factorial : ℝ) ^ 6 := by positivity
            linarith
        _ = ((H.factorial ^ 6 : ℕ) : ℝ) := by push_cast; ring
    have hlt : #(univ.filter P) < Fintype.card (Fin 6 → Equiv.Perm V) := by exact_mod_cast htot
    obtain ⟨π, hπ⟩ := exists_not_of_card_lt P hlt
    refine ⟨π, fun S hS => ?_⟩
    by_contra hcon
    push Not at hcon
    have h1 : 1 ≤ #S := by
      rcases Nat.eq_zero_or_pos #S with h0 | h0
      · rw [h0] at hcon; exact absurd hcon (Nat.not_lt_zero _)
      · exact h0
    exact hπ ⟨S, mem_filter.mpr ⟨mem_univ _, h1, hS⟩, hcon⟩
  have outc_eq_cut : ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (π : Fin k → Equiv.Perm V) (S : Finset V), cut (fun p : Fin k × V => p.2) (fun p => π p.1 p.2) univ S = (outc π S : ℤ) := by
    clear * - cut cut_eq_card outc
    intro V _ _ k π S
    rw [cut_eq_card]
    congr 1
    dsimp only [outc]
    rw [← univ_product_univ, card_filter, sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← card_filter]
    have : S.map (π i).toEmbedding \ S = (S.filter fun z => π i z ∉ S).map (π i).toEmbedding := by
      ext y
      simp only [mem_sdiff, mem_map, mem_filter, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hy⟩; exact ⟨a, ⟨ha, hy⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hy⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hy⟩
    rw [this, card_map]
    congr 1
    ext z; simp
  have exists_skeleton6 : ∀ {V : Type} [Fintype V] [DecidableEq V], ∃ π : Fin 6 → Equiv.Perm V,
      (∀ z, net (fun p : Fin 6 × V => p.2) (fun p => π p.1 p.2)
          (univ.filter fun p : Fin 6 × V => p.2 ≠ π p.1 p.2) z = 0) ∧
      ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
        (S.card : ℤ) ≤ cut (fun p : Fin 6 × V => p.2) (fun p => π p.1 p.2)
          (univ.filter fun p : Fin 6 × V => p.2 ≠ π p.1 p.2) S := by
    clear * - cut cut_filter_loop exists_perm6 net net_filter_loop outc_eq_cut perm_net_zero
    intro V _ _
    obtain ⟨π, hπ⟩ := exists_perm6 (V := V)
    refine ⟨π, fun z => ?_, fun S hS => ?_⟩
    · rw [net_filter_loop (fun p : Fin 6 × V => p.2) (fun p => π p.1 p.2)]
      exact perm_net_zero π z
    · rw [cut_filter_loop (fun p : Fin 6 × V => p.2) (fun p => π p.1 p.2), outc_eq_cut]
      exact_mod_cast hπ S hS
  exact @exists_skeleton6

open Classical Finset in
set_option maxHeartbeats 400000000 in
theorem P_route :
    let wout := fun {V α : Type} [DecidableEq V] (tl hd : α → V) (E : Finset α) (w : α → ℤ) (S : Finset V) => (∑ a ∈ E, if tl a ∈ S ∧ hd a ∉ S then w a else 0 : ℤ)
    let wnet := fun {V α : Type} [DecidableEq V] (tl hd : α → V) (E : Finset α) (w : α → ℤ) (z : V) => (∑ a ∈ E, ((if tl a = z then w a else 0) - (if hd a = z then w a else 0)) : ℤ)
    let cut := fun {V α : Type} [DecidableEq V] (tl hd : α → V) (E : Finset α) (S : Finset V) => (wout tl hd E (fun _ => 1) S : ℤ)
    let net := fun {V α : Type} [DecidableEq V] (tl hd : α → V) (F : Finset α) (z : V) => (wnet tl hd F (fun _ => 1) z : ℤ)
    ∀ {V α : Type} [Fintype V] [DecidableEq V] [DecidableEq α] (tl hd : α → V) {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (E : Finset α)
        (hE : ∀ z, net tl hd E z = 0)
        (hexp : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V → (S.card : ℤ) ≤ cut tl hd E S)
        (R : Finset ι) (D : Finset κ) (hRD : R.card ≤ D.card) (b : ι → V → ℤ)
        (hb : ∀ l ∈ R, ∀ z, |b l z| ≤ 1) (hsum : ∀ l ∈ R, ∑ z, b l z = 0)
        (hbal : ∀ z, ∑ l ∈ R, b l z = 0), ∃ f : ι → Finset α, ∃ g : κ → Finset α,
          (∀ l, f l ⊆ E) ∧ (∀ l ∈ R, ∀ z, net tl hd (f l) z = b l z) ∧
          (∀ j, g j ⊆ E) ∧ (∀ j z, net tl hd (g j) z = 0) ∧
          ∀ a ∈ E, (D.filter fun j => a ∈ g j).card = (R.filter fun l => a ∈ f l).card := by
  intro wout wnet cut net
  classical
  let win := fun {V α : Type} [DecidableEq V] (tl hd : α → V) (E : Finset α) (w : α → ℤ) (S : Finset V) => (∑ a ∈ E, if hd a ∈ S ∧ tl a ∉ S then w a else 0 : ℤ)
  have sum_wnet : ∀ {V α : Type} [DecidableEq V] (tl hd : α → V) (E : Finset α) (w : α → ℤ) (S : Finset V), ∑ z ∈ S, wnet tl hd E w z = wout tl hd E w S - win tl hd E w S := by
    clear * - win wnet wout
    intro V α _ tl hd E w S
    dsimp only [wnet, wout, win]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    by_cases h1 : tl a ∈ S <;> by_cases h2 : hd a ∈ S <;> simp [h1, h2]
  have net_empty : ∀ {V α : Type} [DecidableEq V] (tl hd : α → V) (z : V), net tl hd (∅ : Finset α) z = 0 := by
    clear * - net wnet
    intro V α _ tl hd z
    simp [net, wnet]
  have net_insert : ∀ {V α : Type} [DecidableEq V] (tl hd : α → V) [DecidableEq α] {F : Finset α} {a : α} (ha : a ∉ F) (z : V), net tl hd (insert a F) z =
      net tl hd F z + (if tl a = z then 1 else 0) - (if hd a = z then 1 else 0) := by
    clear * - net wnet
    intro V α _ tl hd _ F a ha z
    dsimp only [net, wnet]
    rw [Finset.sum_insert ha]; ring
  have cut_insert : ∀ {V α : Type} [DecidableEq V] (tl hd : α → V) [DecidableEq α] {E : Finset α} {a : α} (ha : a ∉ E) (S : Finset V), cut tl hd (insert a E) S = cut tl hd E S + (if tl a ∈ S ∧ hd a ∉ S then 1 else 0) := by
    clear * - cut wout
    intro V α _ tl hd _ E a ha S
    dsimp only [cut, wout]
    rw [Finset.sum_insert ha]; ring
  have wnet_union : ∀ {V α : Type} [DecidableEq V] (tl hd : α → V) [DecidableEq α] {A B : Finset α} (h : Disjoint A B) (w : α → ℤ) (z : V), wnet tl hd (A ∪ B) w z = wnet tl hd A w z + wnet tl hd B w z := by
    clear * - wnet
    intro V α _ tl hd _ A B h w z
    dsimp only [wnet]; rw [Finset.sum_union h]
  have wnet_subset : ∀ {V α : Type} [DecidableEq V] (tl hd : α → V) [DecidableEq α] {G E : Finset α} (hGE : G ⊆ E) (w : α → ℤ) (z : V), wnet tl hd E (fun a => if a ∈ G then w a else 0) z = wnet tl hd G w z := by
    clear * - wnet
    intro V α _ tl hd _ G E hGE w z
    dsimp only [wnet]
    rw [← Finset.sum_subset hGE]
    · exact Finset.sum_congr rfl fun a ha => by simp [ha]
    · intro a _ ha; simp [ha]
  have wnet_sub : ∀ {V α : Type} [DecidableEq V] (tl hd : α → V) (E : Finset α) (w₁ w₂ : α → ℤ) (z : V), wnet tl hd E (fun a => w₁ a - w₂ a) z = wnet tl hd E w₁ z - wnet tl hd E w₂ z := by
    clear * - wnet
    intro V α _ tl hd E w₁ w₂ z
    dsimp only [wnet]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  have wnet_sum : ∀ {V α : Type} [DecidableEq V] (tl hd : α → V) {ι : Type} (E : Finset α) (R : Finset ι) (w : ι → α → ℤ) (z : V), wnet tl hd E (fun a => ∑ l ∈ R, w l a) z = ∑ l ∈ R, wnet tl hd E (w l) z := by
    clear * - wnet
    intro V α _ tl hd ι E R w z
    dsimp only [wnet]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.sum_sub_distrib]
    split_ifs <;> simp
  have cut_submod : ∀ {V α : Type} [DecidableEq V] (tl hd : α → V) (E : Finset α) (S₁ S₂ : Finset V), cut tl hd E (S₁ ∩ S₂) + cut tl hd E (S₁ ∪ S₂) ≤ cut tl hd E S₁ + cut tl hd E S₂ := by
    clear * - cut wout
    intro V α _ tl hd E S₁ S₂
    dsimp only [cut, wout]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases h1 : tl a ∈ S₁ <;> by_cases h2 : tl a ∈ S₂ <;> by_cases h3 : hd a ∈ S₁ <;>
      by_cases h4 : hd a ∈ S₂ <;> simp [h1, h2, h3, h4]
  have gale : ∀ {V α : Type} [Fintype V] [DecidableEq V] [DecidableEq α] (tl hd : α → V) (E : Finset α) (b : V → ℤ) (hsum : ∑ z, b z = 0)
    (hcut : ∀ S : Finset V, ∑ z ∈ S, b z ≤ cut tl hd E S), ∃ F ⊆ E, ∀ z, net tl hd F z = b z := by
    clear * - cut cut_insert cut_submod net net_empty net_insert wout
    intro V α _ _ _ tl hd E b hsum hcut
    induction E using Finset.induction_on generalizing b with
    | empty =>
      have hle : ∀ z ∈ (Finset.univ : Finset V), b z ≤ 0 := by
        intro z _
        have := hcut {z}
        simpa [cut, wout] using this
      have h0 := (Finset.sum_eq_zero_iff_of_nonpos hle).1 hsum
      exact ⟨∅, le_rfl, fun z => by rw [net_empty, h0 z (Finset.mem_univ z)]⟩
    | @insert a E ha ih =>
      by_cases hdel : ∀ S : Finset V, ∑ z ∈ S, b z ≤ cut tl hd E S
      · obtain ⟨F, hF, hnet⟩ := ih b hsum hdel
        exact ⟨F, hF.trans (Finset.subset_insert _ _), hnet⟩
      set b' : V → ℤ := fun z => b z - (if tl a = z then 1 else 0) + (if hd a = z then 1 else 0)
        with hb'
      have hS' : ∀ S : Finset V, ∑ z ∈ S, b' z =
          ∑ z ∈ S, b z - (if tl a ∈ S then 1 else 0) + (if hd a ∈ S then 1 else 0) := by
        intro S
        simp only [hb', Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq]
      by_cases hforce : ∀ S : Finset V, ∑ z ∈ S, b' z ≤ cut tl hd E S
      · have hsum' : ∑ z, b' z = 0 := by
          rw [hS' Finset.univ, hsum]; simp
        obtain ⟨F, hF, hnet⟩ := ih b' hsum' hforce
        have haF : a ∉ F := fun h => ha (hF h)
        refine ⟨insert a F, Finset.insert_subset_insert _ hF, fun z => ?_⟩
        rw [net_insert tl hd haF, hnet z, hb']; ring
      exfalso
      push Not at hdel hforce
      obtain ⟨S₁, h₁⟩ := hdel
      obtain ⟨S₂, h₂⟩ := hforce
      rw [hS'] at h₂
      have g1 := hcut S₁
      have g2 := hcut S₂
      have gi := hcut (S₁ ∩ S₂)
      have gu := hcut (S₁ ∪ S₂)
      rw [cut_insert tl hd ha] at g1 g2 gi gu
      have hsub := cut_submod tl hd E S₁ S₂
      have hui := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := b)
      simp only [Finset.mem_inter, Finset.mem_union] at gi gu
      by_cases p1 : tl a ∈ S₁ <;> by_cases p2 : tl a ∈ S₂ <;> by_cases q1 : hd a ∈ S₁ <;>
        by_cases q2 : hd a ∈ S₂ <;> simp only [p1, p2, q1, q2] at g1 g2 gi gu h₂ <;>
        simp at g1 g2 gi gu h₂ <;> linarith
  have win_eq_wout_compl : ∀ {V α : Type} [Fintype V] [DecidableEq V] (tl hd : α → V) (E : Finset α) (w : α → ℤ) (S : Finset V), win tl hd E w S = wout tl hd E w Sᶜ := by
    clear * - win wout
    intro V α _ _ tl hd E w S
    dsimp only [win, wout]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [and_comm]
  have cut_compl : ∀ {V α : Type} [Fintype V] [DecidableEq V] (tl hd : α → V) (E : Finset α) (hE : ∀ z, net tl hd E z = 0) (S : Finset V), cut tl hd E S = cut tl hd E Sᶜ := by
    clear * - cut net sum_wnet win_eq_wout_compl wnet
    intro V α _ _ tl hd E hE S
    have h := sum_wnet tl hd E (fun _ => 1) S
    have h0 : ∑ z ∈ S, wnet tl hd E (fun _ => 1) z = 0 :=
      Finset.sum_eq_zero fun z _ => hE z
    rw [h0, win_eq_wout_compl] at h
    dsimp only [cut]; linarith
  have cut_min_of_expansion : ∀ {V α : Type} [Fintype V] [DecidableEq V] (tl hd : α → V) (E : Finset α) (hE : ∀ z, net tl hd E z = 0)
    (hexp : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V → (S.card : ℤ) ≤ cut tl hd E S)
    (S : Finset V), min (S.card : ℤ) ((Fintype.card V : ℤ) - S.card) ≤ cut tl hd E S := by
    clear * - cut cut_compl net
    intro V α _ _ tl hd E hE hexp S
    by_cases h : 2 * S.card ≤ Fintype.card V
    · exact (min_le_left _ _).trans (hexp S h)
    · have hc := Finset.card_compl S
      have h2 : 2 * Sᶜ.card ≤ Fintype.card V := by
        have := Finset.card_le_univ S
        omega
      have := hexp Sᶜ h2
      rw [cut_compl tl hd E hE S]
      refine (min_le_right _ _).trans ?_
      rw [hc, Nat.cast_sub (Finset.card_le_univ S)] at this
      exact this
  have demand_le_min : ∀ {V : Type} [Fintype V] [DecidableEq V] (b : V → ℤ) (hb : ∀ z, |b z| ≤ 1) (hsum : ∑ z, b z = 0)
    (S : Finset V), ∑ z ∈ S, b z ≤ min (S.card : ℤ) ((Fintype.card V : ℤ) - S.card) := by
    clear * -
    intro V _ _ b hb hsum S
    have hup : ∀ T : Finset V, ∑ z ∈ T, b z ≤ T.card := by
      intro T
      have := Finset.sum_le_sum (s := T) (fun z _ => (abs_le.1 (hb z)).2)
      simpa using this
    have hlo : ∀ T : Finset V, -(T.card : ℤ) ≤ ∑ z ∈ T, b z := by
      intro T
      have := Finset.sum_le_sum (s := T) (fun z _ => (abs_le.1 (hb z)).1)
      simpa using this
    refine le_min (hup S) ?_
    have hc : ∑ z ∈ S, b z + ∑ z ∈ Sᶜ, b z = ∑ z, b z := Finset.sum_add_sum_compl S b
    have h1 := hlo Sᶜ
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ S)] at h1
    linarith
  have circ_split : ∀ {V α : Type} [Fintype V] [DecidableEq V] [DecidableEq α] (tl hd : α → V) (E : Finset α) (F : α → ℤ) (k : ℕ)
    (hF : ∀ a ∈ E, 0 ≤ F a ∧ F a ≤ k + 1) (hc : ∀ z, wnet tl hd E F z = 0), ∃ g ⊆ E, (∀ z, net tl hd g z = 0) ∧
      ∀ a ∈ E, (if a ∈ g then 1 else 0) ≤ F a ∧ F a ≤ k + (if a ∈ g then 1 else 0) := by
    clear * - cut gale net sum_wnet win wnet wnet_union wout
    intro V α _ _ _ tl hd E F k hF hc
    set L := E.filter fun a => F a = k + 1 with hL
    set M := E.filter fun a => 1 ≤ F a ∧ F a ≤ k with hM
    set b : V → ℤ := fun z => -net tl hd L z with hb
    have hsum : ∑ z, b z = 0 := by
      simp only [hb, Finset.sum_neg_distrib, net]
      rw [sum_wnet]; simp [wout, win]
    have hcut : ∀ S : Finset V, ∑ z ∈ S, b z ≤ cut tl hd M S := by
      intro S
      simp only [hb, Finset.sum_neg_distrib, net]
      rw [sum_wnet]
      have h0 := sum_wnet tl hd E F S
      rw [Finset.sum_eq_zero fun z _ => hc z] at h0
      have hin : ((k : ℤ) + 1) * win tl hd L (fun _ => 1) S ≤ win tl hd E F S := by
        dsimp only [win]; rw [hL, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_le_sum fun a ha => ?_
        obtain ⟨h0, h1⟩ := hF a ha
        split_ifs <;> nlinarith
      have hout : wout tl hd E F S ≤
          ((k : ℤ) + 1) * (wout tl hd L (fun _ => 1) S + cut tl hd M S) := by
        dsimp only [cut, wout]; rw [hL, hM, Finset.sum_filter, Finset.sum_filter,
          ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun a ha => ?_
        obtain ⟨h0, h1⟩ := hF a ha
        split_ifs <;> first | nlinarith | omega
      have hk : (0 : ℤ) < k + 1 := by positivity
      have : ((k : ℤ) + 1) * win tl hd L (fun _ => 1) S ≤
          ((k : ℤ) + 1) * (wout tl hd L (fun _ => 1) S + cut tl hd M S) := by linarith
      have := le_of_mul_le_mul_left this hk
      linarith
    obtain ⟨G, hGM, hG⟩ := gale tl hd M b hsum hcut
    have hdisj : Disjoint L G := by
      rw [Finset.disjoint_left]
      intro a haL haG
      have h1 := (Finset.mem_filter.1 haL).2
      have h2 := (Finset.mem_filter.1 (hGM haG)).2
      omega
    refine ⟨L ∪ G, Finset.union_subset (Finset.filter_subset _ _)
      (hGM.trans (Finset.filter_subset _ _)), fun z => ?_, fun a ha => ?_⟩
    · dsimp only [net]; rw [wnet_union tl hd hdisj]
      have := hG z; simp only [hb, net] at this; linarith
    · have := hF a ha
      by_cases haL : a ∈ L
      · have : F a = k + 1 := (Finset.mem_filter.1 haL).2
        simp [haL]; omega
      · have hne : F a ≠ k + 1 := fun h => haL (Finset.mem_filter.2 ⟨ha, h⟩)
        by_cases haG : a ∈ G
        · have := (Finset.mem_filter.1 (hGM haG)).2
          simp [haL, haG]; omega
        · simp [haL, haG]; omega
  have circ_decomp : ∀ {V α : Type} [Fintype V] [DecidableEq V] [DecidableEq α] (tl hd : α → V) {κ : Type} [DecidableEq κ] (E : Finset α) (D : Finset κ) (F : α → ℤ)
    (hF : ∀ a ∈ E, 0 ≤ F a ∧ F a ≤ D.card) (hc : ∀ z, wnet tl hd E F z = 0), ∃ g : κ → Finset α, (∀ j, g j ⊆ E) ∧ (∀ j z, net tl hd (g j) z = 0) ∧
      ∀ a ∈ E, ((D.filter fun j => a ∈ g j).card : ℤ) = F a := by
    clear * - circ_split net net_empty wnet wnet_sub wnet_subset
    intro V α _ _ _ tl hd κ _ E D F hF hc
    induction D using Finset.induction_on generalizing F with
    | empty =>
      refine ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ z => net_empty tl hd z,
        fun a ha => ?_⟩
      have := hF a ha; simp at this ⊢; omega
    | @insert d D hd' ih =>
      rw [Finset.card_insert_of_notMem hd'] at hF
      obtain ⟨g₀, hg₀E, hg₀, hg₀F⟩ := circ_split tl hd E F D.card (by
        intro a ha; have := hF a ha; push_cast at this; exact this) hc
      set F' : α → ℤ := fun a => F a - (if a ∈ g₀ then 1 else 0) with hF'
      have hF'b : ∀ a ∈ E, 0 ≤ F' a ∧ F' a ≤ D.card := by
        intro a ha; have := hg₀F a ha; simp only [hF']; constructor <;> linarith [this.1, this.2]
      have hc' : ∀ z, wnet tl hd E F' z = 0 := by
        intro z
        rw [hF', wnet_sub, hc z, wnet_subset tl hd hg₀E]
        have := hg₀ z; unfold net at this; rw [this]; simp
      obtain ⟨g, hgE, hg, hgF⟩ := ih F' hF'b hc'
      refine ⟨fun j => if j = d then g₀ else g j, fun j => ?_, fun j z => ?_, fun a ha => ?_⟩
      · dsimp only; split_ifs; exacts [hg₀E, hgE j]
      · dsimp only; split_ifs; exacts [hg₀ z, hg j z]
      · have hfilt : (D.filter fun j => a ∈ (if j = d then g₀ else g j)) =
            D.filter fun j => a ∈ g j := by
          refine Finset.filter_congr fun j hj => ?_
          have : j ≠ d := fun h => hd' (h ▸ hj)
          simp [this]
        rw [Finset.filter_insert]; simp only [hfilt, ↓reduceIte]
        have := hgF a ha
        by_cases hag : a ∈ g₀
        · rw [if_pos hag, Finset.card_insert_of_notMem (fun h => hd' (Finset.mem_filter.1 h).1)]
          push_cast; rw [this, hF']; simp [hag]
        · rw [if_neg hag, this, hF']; simp [hag]
  have route : ∀ {V α : Type} [Fintype V] [DecidableEq V] [DecidableEq α] (tl hd : α → V) {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (E : Finset α) (R : Finset ι)
    (D : Finset κ) (hRD : R.card ≤ D.card) (b : ι → V → ℤ)
    (hsum : ∀ l ∈ R, ∑ z, b l z = 0)
    (hcut : ∀ l ∈ R, ∀ S : Finset V, ∑ z ∈ S, b l z ≤ cut tl hd E S)
    (hbal : ∀ z, ∑ l ∈ R, b l z = 0), ∃ f : ι → Finset α, ∃ g : κ → Finset α,
      (∀ l, f l ⊆ E) ∧ (∀ l ∈ R, ∀ z, net tl hd (f l) z = b l z) ∧
      (∀ j, g j ⊆ E) ∧ (∀ j z, net tl hd (g j) z = 0) ∧
      ∀ a ∈ E, (D.filter fun j => a ∈ g j).card = (R.filter fun l => a ∈ f l).card := by
    clear * - circ_decomp cut gale net wnet wnet_subset wnet_sum
    intro V α _ _ _ tl hd ι κ _ _ E R D hRD b hsum hcut hbal
    have hex : ∀ l, ∃ F ⊆ E, l ∈ R → ∀ z, net tl hd F z = b l z := by
      intro l
      by_cases hl : l ∈ R
      · obtain ⟨F, hF, h⟩ := gale tl hd E (b l) (hsum l hl) (hcut l hl)
        exact ⟨F, hF, fun _ => h⟩
      · exact ⟨∅, Finset.empty_subset _, fun h => absurd h hl⟩
    choose f hfE hf using hex
    set F : α → ℤ := fun a => ∑ l ∈ R, (fun a => if a ∈ f l then (1 : ℤ) else 0) a with hFdef
    have hFcard : ∀ a, F a = ((R.filter fun l => a ∈ f l).card : ℤ) := by
      intro a; simp [hFdef]
    have hc : ∀ z, wnet tl hd E F z = 0 := by
      intro z
      rw [hFdef, wnet_sum]
      refine (Finset.sum_congr rfl fun l hl => ?_).trans (hbal z)
      rw [wnet_subset tl hd (hfE l)]
      exact hf l hl z
    have hFb : ∀ a ∈ E, 0 ≤ F a ∧ F a ≤ D.card := by
      intro a _
      rw [hFcard]
      exact ⟨by positivity, by exact_mod_cast (Finset.card_filter_le _ _).trans hRD⟩
    obtain ⟨g, hgE, hg, hgF⟩ := circ_decomp tl hd E D F hFb hc
    refine ⟨f, g, hfE, hf, hgE, hg, fun a ha => ?_⟩
    have := hgF a ha
    rw [hFcard] at this
    exact_mod_cast this
  have route_expander : ∀ {V α : Type} [Fintype V] [DecidableEq V] [DecidableEq α] (tl hd : α → V) {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (E : Finset α)
    (hE : ∀ z, net tl hd E z = 0)
    (hexp : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V → (S.card : ℤ) ≤ cut tl hd E S)
    (R : Finset ι) (D : Finset κ) (hRD : R.card ≤ D.card) (b : ι → V → ℤ)
    (hb : ∀ l ∈ R, ∀ z, |b l z| ≤ 1) (hsum : ∀ l ∈ R, ∑ z, b l z = 0)
    (hbal : ∀ z, ∑ l ∈ R, b l z = 0), ∃ f : ι → Finset α, ∃ g : κ → Finset α,
      (∀ l, f l ⊆ E) ∧ (∀ l ∈ R, ∀ z, net tl hd (f l) z = b l z) ∧
      (∀ j, g j ⊆ E) ∧ (∀ j z, net tl hd (g j) z = 0) ∧
      ∀ a ∈ E, (D.filter fun j => a ∈ g j).card = (R.filter fun l => a ∈ f l).card := by
    clear * - cut cut_min_of_expansion demand_le_min net route
    intro V α _ _ _ tl hd ι κ _ _ E hE hexp R D hRD b hb hsum hbal
    exact 
      route tl hd E R D hRD b hsum
        (fun l hl S => (demand_le_min (b l) (hb l hl) (hsum l hl) S).trans
          (cut_min_of_expansion tl hd E hE hexp S)) hbal
  exact @route_expander

open Classical Finset in
set_option maxHeartbeats 400000000 in
theorem P_s3 :
    ∀ {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
        (l : E → X) (r : E → Y) (k : ℕ)
        (hl : ∀ x, #(univ.filter fun e => l e = x) ≤ k) (hr : ∀ y, #(univ.filter fun e => r e = y) ≤ k), ∃ col : E → Fin k, ∀ e e', e ≠ e' → col e = col e' → l e ≠ l e' ∧ r e ≠ r e' := by
  skip
  classical
  have card_edges_in : ∀ {E : Type} [Fintype E] {Z : Type} [DecidableEq Z] (g : E → Z) (d : ℕ) (hg : ∀ z, #(univ.filter fun e => g e = z) = d)
    (S : Finset Z), #(univ.filter fun e => g e ∈ S) = d * #S := by
    clear * -
    intro E _ Z _ g d hg S
    rw [card_eq_sum_card_fiberwise (f := g) (s := univ.filter fun e => g e ∈ S) (t := S)
      (fun e he => by simpa using he)]
    rw [sum_congr rfl (fun z hz => show #((univ.filter fun e => g e ∈ S).filter fun e => g e = z) = d from by
      rw [← hg z]; congr 1; ext e; simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hz, h⟩)]
    simp [mul_comm]
  have perfect_matching : ∀ {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E] (l : E → X) (r : E → Y) (d : ℕ) (hd : 0 < d)
    (hX : Fintype.card X = Fintype.card Y)
    (hl : ∀ x, #(univ.filter fun e => l e = x) = d) (hr : ∀ y, #(univ.filter fun e => r e = y) = d), ∃ M : Finset E, (∀ x, #(M.filter fun e => l e = x) = 1) ∧
      (∀ y, #(M.filter fun e => r e = y) = 1) := by
    clear * - card_edges_in
    intro X Y E _ _ _ l r d hd hX hl hr
    let N : X → Finset Y := fun x => univ.filter fun y => ∃ e, l e = x ∧ r e = y
    have hall : ∀ S : Finset X, #S ≤ #(S.biUnion N) := by
      intro S
      have h1 := card_edges_in l d hl S
      have h2 := card_edges_in r d hr (S.biUnion N)
      have h3 : #(univ.filter fun e => l e ∈ S) ≤ #(univ.filter fun e => r e ∈ S.biUnion N) := by
        apply card_le_card
        intro e he
        simp only [mem_filter, mem_univ, true_and, mem_biUnion] at he ⊢
        exact ⟨l e, he, by simp [N]; exact ⟨e, rfl, rfl⟩⟩
      rw [h1, h2] at h3
      exact Nat.le_of_mul_le_mul_left h3 hd
    obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).1 hall
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hX⟩
    have hex : ∀ x, ∃ e, l e = x ∧ r e = f x := fun x => by
      have := hf x; simp only [N, mem_filter, mem_univ, true_and] at this; exact this
    choose e he1 he2 using hex
    refine ⟨univ.image e, fun x => ?_, fun y => ?_⟩
    · rw [card_eq_one]
      refine ⟨e x, ?_⟩
      ext e'
      simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨⟨x', rfl⟩, h⟩
        rw [he1] at h; rw [h]
      · rintro rfl; exact ⟨⟨x, rfl⟩, he1 x⟩
    · obtain ⟨x0, hx0⟩ := hbij.2 y
      rw [card_eq_one]
      refine ⟨e x0, ?_⟩
      ext e'
      simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨⟨x', rfl⟩, h⟩
        rw [he2, ← hx0] at h
        rw [hinj h]
      · rintro rfl; exact ⟨⟨x0, rfl⟩, by rw [he2, hx0]⟩
  have subtype_card : ∀ {E : Type} [Fintype E] (Q P : E → Prop), #(univ.filter fun e' : {e // Q e} => P e'.1) = #(univ.filter fun e => Q e ∧ P e) := by
    clear * -
    intro E _ Q P
    refine card_bij (fun e' _ => e'.1) ?_ ?_ ?_
    · intro e' he; simp only [mem_filter, mem_univ, true_and] at he ⊢; exact ⟨e'.2, he⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro e he
      simp only [mem_filter, mem_univ, true_and] at he
      exact ⟨⟨e, he.1⟩, by simpa using he.2, rfl⟩
  have deg_sub : ∀ {Z : Type} [Fintype Z] {E : Type} [Fintype E] (g : E → Z) (M : Finset E) (x : Z) (d : ℕ)
    (h1 : #(M.filter fun e => g e = x) = 1) (hd : #(univ.filter fun e => g e = x) = d + 1), #(univ.filter fun e' : {e // e ∉ M} => g e'.1 = x) = d := by
    clear * - subtype_card
    intro Z _ E _ g M x d h1 hd
    rw [show #(univ.filter fun e' : {e // e ∉ M} => g e'.1 = x) =
        #(univ.filter fun e => e ∉ M ∧ g e = x) from by
      convert subtype_card (fun e => e ∉ M) (fun e => g e = x)]
    have := card_filter_add_card_filter_not (s := univ.filter fun e => g e = x) (fun e => e ∈ M)
    rw [filter_filter, filter_filter] at this
    have e1 : (univ.filter fun e => g e = x ∧ e ∈ M) = M.filter fun e => g e = x := by
      ext e; simp only [mem_filter, mem_univ, true_and]; tauto
    have e2 : (univ.filter fun e => g e = x ∧ ¬ e ∈ M) = univ.filter fun e => e ∉ M ∧ g e = x := by
      ext e; simp only [mem_filter, mem_univ, true_and]; tauto
    rw [e1, e2, hd, h1] at this
    omega
  have regular_col : ∀ (k : ℕ) (X Y E : Type) [Fintype X] [Fintype Y] [Fintype E] (l : E → X) (r : E → Y),
    Fintype.card X = Fintype.card Y → (∀ x, #(univ.filter fun e => l e = x) = k) →
    (∀ y, #(univ.filter fun e => r e = y) = k) →
    ∃ col : E → Fin k, ∀ e e', e ≠ e' → col e = col e' → l e ≠ l e' ∧ r e ≠ r e' := by
    clear * - deg_sub perfect_matching
    intro k
    induction k with
    | zero =>
      intro X Y E _ _ _ l r hX hl hr
      have hE : ∀ e : E, False := fun e => by
        have h := hl (l e)
        have : e ∈ univ.filter fun e' => l e' = l e := by simp
        rw [card_eq_zero] at h
        simp [h] at this
      exact ⟨fun e => (hE e).elim, fun e => (hE e).elim⟩
    | succ k ih =>
      intro X Y E _ _ _ l r hX hl hr
      obtain ⟨M, hM1, hM2⟩ := perfect_matching l r (k + 1) (by omega) hX hl hr
      obtain ⟨col', hcol'⟩ := ih X Y {e : E // e ∉ M} (fun e' => l e'.1) (fun e' => r e'.1) hX
        (fun x => deg_sub l M x k (hM1 x) (hl x)) (fun y => deg_sub r M y k (hM2 y) (hr y))
      refine ⟨fun e => if h : e ∈ M then Fin.last k else Fin.castSucc (col' ⟨e, h⟩), ?_⟩
      intro e e' hne hcol
      by_cases h1 : e ∈ M <;> by_cases h2 : e' ∈ M
      · constructor
        · intro hl'
          have := hM1 (l e)
          rw [card_eq_one] at this
          obtain ⟨a, ha⟩ := this
          have ea : e ∈ M.filter fun z => l z = l e := by simp [h1]
          have eb : e' ∈ M.filter fun z => l z = l e := by simp [h2, ← hl']
          rw [ha] at ea eb
          exact hne ((mem_singleton.1 ea).trans (mem_singleton.1 eb).symm)
        · intro hr'
          have := hM2 (r e)
          rw [card_eq_one] at this
          obtain ⟨a, ha⟩ := this
          have ea : e ∈ M.filter fun z => r z = r e := by simp [h1]
          have eb : e' ∈ M.filter fun z => r z = r e := by simp [h2, ← hr']
          rw [ha] at ea eb
          exact hne ((mem_singleton.1 ea).trans (mem_singleton.1 eb).symm)
      · simp [h1, h2] at hcol <;> exact absurd hcol (Fin.castSucc_lt_last _).ne'
      · simp [h1, h2] at hcol <;> exact absurd hcol (Fin.castSucc_lt_last _).ne
      · simp only [h1, h2, dif_neg, not_false_eq_true] at hcol
        have := hcol' ⟨e, h1⟩ ⟨e', h2⟩ (fun h => hne (congrArg Subtype.val h)) (Fin.castSucc_injective _ hcol)
        exact this
  have card_sigma_fst : ∀ {α : Type} [Fintype α] (m : α → ℕ) (a : α), #(univ.filter fun p : (Σ x, Fin (m x)) => p.1 = a) = m a := by
    clear * -
    intro α _ m a
    rw [card_filter]
    rw [Fintype.sum_sigma]
    simp only [sum_boole, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have s3_edge_colouring : ∀ {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    (l : E → X) (r : E → Y) (k : ℕ)
    (hl : ∀ x, #(univ.filter fun e => l e = x) ≤ k) (hr : ∀ y, #(univ.filter fun e => r e = y) ≤ k), ∃ col : E → Fin k, ∀ e e', e ≠ e' → col e = col e' → l e ≠ l e' ∧ r e ≠ r e' := by
    clear * - card_sigma_fst regular_col
    intro X Y E _ _ _ l r k hl hr
    obtain ⟨dX, hdX⟩ : ∃ dX : X → ℕ, ∀ x, dX x = #(univ.filter fun e => l e = x) := ⟨_, fun _ => rfl⟩
    obtain ⟨dY, hdY⟩ : ∃ dY : Y → ℕ, ∀ y, dY y = #(univ.filter fun e => r e = y) := ⟨_, fun _ => rfl⟩
    let l' : (E ⊕ E ⊕ (Σ x : X, Fin (k - dX x)) ⊕ (Σ y : Y, Fin (k - dY y))) → X ⊕ Y := fun e' => match e' with
      | .inl e => .inl (l e)
      | .inr (.inl e) => .inr (r e)
      | .inr (.inr (.inl p)) => .inl p.1
      | .inr (.inr (.inr p)) => .inr p.1
    let r' : (E ⊕ E ⊕ (Σ x : X, Fin (k - dX x)) ⊕ (Σ y : Y, Fin (k - dY y))) → Y ⊕ X := fun e' => match e' with
      | .inl e => .inl (r e)
      | .inr (.inl e) => .inr (l e)
      | .inr (.inr (.inl p)) => .inr p.1
      | .inr (.inr (.inr p)) => .inl p.1
    have hcard : Fintype.card (X ⊕ Y) = Fintype.card (Y ⊕ X) := by simp [add_comm]
    have hx : ∀ x, dX x ≤ k := fun x => by rw [hdX]; exact hl x
    have hy : ∀ y, dY y ≤ k := fun y => by rw [hdY]; exact hr y
    have hl' : ∀ v, #(univ.filter fun e' => l' e' = v) = k := by
      rintro (x | y)
      · simp only [card_filter, Fintype.sum_sum_type, l']
        simp
        rw [card_sigma_fst, ← hdX x]; have := hx x; omega
      · simp only [card_filter, Fintype.sum_sum_type, l']
        simp
        rw [card_sigma_fst, ← hdY y]; have := hy y; omega
    have hr' : ∀ v, #(univ.filter fun e' => r' e' = v) = k := by
      rintro (y | x)
      · simp only [card_filter, Fintype.sum_sum_type, r']
        simp
        rw [card_sigma_fst, ← hdY y]; have := hy y; omega
      · simp only [card_filter, Fintype.sum_sum_type, r']
        simp
        rw [card_sigma_fst, ← hdX x]; have := hx x; omega
    obtain ⟨col, hcol⟩ := regular_col k _ _ (E ⊕ E ⊕ (Σ x : X, Fin (k - dX x)) ⊕ (Σ y : Y, Fin (k - dY y))) l' r' hcard (fun x => by convert hl' x) (fun y => by convert hr' y)
    refine ⟨fun e => col (.inl e), fun e e' hne hc => ?_⟩
    have := hcol (.inl e) (.inl e') (fun h => hne (Sum.inl_injective h)) hc
    simpa [l', r'] using this
  exact @s3_edge_colouring

open Classical Finset in
set_option maxHeartbeats 400000000 in
theorem P_euler :
    ∀ {V : Type} [Fintype V] {Δ : ℕ} (E : V → V → Prop) (C : V → Fin Δ → Prop) (ι : V → ℕ)
        (hι : Function.Injective ι) (hsymm : ∀ u v, E u v → E v u) (hirr : ∀ v, ¬ E v v)
        (ρ : V → Fin Δ → V) (hρ : ∀ v c, C v c → E v (ρ v c))
        (hρu : ∀ v w, E v w → ∃! c, C v c ∧ ρ v c = w)
        (hev : ∀ c, Even #(univ.filter fun v => C v c)), ∃ (o : V → V → Bool) (cc : V → Fin Δ → Bool), (∀ u v, E u v → o u v = !o v u) ∧
          (∀ v c, C v c → (o v (ρ v c) = true ↔ cc v c = false)) ∧
          (∀ c, #(univ.filter fun v => C v c ∧ cc v c = true) =
            #(univ.filter fun v => C v c ∧ cc v c = false)) := by
  skip
  classical
  let tl := fun {V E : Type} (a b : E → V) (x : E × Bool) => (if x.2 then b x.1 else a x.1 : V)
  let hd := fun {V E : Type} (a b : E → V) (x : E × Bool) => (if x.2 then a x.1 else b x.1 : V)
  let degS := fun {V E : Type} (s : Finset E) (a b : E → V) (v : V) => (∑ e ∈ s, ((if a e = v then 1 else 0) + (if b e = v then 1 else 0)) : ℕ)
  let balS := fun {V E : Type} (s : Finset E) (a b : E → V) (f : E → Bool) (v : V) => (∑ e ∈ s, (if tl a b (e, f e) = v then 1 else 0) = ∑ e ∈ s, (if hd a b (e, f e) = v then 1 else 0) : Prop)
  have s5_aux : ∀ {V E : Type} [Fintype E], ∀ (n : ℕ) (s : Finset E) (a b : E → V), #s = n → (∀ v, Even (degS s a b v)) →
    ∃ f : E → Bool, ∀ v, balS s a b f v := by
    clear * - balS degS hd tl
    intro V E _
    intro n
    induction n with
    | zero =>
      intro s a b hs _
      rw [card_eq_zero] at hs
      subst hs
      exact ⟨fun _ => false, fun v => by simp [balS]⟩
    | succ n ih =>
      intro s a b hs hev
      by_cases hloop : ∃ e0 ∈ s, a e0 = b e0
      · obtain ⟨e0, he0, hab⟩ := hloop
        have hc : #(s.erase e0) = n := by rw [card_erase_of_mem he0]; omega
        have hsum : ∀ v, degS s a b v = degS (s.erase e0) a b v +
            ((if a e0 = v then 1 else 0) + (if b e0 = v then 1 else 0)) := fun v => by
          dsimp only [degS]; rw [← Finset.add_sum_erase s _ he0]; ring
        have hev' : ∀ v, Even (degS (s.erase e0) a b v) := fun v => by
          have h := hev v
          rw [hsum v, hab] at h
          have h2 : Even ((if b e0 = v then 1 else 0) + (if b e0 = v then 1 else 0)) := by
            split_ifs <;> simp
          exact (Nat.even_add.1 h).mpr h2
        obtain ⟨f', hf'⟩ := ih (s.erase e0) a b hc hev'
        refine ⟨fun e => if e = e0 then false else f' e, fun v => ?_⟩
        have := hf' v
        dsimp only [balS] at this ⊢
        rw [← Finset.add_sum_erase s _ he0,
          ← Finset.add_sum_erase s (fun e => if hd a b (e, (if e = e0 then false else f' e)) = v then 1 else 0) he0]
        have e1 : ∑ e ∈ s.erase e0, (if tl a b (e, if e = e0 then false else f' e) = v then 1 else 0)
            = ∑ e ∈ s.erase e0, (if tl a b (e, f' e) = v then 1 else 0) :=
          sum_congr rfl fun e he => by rw [if_neg (ne_of_mem_erase he)]
        have e2 : ∑ e ∈ s.erase e0, (if hd a b (e, if e = e0 then false else f' e) = v then 1 else 0)
            = ∑ e ∈ s.erase e0, (if hd a b (e, f' e) = v then 1 else 0) :=
          sum_congr rfl fun e he => by rw [if_neg (ne_of_mem_erase he)]
        rw [e1, e2, this]
        simp [tl, hd, hab]
      · push Not at hloop
        have hne : s.Nonempty := by rw [← card_pos]; omega
        obtain ⟨e0, he0⟩ := hne
        have hpq : a e0 ≠ b e0 := hloop e0 he0
        have hex : ∃ e1 ∈ s.erase e0, a e1 = b e0 ∨ b e1 = b e0 := by
          by_contra hcon
          push Not at hcon
          have h := hev (b e0)
          unfold degS at h
          rw [← add_sum_erase s _ he0] at h
          have h0 : ∑ e ∈ s.erase e0, ((if a e = b e0 then 1 else 0) + (if b e = b e0 then 1 else 0))
              = 0 := sum_eq_zero fun e he => by
            have := hcon e he
            simp [this.1, this.2]
          rw [h0] at h
          simp [hpq] at h
        obtain ⟨e1, he1', hq⟩ := hex
        have he1 : e1 ∈ s := mem_of_mem_erase he1'
        have h10 : e1 ≠ e0 := ne_of_mem_erase he1'
        have hne1 : a e1 ≠ b e1 := hloop e1 he1
        set y : V := if a e1 = b e0 then b e1 else a e1 with hy
        have hec : ∀ v, ((if a e1 = v then 1 else 0) + (if b e1 = v then 1 else 0))
            = ((if b e0 = v then 1 else 0) + (if y = v then 1 else 0)) := by
          intro v
          by_cases h : a e1 = b e0
          · simp [hy, h]
          · have hb : b e1 = b e0 := hq.resolve_left h
            simp [hy, h, hb, add_comm]
        set s' := s.erase e1 with hs'
        have he0' : e0 ∈ s' := mem_erase.2 ⟨h10.symm, he0⟩
        have hc : #s' = n := by rw [hs', card_erase_of_mem he1]; omega
        set b' : E → V := Function.update b e0 y with hb'
        have hsplit : ∀ g : E → ℕ, ∑ e ∈ s, g e = g e0 + g e1 + ∑ e ∈ s'.erase e0, g e := by
          intro g
          rw [← add_sum_erase s g he0, ← add_sum_erase (s.erase e0) g (mem_erase.2 ⟨h10, he1⟩),
            hs', erase_right_comm]
          ring
        have hsplit' : ∀ g : E → ℕ, ∑ e ∈ s', g e = g e0 + ∑ e ∈ s'.erase e0, g e := fun g =>
          (add_sum_erase s' g he0').symm
        have hR : ∀ e ∈ s'.erase e0, e ≠ e0 ∧ e ≠ e1 := fun e he =>
          ⟨ne_of_mem_erase he, ne_of_mem_erase (mem_of_mem_erase he)⟩
        have hdeg : ∀ v, degS s a b v = degS s' a b' v + 2 * (if b e0 = v then 1 else 0) := by
          intro v
          dsimp only [degS]
          rw [hsplit, hsplit', hec]
          have : ∑ e ∈ s'.erase e0, ((if a e = v then 1 else 0) + (if b e = v then 1 else 0)) =
              ∑ e ∈ s'.erase e0, ((if a e = v then 1 else 0) + (if b' e = v then 1 else 0)) :=
            sum_congr rfl fun e he => by rw [hb', Function.update_of_ne (hR e he).1]
          rw [this]
          simp only [hb', Function.update_self]
          ring
        have hev' : ∀ v, Even (degS s' a b' v) := fun v => by
          have h := hev v
          rw [hdeg v] at h
          exact (Nat.even_add.1 h).mpr (even_two_mul _)
        obtain ⟨f', hf'⟩ := ih s' a b' hc hev'
        refine ⟨fun e => if e = e1 then (f' e0 == decide (a e1 = b e0)) else f' e, fun v => ?_⟩
        have hb := hf' v
        dsimp only [balS] at hb ⊢
        rw [hsplit, hsplit]
        rw [hsplit', hsplit'] at hb
        have e1' : ∑ e ∈ s'.erase e0, (if tl a b (e, if e = e1 then (f' e0 == decide (a e1 = b e0)) else f' e) = v then 1 else 0)
            = ∑ e ∈ s'.erase e0, (if tl a b' (e, f' e) = v then 1 else 0) :=
          sum_congr rfl fun e he => by
            rw [if_neg (hR e he).2]; simp only [tl, hb', Function.update_of_ne (hR e he).1]
        have e2' : ∑ e ∈ s'.erase e0, (if hd a b (e, if e = e1 then (f' e0 == decide (a e1 = b e0)) else f' e) = v then 1 else 0)
            = ∑ e ∈ s'.erase e0, (if hd a b' (e, f' e) = v then 1 else 0) :=
          sum_congr rfl fun e he => by
            rw [if_neg (hR e he).2]; simp only [hd, hb', Function.update_of_ne (hR e he).1]
        rw [e1', e2']
        have I : (if tl a b (e0, if e0 = e1 then (f' e0 == decide (a e1 = b e0)) else f' e0) = v then 1 else 0)
            + (if tl a b (e1, if e1 = e1 then (f' e0 == decide (a e1 = b e0)) else f' e1) = v then 1 else 0)
            + (if hd a b' (e0, f' e0) = v then 1 else 0)
            = (if hd a b (e0, if e0 = e1 then (f' e0 == decide (a e1 = b e0)) else f' e0) = v then 1 else 0)
            + (if hd a b (e1, if e1 = e1 then (f' e0 == decide (a e1 = b e0)) else f' e1) = v then 1 else 0)
            + (if tl a b' (e0, f' e0) = v then 1 else 0) := by
          have hb1 : b e1 = if a e1 = b e0 then b e1 else b e0 := by
            by_cases h : a e1 = b e0
            · simp [h]
            · simp [h, hq.resolve_left h]
          by_cases h : a e1 = b e0
          · have hyy : y = b e1 := by simp [hy, h]
            cases hf : f' e0 <;> simp [tl, hd, hb', h10.symm, h, hyy, hf] <;> split_ifs <;> omega
          · have hyy : y = a e1 := by simp [hy, h]
            have hbb : b e1 = b e0 := hq.resolve_left h
            cases hf : f' e0 <;> simp [tl, hd, hb', h10.symm, h, hyy, hf, hbb] <;> split_ifs <;> omega
        beta_reduce
        generalize (∑ e ∈ s'.erase e0, (if hd a b' (e, f' e) = v then 1 else 0)) = RH at hb ⊢
        generalize (∑ e ∈ s'.erase e0, (if tl a b' (e, f' e) = v then 1 else 0)) = RT at hb ⊢
        omega
  have sum2_eq : ∀ {V : Type} [Fintype V] (P : V → V → Prop) (a b : V), ∑ x, ∑ y, (if P x y then (if x = a ∧ y = b then 1 else 0) else 0) = if P a b then 1 else 0 := by
    clear * -
    intro V _ P a b
    rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
    rw [Finset.sum_eq_single b (fun y _ hy => by simp [hy]) (by simp)]
    simp
  have sum2g : ∀ {V : Type} [Fintype V] (g : V → V → ℕ) (a b : V), ∑ x, ∑ y, (if x = a ∧ y = b then g x y else 0) = g a b := by
    clear * -
    intro V _ g a b
    rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
    rw [Finset.sum_eq_single b (fun y _ hy => by simp [hy]) (by simp)]
    simp
  let pa := fun {V : Type} {Δ : ℕ} (ρ : V → Fin Δ → V) => ((fun (x : ((V × V) ⊕ (V × Fin Δ))) => (match x with
      | .inl (u, v) => .inl (u, v)
      | .inr (v, c) => .inl (v, ρ v c) : ((V × V) ⊕ Fin Δ))))
  let pb := fun {V : Type} {Δ : ℕ} => ((fun (x : ((V × V) ⊕ (V × Fin Δ))) => (match x with
      | .inl (u, v) => .inl (v, u)
      | .inr (_, c) => .inr c : ((V × V) ⊕ Fin Δ))))
  let inS := fun {V : Type} {Δ : ℕ} (E : V → V → Prop) (C : V → Fin Δ → Prop) (ι : V → ℕ) => ((fun (x : ((V × V) ⊕ (V × Fin Δ))) => (match x with
      | .inl (u, v) => E u v ∧ ι u < ι v
      | .inr (v, c) => C v c : Prop)))
  have euler_lift : ∀ {V : Type} [Fintype V] {Δ : ℕ} (E : V → V → Prop) (C : V → Fin Δ → Prop) (ι : V → ℕ)
    (hι : Function.Injective ι) (hsymm : ∀ u v, E u v → E v u) (hirr : ∀ v, ¬ E v v)
    (ρ : V → Fin Δ → V) (hρ : ∀ v c, C v c → E v (ρ v c))
    (hρu : ∀ v w, E v w → ∃! c, C v c ∧ ρ v c = w)
    (hev : ∀ c, Even #(univ.filter fun v => C v c)), ∃ (o : V → V → Bool) (cc : V → Fin Δ → Bool), (∀ u v, E u v → o u v = !o v u) ∧
      (∀ v c, C v c → (o v (ρ v c) = true ↔ cc v c = false)) ∧
      (∀ c, #(univ.filter fun v => C v c ∧ cc v c = true) =
        #(univ.filter fun v => C v c ∧ cc v c = false)) := by
    clear * - balS degS hd inS pa pb s5_aux sum2_eq sum2g tl
    intro V _ Δ E C ι hι hsymm hirr ρ hρ hρu hev
    let s : Finset (((V × V) ⊕ (V × Fin Δ))) := univ.filter (inS E C ι)
    have hsum : ∀ F : ((V × V) ⊕ (V × Fin Δ)) → ℕ, ∑ e ∈ s, F e =
        ∑ u, ∑ x, (if E u x ∧ ι u < ι x then F (.inl (u, x)) else 0) +
        ∑ y, ∑ c, (if C y c then F (.inr (y, c)) else 0) := by
      intro F
      simp only [s, sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, inS]
      congr 1
      refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => ?_
      by_cases h : E u x ∧ ι u < ι x <;> simp [h]
    have hev' : ∀ p, Even (degS s (pa ρ) pb p) := by
      rintro (⟨v, w⟩ | c)
      · dsimp only [degS]
        rw [hsum]
        simp [pa, pb]
        have e1 : (∑ x, ∑ x_1, if E x x_1 ∧ ι x < ι x_1 then
            ((if x = v ∧ x_1 = w then 1 else 0) + if x_1 = v ∧ x = w then 1 else 0) else 0) =
            (∑ x, ∑ y, if E x y ∧ ι x < ι y then (if x = v ∧ y = w then 1 else 0) else 0) +
            (∑ x, ∑ y, if E x y ∧ ι x < ι y then (if x = w ∧ y = v then 1 else 0) else 0) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun x _ => ?_
          rw [← sum_add_distrib]
          refine sum_congr rfl fun y _ => ?_
          by_cases hA : E x y ∧ ι x < ι y
          · simp only [hA, if_true, and_true]
            simp only [and_comm (a := y = v)]
          · simp [hA]
        have e2 : (∑ x, ∑ x_1, if C x x_1 then if x = v ∧ ρ x x_1 = w then 1 else 0 else 0) =
            #(univ.filter fun c => C v c ∧ ρ v c = w) := by
          rw [Finset.sum_eq_single v (fun x _ hx => by simp [hx]) (by simp), card_filter]
          simp [ite_and]
        have s1 : (∑ x, ∑ y, if E x y ∧ ι x < ι y then (if x = v ∧ y = w then 1 else 0) else 0) =
            if E v w ∧ ι v < ι w then 1 else 0 := by
          convert sum2_eq (fun x y => E x y ∧ ι x < ι y) v w
        have s2 : (∑ x, ∑ y, if E x y ∧ ι x < ι y then (if x = w ∧ y = v then 1 else 0) else 0) =
            if E w v ∧ ι w < ι v then 1 else 0 := by
          convert sum2_eq (fun x y => E x y ∧ ι x < ι y) w v
        rw [e1, s1, s2, e2]
        by_cases hE : E v w
        · obtain ⟨c0, hc0, huniq⟩ := hρu v w hE
          have hc : #(univ.filter fun c => C v c ∧ ρ v c = w) = 1 := by
            rw [card_eq_one]
            exact ⟨c0, by ext c; simp only [mem_filter, mem_univ, true_and, mem_singleton]
                          exact ⟨fun h => huniq c h, fun h => h ▸ hc0⟩⟩
          have hne : v ≠ w := fun h => hirr v (h ▸ hE)
          have hne' : ι v ≠ ι w := fun h => hne (hι h)
          rw [hc]
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · simp [hE, hlt, not_lt.2 hlt.le]
          · simp [hE, hsymm _ _ hE, hgt, not_lt.2 hgt.le]
        · have hc : #(univ.filter fun c => C v c ∧ ρ v c = w) = 0 := by
            rw [card_eq_zero, filter_eq_empty_iff]
            intro c _ hh
            exact hE (hh.2 ▸ hρ v c hh.1)
          rw [hc]
          have : ¬ E w v := fun h => hE (hsymm _ _ h)
          simp [hE, this]
      · dsimp only [degS]
        rw [hsum]
        simp [pa, pb]
        rw [sum_comm, Finset.sum_eq_single c (fun x _ hx => by simp [hx]) (by simp)]
        simp only [if_true]
        have := hev c
        rwa [card_filter] at this
    obtain ⟨f, hf⟩ := s5_aux _ s (pa ρ) pb rfl hev'
    let X : Bool → ((V × V) ⊕ (V × Fin Δ)) → ((V × V) ⊕ Fin Δ) := fun β e => if f e = β then pa ρ e else pb e
    have hX : ∀ e, tl (pa ρ) pb (e, f e) = X false e ∧ hd (pa ρ) pb (e, f e) = X true e := by
      intro e
      cases hfe : f e <;> simp [tl, hd, X, hfe]
    have hbal : ∀ p, ∑ e ∈ s, (if X false e = p then 1 else 0) = ∑ e ∈ s, (if X true e = p then 1 else 0) := by
      intro p
      have := hf p
      unfold balS at this
      simpa [(hX _).1, (hX _).2] using this
    have colv : ∀ (β : Bool) (c : Fin Δ), ∑ e ∈ s, (if X β e = Sum.inr c then 1 else 0) =
        #(univ.filter fun y => C y c ∧ f (Sum.inr (y, c)) = !β) := by
      intro β c
      rw [hsum]
      simp [X, pa, pb]
      have h0 : (∑ x, ∑ x_1, if E x x_1 ∧ ι x < ι x_1 then
          (if (if f (Sum.inl (x, x_1)) = β then (Sum.inl (x, x_1) : ((V × V) ⊕ Fin Δ)) else Sum.inl (x_1, x)) = Sum.inr c
            then 1 else 0) else 0) = 0 := by
        clear hbal hX hf hev' hsum
        refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
        split_ifs <;> simp_all
      have h1 : (∑ x, ∑ x_1, if C x x_1 then
          (if (if f (Sum.inr (x, x_1)) = β then (Sum.inl (x, ρ x x_1) : ((V × V) ⊕ Fin Δ)) else Sum.inr x_1) = Sum.inr c
            then 1 else 0) else 0) =
          ∑ x_1, ∑ x, (if x_1 = c then (if C x c ∧ f (Sum.inr (x, c)) = !β then 1 else 0) else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
        by_cases hy : y = c
        · subst hy
          cases hfb : f (Sum.inr (x, y)) <;> cases β <;> simp [hfb]
        · cases hfb : f (Sum.inr (x, y)) <;> cases β <;> simp [hfb, hy]
      rw [h0, h1, zero_add, Finset.sum_eq_single c (fun x _ hx => by simp [hx]) (by simp)]
      simp only [if_true]
      rw [card_filter]
    have portv : ∀ (β : Bool) (v w : V), ∑ e ∈ s, (if X β e = Sum.inl (v, w) then 1 else 0) =
        (if E v w ∧ ι v < ι w ∧ f (Sum.inl (v, w)) = β then 1 else 0) +
        (if E w v ∧ ι w < ι v ∧ f (Sum.inl (w, v)) = !β then 1 else 0) +
        #(univ.filter fun c => C v c ∧ ρ v c = w ∧ f (Sum.inr (v, c)) = β) := by
      intro β v w
      rw [hsum]
      simp [X, pa, pb]
      have hA : (∑ x, ∑ x_1, if E x x_1 ∧ ι x < ι x_1 then
          (if (if f (Sum.inl (x, x_1)) = β then (Sum.inl (x, x_1) : ((V × V) ⊕ Fin Δ)) else Sum.inl (x_1, x)) =
            Sum.inl (v, w) then 1 else 0) else 0) =
          (∑ x, ∑ y, (if x = v ∧ y = w then
            (if E x y ∧ ι x < ι y ∧ f (Sum.inl (x, y)) = β then 1 else 0) else 0)) +
          (∑ x, ∑ y, (if x = w ∧ y = v then
            (if E x y ∧ ι x < ι y ∧ f (Sum.inl (x, y)) = !β then 1 else 0) else 0)) := by
        clear colv hbal hX hf hev' hsum
        rw [← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        cases hf : f (Sum.inl (x, y)) <;> cases β <;> simp [hf] <;> (try simp only [and_comm (a := y = v)]) <;> (split_ifs <;> simp_all)
      have hB : (∑ x, ∑ x_1, if C x x_1 then
          (if (if f (Sum.inr (x, x_1)) = β then (Sum.inl (x, ρ x x_1) : ((V × V) ⊕ Fin Δ)) else Sum.inr x_1) =
            Sum.inl (v, w) then 1 else 0) else 0) =
          #(univ.filter fun c => C v c ∧ ρ v c = w ∧ f (Sum.inr (v, c)) = β) := by
        have : ∀ x x_1, (if C x x_1 then
          (if (if f (Sum.inr (x, x_1)) = β then (Sum.inl (x, ρ x x_1) : ((V × V) ⊕ Fin Δ)) else Sum.inr x_1) =
            Sum.inl (v, w) then 1 else 0) else 0) =
            if x = v then (if C x x_1 ∧ ρ x x_1 = w ∧ f (Sum.inr (x, x_1)) = β then 1 else 0) else 0 := by
          intro x x_1
          clear colv hbal hX hf hev' hsum
          cases hfb : f (Sum.inr (x, x_1)) <;> cases β <;> simp [hfb] <;> split_ifs <;> simp_all
        simp only [this]
        rw [Finset.sum_eq_single v (fun x _ hx => by simp [hx]) (by simp), card_filter]
        simp
      have s1 : (∑ x, ∑ y, (if x = v ∧ y = w then
            (if E x y ∧ ι x < ι y ∧ f (Sum.inl (x, y)) = β then 1 else 0) else 0)) =
          if E v w ∧ ι v < ι w ∧ f (Sum.inl (v, w)) = β then 1 else 0 := by
        convert sum2g (fun x y => if E x y ∧ ι x < ι y ∧ f (Sum.inl (x, y)) = β then 1 else 0) v w
      have s2 : (∑ x, ∑ y, (if x = w ∧ y = v then
            (if E x y ∧ ι x < ι y ∧ f (Sum.inl (x, y)) = !β then 1 else 0) else 0)) =
          if E w v ∧ ι w < ι v ∧ f (Sum.inl (w, v)) = !β then 1 else 0 := by
        convert sum2g (fun x y => if E x y ∧ ι x < ι y ∧ f (Sum.inl (x, y)) = !β then 1 else 0) w v
      rw [hA, hB, s1, s2]
    refine ⟨fun u v => if ι u < ι v then !f (Sum.inl (u, v)) else f (Sum.inl (v, u)),
      fun v c => !f (Sum.inr (v, c)), ?_, ?_, ?_⟩
    · intro u v huv
      have hne : ι u ≠ ι v := fun h => by have := hι h; subst this; exact hirr _ huv
      rcases lt_or_gt_of_ne hne with h | h
      · simp [h, not_lt.2 h.le]
      · simp [h, not_lt.2 h.le]
    · intro v c hc
      have hE := hρ v c hc
      have hne : ι v ≠ ι (ρ v c) := fun h => by have := hι h; rw [← this] at hE; exact hirr v hE
      have h0 := hbal (Sum.inl (v, ρ v c))
      rw [portv, portv] at h0
      obtain ⟨c0, hc0, huniq⟩ := hρu v (ρ v c) hE
      have hcc : c = c0 := huniq c ⟨hc, rfl⟩
      have hset : ∀ β : Bool, #(univ.filter fun c' => C v c' ∧ ρ v c' = ρ v c ∧ f (Sum.inr (v, c')) = β) =
          if f (Sum.inr (v, c)) = β then 1 else 0 := by
        intro β
        by_cases hβ : f (Sum.inr (v, c)) = β
        · rw [if_pos hβ, card_eq_one]
          refine ⟨c, ?_⟩
          ext c'
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · rintro ⟨h1, h2, _⟩
            exact (huniq c' ⟨h1, h2⟩).trans hcc.symm
          · rintro rfl; exact ⟨hc, rfl, hβ⟩
        · rw [if_neg hβ, card_eq_zero, filter_eq_empty_iff]
          intro c' _ h
          have := huniq c' ⟨h.1, h.2.1⟩
          exact hβ (by rw [hcc, ← this] at *; exact h.2.2)
      rw [hset, hset] at h0
      have hsy := hsymm _ _ hE
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · cases h1 : f (Sum.inl (v, ρ v c)) <;> cases h2 : f (Sum.inr (v, c)) <;>
          simp [hE, hsy, hlt, not_lt.2 hlt.le, h1, h2] at h0 ⊢
      · cases h1 : f (Sum.inl (ρ v c, v)) <;> cases h2 : f (Sum.inr (v, c)) <;>
          simp [hE, hsy, hgt, not_lt.2 hgt.le, h1, h2] at h0 ⊢
    · intro c
      have h := hbal (Sum.inr c)
      rw [colv, colv] at h
      simpa using h.symm
  exact @euler_lift

open Classical Finset in
set_option maxHeartbeats 400000000 in
theorem P_pathb :
    let ExpG := fun {V : Type} [Fintype V] [DecidableEq V] (a : V → V → ℝ) (W : Finset V) (side : V → Bool) (m d sh cv : ℝ) => (∀ x y, a x y = 0 ∨ a x y = 1) ∧ (∀ x y, a x y = a y x) ∧ (∀ x y, a x y ≠ 0 → x ∈ W ∧ y ∈ W ∧ side x ≠ side y) ∧ (∀ b, ((W.filter fun x => side x = b).card : ℝ) ≤ m) ∧ (∀ v ∈ W, d ≤ ∑ y, a v y) ∧ (0 < m) ∧ (∀ X ⊆ W, sh ≤ X.card → sh ≤ (W \ X).card → cv ≤ ∑ p ∈ X, ∑ q ∈ W \ X, a p q)
    ∀ {V : Type} [Fintype V] [DecidableEq V] {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m d sh cv : ℝ} (E : ExpG a W side m d sh cv) {β : Type} [DecidableEq β] (π : V → β)
        (hinj : ∀ p u u', a p u ≠ 0 → a p u' ≠ 0 → π u = π u' → u = u')
        {θ Δ Es : ℝ} (hθ0 : 0 < θ) (hΔ : ∀ v, ∑ y, a v y ≤ Δ) (hΔ0 : 0 ≤ Δ) (hEs0 : 0 < Es)
        (hEs : Es + 2 * θ * m ≤ cv) (hdθ : θ + sh ≤ d) (hd0 : 0 ≤ d)
        {kcs : ℝ} (hk0 : 0 ≤ kcs) (hkc : kcs ^ 2 ≤ 4 * d ^ 2 - 8 * θ * m) (hsh : sh ≤ kcs)
        (n : ℕ) (hcov : 2 * m < kcs + n * (2 * (d - θ) - Δ * (2 * θ * m) / Es) + (d - θ))
        (L : ℕ) (hL : Odd L) (hLn : 4 * n + 2 ≤ L) (x y : V) (hx : x ∈ W) (hy : y ∈ W)
        (hxy : side x ≠ side y) (hπxy : π x ≠ π y) (Fb : Finset β)
        (hF : (Fb.card : ℝ) + L + 1 < θ), ∃ q : ℕ → V, q 0 = x ∧ q L = y ∧ (∀ i < L, a (q i) (q (i + 1)) = 1) ∧
          (∀ i j, i ≤ L → j ≤ L → π (q i) = π (q j) → i = j) ∧
          ∀ i, 0 < i → i < L → π (q i) ∉ Fb := by
  intro ExpG
  classical
  let Tset := fun {V : Type} [Fintype V] (a : V → V → ℝ) (θ : ℝ) (R : Finset V) => (univ.filter fun y => θ ≤ ∑ z ∈ R, a y z : Finset V)
  obtain ⟨Kseq, hK0, hKs⟩ : ∃ Kseq : ∀ {V : Type} [Fintype V] [DecidableEq V], (V → V → ℝ) → ℝ → Finset V → ℕ → Finset V,
      (∀ {V : Type} [Fintype V] [DecidableEq V] (a : V → V → ℝ) (θ : ℝ) (K : Finset V), Kseq a θ K 0 = K) ∧
      (∀ {V : Type} [Fintype V] [DecidableEq V] (a : V → V → ℝ) (θ : ℝ) (K : Finset V) (i : ℕ),
        Kseq a θ K (i + 1) = Kseq a θ K i ∪ Tset a θ (Kseq a θ K i)) :=
    ⟨fun a θ K i => Nat.rec K (fun _ acc => acc ∪ Tset a θ acc) i, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have Kseq_mono : ∀ {V : Type} [Fintype V] [DecidableEq V] (a : V → V → ℝ) (θ : ℝ) (K : Finset V) {i j : ℕ} (hij : i ≤ j), Kseq a θ K i ⊆ Kseq a θ K j := by
    clear * - Kseq hK0 hKs
    intro V _ _ a θ K i j hij
    induction j, hij using Nat.le_induction with
    | base => exact Subset.rfl
    | succ j _ ih => rw [hKs]; exact ih.trans subset_union_left
  have Tset_Kseq : ∀ {V : Type} [Fintype V] [DecidableEq V] (a : V → V → ℝ) (θ : ℝ) (K : Finset V) (i : ℕ), Tset a θ (Kseq a θ K i) ⊆ Kseq a θ K (i + 1) := by
    clear * - Kseq Tset hK0 hKs
    intro V _ _ a θ K i
    rw [hKs]; exact subset_union_right
  have lt_of_not_mem_Tset : ∀ {V : Type} [Fintype V] {a : V → V → ℝ} {θ : ℝ} {R : Finset V} {y : V} (hy : y ∉ Tset a θ R), ∑ z ∈ R, a y z < θ := by
    clear * - Tset hK0 hKs
    intro V _ a θ R y hy
    simp only [Tset, mem_filter, mem_univ, true_and] at hy
    exact not_le.mp hy
  have a0 : ∀ {V : Type} [Fintype V] [DecidableEq V] {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m d sh cv : ℝ} (E : ExpG a W side m d sh cv) (x y : V), 0 ≤ a x y := by
    clear * - ExpG hK0 hKs
    intro V _ _ a W side m d sh cv E x y
    rcases E.1 x y with h | h <;> rw [h] <;> norm_num
  have a1 : ∀ {V : Type} [Fintype V] [DecidableEq V] {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m d sh cv : ℝ} (E : ExpG a W side m d sh cv) (x y : V), a x y ≤ 1 := by
    clear * - ExpG hK0 hKs
    intro V _ _ a W side m d sh cv E x y
    rcases E.1 x y with h | h <;> rw [h] <;> norm_num
  have sum_to_side : ∀ {V : Type} [Fintype V] [DecidableEq V] {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m d sh cv : ℝ} (E : ExpG a W side m d sh cv) (b : Bool) (p : V)
    (hp : side p = !b), ∑ q ∈ W.filter (fun x => side x = b), a p q = ∑ q, a p q := by
    clear * - ExpG hK0 hKs
    intro V _ _ a W side m d sh cv E b p hp
    apply sum_subset (subset_univ _)
    intro q _ hq
    by_contra hne
    apply hq
    obtain ⟨_, hq1, hs⟩ := E.2.2.1 p q hne
    rw [mem_filter]
    refine ⟨hq1, ?_⟩
    rw [hp] at hs
    revert hs; cases b <;> cases side q <;> simp
  have Tset_sub : ∀ {V : Type} [Fintype V] [DecidableEq V] {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m d sh cv : ℝ} (E : ExpG a W side m d sh cv) {θ : ℝ} (hθ : 0 < θ) (R : Finset V), Tset a θ R ⊆ W := by
    clear * - ExpG Tset hK0 hKs
    intro V _ _ a W side m d sh cv E θ hθ R
    intro y hy
    have hy' : θ ≤ ∑ z ∈ R, a y z := (mem_filter.mp hy).2
    obtain ⟨z, _, hz⟩ : ∃ z ∈ R, a y z ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [sum_eq_zero hcon] at hy'
      linarith
    exact (E.2.2.1 y z hz).1
  have Kseq_sub : ∀ {V : Type} [Fintype V] [DecidableEq V] {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m d sh cv : ℝ} (E : ExpG a W side m d sh cv) {θ : ℝ} (hθ : 0 < θ) {K : Finset V}
    (hK : K ⊆ W) (i : ℕ), Kseq a θ K i ⊆ W := by
    clear * - ExpG Kseq Tset_sub hK0 hKs
    intro V _ _ a W side m d sh cv E θ hθ K hK i
    induction i with
    | zero => rw [hK0]; exact hK
    | succ i ih => rw [hKs]; exact union_subset ih ((Tset_sub E) hθ _)
  have card_W : ∀ {V : Type} [Fintype V] [DecidableEq V] {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m d sh cv : ℝ} (E : ExpG a W side m d sh cv), (W.card : ℝ) ≤ 2 * m := by
    clear * - ExpG hK0 hKs
    intro V _ _ a W side m d sh cv E
    have h1 : W ⊆ W.filter (fun x => side x = true) ∪ W.filter (fun x => side x = false) := by
      intro x hx
      cases hs : side x <;> simp [hx, hs]
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 : (W.card : ℝ) ≤ (W.filter (fun x => side x = true)).card +
        (W.filter (fun x => side x = false)).card := by exact_mod_cast h2
    have := E.2.2.2.1 true
    have := E.2.2.2.1 false
    linarith
  have sum_compl_le : ∀ {V : Type} [Fintype V] [DecidableEq V] {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m d sh cv : ℝ} (E : ExpG a W side m d sh cv) (v : V) (R : Finset V), ∑ z ∈ univ \ R, a v z ≤ ((W \ R).card : ℝ) := by
    clear * - ExpG a1 hK0 hKs
    intro V _ _ a W side m d sh cv E v R
    calc ∑ z ∈ univ \ R, a v z = ∑ z ∈ W \ R, a v z := by
          symm
          apply sum_subset
          · intro z hz; exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hz).2⟩
          · intro z hz hzW
            by_contra hne
            exact hzW (mem_sdiff.mpr ⟨(E.2.2.1 v z hne).2.1, (mem_sdiff.mp hz).2⟩)
      _ ≤ ∑ _z ∈ W \ R, (1 : ℝ) := sum_le_sum fun z _ => (a1 E) v z
      _ = (W \ R).card := by simp
  have sum_le_card : ∀ {V : Type} [Fintype V] [DecidableEq V] {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m d sh cv : ℝ} (E : ExpG a W side m d sh cv) (v : V) (R : Finset V), ∑ z ∈ R, a v z ≤ (R.card : ℝ) := by
    clear * - ExpG a1 hK0 hKs
    intro V _ _ a W side m d sh cv E v R
    calc ∑ z ∈ R, a v z ≤ ∑ _z ∈ R, (1 : ℝ) := sum_le_sum fun z _ => (a1 E) v z
      _ = R.card := by simp
  have full_of_small : ∀ {V : Type} [Fintype V] [DecidableEq V] {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m d sh cv : ℝ} (E : ExpG a W side m d sh cv) {θ : ℝ} (hθ : θ + sh ≤ d)
    (R : Finset V) (hR : ((W \ R).card : ℝ) < sh), W ⊆ Tset a θ R := by
    clear * - ExpG Tset hK0 hKs sum_compl_le
    intro V _ _ a W side m d sh cv E θ hθ R hR
    intro v hv
    dsimp only [Tset]; rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have hsplit : ∑ z ∈ univ \ R, a v z + ∑ z ∈ R, a v z = ∑ z, a v z := sum_sdiff (subset_univ R)
    have := (sum_compl_le E) v R
    have := E.2.2.2.2.1 v hv
    linarith
  have two_sum_le_sq : ∀ {V : Type} [Fintype V] [DecidableEq V] {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m d sh cv : ℝ} (E : ExpG a W side m d sh cv) (K : Finset V), 2 * ∑ p ∈ K, ∑ q ∈ K, a p q ≤ (K.card : ℝ) ^ 2 := by
    clear * - ExpG hK0 hKs sum_le_card
    intro V _ _ a W side m d sh cv E K
    set K1 := K.filter (fun q => side q = true) with hK1
    set K2 := K.filter (fun q => ¬ side q = true) with hK2
    have hc : K1.card + K2.card = K.card := card_filter_add_card_filter_not _
    have hdeg : ∀ p ∈ K, ∑ q ∈ K, a p q ≤ ((K.filter fun q => side q ≠ side p).card : ℝ) := by
      intro p _
      rw [← sum_filter_of_ne (p := fun q => side q ≠ side p)]
      · exact (sum_le_card E) p _
      · intro q _ hne hs; exact (E.2.2.1 p q hne).2.2 hs.symm
    rw [← sum_filter_add_sum_filter_not K (fun p => side p = true)]
    have s1 : ∑ p ∈ K1, ∑ q ∈ K, a p q ≤ ∑ _p ∈ K1, (K2.card : ℝ) := by
      apply sum_le_sum; intro p hp
      have hps := (mem_filter.mp hp).2
      refine (hdeg p (mem_filter.mp hp).1).trans (le_of_eq ?_)
      congr 2
      ext q; simp [K2, hps]
    have s2 : ∑ p ∈ K2, ∑ q ∈ K, a p q ≤ ∑ _p ∈ K2, (K1.card : ℝ) := by
      apply sum_le_sum; intro p hp
      have hps := (mem_filter.mp hp).2
      refine (hdeg p (mem_filter.mp hp).1).trans (le_of_eq ?_)
      congr 2
      ext q; simp only [K1, mem_filter]
      revert hps; cases side p <;> cases side q <;> simp
    rw [sum_const, nsmul_eq_mul] at s1 s2
    have hc' : (K1.card : ℝ) + K2.card = K.card := by exact_mod_cast hc
    rw [← hc']
    nlinarith [sq_nonneg ((K1.card : ℝ) - K2.card)]
  have core : ∀ {V : Type} [Fintype V] [DecidableEq V] {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m d sh cv : ℝ} (E : ExpG a W side m d sh cv) {θ : ℝ} (hθ0 : 0 ≤ θ) (hd0 : 0 ≤ d)
    (x : V) (hx : x ∈ W), ∃ K ⊆ W, (∀ v ∈ K, θ ≤ ∑ u ∈ K, a v u) ∧ 4 * d ^ 2 - 8 * θ * m ≤ (K.card : ℝ) ^ 2 ∧
      ∀ v ∈ K, side v ≠ side x → a x v = 1 := by
    clear * - ExpG a0 card_W hK0 hKs sum_le_card sum_to_side two_sum_le_sq
    intro V _ _ a W side m d sh cv E θ hθ0 hd0 x hx
    set N := W.filter (fun v => a x v ≠ 0) with hN
    set Cs := W.filter (fun v => side v = side x) with hCs
    set C := W.filter (fun v => side v = side x ∨ a x v ≠ 0) with hC
    set f : Finset V → ℝ := fun S => ∑ p ∈ S, ∑ q ∈ S, a p q - 2 * θ * S.card with hf
    obtain ⟨K, hKC, hKmax⟩ := exists_max_image C.powerset f ⟨C, mem_powerset_self C⟩
    rw [mem_powerset] at hKC
    have hKW : K ⊆ W := hKC.trans (filter_subset _ _)
    have hm := E.2.2.2.2.2.1
    refine ⟨K, hKW, ?_, ?_, ?_⟩
    ·
      intro v hv
      have h1 := hKmax (K.erase v) (mem_powerset.mpr ((erase_subset v K).trans hKC))
      have hvv : a v v = 0 := by
        rcases E.1 v v with h | h
        · exact h
        · exact absurd rfl (E.2.2.1 v v (by rw [h]; norm_num)).2.2
      have e1 : ∑ q ∈ K, a v q + ∑ p ∈ K.erase v, ∑ q ∈ K, a p q = ∑ p ∈ K, ∑ q ∈ K, a p q :=
        add_sum_erase K (fun p => ∑ q ∈ K, a p q) hv
      have e3 : ∑ p ∈ K.erase v, a p v = ∑ q ∈ K, a v q := by
        rw [← add_sum_erase K (fun q => a v q) hv, hvv, zero_add]
        exact sum_congr rfl fun p _ => E.2.1 p v
      have e4 : ∑ p ∈ K.erase v, ∑ q ∈ K, a p q =
          ∑ p ∈ K.erase v, a p v + ∑ p ∈ K.erase v, ∑ q ∈ K.erase v, a p q := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun p _ => (add_sum_erase K (fun q => a p q) hv).symm
      have hc : ((K.erase v).card : ℝ) = K.card - 1 := by
        rw [card_erase_of_mem hv, Nat.cast_sub (card_pos.mpr ⟨v, hv⟩)]; simp
      simp only [hf] at h1
      rw [hc] at h1
      linarith
    ·
      have hfK := hKmax C (mem_powerset_self C)
      simp only [hf] at hfK
      have hNcard : d ≤ (N.card : ℝ) := by
        have e1 : ∑ z, a x z = ∑ z ∈ N, a x z := by
          symm
          apply sum_subset (subset_univ _)
          intro z _ hz
          by_contra hne
          exact hz (mem_filter.mpr ⟨(E.2.2.1 x z hne).2.1, hne⟩)
        have := E.2.2.2.2.1 x hx
        have := (sum_le_card E) x N
        linarith
      have hX : (N.card : ℝ) * (d) ≤ ∑ p ∈ N, ∑ q ∈ Cs, a p q := by
        have : ∑ _p ∈ N, (d) ≤ ∑ p ∈ N, ∑ q ∈ Cs, a p q := by
          apply sum_le_sum; intro p hp
          have hpN := mem_filter.mp hp
          have hs : side p = !side x := by
            have := (E.2.2.1 x p hpN.2).2.2
            revert this; cases side x <;> cases side p <;> simp
          rw [hCs, (sum_to_side E) (side x) p hs]
          exact E.2.2.2.2.1 p hpN.1
        rw [sum_const, nsmul_eq_mul] at this; linarith
      have hNC : N ⊆ C := fun v hv => by
        have := mem_filter.mp hv; exact mem_filter.mpr ⟨this.1, Or.inr this.2⟩
      have hCsC : Cs ⊆ C := fun v hv => by
        have := mem_filter.mp hv; exact mem_filter.mpr ⟨this.1, Or.inl this.2⟩
      have hdisj : Disjoint N Cs := by
        rw [disjoint_left]; intro v hv hv'
        exact (E.2.2.1 x v (mem_filter.mp hv).2).2.2 (mem_filter.mp hv').2.symm
      have hE : 2 * ∑ p ∈ N, ∑ q ∈ Cs, a p q ≤ ∑ p ∈ C, ∑ q ∈ C, a p q := by
        have i1 : ∑ p ∈ N ∪ Cs, ∑ q ∈ C, a p q ≤ ∑ p ∈ C, ∑ q ∈ C, a p q :=
          sum_le_sum_of_subset_of_nonneg (union_subset hNC hCsC)
            fun p _ _ => sum_nonneg fun q _ => (a0 E) p q
        rw [sum_union hdisj] at i1
        have i2 : ∑ p ∈ N, ∑ q ∈ Cs, a p q ≤ ∑ p ∈ N, ∑ q ∈ C, a p q :=
          sum_le_sum fun p _ => sum_le_sum_of_subset_of_nonneg hCsC fun q _ _ => (a0 E) p q
        have i3 : ∑ p ∈ Cs, ∑ q ∈ N, a p q ≤ ∑ p ∈ Cs, ∑ q ∈ C, a p q :=
          sum_le_sum fun p _ => sum_le_sum_of_subset_of_nonneg hNC fun q _ _ => (a0 E) p q
        have i4 : ∑ p ∈ Cs, ∑ q ∈ N, a p q = ∑ p ∈ N, ∑ q ∈ Cs, a p q := by
          rw [sum_comm]
          exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => E.2.1 q p
        linarith
      have hCW : (C.card : ℝ) ≤ 2 * m := by
        have : C.card ≤ W.card := card_le_card (filter_subset _ _)
        have : (C.card : ℝ) ≤ W.card := by exact_mod_cast this
        linarith [(card_W E)]
      have hK2 := (two_sum_le_sq E) K
      have hNX : (d) * (d) ≤ N.card * (d) :=
        mul_le_mul_of_nonneg_right hNcard hd0
      have hθC : θ * C.card ≤ θ * (2 * m) := mul_le_mul_of_nonneg_left hCW hθ0
      have hθK : 0 ≤ θ * K.card := by positivity
      nlinarith
    · intro v hv hs
      have := (mem_filter.mp (hKC hv)).2
      rcases this with h | h
      · exact absurd h hs
      · rcases E.1 x v with h' | h'
        · exact absurd h' h
        · exact h'
  have layer_back : ∀ {V : Type} [Fintype V] [DecidableEq V] {a : V → V → ℝ} (ha : ∀ x y, 0 ≤ a x y) {θ : ℝ} {K : Finset V}
    (hcl : ∀ v ∈ K, θ ≤ ∑ u ∈ K, a v u) (j : ℕ), ∀ v ∈ Kseq a θ K (j + 1), θ ≤ ∑ u ∈ Kseq a θ K j, a v u := by
    clear * - Kseq Kseq_mono hK0 hKs
    intro V _ _ a ha θ K hcl j
    induction j with
    | zero =>
      intro v hv
      rw [hKs, hK0] at hv; rw [hK0]
      rcases mem_union.mp hv with h | h
      · exact hcl v h
      · exact (mem_filter.mp h).2
    | succ j ih =>
      intro v hv
      rw [hKs] at hv
      rcases mem_union.mp hv with h | h
      · refine (ih v h).trans ?_
        exact sum_le_sum_of_subset_of_nonneg (Kseq_mono a θ K (Nat.le_succ j))
          fun u _ _ => ha v u
      · exact (mem_filter.mp h).2
  have choose_avoid : ∀ {V : Type} [Fintype V] {a : V → V → ℝ} {β : Type} [DecidableEq β] (ha01 : ∀ x y, a x y = 0 ∨ a x y = 1)
    (π : V → β) (p : V) (hinj : ∀ u u', a p u ≠ 0 → a p u' ≠ 0 → π u = π u' → u = u')
    {θ : ℝ} (R : Finset V) (hR : θ ≤ ∑ u ∈ R, a p u) (Fk : Finset β) (hF : (Fk.card : ℝ) < θ), ∃ u ∈ R, a p u = 1 ∧ π u ∉ Fk := by
    clear * - hK0 hKs
    intro V _ a β _ ha01 π p hinj θ R hR Fk hF
    by_contra hcon
    push Not at hcon
    have hsum : ∑ u ∈ R, a p u = ((R.filter fun u => a p u = 1).card : ℝ) := by
      rw [card_filter]; push_cast
      refine sum_congr rfl fun u _ => ?_
      rcases ha01 p u with h | h <;> simp [h]
    have hsub : ((R.filter fun u => a p u = 1).card) ≤ Fk.card := by
      refine card_le_card_of_injOn π ?_ ?_
      · intro u hu
        have hu' := mem_filter.mp hu
        exact hcon u hu'.1 hu'.2
      · intro u hu u' hu' h
        have h1 := (mem_filter.mp hu).2
        have h2 := (mem_filter.mp hu').2
        exact hinj u u' (by rw [h1]; norm_num) (by rw [h2]; norm_num) h
    have : ((R.filter fun u => a p u = 1).card : ℝ) ≤ Fk.card := by exact_mod_cast hsub
    linarith
  have path_back_of : ∀ {V : Type} [Fintype V] [DecidableEq V] {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m d sh cv : ℝ} (E : ExpG a W side m d sh cv) {β : Type} [DecidableEq β] (π : V → β)
    (hinj : ∀ p u u', a p u ≠ 0 → a p u' ≠ 0 → π u = π u' → u = u')
    {θ : ℝ} (hθ0 : 0 < θ) {K : Finset V} (hcl : ∀ v ∈ K, θ ≤ ∑ u ∈ K, a v u)
    (L : ℕ) (hL : Odd L) (Lf : ℕ) (hLf : Lf + 1 ≤ L) (hfull : W ⊆ Kseq a θ K Lf)
    (x y : V) (hloc : ∀ v ∈ K, side v ≠ side x → a x v = 1)
    (hxy : side x ≠ side y) (hπxy : π x ≠ π y) (Fb : Finset β)
    (hF : (Fb.card : ℝ) + L + 1 < θ) (hy : y ∈ W), ∃ q : ℕ → V, q 0 = x ∧ q L = y ∧ (∀ i < L, a (q i) (q (i + 1)) = 1) ∧
      (∀ i j, i ≤ L → j ≤ L → π (q i) = π (q j) → i = j) ∧
      ∀ i, 0 < i → i < L → π (q i) ∉ Fb := by
    clear * - ExpG Kseq Kseq_mono a0 choose_avoid hK0 hKs layer_back
    intro V _ _ a W side m d sh cv E β _ π hinj θ hθ0 K hcl L hL Lf hLf hfull x y hloc hxy hπxy Fb hF hy
    have hback := layer_back (a0 E) hcl
    have key : ∀ k, k + 1 ≤ L → ∃ r : ℕ → V, r 0 = y ∧ (∀ j ≤ k, r j ∈ Kseq a θ K (L - 1 - j)) ∧
        (∀ j < k, a (r (j + 1)) (r j) = 1) ∧
        (∀ j ≤ k, side (r j) = if Even j then side y else !side y) ∧
        (∀ i j, i ≤ k → j ≤ k → π (r i) = π (r j) → i = j) ∧
        (∀ j ≤ k, π (r j) ≠ π x) ∧ (∀ j, 0 < j → j ≤ k → π (r j) ∉ Fb) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨fun _ => y, rfl, ?_, fun j hj => absurd hj (by omega), ?_, ?_, ?_, ?_⟩
        · intro j hj
          have : j = 0 := by omega
          subst this
          exact Kseq_mono a θ K (by omega) (hfull hy)
        · intro j hj
          have : j = 0 := by omega
          subst this; simp
        · intro i j hi hj _; omega
        · intro j _; exact fun h => hπxy h.symm
        · intro j h0 hj; omega
      | succ k ih =>
        intro hk
        obtain ⟨r, hr0, hrK, hra, hrs, hri, hrx, hrF⟩ := ih (by omega)
        have hlay : r k ∈ Kseq a θ K ((L - 2 - k) + 1) := by
          have := hrK k le_rfl
          rwa [show L - 1 - k = (L - 2 - k) + 1 by omega] at this
        have hw := hback (L - 2 - k) (r k) hlay
        set Fk : Finset β := (Fb ∪ (range (k + 1)).image (fun j => π (r j))) ∪ {π x} with hFk
        have hFkc : (Fk.card : ℝ) < θ := by
          have h1 : Fk.card ≤ Fb.card + (k + 1) + 1 := by
            refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
              (Nat.add_le_add_left ((card_image_le).trans (by simp)) _)) (by simp))
          have h2 : (Fk.card : ℝ) ≤ Fb.card + (k + 1) + 1 := by exact_mod_cast h1
          have h3 : ((k : ℝ) + 1) ≤ L := by exact_mod_cast (by omega : k + 1 ≤ L)
          linarith
        obtain ⟨u, huR, hau, huF⟩ := choose_avoid E.1 π (r k) (hinj (r k)) _ hw Fk hFkc
        simp only [hFk, mem_union, mem_image, mem_range, mem_singleton, not_or, not_exists,
          not_and] at huF
        obtain ⟨⟨huFb, huold⟩, hux⟩ := huF
        have hsu : side (r k) ≠ side u := (E.2.2.1 (r k) u (by rw [hau]; norm_num)).2.2
        refine ⟨fun j => if j = k + 1 then u else r j, by simp [hr0], ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j hj
          by_cases hjk : j = k + 1
          · simp only [hjk, if_true]
            have : L - 1 - (k + 1) = L - 2 - k := by omega
            rw [this]; exact huR
          · simp only [hjk, if_false]; exact hrK j (by omega)
        · intro j hj
          by_cases hjk : j = k
          · subst hjk; simp only [if_true, show j ≠ j + 1 by omega, if_false]
            rw [E.2.1]; exact hau
          · simp only [show j + 1 ≠ k + 1 by omega, show j ≠ k + 1 by omega, if_false]
            exact hra j (by omega)
        · intro j hj
          by_cases hjk : j = k + 1
          · simp only [hjk, if_true]
            have hk' := hrs k le_rfl
            have hpar : Even (k + 1) ↔ ¬ Even k := Nat.even_add_one
            by_cases he : Even k
            · rw [if_pos he] at hk'
              rw [if_neg (by rw [hpar]; exact not_not.mpr he)]
              revert hsu; rw [hk']; cases side u <;> cases side y <;> simp
            · rw [if_neg he] at hk'
              rw [if_pos (hpar.mpr he)]
              revert hsu; rw [hk']; cases side u <;> cases side y <;> simp
          · simp only [hjk, if_false]; exact hrs j (by omega)
        · intro i j hi hj h
          by_cases hik : i = k + 1 <;> by_cases hjk : j = k + 1
          · omega
          · simp only [hik, hjk, if_true, if_false] at h
            exact absurd h.symm (huold j (by omega))
          · simp only [hik, hjk, if_true, if_false] at h
            exact absurd h (huold i (by omega))
          · simp only [hik, hjk, if_false] at h
            exact hri i j (by omega) (by omega) h
        · intro j hj
          by_cases hjk : j = k + 1
          · simp only [hjk, if_true]; exact hux
          · simp only [hjk, if_false]; exact hrx j (by omega)
        · intro j h0 hj
          by_cases hjk : j = k + 1
          · simp only [hjk, if_true]; exact huFb
          · simp only [hjk, if_false]; exact hrF j h0 (by omega)
    obtain ⟨r, hr0, hrK, hra, hrs, hri, hrx, hrF⟩ := key (L - 1) (by omega)
    have hlast : r (L - 1) ∈ K := by
      have := hrK (L - 1) le_rfl
      rwa [show L - 1 - (L - 1) = 0 by omega, hK0] at this
    have hev : Even (L - 1) := by
      rcases hL with ⟨s, hs⟩; exact ⟨s, by omega⟩
    have hside : side (r (L - 1)) ≠ side x := by
      have := hrs (L - 1) le_rfl
      rw [if_pos hev] at this
      rw [this]; exact fun h => hxy h.symm
    have hax : a x (r (L - 1)) = 1 := hloc _ hlast hside
    refine ⟨fun i => if i = 0 then x else r (L - i), by simp, ?_, ?_, ?_, ?_⟩
    · simp only [show L ≠ 0 by omega, if_false, Nat.sub_self]; exact hr0
    · intro i hi
      by_cases h0 : i = 0
      · subst h0; simp only [if_true, show (0 : ℕ) + 1 ≠ 0 by omega, if_false]
        simpa using hax
      · simp only [h0, if_false, show i + 1 ≠ 0 by omega]
        have := hra (L - (i + 1)) (by omega)
        rwa [show L - (i + 1) + 1 = L - i by omega] at this
    · intro i j hi hj h
      by_cases h0 : i = 0 <;> by_cases h0' : j = 0
      · omega
      · simp only [h0, h0', if_true, if_false] at h
        exact absurd h.symm (hrx (L - j) (by omega))
      · simp only [h0, h0', if_true, if_false] at h
        exact absurd h (hrx (L - i) (by omega))
      · simp only [h0, h0', if_false] at h
        have := hri (L - i) (L - j) (by omega) (by omega) h
        omega
    · intro i h0 hi
      simp only [show i ≠ 0 by omega, if_false]
      exact hrF (L - i) (by omega) (by omega)
  have cross_le : ∀ {V : Type} [Fintype V] [DecidableEq V] {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m d sh cv : ℝ} (E : ExpG a W side m d sh cv) {θ : ℝ} {X Y : Finset V}
    (h : ∀ q ∈ Y, ∑ p ∈ X, a q p ≤ θ), ∑ p ∈ X, ∑ q ∈ Y, a p q ≤ θ * Y.card := by
    clear * - ExpG hK0 hKs
    intro V _ _ a W side m d sh cv E θ X Y h
    rw [sum_comm]
    calc ∑ q ∈ Y, ∑ p ∈ X, a p q = ∑ q ∈ Y, ∑ p ∈ X, a q p :=
          sum_congr rfl fun q _ => sum_congr rfl fun p _ => E.2.1 p q
      _ ≤ ∑ _q ∈ Y, θ := sum_le_sum h
      _ = θ * Y.card := by rw [sum_const, nsmul_eq_mul]; ring
  have sum_compl_eq : ∀ {V : Type} [Fintype V] [DecidableEq V] {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m d sh cv : ℝ} (E : ExpG a W side m d sh cv) (v : V) (T : Finset V), ∑ u ∈ univ \ T, a v u = ∑ u ∈ W \ T, a v u := by
    clear * - ExpG hK0 hKs
    intro V _ _ a W side m d sh cv E v T
    symm
    apply sum_subset
    · intro z hz; exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hz).2⟩
    · intro z hz hzW
      by_contra hne
      exact hzW (mem_sdiff.mpr ⟨(E.2.2.1 v z hne).2.1, (mem_sdiff.mp hz).2⟩)
  have deg_split : ∀ {V : Type} [Fintype V] [DecidableEq V] {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m d sh cv : ℝ} (E : ExpG a W side m d sh cv) {P T : Finset V} (hPT : P ⊆ T) {v : V}
    (hv : v ∈ W), d ≤ ∑ u ∈ P, a v u + ∑ u ∈ T \ P, a v u + ∑ u ∈ W \ T, a v u := by
    clear * - ExpG hK0 hKs sum_compl_eq
    intro V _ _ a W side m d sh cv E P T hPT v hv
    have e1 : ∑ u ∈ T \ P, a v u + ∑ u ∈ P, a v u = ∑ u ∈ T, a v u := sum_sdiff hPT
    have e2 : ∑ u ∈ univ \ T, a v u + ∑ u ∈ T, a v u = ∑ u, a v u := sum_sdiff (subset_univ T)
    have e3 := (sum_compl_eq E) v T
    have := E.2.2.2.2.1 v hv
    linarith
  have terminal : ∀ {V : Type} [Fintype V] [DecidableEq V] {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m d sh cv : ℝ} (E : ExpG a W side m d sh cv) {θ : ℝ} (R : Finset V)
    (hnot : ¬ W ⊆ Tset a θ R), d - θ ≤ ((W \ R).card : ℝ) := by
    clear * - ExpG Tset hK0 hKs lt_of_not_mem_Tset sum_compl_le
    intro V _ _ a W side m d sh cv E θ R hnot
    rw [Finset.not_subset] at hnot
    obtain ⟨z, hzW, hz⟩ := hnot
    have hlt := lt_of_not_mem_Tset hz
    have hsplit : ∑ u ∈ univ \ R, a z u + ∑ u ∈ R, a z u = ∑ u, a z u := sum_sdiff (subset_univ R)
    have := (sum_compl_le E) z R
    have := E.2.2.2.2.1 z hzW
    linarith
  have block : ∀ {V : Type} [Fintype V] [DecidableEq V] {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m d sh cv : ℝ} (E : ExpG a W side m d sh cv) {θ Δ Es : ℝ} (hθ0 : 0 < θ)
    (hΔ : ∀ v, ∑ y, a v y ≤ Δ) (hΔ0 : 0 ≤ Δ) (hEs0 : 0 < Es) (hEs : Es + 2 * θ * m ≤ cv)
    {P Q R S T : Finset V} (hPQ : P ⊆ Q) (hQR : Q ⊆ R) (hRS : R ⊆ S) (hST : S ⊆ T)
    (hTW : T ⊆ W)
    (hTP : Tset a θ P ⊆ Q) (hTQ : Tset a θ Q ⊆ R) (hTR : Tset a θ R ⊆ S)
    (hTS : Tset a θ S ⊆ T)
    (h1 : sh ≤ R.card) (h2 : sh ≤ (W \ R).card), 2 * (d - θ) - Δ * (2 * θ * m) / Es ≤ ((T \ P).card : ℝ) := by
    clear * - ExpG Tset a0 card_W cross_le deg_split hK0 hKs lt_of_not_mem_Tset
    intro V _ _ a W side m d sh cv E θ Δ Es hθ0 hΔ hΔ0 hEs0 hEs P Q R S T hPQ hQR hRS hST hTW hTP hTQ hTR hTS h1 h2
    have hm := E.2.2.2.2.2.1
    have hSW : S ⊆ W := hST.trans hTW
    have hRW : R ⊆ W := hRS.trans hSW
    have hWc := (card_W E)
    set A := R \ Q with hA
    set B := S \ R with hB
    have hdisjAB : Disjoint A B := by
      rw [disjoint_left]; intro q h1 h2
      exact (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1
    have hsplitW : W \ R = B ∪ (W \ S) := by
      ext q; simp only [hB, mem_sdiff, mem_union]
      constructor
      · rintro ⟨hqW, hqR⟩
        by_cases hqS : q ∈ S
        · exact Or.inl ⟨hqS, hqR⟩
        · exact Or.inr ⟨hqW, hqS⟩
      · rintro (⟨hqS, hqR⟩ | ⟨hqW, hqS⟩)
        · exact ⟨hSW hqS, hqR⟩
        · exact ⟨hqW, fun h => hqS (hRS h)⟩
    have hdisjW : Disjoint B (W \ S) := by
      rw [disjoint_left]; intro q h1 h2; exact (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1
    have hcardW : ((B.card : ℝ)) + (W \ S).card ≤ 2 * m := by
      have e : B.card + (W \ S).card = (W \ R).card := by
        rw [hsplitW, card_union_of_disjoint hdisjW]
      have : (W \ R).card ≤ W.card := card_le_card sdiff_subset
      have : ((B.card : ℝ)) + (W \ S).card ≤ W.card := by exact_mod_cast e ▸ this
      linarith
    have hcut := E.2.2.2.2.2.2 R hRW h1 h2
    rw [hsplitW] at hcut
    have hsumU : ∑ p ∈ R, ∑ q ∈ B ∪ (W \ S), a p q =
        ∑ p ∈ R, ∑ q ∈ B, a p q + ∑ p ∈ R, ∑ q ∈ W \ S, a p q := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun p _ => sum_union hdisjW
    rw [hsumU] at hcut
    have hRB : ∑ p ∈ A, ∑ q ∈ B, a p q + ∑ p ∈ Q, ∑ q ∈ B, a p q = ∑ p ∈ R, ∑ q ∈ B, a p q :=
      sum_sdiff hQR (f := fun p => ∑ q ∈ B, a p q)
    have hc1 : ∑ p ∈ R, ∑ q ∈ W \ S, a p q ≤ θ * (W \ S).card :=
      (cross_le E) fun q hq => (lt_of_not_mem_Tset fun h => (mem_sdiff.mp hq).2 (hTR h)).le
    have hc2 : ∑ p ∈ Q, ∑ q ∈ B, a p q ≤ θ * B.card :=
      (cross_le E) fun q hq => (lt_of_not_mem_Tset fun h => (mem_sdiff.mp hq).2 (hTQ h)).le
    have hθc : θ * (B.card + (W \ S).card) ≤ θ * (2 * m) :=
      mul_le_mul_of_nonneg_left hcardW hθ0.le
    have hSAB : Es ≤ ∑ p ∈ A, ∑ q ∈ B, a p q := by nlinarith
    set Λ : V → ℝ := fun v => ∑ u ∈ W \ T, a v u with hΛ
    have hΛ0 : ∀ v, 0 ≤ Λ v := fun v => sum_nonneg fun u _ => (a0 E) v u
    have hleak : ∑ v ∈ S, Λ v ≤ θ * (2 * m) := by
      have h := cross_le E (X := S) (Y := W \ T) (θ := θ)
        fun q hq => (lt_of_not_mem_Tset fun h => (mem_sdiff.mp hq).2 (hTS h)).le
      have hc : ((W \ T).card : ℝ) ≤ 2 * m := by
        have : (W \ T).card ≤ W.card := card_le_card sdiff_subset
        have : ((W \ T).card : ℝ) ≤ W.card := by exact_mod_cast this
        linarith
      have := mul_le_mul_of_nonneg_left hc hθ0.le
      simp only [hΛ]; linarith
    have hleakAB : ∑ x ∈ A, Λ x + ∑ y ∈ B, Λ y ≤ θ * (2 * m) := by
      rw [← sum_union hdisjAB]
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => hΛ0 v) hleak
      exact union_subset (sdiff_subset.trans hRS) sdiff_subset
    set F := (A ×ˢ B).filter (fun p => a p.1 p.2 = 1) with hF
    have hconv : ∀ h : V × V → ℝ, ∑ p ∈ F, h p = ∑ x ∈ A, ∑ y ∈ B, a x y * h (x, y) := by
      intro h
      rw [hF, sum_filter, sum_product]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rcases E.1 x y with h' | h' <;> simp [h']
    have hFcard : (F.card : ℝ) = ∑ x ∈ A, ∑ y ∈ B, a x y := by
      have := hconv (fun _ => 1)
      simp only [sum_const, nsmul_eq_mul, mul_one] at this
      rw [← this]
    have hFpos : (0 : ℝ) < F.card := by rw [hFcard]; linarith
    have hFne : F.Nonempty := by
      rw [← card_pos]; exact_mod_cast hFpos
    have hFsum : ∑ p ∈ F, (Λ p.1 + Λ p.2) ≤ Δ * (θ * (2 * m)) := by
      rw [hconv]
      have e : ∑ x ∈ A, ∑ y ∈ B, a x y * (Λ x + Λ y) =
          ∑ x ∈ A, Λ x * ∑ y ∈ B, a x y + ∑ y ∈ B, Λ y * ∑ x ∈ A, a y x := by
        simp only [mul_add, sum_add_distrib]
        congr 1
        · exact sum_congr rfl fun x _ => by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
        · rw [sum_comm]
          exact sum_congr rfl fun y _ => by
            rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [E.2.1 y x]; ring
      rw [e]
      have hb1 : ∀ x, ∑ y ∈ B, a x y ≤ Δ := fun x =>
        (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun y _ _ => (a0 E) x y).trans (hΔ x)
      have hb2 : ∀ y, ∑ x ∈ A, a y x ≤ Δ := fun y =>
        (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun x _ _ => (a0 E) y x).trans (hΔ y)
      have t1 : ∑ x ∈ A, Λ x * ∑ y ∈ B, a x y ≤ ∑ x ∈ A, Λ x * Δ :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb1 x) (hΛ0 x)
      have t2 : ∑ y ∈ B, Λ y * ∑ x ∈ A, a y x ≤ ∑ y ∈ B, Λ y * Δ :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hb2 y) (hΛ0 y)
      rw [← sum_mul] at t1 t2
      nlinarith
    have hgsum : ∑ p ∈ F, (Δ * (θ * (2 * m)) / F.card) = Δ * (θ * (2 * m)) := by
      rw [sum_const, nsmul_eq_mul]; field_simp
    obtain ⟨⟨x, y⟩, hp, hle⟩ := exists_le_of_sum_le hFne (hFsum.trans hgsum.ge)
    simp only [hF, mem_filter, mem_product] at hp
    obtain ⟨⟨hxA, hyB⟩, hxy1⟩ := hp
    simp only at hxy1 hle
    have hΛle : Λ x + Λ y ≤ Δ * (2 * θ * m) / Es := by
      refine hle.trans ?_
      have h0 : 0 ≤ Δ * (θ * (2 * m)) := by positivity
      calc Δ * (θ * (2 * m)) / F.card ≤ Δ * (θ * (2 * m)) / Es :=
            div_le_div_of_nonneg_left h0 hEs0 (hFcard ▸ hSAB)
        _ = Δ * (2 * θ * m) / Es := by ring_nf
    have hxR := (mem_sdiff.mp hxA).1
    have hxQ := (mem_sdiff.mp hxA).2
    have hyS := (mem_sdiff.mp hyB).1
    have hyR := (mem_sdiff.mp hyB).2
    have hxW : x ∈ W := hRW hxR
    have hyW : y ∈ W := hSW hyS
    have hsxy : side x ≠ side y := (E.2.2.1 x y (by rw [hxy1]; norm_num)).2.2
    have hxP : ∑ u ∈ P, a x u < θ := lt_of_not_mem_Tset fun h => hxQ (hTP h)
    have hyP : ∑ u ∈ P, a y u < θ := by
      have := lt_of_not_mem_Tset (fun h => hyR (hTQ h) : y ∉ Tset a θ Q)
      exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hPQ fun u _ _ => (a0 E) y u) this
    have hPT : P ⊆ T := hPQ.trans (hQR.trans (hRS.trans hST))
    have dx := (deg_split E) hPT hxW
    have dy := (deg_split E) hPT hyW
    have hpt : ∑ u ∈ T \ P, a x u + ∑ u ∈ T \ P, a y u ≤ ((T \ P).card : ℝ) := by
      rw [← sum_add_distrib]
      calc ∑ u ∈ T \ P, (a x u + a y u) ≤ ∑ _u ∈ T \ P, (1 : ℝ) := by
            refine sum_le_sum fun u _ => ?_
            rcases E.1 x u with h | h <;> rcases E.1 y u with h' | h'
            · rw [h, h']; norm_num
            · rw [h, h']; norm_num
            · rw [h, h']; norm_num
            · exfalso
              have s1 := (E.2.2.1 x u (by rw [h]; norm_num)).2.2
              have s2 := (E.2.2.1 y u (by rw [h']; norm_num)).2.2
              revert hsxy s1 s2
              cases side x <;> cases side y <;> cases side u <;> simp
        _ = (T \ P).card := by simp
    simp only [hΛ] at hΛle
    linarith
  have fullB : ∀ {V : Type} [Fintype V] [DecidableEq V] {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m d sh cv : ℝ} (E : ExpG a W side m d sh cv) {θ Δ Es : ℝ} (hθ0 : 0 < θ)
    (hΔ : ∀ v, ∑ y, a v y ≤ Δ) (hΔ0 : 0 ≤ Δ) (hEs0 : 0 < Es) (hEs : Es + 2 * θ * m ≤ cv)
    (hdθ : θ + sh ≤ d) {K : Finset V} (hKW : K ⊆ W) {kcs : ℝ} (hKc : kcs ≤ K.card)
    (hsh : sh ≤ kcs) (n : ℕ)
    (hcov : 2 * m < kcs + n * (2 * (d - θ) - Δ * (2 * θ * m) / Es) + (d - θ)), W ⊆ Kseq a θ K (4 * n + 1) := by
    clear * - ExpG Kseq Kseq_mono Kseq_sub Tset Tset_Kseq block card_W full_of_small hK0 hKs terminal
    intro V _ _ a W side m d sh cv E θ Δ Es hθ0 hΔ hΔ0 hEs0 hEs hdθ K hKW kcs hKc hsh n hcov
    have hm := E.2.2.2.2.2.1
    set R := Kseq a θ K with hR
    have hRW : ∀ i, R i ⊆ W := (Kseq_sub E) hθ0 hKW
    have hKR : ∀ i, K ⊆ R i := fun i => (hK0 a θ K) ▸ Kseq_mono a θ K (Nat.zero_le i)
    have hTR : ∀ i, Tset a θ (R i) ⊆ R (i + 1) := Tset_Kseq a θ K
    have hRm : ∀ {i j}, i ≤ j → R i ⊆ R j := fun hij => Kseq_mono a θ K hij
    set β : ℝ := 2 * (d - θ) - Δ * (2 * θ * m) / Es with hβ
    have P : ∀ n : ℕ, W ⊆ R (4 * n) ∨ (kcs : ℝ) + n * β ≤ (R (4 * n)).card := by
      intro n
      induction n with
      | zero => right; simp [hR, hK0]; exact hKc
      | succ n ih =>
        rcases ih with hW | hc
        · left; exact hW.trans (hRm (by omega))
        · by_cases hs : ((W \ R (4 * n + 2)).card : ℝ) < sh
          · left
            have := ((full_of_small E) hdθ _ hs).trans (hTR (4 * n + 2))
            exact this.trans (hRm (by omega))
          · right
            push Not at hs
            have hK2 : sh ≤ ((R (4 * n + 2)).card : ℝ) := by
              have : K.card ≤ (R (4 * n + 2)).card := card_le_card (hKR _)
              have : (K.card : ℝ) ≤ (R (4 * n + 2)).card := by exact_mod_cast this
              linarith
            have hb := (block E) hθ0 hΔ hΔ0 hEs0 hEs (hRm (by omega : 4 * n ≤ 4 * n + 1))
              (hRm (by omega : 4 * n + 1 ≤ 4 * n + 2)) (hRm (by omega : 4 * n + 2 ≤ 4 * n + 3))
              (hRm (by omega : 4 * n + 3 ≤ 4 * n + 4)) (hRW _)
              (hTR _) (hTR _) (hTR _) (hTR _) hK2 hs
            have hsd : (R (4 * n + 4) \ R (4 * n)).card + (R (4 * n)).card =
                (R (4 * n + 4)).card := card_sdiff_add_card_eq_card (hRm (by omega))
            have hsd' : ((R (4 * n + 4) \ R (4 * n)).card : ℝ) + (R (4 * n)).card =
                (R (4 * n + 4)).card := by exact_mod_cast hsd
            have e : 4 * (n + 1) = 4 * n + 4 := by ring
            rw [e]
            push_cast
            linarith
    rcases P n with hW | hc
    · exact hW.trans (hRm (by omega))
    · by_contra hn
      have hnot : ¬ W ⊆ Tset a θ (R (4 * n)) := fun h => hn (h.trans (hTR (4 * n)))
      have ht := (terminal E) (R (4 * n)) hnot
      have hsd : (W \ R (4 * n)).card + (R (4 * n)).card = W.card :=
        card_sdiff_add_card_eq_card (hRW _)
      have hsd' : ((W \ R (4 * n)).card : ℝ) + (R (4 * n)).card = W.card := by exact_mod_cast hsd
      have := (card_W E)
      linarith
  have path_backB : ∀ {V : Type} [Fintype V] [DecidableEq V] {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m d sh cv : ℝ} (E : ExpG a W side m d sh cv) {β : Type} [DecidableEq β] (π : V → β)
    (hinj : ∀ p u u', a p u ≠ 0 → a p u' ≠ 0 → π u = π u' → u = u')
    {θ Δ Es : ℝ} (hθ0 : 0 < θ) (hΔ : ∀ v, ∑ y, a v y ≤ Δ) (hΔ0 : 0 ≤ Δ) (hEs0 : 0 < Es)
    (hEs : Es + 2 * θ * m ≤ cv) (hdθ : θ + sh ≤ d) (hd0 : 0 ≤ d)
    {kcs : ℝ} (hk0 : 0 ≤ kcs) (hkc : kcs ^ 2 ≤ 4 * d ^ 2 - 8 * θ * m) (hsh : sh ≤ kcs)
    (n : ℕ) (hcov : 2 * m < kcs + n * (2 * (d - θ) - Δ * (2 * θ * m) / Es) + (d - θ))
    (L : ℕ) (hL : Odd L) (hLn : 4 * n + 2 ≤ L) (x y : V) (hx : x ∈ W) (hy : y ∈ W)
    (hxy : side x ≠ side y) (hπxy : π x ≠ π y) (Fb : Finset β)
    (hF : (Fb.card : ℝ) + L + 1 < θ), ∃ q : ℕ → V, q 0 = x ∧ q L = y ∧ (∀ i < L, a (q i) (q (i + 1)) = 1) ∧
      (∀ i j, i ≤ L → j ≤ L → π (q i) = π (q j) → i = j) ∧
      ∀ i, 0 < i → i < L → π (q i) ∉ Fb := by
    clear * - ExpG core fullB hK0 hKs path_back_of
    intro V _ _ a W side m d sh cv E β _ π hinj θ Δ Es hθ0 hΔ hΔ0 hEs0 hEs hdθ hd0 kcs hk0 hkc hsh n hcov L hL hLn x y hx hy hxy hπxy Fb hF
    obtain ⟨K, hKW, hcl, hKsq, hloc⟩ := (core E) hθ0.le hd0 x hx
    have hKc : kcs ≤ K.card := by
      by_contra hcon
      push Not at hcon
      have h0 : (0 : ℝ) ≤ K.card := Nat.cast_nonneg _
      have : (K.card : ℝ) ^ 2 < kcs ^ 2 := pow_lt_pow_left₀ hcon h0 two_ne_zero
      linarith
    have hfull := (fullB E) hθ0 hΔ hΔ0 hEs0 hEs hdθ hKW hKc hsh n hcov
    exact (path_back_of E) π hinj hθ0 hcl L hL (4 * n + 1) (by omega) hfull x y hloc hxy hπxy Fb hF hy
  exact @path_backB

open Classical Finset in
set_option maxHeartbeats 400000000 in
theorem P_expg :
    let CovW := fun {V : Type} [Fintype V] (bip : Bool) (side : V → Bool) => (open Classical in Finset.univ.filter fun p => bip = true → p.2 = side p.1 : Finset (V × Bool))
    let CovAdj := fun {V : Type} (H : SimpleGraph V) (p q : V × Bool) => (H.Adj p.1 q.1 ∧ p.2 ≠ q.2 : Prop)
    let eC := fun {V : Type} (H : SimpleGraph V) (X Y : Finset (V × Bool)) => (open Classical in ((X ×ˢ Y).filter fun pq => CovAdj H pq.1 pq.2).card : ℕ)
    let cW := fun {V : Type} [Fintype V] (bip : Bool) (side : V → Bool) (Z : Finset V) => (univ.filter fun p => (bip = true → p.2 = side p.1) ∧ p.1 ∉ Z : Finset (V × Bool))
    let cAdj := fun {V : Type} [Fintype V] (H D : SimpleGraph V) (bip : Bool) (side : V → Bool) (Z : Finset V) (p q : V × Bool) => (p ∈ cW bip side Z ∧ q ∈ cW bip side Z ∧ H.Adj p.1 q.1 ∧ ¬ D.Adj p.1 q.1 ∧ p.2 ≠ q.2 : Prop)
    let cA := fun {V : Type} [Fintype V] (H D : SimpleGraph V) (bip : Bool) (side : V → Bool) (Z : Finset V) => (fun p q => if cAdj H D bip side Z p q then 1 else 0 : V × Bool → V × Bool → ℝ)
    let tot := fun {V : Type} [Fintype V] (E : V → V → Prop) => (#(univ.filter fun p : V × V => E p.1 p.2) : ℕ)
    let ShoreCutΔ := fun {V : Type} [Fintype V] (H : SimpleGraph V) (bip : Bool) (side : V → Bool) (Δ τ : ℝ) => (
        ∀ X ⊆ CovW bip side, Δ / 4 ≤ X.card → Δ / 4 ≤ (CovW bip side \ X).card →
          τ * Δ ^ 2 ≤ eC H X (CovW bip side \ X) : Prop)
    let ExpG := fun {V : Type} [Fintype V] [DecidableEq V] (a : V → V → ℝ) (W : Finset V) (side : V → Bool) (m d sh cv : ℝ) => (∀ x y, a x y = 0 ∨ a x y = 1) ∧ (∀ x y, a x y = a y x) ∧ (∀ x y, a x y ≠ 0 → x ∈ W ∧ y ∈ W ∧ side x ≠ side y) ∧ (∀ b, ((W.filter fun x => side x = b).card : ℝ) ≤ m) ∧ (∀ v ∈ W, d ≤ ∑ y, a v y) ∧ (0 < m) ∧ (∀ X ⊆ W, sh ≤ X.card → sh ≤ (W \ X).card → cv ≤ ∑ p ∈ X, ∑ q ∈ W \ X, a p q)
    ∀ {V : Type} [Fintype V] (H D : SimpleGraph V) (bip : Bool) (side : V → Bool)
        (hbip : bip = true → ∀ u v, H.Adj u v → side u ≠ side v) (Δ τ m dH δD T δZ d cv : ℝ) (Z : Finset V)
        (hcut : ShoreCutΔ H bip side Δ τ) (hΔ0 : 0 ≤ Δ)
        (hmin : ∀ v, dH ≤ H.degree v) (hmax : ∀ v, (H.degree v : ℝ) ≤ Δ)
        (hside : ∀ b, (#(univ.filter fun v => bip = true → side v = b) : ℝ) ≤ m) (hm : 0 < m)
        (hD : ∀ v, (D.degree v : ℝ) ≤ δD) (hT : ((tot D.Adj : ℕ) : ℝ) ≤ T) (hZ : (#Z : ℝ) ≤ δZ)
        (hd : d ≤ dH - δD - δZ) (hcv : cv ≤ τ * Δ ^ 2 - T - δZ * Δ), ExpG (cA H D bip side Z) (cW bip side Z) Prod.snd m d (Δ / 4) cv := by
  intro CovW CovAdj eC cW cAdj cA tot ShoreCutΔ ExpG
  classical
  have cA_sum : ∀ {V : Type} [Fintype V] (H D : SimpleGraph V) (bip : Bool) (side : V → Bool) (Z : Finset V) (p : V × Bool)
    (Y : Finset (V × Bool)), ∑ q ∈ Y, cA H D bip side Z p q = #(Y.filter fun q => cAdj H D bip side Z p q) := by
    clear * - cA cAdj
    intro V _ H D bip side Z p Y
    rw [card_filter]; push_cast; rfl
  have card_fst_le : ∀ {V : Type} [Fintype V] {Q : V × Bool → Prop} {P : V → Prop} [DecidablePred Q] [DecidablePred P] (s : Bool)
    (h : ∀ q, Q q → P q.1 ∧ q.2 ≠ s), #(univ.filter Q) ≤ #(univ.filter P) := by
    clear * -
    intro V _ Q P _ _ s h
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro q hq
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_coe] at hq ⊢
      exact (h q hq).1
    · intro q hq q' hq' he
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq hq'
      have a := (h q hq).2; have b := (h q' hq').2
      refine Prod.ext he ?_
      revert a b; cases q.2 <;> cases q'.2 <;> cases s <;> simp
  have cAdj_symm : ∀ {V : Type} [Fintype V] {H D : SimpleGraph V} {bip : Bool} {side : V → Bool} {Z : Finset V} {p q : V × Bool}
    (h : cAdj H D bip side Z p q), cAdj H D bip side Z q p := by
    clear * - cAdj
    intro V _ H D bip side Z p q h
    exact 
      ⟨h.2.1, h.1, h.2.2.1.symm, fun h' => h.2.2.2.1 h'.symm, fun e => h.2.2.2.2 e.symm⟩
  have dpairs_le : ∀ {V : Type} [Fintype V] (D : SimpleGraph V) (X Y : Finset (V × Bool)) (hXY : Disjoint X Y), (∑ p ∈ X, (#(Y.filter fun q => D.Adj p.1 q.1 ∧ q.2 ≠ p.2) : ℝ)) ≤ (tot D.Adj : ℝ) := by
    clear * - tot
    intro V _ D X Y hXY
    have e : ∑ p ∈ X, #(Y.filter fun q => D.Adj p.1 q.1 ∧ q.2 ≠ p.2) =
        #((X ×ˢ Y).filter fun pq : (V × Bool) × (V × Bool) => D.Adj pq.1.1 pq.2.1 ∧ pq.2.2 ≠ pq.1.2) := by
      rw [card_filter, sum_product]
      exact sum_congr rfl fun p _ => by rw [card_filter]
    have key : #((X ×ˢ Y).filter fun pq : (V × Bool) × (V × Bool) => D.Adj pq.1.1 pq.2.1 ∧ pq.2.2 ≠ pq.1.2)
        ≤ tot D.Adj := by
      unfold tot
      refine card_le_card_of_injOn
        (fun pq : (V × Bool) × (V × Bool) => if pq.1.2 then (pq.1.1, pq.2.1) else (pq.2.1, pq.1.1)) ?_ ?_
      · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
        simp only [coe_filter, mem_product, Set.mem_setOf_eq] at h
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
        cases b
        · simpa using h.2.1.symm
        · simpa using h.2.1
      · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ h' he
        simp only [coe_filter, mem_product, Set.mem_setOf_eq] at h h'
        obtain ⟨⟨hx, hy⟩, -, hne⟩ := h
        obtain ⟨⟨hx', hy'⟩, -, hne'⟩ := h'
        cases b <;> cases b' <;> cases d <;> cases d' <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, ne_eq, not_true_eq_false,
            Bool.true_eq_false, not_false_eq_true] at he hne hne' ⊢
        · exact ⟨⟨he.2, trivial⟩, he.1, trivial⟩
        · obtain ⟨rfl, rfl⟩ := he
          exact absurd hy (disjoint_left.mp hXY hx')
        · obtain ⟨rfl, rfl⟩ := he
          exact absurd hy' (disjoint_left.mp hXY hx)
        · exact ⟨⟨he.1, trivial⟩, he.2, trivial⟩
    rw [← e] at key
    exact_mod_cast key
  have covAdj_card_le : ∀ {V : Type} [Fintype V] (H : SimpleGraph V) (z : V × Bool) (Y : Finset (V × Bool)), #(Y.filter fun q => CovAdj H z q) ≤ H.degree z.1 := by
    clear * - CovAdj card_fst_le
    intro V _ H z Y
    have h1 : Y.filter (fun q => CovAdj H z q) ⊆
        univ.filter (fun q : V × Bool => H.Adj z.1 q.1 ∧ q.2 ≠ z.2) := by
      intro q hq
      rw [mem_filter] at hq
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hq.2.1, fun e => hq.2.2 e.symm⟩
    have h2 := card_fst_le (Q := fun q : V × Bool => H.Adj z.1 q.1 ∧ q.2 ≠ z.2) (P := H.Adj z.1) z.2
      (fun q h => h)
    have e : #(univ.filter (H.Adj z.1)) = H.degree z.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext; simp
    rw [e] at h2
    exact (card_le_card h1).trans h2
  have eC_sum : ∀ {V : Type} [Fintype V] (H : SimpleGraph V) (A B : Finset (V × Bool)), (eC H A B : ℝ) = ∑ p ∈ A, (#(B.filter fun q => CovAdj H p q) : ℝ) := by
    clear * - CovAdj eC
    intro V _ H A B
    dsimp only [eC]
    rw [card_filter, sum_product]
    push_cast
    refine sum_congr rfl fun p _ => ?_
    rw [card_filter]
    push_cast
    try rfl
  have eC_swap : ∀ {V : Type} [Fintype V] (H : SimpleGraph V) (A B : Finset (V × Bool)), ∑ p ∈ A, (#(B.filter fun q => CovAdj H p q) : ℝ) =
      ∑ q ∈ B, (#(A.filter fun p => CovAdj H q p) : ℝ) := by
    clear * - CovAdj
    intro V _ H A B
    simp only [card_filter]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
    have : CovAdj H p q ↔ CovAdj H q p :=
      ⟨fun h => ⟨h.1.symm, fun e => h.2 e.symm⟩, fun h => ⟨h.1.symm, fun e => h.2 e.symm⟩⟩
    simp only [this]
  have expG_of_cutΔ : ∀ {V : Type} [Fintype V] (H D : SimpleGraph V) (bip : Bool) (side : V → Bool)
    (hbip : bip = true → ∀ u v, H.Adj u v → side u ≠ side v) (Δ τ m dH δD T δZ d cv : ℝ) (Z : Finset V)
    (hcut : ShoreCutΔ H bip side Δ τ) (hΔ0 : 0 ≤ Δ)
    (hmin : ∀ v, dH ≤ H.degree v) (hmax : ∀ v, (H.degree v : ℝ) ≤ Δ)
    (hside : ∀ b, (#(univ.filter fun v => bip = true → side v = b) : ℝ) ≤ m) (hm : 0 < m)
    (hD : ∀ v, (D.degree v : ℝ) ≤ δD) (hT : ((tot D.Adj : ℕ) : ℝ) ≤ T) (hZ : (#Z : ℝ) ≤ δZ)
    (hd : d ≤ dH - δD - δZ) (hcv : cv ≤ τ * Δ ^ 2 - T - δZ * Δ), ExpG (cA H D bip side Z) (cW bip side Z) Prod.snd m d (Δ / 4) cv := by
    clear * - CovAdj CovW ExpG ShoreCutΔ cA cA_sum cAdj cAdj_symm cW card_fst_le covAdj_card_le dpairs_le eC_sum eC_swap tot
    intro V _ H D bip side hbip Δ τ m dH δD T δZ d cv Z hcut hΔ0 hmin hmax hside hm hD hT hZ hd hcv
    have hcA01 : ∀ p q, cA H D bip side Z p q = 0 ∨ cA H D bip side Z p q = 1 := by
      intro p q; dsimp only [cA]; split_ifs <;> simp
    have hDn' : ∀ p : V × Bool, #(univ.filter fun q : V × Bool => D.Adj p.1 q.1 ∧ q.2 ≠ p.2) ≤
        D.degree p.1 := by
      intro p
      have := card_fst_le (Q := fun q : V × Bool => D.Adj p.1 q.1 ∧ q.2 ≠ p.2) (P := D.Adj p.1) p.2
        (fun q h => h)
      have e : #(univ.filter (D.Adj p.1)) = D.degree p.1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext; simp
      rw [e] at this
      exact this
    have hDn : ∀ p : V × Bool, (#(univ.filter fun q : V × Bool => D.Adj p.1 q.1 ∧ q.2 ≠ p.2) : ℝ) ≤ δD :=
      fun p => le_trans (by exact_mod_cast hDn' p) (hD p.1)
    have hZn : ∀ p : V × Bool, (#(univ.filter fun q : V × Bool => q.1 ∈ Z ∧ q.2 ≠ p.2) : ℝ) ≤ δZ := by
      intro p
      have := card_fst_le (Q := fun q : V × Bool => q.1 ∈ Z ∧ q.2 ≠ p.2) (P := fun v => v ∈ Z) p.2
        (fun q h => h)
      have h3 := le_trans this (card_le_card (fun v hv => by simpa using hv) : _ ≤ #Z)
      exact le_trans (by exact_mod_cast h3) hZ
    have hδZ0 : 0 ≤ δZ := le_trans (Nat.cast_nonneg _) hZ
    have hsideW : ∀ b, ((((cW bip side Z).filter fun x => x.2 = b).card : ℕ) : ℝ) ≤ m := by
      intro b
      refine le_trans ?_ (hside b)
      have : (cW bip side Z).filter (fun x => x.2 = b) ⊆
          univ.filter (fun q : V × Bool => (bip = true → side q.1 = b) ∧ q.2 ≠ !b) := by
        intro q hq
        simp only [cW, mem_filter, mem_univ, true_and] at hq ⊢
        refine ⟨fun hb => by rw [← hq.2, ← hq.1.1 hb], by rw [hq.2]; cases b <;> simp⟩
      have h2 := card_fst_le (Q := fun q : V × Bool => (bip = true → side q.1 = b) ∧ q.2 ≠ !b)
        (P := fun v => bip = true → side v = b) (!b) (fun q h => h)
      exact_mod_cast (card_le_card this).trans h2
    refine ⟨hcA01, ?_, ?_, hsideW, ?_, hm, ?_⟩
    · intro p q; dsimp only [cA]
      have : cAdj H D bip side Z p q ↔ cAdj H D bip side Z q p :=
        ⟨cAdj_symm, cAdj_symm⟩
      simp only [this]
    · intro p q h
      have h' : cAdj H D bip side Z p q := by
        by_contra hc; apply h; dsimp only [cA]; simp [hc]
      exact ⟨h'.1, h'.2.1, h'.2.2.2.2⟩
    · intro p hp
      have hpW := hp
      simp only [cW, mem_filter, mem_univ, true_and] at hp
      rw [cA_sum]
      have hsub : (univ.filter (H.Adj p.1)).image (fun w => (w, !p.2)) ⊆
          (univ.filter fun q : V × Bool => cAdj H D bip side Z p q) ∪
          (univ.filter fun q : V × Bool => D.Adj p.1 q.1 ∧ q.2 ≠ p.2) ∪
          (univ.filter fun q : V × Bool => q.1 ∈ Z ∧ q.2 ≠ p.2) := by
        intro q hq
        simp only [mem_image, mem_filter, mem_univ, true_and] at hq
        obtain ⟨w, hw, rfl⟩ := hq
        have hne : (!p.2) ≠ p.2 := by cases p.2 <;> simp
        simp only [mem_union, mem_filter, mem_univ, true_and]
        by_cases hd : D.Adj p.1 w
        · exact Or.inl (Or.inr ⟨hd, hne⟩)
        by_cases hz : w ∈ Z
        · exact Or.inr ⟨hz, hne⟩
        left; left
        refine ⟨hpW, ?_, hw, hd, hne.symm⟩
        simp only [cW, mem_filter, mem_univ, true_and]
        refine ⟨fun hb => ?_, hz⟩
        have := hbip hb _ _ hw
        rw [← hp.1 hb] at this
        revert this; cases p.2 <;> cases side w <;> simp
      have c1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      rw [card_image_of_injective _ (fun a b h => by simpa using h)] at c1
      have e : #(univ.filter (H.Adj p.1)) = H.degree p.1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext; simp
      rw [e] at c1
      have c2 : (H.degree p.1 : ℝ) ≤ #(univ.filter fun q : V × Bool => cAdj H D bip side Z p q) +
          #(univ.filter fun q : V × Bool => D.Adj p.1 q.1 ∧ q.2 ≠ p.2) +
          #(univ.filter fun q : V × Bool => q.1 ∈ Z ∧ q.2 ≠ p.2) := by exact_mod_cast c1
      have := hmin p.1; have := hDn p; have := hZn p
      linarith
    ·
      intro X hX h1 h2
      set C := CovW bip side with hCdef
      set Zc := C.filter (fun p => p.1 ∈ Z) with hZcdef
      set Y := cW bip side Z \ X with hYdef
      have hWC : cW bip side Z ⊆ C := by
        intro q hq
        simp only [cW, hCdef, CovW, mem_filter, mem_univ, true_and] at hq ⊢
        exact hq.1
      have hXC : X ⊆ C := hX.trans hWC
      have hXZ : Disjoint X Zc := by
        rw [disjoint_left]; intro q hq hq'
        have := hX hq
        simp only [cW, mem_filter, mem_univ, true_and] at this
        simp only [hZcdef, mem_filter] at hq'
        exact this.2 hq'.2
      have hYZ : Disjoint Y Zc := by
        rw [disjoint_left]; intro q hq hq'
        have := (mem_sdiff.mp hq).1
        simp only [cW, mem_filter, mem_univ, true_and] at this
        simp only [hZcdef, mem_filter] at hq'
        exact this.2 hq'.2
      have hXY : Disjoint X Y := by
        rw [disjoint_left]; intro q hq hq'; exact (mem_sdiff.mp hq').2 hq
      have e1 : C \ (X ∪ Zc) = Y := by
        ext q
        have hqX : q ∈ X → (bip = true → q.2 = side q.1) ∧ q.1 ∉ Z := fun h => by
          have := hX h; simpa [cW] using this
        simp only [hYdef, hZcdef, hCdef, CovW, cW, mem_sdiff, mem_union, mem_filter, mem_univ,
          true_and]
        by_cases hz : q.1 ∈ Z <;> by_cases hx : q ∈ X <;> simp [hz, hx, hqX]
      have e2 : C \ X = Y ∪ Zc := by
        ext q
        have hqX : q ∈ X → (bip = true → q.2 = side q.1) ∧ q.1 ∉ Z := fun h => by
          have := hX h; simpa [cW] using this
        simp only [hYdef, hZcdef, hCdef, CovW, cW, mem_sdiff, mem_union, mem_filter, mem_univ,
          true_and]
        by_cases hz : q.1 ∈ Z <;> by_cases hx : q ∈ X <;> simp [hz, hx, hqX] <;> exact absurd hz (hqX hx).2
      have hc1 := hcut (X ∪ Zc) (union_subset hXC (filter_subset _ _))
        (h1.trans (by exact_mod_cast card_le_card subset_union_left)) (by rw [e1]; exact h2)
      have hc2 := hcut X hXC h1 (h2.trans (by rw [e2]; exact_mod_cast card_le_card subset_union_left))
      rw [e1, eC_sum, sum_union hXZ] at hc1
      rw [e2, eC_sum] at hc2
      have hsplit : ∀ p, (#((Y ∪ Zc).filter fun q => CovAdj H p q) : ℝ) =
          #(Y.filter fun q => CovAdj H p q) + #(Zc.filter fun q => CovAdj H p q) := by
        intro p
        rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hYZ)]; push_cast; rfl
      simp only [hsplit] at hc2
      rw [sum_add_distrib, eC_swap H X Zc] at hc2
      have hZloss : ∑ q ∈ Zc, ((#(Y.filter fun p => CovAdj H q p) : ℝ) +
          #(X.filter fun p => CovAdj H q p)) ≤ 2 * δZ * Δ := by
        have hq : ∀ q ∈ Zc, ((#(Y.filter fun p => CovAdj H q p) : ℝ) +
            #(X.filter fun p => CovAdj H q p)) ≤ Δ := by
          intro q _
          have := covAdj_card_le H q (Y ∪ X)
          rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hXY.symm)] at this
          have h' : ((#(Y.filter fun p => CovAdj H q p) : ℕ) : ℝ) +
              #(X.filter fun p => CovAdj H q p) ≤ H.degree q.1 := by exact_mod_cast this
          exact h'.trans (hmax q.1)
        have hZc : (#Zc : ℝ) ≤ 2 * δZ := by
          have : Zc ⊆ Z ×ˢ (univ : Finset Bool) := by
            intro q hq; simp only [hZcdef, mem_filter] at hq; simp [hq.2]
          have h3 := card_le_card this
          rw [card_product, card_univ, Fintype.card_bool] at h3
          have : (#Zc : ℝ) ≤ #Z * 2 := by exact_mod_cast h3
          linarith
        calc _ ≤ ∑ _q ∈ Zc, Δ := sum_le_sum hq
          _ = #Zc * Δ := by rw [sum_const, nsmul_eq_mul]
          _ ≤ 2 * δZ * Δ := mul_le_mul_of_nonneg_right hZc hΔ0
      have hcut2 : τ * Δ ^ 2 - δZ * Δ ≤ ∑ p ∈ X, (#(Y.filter fun q => CovAdj H p q) : ℝ) := by
        have := sum_add_distrib (s := Zc) (f := fun q => (#(Y.filter fun p => CovAdj H q p) : ℝ))
          (g := fun q => (#(X.filter fun p => CovAdj H q p) : ℝ))
        linarith
      have hloss : ∀ p ∈ X, (#(Y.filter fun q => CovAdj H p q) : ℝ) ≤
          ∑ q ∈ Y, cA H D bip side Z p q + #(Y.filter fun q => D.Adj p.1 q.1 ∧ q.2 ≠ p.2) := by
        intro p hp
        rw [cA_sum]
        have hsub : Y.filter (fun q => CovAdj H p q) ⊆
            Y.filter (fun q => cAdj H D bip side Z p q) ∪
            Y.filter (fun q => D.Adj p.1 q.1 ∧ q.2 ≠ p.2) := by
          intro q hq
          rw [mem_filter] at hq
          simp only [mem_union, mem_filter]
          by_cases hd : D.Adj p.1 q.1
          · exact Or.inr ⟨hq.1, hd, fun e => hq.2.2 e.symm⟩
          · exact Or.inl ⟨hq.1, hX hp, (mem_sdiff.mp hq.1).1, hq.2.1, hd, hq.2.2⟩
        have := (card_le_card hsub).trans (card_union_le _ _)
        exact_mod_cast this
      have hDt := dpairs_le D X Y hXY
      have := sum_le_sum hloss
      rw [sum_add_distrib] at this
      linarith
  exact @expG_of_cutΔ

def H1 : Prop :=
∀ i:Fin 4,∀(V:Type)[Fintype V][DecidableEq V](H:SimpleGraph V)[DecidableRel H.Adj](D:ℕ)(P:V→Finset (Fin D))(b:Bool)(t:V→Bool),
let C:=Finset.univ.filter fun p:V×Bool=>b→p.2=t p.1
let x:ℝ:=D
let q:=![(1.3e-6,1.25e-4,1.6e-6,6),(0.1156,7.72e-3,5.48e-4,4.002),(0.1162,0.17,1.1e-3,4.003),(0.1506,0.17,0.0355,2.168)] i
let r:=![(1750e-13,0.07,5.5e-6,6.98e-6),(2333e-13,0.013,8e-6,9.32e-6),(2333e-13,0.013,1e-3,9.32e-6),(2666e-13,0.0131,2e-5,6.86e-6)] i
let B:=fun(E:V→V→Prop)(K:V→Fin D→Prop)=>(∀ v,{w|E v w}.ncard={c|K v c}.ncard)∧∀ c,if b then {v|t v∧K v c}.ncard={v|t v=false∧K v c}.ncard else Even {v|K v c}.ncard
2^97≤D→Fintype.card V<3*x→(b→∀ u v,H.Adj u v→t u≠t v)→
(∀ X⊆C,x/4≤X.card→x/4≤(C\X).card→q.2.1*x^2≤((X×ˢ(C\X)).filter fun r=>H.Adj r.1.1 r.2.1∧r.1.2≠r.2.2).card)→
C.card≤q.2.2.2*x→(∀ v,(P v).card=H.degree v∧x≤(P v).card+q.1*x)→
(∀ c,if b then {v|t v∧c∈P v}.ncard={v|t v=false∧c∈P v}.ncard∧∀ s,({v|t v=s∧c∉P v}.ncard:ℝ)≤q.2.2.1*x
else Even {v|c∈P v}.ncard∧({v|c∉P v}.ncard:ℝ)≤q.2.2.1*x)→
∀(E:V→V→Prop)(K:V→Fin D→Prop),(∀ u v,E u v→E v u∧H.Adj u v)→(∀ v c,K v c→c∈P v)→
(∀ v,({w|E v w}.ncard+{c|K v c}.ncard:ℝ)≤x/2^32)→(∀ c,({v|K v c}.ncard:ℝ)≤x/2^32)→B E K→
({p:V×V|E p.1 p.2}.ncard+{p:V×Fin D|K p.1 p.2}.ncard:ℝ)≤r.1*x^2→
∃(R:V→V→Prop)(L:V→Fin D→Prop),(∀ u v,R u v→R v u∧H.Adj u v∧¬E u v)∧(∀ v c,L v c→c∈P v∧¬K v c)∧B R L∧
(∀ v,({w|R v w}.ncard+{c|L v c}.ncard:ℝ)≤r.2.1*x)∧(∀ c,({v|L v c}.ncard:ℝ)≤r.2.2.1*x)∧({p:V×V|R p.1 p.2}.ncard:ℝ)≤r.2.2.2*x^2∧
∀(J:V→V→Prop)(M:V→Fin D→Prop),(∀ u v,J u v→J v u∧E u v)→(∀ v c,M v c→K v c)→B J M→
∃ f:V→V→Fin D,(∀ u v,R u v∨J u v→f u v=f v u)∧(∀ u v w,R u v∨J u v→R u w∨J u w→f u v=f u w→v=w)∧∀ v c,L v c∨M v c↔∃ w,(R v w∨J v w)∧f v w=c

def H2 : Prop :=
∀ i:Fin 4,∀(V:Type)[Fintype V][DecidableEq V](H:SimpleGraph V)[DecidableRel H.Adj](D:ℕ)(P:V→Finset (Fin D))(b:Bool)(t:V→Bool),
let C:=Finset.univ.filter fun p:V×Bool=>b→p.2=t p.1
let x:ℝ:=D
let q:=![(1.3e-6,1.25e-4,1.6e-6,6),(0.1156,7.72e-3,5.48e-4,4.002),(0.1162,0.17,1.1e-3,4.003),(0.1506,0.17,0.0355,2.168)] i
let r:=![(1750e-13,0.07,5.5e-6,6.98e-6),(2333e-13,0.013,8e-6,9.32e-6),(2333e-13,0.013,1e-3,9.32e-6),(2666e-13,0.0131,2e-5,6.86e-6)] i
let B:=fun(E:V→V→Prop)(K:V→Fin D→Prop)=>(∀ v,{w|E v w}.ncard={c|K v c}.ncard)∧∀ c,if b then {v|t v∧K v c}.ncard={v|t v=false∧K v c}.ncard else Even {v|K v c}.ncard
2^97≤D→Fintype.card V<3*x→(b→∀ u v,H.Adj u v→t u≠t v)→
(∀ X⊆C,x/4≤X.card→x/4≤(C\X).card→q.2.1*x^2≤((X×ˢ(C\X)).filter fun r=>H.Adj r.1.1 r.2.1∧r.1.2≠r.2.2).card)→
C.card≤q.2.2.2*x→(∀ v,(P v).card=H.degree v∧x≤(P v).card+q.1*x)→
(∀ c,if b then {v|t v∧c∈P v}.ncard={v|t v=false∧c∈P v}.ncard∧∀ s,({v|t v=s∧c∉P v}.ncard:ℝ)≤q.2.2.1*x
else Even {v|c∈P v}.ncard∧({v|c∉P v}.ncard:ℝ)≤q.2.2.1*x)→
(∀(E:V→V→Prop)(K:V→Fin D→Prop),(∀ u v,E u v→E v u∧H.Adj u v)→(∀ v c,K v c→c∈P v)→
(∀ v,({w|E v w}.ncard+{c|K v c}.ncard:ℝ)≤x/2^32)→(∀ c,({v|K v c}.ncard:ℝ)≤x/2^32)→B E K→
({p:V×V|E p.1 p.2}.ncard+{p:V×Fin D|K p.1 p.2}.ncard:ℝ)≤r.1*x^2→
∃(R:V→V→Prop)(L:V→Fin D→Prop),(∀ u v,R u v→R v u∧H.Adj u v∧¬E u v)∧(∀ v c,L v c→c∈P v∧¬K v c)∧B R L∧
(∀ v,({w|R v w}.ncard+{c|L v c}.ncard:ℝ)≤r.2.1*x)∧(∀ c,({v|L v c}.ncard:ℝ)≤r.2.2.1*x)∧({p:V×V|R p.1 p.2}.ncard:ℝ)≤r.2.2.2*x^2∧
∀(J:V→V→Prop)(M:V→Fin D→Prop),(∀ u v,J u v→J v u∧E u v)→(∀ v c,M v c→K v c)→B J M→
∃ f:V→V→Fin D,(∀ u v,R u v∨J u v→f u v=f v u)∧(∀ u v w,R u v∨J u v→R u w∨J u w→f u v=f u w→v=w)∧∀ v c,L v c∨M v c↔∃ w,(R v w∨J v w)∧f v w=c)→
∃ f:V→V→Fin D,((∀ v w,H.Adj v w→f v w=f w v)∧∀ v w u,H.Adj v w→H.Adj v u→f v w=f v u→w=u)∧∀ v c,c∈P v↔∃ w,H.Adj v w∧f v w=c

theorem main : H1 → H2 → OMA.R_wp_overfull_conjecture_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 i V _ _ H _ D P b t C x q hD hV hb hcut hC hP hcol
  exact h2 i V H D P b t hD hV hb hcut hC hP hcol (h1 i V H D P b t hD hV hb hcut hC hP hcol)

end OMA.R_wp_overfull_conjecture_R3_H1_R1_H2_R1_H2_R1
