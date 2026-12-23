import FormalConjectures.ErdosProblems.«629»
import Mathlib.Combinatorics.Enumerative.DoubleCounting

namespace OMA.E629
open SimpleGraph Finset
open scoped Classical

lemma finite_choosable {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.IsKChoosable (Fintype.card V) := fun L hL => by
  have hHall (S : Finset V) : S.card ≤ (S.biUnion L).card := by
    by_cases hS : S.Nonempty
    · obtain ⟨v, hv⟩ := hS
      exact (card_le_univ S).trans ((hL v).symm.trans_le (card_le_card fun c hc => mem_biUnion.mpr ⟨v, hv, hc⟩))
    · simp [not_nonempty_iff_eq_empty.mp hS]
  obtain ⟨c, hc_inj, hc_mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hHall
  exact ⟨Coloring.mk c (fun h => hc_inj.ne h.ne), hc_mem⟩

lemma to_bipartite {k m : ℕ} (H : Finset (Finset (Fin m)))
    (hU : H.IsUniform k) (hNot : ¬ H.HypergraphColorable 2) :
    ∃ G : SimpleGraph (Fin (2 * H.card)), G.Colorable 2 ∧ k < G.listChromaticNumber := by
  classical
  let e : Fin (2 * H.card) ≃ Fin 2 × ↥H := Fintype.equivOfCardEq (by simp [Fintype.card_prod])
  let G : SimpleGraph (Fin (2 * H.card)) :=
    { Adj := fun a b => (e a).1 ≠ (e b).1, symm := ⟨fun _ _ h => h.symm⟩, loopless := ⟨fun _ h => h rfl⟩ }
  let L (v : Fin (2 * H.card)) : Finset ℕ := (e v).2.val.map Fin.valEmbedding
  have hL (v : Fin (2 * H.card)) : (L v).card = k := by
    rw [show L v = (e v).2.val.map Fin.valEmbedding from rfl, card_map]; exact hU _ (e v).2.property
  have hBad : ¬ G.IsKChoosable k := fun h => by
    obtain ⟨C, hC⟩ := h L hL
    let color (x : Fin m) : Fin 2 := if ∃ ed : ↥H, C (e.symm (0, ed)) = x.val then 0 else 1
    refine hNot ⟨color, fun edge he => ?_⟩
    let E : ↥H := ⟨edge, he⟩
    obtain ⟨x, hx, hx_eq⟩ := mem_map.mp (by simpa only [L, e.apply_symm_apply] using hC (e.symm (0, E)))
    obtain ⟨y, hy, hy_eq⟩ := mem_map.mp (by simpa only [L, e.apply_symm_apply] using hC (e.symm (1, E)))
    have h0 : color x = 0 := if_pos ⟨E, hx_eq.symm⟩
    have h1 : color y = 1 := if_neg fun ⟨F, hF⟩ => C.valid (show (e (e.symm (0, F))).1 ≠ (e (e.symm (1, E))).1 by simp) (hF.trans hy_eq)
    exact ⟨x, hx, y, hy, by rw [h0, h1]; decide⟩
  have hs : {j : ℕ | G.IsKChoosable j}.Nonempty := ⟨_, finite_choosable G⟩
  have hmin : G.IsKChoosable G.listChromaticNumber := Nat.sInf_mem hs
  refine ⟨G, ⟨Coloring.mk (fun v => (e v).1) id⟩, by_contra fun hle => hBad fun L' hL' => ?_⟩
  choose M hM_sub hM_card using fun v => exists_subset_card_eq (n := G.listChromaticNumber) (by rw [hL']; exact not_lt.mp hle)
  obtain ⟨C, hC⟩ := hmin M hM_card
  exact ⟨C, fun v => hM_sub v (hC v)⟩

lemma choosable_of_lt_pow {m k : ℕ} {G : SimpleGraph (Fin m)}
    (hb : G.Colorable 2) (hm : m < 2 ^ k) : G.IsKChoosable k := by
  obtain ⟨B⟩ := hb
  intro L hL
  let pal : Finset ℕ := univ.biUnion L
  let S (v : Fin m) : Finset ↥pal := (L v).subtype (· ∈ pal)
  have hS (v : Fin m) : (S v).card = k := by
    have hsub : ∀ c ∈ L v, c ∈ pal := fun c hc => mem_biUnion.mpr ⟨v, mem_univ _, hc⟩
    dsimp only [S]; rw [card_subtype, filter_true_of_mem hsub, hL]
  let bad (v : Fin m) : Finset (↥pal → Fin 2) := univ.filter fun f => ∀ c ∈ S v, f c ≠ B v
  have hbad (v : Fin m) : (bad v).card ≤ 2 ^ (Fintype.card ↥pal - k) := by
    let res : ↥(bad v) → {c : ↥pal // c ∉ S v} → Fin 2 := fun f c => f.val c.val
    have hinj : Function.Injective res := fun f g hfg => Subtype.ext <| funext fun c => by
      by_cases hc : c ∈ S v
      · have hf := (mem_filter.mp f.property).2 c hc
        have hg := (mem_filter.mp g.property).2 c hc
        apply Fin.ext
        have : (f.val c).val ≠ (B v).val := fun h => hf (Fin.ext h)
        have : (g.val c).val ≠ (B v).val := fun h => hg (Fin.ext h)
        have := (f.val c).isLt; have := (g.val c).isLt; have := (B v).isLt; omega
      · exact congrFun hfg ⟨c, hc⟩
    have hc := Fintype.card_le_of_injective res hinj
    have hd : Fintype.card {c : ↥pal // c ∉ S v} = Fintype.card ↥pal - (S v).card := by
      simp [Fintype.card_subtype_compl]
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, hd, hS v] at hc
    exact hc
  have hbound : (univ.biUnion bad).card ≤ m * 2 ^ (Fintype.card ↥pal - k) := by
    simpa only [card_univ, Fintype.card_fin] using card_biUnion_le_card_mul univ bad _ fun v _ => hbad v
  have hstrict : m * 2 ^ (Fintype.card ↥pal - k) < 2 ^ Fintype.card ↥pal := by
    by_cases hm0 : m = 0
    · simp [hm0]
    · have hk : k ≤ Fintype.card ↥pal := hS ⟨0, Nat.pos_of_ne_zero hm0⟩ ▸ (S ⟨0, _⟩).card_le_univ
      calc _ < 2 ^ k * 2 ^ (Fintype.card ↥pal - k) := Nat.mul_lt_mul_of_pos_right hm (by positivity)
        _ = _ := by rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  have hcard : (univ.biUnion bad).card < (univ : Finset (↥pal → Fin 2)).card := by
    simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using hbound.trans_lt hstrict
  obtain ⟨f, -, hf⟩ := exists_mem_notMem_of_card_lt_card hcard
  have hgood (v : Fin m) : ∃ c ∈ S v, f c = B v := by
    by_contra! h; exact hf (mem_biUnion.mpr ⟨v, mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
  choose c hc hfB using hgood
  exact ⟨Coloring.mk (fun v => (c v).val) fun hvw heq => B.valid hvw (by rw [← hfB _, ← hfB _, Subtype.ext heq]),
    fun v => mem_subtype.mp (hc v)⟩

lemma choose_balanced (m k b : ℕ) (hb : b ≤ 2 * m) :
    2 * m.choose k ≤ b.choose k + (2 * m - b).choose k := by
  cases k with
  | zero => simp
  | succ r =>
    have aux : ∀ d ≤ m, 2 * m.choose (r + 1) ≤ (m - d).choose (r + 1) + (m + d).choose (r + 1) := by
      intro d; induction d with
      | zero => simp [two_mul]
      | succ d ih =>
        intro hd
        have hl := Nat.choose_succ_succ' (m - (d + 1)) r
        rw [show m - (d + 1) + 1 = m - d by omega] at hl
        have hr := Nat.choose_succ_succ' (m + d) r
        have := Nat.choose_le_choose r (show m - (d + 1) ≤ m + d by omega)
        have := ih (by omega)
        change 2 * m.choose (r + 1) ≤ (m - (d + 1)).choose (r + 1) + (m + d + 1).choose (r + 1)
        omega
    by_cases h : b ≤ m
    · simpa only [show m - (m - b) = b by omega, show m + (m - b) = 2 * m - b by omega] using aux (m - b) (by omega)
    · simpa only [show m - (b - m) = 2 * m - b by omega, show m + (b - m) = b by omega, add_comm] using aux (b - m) (by omega)

lemma choose_half (m k : ℕ) (hk : 2 ≤ k) (hs : k ^ 2 ≤ 2 * m) :
    (2 * m).choose k ≤ 2 ^ (k + 1) * m.choose k := by
  let s : ℚ := 2 * (m : ℚ)
  let q : ℚ := s - (k : ℚ) + 1
  let a (i : ℕ) : ℚ := (i : ℚ) / (s - i)
  have hkm : k ≤ m := by have := Nat.mul_le_mul_right k hk; rw [pow_two] at hs; omega
  have hkmQ : (k : ℚ) ≤ m := by exact_mod_cast hkm
  have hsQ : (k : ℚ) ^ 2 ≤ s := by dsimp [s]; exact_mod_cast hs
  have hqpos : 0 < q := by dsimp [q, s]; linarith
  have hden : ∀ i < k, q ≤ s - (i : ℚ) := fun i hi => by
    have : (i : ℚ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_iff.mpr hi
    dsimp [q]; linarith
  have ha : ∀ i < k, 0 ≤ a i ∧ a i ≤ 1 := fun i hi => by
    have hp : 0 < s - (i : ℚ) := hqpos.trans_le (hden i hi)
    have : (i : ℚ) ≤ k := by exact_mod_cast hi.le
    exact ⟨div_nonneg (by positivity) hp.le, (div_le_iff₀ hp).mpr (by dsimp [s]; linarith)⟩
  have hsum_range : ∀ n : ℕ, (∑ i ∈ range n, (i : ℚ)) = (n : ℚ) * ((n : ℚ) - 1) / 2 := fun n => by
    induction n with | zero => simp | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring
  have hsum : (∑ i ∈ range k, a i) ≤ 1 / 2 := calc
    _ ≤ ∑ i ∈ range k, (i : ℚ) / q := sum_le_sum fun i hi =>
        div_le_div_of_nonneg_left (by positivity) hqpos (hden i (mem_range.mp hi))
    _ = (∑ i ∈ range k, (i : ℚ)) / q := by rw [sum_div]
    _ ≤ 1 / 2 := (div_le_iff₀ hqpos).mpr (by rw [hsum_range]; dsimp [q]; nlinarith)
  have hbern : ∀ r ≤ k, 1 - ∑ i ∈ range r, a i ≤ ∏ i ∈ range r, (1 - a i) := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [sum_range_succ, prod_range_succ]
      have har := ha r (by omega)
      have hsn : 0 ≤ ∑ i ∈ range r, a i := sum_nonneg fun i hi => (ha i (by have := mem_range.mp hi; omega)).1
      have := mul_le_mul_of_nonneg_right (ih (by omega)) (sub_nonneg.mpr har.2)
      nlinarith [mul_nonneg hsn har.1]
  have hprod : (1 / 2 : ℚ) ≤ ∏ i ∈ range k, (1 - a i) := by have := hbern k le_rfl; linarith
  let D : ℚ := ∏ i ∈ range k, (s - (i : ℚ))
  have hD : 0 ≤ D := prod_nonneg fun i hi => hqpos.le.trans (hden i (mem_range.mp hi))
  have hratio : (2 : ℚ) ^ k * (∏ i ∈ range k, ((m : ℚ) - i)) = (∏ i ∈ range k, (1 - a i)) * D := by
    calc _ = ∏ i ∈ range k, (2 : ℚ) * ((m : ℚ) - i) := by simp [prod_mul_distrib]
      _ = ∏ i ∈ range k, (1 - a i) * (s - i) := prod_congr rfl fun i hi => by
          have hp : s - (i : ℚ) ≠ 0 := (hqpos.trans_le (hden i (mem_range.mp hi))).ne'
          dsimp [a]; rw [sub_mul, one_mul, div_mul_cancel₀ _ hp]; dsimp [s]; ring
      _ = _ := prod_mul_distrib
  have hbound : D ≤ (2 : ℚ) ^ (k + 1) * (∏ i ∈ range k, ((m : ℚ) - i)) := by
    have := mul_le_mul_of_nonneg_right hprod hD; rw [← hratio] at this; rw [pow_succ]; linarith
  have hdesc_cast : ∀ n : ℕ, k ≤ n → (n.descFactorial k : ℚ) = ∏ i ∈ range k, ((n : ℚ) - i) := fun n hn => by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact prod_congr rfl fun i hi => Nat.cast_sub (by have := mem_range.mp hi; omega)
  have hdesc : (2 * m).descFactorial k ≤ 2 ^ (k + 1) * m.descFactorial k := by
    exact_mod_cast (show ((2 * m).descFactorial k : ℚ) ≤ (2 : ℚ) ^ (k + 1) * (m.descFactorial k : ℚ) by
      rw [hdesc_cast _ (by omega), hdesc_cast _ hkm]; simpa [D, s, Nat.cast_mul] using hbound)
  exact Nat.le_of_mul_le_mul_left
    (by simpa [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_left_comm] using hdesc) (Nat.factorial_pos k)

noncomputable def uncov {α β : Type*} (hits : α → β → Prop) (A : Finset α) (Y : Finset β) : Finset β :=
  Y.filter fun b => ∀ a ∈ A, ¬ hits a b

lemma uncov_sub {α β : Type*} (hits : α → β → Prop) (A : Finset α) (Y : Finset β) :
    uncov hits A Y ⊆ Y := filter_subset _ _

lemma cover_half {α β : Type*} (hits : α → β → Prop)
    {X : Finset α} (hX : X.Nonempty) (Y : Finset β) (D : ℕ) (hDpos : 0 < D)
    (hD : ∀ b ∈ Y, X.card ≤ D * (X.filter fun a => hits a b).card) :
    ∃ A ⊆ X, A.card ≤ D ∧ 2 * (uncov hits A Y).card ≤ Y.card := by
  have hgreedy (i : ℕ) : ∃ A ⊆ X, A.card ≤ i ∧
      (2 * (uncov hits A Y).card ≤ Y.card ∨ (2 * D) * (uncov hits A Y).card + i * Y.card ≤ (2 * D) * Y.card) := by
    induction i with
    | zero => exact ⟨∅, empty_subset _, by simp, Or.inr (by simp [uncov])⟩
    | succ i ih =>
      obtain ⟨A, hAX, hAi, hcases⟩ := ih
      by_cases hhalf : 2 * (uncov hits A Y).card ≤ Y.card
      · exact ⟨A, hAX, hAi.trans (Nat.le_succ _), Or.inl hhalf⟩
      have hbudget := hcases.resolve_left hhalf
      let Z := uncov hits A Y
      have hZY : Z ⊆ Y := filter_subset _ _
      have hex : ∃ a ∈ X, Z.card ≤ D * (Z.filter (hits a)).card := by
        by_contra! h
        have hrows := sum_lt_sum_of_nonempty hX h
        have hcols := sum_le_sum (s := Z) fun b hb => hD b (hZY hb)
        simp only [sum_const, nsmul_eq_mul] at hrows hcols
        rw [← mul_sum] at hrows hcols
        have hcnt := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (r := hits) (s := X) (t := Z)
        change (∑ a ∈ X, (Z.filter (hits a)).card) = ∑ b ∈ Z, (X.filter fun a => hits a b).card at hcnt
        rw [hcnt] at hrows
        exact not_lt_of_ge hcols (by simpa [Nat.mul_comm] using hrows)
      obtain ⟨a, ha, hcov⟩ := hex
      refine ⟨insert a A, insert_subset_iff.mpr ⟨ha, hAX⟩, (card_insert_le _ _).trans (Nat.succ_le_succ hAi), Or.inr ?_⟩
      have hscaled : Y.card ≤ (2 * D) * (Z.filter (hits a)).card := by
        calc Y.card ≤ 2 * Z.card := le_of_lt (lt_of_not_ge hhalf)
          _ ≤ 2 * (D * (Z.filter (hits a)).card) := Nat.mul_le_mul_left 2 hcov
          _ = _ := by rw [Nat.mul_assoc]
      have hpart : (2 * D) * (Z.filter (hits a)).card + (2 * D) * (Z.filter fun b => ¬ hits a b).card = (2 * D) * Z.card := by
        rw [← Nat.mul_add, card_filter_add_card_filter_not]
      have hins : uncov hits (insert a A) Y = Z.filter fun b => ¬ hits a b := by
        ext b; simp [uncov, Z, and_left_comm, and_comm]
      rw [hins, Nat.add_mul, Nat.one_mul]
      change (2 * D) * Z.card + i * Y.card ≤ (2 * D) * Y.card at hbudget
      omega
  obtain ⟨A, hAX, hAD, hhalf | hbudget⟩ := hgreedy D
  · exact ⟨A, hAX, hAD, hhalf⟩
  refine ⟨A, hAX, hAD, Nat.le_of_mul_le_mul_left ?_ hDpos⟩
  have : D * (2 * (uncov hits A Y).card) = (2 * D) * (uncov hits A Y).card := by ring
  have : (2 * D) * Y.card = D * Y.card + D * Y.card := by ring
  omega

lemma small_obstruction (k : ℕ) (hk : 2 ≤ k) :
    ∃ (v : ℕ) (G : SimpleGraph (Fin v)), G.Colorable 2 ∧ k < G.listChromaticNumber ∧ v < k ^ 2 * 2 ^ (k + 2) := by
  let m := (k ^ 2 + 1) / 2
  have hkk : 4 ≤ k ^ 2 := (rfl : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_left hk 2
  have hsize : k ^ 2 ≤ 2 * m := by omega
  have hbound : 2 * ((2 * m + 1) * 2 ^ k) < k ^ 2 * 2 ^ (k + 2) := calc
    _ = (2 * (2 * m + 1)) * 2 ^ k := by ring
    _ < (4 * k ^ 2) * 2 ^ k := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = _ := by rw [pow_add]; ring
  let X := (univ : Finset (Fin (2 * m))).powersetCard k
  let Y : Finset (Finset (Fin (2 * m))) := univ
  let hits (E S : Finset (Fin (2 * m))) : Prop := E ⊆ S ∨ Disjoint E S
  have hXcard : X.card = (2 * m).choose k := by simp [X, card_powersetCard]
  have hX : X.Nonempty := card_pos.mp (hXcard ▸ Nat.choose_pos ((by nlinarith : k ≤ k ^ 2).trans hsize))
  have hD : ∀ S ∈ Y, X.card ≤ 2 ^ k * (X.filter fun E => hits E S).card := fun S _ => by
    have hmono : (X.filter fun E => hits E S).card = S.card.choose k + (2 * m - S.card).choose k := by
      have hunion : X.filter (fun E => hits E S) = S.powersetCard k ∪ Sᶜ.powersetCard k := by
        ext A; have hiff : Disjoint A S ↔ A ⊆ Sᶜ := by simp [Finset.disjoint_left, subset_iff]
        simp only [X, hits, mem_filter, mem_powersetCard, subset_univ, true_and, mem_union, hiff]; tauto
      have hdis : Disjoint (S.powersetCard k) (Sᶜ.powersetCard k) := Finset.disjoint_left.mpr fun A hA hAc => by
        obtain ⟨a, ha⟩ := card_pos.mp ((mem_powersetCard.mp hA).2 ▸ (by omega : 0 < k))
        exact mem_compl.mp ((mem_powersetCard.mp hAc).1 ha) ((mem_powersetCard.mp hA).1 ha)
      rw [hunion, card_union_of_disjoint hdis]; simp [card_powersetCard, card_compl]
    rw [hXcard, hmono]
    exact (choose_half m k hk hsize).trans (by rw [pow_succ, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (choose_balanced m k S.card (by simpa using card_le_univ S)))
  have hblocks : ∀ j, ∃ A ⊆ X, A.card ≤ j * 2 ^ k ∧ 2 ^ j * (uncov hits A Y).card ≤ Y.card := fun j => by
    induction j with
    | zero => exact ⟨∅, empty_subset _, by simp, by simp [uncov]⟩
    | succ j ih =>
      obtain ⟨A, hAX, hAj, hAc⟩ := ih
      obtain ⟨B, hBX, hBD, hBc⟩ := cover_half hits hX (uncov hits A Y) (2 ^ k) (by positivity)
        fun b hb => by convert hD b (uncov_sub hits A Y hb)
      refine ⟨A ∪ B, union_subset hAX hBX, by have := card_union_le A B; nlinarith, ?_⟩
      have hun : uncov hits (A ∪ B) Y = uncov hits B (uncov hits A Y) := by ext b; simp [uncov, or_imp, forall_and, and_assoc]
      rw [hun, pow_succ, Nat.mul_assoc]; exact (Nat.mul_le_mul_left (2 ^ j) hBc).trans hAc
  obtain ⟨H, hHX, hHcard, hRem⟩ := hblocks (2 * m + 1)
  have hYcard : Y.card = 2 ^ (2 * m) := by simp [Y]
  have hEmpty : uncov hits H Y = ∅ := card_eq_zero.mp <| by_contra fun hne => by
    have h1 : 2 ^ (2 * m + 1) ≤ 2 ^ (2 * m + 1) * (uncov hits H Y).card := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
    have : 2 ^ (2 * m) < 2 ^ (2 * m + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hNot : ¬ H.HypergraphColorable 2 := fun ⟨c, hc⟩ => by
    let S : Finset (Fin (2 * m)) := univ.filter fun x => c x = 0
    have hS : ∃ E ∈ H, hits E S := by
      by_contra! h
      have : S ∈ uncov hits H Y := by simp only [uncov, mem_filter, Y, mem_univ, true_and]; exact h
      simp [hEmpty] at this
    obtain ⟨E, hE, hMono⟩ := hS
    obtain ⟨x, hx, y, hy, hxy⟩ := hc E hE
    apply hxy
    rcases hMono with hSub | hDisj
    · exact ((mem_filter.mp (hSub hx)).2).trans ((mem_filter.mp (hSub hy)).2).symm
    · have h1 (z : Fin (2 * m)) (hz : z ∈ E) : c z = 1 :=
        (by decide : ∀ t : Fin 2, t ≠ 0 → t = 1) (c z) fun hz0 => Finset.disjoint_left.mp hDisj hz (mem_filter.mpr ⟨mem_univ _, hz0⟩)
      exact (h1 x hx).trans (h1 y hy).symm
  obtain ⟨G, hG, hList⟩ := to_bipartite H (fun E hE => (mem_powersetCard.mp (hHX hE)).2) hNot
  exact ⟨2 * H.card, G, hG, hList, (Nat.mul_le_mul_left 2 hHcard).trans_lt hbound⟩

theorem main : type_of% @Erdos629.erdos_629.variants.ert_bounds := fun k hk => by
  by_cases h : k = 1
  · subst k
    let H : Finset (Finset (Fin 1)) := {{0}}
    obtain ⟨G, hG, hList⟩ := to_bipartite (k := 1) H (by simp [H, Finset.IsUniform]) fun ⟨c, hc⟩ => by
      obtain ⟨x, _, y, _, hxy⟩ := hc {0} (by simp [H]); exact hxy (congrArg c (Subsingleton.elim x y))
    have hUp := Erdos629.n_le G hG hList
    have hs : {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ 1 < G.listChromaticNumber}.Nonempty := ⟨_, G, hG, hList⟩
    obtain ⟨J, _, hJList⟩ : ∃ J : SimpleGraph (Fin (Erdos629.n 1)), J.Colorable 2 ∧ 1 < J.listChromaticNumber := Nat.sInf_mem hs
    have hCh : J.IsKChoosable (Erdos629.n 1) := by simpa only [Fintype.card_fin] using finite_choosable J
    have hLo : J.listChromaticNumber ≤ Erdos629.n 1 := Nat.sInf_le hCh
    have hH : H.card = 1 := by decide
    have : Erdos629.n 1 = 2 := by omega
    norm_num [this]
  obtain ⟨v, G, hG, hList, hbound⟩ := small_obstruction k (by omega)
  refine ⟨?_, (Erdos629.n_le G hG hList).trans_lt hbound⟩
  obtain ⟨J, hb, hJ⟩ := Nat.sInf_mem (⟨v, G, hG, hList⟩ : {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ k < G.listChromaticNumber}.Nonempty)
  by_contra! hn
  exact (not_le_of_gt hJ) (Nat.sInf_le (choosable_of_lt_pow hb (hn.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))))

end OMA.E629

theorem OMA.solution : type_of% @Erdos629.erdos_629.variants.ert_bounds := OMA.E629.main
